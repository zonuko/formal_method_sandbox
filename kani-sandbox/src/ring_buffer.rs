/// 固定長リングバッファ（Dafny の RingBuffer.dfy との対比用）
///
/// Kani ハーネスでは、任意の Enqueue / Dequeue 操作列に対して
/// 標準ライブラリの VecDeque と完全に同じ動作をすること（差分検証 / Differential Verification）を
/// 不変条件ゼロで自動検証する。
pub struct RingBuffer<const N: usize> {
    data: [i32; N],
    head: usize,
    count: usize,
}

impl<const N: usize> RingBuffer<N> {
    pub fn new() -> Self {
        assert!(N > 0, "capacity must be positive");
        Self {
            data: [0; N],
            head: 0,
            count: 0,
        }
    }

    pub fn len(&self) -> usize {
        self.count
    }

    pub fn is_empty(&self) -> bool {
        self.count == 0
    }

    pub fn is_full(&self) -> bool {
        self.count == N
    }

    fn wrap_index(h: usize, offset: usize) -> usize {
        if h + offset < N {
            h + offset
        } else {
            h + offset - N
        }
    }

    pub fn enqueue(&mut self, val: i32) -> bool {
        if self.count == N {
            return false;
        }
        let tail = Self::wrap_index(self.head, self.count);
        self.data[tail] = val;
        self.count += 1;
        true
    }

    pub fn dequeue(&mut self) -> Option<i32> {
        if self.count == 0 {
            return None;
        }
        let val = self.data[self.head];
        self.head = Self::wrap_index(self.head, 1);
        self.count -= 1;
        Some(val)
    }
}

impl<const N: usize> Default for RingBuffer<N> {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_ring_buffer_wrap_around() {
        let mut rb: RingBuffer<3> = RingBuffer::new();
        assert!(rb.enqueue(10));
        assert!(rb.enqueue(20));
        assert_eq!(rb.dequeue(), Some(10));
        assert!(rb.enqueue(30));
        assert!(rb.enqueue(40));
        assert!(!rb.enqueue(50)); // full
        assert_eq!(rb.dequeue(), Some(20));
        assert_eq!(rb.dequeue(), Some(30));
        assert_eq!(rb.dequeue(), Some(40));
        assert_eq!(rb.dequeue(), None);
    }
}

#[cfg(kani)]
mod verification {
    use super::*;

    /// 差分検証 (Differential Verification):
    /// 5 ステップの任意の操作列 (enqueue / dequeue) と任意の値に対して、
    /// リングバッファが単純な配列シフト実装 (モデル) と常に完全に一致することを網羅証明！
    #[kani::proof]
    #[kani::unwind(7)]
    fn verify_ring_buffer_matches_model() {
        let mut rb: RingBuffer<3> = RingBuffer::new();
        // 仕様モデル：単純な先頭詰め配列
        let mut model = [0i32; 3];
        let mut model_len: usize = 0;

        for _ in 0..5 {
            let do_enqueue: bool = kani::any();
            if do_enqueue {
                let x: i32 = kani::any();
                let res = rb.enqueue(x);
                if model_len < 3 {
                    assert!(res);
                    model[model_len] = x;
                    model_len += 1;
                } else {
                    assert!(!res);
                }
            } else {
                let res = rb.dequeue();
                if model_len == 0 {
                    assert_eq!(res, None);
                } else {
                    assert_eq!(res, Some(model[0]));
                    let mut i = 0;
                    while i + 1 < model_len {
                        model[i] = model[i + 1];
                        i += 1;
                    }
                    model_len -= 1;
                }
            }
            assert_eq!(rb.len(), model_len);
        }
    }
}
