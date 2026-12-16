/// ソート済みスライスに対する二分探索（Dafny の BinarySearch.dfy との対比用）
///
/// ポイント：
///   Dafny / Verus ではループ不変条件や停止性を人間が書く必要があるが、
///   Kani では普通の Rust コードを一切変更せず、有界サイズの全入力に対して
///   パニック・オーバーフロー・仕様違反がないことを SAT/SMT で全探索検証できる。
pub fn binary_search(slice: &[i32], key: i32) -> Option<usize> {
    let mut lo: usize = 0;
    let mut hi: usize = slice.len();

    while lo < hi {
        // (lo + hi) / 2 は巨大配列でオーバーフローするが、lo + (hi - lo) / 2 は安全
        let mid = lo + (hi - lo) / 2;
        if slice[mid] < key {
            lo = mid + 1;
        } else if key < slice[mid] {
            hi = mid;
        } else {
            return Some(mid);
        }
    }
    None
}

pub fn is_sorted(slice: &[i32]) -> bool {
    let mut i = 0;
    while i + 1 < slice.len() {
        if slice[i] > slice[i + 1] {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_binary_search_basic() {
        let a = [1, 3, 5, 8, 13, 21];
        assert_eq!(binary_search(&a, 8), Some(3));
        assert_eq!(binary_search(&a, 7), None);
        assert_eq!(binary_search(&[], 42), None);
    }
}

#[cfg(kani)]
mod verification {
    use super::*;

    /// 長さ 4 以下の任意のソート済み i32 配列（2^128 通り以上）と任意の key に対して、
    /// ループ不変条件を 1 行も書かずに仕様の完全成立を網羅検証する！
    #[kani::proof]
    #[kani::unwind(6)]
    fn verify_binary_search() {
        let arr: [i32; 4] = kani::any();
        let len: usize = kani::any();
        kani::assume(len <= arr.len());

        let slice = &arr[..len];
        kani::assume(is_sorted(slice));

        let key: i32 = kani::any();
        match binary_search(slice, key) {
            Some(idx) => {
                assert!(idx < slice.len());
                assert_eq!(slice[idx], key);
            }
            None => {
                let mut i = 0;
                while i < slice.len() {
                    assert_ne!(slice[i], key);
                    i += 1;
                }
            }
        }
    }
}
