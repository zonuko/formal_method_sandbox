/// オーバーフローし得る素朴な中点計算（バグのデモ用）
/// 例: lo = u32::MAX, hi = u32::MAX のとき (lo + hi) がパニック（オーバーフロー）する！
pub fn buggy_midpoint(lo: u32, hi: u32) -> u32 {
    (lo + hi) / 2
}

/// オーバーフローしない安全な中点計算（lo <= hi なら全 u32 で絶対にオーバーフローしない）
pub fn safe_midpoint(lo: u32, hi: u32) -> u32 {
    debug_assert!(lo <= hi);
    lo + (hi - lo) / 2
}

/// unsafe な `get_unchecked` を安全にラップした関数の検証例
pub fn safe_get_clamped(slice: &[i32], idx: usize) -> Option<i32> {
    if slice.is_empty() {
        return None;
    }
    let clamped = if idx < slice.len() {
        idx
    } else {
        slice.len() - 1
    };
    // SAFETY: slice は非空であり、clamped < slice.len() が必ず成り立つ
    Some(unsafe { *slice.get_unchecked(clamped) })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_safe_midpoint_extremes() {
        assert_eq!(safe_midpoint(u32::MAX - 2, u32::MAX), u32::MAX - 1);
        assert_eq!(safe_midpoint(0, 10), 5);
    }

    #[test]
    fn test_safe_get_clamped() {
        assert_eq!(safe_get_clamped(&[], 0), None);
        assert_eq!(safe_get_clamped(&[10, 20, 30], 1), Some(20));
        assert_eq!(safe_get_clamped(&[10, 20, 30], 999), Some(30));
    }
}

#[cfg(kani)]
mod verification {
    use super::*;

    /// 全 u32 ペア (lo <= hi) に対して safe_midpoint がオーバーフローせず lo <= mid <= hi を満たす
    #[kani::proof]
    fn verify_safe_midpoint() {
        let lo: u32 = kani::any();
        let hi: u32 = kani::any();
        kani::assume(lo <= hi);
        let mid = safe_midpoint(lo, hi);
        assert!(lo <= mid && mid <= hi);
    }

    /// 逆に buggy_midpoint は、Kani がオーバーフローする反例を自動発見してパニックする！
    #[kani::proof]
    #[kani::should_panic]
    fn verify_buggy_midpoint_overflows() {
        let lo: u32 = kani::any();
        let hi: u32 = kani::any();
        kani::assume(lo <= hi);
        let _ = buggy_midpoint(lo, hi);
    }

    /// unsafe な get_unchecked が未定義動作 (UB) を絶対に起こさないことを検証
    #[kani::proof]
    fn verify_safe_get_clamped_no_ub() {
        let arr: [i32; 4] = kani::any();
        let len: usize = kani::any();
        kani::assume(len <= arr.len());
        let idx: usize = kani::any();

        let res = safe_get_clamped(&arr[..len], idx);
        if len == 0 {
            assert_eq!(res, None);
        } else {
            assert!(res.is_some());
        }
    }
}
