// ============================================================================
// BinarySearch.dfy — ホーア論理の基本（事前条件・事後条件・ループ不変条件・停止性）
// ============================================================================
// ソート済み配列に対する二分探索が、
//   1. 配列外アクセスを絶対に起こさないこと
//   2. 無限ループせず必ず終了すること（decreases）
//   3. 見つかった位置には必ず key があり、-1 なら配列全体に含まれないこと
// を SMT ソルバー (Z3) によって全自動で形式証明する。

predicate Sorted(a: array<int>)
  reads a
{
  forall i, j :: 0 <= i < j < a.Length ==> a[i] <= a[j]
}

method BinarySearch(a: array<int>, key: int) returns (index: int)
  requires Sorted(a)
  ensures 0 <= index ==> index < a.Length && a[index] == key
  ensures index < 0 ==> forall k :: 0 <= k < a.Length ==> a[k] != key
{
  var lo := 0;
  var hi := a.Length;

  while lo < hi
    invariant 0 <= lo <= hi <= a.Length
    // 探索区間 [lo, hi) の「外側」には key が存在しない
    invariant forall k :: 0 <= k < a.Length && !(lo <= k < hi) ==> a[k] != key
    decreases hi - lo
  {
    var mid := lo + (hi - lo) / 2;
    if a[mid] < key {
      lo := mid + 1;
    } else if key < a[mid] {
      hi := mid;
    } else {
      return mid;
    }
  }
  return -1;
}

method Main() {
  var a := new int[] [1, 3, 5, 8, 13, 21];
  assert Sorted(a);

  var idx1 := BinarySearch(a, 8);
  assert idx1 == 3;
  print "BinarySearch(8)  = ", idx1, "\n";

  var idx2 := BinarySearch(a, 7);
  assert idx2 < 0;
  print "BinarySearch(7)  = ", idx2, "\n";
}
