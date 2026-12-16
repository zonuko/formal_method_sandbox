// ============================================================================
// RingBuffer.dfy — 可変状態・フレーム条件 (reads / modifies) と抽象仕様への精密化
// ============================================================================
// Verus (Rust の所有権ベース) との最大の違いである、
//   - クラス不変条件 Valid()
//   - フレーム条件 (reads / modifies: どのメモリを読み書きしてよいか)
//   - 抽象モデル Contents(): seq<int> による仕様記述（精密化 / Refinement）
// を固定長リングバッファで体験する。
//
// 実践ポイント：
//   剰余演算 (%) は SMT (Z3) にとって非線形算術で重いため、
//   折り返しインデックスを線形な if 式 (WrapIndex) で書くと瞬時に検証が終わる。

class RingBuffer {
  var data: array<int>
  var head: nat
  var count: nat

  // 配列長 cap のリング上での添字 (h + offset) mod cap（0 <= h < cap, offset <= cap）
  static function WrapIndex(h: nat, offset: nat, cap: nat): nat
    requires cap > 0 && h < cap && offset <= cap
    ensures WrapIndex(h, offset, cap) < cap
  {
    if h + offset < cap then h + offset else h + offset - cap
  }

  // クラス不変条件：内部表現が常に壊れていないこと
  ghost predicate Valid()
    reads this
  {
    data.Length > 0 &&
    head < data.Length &&
    count <= data.Length
  }

  // 抽象モデル：リングバッファの中身を「先頭から並んだ論理的な列 seq<int>」として表す
  ghost function Contents(): seq<int>
    reads this, data
    requires Valid()
  {
    var d := data;
    var h := head;
    var c := count;
    seq(c, i requires 0 <= i < c reads d => d[WrapIndex(h, i, d.Length)])
  }

  constructor (capacity: nat)
    requires capacity > 0
    ensures Valid()
    ensures fresh(data)
    ensures data.Length == capacity
    ensures Contents() == []
  {
    data := new int[capacity];
    head := 0;
    count := 0;
  }

  function Capacity(): nat
    reads this
    requires Valid()
  {
    data.Length
  }

  function Size(): nat
    reads this
    requires Valid()
    ensures Size() == |Contents()|
  {
    count
  }

  method Enqueue(x: int)
    requires Valid()
    requires count < data.Length
    modifies this, data
    ensures Valid()
    // 論理的な列の末尾に x が追加されたことと完全に一致！
    ensures Contents() == old(Contents()) + [x]
    ensures data == old(data)
  {
    var tail := WrapIndex(head, count, data.Length);
    data[tail] := x;
    count := count + 1;
  }

  method Dequeue() returns (x: int)
    requires Valid()
    requires count > 0
    modifies this
    ensures Valid()
    // 先頭要素が取り出され、残りの列が 1 つ前に詰まったことと完全に一致！
    ensures x == old(Contents())[0]
    ensures Contents() == old(Contents())[1..]
    ensures data == old(data)
  {
    x := data[head];
    head := WrapIndex(head, 1, data.Length);
    count := count - 1;
  }
}

method Main() {
  var rb := new RingBuffer(3);
  rb.Enqueue(10);
  rb.Enqueue(20);
  var a := rb.Dequeue();
  rb.Enqueue(30);
  rb.Enqueue(40); // インデックスが配列末尾から先頭へ折り返す (wrap-around)
  var b := rb.Dequeue();
  var c := rb.Dequeue();
  var d := rb.Dequeue();

  assert a == 10 && b == 20 && c == 30 && d == 40;
  assert rb.Size() == 0;
  print "Dequeued in FIFO order: ", a, ", ", b, ", ", c, ", ", d, "\n";
}
