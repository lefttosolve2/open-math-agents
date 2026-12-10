import Research.Green119.Propagation

/-!
# Numeric branching certificates

A certificate encodes positions by their ranks among currently free cells. The
rank gives weight 32 to each available progression with two free cells, and
weight 1 to each with three. The decoder expands the ranks to a binary tree.
`certifiedTrace` independently checks that tree and every terminal state with
`checkBlock_sound`. Only ordinary data pass from the decoder to the kernel.
-/

namespace Green119.Certificate

def M : Nat := low 218

/-- A search node in preorder, with an end tag of one bit and a branching tag of nine bits. -/
structure Program where
  value : Nat
  width : Nat
  height : Nat
  leaves : Nat

def doneProgram : Program := ⟨0,1,1,1⟩

def combinePrograms (p : Nat) (a b : Program) : Program :=
  ⟨(2*p+1) ||| ((a.value ||| (b.value <<< a.width)) <<< 9),
    9+a.width+b.width, 1+max a.height b.height, a.leaves+b.leaves⟩


structure FastState where
  r : Nat := 0
  b : Nat := 0
  rev : Nat := 0
  dbl : Nat := 0
  ev : Nat := 0
  od : Nat := 0
  active : Nat
  a₀ : Nat := 0
  a₁ : Nat := 0
  a₂ : Nat := 0
  a₃ : Nat := 0
  colored : Nat := 0

structure Incidence where
  rows : Array Nat
  hits : Array Nat
  allowedRows : Nat

def incidence : Incidence := Id.run do
  let mut rows := #[]
  let mut hits := Array.replicate 218 0
  for d in [1:16] do
    for start in [0:218-14*d] do
      let i := rows.size
      let mut m := 0
      for j in [0:15] do
        let x := start + d*j
        m := m ||| (1 <<< x)
        hits := hits.modify x (fun h => h ||| (1 <<< i))
      rows := rows.push m
  return {rows,hits,allowedRows := (1 <<< rows.size)-1}

def firstBit (x : Nat) : Nat := x &&& (x ^^^ (x-1))

def impose (ix : Incidence) (st : FastState) (red blue : Nat) : Option FastState := Id.run do
  let mut s := st
  let mut r := red
  let mut b := blue
  for _ in [0:219] do
    r := (r ^^^ (r &&& s.r)) &&& M
    b := (b ^^^ (b &&& s.b)) &&& M
    if r &&& s.b != 0 || b &&& s.r != 0 || r &&& b != 0 then return none
    if r != 0 then
      let bit := firstBit r
      let x := bit.log2
      let z := (s.rev <<< (2*x)) >>> 217
      let w := s.dbl >>> x
      let mid := (if x%2==0 then s.ev else s.od) <<< ((x+1)/2)
      b := b ||| z ||| w ||| mid
      s := { s with
        r := s.r ||| bit
        rev := s.rev ||| (1 <<< (217-x))
        dbl := s.dbl ||| (1 <<< (2*x))
        ev := if x%2==0 then s.ev ||| (1 <<< (x/2)) else s.ev
        od := if x%2==1 then s.od ||| (1 <<< (x/2)) else s.od
        active := s.active ^^^ (s.active &&& ix.hits[x]!)
        colored := s.colored+1 }
    else if b != 0 then
      let bit := firstBit b
      let x := bit.log2
      let c₀ := ix.hits[x]! &&& s.active
      let c₁ := c₀ &&& s.a₀
      let c₂ := c₁ &&& s.a₁
      let c₃ := c₂ &&& s.a₂
      s := { s with
        b := s.b ||| bit
        a₀ := s.a₀ ^^^ c₀
        a₁ := s.a₁ ^^^ c₁
        a₂ := s.a₂ ^^^ c₂
        a₃ := s.a₃ ^^^ c₃
        colored := s.colored+1 }
      let ge14 := c₀ &&& s.a₁ &&& s.a₂ &&& s.a₃
      if ge14 &&& s.a₀ != 0 then return none
      let mut ne := ge14
      for _ in [0:218] do
        if ne == 0 then break
        let j := firstBit ne
        ne := ne ^^^ j
        let row := ix.rows[j.log2]!
        r := r ||| (row ^^^ (row &&& s.b))
    else return some s
  return none


def tracePop (x : Nat) : Nat :=
  let a := x - ((x >>> 1) &&& 0x5555555555555555555555555555555555555555555555555555555555555555)
  let b := (a &&& 0x3333333333333333333333333333333333333333333333333333333333333333) + ((a >>> 2) &&& 0x3333333333333333333333333333333333333333333333333333333333333333)
  let c := (b + (b >>> 4)) &&& 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  let d := c + (c >>> 8)
  let e := d + (d >>> 16)
  let f := e + (e >>> 32)
  let g := f + (f >>> 64)
  (g + (g >>> 128)) &&& 255

def addRows (ix : Incidence) (unknown rows offset : Nat) (planes : Array Nat) : Array Nat := Id.run do
  let mut active := rows
  let mut values := planes
  for _ in [0:1700] do
    if active == 0 then break
    let row := firstBit active
    active := active ^^^ row
    let mut carry := ix.rows[row.log2]! &&& unknown
    for j in [offset:13] do
      if carry == 0 then break
      let a := values[j]!
      values := values.set! j (a ^^^ carry)
      carry := a &&& carry
  return values

def traceSelect (planes : Array Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, available, offset => (available,offset)
  | i+1, available, offset =>
    let higher := available &&& planes[i]!
    let count := tracePop higher
    if offset < count then traceSelect planes i higher offset
    else traceSelect planes i (available ^^^ higher) (offset-count)

def clearLowest : Nat → Nat → Nat
  | 0, cells => cells
  | k+1, cells => clearLowest k (cells ^^^ firstBit cells)

/-- Rank the free cells by the numbers of active progressions with two or three free terms. -/
def tracePivot (ix : Incidence) (state : FastState) (tables : Array (Array (Nat × Nat × Nat))) (hints : Nat) : Nat × Nat :=
  let available := M ^^^ (state.r ||| state.b)
  let common := state.active &&& state.a₃ &&& state.a₂ &&& (ix.allowedRows ^^^ state.a₁)
  let twos := common &&& state.a₀
  let threes := common ^^^ twos
  let mark := hints % 4096
  let tableIndex : Nat := if twos == 0 then 0 else 1
  let selectedTable := tables[tableIndex]!
  let datum := selectedTable[mark]!
  let tailHints := datum.2.1 * (hints >>> 12) + (mark - datum.2.2)
  let planes := addRows ix available threes 0 (addRows ix available twos 5 (Array.replicate 13 0))
  let finalGroup := traceSelect planes 13 available datum.1
  ((firstBit (clearLowest finalGroup.2 finalGroup.1)).log2,tailHints)

def fillTable (freqs : Array Nat) : Array (Nat × Nat × Nat) := Id.run do
  let mut out := #[]
  for i in [0:freqs.size] do
    let count := freqs[i]!
    let start := out.size
    for _ in [0:count] do out := out.push (i,count,start)
  return out

def traceTables : Array (Array (Nat × Nat × Nat)) := #[fillTable #[65,64,64,58,56,51,48,43,39,37,35,32,30,25,24,21,18,18,16,14,13,12,12,11,11,10,10,11,10,11,11,11,12,12,13,14,15,15,15,17,19,19,21,21,24,24,27,29,31,33,35,39,41,44,47,49,51,55,57,60,58,63,64,65,66,67,65,66,66,67,65,64,63,61,60,59,59,57,54,51,52,49,49,48,45,44,40,40,39,38,35,34,33,32,30,28,28,27,25,23,21,21,20,18,17,16,16,14,14,13,11,11,10,10,9,8,8,7,6,6,5,5,4,4,4,4,3,3,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], fillTable #[1903,295,194,92,81,64,60,54,50,46,42,39,35,31,28,26,23,20,19,16,14,12,11,10,8,7,6,6,5,5,4,4,4,4,4,4,4,4,4,4,5,5,5,5,5,6,6,7,7,8,8,9,9,10,11,11,12,13,13,14,15,15,15,16,17,17,17,17,18,17,17,18,17,17,16,16,16,15,15,15,15,14,13,13,13,12,12,11,11,10,9,9,9,8,7,7,6,6,6,5,5,5,4,4,4,4,4,4,3,3,3,3,3,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]

def traceTree (ix : Incidence) (tables : Array (Array (Nat × Nat × Nat))) :
    Nat → FastState → Nat → Program × Nat
  | 0, _, hints => (doneProgram,hints)
  | depth + 1, state, hints =>
    let (x,rest) := tracePivot ix state tables hints
    let bit := 1 <<< x
    let (l, afterLeft) := match impose ix state bit 0 with
      | none => (doneProgram,rest)
      | some a => traceTree ix tables depth a rest
    let (r, afterRight) := match impose ix state 0 bit with
      | none => (doneProgram,afterLeft)
      | some a => traceTree ix tables depth a afterLeft
    (combinePrograms x l r,afterRight)

abbrev TraceData := (Nat × Nat) × Nat

def unpackTrace (r b hints : Nat) : TraceData :=
  let ix := incidence
  let program := match impose ix { active := ix.allowedRows } r b with
    | none => doneProgram
    | some s => (traceTree ix traceTables 218 s hints).1
  ((r,b),program.value)

theorem certifiedTrace (width rounds height : Nat) (z : TraceData)
    (h : checkBlock 218 width rounds height z.2 z.1 = true := by decide +kernel) :
    ClosedState 218 z.1 := checkBlock_sound (by decide) h

end Green119.Certificate
