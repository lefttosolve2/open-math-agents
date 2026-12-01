import OMAStatements.S_oeis_a311332
import Mathlib

namespace GalCert

structure Tgt where
  r : ℕ
  b : ℕ
  ka : ℕ
  kb : ℕ
  kc : ℕ
  ja : ℕ
  jb : ℕ
  jc : ℕ
  e : ℕ

def Tgt.dflt : Tgt := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

structure Base (m : ℕ) where
  x : ℤ
  y : ℤ
  i : Fin m
  v : ℕ

structure Region (m : ℕ) where
  kind : ℕ
  Tx : ℤ
  Ty : ℤ
  Ux : ℤ
  Uy : ℤ
  tests : List (ℤ × ℤ × ℤ)
  px : ℤ
  py : ℤ
  pc : ℤ
  pM : ℤ
  qx : ℤ
  qy : ℤ
  qc : ℤ
  qM : ℤ
  lT : ℕ
  lU : ℕ
  al : ℕ
  be : ℕ
  outN : ℕ
  predN : ℕ
  bases : List (Base m)

structure Cfg (m : ℕ) where
  adj : Fin m → List (ℤ × ℤ × Fin m)
  x0 : ℤ × ℤ × Fin m
  L : ℕ
  regs : List (Region m)
  r0 : ℕ
  b0 : ℕ

variable {m : ℕ} [NeZero m]

def Base.dflt : Base m := ⟨0, 0, 0, 0⟩
def Region.dflt : Region m := ⟨0, 0, 0, 0, 0, [], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, []⟩
def edflt : ℤ × ℤ × Fin m := (0, 0, 0)

def nbrs (adj : Fin m → List (ℤ × ℤ × Fin m)) (v : ℤ × ℤ × Fin m) : Finset (ℤ × ℤ × Fin m) :=
  ((adj v.2.2).map (fun d => (v.1 + d.1, v.2.1 + d.2.1, d.2.2))).toFinset

def ball (adj : Fin m → List (ℤ × ℤ × Fin m)) (x0 : ℤ × ℤ × Fin m) : ℕ → Finset (ℤ × ℤ × Fin m)
  | 0 => {x0}
  | n + 1 => ball adj x0 n ∪ (ball adj x0 n).biUnion (nbrs adj)

def sh (p d : ℤ × ℤ × Fin m) : ℤ × ℤ × Fin m := (p.1 + d.1, p.2.1 + d.2.1, d.2.2)

namespace Cfg
variable (C : Cfg m)

def reg (r : ℕ) : Region m := C.regs.getD r Region.dflt
def bas (r b : ℕ) : Base m := (C.reg r).bases.getD b Base.dflt

def dec (r b k j : ℕ) : ℤ × ℤ × Fin m :=
  ((C.bas r b).x + (k : ℤ) * (C.reg r).Tx + (j : ℤ) * (C.reg r).Ux,
   (C.bas r b).y + (k : ℤ) * (C.reg r).Ty + (j : ℤ) * (C.reg r).Uy, (C.bas r b).i)

def val (r b k j : ℕ) : ℕ := (C.bas r b).v + (C.reg r).lT * k + (C.reg r).lU * j

def Valid (r b k j : ℕ) : Prop :=
  r < C.regs.length ∧ b < (C.reg r).bases.length ∧ (1 ≤ (C.reg r).kind ∨ k = 0) ∧
    (2 ≤ (C.reg r).kind ∨ j = 0)

def ncases (kind : ℕ) : ℕ := if kind = 0 then 1 else if kind = 1 then 2 else 4

def okOut (R : Region m) (B : Base m) (d : ℤ × ℤ × Fin m) (kk jj : ℕ) (t : Tgt) : Bool :=
  let R' := C.reg t.r
  let B' := C.bas t.r t.b
  decide (t.r < C.regs.length) && decide (t.b < R'.bases.length) &&
  (decide (1 ≤ R'.kind) || (t.ka == 0 && t.kb == 0 && t.kc == 0)) &&
  (decide (2 ≤ R'.kind) || (t.ja == 0 && t.jb == 0 && t.jc == 0)) &&
  decide ((t.ka : ℤ) * R'.Tx + (t.ja : ℤ) * R'.Ux = (kk : ℤ) * R.Tx) &&
  decide ((t.kb : ℤ) * R'.Tx + (t.jb : ℤ) * R'.Ux = (jj : ℤ) * R.Ux) &&
  decide (B'.x + (t.kc : ℤ) * R'.Tx + (t.jc : ℤ) * R'.Ux = B.x + d.1 + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux) &&
  decide ((t.ka : ℤ) * R'.Ty + (t.ja : ℤ) * R'.Uy = (kk : ℤ) * R.Ty) &&
  decide ((t.kb : ℤ) * R'.Ty + (t.jb : ℤ) * R'.Uy = (jj : ℤ) * R.Uy) &&
  decide (B'.y + (t.kc : ℤ) * R'.Ty + (t.jc : ℤ) * R'.Uy = B.y + d.2.1 + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy) &&
  decide (B'.i = d.2.2) &&
  decide (R'.lT * t.ka + R'.lU * t.ja ≤ R.lT * kk) && decide (R'.lT * t.kb + R'.lU * t.jb ≤ R.lU * jj) &&
  decide (B'.v + R'.lT * t.kc + R'.lU * t.jc ≤ B.v + R.lT * kk + R.lU * jj + 1)

def okPred (R : Region m) (B : Base m) (kk jj : ℕ) (t : Tgt) : Bool :=
  let R' := C.reg t.r
  let B' := C.bas t.r t.b
  let d := (C.adj B'.i).getD t.e edflt
  decide (t.r < C.regs.length) && decide (t.b < R'.bases.length) &&
  decide (t.e < (C.adj B'.i).length) &&
  (decide (1 ≤ R'.kind) || (t.ka == 0 && t.kb == 0 && t.kc == 0)) &&
  (decide (2 ≤ R'.kind) || (t.ja == 0 && t.jb == 0 && t.jc == 0)) &&
  decide ((t.ka : ℤ) * R'.Tx + (t.ja : ℤ) * R'.Ux = (kk : ℤ) * R.Tx) &&
  decide ((t.kb : ℤ) * R'.Tx + (t.jb : ℤ) * R'.Ux = (jj : ℤ) * R.Ux) &&
  decide (B'.x + (t.kc : ℤ) * R'.Tx + (t.jc : ℤ) * R'.Ux + d.1 = B.x + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux) &&
  decide ((t.ka : ℤ) * R'.Ty + (t.ja : ℤ) * R'.Uy = (kk : ℤ) * R.Ty) &&
  decide ((t.kb : ℤ) * R'.Ty + (t.jb : ℤ) * R'.Uy = (jj : ℤ) * R.Uy) &&
  decide (B'.y + (t.kc : ℤ) * R'.Ty + (t.jc : ℤ) * R'.Uy + d.2.1 = B.y + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy) &&
  decide (d.2.2 = B.i) &&
  decide (R'.lT * t.ka + R'.lU * t.ja = R.lT * kk) && decide (R'.lT * t.kb + R'.lU * t.jb = R.lU * jj) &&
  decide (B'.v + R'.lT * t.kc + R'.lU * t.jc + 1 = B.v + R.lT * kk + R.lU * jj)

def tst (f : ℤ × ℤ × ℤ) (x y : ℤ) : Prop := f.2.2 ≤ f.1 * x + f.2.1 * y

def okZone (R : Region m) (B : Base m) : Bool :=
  R.tests.all (fun f => decide (f.2.2 ≤ f.1 * B.x + f.2.1 * B.y) &&
    (decide (R.kind = 0) || decide (0 ≤ f.1 * R.Tx + f.2.1 * R.Ty)) &&
    (decide (R.kind ≤ 1) || decide (0 ≤ f.1 * R.Ux + f.2.1 * R.Uy)))

def okCoord (R : Region m) (B : Base m) : Bool :=
  (decide (R.kind = 0) ||
    (decide (R.pc ≤ R.px * B.x + R.py * B.y) && decide (R.px * B.x + R.py * B.y < R.pc + R.pM))) &&
  (decide (R.kind ≤ 1) ||
    (decide (R.qc ≤ R.qx * B.x + R.qy * B.y) && decide (R.qx * B.x + R.qy * B.y < R.qc + R.qM)))

def okRegCoord (R : Region m) : Bool :=
  (decide (R.kind = 0) || (decide (0 < R.pM) && decide (R.px * R.Tx + R.py * R.Ty = R.pM))) &&
  (decide (R.kind ≤ 1) || (decide (R.px * R.Ux + R.py * R.Uy = 0) && decide (0 < R.qM) &&
    decide (R.qx * R.Ux + R.qy * R.Uy = R.qM) && decide (R.qx * R.Tx + R.qy * R.Ty = 0)))

def okCost (L : ℕ) (R : Region m) : Bool :=
  (decide (R.kind = 0) || (decide (0 < R.lT) && decide (L % R.lT = 0))) &&
  (decide (R.kind ≤ 1) || (decide (0 < R.lU) && decide (0 < R.al) && decide (0 < R.be) &&
    decide (R.al * R.lT = R.be * R.lU) && decide (L % (R.al * R.lT) = 0)))

def blt (a b : Base m) : Bool :=
  decide (a.x < b.x) || (decide (a.x = b.x) && (decide (a.y < b.y) ||
    (decide (a.y = b.y) && decide (a.i.val < b.i.val))))

def sortedB : List (Base m) → Bool
  | a :: b :: l => blt a b && sortedB (b :: l)
  | _ => true

def offs (R : Region m) (dx dy : ℤ) : ℕ × ℕ :=
  (if R.kind = 0 then 0 else ((R.px * dx + R.py * dy) / R.pM).toNat,
   if R.kind ≤ 1 then 0 else ((R.qx * dx + R.qy * dy) / R.qM).toNat)

def tgetN (T B k : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight T (Nat.mul B k)) 32767

def ci (k j : ℕ) : ℕ := (if k = 0 then 0 else 1) + (if j = 0 then 0 else 2)
def kkOf (c : ℕ) : ℕ := c % 2
def jjOf (c : ℕ) : ℕ := c / 2

def findOut (R : Region m) (B : Base m) (b e c : ℕ) : Tgt :=
  let kk := kkOf c; let jj := jjOf c
  let d := (C.adj B.i).getD e edflt
  let vx := B.x + d.1 + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux
  let vy := B.y + d.2.1 + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy
  let pk := Nat.land (Nat.shiftRight R.outN (Nat.mul 12
    (Nat.add (Nat.mul (Nat.add (Nat.mul b 6) e) (ncases R.kind)) c))) 4095
  let r2 := Nat.land pk 31
  let b2 := Nat.shiftRight pk 5
  let R2 := C.reg r2
  let kc := if R2.kind = 0 then 0 else ((R2.px * vx + R2.py * vy - R2.pc) / R2.pM).toNat
  let jc := if R2.kind ≤ 1 then 0 else ((R2.qx * vx + R2.qy * vy - R2.qc) / R2.qM).toNat
  let oT := offs R2 ((kk : ℤ) * R.Tx) ((kk : ℤ) * R.Ty)
  let oU := offs R2 ((jj : ℤ) * R.Ux) ((jj : ℤ) * R.Uy)
  ⟨r2, b2, oT.1, oU.1, kc, oT.2, oU.2, jc, 0⟩

def findPred (R : Region m) (B : Base m) (b c : ℕ) : Tgt :=
  let kk := kkOf c; let jj := jjOf c
  let pk := Nat.land (Nat.shiftRight R.predN (Nat.mul 15
    (Nat.add (Nat.mul b (ncases R.kind)) c))) 32767
  let r2 := Nat.land pk 31
  let b2 := Nat.land (Nat.shiftRight pk 5) 127
  let e2 := Nat.shiftRight pk 12
  let R2 := C.reg r2
  let B2 := C.bas r2 b2
  let dr := (C.adj B2.i).getD e2 edflt
  let vx := B.x + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux - dr.1
  let vy := B.y + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy - dr.2.1
  let kc := if R2.kind = 0 then 0 else ((R2.px * vx + R2.py * vy - R2.pc) / R2.pM).toNat
  let jc := if R2.kind ≤ 1 then 0 else ((R2.qx * vx + R2.qy * vy - R2.qc) / R2.qM).toNat
  let oT := offs R2 ((kk : ℤ) * R.Tx) ((kk : ℤ) * R.Ty)
  let oU := offs R2 ((jj : ℤ) * R.Ux) ((jj : ℤ) * R.Uy)
  ⟨r2, b2, oT.1, oU.1, kc, oT.2, oU.2, jc, e2⟩

def okBase (r b : ℕ) : Bool :=
  let R := C.reg r
  let B := C.bas r b
  okZone R B && okCoord R B && decide (R.kind ≤ 2) &&
  (!decide (B.v = 0) || decide (C.dec r b 0 0 = C.x0)) &&
  (List.range (C.adj B.i).length).all (fun e => (List.range (ncases R.kind)).all (fun c =>
    C.okOut R B ((C.adj B.i).getD e edflt) (kkOf c) (jjOf c) (C.findOut R B b e c))) &&
  (List.range (ncases R.kind)).all (fun c =>
    (decide (kkOf c = 0 ∧ jjOf c = 0 ∧ B.v = 0)) ||
      C.okPred R B (kkOf c) (jjOf c) (C.findPred R B b c))

def lin3 (m1 m2 m3 : ℤ) (u v w : ℤ × ℤ × ℤ) : Bool :=
  decide (0 ≤ m1 ∧ 0 ≤ m2 ∧ 0 ≤ m3 ∧
    m1 * u.1 + m2 * v.1 + m3 * w.1 = 0 ∧
    m1 * u.2.1 + m2 * v.2.1 + m3 * w.2.1 = 0 ∧
    0 < m1 * u.2.2 + m2 * v.2.2 + m3 * w.2.2)

def pairC (u v : ℤ × ℤ × ℤ) : Bool :=
  lin3 ((v.1.natAbs + v.2.1.natAbs : ℤ) + if u.1 = 0 ∧ u.2.1 = 0 then 1 else 0)
    (u.1.natAbs + u.2.1.natAbs) 0 u v u

def triC (sg : ℤ) (u v w : ℤ × ℤ × ℤ) : Bool :=
  lin3 (sg * (v.1 * w.2.1 - v.2.1 * w.1)) (sg * (w.1 * u.2.1 - w.2.1 * u.1))
    (sg * (u.1 * v.2.1 - u.2.1 * v.1)) u v w

def hasCert (r1 r2 : ℕ) : Bool :=
  let p := (C.reg r1).tests ++ (C.reg r2).tests
  p.any (fun u => p.any (fun v => pairC u v ||
    p.any (fun w => triC 1 u v w || triC (-1) u v w)))

def check : Bool :=
  decide (0 < C.L) &&
  decide (C.r0 < C.regs.length) && decide (C.b0 < (C.reg C.r0).bases.length) &&
  decide ((C.bas C.r0 C.b0).v = 0) && decide (C.dec C.r0 C.b0 0 0 = C.x0) &&
  (List.range C.regs.length).all (fun r => okRegCoord (C.reg r) && okCost C.L (C.reg r) && sortedB (C.reg r).bases &&
    (List.range (C.reg r).bases.length).all (fun b => C.okBase r b)) &&
  (List.range C.regs.length).all (fun r1 => (List.range C.regs.length).all (fun r2 =>
    decide (r1 = r2) || C.hasCert r1 r2))

end Cfg
end GalCert
namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] (C : Cfg m)

theorem all_range {p : ℕ → Bool} {n : ℕ} (h : (List.range n).all p = true) {i : ℕ} (hi : i < n) :
    p i = true := by
  rw [List.all_eq_true] at h
  exact h i (List.mem_range.mpr hi)

theorem kk_ci (k j : ℕ) : kkOf (ci k j) = if k = 0 then 0 else 1 := by
  unfold kkOf ci; split_ifs <;> simp_all

theorem jj_ci (k j : ℕ) : jjOf (ci k j) = if j = 0 then 0 else 1 := by
  unfold jjOf ci; split_ifs <;> simp_all

theorem ci_lt {K k j : ℕ} (hK : K ≤ 2) (h1 : 1 ≤ K ∨ k = 0) (h2 : 2 ≤ K ∨ j = 0) :
    ci k j < ncases K := by
  unfold ci ncases; split_ifs <;> omega

theorem kk_eq (k : ℕ) : ((k : ℤ)) = ((if k = 0 then 0 else 1 : ℕ) : ℤ) * ((k - 1 : ℕ) : ℤ) +
    ((if k = 0 then 0 else 1 : ℕ) : ℤ) := by
  split_ifs with h
  · simp [h]
  · have : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr h
    push_cast [Nat.cast_sub this]; ring

theorem kk_eqN (k : ℕ) : k = (if k = 0 then 0 else 1) * (k - 1) + (if k = 0 then 0 else 1) := by
  split_ifs with h <;> omega

theorem aff_le {vB vB' a b a' b' ka kb kc ja jb jc kk jj K1 J1 : ℕ} (h1 : a' * ka + b' * ja ≤ a * kk)
    (h2 : a' * kb + b' * jb ≤ b * jj) (h3 : vB' + a' * kc + b' * jc ≤ vB + a * kk + b * jj + 1) :
    vB' + a' * (ka * K1 + kb * J1 + kc) + b' * (ja * K1 + jb * J1 + jc) ≤
      vB + a * (kk * K1 + kk) + b * (jj * J1 + jj) + 1 := by
  have e1 : vB' + a' * (ka * K1 + kb * J1 + kc) + b' * (ja * K1 + jb * J1 + jc) =
      (vB' + a' * kc + b' * jc) + K1 * (a' * ka + b' * ja) + J1 * (a' * kb + b' * jb) := by ring
  have e2 : vB + a * (kk * K1 + kk) + b * (jj * J1 + jj) + 1 =
      (vB + a * kk + b * jj + 1) + K1 * (a * kk) + J1 * (b * jj) := by ring
  rw [e1, e2]
  exact Nat.add_le_add (Nat.add_le_add h3 (Nat.mul_le_mul_left _ h1)) (Nat.mul_le_mul_left _ h2)

theorem aff_eq {vB vB' a b a' b' ka kb kc ja jb jc kk jj K1 J1 : ℕ} (h1 : a' * ka + b' * ja = a * kk)
    (h2 : a' * kb + b' * jb = b * jj) (h3 : vB' + a' * kc + b' * jc + 1 = vB + a * kk + b * jj) :
    vB' + a' * (ka * K1 + kb * J1 + kc) + b' * (ja * K1 + jb * J1 + jc) + 1 =
      vB + a * (kk * K1 + kk) + b * (jj * J1 + jj) := by
  have e1 : vB' + a' * (ka * K1 + kb * J1 + kc) + b' * (ja * K1 + jb * J1 + jc) + 1 =
      (vB' + a' * kc + b' * jc + 1) + K1 * (a' * ka + b' * ja) + J1 * (a' * kb + b' * jb) := by ring
  have e2 : vB + a * (kk * K1 + kk) + b * (jj * J1 + jj) =
      (vB + a * kk + b * jj) + K1 * (a * kk) + J1 * (b * jj) := by ring
  rw [e1, e2, h1, h2, h3]

structure Facts (C : Cfg m) : Prop where
  Lpos : 0 < C.L
  r0 : C.r0 < C.regs.length
  b0 : C.b0 < (C.reg C.r0).bases.length
  v0 : (C.bas C.r0 C.b0).v = 0
  d0 : C.dec C.r0 C.b0 0 0 = C.x0
  reg : ∀ r < C.regs.length, okRegCoord (C.reg r) = true
  cost : ∀ r < C.regs.length, okCost C.L (C.reg r) = true
  sorted : ∀ r < C.regs.length, sortedB (C.reg r).bases = true
  base : ∀ r < C.regs.length, ∀ b < (C.reg r).bases.length, C.okBase r b = true
  cert : ∀ r1 < C.regs.length, ∀ r2 < C.regs.length, r1 ≠ r2 → C.hasCert r1 r2 = true

theorem facts (hc : C.check = true) : Facts C := by
  unfold check at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hc
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    have := all_range h6 hr
    simp only [Bool.and_eq_true] at this
    exact this.1.1.1
  · intro r hr
    have := all_range h6 hr
    simp only [Bool.and_eq_true] at this
    exact this.1.1.2
  · intro r hr
    have := all_range h6 hr
    simp only [Bool.and_eq_true] at this
    exact this.1.2
  · intro r hr b hb
    have := all_range h6 hr
    simp only [Bool.and_eq_true] at this
    exact all_range this.2 hb
  · intro r1 h1' r2 h2' hne
    have := all_range (all_range h7 h1') h2'
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    exact this.resolve_left hne

section
variable {C}

theorem okBase_parts {r b : ℕ} (h : C.okBase r b = true) :
    okZone (C.reg r) (C.bas r b) = true ∧ okCoord (C.reg r) (C.bas r b) = true ∧ (C.reg r).kind ≤ 2 ∧
    ((C.bas r b).v = 0 → C.dec r b 0 0 = C.x0) ∧
    (∀ e < (C.adj (C.bas r b).i).length, ∀ c < ncases (C.reg r).kind,
      C.okOut (C.reg r) (C.bas r b) ((C.adj (C.bas r b).i).getD e edflt) (kkOf c) (jjOf c)
        (C.findOut (C.reg r) (C.bas r b) b e c) = true) ∧
    (∀ c < ncases (C.reg r).kind, (kkOf c = 0 ∧ jjOf c = 0 ∧ (C.bas r b).v = 0) ∨
      C.okPred (C.reg r) (C.bas r b) (kkOf c) (jjOf c)
        (C.findPred (C.reg r) (C.bas r b) b c) = true) ∧
    True := by
  unfold okBase at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨hz, hco⟩, hk⟩, h0⟩, ho⟩, hp⟩ := h
  refine ⟨hz, hco, hk, ?_, ?_, ?_, ?_⟩
  · intro hv; rcases h0 with h0 | h0
    · exact absurd hv h0
    · exact h0
  · intro e he c hc
    exact all_range (all_range ho he) hc
  · intro c hc
    have := all_range hp hc
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    exact this
  · trivial

theorem blt_trans {a b c : Base m} (h1 : blt a b = true) (h2 : blt b c = true) : blt a c = true := by
  unfold blt at *
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at *
  omega

theorem blt_ne {a b : Base m} (h : blt a b = true) (hx : a.x = b.x) (hy : a.y = b.y) (hi : a.i = b.i) :
    False := by
  have hv : a.i.val = b.i.val := by rw [hi]
  unfold blt at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

theorem sortedB_pairwise : ∀ l : List (Base m), sortedB l = true → l.Pairwise (fun a b => blt a b = true)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
    have h' : blt a b = true ∧ sortedB (b :: l) = true := by simpa [sortedB] using h
    have ih := sortedB_pairwise (b :: l) h'.2
    refine List.Pairwise.cons ?_ ih
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h'.1
    · exact blt_trans h'.1 (List.rel_of_pairwise_cons ih hc)

theorem out_sound (hc : C.check = true) {r b k j : ℕ} (hv : C.Valid r b k j) {e : ℕ}
    (he : e < (C.adj (C.bas r b).i).length) :
    ∃ r' b' k' j', C.Valid r' b' k' j' ∧
      C.dec r' b' k' j' = sh (C.dec r b k j) ((C.adj (C.bas r b).i).getD e edflt) ∧
      C.val r' b' k' j' ≤ C.val r b k j + 1 := by
  obtain ⟨hr, hb, hk1, hj1⟩ := hv
  have F := facts C hc
  obtain ⟨-, -, hK, -, ho, -, -⟩ := okBase_parts (F.base r hr b hb)
  have hci := ci_lt hK hk1 hj1
  have h := ho e he (ci k j) hci
  generalize C.findOut (C.reg r) (C.bas r b) b e (ci k j) = t at h
  set d := (C.adj (C.bas r b).i).getD e edflt
  rw [kk_ci, jj_ci] at h
  unfold okOut at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr', hb'⟩, hK1⟩, hK2⟩, ex1⟩, ex2⟩, ex3⟩, ey1⟩, ey2⟩, ey3⟩, hi⟩, hv1⟩, hv2⟩, hv3⟩ := h
  refine ⟨t.r, t.b, t.ka * (k - 1) + t.kb * (j - 1) + t.kc, t.ja * (k - 1) + t.jb * (j - 1) + t.jc,
    ⟨hr', hb', ?_, ?_⟩, ?_, ?_⟩
  · obtain h | h := hK1
    · exact Or.inl h
    · right; rw [h.1.1, h.1.2, h.2]; simp
  · obtain h | h := hK2
    · exact Or.inl h
    · right; rw [h.1.1, h.1.2, h.2]; simp
  · have ek := kk_eq k
    have ej := kk_eq j
    set kk := (if k = 0 then 0 else 1 : ℕ)
    set jj := (if j = 0 then 0 else 1 : ℕ)
    unfold dec sh
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only
      push_cast
      rw [ek, ej]
      linear_combination ex3 + ((k - 1 : ℕ) : ℤ) * ex1 + ((j - 1 : ℕ) : ℤ) * ex2
    · simp only
      push_cast
      rw [ek, ej]
      linear_combination ey3 + ((k - 1 : ℕ) : ℤ) * ey1 + ((j - 1 : ℕ) : ℤ) * ey2
    · exact hi
  · have ek := kk_eqN k
    have ej := kk_eqN j
    set kk := (if k = 0 then 0 else 1 : ℕ)
    set jj := (if j = 0 then 0 else 1 : ℕ)
    unfold val
    have := aff_le (K1 := k - 1) (J1 := j - 1) hv1 hv2 hv3
    rw [← ek, ← ej] at this
    exact this

theorem pred_sound (hc : C.check = true) {r b k j : ℕ} (hv : C.Valid r b k j)
    (hpos : 0 < C.val r b k j) :
    ∃ r' b' k' j', C.Valid r' b' k' j' ∧ C.val r' b' k' j' + 1 = C.val r b k j ∧
      C.dec r b k j ∈ nbrs C.adj (C.dec r' b' k' j') := by
  obtain ⟨hr, hb, hk1, hj1⟩ := hv
  have F := facts C hc
  obtain ⟨-, -, hK, -, -, hp, -⟩ := okBase_parts (F.base r hr b hb)
  have hci := ci_lt hK hk1 hj1
  have h := hp (ci k j) hci
  generalize C.findPred (C.reg r) (C.bas r b) b (ci k j) = t at h
  rw [kk_ci, jj_ci] at h
  rcases h with ⟨h1, h2, h3⟩ | h
  · exfalso
    unfold val at hpos
    split_ifs at h1 h2 with hk0 hj0 <;> simp_all
  unfold okPred at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr', hb'⟩, he⟩, hK1⟩, hK2⟩, ex1⟩, ex2⟩, ex3⟩, ey1⟩, ey2⟩, ey3⟩, hi⟩, hv1⟩, hv2⟩, hv3⟩ := h
  refine ⟨t.r, t.b, t.ka * (k - 1) + t.kb * (j - 1) + t.kc, t.ja * (k - 1) + t.jb * (j - 1) + t.jc,
    ⟨hr', hb', ?_, ?_⟩, ?_, ?_⟩
  · obtain h | h := hK1
    · exact Or.inl h
    · right; rw [h.1.1, h.1.2, h.2]; simp
  · obtain h | h := hK2
    · exact Or.inl h
    · right; rw [h.1.1, h.1.2, h.2]; simp
  · have ek := kk_eqN k
    have ej := kk_eqN j
    set kk := (if k = 0 then 0 else 1 : ℕ)
    set jj := (if j = 0 then 0 else 1 : ℕ)
    unfold val
    have := aff_eq (K1 := k - 1) (J1 := j - 1) hv1 hv2 hv3
    rw [← ek, ← ej] at this
    exact this
  · unfold nbrs
    rw [List.mem_toFinset, List.mem_map]
    refine ⟨(C.adj (C.bas t.r t.b).i).getD t.e edflt, ?_, ?_⟩
    · rw [List.getD_eq_getElem _ _ he]; exact List.getElem_mem he
    · have ek := kk_eq k
      have ej := kk_eq j
      set kk := (if k = 0 then 0 else 1 : ℕ)
      set jj := (if j = 0 then 0 else 1 : ℕ)
      unfold dec
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only
        push_cast
        rw [ek, ej]
        linear_combination ex3 + ((k - 1 : ℕ) : ℤ) * ex1 + ((j - 1 : ℕ) : ℤ) * ex2
      · simp only
        push_cast
        rw [ek, ej]
        linear_combination ey3 + ((k - 1 : ℕ) : ℤ) * ey1 + ((j - 1 : ℕ) : ℤ) * ey2
      · exact hi

end
end Cfg
end GalCert
namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

theorem zone_sound (hc : C.check = true) {r b k j : ℕ} (hv : C.Valid r b k j) :
    ∀ f ∈ (C.reg r).tests, f.2.2 ≤ f.1 * (C.dec r b k j).1 + f.2.1 * (C.dec r b k j).2.1 := by
  obtain ⟨hr, hb, hk1, hj1⟩ := hv
  have F := facts C hc
  obtain ⟨hz, -, -, -, -, -, -⟩ := okBase_parts (F.base r hr b hb)
  intro f hf
  unfold okZone at hz
  rw [List.all_eq_true] at hz
  have h := hz f hf
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have t1 : 0 ≤ (k : ℤ) * (f.1 * (C.reg r).Tx + f.2.1 * (C.reg r).Ty) := by
    rcases h1 with h1 | h1
    · rcases hk1 with h | h
      · omega
      · simp [h]
    · exact mul_nonneg (by positivity) h1
  have t2 : 0 ≤ (j : ℤ) * (f.1 * (C.reg r).Ux + f.2.1 * (C.reg r).Uy) := by
    rcases h2 with h2 | h2
    · rcases hj1 with h | h
      · omega
      · simp [h]
    · exact mul_nonneg (by positivity) h2
  unfold dec
  linarith

theorem lin3_contra {x y m1 m2 m3 : ℤ} {u v w : ℤ × ℤ × ℤ} (h : lin3 m1 m2 m3 u v w = true)
    (hu : u.2.2 ≤ u.1 * x + u.2.1 * y) (hv : v.2.2 ≤ v.1 * x + v.2.1 * y)
    (hw : w.2.2 ≤ w.1 * x + w.2.1 * y) : False := by
  unfold lin3 at h
  simp only [decide_eq_true_eq] at h
  obtain ⟨hm1, hm2, hm3, hx, hy, hp⟩ := h
  have e1 := mul_le_mul_of_nonneg_left hu hm1
  have e2 := mul_le_mul_of_nonneg_left hv hm2
  have e3 := mul_le_mul_of_nonneg_left hw hm3
  have hxy : m1 * (u.1 * x + u.2.1 * y) + m2 * (v.1 * x + v.2.1 * y) +
      m3 * (w.1 * x + w.2.1 * y) = 0 := by linear_combination x * hx + y * hy
  linarith

theorem no_two_zones (hc : C.check = true) {r1 r2 : ℕ} (h1 : r1 < C.regs.length)
    (h2 : r2 < C.regs.length) (hne : r1 ≠ r2) (x y : ℤ)
    (z1 : ∀ f ∈ (C.reg r1).tests, f.2.2 ≤ f.1 * x + f.2.1 * y)
    (z2 : ∀ f ∈ (C.reg r2).tests, f.2.2 ≤ f.1 * x + f.2.1 * y) : False := by
  have hh := (facts C hc).cert r1 h1 r2 h2 hne
  have zp : ∀ f ∈ (C.reg r1).tests ++ (C.reg r2).tests, f.2.2 ≤ f.1 * x + f.2.1 * y := by
    intro f hf; rcases List.mem_append.mp hf with h | h; exacts [z1 f h, z2 f h]
  unfold hasCert at hh
  simp only [List.any_eq_true, Bool.or_eq_true] at hh
  obtain ⟨u, hu, v, hv, hp | ⟨w, hw, ht1 | ht2⟩⟩ := hh
  · exact lin3_contra hp (zp u hu) (zp v hv) (zp u hu)
  · exact lin3_contra ht1 (zp u hu) (zp v hv) (zp w hw)
  · exact lin3_contra ht2 (zp u hu) (zp v hv) (zp w hw)

theorem coord_unique {a a' c M : ℤ} {k k' : ℕ} (hM : 0 < M) (ha : c ≤ a) (ha' : a < c + M)
    (hb : c ≤ a') (hb' : a' < c + M) (h : a + k * M = a' + k' * M) : k = k' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · have : (k : ℤ) + 1 ≤ k' := by exact_mod_cast hl
    nlinarith
  · have : (k' : ℤ) + 1 ≤ k := by exact_mod_cast hl
    nlinarith

theorem distinct_idx (hc : C.check = true) {r b b2 : ℕ} (hr : r < C.regs.length)
    (hb : b < (C.reg r).bases.length) (hb2 : b2 < (C.reg r).bases.length)
    (hx : (C.bas r b2).x = (C.bas r b).x) (hy : (C.bas r b2).y = (C.bas r b).y)
    (hi : (C.bas r b2).i = (C.bas r b).i) : b2 = b := by
  have hp := sortedB_pairwise _ ((facts C hc).sorted r hr)
  rw [List.pairwise_iff_getElem] at hp
  unfold bas at hx hy hi
  rw [List.getD_eq_getElem _ _ hb, List.getD_eq_getElem _ _ hb2] at hx hy hi
  rcases Nat.lt_trichotomy b2 b with h | h | h
  · exact (blt_ne (hp b2 b hb2 hb h) hx hy hi).elim
  · exact h
  · exact (blt_ne (hp b b2 hb hb2 h) hx.symm hy.symm hi.symm).elim

theorem dec_inj (hc : C.check = true) {r b k j r' b' k' j' : ℕ} (hv : C.Valid r b k j)
    (hv' : C.Valid r' b' k' j') (h : C.dec r b k j = C.dec r' b' k' j') :
    r = r' ∧ b = b' ∧ k = k' ∧ j = j' := by
  have F := facts C hc
  by_cases hr : r = r'
  · subst hr
    refine ⟨rfl, ?_⟩
    obtain ⟨hr, hb, hk1, hj1⟩ := hv
    obtain ⟨-, hb', hk1', hj1'⟩ := hv'
    obtain ⟨-, hco, hK, -, -, -, -⟩ := okBase_parts (F.base r hr b hb)
    obtain ⟨-, hco', -, -, -, -, -⟩ := okBase_parts (F.base r hr b' hb')
    have hrc := F.reg r hr
    unfold okRegCoord at hrc
    unfold okCoord at hco hco'
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hrc hco hco'
    unfold dec at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hx, hy, hi⟩ := h
    have hkk : k = k' := by
      rcases hrc.1 with h0 | ⟨hM, hT⟩
      · rcases hk1 with h | h
        · omega
        · rcases hk1' with h' | h'
          · omega
          · omega
      · rcases hco.1 with h0 | ⟨p1, p2⟩
        · omega
        rcases hco'.1 with h0 | ⟨q1, q2⟩
        · omega
        have hU : (j : ℤ) * ((C.reg r).px * (C.reg r).Ux + (C.reg r).py * (C.reg r).Uy) =
            (j' : ℤ) * ((C.reg r).px * (C.reg r).Ux + (C.reg r).py * (C.reg r).Uy) := by
          rcases hrc.2 with h2 | ⟨⟨⟨hU0, -⟩, -⟩, -⟩
          · rcases hj1 with h | h
            · omega
            rcases hj1' with h' | h'
            · omega
            simp [h, h']
          · rw [hU0]; simp
        refine coord_unique hM p1 p2 q1 q2 ?_
        rw [← hT]
        have := congrArg (fun z => (C.reg r).px * z) hx
        have h2 := congrArg (fun z => (C.reg r).py * z) hy
        linear_combination this + h2 - hU
    subst hkk
    have hjj : j = j' := by
      rcases hrc.2 with h0 | ⟨⟨⟨hU0, hM⟩, hQ⟩, hT0⟩
      · rcases hj1 with h | h
        · omega
        · rcases hj1' with h' | h'
          · omega
          · omega
      · rcases hco.2 with h0 | ⟨p1, p2⟩
        · omega
        rcases hco'.2 with h0 | ⟨q1, q2⟩
        · omega
        refine coord_unique hM p1 p2 q1 q2 ?_
        rw [← hQ]
        have := congrArg (fun z => (C.reg r).qx * z) hx
        have h2 := congrArg (fun z => (C.reg r).qy * z) hy
        linear_combination this + h2 - (k : ℤ) * hT0 + (k : ℤ) * hT0
    subst hjj
    refine ⟨?_, rfl, rfl⟩
    exact (distinct_idx hc hr hb hb' (by linarith) (by linarith) hi.symm).symm
  · exfalso
    have z1 := zone_sound hc hv
    have z2 := zone_sound hc hv'
    rw [← h] at z2
    exact no_two_zones hc hv.1 hv'.1 hr _ _ z1 z2

theorem cost_parts {L : ℕ} {R : Region m} (h : okCost L R = true) :
    (R.kind = 0 ∨ (0 < R.lT ∧ L % R.lT = 0)) ∧
    (R.kind ≤ 1 ∨ (0 < R.lU ∧ 0 < R.al ∧ 0 < R.be ∧ R.al * R.lT = R.be * R.lU ∧
      L % (R.al * R.lT) = 0)) := by
  unfold okCost at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  tauto

theorem cost_of (hc : C.check = true) (r : ℕ) : okCost C.L (C.reg r) = true := by
  rcases Nat.lt_or_ge r C.regs.length with h | h
  · exact (facts C hc).cost r h
  · have e : C.reg r = Region.dflt := by unfold reg; exact List.getD_eq_default _ _ h
    rw [e]
    simp [okCost, Region.dflt]

theorem val_zero (hc : C.check = true) {r b k j : ℕ} (hv : C.Valid r b k j)
    (h0 : C.val r b k j = 0) : C.dec r b k j = C.x0 := by
  have F := facts C hc
  obtain ⟨hr, hb, hk1, hj1⟩ := hv
  obtain ⟨-, -, -, hz, -, -, -⟩ := okBase_parts (F.base r hr b hb)
  obtain ⟨c1, c2⟩ := cost_parts (cost_of hc r)
  unfold val at h0
  have hv0 : (C.bas r b).v = 0 := by omega
  have hk : k = 0 := by
    rcases hk1 with h | h
    · rcases c1 with h' | ⟨h', -⟩
      · omega
      · have e : (C.reg r).lT * k = 0 := by omega
        rcases Nat.mul_eq_zero.mp e with h'' | h''
        · omega
        · exact h''
    · exact h
  have hj : j = 0 := by
    rcases hj1 with h | h
    · rcases c2 with h' | ⟨h', -⟩
      · omega
      · have e : (C.reg r).lU * j = 0 := by omega
        rcases Nat.mul_eq_zero.mp e with h'' | h''
        · omega
        · exact h''
    · exact h
  subst hk hj
  exact hz hv0

theorem mem_nbrs {adj : Fin m → List (ℤ × ℤ × Fin m)} {x y : ℤ × ℤ × Fin m} :
    y ∈ nbrs adj x ↔ ∃ e < (adj x.2.2).length, y = sh x ((adj x.2.2).getD e edflt) := by
  unfold nbrs sh
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨e, he, rfl⟩ := List.getElem_of_mem hd
    exact ⟨e, he, by rw [List.getD_eq_getElem _ _ he]⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨_, by rw [List.getD_eq_getElem _ _ he]; exact List.getElem_mem he, rfl⟩

theorem ball_iff (hc : C.check = true) (n : ℕ) (x : ℤ × ℤ × Fin m) :
    x ∈ ball C.adj C.x0 n ↔ ∃ r b k j, C.Valid r b k j ∧ C.val r b k j ≤ n ∧ C.dec r b k j = x := by
  have F := facts C hc
  induction n generalizing x with
  | zero =>
    simp only [ball, Finset.mem_singleton, Nat.le_zero]
    constructor
    · rintro rfl
      refine ⟨C.r0, C.b0, 0, 0, ⟨F.r0, F.b0, Or.inr rfl, Or.inr rfl⟩, ?_, F.d0⟩
      unfold val; rw [F.v0]; simp
    · rintro ⟨r, b, k, j, hv, h0, rfl⟩
      exact val_zero hc hv h0
  | succ n ih =>
    simp only [ball, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro (h | ⟨z, hz, hxz⟩)
      · obtain ⟨r, b, k, j, hv, hle, hd⟩ := (ih x).mp h
        exact ⟨r, b, k, j, hv, by omega, hd⟩
      · obtain ⟨r, b, k, j, hv, hle, rfl⟩ := (ih z).mp hz
        obtain ⟨e, he, rfl⟩ := mem_nbrs.mp hxz
        have he' : e < (C.adj (C.bas r b).i).length := he
        obtain ⟨r', b', k', j', hv', hd', hval⟩ := out_sound hc hv he'
        exact ⟨r', b', k', j', hv', by omega, hd'⟩
    · rintro ⟨r, b, k, j, hv, hle, rfl⟩
      rcases Nat.lt_or_ge n (C.val r b k j) with hlt | hge
      · right
        obtain ⟨r', b', k', j', hv', hval, hmem⟩ := pred_sound hc hv (by omega)
        exact ⟨C.dec r' b' k' j', (ih _).mpr ⟨r', b', k', j', hv', by omega, rfl⟩, hmem⟩
      · left
        exact (ih _).mpr ⟨r, b, k, j, hv, hge, rfl⟩

end Cfg
end GalCert
namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m]

def gcnt (M w n : ℕ) : ℕ := if w ≤ n ∧ M ∣ (n - w) then (n - w) / M + 1 else 0

def pcB (R : Region m) (B : Base m) (n : ℕ) : ℕ :=
  if R.kind = 0 then (if B.v = n then 1 else 0)
  else if R.kind = 1 then
    (if B.v ≤ n ∧ R.lT ∣ (n - B.v) then 1 else 0)
  else ((List.range R.al).map (fun ρ => ((List.range R.be).map (fun σ =>
    gcnt (R.al * R.lT) (B.v + R.lT * ρ + R.lU * σ) n)).sum)).sum

def pcard (C : Cfg m) (r b n : ℕ) : ℕ := pcB (C.reg r) (C.bas r b) n

def A (C : Cfg m) (n : ℕ) : ℕ :=
  ((List.range C.regs.length).map (fun r =>
    ((List.range (C.reg r).bases.length).map (fun b => C.pcard r b n)).sum)).sum

def Af (C : Cfg m) (n : ℕ) : ℕ :=
  (C.regs.map (fun R => (R.bases.map (fun B => pcB R B n)).sum)).sum

theorem map_range_getD {α β : Type} (l : List α) (d : α) (f : α → β) :
    (List.range l.length).map (fun i => f (l.getD i d)) = l.map f := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have h3 : i < l.length := by simpa using h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ h3]

theorem Af_eq (C : Cfg m) (n : ℕ) : C.Af n = C.A n := by
  unfold Af A pcard bas reg
  rw [← map_range_getD C.regs Region.dflt]
  congr 1
  apply List.map_congr_left
  intro r _
  try dsimp only
  rw [← map_range_getD (C.regs.getD r Region.dflt).bases Base.dflt]

def sub (C : Cfg m) (r b n ρ σ : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  if (C.bas r b).v + (C.reg r).lT * ρ + (C.reg r).lU * σ ≤ n ∧
      (C.reg r).al * (C.reg r).lT ∣ (n - ((C.bas r b).v + (C.reg r).lT * ρ + (C.reg r).lU * σ)) then
    (Finset.HasAntidiagonal.antidiagonal ((n - ((C.bas r b).v + (C.reg r).lT * ρ + (C.reg r).lU * σ)) /
      ((C.reg r).al * (C.reg r).lT)) : Finset (ℕ × ℕ)).image
      (fun p => (r, b, (C.reg r).al * p.1 + ρ, (C.reg r).be * p.2 + σ))
  else ∅

def piece (C : Cfg m) (r b n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  if (C.reg r).kind = 0 then (if (C.bas r b).v = n then {(r, b, 0, 0)} else ∅)
  else if (C.reg r).kind = 1 then
    (if (C.bas r b).v ≤ n ∧ (C.reg r).lT ∣ (n - (C.bas r b).v) then
      {(r, b, (n - (C.bas r b).v) / (C.reg r).lT, 0)} else ∅)
  else (Finset.range (C.reg r).al).biUnion fun ρ => (Finset.range (C.reg r).be).biUnion fun σ =>
    C.sub r b n ρ σ

def Sph (C : Cfg m) (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range C.regs.length).biUnion fun r =>
    (Finset.range (C.reg r).bases.length).biUnion fun b => C.piece r b n

def vtop (C : Cfg m) (r b : ℕ) : ℕ :=
  if (C.reg r).kind ≤ 1 then (C.bas r b).v
  else (C.bas r b).v + (C.reg r).lT * ((C.reg r).al - 1) + (C.reg r).lU * ((C.reg r).be - 1)

variable {C : Cfg m}

theorem val_iff {v L s n : ℕ} (hL : 0 < L) :
    v + L * s = n ↔ v ≤ n ∧ L ∣ (n - v) ∧ s = (n - v) / L := by
  constructor
  · rintro rfl
    refine ⟨by omega, ⟨s, by omega⟩, ?_⟩
    rw [show v + L * s - v = L * s by omega, Nat.mul_div_cancel_left _ hL]
  · rintro ⟨h1, h2, rfl⟩
    rw [Nat.mul_div_cancel' h2]; omega

theorem split_val {lT lU al be v k j : ℕ} (hM : al * lT = be * lU) :
    v + lT * k + lU * j = (v + lT * (k % al) + lU * (j % be)) + al * lT * (k / al + j / be) := by
  have e1 : lT * k = lT * (k % al) + al * lT * (k / al) := by
    conv_lhs => rw [← Nat.mod_add_div k al]
    ring
  have e2 : lU * j = lU * (j % be) + al * lT * (j / be) := by
    conv_lhs => rw [← Nat.mod_add_div j be]
    rw [hM]; ring
  rw [e1, e2]; ring

theorem arith_fwd {v lT lU al be ρ σ p1 p2 n : ℕ} (hM : al * lT = be * lU) (hMp : 0 < al * lT)
    (hw : v + lT * ρ + lU * σ ≤ n ∧ al * lT ∣ n - (v + lT * ρ + lU * σ))
    (hp : p1 + p2 = (n - (v + lT * ρ + lU * σ)) / (al * lT)) :
    v + lT * (al * p1 + ρ) + lU * (be * p2 + σ) = n := by
  have h2 : lU * (be * p2) = al * lT * p2 := by rw [hM]; ring
  have e : v + lT * (al * p1 + ρ) + lU * (be * p2 + σ) =
      (v + lT * ρ + lU * σ) + al * lT * (p1 + p2) := by
    calc v + lT * (al * p1 + ρ) + lU * (be * p2 + σ)
        = (v + lT * ρ + lU * σ) + al * lT * p1 + lU * (be * p2) := by ring
      _ = (v + lT * ρ + lU * σ) + al * lT * (p1 + p2) := by rw [h2]; ring
  rw [e]
  exact (val_iff hMp).mpr ⟨hw.1, hw.2, hp⟩

theorem kind2_facts (hc : C.check = true) {r : ℕ} (h0 : ¬ (C.reg r).kind = 0) (h1 : ¬ (C.reg r).kind = 1) :
    0 < (C.reg r).lT ∧ 0 < (C.reg r).al ∧ 0 < (C.reg r).be ∧
      (C.reg r).al * (C.reg r).lT = (C.reg r).be * (C.reg r).lU ∧ C.L % ((C.reg r).al * (C.reg r).lT) = 0 := by
  obtain ⟨c1, c2⟩ := cost_parts (cost_of hc r)
  rcases c1 with h | ⟨hT, -⟩
  · exact absurd h h0
  rcases c2 with h | ⟨-, ha, hb, hM, hL⟩
  · omega
  exact ⟨hT, ha, hb, hM, hL⟩

theorem kind1_facts (hc : C.check = true) {r : ℕ} (h0 : ¬ (C.reg r).kind = 0) :
    0 < (C.reg r).lT ∧ C.L % (C.reg r).lT = 0 := by
  obtain ⟨c1, -⟩ := cost_parts (cost_of hc r)
  rcases c1 with h | h
  · exact absurd h h0
  · exact h

theorem mem_piece (hc : C.check = true) {r b n r' b' k j : ℕ} :
    (r', b', k, j) ∈ C.piece r b n ↔ r' = r ∧ b' = b ∧ (1 ≤ (C.reg r).kind ∨ k = 0) ∧
      (2 ≤ (C.reg r).kind ∨ j = 0) ∧ C.val r b k j = n := by
  unfold piece val
  by_cases h0 : (C.reg r).kind = 0
  · rw [if_pos h0]
    by_cases h1 : (C.bas r b).v = n
    · rw [if_pos h1, Finset.mem_singleton]
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨rfl, rfl, Or.inr rfl, Or.inr rfl, by simp [h1]⟩
      · rintro ⟨rfl, rfl, hk, hj, hv⟩
        have hk' : k = 0 := by omega
        have hj' : j = 0 := by omega
        exact ⟨rfl, rfl, hk', hj'⟩
    · rw [if_neg h1]
      simp only [Finset.notMem_empty, false_iff]
      rintro ⟨rfl, rfl, hk, hj, hv⟩
      have hk' : k = 0 := by omega
      have hj' : j = 0 := by omega
      subst hk' hj'
      simp at hv
      exact h1 hv
  rw [if_neg h0]
  by_cases h2 : (C.reg r).kind = 1
  · obtain ⟨hT, -⟩ := kind1_facts hc h0
    rw [if_pos h2]
    by_cases h1 : (C.bas r b).v ≤ n ∧ (C.reg r).lT ∣ (n - (C.bas r b).v)
    · rw [if_pos h1, Finset.mem_singleton]
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl, rfl, rfl⟩
        refine ⟨rfl, rfl, Or.inl (by omega), Or.inr rfl, ?_⟩
        rw [mul_zero, add_zero]
        exact (val_iff hT).mpr ⟨h1.1, h1.2, rfl⟩
      · rintro ⟨rfl, rfl, hk, hj, hv⟩
        have hj' : j = 0 := by omega
        subst hj'
        rw [mul_zero, add_zero] at hv
        exact ⟨rfl, rfl, ((val_iff hT).mp hv).2.2, rfl⟩
    · rw [if_neg h1]
      simp only [Finset.notMem_empty, false_iff]
      rintro ⟨rfl, rfl, -, hj, hv⟩
      have hj' : j = 0 := by omega
      subst hj'
      rw [mul_zero, add_zero] at hv
      have := (val_iff hT).mp hv
      exact h1 ⟨this.1, this.2.1⟩
  rw [if_neg h2]
  obtain ⟨hT, hal, hbe, hM, -⟩ := kind2_facts hc h0 h2
  have hMp : 0 < (C.reg r).al * (C.reg r).lT := Nat.mul_pos hal hT
  simp only [Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨ρ, hρ, σ, hσ, hmem⟩
    unfold sub at hmem
    split_ifs at hmem with hw
    · rw [Finset.mem_image] at hmem
      obtain ⟨⟨p1, p2⟩, hp, he⟩ := hmem
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      exact ⟨rfl, rfl, Or.inl (by omega), Or.inl (by omega), arith_fwd hM hMp hw hp⟩
    · simp at hmem
  · rintro ⟨h1, h2, -, -, hv⟩
    rw [h1, h2]
    refine ⟨k % (C.reg r).al, Nat.mod_lt _ hal, j % (C.reg r).be, Nat.mod_lt _ hbe, ?_⟩
    rw [split_val hM] at hv
    have hb := (val_iff hMp).mp hv
    unfold sub
    rw [if_pos (And.intro hb.1 hb.2.1), Finset.mem_image]
    refine ⟨(k / (C.reg r).al, j / (C.reg r).be), Finset.HasAntidiagonal.mem_antidiagonal.mpr hb.2.2, ?_⟩
    simp only [Nat.div_add_mod]

theorem mem_Sph (hc : C.check = true) {n r b k j : ℕ} :
    (r, b, k, j) ∈ C.Sph n ↔ C.Valid r b k j ∧ C.val r b k j = n := by
  unfold Sph Valid
  simp only [Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨r', hr', b', hb', h⟩
    obtain ⟨rfl, rfl, hk, hj, hv⟩ := (mem_piece hc).mp h
    exact ⟨⟨hr', hb', hk, hj⟩, hv⟩
  · rintro ⟨⟨hr, hb, hk, hj⟩, hv⟩
    exact ⟨r, hr, b, hb, (mem_piece hc).mpr ⟨rfl, rfl, hk, hj, hv⟩⟩

theorem piece_fst (hc : C.check = true) {r b n : ℕ} {c : ℕ × ℕ × ℕ × ℕ} (h : c ∈ C.piece r b n) :
    c.1 = r ∧ c.2.1 = b := by
  obtain ⟨r', b', k, j⟩ := c
  have := (mem_piece hc).mp h
  exact ⟨this.1, this.2.1⟩

theorem mem_sub {r b n ρ σ : ℕ} {c : ℕ × ℕ × ℕ × ℕ} (hρ : ρ < (C.reg r).al) (hσ : σ < (C.reg r).be)
    (h : c ∈ C.sub r b n ρ σ) : c.2.2.1 % (C.reg r).al = ρ ∧ c.2.2.2 % (C.reg r).be = σ := by
  unfold sub at h
  split_ifs at h
  · rw [Finset.mem_image] at h
    obtain ⟨p, -, rfl⟩ := h
    simp only
    constructor
    · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hρ]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hσ]
  · simp at h

theorem card_sub {r b n ρ σ : ℕ} (hal : 0 < (C.reg r).al) (hbe : 0 < (C.reg r).be) :
    (C.sub r b n ρ σ).card = gcnt ((C.reg r).al * (C.reg r).lT)
      ((C.bas r b).v + (C.reg r).lT * ρ + (C.reg r).lU * σ) n := by
  unfold sub gcnt
  split_ifs with hw
  · rw [Finset.card_image_of_injective]
    · simp
    · intro p q h
      have h1 := congrArg (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1) h
      have h2 := congrArg (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2) h
      simp only at h1 h2
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hal (Nat.add_right_cancel h1))
        (Nat.eq_of_mul_eq_mul_left hbe (Nat.add_right_cancel h2))
  · rfl

theorem lsum_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp

theorem card_piece (hc : C.check = true) (r b n : ℕ) : (C.piece r b n).card = C.pcard r b n := by
  unfold piece pcard pcB
  by_cases h0 : (C.reg r).kind = 0
  · rw [if_pos h0, if_pos h0]
    split_ifs <;> simp
  rw [if_neg h0, if_neg h0]
  by_cases h2 : (C.reg r).kind = 1
  · rw [if_pos h2, if_pos h2]
    split_ifs <;> simp
  rw [if_neg h2, if_neg h2]
  obtain ⟨-, hal, hbe, -, -⟩ := kind2_facts hc h0 h2
  rw [Finset.card_biUnion, lsum_range]
  · apply Finset.sum_congr rfl
    intro ρ hρ
    rw [Finset.mem_range] at hρ
    rw [Finset.card_biUnion, lsum_range]
    · apply Finset.sum_congr rfl
      intro σ _
      exact card_sub hal hbe
    · intro s1 hs1 s2 hs2 hne
      rw [Function.onFun, Finset.disjoint_left]
      intro c h1 h2
      have hs1' : s1 < (C.reg r).be := by simpa using hs1
      have hs2' : s2 < (C.reg r).be := by simpa using hs2
      exact hne ((mem_sub hρ hs1' h1).2.symm.trans (mem_sub hρ hs2' h2).2)
  · intro r1 hr1 r2 hr2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro c h1 h2
    have hr1' : r1 < (C.reg r).al := by simpa using hr1
    have hr2' : r2 < (C.reg r).al := by simpa using hr2
    simp only [Finset.mem_biUnion, Finset.mem_range] at h1 h2
    obtain ⟨s1, hs1, h1⟩ := h1
    obtain ⟨s2, hs2, h2⟩ := h2
    exact hne ((mem_sub hr1' hs1 h1).1.symm.trans (mem_sub hr2' hs2 h2).1)

theorem card_Sph (hc : C.check = true) (n : ℕ) : (C.Sph n).card = C.A n := by
  unfold Sph A
  rw [Finset.card_biUnion, lsum_range]
  · apply Finset.sum_congr rfl
    intro r _
    rw [Finset.card_biUnion, lsum_range]
    · apply Finset.sum_congr rfl
      intro b _
      exact card_piece hc r b n
    · intro b1 _ b2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro c h1 h2
      exact hne ((piece_fst hc h1).2.symm.trans (piece_fst hc h2).2)
  · intro r1 _ r2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro c h1 h2
    simp only [Finset.mem_biUnion] at h1 h2
    obtain ⟨b1, -, h1⟩ := h1
    obtain ⟨b2, -, h2⟩ := h2
    exact hne ((piece_fst hc h1).1.symm.trans (piece_fst hc h2).1)

theorem ball_mono (n : ℕ) : ball C.adj C.x0 n ⊆ ball C.adj C.x0 (n + 1) := by
  intro x hx
  simp only [ball, Finset.mem_union]
  exact Or.inl hx

theorem sphere_eq (hc : C.check = true) (n : ℕ) :
    ball C.adj C.x0 (n + 1) \ ball C.adj C.x0 n =
      (C.Sph (n + 1)).image (fun c => C.dec c.1 c.2.1 c.2.2.1 c.2.2.2) := by
  ext x
  rw [Finset.mem_sdiff, Finset.mem_image, ball_iff hc, ball_iff hc]
  constructor
  · rintro ⟨⟨r, b, k, j, hv, hle, rfl⟩, hn⟩
    refine ⟨(r, b, k, j), (mem_Sph hc).mpr ⟨hv, ?_⟩, rfl⟩
    by_contra hne
    exact hn ⟨r, b, k, j, hv, by omega, rfl⟩
  · rintro ⟨⟨r, b, k, j⟩, hc', rfl⟩
    obtain ⟨hv, hval⟩ := (mem_Sph hc).mp hc'
    refine ⟨⟨r, b, k, j, hv, hval.le, rfl⟩, ?_⟩
    rintro ⟨r', b', k', j', hv', hle, hd⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := dec_inj hc hv' hv hd
    omega

theorem card_step (hc : C.check = true) (n : ℕ) :
    ((ball C.adj C.x0 (n + 1)).card : ℤ) - (ball C.adj C.x0 n).card = C.A (n + 1) := by
  have h1 := Finset.card_sdiff_add_card_eq_card (ball_mono (C := C) n)
  have h2 : (ball C.adj C.x0 (n + 1) \ ball C.adj C.x0 n).card = C.A (n + 1) := by
    rw [sphere_eq hc, Finset.card_image_of_injOn, card_Sph hc]
    rintro ⟨r, b, k, j⟩ h1 ⟨r', b', k', j'⟩ h2 hd
    obtain ⟨hv, -⟩ := (mem_Sph hc).mp h1
    obtain ⟨hv', -⟩ := (mem_Sph hc).mp h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := dec_inj hc hv hv' hd
    rfl
  omega

theorem gcnt_rec {M w L n : ℕ} (hM : 0 < M) (hML : M ∣ L) (hw : w ≤ n) :
    gcnt M w (n + 2 * L) + gcnt M w n = 2 * gcnt M w (n + L) := by
  obtain ⟨c, rfl⟩ := hML
  unfold gcnt
  have e2 : n + 2 * (M * c) - w = (n - w) + M * (2 * c) := by
    rw [show M * (2 * c) = 2 * (M * c) by ring]; omega
  have e1 : n + M * c - w = (n - w) + M * c := by omega
  rw [e2, e1]
  have d2 : M ∣ (n - w) + M * (2 * c) ↔ M ∣ (n - w) := Nat.dvd_add_left (Dvd.intro _ rfl)
  have d1 : M ∣ (n - w) + M * c ↔ M ∣ (n - w) := Nat.dvd_add_left (Dvd.intro _ rfl)
  have q2 : ((n - w) + M * (2 * c)) / M = (n - w) / M + 2 * c := Nat.add_mul_div_left _ _ hM
  have q1 : ((n - w) + M * c) / M = (n - w) / M + c := Nat.add_mul_div_left _ _ hM
  have t2 : w ≤ n + 2 * (M * c) := by omega
  have t1 : w ≤ n + M * c := by omega
  simp only [d2, d1, q2, q1, t2, t1, hw, true_and]
  split_ifs <;> omega

theorem v_le_vtop (r b : ℕ) : (C.bas r b).v ≤ C.vtop r b := by
  unfold vtop; split_ifs <;> omega

theorem pcard_rec (hc : C.check = true) {r b n : ℕ} (hv : C.vtop r b < n) :
    C.pcard r b (n + 2 * C.L) + C.pcard r b n = 2 * C.pcard r b (n + C.L) := by
  have hvn : (C.bas r b).v < n := lt_of_le_of_lt (v_le_vtop r b) hv
  unfold pcard pcB
  by_cases h0 : (C.reg r).kind = 0
  · rw [if_pos h0, if_pos h0, if_pos h0]
    split_ifs <;> omega
  rw [if_neg h0, if_neg h0, if_neg h0]
  by_cases h2 : (C.reg r).kind = 1
  · rw [if_pos h2, if_pos h2, if_pos h2]
    obtain ⟨hT, hL⟩ := kind1_facts hc h0
    have hd : (C.reg r).lT ∣ C.L := Nat.dvd_of_mod_eq_zero hL
    have e2 : n + 2 * C.L - (C.bas r b).v = (n - (C.bas r b).v) + 2 * C.L := by omega
    have e1 : n + C.L - (C.bas r b).v = (n - (C.bas r b).v) + C.L := by omega
    rw [e2, e1]
    have d2 : (C.reg r).lT ∣ (n - (C.bas r b).v) + 2 * C.L ↔ (C.reg r).lT ∣ (n - (C.bas r b).v) :=
      Nat.dvd_add_left (Dvd.dvd.mul_left hd 2)
    have d1 : (C.reg r).lT ∣ (n - (C.bas r b).v) + C.L ↔ (C.reg r).lT ∣ (n - (C.bas r b).v) :=
      Nat.dvd_add_left hd
    have t2 : (C.bas r b).v ≤ n + 2 * C.L := by omega
    have t1 : (C.bas r b).v ≤ n + C.L := by omega
    have t0 : (C.bas r b).v ≤ n := by omega
    simp only [d2, d1, t2, t1, t0, true_and]
    split_ifs <;> omega
  rw [if_neg h2, if_neg h2, if_neg h2]
  obtain ⟨hT, hal, hbe, -, hL⟩ := kind2_facts hc h0 h2
  have hd : (C.reg r).al * (C.reg r).lT ∣ C.L := Nat.dvd_of_mod_eq_zero hL
  have hMp : 0 < (C.reg r).al * (C.reg r).lT := Nat.mul_pos hal hT
  have hk1 : ¬ (C.reg r).kind ≤ 1 := by omega
  unfold vtop at hv
  rw [if_neg hk1] at hv
  rw [← List.sum_map_add, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro ρ hρ
  rw [List.mem_range] at hρ
  rw [← List.sum_map_add, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro σ hσ
  rw [List.mem_range] at hσ
  apply gcnt_rec hMp hd
  have a1 : (C.reg r).lT * ρ ≤ (C.reg r).lT * ((C.reg r).al - 1) := Nat.mul_le_mul_left _ (by omega)
  have a2 : (C.reg r).lU * σ ≤ (C.reg r).lU * ((C.reg r).be - 1) := Nat.mul_le_mul_left _ (by omega)
  omega

theorem A_rec (hc : C.check = true) {V : ℕ}
    (hV : ∀ r < C.regs.length, ∀ b < (C.reg r).bases.length, C.vtop r b ≤ V) {n : ℕ}
    (hn : V < n) : C.A (n + 2 * C.L) + C.A n = 2 * C.A (n + C.L) := by
  unfold A
  rw [← List.sum_map_add, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro r hr
  rw [List.mem_range] at hr
  rw [← List.sum_map_add, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro b hb
  rw [List.mem_range] at hb
  exact pcard_rec hc (lt_of_le_of_lt (hV r hr b hb) hn)

end Cfg

theorem zero_of_window {g : ℕ → ℤ} {L N : ℕ} (hL0 : 0 < L) (hrec : ∀ n, N ≤ n → g (n + 2 * L) + g n = 2 * g (n + L))
    (hw : ∀ n, N ≤ n → n < N + 2 * L → g n = 0) : ∀ n, N ≤ n → g n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n (N + 2 * L) with h | h
    · exact hw n hn h
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 * L := ⟨n - 2 * L, by omega⟩
      have h1 := hrec n' (by omega)
      rw [ih n' (by omega) (by omega), ih (n' + L) (by omega) (by omega)] at h1
      linarith

open PowerSeries in
noncomputable def polyOf : List ℤ → PowerSeries ℤ
  | [] => 0
  | c :: l => PowerSeries.C c + PowerSeries.X * polyOf l

def conv (a : ℕ → ℤ) : List ℤ → ℕ → ℤ
  | [], _ => 0
  | c :: l, 0 => c * a 0
  | c :: l, n + 1 => c * a (n + 1) + conv a l n

open PowerSeries in
theorem coeff_mul_polyOf (a : ℕ → ℤ) (l : List ℤ) (n : ℕ) :
    coeff n (mk a * polyOf l) = conv a l n := by
  induction l generalizing n with
  | nil => simp [polyOf, conv]
  | cons c l ih =>
    rw [polyOf, mul_add, mul_comm (mk a) (C c), mul_left_comm, map_add, coeff_C_mul, coeff_mk]
    cases n with
    | zero => simp [conv]
    | succ n => rw [coeff_succ_X_mul, ih]; simp [conv]

open PowerSeries in
theorem coeff_polyOf (l : List ℤ) (n : ℕ) : coeff n (polyOf l) = l.getD n 0 := by
  induction l generalizing n with
  | nil => simp [polyOf]
  | cons c l ih =>
    cases n with
    | zero => simp [polyOf]
    | succ n => rw [polyOf, map_add, coeff_C, coeff_succ_X_mul, ih]; simp

open PowerSeries in
theorem gf_of_conv (a : ℕ → ℤ) (dl pl : List ℤ) (h : ∀ n, conv a dl n = pl.getD n 0) :
    mk a * polyOf dl = polyOf pl := by
  ext n
  rw [coeff_mul_polyOf, coeff_polyOf, h]

end GalCert

namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

def vbound (C : Cfg m) (V : ℕ) : Bool :=
  (List.range C.regs.length).all (fun r =>
    (List.range (C.reg r).bases.length).all (fun b => decide (C.vtop r b ≤ V)))

theorem vbound_spec {V : ℕ} (h : C.vbound V = true) :
    ∀ r < C.regs.length, ∀ b < (C.reg r).bases.length, C.vtop r b ≤ V := by
  intro r hr b hb
  have := all_range (all_range h hr) hb
  simpa using this

theorem lin_rec (hc : C.check = true) {V : ℕ} (hV : C.vbound V = true) (cs : List (ℤ × ℕ))
    (hs : ∀ p ∈ cs, 1 ≤ p.2) (n : ℕ) (hn : V ≤ n) :
    (cs.map fun p => p.1 * (C.A (n + 2 * C.L + p.2) : ℤ)).sum +
      (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum =
      2 * (cs.map fun p => p.1 * (C.A (n + C.L + p.2) : ℤ)).sum := by
  induction cs with
  | nil => simp
  | cons p cs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := ih (fun q hq => hs q (List.mem_cons_of_mem _ hq))
    have hp := hs p (List.mem_cons_self ..)
    have h2 := A_rec hc (vbound_spec hV) (n := n + p.2) (by omega)
    rw [show n + p.2 + 2 * C.L = n + 2 * C.L + p.2 by omega,
      show n + p.2 + C.L = n + C.L + p.2 by omega] at h2
    have h3 : (C.A (n + 2 * C.L + p.2) : ℤ) + C.A (n + p.2) = 2 * C.A (n + C.L + p.2) := by
      exact_mod_cast h2
    linear_combination h1 + p.1 * h3

theorem lin_zero (hc : C.check = true) {V : ℕ} (hV : C.vbound V = true) (cs : List (ℤ × ℕ))
    (hs : ∀ p ∈ cs, 1 ≤ p.2)
    (hw : ∀ n < V + 2 * C.L, (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = 0) :
    ∀ n, (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = 0 := by
  have F := facts C hc
  intro n
  rcases Nat.lt_or_ge n (V + 2 * C.L) with h | h
  · exact hw n h
  · refine zero_of_window (g := fun n => (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum)
      (L := C.L) (N := V) F.Lpos (fun n hn => lin_rec hc hV cs hs n hn) (fun n _ h2 => hw n h2) n
      (by omega)

end Cfg
end GalCert

namespace GalCert

theorem conv_cs (a : ℕ → ℤ) (l : List ℤ) (k : ℕ) :
    conv a l (k + l.length) = ((List.range l.length).map fun i => l.getD i 0 * a (k + l.length - i)).sum := by
  induction l generalizing k with
  | nil => simp [conv]
  | cons c l ih =>
    rw [List.length_cons, show k + (l.length + 1) = (k + l.length) + 1 by omega, conv, ih,
      List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    simp only [List.getD_cons_zero, Nat.sub_zero, Function.comp_def, List.getD_cons_succ]
    congr 2
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    congr 2
    omega

def csOf (l : List ℤ) (M : ℕ) : List (ℤ × ℕ) := (List.range l.length).map fun i => (l.getD i 0, M - i)

theorem csOf_pos (l : List ℤ) (M : ℕ) (hM : l.length ≤ M) : ∀ p ∈ csOf l M, 1 ≤ p.2 := by
  intro p hp
  unfold csOf at hp
  rw [List.mem_map] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  rw [List.mem_range] at hi
  simp only
  omega

namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

theorem gf_from (hc : C.check = true) {V : ℕ} (hV : C.vbound V = true) (a : ℕ → ℤ)
    (ha : ∀ n, 1 ≤ n → a n = C.A n) (dl pl : List ℤ) (M : ℕ) (hM : dl.length ≤ M)
    (hP : pl.length ≤ M)
    (hw : ∀ n < V + 2 * C.L, ((csOf dl M).map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = 0)
    (hsmall : ∀ n < M, conv a dl n = pl.getD n 0) :
    PowerSeries.mk a * polyOf dl = polyOf pl := by
  apply gf_of_conv
  intro n
  rcases Nat.lt_or_ge n M with h | h
  · exact hsmall n h
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + M := ⟨n - M, by omega⟩
    rw [List.getD_eq_default _ _ (by omega),
      show k + M = (k + (M - dl.length)) + dl.length by omega, conv_cs]
    have hz := lin_zero hc hV (csOf dl M) (csOf_pos dl M hM) hw k
    unfold csOf at hz
    rw [List.map_map] at hz
    refine Eq.trans ?_ hz
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    simp only [Function.comp_apply]
    rw [ha _ (by omega), show k + (M - dl.length) + dl.length - i = k + (M - i) by omega]

end Cfg
end GalCert

namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

theorem A_of_list {N : ℕ} {Av : List ℕ} (hAv : (List.range N).map C.Af = Av) {n : ℕ} (hn : n < N) :
    C.A n = Av.getD n 0 := by
  have h3 : n < ((List.range N).map C.Af).length := by simpa using hn
  rw [← hAv, ← Af_eq, List.getD_eq_getElem _ _ h3]
  simp

theorem window_of_list {N : ℕ} {Av : List ℕ} (hAv : (List.range N).map C.Af = Av) (cs : List (ℤ × ℕ))
    (W : ℕ) (hN : ∀ p ∈ cs, W + p.2 ≤ N)
    (hw : ∀ n < W, (cs.map fun p => p.1 * (Av.getD (n + p.2) 0 : ℤ)).sum = 0) :
    ∀ n < W, (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = 0 := by
  intro n hn
  refine Eq.trans ?_ (hw n hn)
  congr 1
  apply List.map_congr_left
  intro p hp
  have hlt : n + p.2 < N := by have := hN p hp; omega
  rw [A_of_list hAv hlt]

end Cfg
end GalCert

namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] (C : Cfg m)

def head : Bool :=
  decide (0 < C.L) &&
  decide (C.r0 < C.regs.length) && decide (C.b0 < (C.reg C.r0).bases.length) &&
  decide ((C.bas C.r0 C.b0).v = 0) && decide (C.dec C.r0 C.b0 0 0 = C.x0)

def regOk (r : ℕ) : Bool :=
  okRegCoord (C.reg r) && okCost C.L (C.reg r) && sortedB (C.reg r).bases &&
    (List.range (C.reg r).bases.length).all (fun b => C.okBase r b)

def certRow (r1 : ℕ) : Bool :=
  (List.range C.regs.length).all (fun r2 => decide (r1 = r2) || C.hasCert r1 r2)

theorem check_eq : C.check =
    (C.head && (List.range C.regs.length).all C.regOk && (List.range C.regs.length).all C.certRow) := rfl

theorem check_of_parts (hh : C.head = true) (hr : ∀ r < C.regs.length, C.regOk r = true)
    (hc : ∀ r < C.regs.length, C.certRow r = true) : C.check = true := by
  rw [check_eq]
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range]
  exact ⟨⟨hh, fun r h => hr r h⟩, fun r h => hc r h⟩

theorem rmap_app (f : ℕ → ℕ) (a b c : ℕ) {l1 l2 : List ℕ} (h1 : (List.range' a b).map f = l1)
    (h2 : (List.range' (a + b) c).map f = l2) : (List.range' a (b + c)).map f = l1 ++ l2 := by
  subst h1 h2
  rw [← List.map_append, List.range'_append_1]

end Cfg
end GalCert


namespace P311332
open OMA.S_oeis_a311332

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 12) := [
⟨0,0,0,0,0,[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)],0,0,0,0,0,0,0,0,0,0,0,0,10693079854986561519512757815715550072467265432694461512151975719713640720445968055365477889464099489481127350156177045361125483365577184062526985965745682694398545567063477286998495245238970354162003206950928500202179291960529772441809057028198367413128565129,781237903745985844743417340573667921970579192480563200,[⟨0,0,0,0⟩,⟨0,0,1,2⟩,⟨0,0,2,11⟩,⟨0,0,3,3⟩,⟨0,0,4,10⟩,⟨0,0,5,4⟩,⟨0,0,6,9⟩,⟨0,0,7,5⟩,⟨0,0,8,8⟩,⟨0,0,9,6⟩,⟨0,0,10,6⟩,⟨0,0,11,7⟩]⟩,
⟨1,-1,-1,0,0,[(1,-1,0),(-1,1,0),(-1,-1,2)],-1,-1,2,2,0,0,0,0,12,0,0,0,2763631906445448121783874802924241602686336887641754679936401557215394531810665387225688336214476560454846240881149303075595207622887792427385360273775142992038178474255559637887796508680906853404664630235391369287787518670153658770316803243004234985238205191418386210974335396914621857441020214432425745081723947808238256216766838261123827788167202809666449367494778973101820986741019748440083556716698399499338324036580646739274497579551034990361723984151721336006843226054139640673934707463329561898557590785314369947,340308242784360825717913277083895548247987050202300734557298258344077447748497326336027141068296601301000635,[⟨-1,-1,0,12⟩,⟨-1,-1,1,11⟩,⟨-1,-1,2,2⟩,⟨-1,-1,3,10⟩,⟨-1,-1,4,3⟩,⟨-1,-1,5,9⟩,⟨-1,-1,6,4⟩,⟨-1,-1,7,8⟩,⟨-1,-1,8,5⟩,⟨-1,-1,9,7⟩,⟨-1,-1,10,6⟩,⟨-1,-1,11,5⟩]⟩,
⟨0,0,0,0,0,[(1,2,0),(-1,-2,0),(2,-1,1),(-2,1,-5)],0,0,0,0,0,0,0,0,0,0,0,0,11023491262297523392488126672864195565338378177461336540184806935052371827358134440414483966256163443226276589998963608279339266339168342002725700889629012013393263860173491997073847304132709021547298863410335232742205423996976060053120426940655389459525840907,974816219060412513497805220392605520567309777086292011,[⟨2,-1,0,12⟩,⟨2,-1,1,12⟩,⟨2,-1,2,3⟩,⟨2,-1,3,11⟩,⟨2,-1,4,4⟩,⟨2,-1,5,10⟩,⟨2,-1,6,5⟩,⟨2,-1,7,9⟩,⟨2,-1,8,6⟩,⟨2,-1,9,8⟩,⟨2,-1,10,7⟩,⟨2,-1,11,7⟩]⟩,
⟨1,2,-1,0,0,[(1,2,0),(-1,-2,0),(2,-1,10)],2,-1,10,5,0,0,0,0,12,0,0,0,1359647779270103454718201920033946876538715147981598628681256188579839977355925179880118340320691108483050134722391134556522187626597802272305501704906936576893715215320358477492705073052109342074660819575421453838852563986399098329545233373532614256004099243421914703625265645922964245150695398331793614764931316744425648256034726925936552413295007238433979579823623965683667226107944163776270571897444888391163966142679306248340102965036283747137637346066809995124817528668396798611284095543378673297624276241584541709,1494044927452942338188133878500594007679493364469670341225021868376188173147104474565102549599705513632112685,[⟨4,-2,0,24⟩,⟨4,-2,1,24⟩,⟨4,-2,2,15⟩,⟨4,-2,3,23⟩,⟨4,-2,4,16⟩,⟨4,-2,5,22⟩,⟨4,-2,6,17⟩,⟨4,-2,7,21⟩,⟨4,-2,8,18⟩,⟨4,-2,9,20⟩,⟨4,-2,10,19⟩,⟨4,-2,11,19⟩]⟩,
⟨0,0,0,0,0,[(0,1,0),(0,-1,0),(1,0,1),(-1,0,-2)],0,0,0,0,0,0,0,0,0,0,0,0,1318977261655163848400462619814080092575611889585220887858212503236075458439687014062631541308656798378059609238499666188171036781363395142502547239869046957764402477459314291547837441128387406276032795991000574841397755439841173759952458953548120685921803288097222408114905860028364074185668789303944188499172637840454210164129849354966579091348072673500869681514829136835666826730807718467786834084924919617242436445020823362322757793208312695130374695387953452055636519270017321832900356827905585765425053614798405632,1493390761769365603205730366578402588509951761554817809697144536969508255281301274741745515826007594522128384,[⟨1,0,0,1⟩,⟨1,0,1,3⟩,⟨1,0,2,11⟩,⟨1,0,3,4⟩,⟨1,0,4,10⟩,⟨1,0,5,5⟩,⟨1,0,6,9⟩,⟨1,0,7,6⟩,⟨1,0,8,8⟩,⟨1,0,9,7⟩,⟨1,0,10,7⟩,⟨1,0,11,8⟩,⟨2,0,0,2⟩,⟨2,0,1,4⟩,⟨2,0,2,12⟩,⟨2,0,3,5⟩,⟨2,0,4,11⟩,⟨2,0,5,6⟩,⟨2,0,6,10⟩,⟨2,0,7,7⟩,⟨2,0,8,9⟩,⟨2,0,9,8⟩,⟨2,0,10,8⟩,⟨2,0,11,9⟩]⟩,
⟨1,2,0,0,0,[(0,1,0),(0,-1,0),(1,0,3)],1,0,3,2,0,0,0,0,2,0,0,0,19956267761476905068851337400238534631720428636327255945704377891133174700313111267448185121286204887353352977263091689152033817062680883319151800765329272930671698455534179788378738952469526421013281225794313920995467660554633511308154279561459565834165463947646205276003549680051591291014679150172418776693012264344696490049349855859681281653345322170651873468690538516562471650087181383314453639654612521077356544765624517922589769369485354127741729482523361473051269273785160902540712297839069942628981708090925748811264648182595192782682624554823758874416233814922510206977511011247564892296181555229048199067897098993015557124253181867632231130972295014665631460012542403065434470511061317735044139763069892866330173785484412842711291346654904158157635724482987766983372647786628749720897869032074425834036380232405920758321150564783705263082060835922112358475784935691568744371390485995673980761909902494160859271352923043439537970730532282034077113185043978935554621918519378986561116063429117794886236755237645155280067275886449028,3507481496166472585954610097370807391465596958834175173399896803135251138612693640894773425071164020658973602681675350830090076735748076447761009397632675211767768389278024091073951628758166195236089666904350127206788,[⟨3,0,0,3⟩,⟨3,0,1,5⟩,⟨3,0,2,13⟩,⟨3,0,3,6⟩,⟨3,0,4,12⟩,⟨3,0,5,7⟩,⟨3,0,6,11⟩,⟨3,0,7,8⟩,⟨3,0,8,10⟩,⟨3,0,9,9⟩,⟨3,0,10,9⟩,⟨3,0,11,10⟩,⟨4,0,0,4⟩,⟨4,0,1,6⟩,⟨4,0,2,14⟩,⟨4,0,3,7⟩,⟨4,0,4,13⟩,⟨4,0,5,8⟩,⟨4,0,6,12⟩,⟨4,0,7,9⟩,⟨4,0,8,11⟩,⟨4,0,9,10⟩,⟨4,0,10,10⟩,⟨4,0,11,11⟩]⟩,
⟨1,1,1,0,0,[(-1,1,0),(1,-1,0),(1,1,2)],1,1,2,2,0,0,0,0,12,0,0,0,1370731864484645649458196433872297987898033259812665945095943189883406451323673572037021734341366732594976981592219640799139620768239698218995224588142316026545408593651780370185178885144935120117371637682074639932238296484406187091988841941047740661164698625095326693939887452690159910224090283429738617378082517566508040799808449738455210523284375117730873408434326026425242588225939129875120565525230759397745219183544071098492923155530405607982753077428538627458509183456345497600229835410079944564782962150660456468,1197672858611144832198352830554108660650713715136793744879949536760256411485396588415280473882962363498995780,[⟨1,1,0,12⟩,⟨1,1,1,14⟩,⟨1,1,2,23⟩,⟨1,1,3,15⟩,⟨1,1,4,22⟩,⟨1,1,5,16⟩,⟨1,1,6,21⟩,⟨1,1,7,17⟩,⟨1,1,8,20⟩,⟨1,1,9,18⟩,⟨1,1,10,18⟩,⟨1,1,11,19⟩]⟩,
⟨0,0,0,0,0,[(-1,-2,0),(1,2,0),(-2,1,1),(2,-1,-5)],0,0,0,0,0,0,0,0,0,0,0,0,22738077521475544812922525146798399909894688756103198285518265047713186813016078399560145595557275272354210253661532901643188987568050387871938037095016106887339861265092174893431061624289868781433427295022792587726218741496198980602090650258533534844101816343,781564751833094947870281833741174846096430069371805769,[⟨-2,1,0,12⟩,⟨-2,1,1,13⟩,⟨-2,1,2,23⟩,⟨-2,1,3,14⟩,⟨-2,1,4,22⟩,⟨-2,1,5,15⟩,⟨-2,1,6,21⟩,⟨-2,1,7,16⟩,⟨-2,1,8,20⟩,⟨-2,1,9,17⟩,⟨-2,1,10,18⟩,⟨-2,1,11,19⟩]⟩,
⟨1,-4,2,0,0,[(-1,-2,0),(1,2,0),(-2,1,10)],-2,1,10,10,0,0,0,0,24,0,0,0,20850666321391640516770130157196263099262732429937149945919020989637994559111114746696116631034193407111372448295537409434114690800260429833201400343930880062697058226654478820850843519291179732653132121748128067783957095501502396637157795563139706383457902133948031900403485323969957069850368363885220827347259547622560747306156017792461799393504938843033922660376873370467727157717845924554467896347612224231571424423829760389998679670533165818883064672789651127208806327137001831143103200499039748617338131115592432784694314720315998720057091626341161075833088438364473726342599459673066545000771020084783225952154726019733126109902982365955256005916384252060601553873065530611311468332256124505779679422298870801977018787831916829233491989285133163853042298258997896571349699268070002456527902120080152660270004304571942309831380048592924589629921025623963851823291970215477729520467004243608599085487361313203252655010262444667944536278957133292932490137129527238002082985062044755790137501659703688355087742732535983961656138353704984,2877760890222155986084501247388402144651916035883374733221857754172060242932261256565833027355213879221417409104009968166910699746841491843349114320484967983838813960402499162922909225252373990647695912656982128796890,[⟨-6,3,0,36⟩,⟨-6,3,1,37⟩,⟨-6,3,2,47⟩,⟨-6,3,3,38⟩,⟨-6,3,4,46⟩,⟨-6,3,5,39⟩,⟨-6,3,6,45⟩,⟨-6,3,7,40⟩,⟨-6,3,8,44⟩,⟨-6,3,9,41⟩,⟨-6,3,10,42⟩,⟨-6,3,11,43⟩,⟨-4,2,0,24⟩,⟨-4,2,1,25⟩,⟨-4,2,2,35⟩,⟨-4,2,3,26⟩,⟨-4,2,4,34⟩,⟨-4,2,5,27⟩,⟨-4,2,6,33⟩,⟨-4,2,7,28⟩,⟨-4,2,8,32⟩,⟨-4,2,9,29⟩,⟨-4,2,10,30⟩,⟨-4,2,11,31⟩]⟩,
⟨0,0,0,0,0,[(0,-1,0),(0,1,0),(-1,0,1),(1,0,-2)],0,0,0,0,0,0,0,0,0,0,0,0,1300503786298131172728550649597039683904168273242443107588378009313117162956022806867405126558981505535179890594628576665432048385905953752189062033852892146829990637631483217993648340087567007915555806296956467492759797602643947366657323349181415610526127380887712547589809110395795737719120635020027647404973627329616161582234923765419895122049480344692724926485258075899255357863054627451680585626077040550583739345276560097530678227163721464519387571727799440087038267804439676443057828094902132178250904624487375242,1225392715488149342721444778110674746499335646923945905020159904386073192946094000329027182476266309492703625,[⟨-2,0,0,2⟩,⟨-2,0,1,2⟩,⟨-2,0,2,11⟩,⟨-2,0,3,3⟩,⟨-2,0,4,10⟩,⟨-2,0,5,4⟩,⟨-2,0,6,9⟩,⟨-2,0,7,5⟩,⟨-2,0,8,8⟩,⟨-2,0,9,6⟩,⟨-2,0,10,7⟩,⟨-2,0,11,7⟩,⟨-1,0,0,1⟩,⟨-1,0,1,1⟩,⟨-1,0,2,11⟩,⟨-1,0,3,2⟩,⟨-1,0,4,10⟩,⟨-1,0,5,3⟩,⟨-1,0,6,9⟩,⟨-1,0,7,4⟩,⟨-1,0,8,8⟩,⟨-1,0,9,5⟩,⟨-1,0,10,6⟩,⟨-1,0,11,7⟩]⟩,
⟨1,-2,0,0,0,[(0,-1,0),(0,1,0),(-1,0,3)],-1,0,3,2,0,0,0,0,2,0,0,0,20235753667342377379614879369854363860076416327706363117057786351920695813741348395853472476418882683384857507096732616330789950209719509682428106619399317060283439034329823491486972256047299620729420638919002521035824206299992655963212476734602562194351870066215314138433024635059681619903643006451641413578553038978631709933758806808908510505239272834316822590823786167975167179963596047319071052376167068496778831352407172873487157283264684368552233544747350504415437100857425879840836717135174057689627903103609736195168247758420953553351064774333413247527088870880263769744187189247826667602196505227809165365504511581818968508949689423290610929346839956449723336115253812653244471578937061627199999020642232334523075055857533716956982650955380079408925281795463726731948780741984607054869064138455364257208246550716637279874487211919187635372332765202069675573741287161588738186193706043023799130113570458030424906817366243331736906664536174456177832802178689294160794613121560125460656021335615760399927134982780835909330783425831306,1434503873398361018022269312235977817195203364098195875615042407360781918707205264287359318569935281723104275655174394494284321769268826879794699249474598052097043811790012578909457594804930022219598932678125971374474,[⟨-4,0,0,4⟩,⟨-4,0,1,4⟩,⟨-4,0,2,13⟩,⟨-4,0,3,5⟩,⟨-4,0,4,12⟩,⟨-4,0,5,6⟩,⟨-4,0,6,11⟩,⟨-4,0,7,7⟩,⟨-4,0,8,10⟩,⟨-4,0,9,8⟩,⟨-4,0,10,9⟩,⟨-4,0,11,9⟩,⟨-3,0,0,3⟩,⟨-3,0,1,3⟩,⟨-3,0,2,12⟩,⟨-3,0,3,4⟩,⟨-3,0,4,11⟩,⟨-3,0,5,5⟩,⟨-3,0,6,10⟩,⟨-3,0,7,6⟩,⟨-3,0,8,9⟩,⟨-3,0,9,7⟩,⟨-3,0,10,8⟩,⟨-3,0,11,8⟩]⟩,
⟨0,0,0,0,0,[(-1,-2,1),(1,-1,1),(1,2,-1),(-1,1,-2)],0,0,0,0,0,0,0,0,0,0,0,0,10633005053662262787264755376451840609205943272507829917412852059280237051572792915154308777096632441900580834781826444571688275093258618108653183900436912520628165286954724082677457858665289588216578042023705363114613692483811630476995307672282331561946956172,992816668389462080221648371019432428901027463722017196,[⟨1,-1,0,12⟩,⟨1,-1,1,11⟩,⟨1,-1,2,2⟩,⟨1,-1,3,10⟩,⟨1,-1,4,3⟩,⟨1,-1,5,9⟩,⟨1,-1,6,4⟩,⟨1,-1,7,8⟩,⟨1,-1,8,5⟩,⟨1,-1,9,7⟩,⟨1,-1,10,6⟩,⟨1,-1,11,6⟩]⟩,
⟨1,-1,-1,0,0,[(-1,-2,2),(1,-1,1),(-1,1,-2)],-1,-2,2,3,0,0,0,0,12,0,0,0,20347553487331719310604747700031944993187867209047332179219791174779168937638041500603552136345320563851151765721967994958393534493453968870311122635593240380836406438762467611080675536261257000076468543615693565200692354589350449963916517363390563538391391515659756182709116922385757304310558795240940740553933379897880080259922471835192807327964752304891287986874225471767177214004335930037281482736281188859643199107228002300199569372317313443599732548828394574347796131512844352860080767793305670255851806946387349996322332922959519973584125173194916135156570430875560813479943458268364199008659979319014960560156047316112053964332825869202887472207530863135291207273832362840809502026815354572939469264385362294569268177370828125402781146589587856971556423072167428090000361638980037181590488561456262229826142326089945877820273435109168925430405924474109675476020561860676345769472072833449731647050295650081098087562231893761505373916482884856084931826223171215809648019669022774092918812165778667777754808082572194762563175908426124,2178183547594968738225773656890358177204234928245743897440399470574552279168980881567932481027626614579955124706223539355189084046885874473061733681365924387500527387102165133132326347475522473685451994160083728998828,[⟨0,-2,0,24⟩,⟨0,-2,1,23⟩,⟨0,-2,2,13⟩,⟨0,-2,3,22⟩,⟨0,-2,4,14⟩,⟨0,-2,5,21⟩,⟨0,-2,6,15⟩,⟨0,-2,7,20⟩,⟨0,-2,8,16⟩,⟨0,-2,9,19⟩,⟨0,-2,10,18⟩,⟨0,-2,11,17⟩,⟨0,-1,0,12⟩,⟨0,-1,1,11⟩,⟨0,-1,2,1⟩,⟨0,-1,3,10⟩,⟨0,-1,4,2⟩,⟨0,-1,5,9⟩,⟨0,-1,6,3⟩,⟨0,-1,7,8⟩,⟨0,-1,8,4⟩,⟨0,-1,9,7⟩,⟨0,-1,10,6⟩,⟨0,-1,11,5⟩]⟩,
⟨1,2,-1,0,0,[(1,-1,3),(-1,-2,1),(1,2,-1)],1,-1,3,3,0,0,0,0,12,0,0,0,1311616743340420610844910354856378604826981862631982514047979605468650180914846605922024440624484659638303278964114214561063073549166675938168520562692567288300375789350987249756742636414379755034255644717248971168870689097222018494954453650352798514543651267098196825349415871054361062944723467383949713639340368690835593511115046617653359540410758929094685781408272591174428800045035605498296764033901055244896209199018693802769595026491351743348204303527674697881459209397390621491902385832478316931105244083739747086,1549162247844314475201167382115333737292173014551434623592631744061769065874153170547162383956099266784994094,[⟨3,-2,0,24⟩,⟨3,-2,1,23⟩,⟨3,-2,2,14⟩,⟨3,-2,3,22⟩,⟨3,-2,4,15⟩,⟨3,-2,5,21⟩,⟨3,-2,6,16⟩,⟨3,-2,7,20⟩,⟨3,-2,8,17⟩,⟨3,-2,9,19⟩,⟨3,-2,10,18⟩,⟨3,-2,11,18⟩]⟩,
⟨2,-1,-1,2,-1,[(-1,-2,2),(1,-1,3)],-1,-2,2,3,1,-1,3,3,12,12,1,1,2196584846104689439294413394198165839763478252841860190172033928043852641579802699364213638259514561517622695641333541546743406160554241532415507041693519173054200621038204918630882655981015964989013625514520607227832488095448867145640907947332416477740121941720350317086740750757396864645567416464531088522061378409160117257253475596623968492838480811594337682856359295262162512696629667699844743635111502089785211438023464762032722938359420588474986343778180455446711021165495841125767611971416916638462738497925370684007237684738576207150231915727764840939330375877192658473404776223431438760503259088704875155515767674291473557045229046579076546632232486401740989301124088684737109850928380649834443226369083821912028734880920781894237089728872576422728881520664375847108303614771065556058161386665107716472719661160466566941290857662536081534470838853616731412921215685402194617046141486616569072422304978963811368735526386401520999567024108871049470464042128957100545248490391673964069452160731716785997971990997149033744493120075513521284558778043650717472626756103526711775568845921946768552825236127184264179696793225714625986285144063252814094703457255590880851437693066196760011835872827566749890433320769740149850994131059873880688374222343247024763695466693656755999688482270827195268745368848748915999904796662388778968079874704545499911120725550038884434351079739639107600175391026866961245422148469209816260428058389607823704058087421603816499007384789841568521066272049101273090461649740568875063811647492796403590658601205819196888736809305058666859245529759540136682928809626455421925562102875922333221103196555075866662151567890678030944721661787598819732819311541323043953722107896409854883823783112520263350842201362783287287787019362057669694548931002568958396966049716013972098731422008508592709599404736826695393910661380249813252295337327268322446015254397165374657531301033821533528298912975939926343871754207043480666281527749246864570184819007203333332420624822181688542969253263454111731387924069762160018354018783861685893861329359611610353742077425177747667207789365921488185707827758580704395531096816997729265159770536278781591086415592912592130104989238194300966838572565261294640555448392003341115818528624872587626942855061668478287123762098472081589388849248469388050358307195076104755553359136135577435995784932004043566530708577622682753763607028764575503961667060081736754281575343552274408079816746739546140194116889737130845892445587314312590887823843864380885440839948896829742920065765825242419972813659072197833062542123835491836754605451019528134598068925652547655190100051609742897371941795710608929143809119430205143462135718925828125748661504048379390981437043298363178349979864284111844594365770921243293775665800768118034580690066496402572897220108324978343150549909012230418853922891193342687705910235471114392791542315464067030252420501716848306658180005998309384229147684713100726896778914156551726470188798769292678396683679992560049946560195196746338086655925585021973891721901069853763146758900625123329072526058466814734206325160477950002682513990888479998918668,68242316713894413852083126683374742499923185395165362518843307549531611178590767624423639271080598786060696250869866449619320126444579327820849965317158757169378531476282227974293978351836821364251860758142873873140749485207648888295295974589556980234245773465197035444394984916653456257462411467822613905807021410076582979596584441048694862389906003417064280343509769599821814600067895449513378861168230980609262926212130047283092594696521695079468490258325068129948087523026498435472751764084712727826423977311781878150918016143656897580847258390570279327867723276473427074318190859132357441163764182115658641589499252412498948205498162487208845356,[⟨1,-2,0,24⟩,⟨1,-2,1,23⟩,⟨1,-2,2,13⟩,⟨1,-2,3,22⟩,⟨1,-2,4,14⟩,⟨1,-2,5,21⟩,⟨1,-2,6,15⟩,⟨1,-2,7,20⟩,⟨1,-2,8,16⟩,⟨1,-2,9,19⟩,⟨1,-2,10,18⟩,⟨1,-2,11,17⟩,⟨2,-3,0,36⟩,⟨2,-3,1,35⟩,⟨2,-3,2,25⟩,⟨2,-3,3,34⟩,⟨2,-3,4,26⟩,⟨2,-3,5,33⟩,⟨2,-3,6,27⟩,⟨2,-3,7,32⟩,⟨2,-3,8,28⟩,⟨2,-3,9,31⟩,⟨2,-3,10,30⟩,⟨2,-3,11,29⟩,⟨2,-2,0,24⟩,⟨2,-2,1,23⟩,⟨2,-2,2,13⟩,⟨2,-2,3,22⟩,⟨2,-2,4,14⟩,⟨2,-2,5,21⟩,⟨2,-2,6,15⟩,⟨2,-2,7,20⟩,⟨2,-2,8,16⟩,⟨2,-2,9,19⟩,⟨2,-2,10,18⟩,⟨2,-2,11,17⟩]⟩,
⟨0,0,0,0,0,[(0,-2,1),(1,2,1),(0,2,-2),(-1,-2,-1)],0,0,0,0,0,0,0,0,0,0,0,0,11083566063632312564950346926103801468275769201045378635357355245693244154283179018721968173950331117864006683015143427187566670564329007108127428281882941706280536534654049797095383270081548744708755498166583156074385028274259889365803399343272630539530674178,974395293743239961853613651947390737930737352021454850,[⟨3,-1,0,13⟩,⟨3,-1,1,13⟩,⟨3,-1,2,4⟩,⟨3,-1,3,12⟩,⟨3,-1,4,5⟩,⟨3,-1,5,11⟩,⟨3,-1,6,6⟩,⟨3,-1,7,10⟩,⟨3,-1,8,7⟩,⟨3,-1,9,9⟩,⟨3,-1,10,8⟩,⟨3,-1,11,8⟩]⟩,
⟨1,2,-1,0,0,[(0,-2,3),(1,2,1),(-1,-2,-1)],0,-2,3,2,0,0,0,0,12,0,0,0,1367037169413131584544873535462767267905254901156343287378777049959281252851682256618683671357595080907141660177898769309075738859458640476042173456892964744881040981581011685393954933624979526285016265161823206371080708537224397505933607785509032841101486387117384164834918059310361816102033772637899431296514795619760643049022506970190312167758790963856530191182656109092252258743830711466378440134758702416843388945769602623303417240211340600491423568530206596457664952776291557782055821867773106712781937512307240963,1493328187262270676690929532482713415306869785091360358660030477351214202681357043172706633281951441466011651,[⟨5,-2,0,25⟩,⟨5,-2,1,25⟩,⟨5,-2,2,16⟩,⟨5,-2,3,24⟩,⟨5,-2,4,17⟩,⟨5,-2,5,23⟩,⟨5,-2,6,18⟩,⟨5,-2,7,22⟩,⟨5,-2,8,19⟩,⟨5,-2,9,21⟩,⟨5,-2,10,20⟩,⟨5,-2,11,20⟩]⟩,
⟨1,2,0,0,0,[(1,2,2),(0,-2,1),(0,2,-2)],1,2,2,2,0,0,0,0,2,0,0,0,20627066681412956654790547381304021433164725358982191372565152413450265854245842559513155152490406977040475221907311765276238184043829973649598285451083414349310093796278888126222939099065174959997378512228530168557157287795531908736070174477228768776594118891937955055543965889138073474576291315695031002453745738232550854604220110609341631497569075937346734259190765779191560723996808351460211382997596191323951520224126998807645654935105699289739947106848250018918448763644402062731049866615920653263730054396762076512086718056586165424808172207361316206899545900509809492845813964534097361426464623462433460887665640680848664896474172487664215201743569156480535723493712227378125258293231581103105987629460344204815433887731863833925793046735638124347609688409057871349260523108189789940936109641478634856137938935875842042773200137582173434751398622891670420760169397259329104272726960562852243448726004366550986106845392872855034334230484373561448369998010898290406266512974148991833619963982261888190015622765747943473487839449649167,3509501450643908624681164316355365017490615853138153841652572970625794737993860993671335499946967443303400503480361746679556117623704893828882550132726394078777379202895322062123256661449047367299753065596300263206927,[⟨4,-1,0,14⟩,⟨4,-1,1,14⟩,⟨4,-1,2,5⟩,⟨4,-1,3,13⟩,⟨4,-1,4,6⟩,⟨4,-1,5,12⟩,⟨4,-1,6,7⟩,⟨4,-1,7,11⟩,⟨4,-1,8,8⟩,⟨4,-1,9,10⟩,⟨4,-1,10,9⟩,⟨4,-1,11,9⟩,⟨5,-1,0,15⟩,⟨5,-1,1,15⟩,⟨5,-1,2,6⟩,⟨5,-1,3,14⟩,⟨5,-1,4,7⟩,⟨5,-1,5,13⟩,⟨5,-1,6,8⟩,⟨5,-1,7,12⟩,⟨5,-1,8,9⟩,⟨5,-1,9,11⟩,⟨5,-1,10,10⟩,⟨5,-1,11,10⟩]⟩,
⟨2,2,-1,2,0,[(0,-2,3),(1,2,2)],0,-2,3,2,1,2,2,2,12,2,1,6,4734540625170267468398322930164659165733023127548602648353180868560973221991699427106222385738406929666476501863269870973383859518551304779685459250497772287864175043327344469829597037773061867490603502542425324678738583490681855195683281830201700825132580358265097038912696082335219448243070626027295765982300778330405630574994191275031335664230342466711312205888432667750677160694370247303198237897689462534382032248798682297390667999407961498240704186064701521715694149042701297784733560147809837922973478920808312822449399654987229032268221865723933079102626424856949438288424075294357224461450688725943002914109742854803344057678318031723524236855222374631036108976978059603507541101213441046289014475930547487442230136745719963359806046717456660334475375358755334904604773722729055834519274886597797831318837868368268029294414402950989151691090796837454541619270617004854955549451076934918256738426367425859840505526387015158580864831419655382781184520804449798807898454751936613430334902276620653735880715679353623419495268088996671555385451878994793189250183190012350951986555536214881617962716698503308664032491327693844780053623889618001196952496966437241714255177361982229716224752914940234430714639090197319899668419286188939846051126745344995864519058913650403740953338355678758301008591889761166907292345602098119317002091718362019069588069293593638165421891277435799171235141439310765492332786585167066043277597100845127041575102825973953432116527214738670200148559853353869407546657238895833618974882208682362447213930273166171974653442970794162231680076149562860366186870743942059823063771130663310973990962709649004631097553684054600242359155750007465244623581270559792070711426096457331500725008318256638136998196330367462451843624679107436217788499682336514759224829983528881666163099149968083907170383496807631171604103170412829971417008173902897169949331961757816793473161115800263954481288046338086449792395041003849387349233718091090948964361241999991284627742194964298609881841668120010456822951776945590606518261453212489187218759650180916469381409603600,19358118065541070143186400082828383119306824155982584957594405896494887652863354589627446542494598384652779361201194471614078041973017673945048588626516527493261941656579526854132469727653231277264245690911610974879088023196985132845567754373864380859637470063724906456904479185606531819570421209760898083121688332111115228681519755370486679143196722169588676985544806708274445333490488068883002956847052590581896393276364400938725392,[⟨6,-2,0,26⟩,⟨6,-2,1,26⟩,⟨6,-2,2,17⟩,⟨6,-2,3,25⟩,⟨6,-2,4,18⟩,⟨6,-2,5,24⟩,⟨6,-2,6,19⟩,⟨6,-2,7,23⟩,⟨6,-2,8,20⟩,⟨6,-2,9,22⟩,⟨6,-2,10,21⟩,⟨6,-2,11,21⟩,⟨7,-2,0,27⟩,⟨7,-2,1,27⟩,⟨7,-2,2,18⟩,⟨7,-2,3,26⟩,⟨7,-2,4,19⟩,⟨7,-2,5,25⟩,⟨7,-2,6,20⟩,⟨7,-2,7,24⟩,⟨7,-2,8,21⟩,⟨7,-2,9,23⟩,⟨7,-2,10,22⟩,⟨7,-2,11,22⟩]⟩,
⟨2,2,0,1,1,[(1,-1,1),(0,2,1)],1,-1,1,2,0,2,1,2,2,12,6,1,4747336680913970897920326810546657831250171497566274862706346132610349117612953053397329691201490804166916296246788265554542722347599281152613817767917188054098164157534452191389534599618966823408132145903646711069834890926142844483671454442931659942933218289445989767444180670632171314513904354296918328044561478015499092159165487321447750218482709542070353547324501313742042622785577825229722705396284357233621940738254859434831338956962164477634908194700703180157730166312921923159783197513177725040380833214164622848085916173328147636034148568719861586060124669878104457688381707916309679842000736689075483542675300489027495282821617457622782009329581870553923642112214605066115418578565667438065233866749540616635574806707489363081999593426355642181221195860710141537062100902218476196831441665561843183480293863499206138532190597832074889530933706709287570128729499637532413188419027879946587582581265477782347420069143664879606910758787744490912948850913665460340523591862673184958070156276398147411100556782629989582790884287355668598318278887727110336760300875490108405044386824036371148371017604620950522347517410960598002632785716296520770590894716268174841044453633585050350310335831914876839193952061824577628122086796633516833252253252604912124170573279751499131747926310606335178117721973309758965780961048436768339514522648127763549732393711780463240268122884534427184404545288541958762071872575728613143675220753227339081152694168961042807359898608673400962218815743560377422452238109345194353636005555325300927989102832515116384892803166674606640526573788381048164906395847079905677124924361695641562128247203882441281274332426950772708652304561397770516197820048548914519334362513090202351455657356055718017393204724065676099418792790675598584939165663084161864357999740001993904234345641669519821705439760036454040857867970216265472327339147772391555240440883516432501896670817587861321646452652032923180125808762596352634458471556504851253113954922492737855864751099587886568765321422684372760767253940570800798402020681833664238078935671183986124919068504070,19359046512450688416607602270484689320720682670770391502349959569956819126576547227817782083821819200111321029598813893656962082979718165863557178638158722192609979177832571519673919955669264167596296527477470809380464277879464132794985744273034791815466537236495015835269499040064381410455142027803186267013708116847001849409866326251950505807835008274318138870608402618291279268495715525071207714621733732735461371155845672510009350,[⟨2,1,0,13⟩,⟨2,1,1,15⟩,⟨2,1,2,23⟩,⟨2,1,3,16⟩,⟨2,1,4,22⟩,⟨2,1,5,17⟩,⟨2,1,6,21⟩,⟨2,1,7,18⟩,⟨2,1,8,20⟩,⟨2,1,9,19⟩,⟨2,1,10,19⟩,⟨2,1,11,20⟩,⟨3,1,0,14⟩,⟨3,1,1,16⟩,⟨3,1,2,24⟩,⟨3,1,3,17⟩,⟨3,1,4,23⟩,⟨3,1,5,18⟩,⟨3,1,6,22⟩,⟨3,1,7,19⟩,⟨3,1,8,21⟩,⟨3,1,9,20⟩,⟨3,1,10,20⟩,⟨3,1,11,21⟩]⟩,
⟨1,1,1,0,0,[(2,4,3),(-1,1,1),(1,-1,-1)],2,4,3,6,0,0,0,0,12,0,0,0,1322700828554962805584907998223185349875358949890277489559585879921481054686029993713201086796057510124767506092024532447091236932962401813417326399673408851887597210314745040662551833623308664012068623886270328755329879905911766125389821555786036338775039939330912903827191831858472672761983007396209637293886837994761021945395638182739716207485223772095136772141248274565158937915782375135639553115833955130329038393094729361750065407161544633963955583913465169812681313469436505972797766325828205099450283271527162261,1198676295005444140792084081597641864736127911318570421677003207357803158586973925182219993322258353333936192,[⟨0,1,0,12⟩,⟨0,1,1,13⟩,⟨0,1,2,23⟩,⟨0,1,3,14⟩,⟨0,1,4,22⟩,⟨0,1,5,15⟩,⟨0,1,6,21⟩,⟨0,1,7,16⟩,⟨0,1,8,20⟩,⟨0,1,9,17⟩,⟨0,1,10,18⟩,⟨0,1,11,19⟩]⟩,
⟨1,-4,2,0,0,[(-1,1,2),(2,4,1),(-2,-4,-2)],-1,1,2,6,0,0,0,0,24,0,0,0,20906538943170546448842948657825348546327793430601596409457698674737638277674451234397744931396285487864654125368224896079485440730351301116452349350694939558534979437097387736297607842354059260054741403352702738311996765351597261611893388576918528288302656041690105372987476908179196415106939606808892034715605930728670702878275374297643024744657041817122644223472068498142418842264593628061487458545253095887015190481286955936986655640407003513776388075560449286826355110548866492505426655662791514015355246752402359917014434332498447215463859146620389617161989352216577347583103703854216562804931248078124357373858416055384013851068356937571999340427958416944067609648063266867759574436628760816261906601070824179079517593421819792495695717403978948139409559294565046178984947274078708187582060242252875538395958688925947618560039268011800083700501719453822456058298889368913849776274884145695518791731596831139179557308430231752223649081649778730718588404689967693020991766741539765529457152382766277558790253121360230599038503405257096,2879949173473561547304474131708076801403725407790959719855280968759154513487704595072016839000310169455885411392465624704880450833415012546967738568385443964706589129254975602784057152968896909657012444792408205172823,[⟨-3,2,0,24⟩,⟨-3,2,1,25⟩,⟨-3,2,2,35⟩,⟨-3,2,3,26⟩,⟨-3,2,4,34⟩,⟨-3,2,5,27⟩,⟨-3,2,6,33⟩,⟨-3,2,7,28⟩,⟨-3,2,8,32⟩,⟨-3,2,9,29⟩,⟨-3,2,10,30⟩,⟨-3,2,11,31⟩,⟨-1,1,0,12⟩,⟨-1,1,1,13⟩,⟨-1,1,2,23⟩,⟨-1,1,3,14⟩,⟨-1,1,4,22⟩,⟨-1,1,5,15⟩,⟨-1,1,6,21⟩,⟨-1,1,7,16⟩,⟨-1,1,8,20⟩,⟨-1,1,9,17⟩,⟨-1,1,10,18⟩,⟨-1,1,11,19⟩]⟩,
⟨2,1,1,-4,2,[(2,4,3),(-1,1,2)],2,4,3,6,-1,1,2,6,12,24,2,1,13140375755932452660827357606398659944582738765747325730485483731111880734588331213291050425837697882715845940312676830351034094819923227795696410321038815550946322634583130264571336785225307698146676940216498488370846797446579824187966502172926909144799850244106417823681720623357267671731555733296471840954861623302048440349740043249611844800818854496746683328851368487995951385301703925734762394058904783212400986364345101215028298097273461119000678120401472599461136220372144424860324161668809555155092028359936137444883655585099780678105339755806226566366595833411226313819861965642663669233772160422498379765643730906617324898427608638358981375559671641149166155618602389698433581376502435152299407952024991235667218438422054963839155131106283607573607593939109081830859559002507158801742363648432899641860482426412853623363089407330537690526735799011924652480693449930735303009300555163456542306857464386379407936336753691247285919809907694202230584009227698618514088391119870057226216181248661169011246193490847231491504419602121755999642611447176740098010316255131247625038251091322826957859729685492318628699784690718794639999906958041111647744277468499375699044548995804266558694038907532259689918190002890495104322482144672814587178848624480441462314681583803459662933509900797784916983756215801602305038261338248837684743377904160932707355532859985726961121445753499405868798673873434958130315484740664701444259760315931653921424184164095342273901851573092712723188215182794829923928957026805943561263099997852460726086376418273780295297625007370365669431206539226683490161510006239272144262216343029294466368525288778328759275479573467070061000351936524376049678330892963695220762904856784854788778889974476868311125892130466706529015133804314810206117226310582627578798822774277932576760421669297665045557683627166729583838567504813993913695964969972833943667798846901976174763514733755796298174004985379864578924812564828446723969146044348256738894604468014888097609098926543183853850900406105324018819930943116884239257913654168014160968188781066242248008181834701853643106250100400879587874412869230778639677063927620713603930384961604016001548296197515018224728819046802980721295826987564699485000572643121623963676174155327041857516118523843267734371520963826113633056984543849138660116624101671251031090705872914563724570956020551625339070331831192888151424962367886740476809436118479239600451110632064672945512360058015386201627411600082814960651089254352658900803540321332966082273672677904419487606405640604742748401707048160056607929416739443734848597088180014001912311340699091356536120188213388365652039909400666315322686622238494404680167267259743827239030128492947551727638047490851663157466213699602723059506308690610814515371235922200882775343455336154089465797953812729221641857921249326722186906735951932666042791526549917898219295835698799409266059911586150296194458853864769839649364384185866541740587203950345866432242606409258063483008565850737775871837296774651975615478749610451195129326976283112425352492074809506127482557727281295697448453152345541501083982399488404507880191061417245055526240773773573972874783817518156349930365495641255621229498447712008763123081484831654017572504273770765032279671301439161482473902132371978905245281452652970977165752326634716586722731942546431176505016924750942587670576887115576752847844426584926484496517915483346611736164022711423476223391516028330943597332139431976822429186767935992665230169073630036034448543650198528024888548514281738578791719061499864973331824960110397516450995224698171182776671031987263550995913210856084922187948159063921721790184988301935725446039949787882508315338988769623606807616502367020177287595199504723404314531720559532337865127500752607327834815221722778343036650594189820701695855492026486146369403403941754045834547344288958598770659596445876713750069089700453820821292927935380183323136320958570510511667711104807727404100757840831417480173970975878949714863740398715280326199155430782775120700984940830798188264322659092343559761689378047820394398249240791909574864926178341421158252751515983709884199846370023707872808802790907719963951607834165509803280267463756855921290602676014603492048125150371517345060214524309357368264820638522148774011714743389450383880207647247400680864828062362899312527889007819386381528378861319937829012327891702764189113538853291368532655935816676434122970151871570712704248722774140425645034513202559320134486592038025138390125651804448285833601142746210121374979629617454483241775999206328769048796751393791551960919427379540706989491507086604755173951635299585667448918488732346069240897068847940885332689537957661912603619822924716837146039993115319641782716309919293088928103477741617499715041678325591082153556298242113537570324181174284920851507849414902052786575664801913047571347132572264741767874451355389249959431768839024164960875512920676548496914331577056427338274074012471391490427385217889423717103705213562475361223086035806672201665044698652474885157140470191276192110078944882106648719558533971073477985388757254746761348513364477701507477930906973317992759948189971996170814420252582849437184907258044135154263715860785347316534053710034680985401046045622370684514676465369793575318018982493864049334561483133348151207720811148905113637199319171376209870789130461422935651757804433991581960583550699134861145406904564702482046722422725342645186636886942066398594138852269364163356862713127634634010320844538254875691817914954088906189313896466846007631706170878408040495198546968323018058937748884075638359640761920477609121880244915746498819545341880970409415978414938239605300051589847091027101992452891078985973717425143277792764682231220495840431186740618162995773255581094554283818121764956395294645161805389739724960786576140140617385187409902575154402382884977131020577204160526372275687276539208866176194727027450358522561564967845774099680434987971381101982281718694573529834640489355138744535859860531847411437059244035393326164714629341306868863157382291329875714810602159894420518016406652331228866072079467564705963445439251952184324183825282853108632207443963587229380589291593699802752953757185953107316057867846283390641005232759090169141795004965269,16022499516175037582347205524907807259095341819003571917609664975265904990904399270056252175504902105650201066303789884704783293641539744816666469015283282626165409506693962759336291829266267719510380115325537312869209309030948338374704346082426463680475046306610349584677575484913537351894541558384118939777098985632927052979800999057071002663021787225736520167315481649422552068140924233273224168812938461696129977809495458240096596839630037372154724246339275482376929122676051652942928968543698305562278721771660156570588476755170746666105902523820043905517688887407273093592011442221259111570971858856805960927216969087784714222427621784695775993762602450744199405598188962592382330308917851800037778663756320343280361439976356980869654370128784692751505273175800072615594641510647003086211582817783019547760293570591386712332819987879547060398727474928056194865150739267440722351321026230300590239525782071917248582593871844616400984220587334753119381573072753848468023792462447583055959839740200261862556088007370106468782286030980412677786110664418599548413948400131427937415755939241158299423432629239911023702528571832887216118350629303990162073345827696196998444953131720481127149269440295728619564007875337866715360114563148572333128908003198503794028782152717406475809108972963285439291848,[⟨-4,3,0,36⟩,⟨-4,3,1,37⟩,⟨-4,3,2,47⟩,⟨-4,3,3,38⟩,⟨-4,3,4,46⟩,⟨-4,3,5,39⟩,⟨-4,3,6,45⟩,⟨-4,3,7,40⟩,⟨-4,3,8,44⟩,⟨-4,3,9,41⟩,⟨-4,3,10,42⟩,⟨-4,3,11,43⟩,⟨-3,3,0,36⟩,⟨-3,3,1,37⟩,⟨-3,3,2,47⟩,⟨-3,3,3,38⟩,⟨-3,3,4,46⟩,⟨-3,3,5,39⟩,⟨-3,3,6,45⟩,⟨-3,3,7,40⟩,⟨-3,3,8,44⟩,⟨-3,3,9,41⟩,⟨-3,3,10,42⟩,⟨-3,3,11,43⟩,⟨-2,2,0,24⟩,⟨-2,2,1,25⟩,⟨-2,2,2,35⟩,⟨-2,2,3,26⟩,⟨-2,2,4,34⟩,⟨-2,2,5,27⟩,⟨-2,2,6,33⟩,⟨-2,2,7,28⟩,⟨-2,2,8,32⟩,⟨-2,2,9,29⟩,⟨-2,2,10,30⟩,⟨-2,2,11,31⟩,⟨-2,3,0,36⟩,⟨-2,3,1,37⟩,⟨-2,3,2,47⟩,⟨-2,3,3,38⟩,⟨-2,3,4,46⟩,⟨-2,3,5,39⟩,⟨-2,3,6,45⟩,⟨-2,3,7,40⟩,⟨-2,3,8,44⟩,⟨-2,3,9,41⟩,⟨-2,3,10,42⟩,⟨-2,3,11,43⟩,⟨-1,2,0,24⟩,⟨-1,2,1,25⟩,⟨-1,2,2,35⟩,⟨-1,2,3,26⟩,⟨-1,2,4,34⟩,⟨-1,2,5,27⟩,⟨-1,2,6,33⟩,⟨-1,2,7,28⟩,⟨-1,2,8,32⟩,⟨-1,2,9,29⟩,⟨-1,2,10,30⟩,⟨-1,2,11,31⟩,⟨0,2,0,24⟩,⟨0,2,1,25⟩,⟨0,2,2,35⟩,⟨0,2,3,26⟩,⟨0,2,4,34⟩,⟨0,2,5,27⟩,⟨0,2,6,33⟩,⟨0,2,7,28⟩,⟨0,2,8,32⟩,⟨0,2,9,29⟩,⟨0,2,10,30⟩,⟨0,2,11,31⟩]⟩,
⟨0,0,0,0,0,[(0,2,1),(-2,-4,1),(0,-2,-2),(2,4,-2)],0,0,0,0,0,0,0,0,0,0,0,0,10783192056990275134861837167399801740944043056640652138121964976567377655814363157333164742718013924302265989802335540864451753540502796666904896453601901768252170435047502149642794527486305080731027261799982854377276167929885862042756839873842260731875791257,782301348659007134311166002762525748180647254727827914,[⟨-3,1,0,13⟩,⟨-3,1,1,13⟩,⟨-3,1,2,23⟩,⟨-3,1,3,14⟩,⟨-3,1,4,22⟩,⟨-3,1,5,15⟩,⟨-3,1,6,21⟩,⟨-3,1,7,16⟩,⟨-3,1,8,20⟩,⟨-3,1,9,17⟩,⟨-3,1,10,18⟩,⟨-3,1,11,19⟩]⟩,
⟨1,-4,2,0,0,[(0,2,3),(-2,-4,1),(2,4,-2)],0,2,3,4,0,0,0,0,24,0,0,0,41589532929414568715386503175573192690149502604283528976847270662386344171402829893236997917645692412974973169876266753025933446719448434921560302355391454710961190313017642767652147780770932595271668591583377042440687708732279729547276573449069396935463700201069237125820603652942829665161854326063056333799864081492214683252490080490962232002452450627517649939042154554307427253189831525320805417434177700124787705388752655982064959465240442928702782517350795347257782082419653653548368540643078571676165145944991470424693071828305397772664804902413091299107501880400839404361269674525052872911811614873378045894626967512769762831784357926491342101761193674967252029254355985612063932336461748734891442625938942270711631894667622012986845269171380914313138672710959321580693614649682496807732939425970296303662914002348747970097135281354215515031880103230181809976747772438841163569365583607078826376304996308094270815510845716256130812421199562216051773519834138319510716829533975172345698246782442251121052992794544434611280702936293786,2880454160709120157360437091307209142674245515953817160546621900092230137281013793730241505415934895103127962775030678249022573928782759268379820755030416722189906802729582039617666125339905404421317150584292273627994,[⟨-7,3,0,37⟩,⟨-7,3,1,37⟩,⟨-7,3,2,47⟩,⟨-7,3,3,38⟩,⟨-7,3,4,46⟩,⟨-7,3,5,39⟩,⟨-7,3,6,45⟩,⟨-7,3,7,40⟩,⟨-7,3,8,44⟩,⟨-7,3,9,41⟩,⟨-7,3,10,42⟩,⟨-7,3,11,43⟩,⟨-5,2,0,25⟩,⟨-5,2,1,25⟩,⟨-5,2,2,35⟩,⟨-5,2,3,26⟩,⟨-5,2,4,34⟩,⟨-5,2,5,27⟩,⟨-5,2,6,33⟩,⟨-5,2,7,28⟩,⟨-5,2,8,32⟩,⟨-5,2,9,29⟩,⟨-5,2,10,30⟩,⟨-5,2,11,31⟩]⟩,
⟨1,-2,0,0,0,[(-2,-4,3),(0,2,1),(0,-2,-2)],-2,-4,3,4,0,0,0,0,2,0,0,0,21074238673154559345327762990358098756302651287964583144128506914639126222113528267646234857555062220822297240800556940279716389174382377987743149711597812372093842397079390809465372348454779936265641124072204660710922108079433798474867253004219894339895488638360881150479513097639840435093950333999707571931371708519112233613892970049519364227319684970227489038373889871578770271431366518111819917883541341121706983087423949825065746035937687457805744185102252350958171839887828991655584780450711034684576112319274087948161594656281986468842633250916566046518905162997871116647425041120728587034693451227971781407716443650886739718707384305953579325309602380505038420081622520266355920381551646809439523683624132981401175564356716743145152658820617357025931335187391811030153376445776347131419607803651759289429677344746296167420533524066907314803424053895639227815613220147964274250559010737469618924704982419110511166872649479685849375976526421406318751846882076912751465997575365872663793796356485539541225784680354430732123296268652953,1437028810549376302039705590348192926419499287578384922481267269042364620054790864389284253271988362065021427666488459039965552829559874782770709087222930063633856707176522899793638733319818435898282482708811853668810,[⟨-5,1,0,15⟩,⟨-5,1,1,15⟩,⟨-5,1,2,24⟩,⟨-5,1,3,16⟩,⟨-5,1,4,23⟩,⟨-5,1,5,17⟩,⟨-5,1,6,22⟩,⟨-5,1,7,18⟩,⟨-5,1,8,21⟩,⟨-5,1,9,19⟩,⟨-5,1,10,20⟩,⟨-5,1,11,20⟩,⟨-4,1,0,14⟩,⟨-4,1,1,14⟩,⟨-4,1,2,23⟩,⟨-4,1,3,15⟩,⟨-4,1,4,22⟩,⟨-4,1,5,16⟩,⟨-4,1,6,21⟩,⟨-4,1,7,17⟩,⟨-4,1,8,20⟩,⟨-4,1,9,18⟩,⟨-4,1,10,19⟩,⟨-4,1,11,19⟩]⟩,
⟨2,-4,2,-2,0,[(0,2,3),(-2,-4,3)],0,2,3,4,-2,-4,3,4,24,2,1,12,768406025400610855130451079763656039448036896258074654507773487678735485138619007236649656357002084617396067487026925037003324743989822948509634750997648959621496589871181519434566901789040679028447903010215328769604017487904852382704066771059365018946980393942774913412560886770807139938596035889463359787784490099593122466792455767277317855022226857619060386427864896556922867904921053327075086506150745370881059232286099319104907882982566945209921789336823707055008907305401246267514355179102722443548132387278479420447721247048269673421098456211106441808120851169199099011380814364981536929313996997913796948288093926295658366164095096436822229242680260341071173743187173716856568672640511115238881669188532891294849996472129957714399083999715787216809942108377096949251995368116193020570944265357843981902886318916735360588770348131754046537597560710341411364995536483323336804895160760407306092067940970007495300029652756131712342764974994388216279822467722948778969095443226027528966088562319746635270756530116595757853693558351611559532721618647670860442767028760343101388508206789101415889620740753934667644670019967479262131630180959917907546290708289906933891121576456242896856215312706686373450728953735799874882136684824948191163510341479060021773728070788565185331097876193307247746218000852929071335623383967633603555909372949795914932309417681143350308153197341482092688325892421953837952876886655013348529743357894597297955319416108707672548599848785551313314714132809123182994965148254674656281210999074932039987902313349574598750616796465996205871290403799393999852426288668147774290640641515507182833172451047823447547629411912909090473601960704673755037492303889808116450072338741090229597144525273604956804168701735339311743379694303560086667317821527269318224370597495845809490770031205705918521446226368727629643078625459339878383882123873424393525627610889521668733151793950781425554570553910686971653488666541882932639789788541953357323218291721653926737808768002133850086785614793248140980875842982435195077242241708812967864863043460142190147744401764388134662116144350163482066728448960963513572333926198448758214434272807012558892523779355648980734742392645816865627055130001129987898395873499837901815188468499694225937913081436388030972296985207808716281028364877472307456705536914904564510684561679212673524565844882069425713378340868570491579834887253595628695026608471929907408867436584125658428998639867141412278149318642765887124137941162441477090020711848601039050177914994026565762544857281429589191862868313063923342559363006748451071812335107790651888418991738032951429726455220566144477341563801217240519510194395678844268210944996835952001691140331149825621240949761307109352073993590399487058567036885545902790348624054116377845444665813246763161371562801794321601451754128305468625801421125051401678850194923383471280840390170480697751221720128226253707623108812793015982999067602714338254920590825069384714980030042455580271985804994245102081662631998678752557210008413159875248056838834238742349858287304165926775030485720929220167282575969610054900607458059210973153263491271635291604649179372199728038492752803901731861538190881557100586379069977336837990848747834240900134209110534721167816360781961788358055423401082360649909847763663152337974523172123433768503768037097271759387966342943381084126898436591749679226691126661732421242747512676195832771612422936947478646356367587026979637334532343776500429840523991423677315793087822983309692062247231029221082752557138790330132225999955007408930119980845266322019438522522080847196995658506705336793048513011445635757640215119681611324085854775131900510800808297717034259061517106838331641421035474137145254814080482335737617475070475216108283175610249222306927648968246299552793347149992558000642800687395865044103620343759375979276931231334866285697476611426007658436319691358104588248548731931718221233617552832442477853214973193329019183290186855831805720540101689497940332878574239465573424821222199617843405820709996812307137913076072670732043188735629131882470201605953198973786914109604232847513053177608107819220217564473069673300120100176518209708442,262853569667112734284236437537010206502221129442555318485180289922508248024424482504382553207629378386863043685493453190154306469158758087327369897296469709477358742472748967140868817565121202932881255743510296945993679225981908907898588897873638088253239506817763367710974051752046128755719651718328250369353708057605828401143529287904788638081062777299175309353765985465236465952322527504102824646036158460476388998185189769157186957949698900115690289049431853059045986913349147475736003930685823398503262964691722533492081741446018010683576870386386208066575761649727786136091116385020740849244530957884694060162563024074493075607815381751607860182297426816961261419947423012621768785405040743533442771893241151394968887010442601009575477962360094217092547513739994439583320156669661738695131439740931752851986541446872341746239184042624220220208094878614514639706,[⟨-9,3,0,39⟩,⟨-9,3,1,39⟩,⟨-9,3,2,48⟩,⟨-9,3,3,40⟩,⟨-9,3,4,47⟩,⟨-9,3,5,41⟩,⟨-9,3,6,46⟩,⟨-9,3,7,42⟩,⟨-9,3,8,45⟩,⟨-9,3,9,43⟩,⟨-9,3,10,44⟩,⟨-9,3,11,44⟩,⟨-8,3,0,38⟩,⟨-8,3,1,38⟩,⟨-8,3,2,47⟩,⟨-8,3,3,39⟩,⟨-8,3,4,46⟩,⟨-8,3,5,40⟩,⟨-8,3,6,45⟩,⟨-8,3,7,41⟩,⟨-8,3,8,44⟩,⟨-8,3,9,42⟩,⟨-8,3,10,43⟩,⟨-8,3,11,43⟩,⟨-7,2,0,27⟩,⟨-7,2,1,27⟩,⟨-7,2,2,36⟩,⟨-7,2,3,28⟩,⟨-7,2,4,35⟩,⟨-7,2,5,29⟩,⟨-7,2,6,34⟩,⟨-7,2,7,30⟩,⟨-7,2,8,33⟩,⟨-7,2,9,31⟩,⟨-7,2,10,32⟩,⟨-7,2,11,32⟩,⟨-6,2,0,26⟩,⟨-6,2,1,26⟩,⟨-6,2,2,35⟩,⟨-6,2,3,27⟩,⟨-6,2,4,34⟩,⟨-6,2,5,28⟩,⟨-6,2,6,33⟩,⟨-6,2,7,29⟩,⟨-6,2,8,32⟩,⟨-6,2,9,30⟩,⟨-6,2,10,31⟩,⟨-6,2,11,31⟩]⟩,
⟨2,-2,0,-1,-1,[(-1,1,1),(0,-2,1)],-1,1,1,2,0,-2,1,2,2,12,6,1,4849623921725854548602686362050308379379683120239861313685363369156184420552758697747942392069034851237612267571489873494785902017319924969289665472706865669077662036385923402916378563128567090260326616077815988343178010150986568835506415241906629917860351724153402596531672179974100076008591578953074274999387169061265050865767698141627503240569622459950683229300545924545914217786938583175492634289659046978259882811770835364876642234775694464165448115542945195951884676361822645870801913187423905927097668466056952105772353579827647909022071604211451662202482137533220750353337839335308744768569838239216221085571176776191423323142592406466101418750498838238201803286578230527805221553792008521584331713738292412780930614947559426501056140886457471702553554967396858332265235581906211051489725427352835080257244276844096319090756620055242378412439664969948360958341011813488032349828056784372757789414517436875393589706206811682950567169541610898494554220414222859354998514151835667619819493324890019738878518955925222120166254490448332345600385147003047769295940838076241094331086172904418623232196053297825776504021939493424998149064687320165380749629302552452193682727185969939506290167579268317925280575436244875469975791083942931438922461966846815803818178802042068760123888020799371982908785348160190847248868407241380083596591522057141067332097679009247077813552223450397812196349065983098436076255976810093548184755458346640330143165308974997962749988647336955646745357812556545420412500798732874260759931364516094433436294774118717445073185832386384102418404719227889775298324369658848744448631906517863255187674184860835264647307022039682168937229589155096748482987565750467487228197041906044315798442505339602344824178915736537675550506644809599624487311190561147117108448934799256101078710424908860394685997918506380878102163046449851835272610558625700236642235585091810575192339862070132238331958882577240155024624756819934781931572400303027580104741357843059216906006009901246508709287654011261615777225587736862001976815504191451462473663607591736910857138450843,4065668280558186379831835789070663604799339262996972910366399055014399960419110466228962562034930224809721315405313720527360818224696401809073154871457939368970561778812236774540327807601536425273079112930667961966455548622856103720021566046253339154346715000389840509819868000055841666311875803725500696019693426009239756706100520303041266123218596011288009006001234480199455634993356836026249826981477044351319183036892183692943803,[⟨-3,-1,0,14⟩,⟨-3,-1,1,12⟩,⟨-3,-1,2,4⟩,⟨-3,-1,3,11⟩,⟨-3,-1,4,5⟩,⟨-3,-1,5,10⟩,⟨-3,-1,6,6⟩,⟨-3,-1,7,9⟩,⟨-3,-1,8,7⟩,⟨-3,-1,9,8⟩,⟨-3,-1,10,8⟩,⟨-3,-1,11,7⟩,⟨-2,-1,0,13⟩,⟨-2,-1,1,11⟩,⟨-2,-1,2,3⟩,⟨-2,-1,3,10⟩,⟨-2,-1,4,4⟩,⟨-2,-1,5,9⟩,⟨-2,-1,6,5⟩,⟨-2,-1,7,8⟩,⟨-2,-1,8,6⟩,⟨-2,-1,9,7⟩,⟨-2,-1,10,7⟩,⟨-2,-1,11,6⟩]⟩]

def cfg : GalCert.Cfg 12 := ⟨adj, (0, 0, 0), 24, regsData, 0, 0⟩

set_option maxHeartbeats 0 in
theorem hh : cfg.head = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr0 : PLift (cfg.regOk 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr1 : PLift (cfg.regOk 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr2 : PLift (cfg.regOk 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr3 : PLift (cfg.regOk 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr4 : PLift (cfg.regOk 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr5 : PLift (cfg.regOk 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr6 : PLift (cfg.regOk 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr7 : PLift (cfg.regOk 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr8 : PLift (cfg.regOk 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr9 : PLift (cfg.regOk 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr10 : PLift (cfg.regOk 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr11 : PLift (cfg.regOk 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr12 : PLift (cfg.regOk 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr13 : PLift (cfg.regOk 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr14 : PLift (cfg.regOk 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr15 : PLift (cfg.regOk 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr16 : PLift (cfg.regOk 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr17 : PLift (cfg.regOk 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr18 : PLift (cfg.regOk 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr19 : PLift (cfg.regOk 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr20 : PLift (cfg.regOk 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr21 : PLift (cfg.regOk 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr22 : PLift (cfg.regOk 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr23 : PLift (cfg.regOk 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr24 : PLift (cfg.regOk 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr25 : PLift (cfg.regOk 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr26 : PLift (cfg.regOk 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr27 : PLift (cfg.regOk 27 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hqAll : PLift ((List.range 28).all cfg.certRow = true) := ⟨by decide +kernel⟩

theorem hc : cfg.check = true := by
  have e : cfg.regs.length = 28 := by decide +kernel
  refine GalCert.Cfg.check_of_parts cfg hh (fun r hr => ?_) (fun r hr => ?_)
  · rw [e] at hr; interval_cases r
    exacts [hr0.down, hr1.down, hr2.down, hr3.down, hr4.down, hr5.down, hr6.down, hr7.down, hr8.down, hr9.down, hr10.down, hr11.down, hr12.down, hr13.down, hr14.down, hr15.down, hr16.down, hr17.down, hr18.down, hr19.down, hr20.down, hr21.down, hr22.down, hr23.down, hr24.down, hr25.down, hr26.down, hr27.down]
  · rw [e] at hr; exact GalCert.Cfg.all_range hqAll.down hr

set_option maxHeartbeats 0 in
theorem hV : cfg.vbound 70 = true := by decide +kernel

theorem hball : ∀ n, ball n = GalCert.ball cfg.adj cfg.x0 n
  | 0 => rfl
  | n + 1 => by rw [ball, GalCert.ball, hball n]; rfl

theorem ha (n : ℕ) (hn : 1 ≤ n) : a n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a, hball, hball]
  exact GalCert.Cfg.card_step hc k

set_option maxRecDepth 100000 in
def Avals : List ℕ := [1,4,8,12,16,21,27,33,38,42,46,50,54,58,62,66,70,75,81,87,92,96,100,104,108,112,116,120,124,129,135,141,146,150,154,158,162,166,170,174,178,183,189,195,200,204,208,212,216,220,224,228,232,237,243,249,254,258,262,266,270,274,278,282,286,291,297,303,308,312,316,320,324,328,332,336,340,345,351,357,362,366,370,374,378,382,386,390,394,399,405,411,416,420,424,428,432,436,440,444,448,453,459,465,470,474,478,482,486,490,494,498,502,507,513,519,524,528,532,536,540,544,548,552,556,561,567,573,578,582]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA0 : (List.range' 0 4).map cfg.Af = [1,4,8,12] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA1 : (List.range' 4 4).map cfg.Af = [16,21,27,33] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA2 : (List.range' 8 4).map cfg.Af = [38,42,46,50] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA3 : (List.range' 12 4).map cfg.Af = [54,58,62,66] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA4 : (List.range' 16 4).map cfg.Af = [70,75,81,87] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA5 : (List.range' 20 4).map cfg.Af = [92,96,100,104] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA6 : (List.range' 24 4).map cfg.Af = [108,112,116,120] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA7 : (List.range' 28 4).map cfg.Af = [124,129,135,141] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA8 : (List.range' 32 4).map cfg.Af = [146,150,154,158] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA9 : (List.range' 36 4).map cfg.Af = [162,166,170,174] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA10 : (List.range' 40 4).map cfg.Af = [178,183,189,195] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA11 : (List.range' 44 4).map cfg.Af = [200,204,208,212] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA12 : (List.range' 48 4).map cfg.Af = [216,220,224,228] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA13 : (List.range' 52 4).map cfg.Af = [232,237,243,249] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA14 : (List.range' 56 4).map cfg.Af = [254,258,262,266] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA15 : (List.range' 60 4).map cfg.Af = [270,274,278,282] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA16 : (List.range' 64 4).map cfg.Af = [286,291,297,303] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA17 : (List.range' 68 4).map cfg.Af = [308,312,316,320] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA18 : (List.range' 72 4).map cfg.Af = [324,328,332,336] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA19 : (List.range' 76 4).map cfg.Af = [340,345,351,357] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA20 : (List.range' 80 4).map cfg.Af = [362,366,370,374] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA21 : (List.range' 84 4).map cfg.Af = [378,382,386,390] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA22 : (List.range' 88 4).map cfg.Af = [394,399,405,411] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA23 : (List.range' 92 4).map cfg.Af = [416,420,424,428] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA24 : (List.range' 96 4).map cfg.Af = [432,436,440,444] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA25 : (List.range' 100 4).map cfg.Af = [448,453,459,465] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA26 : (List.range' 104 4).map cfg.Af = [470,474,478,482] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA27 : (List.range' 108 4).map cfg.Af = [486,490,494,498] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA28 : (List.range' 112 4).map cfg.Af = [502,507,513,519] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA29 : (List.range' 116 4).map cfg.Af = [524,528,532,536] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA30 : (List.range' 120 4).map cfg.Af = [540,544,548,552] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA31 : (List.range' 124 4).map cfg.Af = [556,561,567,573] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA32 : (List.range' 128 2).map cfg.Af = [578,582] := by decide +kernel

set_option maxRecDepth 100000 in
theorem hAv : (List.range 130).map cfg.Af = Avals := by
  rw [List.range_eq_range']
  exact GalCert.Cfg.rmap_app cfg.Af 0 4 126 hA0 (GalCert.Cfg.rmap_app cfg.Af 4 4 122 hA1 (GalCert.Cfg.rmap_app cfg.Af 8 4 118 hA2 (GalCert.Cfg.rmap_app cfg.Af 12 4 114 hA3 (GalCert.Cfg.rmap_app cfg.Af 16 4 110 hA4 (GalCert.Cfg.rmap_app cfg.Af 20 4 106 hA5 (GalCert.Cfg.rmap_app cfg.Af 24 4 102 hA6 (GalCert.Cfg.rmap_app cfg.Af 28 4 98 hA7 (GalCert.Cfg.rmap_app cfg.Af 32 4 94 hA8 (GalCert.Cfg.rmap_app cfg.Af 36 4 90 hA9 (GalCert.Cfg.rmap_app cfg.Af 40 4 86 hA10 (GalCert.Cfg.rmap_app cfg.Af 44 4 82 hA11 (GalCert.Cfg.rmap_app cfg.Af 48 4 78 hA12 (GalCert.Cfg.rmap_app cfg.Af 52 4 74 hA13 (GalCert.Cfg.rmap_app cfg.Af 56 4 70 hA14 (GalCert.Cfg.rmap_app cfg.Af 60 4 66 hA15 (GalCert.Cfg.rmap_app cfg.Af 64 4 62 hA16 (GalCert.Cfg.rmap_app cfg.Af 68 4 58 hA17 (GalCert.Cfg.rmap_app cfg.Af 72 4 54 hA18 (GalCert.Cfg.rmap_app cfg.Af 76 4 50 hA19 (GalCert.Cfg.rmap_app cfg.Af 80 4 46 hA20 (GalCert.Cfg.rmap_app cfg.Af 84 4 42 hA21 (GalCert.Cfg.rmap_app cfg.Af 88 4 38 hA22 (GalCert.Cfg.rmap_app cfg.Af 92 4 34 hA23 (GalCert.Cfg.rmap_app cfg.Af 96 4 30 hA24 (GalCert.Cfg.rmap_app cfg.Af 100 4 26 hA25 (GalCert.Cfg.rmap_app cfg.Af 104 4 22 hA26 (GalCert.Cfg.rmap_app cfg.Af 108 4 18 hA27 (GalCert.Cfg.rmap_app cfg.Af 112 4 14 hA28 (GalCert.Cfg.rmap_app cfg.Af 116 4 10 hA29 (GalCert.Cfg.rmap_app cfg.Af 120 4 6 hA30 (GalCert.Cfg.rmap_app cfg.Af 124 4 2 hA31 (hA32))))))))))))))))))))))))))))))))

set_option maxHeartbeats 0 in
theorem hrec : ∀ k, (([(1, 11), (-3, 10), (4, 9), (-3, 8), (1, 7), (1, 5), (-3, 4), (4, 3), (-3, 2), (1, 1)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide)
    (GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 0 in
theorem hgfw : ∀ n < 70 + 2 * cfg.L, ((GalCert.csOf [1, -3, 4, -3, 1, 0, 1, -3, 4, -3, 1] 11).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem hsmall : ∀ n < 11, GalCert.conv a [1, -3, 4, -3, 1, 0, 1, -3, 4, -3, 1] n = ([1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1] : List ℤ).getD n 0 := by
  have e : a = fun n => if n = 0 then 1 else if n < 130 then (Avals.getD n 0 : ℤ) else (cfg.A n : ℤ) := by
    funext n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rfl
    · have h0 : n ≠ 0 := by omega
      rw [if_neg h0]
      split_ifs with h2
      · rw [ha n h, GalCert.Cfg.A_of_list hAv h2]
      · exact ha n h
  rw [e]
  decide +kernel

end P311332

open PowerSeries OMA.S_oeis_a311332 in
theorem OMA.solution : type_of% @OMA.S_oeis_a311332.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 11 := ⟨n - 11, by omega⟩
    have h := P311332.hrec k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    rw [show k + 11 - 1 = k + 10 by omega,
      show k + 11 - 2 = k + 9 by omega,
      show k + 11 - 3 = k + 8 by omega,
      show k + 11 - 4 = k + 7 by omega,
      show k + 11 - 6 = k + 5 by omega,
      show k + 11 - 7 = k + 4 by omega,
      show k + 11 - 8 = k + 3 by omega,
      show k + 11 - 9 = k + 2 by omega,
      show k + 11 - 10 = k + 1 by omega,
      P311332.ha (k + 11) (by omega),
      P311332.ha (k + 10) (by omega),
      P311332.ha (k + 9) (by omega),
      P311332.ha (k + 8) (by omega),
      P311332.ha (k + 7) (by omega),
      P311332.ha (k + 5) (by omega),
      P311332.ha (k + 4) (by omega),
      P311332.ha (k + 3) (by omega),
      P311332.ha (k + 2) (by omega),
      P311332.ha (k + 1) (by omega)]
    linarith
  · have hD : ((X - 1)^2*(X^2 + 1)*(X^2 - X + 1)*(X^4 - X^2 + 1) : PowerSeries ℤ) = GalCert.polyOf [1, -3, 4, -3, 1, 0, 1, -3, 4, -3, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : (X^10 + X^9 + X^7 + X^6 + X^5 + X^4 + X^3 + X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from P311332.hc P311332.hV a P311332.ha _ _ 11 (by decide) (by decide) P311332.hgfw P311332.hsmall
