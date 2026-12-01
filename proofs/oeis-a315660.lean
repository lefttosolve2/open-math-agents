import OMAStatements.S_oeis_a315660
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


namespace P315660
open OMA.S_oeis_a315660

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 26) := [
⟨0,0,0,0,0,[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)],0,0,0,0,0,0,0,0,0,0,0,0,48445363444539382307341935103538203405846481352416039848870731243540955726013894968852852140808628518245711232840109942301397987959938130948291440372874453499111813804219701013836534930704139277370254568422460587284210027719197912399545472831948556891931925231490980581497241311974914990732242403759213012586968616399027467339684325466232797109719402977848897312265762261209418852511415807044566595689338077229781309939171537378248110203965622404094087818002639343505955712621010660042006748515275503990264832878767800620461800736889704276963705559189165129335093,1617994406996244474863125028617599932985765035638714605209611975804874670124346791365229831043837514333599360795803840,[⟨0,0,0,2⟩,⟨0,0,1,2⟩,⟨0,0,2,3⟩,⟨0,0,3,2⟩,⟨0,0,4,3⟩,⟨0,0,5,4⟩,⟨0,0,6,1⟩,⟨0,0,7,1⟩,⟨0,0,8,3⟩,⟨0,0,9,4⟩,⟨0,0,10,4⟩,⟨0,0,11,6⟩,⟨0,0,12,1⟩,⟨0,0,13,2⟩,⟨0,0,14,1⟩,⟨0,0,15,2⟩,⟨0,0,16,3⟩,⟨0,0,17,4⟩,⟨0,0,18,0⟩,⟨0,0,19,1⟩,⟨0,0,20,3⟩,⟨0,0,21,4⟩,⟨0,0,22,5⟩,⟨0,0,23,5⟩,⟨0,0,24,2⟩,⟨0,0,25,5⟩]⟩,
⟨1,-2,-1,0,0,[(1,-2,0),(-1,2,0),(-2,-1,5)],-2,-1,5,5,0,0,0,0,9,0,0,0,16235382308050740094812515089117646703020739205628101215998864478209198465097477295682886456947027030599824284144135408834220000485608827930479572878453730476534072494212699736960335556413308155709618612225360315120178346551710277297391661742173755299774379744651210358081800587506766752722715730500740771325216641764564841218895944722714006439298544909605441780461010987058559831970980207004328458791777407323433396375560017100092716405060771925514553646497184055711125794926379434139829131979492185148937162510792146435980205713604803719762394610901026214894761806357688565752813187360110924330778780191064471860785752246972757947678562691756883250522907465390215779909284720389859415089261623946232791556282679324963049824519713326527509386515776163263078491981048263069180227674828580042978499098711341144896892549089876411518802914434318308038243521256081856146949000334399195505219755998360693686243552932898709676780448183670771773900092100779138740571870291851817420559723635035959486818993711429859873259786246995999865745626209188966443023567324103592565378816598096524442683562979961730475154820235602802504757375287,1665902746455537675782520691424639076133767303246549199464945651604263531001595678873394244233950556953423085732335298753190672877523122999295581908891939737052934096242193176900306453096960475663346199912416163241567787740954269614273,[⟨-2,-1,0,10⟩,⟨-2,-1,1,10⟩,⟨-2,-1,2,11⟩,⟨-2,-1,3,9⟩,⟨-2,-1,4,9⟩,⟨-2,-1,5,10⟩,⟨-2,-1,6,9⟩,⟨-2,-1,7,9⟩,⟨-2,-1,8,8⟩,⟨-2,-1,9,6⟩,⟨-2,-1,10,9⟩,⟨-2,-1,11,8⟩,⟨-2,-1,12,10⟩,⟨-2,-1,13,8⟩,⟨-2,-1,14,10⟩,⟨-2,-1,15,8⟩,⟨-2,-1,16,7⟩,⟨-2,-1,17,8⟩,⟨-2,-1,18,10⟩,⟨-2,-1,19,9⟩,⟨-2,-1,20,7⟩,⟨-2,-1,21,7⟩,⟨-2,-1,22,8⟩,⟨-2,-1,23,9⟩,⟨-2,-1,24,8⟩,⟨-2,-1,25,7⟩]⟩,
⟨1,-1,-2,0,0,[(2,-1,0),(-2,1,0),(-1,-2,5)],-1,-2,5,5,0,0,0,0,9,0,0,0,39448659761809859165754933882230135176819479483976629678397524388713716898099866165371908103136328462464680408039494851839878142237407826366003310853439550158098038726883504133556663957414273557850726739523641295537184670471141250874403097892540170571413047837554033400728169266414692593028363908437506371785453533878317200473452915422867414497119292164969064759358503567030303762896313344596946248898011246873885537616874880799563090528667707653983366929427609665383269882652895274818456364214303323860456895569122508722095172418028926981235508025707262201148223277927674487920209838119958823484061677446823132523485236454608325247947930100554706734008768560783464278859576319476763542632213114342513290368235185121285642632310988745084042187789424598636146189717788164701677886047051081696109096037380041156102107161216232309918763554845625183518790298896103323083207507375030077610512011495067102470339911191443316753594985090593447372946971831720288964362820369597465585317182631925989466299632672503889977841212908222802390554437337596947880112752730256347115352709315846239917012515825484130496397664551374772701731923882,3310457727933663079498778636393278104998778258258502804108816798420071556906356392100874399543872145773333654746732269047412717284164503702063881212496150284520654827442857780631562753401800043921372593531837170860383645359436519997607,[⟨-1,-2,0,8⟩,⟨-1,-2,1,11⟩,⟨-1,-2,2,12⟩,⟨-1,-2,3,11⟩,⟨-1,-2,4,12⟩,⟨-1,-2,5,13⟩,⟨-1,-2,6,8⟩,⟨-1,-2,7,10⟩,⟨-1,-2,8,11⟩,⟨-1,-2,9,10⟩,⟨-1,-2,10,13⟩,⟨-1,-2,11,14⟩,⟨-1,-2,12,9⟩,⟨-1,-2,13,8⟩,⟨-1,-2,14,10⟩,⟨-1,-2,15,10⟩,⟨-1,-2,16,9⟩,⟨-1,-2,17,12⟩,⟨-1,-2,18,9⟩,⟨-1,-2,19,9⟩,⟨-1,-2,20,10⟩,⟨-1,-2,21,11⟩,⟨-1,-2,22,13⟩,⟨-1,-2,23,14⟩,⟨-1,-2,24,9⟩,⟨-1,-2,25,12⟩]⟩,
⟨1,1,-1,0,0,[(1,1,0),(-1,-1,0),(1,-1,2)],1,-1,2,2,0,0,0,0,9,0,0,0,16346590390196892327219017605802172129290832373525250721299372043477755974884479445908644396661617128399019619664358026796710216979753156285627491889050853477101322602706934391563085948836657089774761211455320667682540497959238096242853775470410989343116936092134558213540106843350074602179968274568509626863073372294065021037778416051431181916608170342708810902899718053208627979413430233288074064495205850868064450378437132717573566813549720305055278643021859990674455703260764019219235651634463498786057058824724011417748168960511094954051653715600350966734103824269543390992530867667439934503196294013146362170244675167730469382616939977247801247204096361819471643675058435333691702487639045149271896854046776950318561446768707003890138539981776920888373582952979685516049648348242516225198519164485401364932758212693625577958542935032459537218402472298902828947560083786132913173368149209866498488780532389173959677656825714613807749059628297285401701741521800164446687808165617888967441275162251780881464767213820235851991345131338027577606563781769018826822788173903786714468316108759445520674852918322523799442134054827,4080724272428637006263176705832954627284559217436276916132149713524800517373675529824077912848837535658554178027978850105135917137970281629044770500224275896059535252172925555505092731747439927258541931664363575610281203832602586625963,[⟨1,-1,0,8⟩,⟨1,-1,1,11⟩,⟨1,-1,2,12⟩,⟨1,-1,3,11⟩,⟨1,-1,4,12⟩,⟨1,-1,5,13⟩,⟨1,-1,6,9⟩,⟨1,-1,7,10⟩,⟨1,-1,8,12⟩,⟨1,-1,9,13⟩,⟨1,-1,10,13⟩,⟨1,-1,11,15⟩,⟨1,-1,12,8⟩,⟨1,-1,13,10⟩,⟨1,-1,14,10⟩,⟨1,-1,15,11⟩,⟨1,-1,16,12⟩,⟨1,-1,17,13⟩,⟨1,-1,18,9⟩,⟨1,-1,19,10⟩,⟨1,-1,20,12⟩,⟨1,-1,21,13⟩,⟨1,-1,22,14⟩,⟨1,-1,23,14⟩,⟨1,-1,24,11⟩,⟨1,-1,25,14⟩]⟩,
⟨1,2,1,0,0,[(-1,2,0),(1,-2,0),(2,1,5)],2,1,5,5,0,0,0,0,9,0,0,0,16346590390196892327219023492749797734174562534781517491116113243668409284974901983988496799587915152773627608599775381563503935812536896655293551634783535379054010031774278485705670097782345587400818710098795439445301884127507511884172557997334279940082650670360505350764979756119191784597182205739365212976514913029028648790003455978469114547502558517476649308404536828690310851665555933552135212578068932928006053440675154498383901186200534752402997720055931368756501811288373426995318166154063976781067740101075467707877696419358164703348014960132932788813429351808250391265339361582173296986230707413429192481201716138222498689626025990330086683220426568390604522336338153145652030320720221675346879914965491592058777772588135091270820932225668853216009925607312286827806936300017594699105884973311490325771435482805394269999252399889172701601048774950631562034335511206420667814674615178434155633152901209748989268755919850696798382000882873051398830634373189140477615990038937782445833303871818780455580615181457837148595014104288491811072709822665574891456951877450099969000709176906630953608673685694050638165989056813,4080918343112741858979660385554629164152974441543426731104173451448415900421723437809552243137822981409541853693855179378490622772454872843294671950595034297309166415764782572324165829247543896667296108225987949842671522164492239057197,[⟨2,1,0,10⟩,⟨2,1,1,10⟩,⟨2,1,2,10⟩,⟨2,1,3,11⟩,⟨2,1,4,12⟩,⟨2,1,5,12⟩,⟨2,1,6,10⟩,⟨2,1,7,10⟩,⟨2,1,8,12⟩,⟨2,1,9,13⟩,⟨2,1,10,13⟩,⟨2,1,11,15⟩,⟨2,1,12,9⟩,⟨2,1,13,11⟩,⟨2,1,14,9⟩,⟨2,1,15,11⟩,⟨2,1,16,13⟩,⟨2,1,17,13⟩,⟨2,1,18,10⟩,⟨2,1,19,11⟩,⟨2,1,20,12⟩,⟨2,1,21,13⟩,⟨2,1,22,14⟩,⟨2,1,23,14⟩,⟨2,1,24,12⟩,⟨2,1,25,14⟩]⟩,
⟨1,1,2,0,0,[(-2,1,0),(2,-1,0),(1,2,5)],1,2,5,5,0,0,0,0,9,0,0,0,16457791686811154502133763060387558543161360694846426216368949229300919198759116495653458852360401345759481807805052654634012558828996869067805708683608047171708332007647976197239401191712229505091171072278547554334982133234282176898952855508116214026693659981959894925082279752289597763853243278778347281762938077207468965699714186259479501097376882165037652792013136202029458059472156548818383520805893041017854038732723621768329492085485668055203504000909448072807025167716350343355645373348974786643507593126993728420576601273859779233377062388551263114162052373566014320197985010219199091407839487119444380245839722003223522286885928893139864093845222510789060903923139236630528413696751637092586135708710971876049657871875334375042517246775859143132730631492621754050413835730420768253358985758457835467432942451282061017549211518347404997905679902033939904459556016448976303433194180838201104763901991849669566207135045444258746958543164388105270910696932671647624461311471378823871484301110596873961728297834140782603280971404451097629399960031138537204978936037118984949389258850339665079031014869551959419707930657076,4081112416029376947485317780429908512327711491793824005318980107193164992326707862142573850190883041066470108563715999569770995392108840318935260789064792866596282769388104209385965627443314833252365995553159433100592675554423675715781,[⟨1,2,0,11⟩,⟨1,2,1,8⟩,⟨1,2,2,7⟩,⟨1,2,3,9⟩,⟨1,2,4,9⟩,⟨1,2,5,8⟩,⟨1,2,6,10⟩,⟨1,2,7,9⟩,⟨1,2,8,10⟩,⟨1,2,9,12⟩,⟨1,2,10,9⟩,⟨1,2,11,10⟩,⟨1,2,12,10⟩,⟨1,2,13,11⟩,⟨1,2,14,8⟩,⟨1,2,15,10⟩,⟨1,2,16,12⟩,⟨1,2,17,10⟩,⟨1,2,18,9⟩,⟨1,2,19,10⟩,⟨1,2,20,11⟩,⟨1,2,21,11⟩,⟨1,2,22,10⟩,⟨1,2,23,9⟩,⟨1,2,24,11⟩,⟨1,2,25,11⟩]⟩,
⟨1,-1,1,0,0,[(-1,-1,0),(1,1,0),(-1,1,2)],-1,1,2,2,0,0,0,0,9,0,0,0,16541179088208071018336305083654507526323257966592701405562264442042476992352971093859461816445852820875208253914861981514756943134360154773148736424629471861371237999439316291285921263582759440376125482698010732934965317496672196816809227640137027378664240108128096265174866895723500276560257108139807725366017762623939467119041019021876813795929197036834575594051092582009662974322446084328695174103148678138355053659614497838607472660890751201949966594858276673725980040487590672788169232409970281270037553298922765965703407411246051786469574195920748755954485457600985514479732362638558529006156837613700809321496959384681918572268556150250082251347123388957104970944380093695692263640339403676660708565299641419614400526168035007264666625736566267768792988890722104282708824482816979731498912841560900512409382622723226019170764362488379979717492417073760497136825636625217759972888586598008434945318465750176285649193232737372326813633371494246595586978283824031986833956884538714385448891164483217407787754785457681433771791819925401221642367523877661393458652546413554506829754305561686319773977570449690086108313116982,3317444274788184249958445913623815078503841431595294001616190668999559202788517564691995343639503288243745203161912987679654586376617266865499138250848587958565194306543621616495602899650105304120436615388070069777654423100390872645830,[⟨-1,1,0,11⟩,⟨-1,1,1,8⟩,⟨-1,1,2,8⟩,⟨-1,1,3,7⟩,⟨-1,1,4,6⟩,⟨-1,1,5,6⟩,⟨-1,1,6,10⟩,⟨-1,1,7,8⟩,⟨-1,1,8,7⟩,⟨-1,1,9,8⟩,⟨-1,1,10,5⟩,⟨-1,1,11,4⟩,⟨-1,1,12,10⟩,⟨-1,1,13,10⟩,⟨-1,1,14,9⟩,⟨-1,1,15,8⟩,⟨-1,1,16,9⟩,⟨-1,1,17,6⟩,⟨-1,1,18,9⟩,⟨-1,1,19,9⟩,⟨-1,1,20,8⟩,⟨-1,1,21,7⟩,⟨-1,1,22,5⟩,⟨-1,1,23,4⟩,⟨-1,1,24,9⟩,⟨-1,1,25,6⟩]⟩,
⟨0,0,0,0,0,[(-2,1,1),(1,-2,1),(2,-1,-1),(-1,2,-1)],0,0,0,0,0,0,0,0,0,0,0,0,185467339407011536312383329957410882514195334472617867165216842280271266400686584636697632059676118198392419726334701487810755339420955457143360265150409668225525818019798378675403239723636626134743731386998118583668077384320546085025021370153283755955069489061044137489663661610951793594187137296578072708777667079841876645480698560171615415321412970377475250707303489456213054579678613382591286547418731460740345546396354453947510746736036994969231928215647329104751531011677904586852176076433317711327209919557847911695794276853344655779537704170348361703780641,1313138490366608807264105769985148423128187757071536727033479810713081417648053382740721143547732391697275165829464245,[⟨-1,-1,0,5⟩,⟨-1,-1,1,7⟩,⟨-1,-1,2,8⟩,⟨-1,-1,3,6⟩,⟨-1,-1,4,6⟩,⟨-1,-1,5,7⟩,⟨-1,-1,6,5⟩,⟨-1,-1,7,6⟩,⟨-1,-1,8,5⟩,⟨-1,-1,9,4⟩,⟨-1,-1,10,7⟩,⟨-1,-1,11,8⟩,⟨-1,-1,12,6⟩,⟨-1,-1,13,4⟩,⟨-1,-1,14,7⟩,⟨-1,-1,15,5⟩,⟨-1,-1,16,3⟩,⟨-1,-1,17,6⟩,⟨-1,-1,18,6⟩,⟨-1,-1,19,5⟩,⟨-1,-1,20,4⟩,⟨-1,-1,21,5⟩,⟨-1,-1,22,7⟩,⟨-1,-1,23,8⟩,⟨-1,-1,24,4⟩,⟨-1,-1,25,6⟩]⟩,
⟨1,-2,-1,0,0,[(-2,1,2),(1,-2,1),(-1,2,-1)],-2,1,2,3,0,0,0,0,9,0,0,0,62550729133422826004290891367291477458534237709510387793043218505342626445442909166002188103378308839666151496540473572893709982190919341637811473850953546446413057067697452695316241493189884763709303334747187300634512985261217133058102237802083025428250944757523541018469960598122487846771360128153834295147771152642770582078820976988990874144726081666817302864046933727953563824914198516118362307471021704316725606954612886716879723793986129359142999353611690150733956944957505134438573144966017208612073675212895038493377515264273898733178566326534420968004875402294786484711583558689906778589264248947842454255794046217753253814838403390528608666190507478884322392526240543182715151657938528381758110424058893306965293936910142212275559514489874142565350688306003796633954875670253908931318739477075084036811325667357174176399695106333495516458733615330012317804906738279097698909867601541181702793922209989917364033320964018414574115330435710762449779104061699129731314139526294190069769091649323881389057801083822029081604749338359834336100076361754038524896957207852439512020579331101259339541730697319389833445067854113,1989224511796756903662059949200287589384539555531597679263652820875981994143793111595092542632040901092691610411638441439777316982533260702001867341417340960076045608788807114264113042724061065225581140448310528726641047454962744524983,[⟨-3,-2,0,14⟩,⟨-3,-2,1,16⟩,⟨-3,-2,2,17⟩,⟨-3,-2,3,15⟩,⟨-3,-2,4,15⟩,⟨-3,-2,5,16⟩,⟨-3,-2,6,14⟩,⟨-3,-2,7,15⟩,⟨-3,-2,8,14⟩,⟨-3,-2,9,12⟩,⟨-3,-2,10,15⟩,⟨-3,-2,11,14⟩,⟨-3,-2,12,15⟩,⟨-3,-2,13,13⟩,⟨-3,-2,14,16⟩,⟨-3,-2,15,14⟩,⟨-3,-2,16,12⟩,⟨-3,-2,17,14⟩,⟨-3,-2,18,15⟩,⟨-3,-2,19,14⟩,⟨-3,-2,20,13⟩,⟨-3,-2,21,13⟩,⟨-3,-2,22,14⟩,⟨-3,-2,23,15⟩,⟨-3,-2,24,13⟩,⟨-3,-2,25,13⟩]⟩,
⟨1,-1,-2,0,0,[(1,-2,2),(-2,1,1),(2,-1,-1)],1,-2,2,3,0,0,0,0,9,0,0,0,62578529457576391548019580674411636864443736924258090042523292816040647711919859294037093518751122133707655958701370445772860715023879952871899352145262329968877430416983174724577440101059580499718064355185662969157530418767346739062451619280040866738592192381561814914610564766502979033436156814408724696120325245930027535397479547250930839859645629442189141639700780833980175928902203610108140065034646545027988769211249375437997584232189635109062622631315537888896157926947981877405925594426285586231878609305145301395661507072643382152856511565550642404310288232046479765875803655574948048613410317184255685932040966988751770651606310239511643684988853666286985241149337441866561994439534528106402941452776090245577343141329930721622511170556561884233738384625068901020373152623193600456238631997112685403497309947913991565010036988488130172681869015000253181928844944233151006032109380199768563853982999299873112066737184789700308046292848993650858407159091524852050651640593588666434487834934376689085813748152246224496806677924135574766134988379423635891314715325818874689972157490915669030494644917397519621608429757546,3311816222739748318676190150223990119318810333893323566841303470317770429642054134135429401089187460036989260791103249789866527505498412388517046447600640903764570898556619231065731051344520926862461283151906348880791109340062408836906,[⟨-2,-3,0,14⟩,⟨-2,-3,1,16⟩,⟨-2,-3,2,17⟩,⟨-2,-3,3,15⟩,⟨-2,-3,4,15⟩,⟨-2,-3,5,16⟩,⟨-2,-3,6,14⟩,⟨-2,-3,7,15⟩,⟨-2,-3,8,14⟩,⟨-2,-3,9,13⟩,⟨-2,-3,10,16⟩,⟨-2,-3,11,17⟩,⟨-2,-3,12,15⟩,⟨-2,-3,13,13⟩,⟨-2,-3,14,16⟩,⟨-2,-3,15,14⟩,⟨-2,-3,16,12⟩,⟨-2,-3,17,15⟩,⟨-2,-3,18,15⟩,⟨-2,-3,19,14⟩,⟨-2,-3,20,13⟩,⟨-2,-3,21,14⟩,⟨-2,-3,22,16⟩,⟨-2,-3,23,17⟩,⟨-2,-3,24,13⟩,⟨-2,-3,25,15⟩]⟩,
⟨2,-2,-1,-1,-2,[(-2,1,2),(1,-2,2)],-2,1,2,3,1,-2,2,3,9,9,1,1,753671549678236892814552994130649967696863698990563544407395667489747068383805155141062037615972617138114757255405969058957729325722522658256216045703413164792287513509433193714418441895163832013646037385310919901417596663082544853952897498678979160676448182065118283046930925643143992302299656345638036180187507101447060392703537716835937202535073827655789215802945894512600614883407394927701580829081394959188854702031343508422997618334228428665699386502545556848926265011126858846361581448592637034966302721637537579738683129617057992348550648216815171656016511458716649547372352528451401494458329147454495243411177905013928749661696264838813241361311269804284719750147826324178526471189443824946322587428783433391179388235188639419947646855814240554366649590529606885817475458898781381000752142498902884191405591021640563089145367771510158832601506152672466020555061619310159674719407490605244447995515154445062066906146711503228061645290465345591746416620528784466116896425666956750968075878010560883225456239378607758101443343346282447127126735015393317756308663517387123312108461972875328366999673739666453791157401123036030716794279173082890064415256493742713023051709719495528947331538161379068620196659444527527309310537500967603220026689454011340216131212389678161825114881955765984776690013661266205301403681831426447178753788299601375294878752685647965816880002094212334989953837191288117597082842180390599259237402049182453563019316425885365333573197264857340893977945650027806931639075199075152351486141427119737187113028932034481951186215517703942250530227498278611902030412839750015821139449060897903041297472444267728339636774860575968895786268659345522650918682185233086718234372607886165144837294902509015276440123148743913063109999911017002211981274767542988155574842878550030020454745021771033384973719778063794183845925664288442790925725419229383361041032579579212653881799606688636863178510608241304064463905302184237955057750640053934860456340738361980528905897942894833410340455987847683510474055927687613509375859859379675694504628941215791654156607012551073063770082550425632112446294558110764718069463849754404487049435021697929057854684056562967291411736018145672949251688088668774850446444385672258537546706542925088932725543140500482242883834292506127525560410425505878760239922496824797492899612251112187535287865844725967151630722642900730500943545208182618667549062786919842479004092433362501432710747831081186278741025666322938732185432800605110868996927740316350602620289440304981661185210959803105646557513745928936244735632744105253848052770706738861488711479731972856665946372667160524219808589245976174099476862654911599635313953391256110273230735594756551671589715570616209386732746285928056103250183497329040804482323227132143907497847717702138647265360002529440857809794689891467479315758880328735160290683934202605637677101393481319942653801238212052152710755991990514239104538083727160595290018786587651779372607470543218674875924803268845594851118680128267026388396259527301822413225800308201012268685983554078073732218632161537162317804679413924364516425142653011447988159700619283936521929794339145853871993984394789424664432226535450838569729230568508613752765366505097237118209409369555548731160240566953529291425049610836160156431425091340657331211564237245456127333246988063372548770165690726381351205649832451319785901429081982004979539743194274443431427574837561600659287662802458510970086949708394530904623930056232517563414650609738971111660662023498241607177198904908308289636468476201918568926120442133451292912105170265654476927800362106463713703672885949672299766488419098195112292668435250163254571934465142663670243621728728900576577478105024095835741705967308105860355101880631744095898647760407277128489540854336022725236038572430303754218462140695664478289130047857485740245270328185930713650539612097146453725308993544263675444645811908769118302767251266361608767669837416548234222592044110459464983085966321848886320608566214748965184778072329855158895401412831159331827060091970283343142588397545444501174035890607924311151178227482228905447672499898703971588195786617323916572977811037646292309717999576771447983820664336614818617775253582137957152046605012715701645674663809770181366860942350376618687367251864709298129879433453385392625460243790295219674865677704760555999544932059526069104759631080729543128156213282021192332983440901520141702907204993467924967972825043997536016926357013225945398139381273532321582754989075666970030874761593486260916364696359419603286981917520622783844700294517114414917721420680115760883786478723945096372530645039488599978124902034582027832323345435835017578841415218250877018879180756468348596305257191499745058933357743394871817473069777097279611228127698679628369695869302292514188899286049470437056338249779536378626027253470011052438430612100096163262107022623215771586181088424423584547166582132167817176994591263117360205141259914921656185914735280234488997579245038508927165807572012202992161856444805816467921341516681884729848247636188734208001929523420853745675975063620384654550554048911994692351256942332996733061367910226176286841168795819316813108027149331446408928899728853887785092445488386442441365941635055563526990577360359572343056315519552087798105650297453239669201119242942958898346344991857148770759876515833761259322301929874618669396313722913091326017385142824343276075058380324009453244280463932306243282322338550285600029357047789136886027012036544555557585160922592436493828798632062146233294267945265180987864724142646404816499322037599022380077880080982329017117012720040384271003104411334953006814259829689553311268313961600078938724947889188977444440302045816603734794937477095157837750679039313189875708748963929725124848946739016366276389635283069750756861627529682878815976178685393940158262994183992107985983640556927482374557006681642935149549536463340300195840932905974724320915299548818005918632207023154478928339023377861719234319076983585161126699533710657183007202770602906346177780981369055310096833097674808090325655870434397124344808406621307950812835806361420967677609396603646630543077097679203267079639855723650027475083035468375629033437371044529335121925028841707359220115451841643037014462899846060970449854240782656724896491132232346906629760795119997482218768283517169350383413397762487139202201442987764785754698204838076158833529362853053687682589768575576063891030240247662412058567229661737080597383378288009147373405537064811856415095442788705759857831804091848637112079157391122747925840093412055484585250555342828824094263146257156373497493477143708317439625040487991611491642718208761671086032167443079117713516482879013652296752084670268368320595565418952444066332169565379081425954186346,19006429117931872614728467924780056644244182877164391032144092724098541269787548262511547466612980956041997418584534478073896287966246282921019456554862268459435864720880014184762956051079217884250372380465649148822864677902018240204278355100292934088404391322647696916435756343124362636202599052982462469852986188831909218108256168345043788775127573947056279659809948069269018438612834408612896166779697061989305824808637245570553550071008417767190814679452498729737878895551000920208948404476221327930433694020860485113999902265457324650078404929996036653333964161343003509369548139238619146037957844799742894103864543391646291324300020722195284959125927689101159822446049214958451651869939063922695232390990801312203175866155908368199189600319919751868849479857858863326168860514716145625017875162095426950088726462183166700675497458937293526586757305501898845973214799610428076601673001669976655829427602540271752602963939742285028455961208581845398023901617678094284984330235232049608498326260390962910855079500316010365579502652239130208589692756510349164688750979607621207787539121863015567192905237145848492084309051496616398012222723291995485235384847310663171774768255351920499638321005899248137348122605764218793221073985405374529207748278740651134093701932878907065579691765146875472539518584219413716822534399309004306410620456100486985666569373763202754282374452819136937482872892056576548210474,[⟨-4,-4,0,23⟩,⟨-4,-4,1,25⟩,⟨-4,-4,2,26⟩,⟨-4,-4,3,24⟩,⟨-4,-4,4,24⟩,⟨-4,-4,5,25⟩,⟨-4,-4,6,23⟩,⟨-4,-4,7,24⟩,⟨-4,-4,8,23⟩,⟨-4,-4,9,21⟩,⟨-4,-4,10,24⟩,⟨-4,-4,11,23⟩,⟨-4,-4,12,24⟩,⟨-4,-4,13,22⟩,⟨-4,-4,14,25⟩,⟨-4,-4,15,23⟩,⟨-4,-4,16,21⟩,⟨-4,-4,17,23⟩,⟨-4,-4,18,24⟩,⟨-4,-4,19,23⟩,⟨-4,-4,20,22⟩,⟨-4,-4,21,22⟩,⟨-4,-4,22,23⟩,⟨-4,-4,23,24⟩,⟨-4,-4,24,22⟩,⟨-4,-4,25,22⟩,⟨-3,-3,0,17⟩,⟨-3,-3,1,19⟩,⟨-3,-3,2,20⟩,⟨-3,-3,3,18⟩,⟨-3,-3,4,18⟩,⟨-3,-3,5,19⟩,⟨-3,-3,6,17⟩,⟨-3,-3,7,18⟩,⟨-3,-3,8,17⟩,⟨-3,-3,9,15⟩,⟨-3,-3,10,18⟩,⟨-3,-3,11,17⟩,⟨-3,-3,12,18⟩,⟨-3,-3,13,16⟩,⟨-3,-3,14,19⟩,⟨-3,-3,15,17⟩,⟨-3,-3,16,15⟩,⟨-3,-3,17,17⟩,⟨-3,-3,18,18⟩,⟨-3,-3,19,17⟩,⟨-3,-3,20,16⟩,⟨-3,-3,21,16⟩,⟨-3,-3,22,17⟩,⟨-3,-3,23,18⟩,⟨-3,-3,24,16⟩,⟨-3,-3,25,16⟩,⟨-2,-2,0,11⟩,⟨-2,-2,1,13⟩,⟨-2,-2,2,14⟩,⟨-2,-2,3,12⟩,⟨-2,-2,4,12⟩,⟨-2,-2,5,13⟩,⟨-2,-2,6,11⟩,⟨-2,-2,7,12⟩,⟨-2,-2,8,11⟩,⟨-2,-2,9,9⟩,⟨-2,-2,10,12⟩,⟨-2,-2,11,11⟩,⟨-2,-2,12,12⟩,⟨-2,-2,13,10⟩,⟨-2,-2,14,13⟩,⟨-2,-2,15,11⟩,⟨-2,-2,16,9⟩,⟨-2,-2,17,11⟩,⟨-2,-2,18,12⟩,⟨-2,-2,19,11⟩,⟨-2,-2,20,10⟩,⟨-2,-2,21,10⟩,⟨-2,-2,22,11⟩,⟨-2,-2,23,12⟩,⟨-2,-2,24,10⟩,⟨-2,-2,25,10⟩]⟩,
⟨2,-1,-2,1,-1,[(-1,-1,1),(2,-1,1)],-1,-1,1,3,2,-1,1,3,9,9,1,1,312036462792097087727130800258374106306124787886744369756127623779708950623257920593469497660797883799014653208574193914177267778327181048206454380756386142688483091684692426365617363327899114812983888210533459219141558764527108557180718708283456342108750092625026327826969578130082969620379203447927538235463084740109121172587622849880872031211342212129670339626610107670451239810818406207552207078695273815905371335203879176258421022636981156168466711682126236347460004337656514560678232688502492308896434451421254320160635592970394537437753965542912500351489476301662943930129579840529641668584402411849183295846170979709451884594785503608644250212341346093083329283866864445496359771780254047338664358231940576277867324900769413854356942891635437500800525694061894405632710740438364752681363075590030395419614649716082697417901489821193554741013978571611184887782487964974202303782698444110136850871534955104983433493373868793121798172863252484719269964680629229203533436558927282720051033375760902263568419391499196481517249197947452834646724056478980128734864907088880765302175515060077797575639665129498170699376454087006663704244116559456634346420029848777174657444003977567384526472458362963161258514441896493064189573201994432425908888220651181717593917070885871186852862616401006764371907746425293429285237790016858745634075873734795269380353878346074674502862870012278489775699178875895479809548523509834578893059635568360179682813082709094099523838022387613144958882951665950046519874004493487429509702102250205217265911476694128468057271701618232986410071114344646489347274193401408476046920415098607682149983810564823356767203766972663630808607222037469337258049131364701934337516945067431535292866863839530162145594318288381000202927510640309041220145579664444153995059419387450281315262575944984926583125218196035155086115927086329239305169888903952218050315957313094568528052458250475226884645390012425290438087161388083756581970062905657921214967533030319937734770878563563921310374043949209943808936513027585479016692308240496851456286152644875042374061804537029047278870798417183711076205060237043993748857062129506792148500974314451065984578395406835256515989248257788021782665442785957810210317486730833028756436812685684067633901835245526593260473824059236399818733466629002364963718292466391972988986840489571003658352658666519595412002992611486711080874335340433398238383357426203998497462162050457223051290767281938371639657190398015519899050490600138531925987809964231224972898228961946781240240310813098486341483916941771636148570689431730337222144258675584317060483426953355804200378371110294903989260414559567525896381494798683158213124115753341111070709178030836960149633464208518433245039127608581591276488755885163112719299492971299282392932476230595903482666367283346441691172365075126136484145634806189667356806999946787928393984209673369336050577960591706082487475414011413281206746057561559627593221340070284148351545184820605933034586653525011100295442235181423305979013302610673179612687642864684305844869080358088748571873517737464563698703870376210768766400841929547237151490070260471391160150572118079693145292659374565475170214854079061048734774072672495611120825225231717625884660589004922075083635679065172315412958360365736627777837700458697714587966844098395588805785365158705092819542912352207559350783914275051985510439786138123807569570660845455151615372512036622264016213397762377144809725760791074776919788504483442363486568124620753095524841390416298991537700223698280042727165061476892746132217996080820452746214917789157261826823602883765041495210412621843868915290813252471985284794255412090213516762579779021870815129386793717866073403561885684581555810331415217502635692756487029884943649296533713923773863322170481210352345252742651146789223638559475593853241043995496356403673715200527760722005605213946461357624073507080775144183291582550969058155559210818696782007214731735215008957799769912774299450918029497899186960473080497659269814955071454595196558604656347034876418200035834651966323046134714058458797870364681031751258477496788334611323035919706055159273404590012283887776208611337090245454141183575004679533922145688746696461950886085008748410191572396243679421126185507476094479074053798718027187287368678607655009181224889273798849909066463108241316710442664539142871658735307915144634264205596783688115345249069616631099784926926545289908882484518081006144033874589375031885689358594060171229766970040268317050449836734651071554453624913632940112237571856167599918210642495066360886069071621548219006424685672364092645544858117397886156121860461799772735701027306330995465097899402666280645790687060958227471484725051597571037818374827315450822533501484996780130586096883544637147937992628425020320372246384095954925510439683925121271658399060494525592512961280159225946000506698563433400297136369934445431193420443354951168103513766108676529637989505956608698242201604102933731945242895689404684691794382962401303559870281769079109262777847372382741699742471796888968227792816894840351824432239884058324238279212847762581407309523534449012881221972184655968419310058923247438154128259405016487497363036377244248593560738715823938686882450155508398717279502356582968937068100405199824582457634910215023477940155079294237392804385400716053153580153139817096665022875988110719723488292767530792502409001699494160848591797128527417440522915698927943989434746279701563517119525736000681759184241426417199766934857590002300736128722721286551095781000693338152172012766742894040873911718565800082245190246711666284684099856955730220560478998360216364500977874604277934646513669771133311160277954779501088728605114268908240386327255691781509829849779556909601327689421414761533563856516235678125361267941444179569544374262119294502855412605261090275768930244683883602676907581239942295644715942973421864969116949266063067096990922506967798449275175955994552300487095860722852508748329672770334577246673157884785747026048586471335252990629926957467985594301458066037109417697291859674640809703110202885294257150095036343081908429549770585967152140160972513388186505283910074686763345833880589487177543796281969562893010998864818692918893136970542377732371877808325459479824765376757772127974593800002159555593642425204261675915066073116894260831467322182429379045608853373004977654479233367995103650647236105359181366995104199702536676034094875458795485547712748684348652713323789006546921805763094162609391518794411562988205710810401284202580997316896006874540413238833355984064447359113776257044656279584723488057566666311590075262975841218923480529861127590377365797574533112114303413412752949201092421017179704095987645597107053886370703177164621767405845564647223727370311530502512713578411,37801061032039770273262005386004658448568432125715179651069758159596477092884021191718735308549678455452892794384020679666529102486768421398799707469893286881037319693297886394914781967182053781611969730127738146541773306868500336531997419927522233261008213957763872566378349112144294849029522271908986026414716901858637366667714048970450857398738507069006592570810272248239155921576696172469055936956353647046649647771731014013238904082214510586627733589735942286148464874136489075377874084728705742190947471815654494993330414935566583157022459378276473859196947596296331241291054793197890476747064669097249861881572101967025359597787543739738311986736082514151853976027701324379462312086650703456994984977944365816534240047294150700475696373272714710605110324910101410511839434638636260850306724176586283360962721866426615649055042025728118611926188351952400635320406067907646417399288004150348055282230663248292722377197670272886673872147181863937566231549869383341467481366966108760559138059470168313122756023291373288789854091951659907777634067960989608243274838217658749632632289035588742483511868206817916998342352850402557104138212631551728983603693971594803273615423637949215065967085769787653318336318489694194837405253078187370084091822562442977312613307311941467055593577817904824559755802359306700936821122056828508395053724177441459538433148440596720397079632479053059415045559338224454709130123,[⟨0,-3,0,16⟩,⟨0,-3,1,20⟩,⟨0,-3,2,21⟩,⟨0,-3,3,20⟩,⟨0,-3,4,21⟩,⟨0,-3,5,22⟩,⟨0,-3,6,17⟩,⟨0,-3,7,19⟩,⟨0,-3,8,20⟩,⟨0,-3,9,19⟩,⟨0,-3,10,22⟩,⟨0,-3,11,23⟩,⟨0,-3,12,17⟩,⟨0,-3,13,17⟩,⟨0,-3,14,19⟩,⟨0,-3,15,19⟩,⟨0,-3,16,18⟩,⟨0,-3,17,21⟩,⟨0,-3,18,18⟩,⟨0,-3,19,18⟩,⟨0,-3,20,19⟩,⟨0,-3,21,20⟩,⟨0,-3,22,22⟩,⟨0,-3,23,23⟩,⟨0,-3,24,18⟩,⟨0,-3,25,21⟩,⟨0,-2,0,10⟩,⟨0,-2,1,14⟩,⟨0,-2,2,15⟩,⟨0,-2,3,14⟩,⟨0,-2,4,15⟩,⟨0,-2,5,16⟩,⟨0,-2,6,11⟩,⟨0,-2,7,13⟩,⟨0,-2,8,14⟩,⟨0,-2,9,13⟩,⟨0,-2,10,16⟩,⟨0,-2,11,17⟩,⟨0,-2,12,11⟩,⟨0,-2,13,11⟩,⟨0,-2,14,13⟩,⟨0,-2,15,13⟩,⟨0,-2,16,12⟩,⟨0,-2,17,15⟩,⟨0,-2,18,12⟩,⟨0,-2,19,12⟩,⟨0,-2,20,13⟩,⟨0,-2,21,14⟩,⟨0,-2,22,16⟩,⟨0,-2,23,17⟩,⟨0,-2,24,12⟩,⟨0,-2,25,15⟩,⟨0,-1,0,4⟩,⟨0,-1,1,8⟩,⟨0,-1,2,9⟩,⟨0,-1,3,8⟩,⟨0,-1,4,9⟩,⟨0,-1,5,10⟩,⟨0,-1,6,5⟩,⟨0,-1,7,7⟩,⟨0,-1,8,8⟩,⟨0,-1,9,7⟩,⟨0,-1,10,10⟩,⟨0,-1,11,11⟩,⟨0,-1,12,5⟩,⟨0,-1,13,5⟩,⟨0,-1,14,7⟩,⟨0,-1,15,7⟩,⟨0,-1,16,6⟩,⟨0,-1,17,9⟩,⟨0,-1,18,6⟩,⟨0,-1,19,6⟩,⟨0,-1,20,7⟩,⟨0,-1,21,8⟩,⟨0,-1,22,10⟩,⟨0,-1,23,11⟩,⟨0,-1,24,6⟩,⟨0,-1,25,9⟩]⟩,
⟨2,1,-1,2,1,[(1,-2,1),(1,1,1)],1,-2,1,3,1,1,1,3,9,9,1,1,312569080850478621142201969212210858856163783799022468730006163498580130503941499177697844787962085879902197895733994685681155736992654607184777039923186052104486888764419601453326379884156438250672868025931440442532291134430708104455917567181723638097095310471630460681167887687854377203296635181846447513714179039642979335835670788500559145896477300915098537250799129227766919252961201594753916043758824403870719879727095043428032663989742435421652471436010284100427848122941519136805633661784462225043326508453612117758764456136306165245857228635337583599935765737992658208400934336099125793565501534071563276749388040614298220587342907241737691840033527433699671294146962051918408529968704307676401157870232370533904898602507598251370681642708213001245741620293567441301657587128642777972425778944211294558825298161561085652662162066856155861420024978636152873953936480953187383154303556712639110233599642589479691101761763208663243602052906892760749686403664077776305007135669322367941965910281763939689862659050604144342845400948262423182863522196259661709982993567421795343571276004011381816565039043010817102612064321764402240566717836018581361762134758518594980606439103213277612200324908391183364100481965306596616918845809530965634571655481640980115415633056229720289957306021993545807471322794045232683631845601473867442644917188088027385578493060381178711269692389771209541094883781050641857664529414806273586186273221380671993799553552789890731810460963156780856546142216330709922282194399028193047468692041483271436289306070724577198429738047523463530796365503261099273287543718432834838893497351764137738882507671173846409888155684070503141105740102848032146053103253743108528918663196732123343411706843932936647958837707711583570011157522001619386460388848959494875993503343919277446340264543168844657198812094816493712708238204122141632061837428341603474141677648481783849927406138067783501621763826335115284797552421646988720467703686595494870395160699741020952935287446378872485227128681853980898534938985396139406527256089501693363782235294443241859535330134479242387669098988070593567120111144195578648939074610827880074477216350332570028337410749600805813855038951075014600134816490154519258799187769594905232511326840537518448941884941934342234534163436847279768202994366952709819066197488142300669736717251550731306688113009478543045729241230715888492275292533970693553167625091742985084702720113715897645648320254258331049130242879671159213319483071364465877849336629549356870054822566954809612898707880668426761015526596147077707109009509141743989476319914513116122672277643855541273126035398063981757727397891743795199323576638261354454802120447898833581873202249704604497673182483693436201274615308493130504339603596677269101722787999958217791375329524374062422530086759098518587669276807307871168092931372922511942034780356042210434396913383189012043473454173394701862387266521053428514289614489425065968635064106661410659879006123336579481679269584592820325837633620826836310464888536753083459835495434644075756354672115174453324314309202764847195249649560370476242356563599723240223343779617461319098534285882499062929637119130167783983033092502765876293252304201354319052667075227946965391012565617793305711108728843213519849285449928746982609654039754209430277950603954342156617527191936844335159637500870478750691746933044009819175408695482152077575117052923058698830191556996234570355408961858502574529605373302105033467211820167061182686578564960590841207588544054548811281561965526075537955566041510348716460245803131103743938148436825221310143250917579850900292592272793311490822800011039420725062339631197004281091384695312490105072866291078965250746572258866942299287537042252233862634403466740792580910091729347010705682465224241392747217674254788475531742535662490963803181862975497603999033959802858312803430622105481932786415951635596812773227595083479014522213417087363172812780811440502230832391776050418253211335774899128492133903609156294124559322559134261914323536018224535662415626476853715237439513609353788705523413555873843041163705601503221744295272697478026227564992670156610950078807787150120203550952816937283941131523376173132076233441388550277825445815379468534436212036424235139819131570112157907010900746259759407452236222309422742976143099614629380923197736142309608154648120058398457567241522615575214271428451979833761144840008236260898718658377097030195738668084644736561868414264475881885326563226280210271937537348083686755118593873138309748299233698325907670385254939504091695598366701466137026685154132069957399647944608035883519739837197401244756146702021095627771296534376052512018427809185912469017925940799362327238445733016648445596468447811614779772105366296302705061277925759879706723327223288468929584834684294806763551288735116504923437283823489149732516084477874779040374512732477091494280203647456514392851872811294820575386618967811804164076533018966662933034813667821621462882173751991271117583024830981876645234168932210790457246451599558704401972823722874296961345361058361098995347972079945907474715709548305618565898630155725629576696604565336249342394185029256428403142629970739983561626462422040920486142585781230771383594967117810447079881648517027892057781971786974375582139940876242033757856262156370387825471238943247590926017945310277353988686407246924240733383150203292120865800402299921324838395923452821023541291309435799770916962795850294367883151544850318783995717572131791026652267795861106228837817247862370903319256693211191332264506293529674368983622953848325841246398882443620208037542874079549202419515123294823705210132381852571314152187607734473787721905758114933300020910340480896126761118965991425173564104680414736293360481511738981615617352680463815761581267657423667180797224247187645207470716581106479007607838935824180947292544021881132632495928647522801885484275250142823595657607048322385050362757976727094395240673140911502433078003023730239264844426014486194313297371723943474720789429287262721593974370062986126785139148819303137741203560199617841910953451911041970848688573627387421931964300413155540353416481368243669374469394402776942557756578874734488285909182146403868984820756095545132580340742390755144630097783464649271403804925660580499415420476507996402974436994304165825591742245642331130764234351171304952598232383064025344010238647911895640473950863395523980932310883157398618642280353432846726784361232742779290048821201862973455710586893673055313891742388521822269499333834802859063911758832261100177839909116605241842273286506484746838479623748071552430852564935692464002465502613963172670321505209925729223716056895918104471255221462310098238789833747392462870319964994519826065642468721258070844895649960601631854109746409760,45810906274480955909008587524962304845867678646081440318035311354427339940045993047504276355172129684985856372716448593100899398239336113075673964115597600897968470171550851253737935346024539906300087954288654651697112136368123076830980142642401022420723261691978640038103433166660285493163860574156354694152295424847870910112077473642930782586159531444453413235221351123771997281695364386794278274367066433162649397376383917880018910966249880439372124586840652070255328769840843952702136670314969466111399776284750763688514117508104819132828703800810747636593693152459882624696023263473187876446810515579043679875372769379124636811189522603696174548104362496140337546668909059954076148359658525066171827446708917714521847489104502928657577477730301396892573453231302389194598162543288098738991970410370523816957157779390486247211157207730086685908298649659395564993824051743858834071627748299957870368088048241718793155573261042092382965220391308016824206428396774945086114701327494131258168685444393339717770101031253746368733357752400449262722890669291273904568875032599788428632675107848222927868298093190357537494370574759534357690223808385302883427600708221735584901020387939671115878029211370728891844378108665583450145448537412489335884543898497194300767141950968116663324274483800636821128476138498887621690526172276228533145484134404851351500999451114471796420058398746112346022780495048832642560288,[⟨1,0,0,5⟩,⟨1,0,1,7⟩,⟨1,0,2,7⟩,⟨1,0,3,8⟩,⟨1,0,4,9⟩,⟨1,0,5,9⟩,⟨1,0,6,6⟩,⟨1,0,7,7⟩,⟨1,0,8,9⟩,⟨1,0,9,10⟩,⟨1,0,10,10⟩,⟨1,0,11,12⟩,⟨1,0,12,5⟩,⟨1,0,13,7⟩,⟨1,0,14,6⟩,⟨1,0,15,8⟩,⟨1,0,16,9⟩,⟨1,0,17,10⟩,⟨1,0,18,6⟩,⟨1,0,19,7⟩,⟨1,0,20,9⟩,⟨1,0,21,10⟩,⟨1,0,22,11⟩,⟨1,0,23,11⟩,⟨1,0,24,8⟩,⟨1,0,25,11⟩,⟨2,0,0,11⟩,⟨2,0,1,13⟩,⟨2,0,2,13⟩,⟨2,0,3,14⟩,⟨2,0,4,15⟩,⟨2,0,5,15⟩,⟨2,0,6,12⟩,⟨2,0,7,13⟩,⟨2,0,8,15⟩,⟨2,0,9,16⟩,⟨2,0,10,16⟩,⟨2,0,11,18⟩,⟨2,0,12,11⟩,⟨2,0,13,13⟩,⟨2,0,14,12⟩,⟨2,0,15,14⟩,⟨2,0,16,15⟩,⟨2,0,17,16⟩,⟨2,0,18,12⟩,⟨2,0,19,13⟩,⟨2,0,20,15⟩,⟨2,0,21,16⟩,⟨2,0,22,17⟩,⟨2,0,23,17⟩,⟨2,0,24,14⟩,⟨2,0,25,17⟩,⟨3,0,0,17⟩,⟨3,0,1,19⟩,⟨3,0,2,19⟩,⟨3,0,3,20⟩,⟨3,0,4,21⟩,⟨3,0,5,21⟩,⟨3,0,6,18⟩,⟨3,0,7,19⟩,⟨3,0,8,21⟩,⟨3,0,9,22⟩,⟨3,0,10,22⟩,⟨3,0,11,24⟩,⟨3,0,12,17⟩,⟨3,0,13,19⟩,⟨3,0,14,18⟩,⟨3,0,15,20⟩,⟨3,0,16,21⟩,⟨3,0,17,22⟩,⟨3,0,18,18⟩,⟨3,0,19,19⟩,⟨3,0,20,21⟩,⟨3,0,21,22⟩,⟨3,0,22,23⟩,⟨3,0,23,23⟩,⟨3,0,24,20⟩,⟨3,0,25,23⟩]⟩,
⟨0,0,0,0,0,[(2,-1,1),(-1,2,1),(-2,1,-1),(1,-2,-1)],0,0,0,0,0,0,0,0,0,0,0,0,47786207817555744923168239587519413120001826293139944744271156749941753175684619575781658340057506097626490796590568489425169620631429527893235500307557194837137749901848103698122257051927309449187498000131893871800132376378444331122802061099347371332167765181663761777024879671161126148676295553016098509560714542663879924071526644982649239139932606475490381154287364606207614513989770369725784442257576201468944724796398188612927372729267333034173407697087763083156262814263757418579213315247697967202691369632258308229872117381781829797305969393515958668939569,1618994578485168370710146322258433742862009331745487859070961736695134559537962069121865057878310974139970319392747825,[⟨1,1,0,7⟩,⟨1,1,1,5⟩,⟨1,1,2,4⟩,⟨1,1,3,6⟩,⟨1,1,4,7⟩,⟨1,1,5,6⟩,⟨1,1,6,7⟩,⟨1,1,7,6⟩,⟨1,1,8,7⟩,⟨1,1,9,9⟩,⟨1,1,10,7⟩,⟨1,1,11,9⟩,⟨1,1,12,6⟩,⟨1,1,13,8⟩,⟨1,1,14,5⟩,⟨1,1,15,7⟩,⟨1,1,16,9⟩,⟨1,1,17,8⟩,⟨1,1,18,6⟩,⟨1,1,19,7⟩,⟨1,1,20,8⟩,⟨1,1,21,8⟩,⟨1,1,22,8⟩,⟨1,1,23,8⟩,⟨1,1,24,8⟩,⟨1,1,25,9⟩]⟩,
⟨1,2,1,0,0,[(2,-1,2),(-1,2,1),(1,-2,-1)],2,-1,2,3,0,0,0,0,9,0,0,0,16124187796968367977389615000845783374805729132055246463694368037876516097280561154847948826753757276766774448267217019140938111183830386103167897554114516678741687145133863616602996454286483898817729981789851048909207613397818710762683624193963867561955677632033050583159741768441498849702062768139052454384444930060409953829813392438002716311859678130304985961558407417749448875014539011760640292613712820116470126464821821466241471980189561789219059468896332867589830043665345922339650362765612280886730296833678277008125866298219541636206927584408222092922515906695324604294550740132372794626427623130785491885052895800017279474589689908283200055906675080389781892601098580672276638426107853281628999462530205108688430676380565050322691936212330741199116336942720020347497027688196169589370854780573507140362723164074564569310613455815299559945351512087649627232266996977748876314132778458368879605750093575213238567917450235724644485948902253945381942008455039041660791200423125845247921467844759933481886103633768583690728977815225669647639115957288461957790421315394620184789885002163132205788310486273828011963105607984,4082859052186320620513643366824925574016963114038790640484816726661229804295431043920041093595370364008651495432065667504102355742938502894810705755130231882754996243500070809514065894543727317073807310705775791980244639804593240813872,[⟨3,2,0,16⟩,⟨3,2,1,14⟩,⟨3,2,2,14⟩,⟨3,2,3,15⟩,⟨3,2,4,16⟩,⟨3,2,5,15⟩,⟨3,2,6,16⟩,⟨3,2,7,15⟩,⟨3,2,8,16⟩,⟨3,2,9,18⟩,⟨3,2,10,16⟩,⟨3,2,11,18⟩,⟨3,2,12,15⟩,⟨3,2,13,17⟩,⟨3,2,14,14⟩,⟨3,2,15,16⟩,⟨3,2,16,18⟩,⟨3,2,17,17⟩,⟨3,2,18,15⟩,⟨3,2,19,16⟩,⟨3,2,20,17⟩,⟨3,2,21,17⟩,⟨3,2,22,17⟩,⟨3,2,23,17⟩,⟨3,2,24,17⟩,⟨3,2,25,18⟩]⟩,
⟨1,1,2,0,0,[(-1,2,2),(2,-1,1),(-2,1,-1)],-1,2,2,3,0,0,0,0,9,0,0,0,39587661382577686884398427513411937045436806512125896409530549633362685704926911771260001304741017453717679642825227913745386501736810971011223299668206858395222306644646028604410588878319803151529491877302672386954531232529247666819093659105312592664062863144388714409652140638722441910409409759438498337080008586072427570213455065794143410116186692204836802743654741904225019944284475851352587715280789104504048702451524122560571785786687852707746271605156630250122532676941586501027811441184721141053697965220028547427487324534943338895963929395452841026433603263510651850492724558037230189888704964370846126195710161221974863396490042865231438805275943337587992845973876921863416081264327465574795371111636752007151289428582422397506982580805199963853253388145213010052211948200549083341887138097317827440987825841923926737066233846913844046342362113824817182540770419649509715355267503483103267586602828411321326319568144463517443233513012535433962866763830265300716362498161132511863510496450910167166118433500970153576925442298295806690707995399807829370289424783580042048876268022496636154460005997922600595532473901362,4083053122870425473073075636387553761460532891230444061400938114628667167134239290572393210041072111612699362051433206852514568400701997570787174654747177917686988086504805713096761743565144250725811598753005145511716535889400614695218,[⟨2,3,0,16⟩,⟨2,3,1,14⟩,⟨2,3,2,13⟩,⟨2,3,3,15⟩,⟨2,3,4,15⟩,⟨2,3,5,14⟩,⟨2,3,6,16⟩,⟨2,3,7,15⟩,⟨2,3,8,16⟩,⟨2,3,9,18⟩,⟨2,3,10,15⟩,⟨2,3,11,16⟩,⟨2,3,12,15⟩,⟨2,3,13,17⟩,⟨2,3,14,14⟩,⟨2,3,15,16⟩,⟨2,3,16,18⟩,⟨2,3,17,16⟩,⟨2,3,18,15⟩,⟨2,3,19,16⟩,⟨2,3,20,17⟩,⟨2,3,21,17⟩,⟨2,3,22,16⟩,⟨2,3,23,15⟩,⟨2,3,24,17⟩,⟨2,3,25,17⟩]⟩,
⟨2,2,1,1,2,[(2,-1,2),(-1,2,2)],2,-1,2,3,-1,2,2,3,9,9,1,1,756970018930411154075926747393606830870332969164267570554829938566473947004659051850371344000601369662511802938766436901424039508198533386506588194421720397567778553112024642773295111398631098323123595260071591075769573765735573577898381199166097511284570790234768898574917254868357553271030680073977960013398263921975191863333449146225895186292461263349879445882564930088005974305625809194691383202476895189902457340283675855324843725584170282978916494546406751122642567257683877114366456217484724213151017534243534532832105111511478019359970382613458498200017586401530365170160039825162777167149999649155895575270149736934856826845094903860480350404369154037003206417701452062344197908507696901871215015563535137708769959722140799338305607689857770758958932450297587516502503384955580057695867423626165208106145440891758808708442292352492615265416863529089001905826440632784942117580189530313008421324007354959264586527989678645472856614316574480097066411139437520225074589471076080576938848515293543270522925792834933754419915236272291224569041355710727449562702966377190438358355978720703610212680197835282602534556651043703553204182535008714556575725662872511511992570154867147798883804977602428201663047239357268786577007623861961515726178022239514545029873187962530692246460340138161252076542696080465610410584024136603093597468615691633060340238346613789316805306940205821046164021429318980574588453014312783341478706647282837788773551373013022032204698695270585389618342604446209992713692913361537849231012212859494330638513915087147556900137157595312784799187719523608061985247554170804011254982349405229804543334970623606060191469488215194683833157241497700489269707377864836738547091087235655822016192584323291373419113373193143141584978635624598417966727370362632286724961894827771144358182666398288875687224160190689046772910115800464555237157203260962434579736147197573476565816671936203031605714889164347003607385517569200804680368862441989919630891466032973264287612734926617006132945089734593972225777498865485061138724061952746435708966375897755562947595580791860587200695267840041233030341273359678070787578335931411499748475289665404437324536202820505108878526776052365561584817520096484752275618943274952151914292316698953997760982235846021304942452501253681427546687734824748570882473912490536392474239599437371942492529294514823446247734961623007995489552097823738255688830445321192473783717651659250733377105829857865196324155636579736068172354237435276598003102431872335204310119155654069159210144645451689616256708052547115214787592535367016613137791307064062515206795225379589290617636639131813012904353348422753483331803612591875352459280521695119324417992066395731158225494726734618957845414565841550190202408133047580081023286449505073499901458043968787096770068036872608819875137291218446421818998970975550121289652361789035710111437510307448483568874808026117669640644022491512630826143987875579723913214520791832027094663890145272857621952567653956852500804136723724762532837014571939980647158253879095919900637452617317192749691396627745751884813327323524071656654901288977567767699616438636194696834346534732658708552380516129501150353084505950545517303299064213155273845574362431109234719603945358803776441999992146962530484532301232202609580773682480317978887168548764708406474733644224319279592685915020367921955174220443980594702136450370650075104975834799301925129086378714016914509193605981632175592569434274632835165228870412640879040639462806638511464866936909378588319766530365919988213253646171239230983840477488837329750992011826921369877740953219947844064069170895416214239898010167617978863159824318408331770087165985026054158701429253968908915964410296533796659810027666555688048470581894890402302611998184216938864153740036047050420039161275033677231046197957599208981166737679328959779130008675861786198718514034700860543844253357248641331008312935338031298344442479997399262784755164261572479056529505636154509603413002480764852728098200053734329055712682958192007872442671824109802245529616785049791500122287273624529014866933835659442249085507923179209786758263007316900604573037142744397365732785831174915905376750017206952972873330588978912435080798044760505699316366159779840123337433992814159729225149802814209249547057987450108517496050848386092067518863464302043302126223975380253330619266377586516563874293814207055125976875298592533482402605190015268017852836178072271401852769217664318488115428461086231033757592406527002221574083887393048286872661248321041233198873666278448295281338954646650363980899343690677805615974687227656970563635281903676966133989437628518768315385106040706638500268371144253573782614870754755169290848680514182214924488040648935029782323606795234011492593569707732894784398094865777801705143700976360352556304673991497257660165499674035624111410498901016329901971844657317903072346267029075331505601859524741528534375736024551485195646280811815402924070020977093239178597794500290071165459843631577253958935540992415470224844359032830884793902417409564506591012176141233169747207376037752552476608697360947802166093457937262848244775875903521164857851699285882993436664213383068959462252165863823147010695316051177628479717365432698689718929603076907403677392361520328832634824326778955262278965155492110647926908207440573942201956139502705373758417265550583663979470245023902772995886712855167497314040262212657855617313878070347809845092392967896638918877755089191376433329422587867872753461360051854516822408532078735937382585583976024382035299163537201652807961633183485589051110641579034265399031627713630774162447506027586506739183493370204937121074497987997320743185406779301703931891220818900802968389308654074622716987369846863457091190194265268345359754742123112759208043009233757730270775541517047335554611728152537173701672310770911598883218435030857507204665100176872329328083979667381554355359865469652449263275609716667737820429585169472658842542451258740836772308490397197354785753477751056493894518320346282574066601968063824894879469703903636482460810496646711482992953979645167120325712075389251129994510467849436760564822654636398090065224358606405908450285924592224452844494561099720323493194369023384030289987157643634486848809217775138616170759833239856643417565455272128085635708739796218220040537088825847331214083675781443390616651548734754909497811315775418876908810782160765251595966779955650007988767807285885636889632957709706434011709813899447996291178489832221924618363934712876032808034573014544866696728695668550219691398476542538707433115689458904926191727440506859300933912598026617717486959070301401834877685281182203311353145260276521166981278565450868201116158733827661886659005248429999242600160070792838118609053667609988095738149,45818978680872934953701322486993362724928584682308916118139836225924815762482673519453364956107331595762945140222693020765457299643750637213145677358482306510630309959937322802228067748880818592821198121478554926599151691316182353171259451296699802400135364707110523678248786683879833561487729344998144789416052119087805278557851125454357058703712033791748112002076382858500321779875694196896755239506361672116125520240176267019929821213904839391421824373063630765058775818495750230053038355412402597773362275162351100549769250603629817442895804001774942834364798226288911507872504626828760153427818359244940859344943630563324764633240558823605133458919583411559203980654087395399381763122520624333283230978624613935268247545731681992760821034018246131691287789693353256592518185122955523585612514497919604138638055614472665242466543213238533577451141098559569332349171816230600424683816023549438137411235546657081157402285647378151981931382655783219437028287385667087440445338781425150840685399564623350804234184150276454482193661160735705629494630781283120091048603057282061716201023081635654036848106304201482468832237189318860579253907000801620547720596955025212950127094122083619486006452384152878665528782819179191135799791108863826246820776005171956728335761136762327886448529770155949403854149501986645454080550737216240736334205374264912906314945892854662751651897818369533580281373712151461011927333,[⟨2,2,0,13⟩,⟨2,2,1,11⟩,⟨2,2,2,10⟩,⟨2,2,3,12⟩,⟨2,2,4,12⟩,⟨2,2,5,11⟩,⟨2,2,6,13⟩,⟨2,2,7,12⟩,⟨2,2,8,13⟩,⟨2,2,9,15⟩,⟨2,2,10,12⟩,⟨2,2,11,13⟩,⟨2,2,12,12⟩,⟨2,2,13,14⟩,⟨2,2,14,11⟩,⟨2,2,15,13⟩,⟨2,2,16,15⟩,⟨2,2,17,13⟩,⟨2,2,18,12⟩,⟨2,2,19,13⟩,⟨2,2,20,14⟩,⟨2,2,21,14⟩,⟨2,2,22,13⟩,⟨2,2,23,12⟩,⟨2,2,24,14⟩,⟨2,2,25,14⟩,⟨3,3,0,19⟩,⟨3,3,1,17⟩,⟨3,3,2,16⟩,⟨3,3,3,18⟩,⟨3,3,4,18⟩,⟨3,3,5,17⟩,⟨3,3,6,19⟩,⟨3,3,7,18⟩,⟨3,3,8,19⟩,⟨3,3,9,21⟩,⟨3,3,10,18⟩,⟨3,3,11,19⟩,⟨3,3,12,18⟩,⟨3,3,13,20⟩,⟨3,3,14,17⟩,⟨3,3,15,19⟩,⟨3,3,16,21⟩,⟨3,3,17,19⟩,⟨3,3,18,18⟩,⟨3,3,19,19⟩,⟨3,3,20,20⟩,⟨3,3,21,20⟩,⟨3,3,22,19⟩,⟨3,3,23,18⟩,⟨3,3,24,20⟩,⟨3,3,25,20⟩,⟨4,4,0,25⟩,⟨4,4,1,23⟩,⟨4,4,2,22⟩,⟨4,4,3,24⟩,⟨4,4,4,24⟩,⟨4,4,5,23⟩,⟨4,4,6,25⟩,⟨4,4,7,24⟩,⟨4,4,8,25⟩,⟨4,4,9,27⟩,⟨4,4,10,24⟩,⟨4,4,11,25⟩,⟨4,4,12,24⟩,⟨4,4,13,26⟩,⟨4,4,14,23⟩,⟨4,4,15,25⟩,⟨4,4,16,27⟩,⟨4,4,17,25⟩,⟨4,4,18,24⟩,⟨4,4,19,25⟩,⟨4,4,20,26⟩,⟨4,4,21,26⟩,⟨4,4,22,25⟩,⟨4,4,23,24⟩,⟨4,4,24,26⟩,⟨4,4,25,26⟩]⟩,
⟨0,0,0,0,0,[(1,1,1),(-2,1,1),(-1,-1,-1),(2,-1,-1)],0,0,0,0,0,0,0,0,0,0,0,0,48527757897934668301366058650958384245246860372947221055519280368504310414742921577689551081316518267459512210693662251242857229090319260670409077197593351876572555584103069368433137157610003439403884858711780186444233368113162142526185516638464649073720661456368277878986511616419500622376602433349399489787908111046735701071546910620810303614053131953850584796721252278411284481662639578289074848050409499438479866865690781631378842626947872321882199164735925513274944669990674303013538370708242505851591199173197454326112732240007408673889286351485403388514598,1619302416051887980442598792660205958946339680044279437277285916295415881424946610221476952998287084282257092268032209,[⟨0,1,0,8⟩,⟨0,1,1,4⟩,⟨0,1,2,3⟩,⟨0,1,3,4⟩,⟨0,1,4,3⟩,⟨0,1,5,2⟩,⟨0,1,6,7⟩,⟨0,1,7,5⟩,⟨0,1,8,4⟩,⟨0,1,9,6⟩,⟨0,1,10,3⟩,⟨0,1,11,4⟩,⟨0,1,12,7⟩,⟨0,1,13,7⟩,⟨0,1,14,5⟩,⟨0,1,15,5⟩,⟨0,1,16,6⟩,⟨0,1,17,4⟩,⟨0,1,18,6⟩,⟨0,1,19,6⟩,⟨0,1,20,5⟩,⟨0,1,21,5⟩,⟨0,1,22,4⟩,⟨0,1,23,3⟩,⟨0,1,24,6⟩,⟨0,1,25,5⟩]⟩,
⟨1,1,2,0,0,[(1,1,2),(-2,1,1),(2,-1,-1)],1,1,2,3,0,0,0,0,9,0,0,0,16429991362657588958405156170534157605624085728521950192162087614681819919875570893576769101127835815930618980590618383692854026828941880143004726177955750355168888047346914604999200346562159201454923313204333544916757759731272976307783316227300656581184102067249256790866283372592189621657183234850653157607721761022232753264940394385336445349605785189243488540735212725121566669145832398803938855820181037545073552666934564605034381113463683415500352939142589392524495566550002518762241320263509706736454159187099968251046055279853282989822995830332412316888083325224548710709512465952405846169878954567640935000714770277518802922655406809176502373272195086191639716170634705495352716929352490480711170401888538191004645305189694985929975479670587439409851596014244048417709575358913783262493224201142777703918368093740567899686430093907002637246442323391810678559185137980445457201710173594764826839277772097477503885307065443324854838385795027283305996689695306115446252005108108320958762779978283945895883177606798436139341404855195399898874998389533233650311865544716840007402968479938310798736552808735567047691141071988,4083635334922740030747500866904314994705742281455933351948567278999793016002857911071166960774729858596719368744216184290454681328547715009578195906610879817082050628167975289090979358517912089184237082821885526029142901294907121008850,[⟨1,3,0,17⟩,⟨1,3,1,13⟩,⟨1,3,2,12⟩,⟨1,3,3,13⟩,⟨1,3,4,12⟩,⟨1,3,5,11⟩,⟨1,3,6,16⟩,⟨1,3,7,14⟩,⟨1,3,8,13⟩,⟨1,3,9,15⟩,⟨1,3,10,12⟩,⟨1,3,11,13⟩,⟨1,3,12,16⟩,⟨1,3,13,16⟩,⟨1,3,14,14⟩,⟨1,3,15,14⟩,⟨1,3,16,15⟩,⟨1,3,17,13⟩,⟨1,3,18,15⟩,⟨1,3,19,15⟩,⟨1,3,20,14⟩,⟨1,3,21,14⟩,⟨1,3,22,13⟩,⟨1,3,23,12⟩,⟨1,3,24,15⟩,⟨1,3,25,14⟩]⟩,
⟨1,-1,1,0,0,[(-2,1,2),(1,1,1),(-1,-1,-1)],-2,1,2,3,0,0,0,0,9,0,0,0,16568992983425416677048579158344452215636650886419105043611606499029136712529701004468152321506040551924355378066352581027800895362504411883288376590394888839009240194870938186040549244391422612937778926754652856997947428045425790161580716135508570491716295917146460274343144228383421765925638632951991144628443700210108507154268264056514807105090884152501467218675329572105078525241561256097226013252418994322491380379531015036837251127465811544713377145145901897185822024942634052311105157937375478057710927019074074231204286081889017758058556825422544086915128190088650922706145538118253125564430762149462606985386560914494571468822749148571184177699044741463864496713072205085169753208786015066755911343413355842734951095938073307483110200097553725158762315015124194264081328414986625810409447118767531444086802537944671989108271999117033857786297404892634968348155860006021011809286047241094278729739008223651425685859044844180739380451565258725328373503280166694101345963953909162201328505824390347189235102245915618500140079401797321617790556161843573343305578016007644372139501092035101796357139338239201071817399886118,3319967193681547333219619018047164008677647429044686086041112626413019656819085912362478508482812718586037971568147324841737715193993599340776232238223506966786187614758908036159204133793691367314047317760620943036935415509305927499987,[⟨-1,2,0,17⟩,⟨-1,2,1,13⟩,⟨-1,2,2,12⟩,⟨-1,2,3,13⟩,⟨-1,2,4,12⟩,⟨-1,2,5,11⟩,⟨-1,2,6,16⟩,⟨-1,2,7,14⟩,⟨-1,2,8,13⟩,⟨-1,2,9,14⟩,⟨-1,2,10,11⟩,⟨-1,2,11,10⟩,⟨-1,2,12,16⟩,⟨-1,2,13,16⟩,⟨-1,2,14,14⟩,⟨-1,2,15,14⟩,⟨-1,2,16,15⟩,⟨-1,2,17,12⟩,⟨-1,2,18,15⟩,⟨-1,2,19,15⟩,⟨-1,2,20,14⟩,⟨-1,2,21,13⟩,⟨-1,2,22,11⟩,⟨-1,2,23,10⟩,⟨-1,2,24,15⟩,⟨-1,2,25,12⟩]⟩,
⟨2,1,2,-1,1,[(1,1,2),(-2,1,2)],1,1,2,3,-2,1,2,3,9,9,1,1,316821721406267449208553402496243356196012292939668639728778882642398070613106901572418421898948344378372820220738308937503815879841060366862541612002137190750673618456327359659213618663411867540195721147240227373466048940311863506251710480745382233579847841481725461316980797650423110177416679557045052938572273791980304400614321077645342366588523445255298501620827839745301935654928581115282015249575428642848368985179081894344962577015581138858175521933151843000343378241399343141862533317052343324261098812478473638074202844926464561619823236314046989537058585276265156139875534422493915576163497968668763766394988855131163343460385602355649934941949683183652749358813688920533149608925437648307957194050003133443799368663424910416137502937958171250493906613177742134238196732773374694381340350457698437236823325151418820539085139176956801206182966078298124295941902197232646829440220763862679683080014241247782569653290053042418879490396366101633538131696212065205156067096965014380020314235944319568600435194847242009512277168340603769408624332017501443733456266798249499958382938132391584773874010996383628448214455271128724547002437825416162401740812747248585067816681856044161686726795740732419539923588373156642863362592057707702032711187742355197968149574988924442362115121530723102036756551810608336605448520272376180538597300925599099890435714568395186801628972992464144587599964262031319438533179195977890744083564544227220378660821688908184926698679712269707574489280092352447394440288019321904078434463649639651018855515542492904453746705332877282493550942769501448342170230495377843452901596894838838171302273805587957460306706823658950060555944596113619549254149016761168019228088969662526354152210661701454999582176213105835369500526261884587339913744566836997678977610245598279711228138276429130497719415069655110788602201026308946004714073095205496349223298421264947234467081061042152619102624882572410564380377106629288715565476513520515223660275744302067515400648913315950391203237647512003279215077203768392110742327133140289077620518017737200287467610136350876201101113622502408901530204099976774010727831158693220212135046897189176050543657167109041889272251245512293987009829716091598205913424105313293504619162951132861952960869784599895118560475874652414657009938439404842232053785518746150611500391550116362486598845515610206448983365560823917341219355326587414931283899744477857373310429522315784775003861188751672713501955825835193093801577378367310402133328505219892532767984339379071458315782967654921993157011314530889402080790172509163718108015626203409310511893721916630282454911885479269957002660467240170154284795392883022196303275413538329167860360524456570027880247517577937804740577899269725526432686557630182288035841046651107247660747371330418513906195362288824417761870208583922194765594643508549846065131541588345653872084895386721114923913816913867860121660720417787128577783979135061234658843185273801254176642491655893870596293421868576791104879155193118808401400854514123647752389711814606835611935155578270950982819888549953764127712426820328411558054812869571035258875962576302255647309756865283809269650584493173300258535504707345136468105161732573921658903000589820153979190059151117093930542969347894010115149778664390148819310742067040289787777388018235804392709376039458620558790062848208435883563166207042251018367365924388029026095492619693711971024880663796253770003484015355515665799390095033435916769808823289743544729290251099585569216084515135917066480654722330105012673745212185236596569880500203203951751490065445907483482140694428254259312033204990741740583207160514097668928806896125373886339242563751914447678341569548368277381824199230732295390928897381388867035877281479758443748019722338144515629919712625160170553638790449529734610242279289293551404149445586710669843962163478398374610977912327284892468347851136954466864907634436592157273241728627803979913219829046647872953102239276236641510737915417173464303399839144957805165589724769316798371939997849950576972330833092837114625672743329101577921617667062057918169746880453504847119234395756752397179898057703793084332240275182614479655483508066605510620328297871319128673787245392966745088961191586853427059090891831993999685548473194212795787369428607071400098024429791418777455346751783456380691124216054152229266367919472637795346151711037414298131034293732573757726644493004425037456358480604154533899533587733405465208073813726115979533454619290911154063307505620522124101425017280329142664817312771068840189388338347397663981266026931680753254391228550326764589466501304775336371145856618813346191415249576309682140398667344818551502938790158386189280150791310908999325654615398658249045704366609906554577920102084038967716173019344192233095269820310360654271163922705249786127159872374092571085651437254629080618218498826025635480921666814942827614675157243038343349617502684973654411694551888413502474895479454445236069487292000233864594112931386772923049275809138701607209644312633391510444634895012387663824747966013549464005742342418979885071284266611133528998425581081046182971849929892110764135700499718651107169533407577998275120474933660382542964667710618231958237652254351612999856834091497676666840227301148328193257417171833385855945154230645631719392937355883213075733743614987894193528380529397317678310402712121318865183966222408092784907759807227596575327722175360907944034972618678619124868236492238874860783686068721262278031951654686465538602111750511082542606454520471238948091851660058000656473793500798158198982562066795398801450370305930940083347160743665161767273740126174005994851436361301999855248468167224670984004922584019240561435837566633654990977487944010607467159763648599562733011311349234291791273775249191156142764136368130151300966747216634204709388559316587151444485719427243021151625720356303832081494123441168860744552063718589614013081196528111804252137267721380805029713046002749307521227920552923470147978128400046558164456111534271160969796353286064649981405178142828027908324400401765483607340514221636349985778402722058782317941305767763224184815151059342072113691337301727815787289541513176557316605253177127692057702689173893027118710545861667784694825203088020733237778298138052281397322007794477441751679830418031612971721636925490762759150264571963756136836718382819578199519817540451937516143719387334896629634782809588188735619447597334861778897886943870966119540587083127047792876486867576355264014936950658827389217640881728314633318720618334830205346242711072993532682204067234537984714668773823618902976136623937171927278783083823992455012617468935044646749457855040044997140443389736483467329332118231420920111651475984268833363796597826823492002108449279855524119789875,37883803197557555281310068123269249212599693664452979272085172204234441447674764183795742447321941508014370012947900101863759171696963774674317866444192537079988135462784325721327515891077877925131153696966874514580335819737966014444191007077742372974359771203497629142770659303589919897830659256451510268482066082248815945262407281609013402838599317851830032902039242527985066151860427022166978258798390968863598520754640450740530783155155304853755043164975388322103053518286768315960327526116289203760775782535081489895263123055949294285171544464400660695594569957391179397314033325725448070944426879304757914301398230473225848897414459022438237219103731361575799147020802811247208708351861533513482149432140222891612574902804763920697958117939613830226094528525767644966201791898355255241208167134195486625734555503589677089741719611455894039444954703809510445879237780804500371261022846096132243377913280008312295026401471796066024330326976491778559110143536578628205799206513263523524618871189651869687051950588335602208064510566419032702773844525788667711314427651055760960314518615377382162849883897407734949182364116782998796820161855108266362224919741202602590624470271173772065770563039144438735165707938484021623406211680168054476720583958943267501064550078514217522561755783912906171853633353596419029465609841974100620643971426843006130383853399419404274669378487096825432465436425804076462768340,[⟨0,2,0,14⟩,⟨0,2,1,10⟩,⟨0,2,2,9⟩,⟨0,2,3,10⟩,⟨0,2,4,9⟩,⟨0,2,5,8⟩,⟨0,2,6,13⟩,⟨0,2,7,11⟩,⟨0,2,8,10⟩,⟨0,2,9,11⟩,⟨0,2,10,8⟩,⟨0,2,11,7⟩,⟨0,2,12,13⟩,⟨0,2,13,13⟩,⟨0,2,14,11⟩,⟨0,2,15,11⟩,⟨0,2,16,12⟩,⟨0,2,17,9⟩,⟨0,2,18,12⟩,⟨0,2,19,12⟩,⟨0,2,20,11⟩,⟨0,2,21,10⟩,⟨0,2,22,8⟩,⟨0,2,23,7⟩,⟨0,2,24,12⟩,⟨0,2,25,9⟩,⟨0,3,0,20⟩,⟨0,3,1,16⟩,⟨0,3,2,15⟩,⟨0,3,3,16⟩,⟨0,3,4,15⟩,⟨0,3,5,14⟩,⟨0,3,6,19⟩,⟨0,3,7,17⟩,⟨0,3,8,16⟩,⟨0,3,9,17⟩,⟨0,3,10,14⟩,⟨0,3,11,13⟩,⟨0,3,12,19⟩,⟨0,3,13,19⟩,⟨0,3,14,17⟩,⟨0,3,15,17⟩,⟨0,3,16,18⟩,⟨0,3,17,15⟩,⟨0,3,18,18⟩,⟨0,3,19,18⟩,⟨0,3,20,17⟩,⟨0,3,21,16⟩,⟨0,3,22,14⟩,⟨0,3,23,13⟩,⟨0,3,24,18⟩,⟨0,3,25,15⟩,⟨0,4,0,26⟩,⟨0,4,1,22⟩,⟨0,4,2,21⟩,⟨0,4,3,22⟩,⟨0,4,4,21⟩,⟨0,4,5,20⟩,⟨0,4,6,25⟩,⟨0,4,7,23⟩,⟨0,4,8,22⟩,⟨0,4,9,23⟩,⟨0,4,10,20⟩,⟨0,4,11,19⟩,⟨0,4,12,25⟩,⟨0,4,13,25⟩,⟨0,4,14,23⟩,⟨0,4,15,23⟩,⟨0,4,16,24⟩,⟨0,4,17,21⟩,⟨0,4,18,24⟩,⟨0,4,19,24⟩,⟨0,4,20,23⟩,⟨0,4,21,22⟩,⟨0,4,22,20⟩,⟨0,4,23,19⟩,⟨0,4,24,24⟩,⟨0,4,25,21⟩]⟩,
⟨0,0,0,0,0,[(-1,2,1),(-1,-1,1),(1,-2,-1),(1,1,-1)],0,0,0,0,0,0,0,0,0,0,0,0,47456630004065724726732712761225471963233198037310675149706084589686464326701287096760397030162354702467866898886692126616483093372821853520437454099620556178308066858842295226619183377863726020131388955447742454720579188266775299788363246482750869622599561755499385576610382144385207651616738157927730139631893227375917208869782059092212392598865739722703102809942412765348275200422321162562609697879429934151430626011832514381124208067083557646271128989214498976821422529434898864087408567649052338561278525756219983270405398251083090078899052168255057850881976,44347748618867443763819035073689701730384392171644386281096155995065072144439868755039094168406753249235675396079829,[⟨-1,0,0,7⟩,⟨-1,0,1,5⟩,⟨-1,0,2,6⟩,⟨-1,0,3,4⟩,⟨-1,0,4,3⟩,⟨-1,0,5,4⟩,⟨-1,0,6,6⟩,⟨-1,0,7,5⟩,⟨-1,0,8,3⟩,⟨-1,0,9,2⟩,⟨-1,0,10,3⟩,⟨-1,0,11,2⟩,⟨-1,0,12,7⟩,⟨-1,0,13,5⟩,⟨-1,0,14,6⟩,⟨-1,0,15,4⟩,⟨-1,0,16,3⟩,⟨-1,0,17,2⟩,⟨-1,0,18,6⟩,⟨-1,0,19,5⟩,⟨-1,0,20,3⟩,⟨-1,0,21,2⟩,⟨-1,0,22,2⟩,⟨-1,0,23,3⟩,⟨-1,0,24,4⟩,⟨-1,0,25,1⟩]⟩,
⟨1,-1,1,0,0,[(-1,2,2),(-1,-1,1),(1,1,-1)],-1,2,2,3,0,0,0,0,9,0,0,0,16179788445275499064847028936771855815927103333219542530464000802350138544694984039422988368995049053720371647878912434287200949752884335041281735644125610821552109986111161902249220498696606189259704980145183376907121129598559794670629434863835383510379303103894857235359565496611092427171407040919155039318194033639943985461985868403163497815836889764943906961520910596837251444694028869618552220931731366201192368691249252877458331184342338554483163632818317229705571263344151444817856564178964743641769409176649223039937308351043269222799767829389173227547979097345618896609727115693266403433475075475477092293171719504841902466696713580430918135461810503173629396169230297082321725758808110221977642507516617673191706364171357880695190371703054158998339191034215022628293638079883738120943618608972513578217181202124980646694365167509695017762687680543316786939903197986485665499336571512824721846350176640607899975290718122842546968127058558195858089440785758505052197293614995491740984166111570688192511642227185351541761678591138112654644331549915414403855692162085040173509892458791242160260965314706640855105158219704,1677935134785014618878897988355775490258639642026786171946808891622271774103297785172110504052399216852417470418718441364634752219636273567658781501496550651432394486721383692461351031177843962728511590751427286552196717880671113773270,[⟨-2,1,0,16⟩,⟨-2,1,1,14⟩,⟨-2,1,2,14⟩,⟨-2,1,3,13⟩,⟨-2,1,4,12⟩,⟨-2,1,5,12⟩,⟨-2,1,6,15⟩,⟨-2,1,7,14⟩,⟨-2,1,8,12⟩,⟨-2,1,9,11⟩,⟨-2,1,10,11⟩,⟨-2,1,11,9⟩,⟨-2,1,12,16⟩,⟨-2,1,13,14⟩,⟨-2,1,14,15⟩,⟨-2,1,15,13⟩,⟨-2,1,16,12⟩,⟨-2,1,17,11⟩,⟨-2,1,18,15⟩,⟨-2,1,19,14⟩,⟨-2,1,20,12⟩,⟨-2,1,21,11⟩,⟨-2,1,22,10⟩,⟨-2,1,23,10⟩,⟨-2,1,24,13⟩,⟨-2,1,25,10⟩]⟩,
⟨1,-2,-1,0,0,[(-1,-1,2),(-1,2,1),(1,-2,-1)],-1,-1,2,3,0,0,0,0,9,0,0,0,16040786824507671346203617722856812415681999547480183459775265396813077084937882932037282066874504553162867618536350476524133428855407291815809075750921709303259933931051521001755804870694787740931609849574571936031826933883756875571480284373266472852558456077854766324021268251359484000050340120675164920499962181863520852857263929416758989054583950968161970334644894932725610745244979413684933064301408246529700263692304830464874865066982476811998225997513220142578205068299087077724203325674846609384285976289770834135702472269159824584079527652180638624908572534630160090380201866123254811014281904412821297815765606907347971471823626841622034669655582536799571923793277912037478804099463099768907156604848871153208962167512478244863564188470667593232083857659737163613381958555592455361622615432913180819192531740836693463022297584589184216337931803876588637934318417283576387315378331686324054382788326571680291727629078944846288299156609403209016019334130838503978652870902926010147541185938527235941134779550278645369563504327179036739835671156463272742668482631386971132960247258563518729431282047504548349131454384056,1664544257594431759269045099868867843560364154680420731383689323526524058026501741131892160869908863117601286333604916643566063863203043497473204942056369592241240575083130824810235434047259146947737168524360993580708374112094122639575,[⟨-3,-1,0,16⟩,⟨-3,-1,1,14⟩,⟨-3,-1,2,15⟩,⟨-3,-1,3,13⟩,⟨-3,-1,4,13⟩,⟨-3,-1,5,13⟩,⟨-3,-1,6,15⟩,⟨-3,-1,7,14⟩,⟨-3,-1,8,12⟩,⟨-3,-1,9,11⟩,⟨-3,-1,10,12⟩,⟨-3,-1,11,11⟩,⟨-3,-1,12,16⟩,⟨-3,-1,13,14⟩,⟨-3,-1,14,15⟩,⟨-3,-1,15,13⟩,⟨-3,-1,16,12⟩,⟨-3,-1,17,12⟩,⟨-3,-1,18,15⟩,⟨-3,-1,19,14⟩,⟨-3,-1,20,12⟩,⟨-3,-1,21,11⟩,⟨-3,-1,22,11⟩,⟨-3,-1,23,12⟩,⟨-3,-1,24,13⟩,⟨-3,-1,25,11⟩]⟩,
⟨2,-1,1,-2,-1,[(-1,2,2),(-1,-1,2)],-1,2,2,3,-1,-1,2,3,9,9,1,1,318947911872179093359182093792990450066551597934795251273699235724978326457266704120861701567296655000765389427515917028556004476344037090688848724792346271119626725577193232048667487631510176892491410017663615889461804149245340714701721514880490496717468487739006159010343274186771785769715724620082341647749020953509546275142795620658512925623348903921658668338105590250267002508528518171675828357335945797779534095133183873303578472028430896978036018692960084704706303280702346253826877685699442796242510950636649122088743275396485864592738921731557046235306829493595379400448234627213366843622481969430849520635503761804641091235827123078325993760354711696396250318968718398866392362096542768982912573516239302165320440880064623453948335811408118800051650848215970235096954047880249917423842090607817621734665562914096541236941525294477340742563786476043646882922063963004004131789555542133199698154967795783290951523620916202748449152661907651456977451655348362999873459882080959225356444932034549310208939985713747030826233404550932234470109025872229569069820873823075896251979794198332940317223615951718118744717003991510921132465701075541324384192624415395561351830100181243259545381442532645357287908222437967230730065407753757568574623684482405220185042144876592459785842355323010790178182087477634438543518068810446583578954488490901116466649915692323616087285251256507464923742881112254328377561212426131565697769220327909413384666973046900798079658214620445975260060706780264316875848556506736500652633806309895352075153732967696892498561015946980410355142486367758602350450482907698713990330166106948569477186182687328170022714827156798159679989236803817597044450263524476438776683664880583101211885076622921288215082796332798746631966532633729861964999532572180481233380547071445090815611255403740942540807407860373229021400131802181157806974583608350069370869700552046440650494051418631271175830976341368279910434857838684699182024755223211445170156913210120359078868185246511094121914317644122748935519052989850756237536439790746850033404346799644080035230074542433181142493717354839479960844473053777119956661112604220439472535891850899304904188452248919885118625588016126170562646351679129543369062592265405510507018560852675616342804398567715667415563279055940623384485948542763117232389824746553759481125957884262231696776540429041278854452603672919555479330738291003877902704964507329037341769052266008960724239596824940882551015626165472412508655276548942186758371319386668393557961239046922079378466729963722454834344670249830997880919525251062350661367572742602916773135102862672624224948060486422179708202894162144609864458171367837984663300098820980724378359534055426695316792005744165786211820707638681369171621852748177013446745029512591000803211110542218641706704141716701830945843602161724649636417972965054743467511461770085343454189489722195460777607295747168817033655326912723201483431800712315927467440948799571808709710459810654359206482137070382326968429977641310770725565117870277754889658233007093217079962192473513314770694193960007750142151099960998337359962999390209132885066880303100509816025211437826014266463189207120416778053223854904620200902177868825897925401442052396605822692625821416635887688953919403688984179239171503559996998207288886270240168039567131940485257144465133438314644797546433016084596092149946903158463198193631504961019190307128662385200123208636385313485577566959563003673341553056195602249571821853230551855123178743254677349957640376206608360630360657647524772496745525128301926262187480004572963108683160138530964684072048407471234618054733475187898896166768373832438290265272280999807419371491304696710834588150631226908576727632070286703828934087872949478732663923131132328222315258462904613435768329002903681850392838276462339708817803716747904140839785941172355463034728022104854506440129565096832626891566180851092708237379295929505157964748463865548022357035001533479864741447251294129858794810745427411394079305614626328481705738287457100937231792887344049329332178907354735300127822549008261216726846159324922415689642890296874113468910901818199919972696934617249776832902832969902019785922171964029337081480587055581200292405055988669672800179823780985692180604552251259437494066506240575933687819104129894328411285385910244933554583343707900650543492119515462170080991860229852145534870469126920019155523457289877116070198912671507893676107778921636430186667992321333834547907650105013343865187445842638000308341742573954657064263579368142416221247153182030187867673794575628080583609754015541586943000610992542285687716552984333708272714931235460854492262521277308670687029359579572499728093464734543102662875448180257743243302437662275196599878071746587344124809612621738609055176653798371182567826826409652406984762668988168094968459400091758939440156914031409098130298030383825165079666636690793462741491052785455862662511930501411710753501728708166428255742900590654434996663509838604942169802201607337631087222493099884218916515830348963606718612628131644054884499839195543561684083368333178417260529690904253769912839355167424454867772426012842307304568208037718136197804727675463111178622238796455956499195450665969876319175435986412411420128407741579530765669029788987910808130559987503285657525533689447741623673440328137870239021236397371056491039712924439114887615155666759456693878242473927319178730416709173445186403078996337128991820540918772718976339841465140283574895316299629240505459877866207865786966164682477225678506567940120371291418217331210416517443486646765003136153525822840771577278267888140339588472729606198140283187220685126784263471448763833815940594235550397898541885694427857449793134864759694219208001218883230055731145136990029629700239565612387031499810389526434879842422271519050955659261868517167340819752877321959643035210540227702040676572124074409720751065536890432645231246178649003546929438245367880307195949083692364000374275944821829296328685814151242268176840502166710338849907894121778703917585805583783429128360564409235203866680387715526697830653867248936041025331672619776626507183048809870353066978749325564208527740510247826014255238719261493353086023144982034740727568679471269179713676554324153839422808993638436654172400412140860277361333845859648726763532156891274575882177624403717696970441305686045610778264572974348188622144430853121829232242563623041384619607708576066005303803194071155068017533990750888913560027174010432901020971209905379498956566067163230493343727814435555155953340692541000727366977363025365156814297409400224690698386189379552947680359360053399154935612132311865733824152258275770076191957330873813800307104253012399645480203115601022572102647515422271867551528529845299458669704038930134859483064,17484832183437111233964824019611673911544620217738858112127958019712578148823766999505434770563448347371888685251740138790331342997002151938524118958824481176070467074720150555884955501635679292620933481030842937815696022477869551276324996436189965179145239693765945530674004164128751507284072665615368650870161050563975048559954737947856028124963689397347769501725857010810640124056923064714077211845486826840781621803493553789516881932077933242134756298261219210108460979839186169346132415379478611553736920797302966104990199688539639749603195699571250016633962831154752810280093279958031195452476289778274913178223863566171121692811962202175791801221315685881910896567723753409357138616206365340875407435098577850428593226210788182819477363322898288976803054884892046038915764658491030166926871690937794114969067456324856799621923641351911527824392676322803384068682457440583911784708899740999963073373975786573565075682451002074351936763435803387988587410851119580491338323775316722955409842875441691043669462427875396650156031477420214124349192235991261391978255369522856924512148571547068288142006776618164473511645011665519842780010630401360448792290458853045253637587389759065757734016389769997659797714829631591923307178817038970729480031667057540833064739692554600066678452476373830060498592372650611782850993072310704294616398474189374222542387276327852514119373461799167697217874565932363115397336,[⟨-4,0,0,25⟩,⟨-4,0,1,23⟩,⟨-4,0,2,23⟩,⟨-4,0,3,22⟩,⟨-4,0,4,21⟩,⟨-4,0,5,21⟩,⟨-4,0,6,24⟩,⟨-4,0,7,23⟩,⟨-4,0,8,21⟩,⟨-4,0,9,20⟩,⟨-4,0,10,20⟩,⟨-4,0,11,18⟩,⟨-4,0,12,25⟩,⟨-4,0,13,23⟩,⟨-4,0,14,24⟩,⟨-4,0,15,22⟩,⟨-4,0,16,21⟩,⟨-4,0,17,20⟩,⟨-4,0,18,24⟩,⟨-4,0,19,23⟩,⟨-4,0,20,21⟩,⟨-4,0,21,20⟩,⟨-4,0,22,19⟩,⟨-4,0,23,19⟩,⟨-4,0,24,22⟩,⟨-4,0,25,19⟩,⟨-3,0,0,19⟩,⟨-3,0,1,17⟩,⟨-3,0,2,17⟩,⟨-3,0,3,16⟩,⟨-3,0,4,15⟩,⟨-3,0,5,15⟩,⟨-3,0,6,18⟩,⟨-3,0,7,17⟩,⟨-3,0,8,15⟩,⟨-3,0,9,14⟩,⟨-3,0,10,14⟩,⟨-3,0,11,12⟩,⟨-3,0,12,19⟩,⟨-3,0,13,17⟩,⟨-3,0,14,18⟩,⟨-3,0,15,16⟩,⟨-3,0,16,15⟩,⟨-3,0,17,14⟩,⟨-3,0,18,18⟩,⟨-3,0,19,17⟩,⟨-3,0,20,15⟩,⟨-3,0,21,14⟩,⟨-3,0,22,13⟩,⟨-3,0,23,13⟩,⟨-3,0,24,16⟩,⟨-3,0,25,13⟩,⟨-2,0,0,13⟩,⟨-2,0,1,11⟩,⟨-2,0,2,11⟩,⟨-2,0,3,10⟩,⟨-2,0,4,9⟩,⟨-2,0,5,9⟩,⟨-2,0,6,12⟩,⟨-2,0,7,11⟩,⟨-2,0,8,9⟩,⟨-2,0,9,8⟩,⟨-2,0,10,8⟩,⟨-2,0,11,6⟩,⟨-2,0,12,13⟩,⟨-2,0,13,11⟩,⟨-2,0,14,12⟩,⟨-2,0,15,10⟩,⟨-2,0,16,9⟩,⟨-2,0,17,8⟩,⟨-2,0,18,12⟩,⟨-2,0,19,11⟩,⟨-2,0,20,9⟩,⟨-2,0,21,8⟩,⟨-2,0,22,7⟩,⟨-2,0,23,7⟩,⟨-2,0,24,10⟩,⟨-2,0,25,7⟩]⟩]

def cfg : GalCert.Cfg 26 := ⟨adj, (0, 0, 18), 9, regsData, 0, 18⟩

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
def hqAll : PLift ((List.range 25).all cfg.certRow = true) := ⟨by decide +kernel⟩

theorem hc : cfg.check = true := by
  have e : cfg.regs.length = 25 := by decide +kernel
  refine GalCert.Cfg.check_of_parts cfg hh (fun r hr => ?_) (fun r hr => ?_)
  · rw [e] at hr; interval_cases r
    exacts [hr0.down, hr1.down, hr2.down, hr3.down, hr4.down, hr5.down, hr6.down, hr7.down, hr8.down, hr9.down, hr10.down, hr11.down, hr12.down, hr13.down, hr14.down, hr15.down, hr16.down, hr17.down, hr18.down, hr19.down, hr20.down, hr21.down, hr22.down, hr23.down, hr24.down]
  · rw [e] at hr; exact GalCert.Cfg.all_range hqAll.down hr

set_option maxHeartbeats 0 in
theorem hV : cfg.vbound 27 = true := by decide +kernel

theorem hball : ∀ n, ball n = GalCert.ball cfg.adj cfg.x0 n
  | 0 => rfl
  | n + 1 => by rw [ball, GalCert.ball, hball n]; rfl

theorem ha (n : ℕ) (hn : 1 ≤ n) : a n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a, hball, hball]
  exact GalCert.Cfg.card_step hc k

set_option maxRecDepth 100000 in
def Avals : List ℕ := [1,6,12,16,23,28,35,40,46,52,58,64,68,76,81,87,92,98,104,110,116,120,128,133,139,144,150,156,162,168,172,180,185,191,196,202,208,214,220,224,232,237,243,248,254,260,266,272,276,284,289,295,300,306,312,318,324,328,336,341,347,352]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA0 : (List.range' 0 4).map cfg.Af = [1,6,12,16] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA1 : (List.range' 4 4).map cfg.Af = [23,28,35,40] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA2 : (List.range' 8 4).map cfg.Af = [46,52,58,64] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA3 : (List.range' 12 4).map cfg.Af = [68,76,81,87] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA4 : (List.range' 16 4).map cfg.Af = [92,98,104,110] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA5 : (List.range' 20 4).map cfg.Af = [116,120,128,133] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA6 : (List.range' 24 4).map cfg.Af = [139,144,150,156] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA7 : (List.range' 28 4).map cfg.Af = [162,168,172,180] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA8 : (List.range' 32 4).map cfg.Af = [185,191,196,202] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA9 : (List.range' 36 4).map cfg.Af = [208,214,220,224] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA10 : (List.range' 40 4).map cfg.Af = [232,237,243,248] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA11 : (List.range' 44 4).map cfg.Af = [254,260,266,272] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA12 : (List.range' 48 4).map cfg.Af = [276,284,289,295] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA13 : (List.range' 52 4).map cfg.Af = [300,306,312,318] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA14 : (List.range' 56 4).map cfg.Af = [324,328,336,341] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA15 : (List.range' 60 2).map cfg.Af = [347,352] := by decide +kernel

set_option maxRecDepth 100000 in
theorem hAv : (List.range 62).map cfg.Af = Avals := by
  rw [List.range_eq_range']
  exact GalCert.Cfg.rmap_app cfg.Af 0 4 58 hA0 (GalCert.Cfg.rmap_app cfg.Af 4 4 54 hA1 (GalCert.Cfg.rmap_app cfg.Af 8 4 50 hA2 (GalCert.Cfg.rmap_app cfg.Af 12 4 46 hA3 (GalCert.Cfg.rmap_app cfg.Af 16 4 42 hA4 (GalCert.Cfg.rmap_app cfg.Af 20 4 38 hA5 (GalCert.Cfg.rmap_app cfg.Af 24 4 34 hA6 (GalCert.Cfg.rmap_app cfg.Af 28 4 30 hA7 (GalCert.Cfg.rmap_app cfg.Af 32 4 26 hA8 (GalCert.Cfg.rmap_app cfg.Af 36 4 22 hA9 (GalCert.Cfg.rmap_app cfg.Af 40 4 18 hA10 (GalCert.Cfg.rmap_app cfg.Af 44 4 14 hA11 (GalCert.Cfg.rmap_app cfg.Af 48 4 10 hA12 (GalCert.Cfg.rmap_app cfg.Af 52 4 6 hA13 (GalCert.Cfg.rmap_app cfg.Af 56 4 2 hA14 (hA15)))))))))))))))

set_option maxHeartbeats 0 in
theorem hrec : ∀ k, (([(1, 16), (-1, 15), (-1, 7), (1, 6)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide)
    (GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 0 in
theorem hgfw : ∀ n < 27 + 2 * cfg.L, ((GalCert.csOf [1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1] 16).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem hsmall : ∀ n < 16, GalCert.conv a [1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1] n = ([1, 5, 6, 4, 7, 5, 7, 5, 6, 5, 1, 0, 0, 1, 0, -1] : List ℤ).getD n 0 := by
  have e : a = fun n => if n = 0 then 1 else if n < 62 then (Avals.getD n 0 : ℤ) else (cfg.A n : ℤ) := by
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

end P315660

open PowerSeries OMA.S_oeis_a315660 in
theorem OMA.solution : type_of% @OMA.S_oeis_a315660.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 16 := ⟨n - 16, by omega⟩
    have h := P315660.hrec k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    rw [show k + 16 - 1 = k + 15 by omega,
      show k + 16 - 9 = k + 7 by omega,
      show k + 16 - 10 = k + 6 by omega,
      P315660.ha (k + 16) (by omega),
      P315660.ha (k + 15) (by omega),
      P315660.ha (k + 7) (by omega),
      P315660.ha (k + 6) (by omega)]
    linarith
  · have hD : (X^10 - X^9 - X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : (-X^15 + X^13 + X^10 + 5*X^9 + 6*X^8 + 5*X^7 + 7*X^6 + 5*X^5 + 7*X^4 + 4*X^3 + 6*X^2 + 5*X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 5, 6, 4, 7, 5, 7, 5, 6, 5, 1, 0, 0, 1, 0, -1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from P315660.hc P315660.hV a P315660.ha _ _ 16 (by decide) (by decide) P315660.hgfw P315660.hsmall
