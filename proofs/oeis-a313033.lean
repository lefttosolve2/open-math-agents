import OMAStatements.S_oeis_a313033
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
  let r2 := Nat.land pk 63
  let b2 := Nat.shiftRight pk 6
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
  let r2 := Nat.land pk 63
  let b2 := Nat.land (Nat.shiftRight pk 6) 63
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


namespace P313033
open OMA.S_oeis_a313033

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 13) := [
⟨0,0,0,0,0,[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)],0,0,0,0,0,0,0,0,0,0,0,0,99858503439337201001056238996784939810497041011771232734652678206061599792782967533549608225996487621886711560469471014185169549269709581556121091124067207356416118647527319510691810746572996968771553693771643520813677667279776868579801253071182808908066785961528242437942891775116,25795560600313276006653933669300286835402987306092685426688,[⟨0,0,0,0⟩,⟨0,0,1,1⟩,⟨0,0,2,2⟩,⟨0,0,3,3⟩,⟨0,0,4,3⟩,⟨0,0,5,3⟩,⟨0,0,6,3⟩,⟨0,0,7,1⟩,⟨0,0,8,2⟩,⟨0,0,9,1⟩,⟨0,0,10,3⟩,⟨0,0,11,2⟩,⟨0,0,12,2⟩]⟩,
⟨1,-2,-1,0,0,[(1,-2,0),(-1,2,0),(-2,-1,5)],-2,-1,5,5,0,0,0,0,7,0,0,0,58088089315842023759153501900108327493764124348800964359390098332613478872434052792192570763526204328636500314367059165408015551269120891027139037405638227322731487075706721141347701161179783615904660149042192773759557560190983706983007394374302973183129120130818576725236583748611310564336712571829597116651741222814362196682133233273860089519498644980741499409100882973604581777938988944966876442819704448618977969789912849111092343967160373276414341948500418067960309744708694321766602665981376718246610317333782086199157068068333475790402005168403845923644586,679782308924374882590847487932372722138958006620782433873270715591095525042472224740072753151066073689591203437248961,[⟨-2,-1,0,8⟩,⟨-2,-1,1,9⟩,⟨-2,-1,2,6⟩,⟨-2,-1,3,7⟩,⟨-2,-1,4,8⟩,⟨-2,-1,5,5⟩,⟨-2,-1,6,6⟩,⟨-2,-1,7,7⟩,⟨-2,-1,8,7⟩,⟨-2,-1,9,7⟩,⟨-2,-1,10,5⟩,⟨-2,-1,11,6⟩,⟨-2,-1,12,6⟩]⟩,
⟨1,-1,-2,0,0,[(2,-1,0),(-2,1,0),(-1,-2,5)],-1,-2,5,5,0,0,0,0,8,0,0,0,58170483769218125799564803066195642310401229972987864275215943520160034968209837751472783940288572991101923194047325242829753481656468891302007350786710065900444722303138763512174931462647246833592411682857531848484850312286306638400298074003228140324564782201444712403870110203746432140140382236221356101166531030115443805033338836570044215395250881295490470537323671839833406276950663656867994945597375142889195114302704538524799310319753367621321648407395469348738084236180474828046547179278380948733118188938331157013833741573116981737178528353766945771558865,660157664014178729004670522495877750456992293374739377912070327884320465146448336539969905094967560650936494164349506,[⟨-1,-2,0,8⟩,⟨-1,-2,1,9⟩,⟨-1,-2,2,9⟩,⟨-1,-2,3,10⟩,⟨-1,-2,4,6⟩,⟨-1,-2,5,9⟩,⟨-1,-2,6,6⟩,⟨-1,-2,7,8⟩,⟨-1,-2,8,6⟩,⟨-1,-2,9,7⟩,⟨-1,-2,10,7⟩,⟨-1,-2,11,8⟩,⟨-1,-2,12,7⟩]⟩,
⟨0,0,0,0,0,[(1,1,0),(-1,-1,0),(1,-1,1),(-1,1,-2)],0,0,0,0,0,0,0,0,0,0,0,0,100284046281735833974613286755183583829040269264059445191430958693317325296126712226987289398224517899851398192300838056987836995583196507825256356086863593184040896858875407485817215862300909777454508582333651649878124251186706351512774779139762901824043614857033111360907602309458,19621136194324331073525742589586485447921125138431324823890,[⟨1,-1,0,7⟩,⟨1,-1,1,8⟩,⟨1,-1,2,9⟩,⟨1,-1,3,10⟩,⟨1,-1,4,6⟩,⟨1,-1,5,10⟩,⟨1,-1,6,8⟩,⟨1,-1,7,8⟩,⟨1,-1,8,7⟩,⟨1,-1,9,7⟩,⟨1,-1,10,9⟩,⟨1,-1,11,9⟩,⟨1,-1,12,8⟩]⟩,
⟨1,1,-1,0,0,[(1,1,0),(-1,-1,0),(1,-1,4)],1,-1,4,2,0,0,0,0,7,0,0,0,58335272675970329880387405398370271943675441221361664106867633895253147159761407670033210293830255759112948293515583666964478622764175562672416687645727921441839407413453357474950143402480349874059587364442328631743385670004414947083371322252273980595072204144258043722444043342802275313125294009786631193105433150579998448063854132362164792098234630599978744562099103716834117600808414551545383258993088067946108933925698273745062916972956641511694395918173563467374338891978593569146818866396084582624233400352211758348663912841855918195261221510913699316318548,985388054735628150701067103808692677511412683954202525329769049525637235190648606887715708306011676058121110909755732,[⟨2,-2,0,14⟩,⟨2,-2,1,15⟩,⟨2,-2,2,16⟩,⟨2,-2,3,17⟩,⟨2,-2,4,13⟩,⟨2,-2,5,17⟩,⟨2,-2,6,15⟩,⟨2,-2,7,15⟩,⟨2,-2,8,14⟩,⟨2,-2,9,14⟩,⟨2,-2,10,16⟩,⟨2,-2,11,16⟩,⟨2,-2,12,15⟩]⟩,
⟨0,0,0,0,0,[(0,1,0),(0,-1,0),(1,0,1),(-1,0,-2)],0,0,0,0,0,0,0,0,0,0,0,0,126968564924852592129573592691200064003565086914794699534297526415240174011006169383661909820581916980736407145587438630768695611077950711914473006834435860946453980721689240479442909797980506796090388225009834977003673337795885498430215315160565475997471627595509994913816692914048270366224767381279129828333644701704642786369651003319013411439835374434227028054414182568320427987410605970345995233833202009034085863082087660146523647245800104741126435797507839977269949234533032543389864443520023478882981932902855372996733412906351499050718978433801396982927680,1049495077345347380654263047347810103532700629915108686341396018213737483858535721953615144349970197943674216758452544,[⟨1,0,0,4⟩,⟨1,0,1,5⟩,⟨1,0,2,6⟩,⟨1,0,3,7⟩,⟨1,0,4,4⟩,⟨1,0,5,7⟩,⟨1,0,6,6⟩,⟨1,0,7,5⟩,⟨1,0,8,5⟩,⟨1,0,9,4⟩,⟨1,0,10,6⟩,⟨1,0,11,6⟩,⟨1,0,12,5⟩,⟨2,0,0,8⟩,⟨2,0,1,9⟩,⟨2,0,2,10⟩,⟨2,0,3,11⟩,⟨2,0,4,7⟩,⟨2,0,5,11⟩,⟨2,0,6,9⟩,⟨2,0,7,9⟩,⟨2,0,8,8⟩,⟨2,0,9,8⟩,⟨2,0,10,10⟩,⟨2,0,11,10⟩,⟨2,0,12,9⟩]⟩,
⟨1,2,0,0,0,[(0,1,0),(0,-1,0),(1,0,3)],1,0,3,2,0,0,0,0,8,0,0,0,42868099738748241576481531249110881811833639799869173906678348723265666462070399937410702224140103072442717741307524297963365353543603688584957676660988134959335930979559968482383437144980353530968038129613791916715661599757024514365828814380819213733156379751985274157215865330734111914836243548775278840630792626442697081062876523748054014658018813699307464317271936841697471713368654134804214661068082355822400317836107158259996609446521181625740012990843420967142299495368891474822715186613564058563356787638858173741426520628099923299517505305648088510547393266005649004852489821441362740050555466085896743419162853454030736332231159706825136087332978923111970818321023787159500106461952550026372890977397664146121288696589459413964013133024476122029044210008181604419642638764826962098207249568572322798035262483367606465458110879413329210189020817241915787349769000454182086076193313660473724637500570233802606410221894622297990545867668066157052538038178202799298119403781434859246968949284829963454729478606582707742468175071443370594858207938877205796637317182841605678149846275758100549688282691061054264074415137925,2646735989810411683073144698564259735225198370933236774808353073071331563968297183363652758027514059021321869868629927733985542579282789205678137962142145804194892757827936691570767080297883929631898900641623376479984358142888712021125,[⟨3,0,0,12⟩,⟨3,0,1,13⟩,⟨3,0,2,14⟩,⟨3,0,3,15⟩,⟨3,0,4,11⟩,⟨3,0,5,15⟩,⟨3,0,6,13⟩,⟨3,0,7,13⟩,⟨3,0,8,12⟩,⟨3,0,9,12⟩,⟨3,0,10,14⟩,⟨3,0,11,14⟩,⟨3,0,12,13⟩,⟨4,0,0,16⟩,⟨4,0,1,17⟩,⟨4,0,2,18⟩,⟨4,0,3,19⟩,⟨4,0,4,15⟩,⟨4,0,5,19⟩,⟨4,0,6,17⟩,⟨4,0,7,17⟩,⟨4,0,8,16⟩,⟨4,0,9,16⟩,⟨4,0,10,18⟩,⟨4,0,11,18⟩,⟨4,0,12,17⟩]⟩,
⟨0,0,0,0,0,[(-1,2,0),(1,-2,0),(2,1,1),(-2,-1,-5)],0,0,0,0,0,0,0,0,0,0,0,0,100851436738267344606022683766381775853764573597521882342147634069122922323313960736118720339273812025409393227477378150725755933275693936824526290605873733035968110457789868603909836300547709068906544945701997577493300772275509623479597811732219657964121561453114997609250125279582,26002432865877127876373759552204229604089774548464510869854,[⟨2,1,0,8⟩,⟨2,1,1,7⟩,⟨2,1,2,9⟩,⟨2,1,3,8⟩,⟨2,1,4,9⟩,⟨2,1,5,10⟩,⟨2,1,6,10⟩,⟨2,1,7,9⟩,⟨2,1,8,9⟩,⟨2,1,9,8⟩,⟨2,1,10,10⟩,⟨2,1,11,10⟩,⟨2,1,12,9⟩]⟩,
⟨1,2,1,0,0,[(-1,2,0),(1,-2,0),(2,1,10)],2,1,10,5,0,0,0,0,7,0,0,0,58664850489474738042032610062719531210223863718109263770171014645439371542864547507154063000913562049204677912107211813942604713695503059668168819529687858763090336231458225012587664157917205056146006947932505186450056988486998817113610408989684980190181601218714144715434334498518139619546487937607310030894531980358651365243337642501727666680409474858226934124488511591540348893793428705357848417826618796471409729915511282387361197563064950249362984941705463323099925097932768982491811206664117841647457366413999177060178247250078308589081108014102903816319327,1305846962563408307253253864884312347554100087578510376456804157795108632370511049573946309054573786244057173670732127,[⟨4,2,0,15⟩,⟨4,2,1,14⟩,⟨4,2,2,16⟩,⟨4,2,3,15⟩,⟨4,2,4,16⟩,⟨4,2,5,17⟩,⟨4,2,6,17⟩,⟨4,2,7,16⟩,⟨4,2,8,16⟩,⟨4,2,9,15⟩,⟨4,2,10,17⟩,⟨4,2,11,17⟩,⟨4,2,12,16⟩]⟩,
⟨1,1,2,0,0,[(-2,1,0),(2,-1,0),(1,2,5)],1,2,5,5,0,0,0,0,8,0,0,0,58747244942850840082443911228806846026860969342296163685996859832985927638640332466434276177684383683602232907970239642396904740219929542837128950607866693590599567533532836072801600203808005490732810429070931529515124488333347355038135694730415566512310656352454994291029454042732251209242178136366088036439192492140604242402861692369165291470632195626258670943274530708507744886667952376810062829794270257183076600471604674072612495482601623248861857800323682243737982734058257876925344897046119833863451841304580944187204917574754654878724247883475583682105701,1296073119792825681881956022784453432801794088817046501208804028707418537554185109219646102860929877354912038946910281,[⟨1,2,0,8⟩,⟨1,2,1,7⟩,⟨1,2,2,9⟩,⟨1,2,3,8⟩,⟨1,2,4,11⟩,⟨1,2,5,10⟩,⟨1,2,6,11⟩,⟨1,2,7,9⟩,⟨1,2,8,10⟩,⟨1,2,9,9⟩,⟨1,2,10,11⟩,⟨1,2,11,10⟩,⟨1,2,12,10⟩]⟩,
⟨0,0,0,0,0,[(-1,-1,0),(1,1,0),(-1,1,1),(1,-1,-2)],0,0,0,0,0,0,0,0,0,0,0,0,101276979580665977579579731524780419872307801848566524395698410296399408923192357055028768995025241739956724178624309711717871890055424899227552633233162713226561374596145387164609550535188031177475196460193247976897074644326251512308653809923946407293526832857587157805454349082982,25810871057639965485182355689633040271911209125445858897994,[⟨-1,1,0,7⟩,⟨-1,1,1,6⟩,⟨-1,1,2,6⟩,⟨-1,1,3,5⟩,⟨-1,1,4,10⟩,⟨-1,1,5,6⟩,⟨-1,1,6,9⟩,⟨-1,1,7,7⟩,⟨-1,1,8,9⟩,⟨-1,1,9,8⟩,⟨-1,1,10,8⟩,⟨-1,1,11,7⟩,⟨-1,1,12,8⟩]⟩,
⟨1,-1,1,0,0,[(-1,-1,0),(1,1,0),(-1,1,4)],-1,1,4,2,0,0,0,0,7,0,0,0,58912033849603044163266513560981475660135180590669963517648550208079039830191902384994702531226056577543261994170653133101201292583961894913840569797260020899515317668105215949891001995247408877672014867710322223317980438654563362414334490757388318765715803503786412016567682146316997919507826333052440188624059813018703928913127210551671992990317430308430030093151993755033313234478690701866750854290758042731111572255902563687877249006832566524867259434825663296725277689098901550393609416566511072398169411721864353932484281457630733396570440401121057814507879,1296227038576758861402179775863246681575470354781363527324259941931111250340466556309633164160461991914044834781179979,[⟨-2,2,0,14⟩,⟨-2,2,1,13⟩,⟨-2,2,2,13⟩,⟨-2,2,3,12⟩,⟨-2,2,4,17⟩,⟨-2,2,5,13⟩,⟨-2,2,6,16⟩,⟨-2,2,7,14⟩,⟨-2,2,8,16⟩,⟨-2,2,9,15⟩,⟨-2,2,10,15⟩,⟨-2,2,11,14⟩,⟨-2,2,12,15⟩]⟩,
⟨0,0,0,0,0,[(0,-1,0),(0,1,0),(-1,0,1),(1,0,-2)],0,0,0,0,0,0,0,0,0,0,0,0,127545326098485306412452578749699930534610147861690371368978807762673797805341233936374118227267809739868005715548903716728709416576121239080353667912608747845246162735985916532039885867265438679840899337489178445745960088103442902303554871091132310992146529280307475556543052538724808126680732007424286413776026192097421355790640384935151522952192942750580578855142224959855025128857725713368932222429395050798435988082705831569917632116287710285046993861401514403112676422413692039931330362590496701927434919753284687065055451945440202602581967822045464389534861,1380006055719692367028095599713341560613287463664942580627985749430682239278712864807766094217373258828874240116163020,[⟨-2,0,0,8⟩,⟨-2,0,1,9⟩,⟨-2,0,2,6⟩,⟨-2,0,3,7⟩,⟨-2,0,4,9⟩,⟨-2,0,5,5⟩,⟨-2,0,6,7⟩,⟨-2,0,7,7⟩,⟨-2,0,8,8⟩,⟨-2,0,9,8⟩,⟨-2,0,10,6⟩,⟨-2,0,11,6⟩,⟨-2,0,12,7⟩,⟨-1,0,0,4⟩,⟨-1,0,1,5⟩,⟨-1,0,2,2⟩,⟨-1,0,3,3⟩,⟨-1,0,4,5⟩,⟨-1,0,5,1⟩,⟨-1,0,6,4⟩,⟨-1,0,7,3⟩,⟨-1,0,8,4⟩,⟨-1,0,9,4⟩,⟨-1,0,10,3⟩,⟨-1,0,11,2⟩,⟨-1,0,12,3⟩]⟩,
⟨1,-2,0,0,0,[(0,-1,0),(0,1,0),(-1,0,3)],-1,0,3,2,0,0,0,0,8,0,0,0,43062702007823200382582356398951997653200119896036230127257136637577753245626464552969291874574387599861066534352976444847979521311415268648296476966303847180691358282715119340756722154714595433220946987994563359613122144706224144755183626948474500787584002667731302457718097229653367603779126476965916929693675556528134455260136040467326847527961500459271149586612363940857136687671047632028121539515146773595015389533574796658607637606374995160456218559998863045540532723041469475556148074279565038118927363109971746344229862815966993815130439948015731274654773532238724079495000628372730173679830808652938887787749356333860386558635855363030572134295908512878924995833088839036163032452458313999552308529723766285827771650290390894462471086226820025733168777490903478621594514425303985349723988840479034723263389784106065214568866050177172017310734458454394633042943473650007217663765254900532004562766767839502289642629303082735593905742806253381026238890715772583409727418440169291887603105512679594392755642580902791515887908948582853178184930678095488739289972461571741012746862003003977547299127734009705170427496158349,1878022009284499732969310331291073655032373289089764827354036274690793457264666693650946286806574996814251537549791992616603321365662766535112433617082113820288817085692086967093522270829839858136586944674570056824028123829109808071117,[⟨-4,0,0,16⟩,⟨-4,0,1,17⟩,⟨-4,0,2,14⟩,⟨-4,0,3,15⟩,⟨-4,0,4,17⟩,⟨-4,0,5,13⟩,⟨-4,0,6,15⟩,⟨-4,0,7,15⟩,⟨-4,0,8,16⟩,⟨-4,0,9,16⟩,⟨-4,0,10,14⟩,⟨-4,0,11,14⟩,⟨-4,0,12,15⟩,⟨-3,0,0,12⟩,⟨-3,0,1,13⟩,⟨-3,0,2,10⟩,⟨-3,0,3,11⟩,⟨-3,0,4,13⟩,⟨-3,0,5,9⟩,⟨-3,0,6,11⟩,⟨-3,0,7,11⟩,⟨-3,0,8,12⟩,⟨-3,0,9,12⟩,⟨-3,0,10,10⟩,⟨-3,0,11,10⟩,⟨-3,0,12,11⟩]⟩,
⟨0,0,0,0,0,[(-2,1,1),(1,-2,1),(2,-1,-1),(-1,2,-1)],0,0,0,0,0,0,0,0,0,0,0,0,101844370037197488210989128535978611897032106183222840378739583281279223769880861520782255992167576105731695581382979328826467559640458721413416528940549976112506336337504595909229099588275111005632176985929071774573375376079300678447106797192707528214391943731665154732301620666689,13164358850224589715182331746374274649873152340284764783054,[⟨-1,-1,0,5⟩,⟨-1,-1,1,6⟩,⟨-1,-1,2,4⟩,⟨-1,-1,3,5⟩,⟨-1,-1,4,4⟩,⟨-1,-1,5,4⟩,⟨-1,-1,6,2⟩,⟨-1,-1,7,4⟩,⟨-1,-1,8,3⟩,⟨-1,-1,9,4⟩,⟨-1,-1,10,2⟩,⟨-1,-1,11,3⟩,⟨-1,-1,12,3⟩]⟩,
⟨1,-2,-1,0,0,[(-2,1,2),(1,-2,1),(-1,2,-1)],-2,1,2,3,0,0,0,0,7,0,0,0,59241611663107452324911718225330734926683603087417563180951930958265264213295042222115555238308948114089431287078027534330550675289333407875866050823404276951689980737099533637637822292719032287815335068585833981301453677606917085881296793206345576413580105250418158864696950136266406471663210372682994573351980301323202397651419274517603336201317714642639808421550033162005893246913408633599625362202591969982243932571645383756916573824330791150823621712473508498000466578673250355391899261138007946224489087325076823256993255817734505807038589945717436479443265,680859740434842825422820103113735335617569012722275357172257682476601756026923256241145651766790103441574437212094927,[⟨-3,-2,0,12⟩,⟨-3,-2,1,13⟩,⟨-3,-2,2,11⟩,⟨-3,-2,3,12⟩,⟨-3,-2,4,11⟩,⟨-3,-2,5,10⟩,⟨-3,-2,6,10⟩,⟨-3,-2,7,11⟩,⟨-3,-2,8,11⟩,⟨-3,-2,9,11⟩,⟨-3,-2,10,9⟩,⟨-3,-2,11,10⟩,⟨-3,-2,12,10⟩]⟩,
⟨1,-1,-2,0,0,[(1,-2,2),(-2,1,1),(2,-1,-1)],1,-2,2,3,0,0,0,0,8,0,0,0,59324006116483554365323019391418049743320708711604463096777776145811820309070827181395768415079769747505792003042045339358256336927775776121253025103612346819612278512777651363380396725117662217838590774623608890071769049898765082816590640191198466214123646149767810964618799471990923535570990878478763496075446438254226200431753605633232501859862926568956456160556452038007384045767470210673814419073469139212333791871603696603079300783955224433623467079608414541058819185990412798030858135440417135929545532172891766805341269696938159163537038345072195435828369,661235095501710985623941748989989896705382244811933191667385621738071050126755572089595859128469762843995464240988624,[⟨-2,-3,0,13⟩,⟨-2,-3,1,14⟩,⟨-2,-3,2,12⟩,⟨-2,-3,3,13⟩,⟨-2,-3,4,11⟩,⟨-2,-3,5,12⟩,⟨-2,-3,6,10⟩,⟨-2,-3,7,12⟩,⟨-2,-3,8,11⟩,⟨-2,-3,9,12⟩,⟨-2,-3,10,10⟩,⟨-2,-3,11,11⟩,⟨-2,-3,12,11⟩]⟩,
⟨2,-2,-1,-1,-2,[(-2,1,2),(1,-2,2)],-2,1,2,3,1,-2,2,3,7,8,8,7,859301906045939735266503106169016155204024119357498617801641469423599479185501765890691984789092556808964417423139429501586188841684073075312233328230582147733563459693982567672425678011225553666140474157580454689749366360834563303397455314635034487224573310312980484983946727686959300096162698597122003797600552647575059921081097044229532905981240021693390135082392976919649349730201500915550995657565554580450434294654271001382032285887819327762800524364162116045647038165453223637683482771711830047289901561502434556927652957361676545638632269117197858787007212409206887218070355260550120717698648252858072721335967149810068659729059624442133822866911989870038397804697792392015513407844197959824317663597375734177156150491308879577370692737759019358122244697916022654100926950317207883891458335854549916652301997969923403294481325349465239441134584104491811596804459882285714285651168411583736958389144907061467523857438874266691083385364810468827186077182532971073724538636442754176138803862465143070551606572012113522423068411886758111931669536647904870358604738259960197255981292175342110469184385515651662477870325289277952415615358789428999918026818062833852496218757040099074477641511503922706106063558199755753592760718262505149668862076047194599674578624811085786956025990104529902431024119164218926903404088770655024519149548974209139129087256645563350715394517080795800507351775065716973754986682876267071848336995140422332902440323148635353982491659689218160935763279103181537936613477308452226464804340694395490095557354819939967274294912803240372485776518895950499907068004320763263675217041756432838698912253503901757306941353976766798963965851802814958269154269604820437785503014739384504463220734799789906024021902540949056390130575388325500494478680299494280459304389260010024588545896788826660023357852961601323154961396486233242373432738695623433176003114524692200366640789214078216526693215400444253416935898410042829903655146135795317056194362101231885831216927729535100373549661059292608917766646458810266469678428991779233003732725444006972378147494578365996363542213737659054833137812921097852377243211914952438356761169774386892219413113528011988865351029941733892539102539399071950741918653846006305539249982547958851338855299466466394677645497812523215772730583163591218507744361213678544289920649276010158821615834405862350084255299397624554075082301174695808159720074310905629065766247646336726423504959530328951180874484383917542984138826804784197911241405794708392921769125114506110078051206035113203264042549294444453644103239848837587884325917707246301343357295234121050560259512785886273993859650470136725851321322662693410713231172250370775048161371500484494565167068101909744231234945718336915017588788081152312783986927178103155912748178630908223294502199864989334648295002292435744061421711355334349951981852352177206207322881873849925560418958166031157451851874573998795148835975216756868063852643250929506385448839326528905857587596304130912009569130716440980532531320375937035394700604993963300220532592495357437021716085253046342023209014560427509584598968259474955151535079872396192134550193373223964691442724958193341547182358177613440625884319346670296234561202723544514707560125824593304542857931481680632066242843755711948451289129287461577316170807364412494463492898347237370213583958547866520232640392394588353361283794309026961,80495856930965488684341870787020894357095574536025390295618603354842580402254276627327144850936182062198098371059909105955703067855751592884514355011968000025814971428331554092297572706500900942534186740061466743749839494751272415561464276622294278356532664177674508112643983971864462800605849331344273778149900776937909607978066709488846377805380454256104019253854466992110116741310580194555470810287969880945423270292324141943796388203441767060437299926279500420740994376799795997382949257326721168379539538252377947580257497778305770861201304759540546192953112668850023487254675172531730639338104827104921894428930713133850981140938341866459027944118337857299740661343893527694258293424968940720259537,[⟨-4,-4,0,20⟩,⟨-4,-4,1,21⟩,⟨-4,-4,2,19⟩,⟨-4,-4,3,20⟩,⟨-4,-4,4,18⟩,⟨-4,-4,5,18⟩,⟨-4,-4,6,17⟩,⟨-4,-4,7,19⟩,⟨-4,-4,8,18⟩,⟨-4,-4,9,19⟩,⟨-4,-4,10,17⟩,⟨-4,-4,11,18⟩,⟨-4,-4,12,18⟩,⟨-3,-3,0,15⟩,⟨-3,-3,1,16⟩,⟨-3,-3,2,14⟩,⟨-3,-3,3,15⟩,⟨-3,-3,4,13⟩,⟨-3,-3,5,13⟩,⟨-3,-3,6,12⟩,⟨-3,-3,7,14⟩,⟨-3,-3,8,13⟩,⟨-3,-3,9,14⟩,⟨-3,-3,10,12⟩,⟨-3,-3,11,13⟩,⟨-3,-3,12,13⟩,⟨-2,-2,0,10⟩,⟨-2,-2,1,11⟩,⟨-2,-2,2,9⟩,⟨-2,-2,3,10⟩,⟨-2,-2,4,8⟩,⟨-2,-2,5,8⟩,⟨-2,-2,6,7⟩,⟨-2,-2,7,9⟩,⟨-2,-2,8,8⟩,⟨-2,-2,9,9⟩,⟨-2,-2,10,7⟩,⟨-2,-2,11,8⟩,⟨-2,-2,12,8⟩]⟩,
⟨0,0,0,0,0,[(-1,-1,1),(2,-1,1),(1,1,-1),(-2,1,-1)],0,0,0,0,0,0,0,0,0,0,0,0,102411760493728998842398525547176803921756410517944362500690123419538063125441111519330594231439752621724323837764135950037352847980656230773126635282903714427637214572909932918352967905718981644979874671673972077773831989724903977183046607193117571487309588061302146592373712691534,19644522418641326738123403521229871138113566252169421201742,[⟨0,-1,0,5⟩,⟨0,-1,1,6⟩,⟨0,-1,2,6⟩,⟨0,-1,3,7⟩,⟨0,-1,4,2⟩,⟨0,-1,5,6⟩,⟨0,-1,6,4⟩,⟨0,-1,7,5⟩,⟨0,-1,8,3⟩,⟨0,-1,9,4⟩,⟨0,-1,10,5⟩,⟨0,-1,11,5⟩,⟨0,-1,12,4⟩]⟩,
⟨1,-1,-2,0,0,[(-1,-1,2),(2,-1,1),(-2,1,-1)],-1,-1,2,3,0,0,0,0,8,0,0,0,59571189476611860486556922889679994193232025584165162844255311708451488596398182059236407945408824735202519837748065540964243840556807412490353458857063421313944611560433631429273220315117813425518250211733703670470775042030183786339391215603327510573606823961294826325791724333892764933975182880480197967254972404861707037216184381844541675719810046540777435331334446832715666825673810198052088290609786000712354233650976447039157011578869979895321165288818181579439028687347708138829333476187439525945467579897004256779821468758981847295629492007948795845607760,661465973677610754926572423665620364798986012356146840200862117747774968627197579900538239424322445771326403836911952,[⟨-1,-3,0,13⟩,⟨-1,-3,1,14⟩,⟨-1,-3,2,14⟩,⟨-1,-3,3,15⟩,⟨-1,-3,4,10⟩,⟨-1,-3,5,14⟩,⟨-1,-3,6,11⟩,⟨-1,-3,7,13⟩,⟨-1,-3,8,11⟩,⟨-1,-3,9,12⟩,⟨-1,-3,10,12⟩,⟨-1,-3,11,13⟩,⟨-1,-3,12,12⟩]⟩,
⟨1,1,-1,0,0,[(2,-1,2),(-1,-1,1),(1,1,-1)],2,-1,2,3,0,0,0,0,7,0,0,0,59653583929987962526968224055767309009869131208352062760081156895998044692173967018516621122163224158515321222885944059049292129578905726271030753611084464216730703031818983196212723181617841043511101947886555853895770422271620946108985846626908850827219742394776092951523620760327454304978307966840496975738238148043280474451838638988441622623889217576364134906352953503137928338611866148080246806256617853923955588298008934405696267753214083279506456374483841643544798124145024575881383349329940928182834805616105149421459583666030703618892781971130896443332565,986619405617182836594385503281321461969986656814293144587643162706157069944808385597892571278113820985902090590791637,[⟨1,-2,0,12⟩,⟨1,-2,1,13⟩,⟨1,-2,2,13⟩,⟨1,-2,3,14⟩,⟨1,-2,4,9⟩,⟨1,-2,5,13⟩,⟨1,-2,6,11⟩,⟨1,-2,7,12⟩,⟨1,-2,8,10⟩,⟨1,-2,9,11⟩,⟨1,-2,10,12⟩,⟨1,-2,11,12⟩,⟨1,-2,12,11⟩]⟩,
⟨2,-1,-2,1,-1,[(-1,-1,2),(2,-1,2)],-1,-1,2,3,2,-1,2,3,8,7,7,8,860743083246855357601409508501029397480712981738881911310684244276668745569826451882404013339912005196774090390713821460292547020770885293823983425576821555613797381816405045759914093848408258873155548074678769900600102513770280188936340548265107933555638994828674399762846411301121017768902466986457303021611990203139158155764421727388244019663397955188611539074946123215385270616044355615069659513669938736842911392837570627445224636429056431349480829752261185838422692376556542110966065793222831720851404854427485812395476066256924255916010843972097765183176796960222284609279593547318594071768714757378106816523211969809492036475689550469661421706778279974792279037017900180938279232770802697290997062877146315233193079450001602609505685756921598857494107884875265897039848679402556963249646498667825320596981956359880557827968142584577742030613931836578545966409562951156189483177019656627883266946059059202568440566564516469106399211340092298323113079258186084831833464451357202105811028146633133413908305920680068153624427798949384594888427546021824643442320789778532449147881700451449310800518364418498662269893289438558823650982694794741623385257039010797268709543523959866881482040604568940083214839278794495395982027739249896348507117477029160618684227723496880635785491189558304959025194662623844433589978997680252563480242312347348150655749807598369039481870597096765079692131787989987990648064118943018385407421130843881864793992822937133422088313866212920144961093331770406012913404884498246271030805758840856890664118360575122556944535204602383898418625232802356057376150424717749682036690504637840568827719692818969496516066601025133195841549874452708490196398671032452087847984235776922332895626178385160642021856294384942665578646869596398773576082631761545464489832287754525055116200474436168523874691108954941961622549071428976389741835078876812128204241487724072654558356498796339827170184646607218498893862184453183936965962897022644346877355532497960525385873735127127293815784141752145718210531627935386835917516105539363790048204147201012749413694538374871502912852935570372073890169212384764723429129568002960407499639158128884017948057955445854994350495863818739535756262373701222377084979243293367974182186970162463880766031009829236859821499229245789776987198225828170382053614111212491085978771698387573787958567106756430059200987272216371281703407871874803280287481859989277165073794273845077376361235665191119390611396783818502459527952075279678670866538588247441996737287845356929948954698841272229852398607130752813993912118595309950965554404575223817090806555453148908448719095417275929566092730886404918884872967706693625870163435712834509018108170030207577274612754896602351476319778546833089596407851301217539272638046059481782369757350675430485794255564530386757435913059071584296784902965459567873845293425192185372956676443561623174549026343581031412342406992615673970203351251225722427796935087550577522948934757890506935094541972161072329322888324613925245331069016171615133165052508224268173277431026149641635395606915937103349621778559966104275325209892758094566411885828579383758247680902861418235484879536911851161894033088683668219217996105516783871262255440621580553405038601822933563301209052007637280950236777792866552348327566828719992430219242734318365210146281946472897547369621642485471595562586361591460204693895526550951893,80527248510152761956725796149712446255429322136006185022117164903884607395391725562299770478217287183919854545634316709443084253330115017717906486230620489621571340830406553439271239574448538297076772802670927483481532270345284544015970228948704794155205966486912404536878490221878020219469551372075939418919314246138332796928676908941651845620631215920484894849962689270899736583498292143253167946296282301255230864897912169883325306286184684033978401351457419139755637024496159634444825317184524159668945229140602450566762451754466970621642075085004635091828339548605898769858361292295868329734389888457448745270101556113604455479246937180969207683846587222667566397442686431463224531622814041026242517,[⟨0,-4,0,20⟩,⟨0,-4,1,21⟩,⟨0,-4,2,21⟩,⟨0,-4,3,22⟩,⟨0,-4,4,17⟩,⟨0,-4,5,21⟩,⟨0,-4,6,18⟩,⟨0,-4,7,20⟩,⟨0,-4,8,18⟩,⟨0,-4,9,19⟩,⟨0,-4,10,19⟩,⟨0,-4,11,20⟩,⟨0,-4,12,19⟩,⟨0,-3,0,15⟩,⟨0,-3,1,16⟩,⟨0,-3,2,16⟩,⟨0,-3,3,17⟩,⟨0,-3,4,12⟩,⟨0,-3,5,16⟩,⟨0,-3,6,13⟩,⟨0,-3,7,15⟩,⟨0,-3,8,13⟩,⟨0,-3,9,14⟩,⟨0,-3,10,14⟩,⟨0,-3,11,15⟩,⟨0,-3,12,14⟩,⟨0,-2,0,10⟩,⟨0,-2,1,11⟩,⟨0,-2,2,11⟩,⟨0,-2,3,12⟩,⟨0,-2,4,7⟩,⟨0,-2,5,11⟩,⟨0,-2,6,8⟩,⟨0,-2,7,10⟩,⟨0,-2,8,8⟩,⟨0,-2,9,9⟩,⟨0,-2,10,9⟩,⟨0,-2,11,10⟩,⟨0,-2,12,9⟩]⟩,
⟨0,0,0,0,0,[(0,-2,1),(1,1,1),(0,2,-2),(-1,-1,-1)],0,0,0,0,0,0,0,0,0,0,0,0,102979150950260509473807922558374995946480714852659688195450006333755931895875046822593737970990264628285071891993825533816927253716332942576396283029377460502049377933149286343837605925473978925043698509431020632706458944029879659699068857370431387960453616985584950068371511402819,19650254498220895511868050303155977116527732951207897604419,[⟨2,-1,0,11⟩,⟨2,-1,1,12⟩,⟨2,-1,2,13⟩,⟨2,-1,3,14⟩,⟨2,-1,4,10⟩,⟨2,-1,5,14⟩,⟨2,-1,6,12⟩,⟨2,-1,7,12⟩,⟨2,-1,8,11⟩,⟨2,-1,9,11⟩,⟨2,-1,10,13⟩,⟨2,-1,11,13⟩,⟨2,-1,12,12⟩]⟩,
⟨1,1,-1,0,0,[(0,-2,3),(1,1,1),(-1,-1,-1)],0,-2,3,2,0,0,0,0,7,0,0,0,59900767290116268648202127554029253459780448080912762507558692458637712979501321896357260652483895228272400139562354161827756616459417978948221898009127495665277700170580168767272086258290276966909222370631987989736976764122799989159099536312553407167898373238015695537167242781061207527760190751228646635038679962784208229473939734348764333899568918891505079768340062763434541145347401941469945667466067668027170067541006337399294899724995356211064421662515500680746998777777690040170055791982519925944712476998203950505061231297429459970824274418485753501991236,986850283182993356143192758055052685302228741743616783063390968980764143291031867793296663574654248644919422871544132,[⟨3,-2,0,18⟩,⟨3,-2,1,19⟩,⟨3,-2,2,20⟩,⟨3,-2,3,21⟩,⟨3,-2,4,17⟩,⟨3,-2,5,21⟩,⟨3,-2,6,19⟩,⟨3,-2,7,19⟩,⟨3,-2,8,18⟩,⟨3,-2,9,18⟩,⟨3,-2,10,20⟩,⟨3,-2,11,20⟩,⟨3,-2,12,19⟩]⟩,
⟨1,2,0,0,0,[(1,1,2),(0,-2,1),(0,2,-2)],1,1,2,2,0,0,0,0,8,0,0,0,43368505573512421363597938777273751118204588618584461331023803360068175334071708948847075610975295296125522910046742247854043724577083364662699073815935840581930672828891129880507303107321720297431908040609003343726544160223996559555837400339915081518872509149259568377901187978588271972031307799234610015391623138694544782568350096276103645900705689548010241897710980935850383557395750383668884389148661577299451183798814728720066433952651473155594703833588372975669805503952832840457911868343150883924668933485800167713547930099959253752691920206549900075190924636038672339093045889084940035979956024687961137970140353699432178810704237970953167246908918331813945897042583823235854660030641327365046401718395964353860413848015326710341323183007369089336498043720824710667332360179509551841724070630294553311390037673077874890379786480961588434737311066569877358827375974266857434694097045436587426643286107264860434617598031422588193842994648423317358474717209542225906284198575658661374957531194277852887123206468989979105205484951182360730981384703515258080116664156545249118108277731702229747870629588317254250909707895126,2650229262124299029133835758463712336573932758953805633957681971922602192486002838206317505268523816848692224256549208531776091252499716420361291521309518774320265576732780909503296983222176391702140211535068937831873225818745747546454,[⟨3,-1,0,15⟩,⟨3,-1,1,16⟩,⟨3,-1,2,17⟩,⟨3,-1,3,18⟩,⟨3,-1,4,14⟩,⟨3,-1,5,18⟩,⟨3,-1,6,16⟩,⟨3,-1,7,16⟩,⟨3,-1,8,15⟩,⟨3,-1,9,15⟩,⟨3,-1,10,17⟩,⟨3,-1,11,17⟩,⟨3,-1,12,16⟩,⟨4,-1,0,19⟩,⟨4,-1,1,20⟩,⟨4,-1,2,21⟩,⟨4,-1,3,22⟩,⟨4,-1,4,18⟩,⟨4,-1,5,22⟩,⟨4,-1,6,20⟩,⟨4,-1,7,20⟩,⟨4,-1,8,19⟩,⟨4,-1,9,19⟩,⟨4,-1,10,21⟩,⟨4,-1,11,21⟩,⟨4,-1,12,20⟩]⟩,
⟨2,1,-1,2,0,[(0,-2,3),(1,1,2)],0,-2,3,2,1,1,2,2,7,8,8,7,4940336476409696999970391613773157383980934768804463311137293921230214777812137154358099481838219277890488662140479211752856750039930403416100276331554799335649627538928663024371068992893869876733383895053521238456503186801252555965751232159706069670374727653985663612242517221905434451764957563727865873957171659602924510556031623182237982383997904400548740244954145132195903559425292155343062628128979801161577906245899090051318354632118945898064215380189364622907766974366187609650500461957678775818819546904900812522263604574949956419310719075993781262269696101914921202802865568217001178851978909349633534220575931591258469552604293650441199339636173142334655623597281918679853324629582174260143417414924957616403307410164613866941066159535266004037061736001584739884541328847991977114422239350445766601360721284423726041784225305916756511688690271489453301413243225818432908834000854823399124414702889961941433880213094692757884775780046857262086016575729944019424925100545197459052118702796356730934749767647263567484072691872888087978100261424929627801042307791803764677889101596120304034479760197464108321157028189687891583650111176721243034828477685051463758681595296466274825931786849604941045671667263449527578215358134872468754156775886749983376788857243247024848251739450828167582184419660100350906140802948944733543632002755554322806561099102475064482687032588737567068980521382924815954669585960212495515445302412316917727479758565958023833960586521914981573552286817197614508238404872263222169847494168960455734810382803868654857551891309995636935249818821791245616794496554319718827418296408819818815340533566096757252457773042829681955470103915568895707376036272872225454528101465434451258892104948119555595813456708004465723791065750519174424497950264617077228966819047413136060617898427991010924860997224697546462269991120516393192235927096027238265282214194329313948080169319153014608838289703667075765180447312193428954483450711783776702913269538530370982243824247513437963483878435093816481633840898447329916337353924111607530503298577590294235968911652892149900002960239203797099428207669653656257721455485099105424643060817830410378467991481095759954378196501963947152982046643538142678268975696873845062882350097133819468804439,16854344402775854904416594072509399878032305056341157578092300790934904185003684586123813205730775247953398739351210469767865793825969175915334723731486831040173292995069416272190516260638766302019493586038077666129373876703575277821329252479261462723171378881119852562620279078387540060434833896048984942600913374451771574919349147325163241764230487480020467906701119777514304664127046203493503948285665260960074602102329919962357445568716464472384916751485776715030871,[⟨4,-2,0,22⟩,⟨4,-2,1,23⟩,⟨4,-2,2,24⟩,⟨4,-2,3,25⟩,⟨4,-2,4,21⟩,⟨4,-2,5,25⟩,⟨4,-2,6,23⟩,⟨4,-2,7,23⟩,⟨4,-2,8,22⟩,⟨4,-2,9,22⟩,⟨4,-2,10,24⟩,⟨4,-2,11,24⟩,⟨4,-2,12,23⟩,⟨5,-2,0,26⟩,⟨5,-2,1,27⟩,⟨5,-2,2,28⟩,⟨5,-2,3,29⟩,⟨5,-2,4,25⟩,⟨5,-2,5,29⟩,⟨5,-2,6,27⟩,⟨5,-2,7,27⟩,⟨5,-2,8,26⟩,⟨5,-2,9,26⟩,⟨5,-2,10,28⟩,⟨5,-2,11,28⟩,⟨5,-2,12,27⟩]⟩,
⟨0,0,0,0,0,[(1,-2,1),(0,2,1),(-1,2,-1),(0,-2,-2)],0,0,0,0,0,0,0,0,0,0,0,0,103546541406792020105217319569573187971205019187376559585712917151059136979383676970947725972910927545808901444602431818177741466482601690851555494622557897525918416790003779426757464800382436833191167213963612360142034981652309276915230320494559618446687170234508399489773876912455,26031566135550458223398417244344217790772447883452886458695,[⟨3,1,0,11⟩,⟨3,1,1,10⟩,⟨3,1,2,13⟩,⟨3,1,3,12⟩,⟨3,1,4,11⟩,⟨3,1,5,14⟩,⟨3,1,6,13⟩,⟨3,1,7,12⟩,⟨3,1,8,12⟩,⟨3,1,9,11⟩,⟨3,1,10,13⟩,⟨3,1,11,13⟩,⟨3,1,12,12⟩]⟩,
⟨1,2,0,0,0,[(1,-2,2),(0,2,1),(0,-2,-2)],1,-2,2,2,0,0,0,0,8,0,0,0,43451906545973117994784006698634229335933080088370342568414712466201926812738593784086471175448377651244806402402833926680213285554700983860230948119251147559840899129590742120992596173633316241776053758884040939913387350169816380478328607008703006364839574495561832367145163858292775456759411507138320527228584025009205963297249367357642880183865395961655928002332949080782516481671408494991216710794143280525036060631131390290499423844245968152704949758005053512626862568037264771597593825694387243060839187508700921667032033510967790024511220201978738328574154225596614173667670742327147032134878087887857083754458544602338740083110401754197168726531470531233222534086479862883009624808899423592054370122285904420164331449983472667339088602142592664073587181762640293518367216095050022244903983527685716453135979007138710777432035187865633617637315491700711256690601256351802748671362851992225483875822562949451687104359662739164579208009133451900182937076183736474235639373153383863391102550191295752073268887790953999879042754827899541504242082360780754736677997329073645457655605277984804856361625617034729624059253469530,2650811474176613586810617601780287770132055156957233777149236788397813963905620447358986071665077577160939557125344724827179102005853193671258764917511004217863917016596586421309631507723913306060078340993837890838965389814694947955034,[⟨4,1,0,15⟩,⟨4,1,1,14⟩,⟨4,1,2,17⟩,⟨4,1,3,16⟩,⟨4,1,4,14⟩,⟨4,1,5,18⟩,⟨4,1,6,16⟩,⟨4,1,7,16⟩,⟨4,1,8,15⟩,⟨4,1,9,15⟩,⟨4,1,10,17⟩,⟨4,1,11,17⟩,⟨4,1,12,16⟩,⟨5,1,0,19⟩,⟨5,1,1,18⟩,⟨5,1,2,21⟩,⟨5,1,3,20⟩,⟨5,1,4,18⟩,⟨5,1,5,22⟩,⟨5,1,6,20⟩,⟨5,1,7,20⟩,⟨5,1,8,19⟩,⟨5,1,9,19⟩,⟨5,1,10,21⟩,⟨5,1,11,21⟩,⟨5,1,12,20⟩]⟩,
⟨1,2,1,0,0,[(0,2,3),(1,-2,1),(-1,2,-1)],0,2,3,2,0,0,0,0,7,0,0,0,60312739556996778850258633384465827542965976201847262086687918396370493458380246692758326536329570109946943438166798201401245876534924134791702572616916726132142298060219999164640154101502604358381960570199118845864402432483675085060769225246819656220939808686179204834393093306319772656489408970023234747239810865410418603577058818242909953328394453697482847427799778779704581933118978873358479978791159415029018935874860829988096385809400282891324453901782902402036696221817302267090495689772157442195149692838011487531927029955762132499163791330158261145207112,1307386150425675788535624041349495648979151147041537861631426486665792389330525952240661984856634743912072440159936840,[⟨5,2,0,18⟩,⟨5,2,1,17⟩,⟨5,2,2,20⟩,⟨5,2,3,19⟩,⟨5,2,4,18⟩,⟨5,2,5,21⟩,⟨5,2,6,20⟩,⟨5,2,7,19⟩,⟨5,2,8,19⟩,⟨5,2,9,18⟩,⟨5,2,10,20⟩,⟨5,2,11,20⟩,⟨5,2,12,19⟩]⟩,
⟨2,2,0,2,1,[(1,-2,2),(0,2,3)],1,-2,2,2,0,2,3,2,8,7,7,8,4952995890827146577727149558366146366378783306368039264137773563965354830982655065343502812296456120908125144115447451720072833884255538462765330278469244810800858320657210333176509274218643902024563048071194592864390004750272347784280812359014659198712331328818315500090754356032081673192380325168680298582947963708286735796298494727759154693480978432230605694285548358312848459927622965161533538951355796522323850486095609727595165951535902284722728261166961309613957640720838632077647526027702113401540121237276734470544737956182486765681811129679749169798767133205772437910378083448211701287783479438802119188667327131683810735343200090968886323130814281261685618461739520631566121037573916845510681415444692426879582580526894341830186501227026286840607872177126528678693627074730591757652437881733095623945380695286713811600537150918609968011370051258089421658345524672027686716752555074819181008658515662376444798641771524379327312166158207143701156201791762185880469376295305647855277724038367416578427748148836991764834758471930426175468870837603113211319057984436356827438757699199060288703176686957119351915039401870092509947780592121487504060005041420899564925194010592648224166569757004982957586724418592415080131006164470798779111759778370640079519358774448003484714239905310073401368296845539480675786465099079660168362444183366753986542637455981314611576308044844178016430279967683036468083325657486162314240881718215355582789601686946366642374649984570138839841705173324904542152072460927876543653620231307329786526376805804006994469861399401799735606458978390121263092119455434111498080059667303608880857606219135431078678695356444550643697269941697191988403810043924471966982607506624223718476181549643964238998223277253247507302122231085820666901601297100041849739789689724467419019068542131184574003656749328522500518669032381937130042486354413878429895236241429425282827182479044853045373349787109487956555197951349761080124850624627315728221672684802676531889225452149782044070471420359522215264454743048450388940378336314710769610931757074633090646021496233920637861122208994762772259809218134210975398716077522222922228699877776451218409805099427329261543151096139873963957264387402868280462059858849277456326248016729677752815964,16859280873275313308137611895270656499387714410561309118337764185425728033553058317759558508501466999027583181900949899648921124121441487745594315807726248614041488577884072743470248881999348246964261444654448223719398444627754895649103791561770849286459824924533402705685152671189752699068529979908587545634130168752601800502675618919461872587039416528268873193872673259793315006329134472494946077347522456225630748057986363141779158920183474356757189364345838016307548,[⟨6,2,0,22⟩,⟨6,2,1,21⟩,⟨6,2,2,24⟩,⟨6,2,3,23⟩,⟨6,2,4,21⟩,⟨6,2,5,25⟩,⟨6,2,6,23⟩,⟨6,2,7,23⟩,⟨6,2,8,22⟩,⟨6,2,9,22⟩,⟨6,2,10,24⟩,⟨6,2,11,24⟩,⟨6,2,12,23⟩,⟨7,2,0,26⟩,⟨7,2,1,25⟩,⟨7,2,2,28⟩,⟨7,2,3,27⟩,⟨7,2,4,25⟩,⟨7,2,5,29⟩,⟨7,2,6,27⟩,⟨7,2,7,27⟩,⟨7,2,8,26⟩,⟨7,2,9,26⟩,⟨7,2,10,28⟩,⟨7,2,11,28⟩,⟨7,2,12,27⟩]⟩,
⟨0,0,0,0,0,[(2,-1,1),(-1,2,1),(-2,1,-1),(1,-2,-1)],0,0,0,0,0,0,0,0,0,0,0,0,104113931863323530736626716580771379995929323522129130174345784577507119072931574893539239254358493291994860071489388792931070301377106340529239639838017476544092745722702389207975382079583526112528675040768381594698424138873364892251120092403042110593678771355352202299640088224098,25841521903846891091321269924770216579506553104194437394526,[⟨1,1,0,5⟩,⟨1,1,1,4⟩,⟨1,1,2,6⟩,⟨1,1,3,5⟩,⟨1,1,4,7⟩,⟨1,1,5,7⟩,⟨1,1,6,8⟩,⟨1,1,7,6⟩,⟨1,1,8,7⟩,⟨1,1,9,6⟩,⟨1,1,10,8⟩,⟨1,1,11,7⟩,⟨1,1,12,7⟩]⟩,
⟨1,2,1,0,0,[(2,-1,2),(-1,2,1),(1,-2,-1)],2,-1,2,3,0,0,0,0,7,0,0,0,60559922917125084971492536882727771992877293074407961834165453959010161745707601570598966066642252264218706967573108972847128710891175802229180564940086776702886373057308659126983310301867237231862031403478704037399041784015561905778656812002893307968357372858956790812534138897081237294548853599914334402026435271997490653310811048901764170490743307086568087415053915063946428715403895232720948595892748312535482854254879128860860890124544839976768505624546071965741122757141131594949489884004531010423692089222829408178750957525904907407459776214789037604868449,1297766226416090656604417306671197040456030927364078153444966007071401705773673414180920794613358873066100296617275487,[⟨3,2,0,12⟩,⟨3,2,1,11⟩,⟨3,2,2,13⟩,⟨3,2,3,12⟩,⟨3,2,4,14⟩,⟨3,2,5,14⟩,⟨3,2,6,15⟩,⟨3,2,7,13⟩,⟨3,2,8,14⟩,⟨3,2,9,13⟩,⟨3,2,10,15⟩,⟨3,2,11,14⟩,⟨3,2,12,14⟩]⟩,
⟨1,1,2,0,0,[(-1,2,2),(2,-1,1),(-2,1,-1)],-1,2,2,3,0,0,0,0,8,0,0,0,60642317370501187011903838048815086809514398698594861749991299146556717841483386529879179243413064024067735086606267183380405536402998700697805319994261820003289088713984328330317460822531524876008274774278167213509963790386594744754321344262160872707282747059051578766515821863704741875547015471018076103333315359470125830741612354907776403453521621464639572280535190921214332219057100195019335388779740746862249298469579840367789357110138592283121364925237270967753623600609143644728832348094111367891564750029067067224305320781779860652458959264029420216004963,1297843185808057246364529183210655832144557873737243656717445583533102223120583446530470601537369870435512195107270752,[⟨2,3,0,13⟩,⟨2,3,1,12⟩,⟨2,3,2,14⟩,⟨2,3,3,13⟩,⟨2,3,4,15⟩,⟨2,3,5,15⟩,⟨2,3,6,16⟩,⟨2,3,7,14⟩,⟨2,3,8,15⟩,⟨2,3,9,14⟩,⟨2,3,10,16⟩,⟨2,3,11,15⟩,⟨2,3,12,15⟩]⟩,
⟨2,2,1,1,2,[(2,-1,2),(-1,2,2)],2,-1,2,3,-1,2,2,3,7,8,8,7,865066614849602224606128715497069124310779568883031791837812568835876544722800509857540098992370350360203109293436997336411621558031321949359233717615539779254499148183672480022379341359939155200715000217933622661456804531877845224564331221333286245502314000471360227487312861130811799637952897487907873487008600122888976724975120845813512814557529326784028900385623820404996254209145563911767308614103953809490741255000695353703046867561318418747207450698901370999449145137630791266016212570665696069517003036380208066702186382844654569017240882490908624044657490302415445016851284590071703257290090525074471936051619319025093639801834455763295088123951750527301525213693008851673887192088162643380543022436055214099622043195473266886537843119602949221519377480449498451030585503233807089397891082277542007989611302301919508167918709160576254370269999040356275952643418058284231512241210244277191512332405298896467182194585513968234904720288835715956013042754347602783015000114409027732160408568324090129590432582800344808710101069843106191606041617292315658128994309123963618996495805015957386498507931792810100278316433329823543966398692687868657924516672937243543597192172344209001203003865550783049472761506720687155544781656951761009344833650170690706345981971772108527891977174824812179197074515481793731516564466468158512053019271876265562287530565367102029013675822840862354077575706012967238182335024051049602347409855558486491946921487015671731086406134077881407981734804115716643298136096479394860830243987431952776000184727770841581998024626339016580794626447480342276260939835065259129641993592487312946176839058295961376353391393259844658477670128905239212454900620934007615647310580927655741570648544817094295093392842114242644230022192276283635838064461240116162337044855091820611636631323093942562768921784864075343243056219576249397394958469533745910770620109350598053981888334462906443032750794695010791133728416058460876617884629189237766654569046933316940864218441616934504907051920926053911674418924609728954428367643982019467081625569110804191996524019221248407738977700246711449449127276647488059018610691129664497028857093437235114135219767680615581031492303306940373119397716504082540945968116388755595133589977656788473903544735942380276047278875893358007627268342172030995990035159195721973640173545214159227778092912185632167016601080716139962271602120408339233146218726959731232862128955219876795204329998944566965414359884062490387409942420677289261436054518774768190631423691401324736507648622148517421838492763718428630746388324296626874505565681176723432375413512576699087212663129488917106406713268143277315041976616774047031033086089887076970296120833136674987361445468389127183008348933058570216490835645334399967821167275331928917932244633944675503931535384918780464563633769474354148650957646719600523137752052962371408887619698301939505420066450860813048127308374337902527533140620505146774984228349755507194131484711937541750845251454384173974943957528131251256102221780711228121590159963321051289328754711845852985984693755382359498161458746836174411786300026329679635309428620025662086625653963847777980441389431707166684358718675223538667580081441157676968684430620312989832440249317635769097740239191474547899952444574491392875629274093337926700231768311578022799495474857508726002596387110948103230033251752640595775500886346092384585,145413642690246615970378709758931510758443327688993467411153299352396120993272269010775680216018031621826004761687142983601158714119907349756743930908311059923666550836821437659425238367227390920495808397416918662914169119654093211055950096120939094865022258408883528406147700002920781685737891187614578148877641212309006895883371359873049414179611570526793853467354820435952551984981406662629660118300138577233846469340794613791825496439784009484064136768043585742255071861135308059876472947123483663479562436616808540893615876316120355731407104282915607333045244457811037466501234088732561974149156822755240177546619132272641008812568800881253976294034572055420905758528528772419866556067758845270732897,[⟨2,2,0,10⟩,⟨2,2,1,9⟩,⟨2,2,2,11⟩,⟨2,2,3,10⟩,⟨2,2,4,12⟩,⟨2,2,5,12⟩,⟨2,2,6,13⟩,⟨2,2,7,11⟩,⟨2,2,8,12⟩,⟨2,2,9,11⟩,⟨2,2,10,13⟩,⟨2,2,11,12⟩,⟨2,2,12,12⟩,⟨3,3,0,15⟩,⟨3,3,1,14⟩,⟨3,3,2,16⟩,⟨3,3,3,15⟩,⟨3,3,4,17⟩,⟨3,3,5,17⟩,⟨3,3,6,18⟩,⟨3,3,7,16⟩,⟨3,3,8,17⟩,⟨3,3,9,16⟩,⟨3,3,10,18⟩,⟨3,3,11,17⟩,⟨3,3,12,17⟩,⟨4,4,0,20⟩,⟨4,4,1,19⟩,⟨4,4,2,21⟩,⟨4,4,3,20⟩,⟨4,4,4,22⟩,⟨4,4,5,22⟩,⟨4,4,6,23⟩,⟨4,4,7,21⟩,⟨4,4,8,22⟩,⟨4,4,9,21⟩,⟨4,4,10,23⟩,⟨4,4,11,22⟩,⟨4,4,12,22⟩]⟩,
⟨0,0,0,0,0,[(1,1,1),(-2,1,1),(-1,-1,-1),(2,-1,-1)],0,0,0,0,0,0,0,0,0,0,0,0,104681322319855041368036113591969572020653627856805643674863624524551798096866588483737102793811605696317759761416569799692591513509708671237278707169385829004296970557276444824842552942987066288056900503225737496949994364281275612634274922090314979851419022562785899868003932447050,25847652073088259277920673862467326936585698889677295464546,[⟨0,1,0,5⟩,⟨0,1,1,4⟩,⟨0,1,2,4⟩,⟨0,1,3,3⟩,⟨0,1,4,8⟩,⟨0,1,5,5⟩,⟨0,1,6,7⟩,⟨0,1,7,5⟩,⟨0,1,8,7⟩,⟨0,1,9,6⟩,⟨0,1,10,6⟩,⟨0,1,11,5⟩,⟨0,1,12,6⟩]⟩,
⟨1,1,2,0,0,[(1,1,2),(-2,1,1),(2,-1,-1)],1,1,2,3,0,0,0,0,8,0,0,0,60889500730629493133137741547077031259425715571155561497468834709196386128810741407719818773725262300410914673243467818246327784160580577958457833558981084738003524516423594821651453365660658719824578174317316377782496774867287243099313698372433573712397245215152304246994336900085843159306973595012703846436581470252955902562723621559179580765289045336803779168850936075698047464024790725871537647667615373808286072827446345629920795770429860570995860841230941351092984777738625849128137992558556497456751888678870898459179668525703270789183190893046169107846309,1298074063983957015644864812808765666859585546270344359444440873511782968799400055733333433249251908904654549738958947,[⟨1,3,0,13⟩,⟨1,3,1,12⟩,⟨1,3,2,12⟩,⟨1,3,3,11⟩,⟨1,3,4,16⟩,⟨1,3,5,13⟩,⟨1,3,6,15⟩,⟨1,3,7,13⟩,⟨1,3,8,15⟩,⟨1,3,9,14⟩,⟨1,3,10,14⟩,⟨1,3,11,13⟩,⟨1,3,12,14⟩]⟩,
⟨1,-1,1,0,0,[(-2,1,2),(1,1,1),(-1,-1,-1)],-2,1,2,3,0,0,0,0,7,0,0,0,60971895184005595173549042713164346076062821195342461413294679896742942224586526367000031950504566602769718678279235188414905195193803187873057930514525905203021014652818280171932086051851542387459229150879743918769999883410292086045509074552196338933558230952794938393380666152805301122362081605272303415154867351045526520901980466792052746233060061386222410141753007825613814329775087493480192686411626409941031481570644302061183238637445548772189135946835310642008118685511611097066341613079732869644155963884486193899495454902679792550316178744510890321949003,1298151023375923605404976689348162291246423679249051894116115078788620734330086239189730715074205013812970092089192548,[⟨-1,2,0,12⟩,⟨-1,2,1,11⟩,⟨-1,2,2,11⟩,⟨-1,2,3,10⟩,⟨-1,2,4,15⟩,⟨-1,2,5,11⟩,⟨-1,2,6,14⟩,⟨-1,2,7,12⟩,⟨-1,2,8,14⟩,⟨-1,2,9,13⟩,⟨-1,2,10,13⟩,⟨-1,2,11,12⟩,⟨-1,2,12,13⟩]⟩,
⟨2,1,2,-1,1,[(1,1,2),(-2,1,2)],1,1,2,3,-2,1,2,3,8,7,7,8,866507792050517846941035117829082366587468431264415085346855343688945811107125195849252127543189798748012782261011389295117979737118134167870983814961779187134733070306094958109867757197121861478928030905896322095151234781759962306082324186812778571311859360252995433135297977643298172570632775621958804770678130534010126500265597287464969166911141188741486017124204967517225030160256828481290057628468042377845074748718735681353318133222766115230605716345918638124194250300826476879484313565087691165576793563154852141167412662379963350476737641636320522663867737530963599550392916259995291945212943039338912403426421208139958348859269560343726312402550272674255464923623862735159276387615378113275801963622795583605707540262872289642192563454981289132775515623402075658902013869645283694174448349022663308363342154471718152979094355115568005806138064864210984300087891829996986767420861778286876785216359475248427398791881633727875190846578949313304576577249586375859668684102933730105280204557315277648834511984696123683545860481956776884163136487813323886585118801421643959715141320474935481411171488198411725741059701932292517130606645375853636682503769248217234554543185822042755333497046498642308167533108973278129320141588492991085276057708417496292900305849160861559758083639071959598426161369529588386942915057809873835038912272565893128065099787691758673920026042179762854242030964935029215313998726953992333516822745636739964756060410733252870594618650605718191199995185336991866746624850120878717896694961205356419657913325706899108307927416343095509855278336995135166397904681260441671006524277109881688486656626484988920123234759775309796062284790710860070392158700250233558138117704308454340932236055844433418246672789371439514460309763671638375498568906631871745666925508830718154821730271133729626103177438443687250615329301707793446676381893308135531277103168059003291546406777311638157443224479476219863558139216962381603691196866875766485246272774009431781323538670393791743697103152727630591074835517728614002191153186055443673328857577777144037426866171190341771795737523600273076987308711573843864865840376518164154713487673525925755244986480146443832031272250949360925467848142474794813516389189184353504917047178190930744962042227495396248932291418198098994457008628678058805131929883513405619618764663117464843594330572209491281289967664372332717646752809575851881910574373500936854401779913009436568169002579281768246268597872422772878905260933101648240157887704529366724441997836433241428808653707592051804597565651866577463986517499211287330733094792816451076907748306172018048094418918114282189981079292162099268408592866622506157172541566107023596858753900828354805025705163228424573490160521228781205258941711979717784978143855275478161271954948012039420910350331948440447842478742028820782696273379007633366789961048949674806182882580651337115694959158661789596342434956925576516958759088016813282629844216343014887857848488022367167532622698524066484786477651395950780153277195952524245245836530007122682707625488714662936804977395431357188377835007727883862712847700951660171390090397102008590528407225121071042282007621480350006223328729565796239030672809398681636398813342520629566984035966604947395661456075700901268364698765264699365057175709574029340384869699109431180506329661821324411604788482618395252987942233347890576189049904327184740,145445034269433889242762635121623062626925793892717506249715109983845012006612322200109723458137106309981001616982351238115326521835778063315745551533528926748278376507142153855675334158406154375594658525796044352519911532171654984257439075208749955533838437371284268972241853167468698336822975434490594082358538333824333827505256345273201498127046524839579088178792851617160428886462659452214119387082278777024884287296858963278375091994494549282463076608920275243497248125728405817449433223407642671121052705085581169161724118115270806857229562750292544643181871095570521454656330404091778699158306320165283437893284349408106840471958345604258755784907766959388729118981602521003740044932430354093092965,[⟨0,2,0,10⟩,⟨0,2,1,9⟩,⟨0,2,2,9⟩,⟨0,2,3,8⟩,⟨0,2,4,13⟩,⟨0,2,5,9⟩,⟨0,2,6,12⟩,⟨0,2,7,10⟩,⟨0,2,8,12⟩,⟨0,2,9,11⟩,⟨0,2,10,11⟩,⟨0,2,11,10⟩,⟨0,2,12,11⟩,⟨0,3,0,15⟩,⟨0,3,1,14⟩,⟨0,3,2,14⟩,⟨0,3,3,13⟩,⟨0,3,4,18⟩,⟨0,3,5,14⟩,⟨0,3,6,17⟩,⟨0,3,7,15⟩,⟨0,3,8,17⟩,⟨0,3,9,16⟩,⟨0,3,10,16⟩,⟨0,3,11,15⟩,⟨0,3,12,16⟩,⟨0,4,0,20⟩,⟨0,4,1,19⟩,⟨0,4,2,19⟩,⟨0,4,3,18⟩,⟨0,4,4,23⟩,⟨0,4,5,19⟩,⟨0,4,6,22⟩,⟨0,4,7,20⟩,⟨0,4,8,22⟩,⟨0,4,9,21⟩,⟨0,4,10,21⟩,⟨0,4,11,20⟩,⟨0,4,12,21⟩]⟩,
⟨0,0,0,0,0,[(0,2,1),(-1,-1,1),(0,-2,-2),(1,1,-1)],0,0,0,0,0,0,0,0,0,0,0,0,105248712776386551999445510603167764045377932191561319299681093368870078149391411412414397153437856009684816146176306328323488956200949538226806743079821776497315126725177542198858650099530588659318799112568910954560497039041081465799318596754646875473631329886097513293383991714984,26245726956371993515304224627338629738838237049717017423974,[⟨-2,1,0,11⟩,⟨-2,1,1,10⟩,⟨-2,1,2,9⟩,⟨-2,1,3,8⟩,⟨-2,1,4,12⟩,⟨-2,1,5,8⟩,⟨-2,1,6,11⟩,⟨-2,1,7,10⟩,⟨-2,1,8,11⟩,⟨-2,1,9,11⟩,⟨-2,1,10,10⟩,⟨-2,1,11,9⟩,⟨-2,1,12,10⟩]⟩,
⟨1,-1,1,0,0,[(0,2,3),(-1,-1,1),(1,1,-1)],0,2,3,2,0,0,0,0,7,0,0,0,61219078544133901294782946211426290525974138067903161160772215459382610511913881244840671480808775964127303299742472970586025403977334745982847687998059759216314835783454307799713996382689647859741432079848895660747175755518472293229556072099290990123582316332034639434212001340157651348975751648899844205194713858391040937335394323139262422044048614990660730755416185174613416115103595795567161956055875005266235108232989553561175782972176663381599151823721344275128449503253815266185945750947692160037074566948105522372612649318963009360050459500226339005961385,1318083505303529652389442036498570228749593960880224105330254698542708595898837758830617249566942972865027997667930215,[⟨-3,2,0,18⟩,⟨-3,2,1,17⟩,⟨-3,2,2,16⟩,⟨-3,2,3,15⟩,⟨-3,2,4,19⟩,⟨-3,2,5,15⟩,⟨-3,2,6,18⟩,⟨-3,2,7,17⟩,⟨-3,2,8,18⟩,⟨-3,2,9,18⟩,⟨-3,2,10,17⟩,⟨-3,2,11,16⟩,⟨-3,2,12,17⟩]⟩,
⟨1,-2,0,0,0,[(-1,-1,2),(0,2,1),(0,-2,-2)],-1,-1,2,2,0,0,0,0,8,0,0,0,43813310759969470063256967691196301612756543124109161263775318592781516553628428070123851954834213862231601793238900927429166873470729916427110975057328499430527214225316980565155115453091746507144838884346888483069055857835096255987364237057704947858222045196510285639866614625730660579360310022760030197805733403930362258300049140471013420080530753095255239994905828978824584295196634865413923077131834761645465530056630706746065666143286075078530235204150513471128488899023720001868665882994134745091219350406217088887748520933947037918417081070092936881578143736095116995094942180978410985403725637467000474296561358153406722681259806516801782302953848735291369944969566604311076688064254041670999730698538332440672068805300488796043069241602133969334228416072073810001042129407653275053079146065511042173255650730724283252611461372128647464335401835492437968559865480779748459634597986819297502139220107544739917382243037656832509678600585992326963843706676427013786626760350405612685238620644473555483797581964583229135592083855668365853854161814348762439529770558057400413666066556024506135558399292680957965648219767976,1883261917755330752060346916003401090699641367955588933577903973016195682747588418238642442188755344822917819961537691262265057579163963255983202520424366541965940135975436948446895400361929918438058657046034568606774585342593158361192,[⟨-4,1,0,19⟩,⟨-4,1,1,18⟩,⟨-4,1,2,17⟩,⟨-4,1,3,16⟩,⟨-4,1,4,20⟩,⟨-4,1,5,16⟩,⟨-4,1,6,18⟩,⟨-4,1,7,18⟩,⟨-4,1,8,19⟩,⟨-4,1,9,19⟩,⟨-4,1,10,17⟩,⟨-4,1,11,17⟩,⟨-4,1,12,18⟩,⟨-3,1,0,15⟩,⟨-3,1,1,14⟩,⟨-3,1,2,13⟩,⟨-3,1,3,12⟩,⟨-3,1,4,16⟩,⟨-3,1,5,12⟩,⟨-3,1,6,14⟩,⟨-3,1,7,14⟩,⟨-3,1,8,15⟩,⟨-3,1,9,15⟩,⟨-3,1,10,13⟩,⟨-3,1,11,13⟩,⟨-3,1,12,14⟩]⟩,
⟨2,-1,1,-2,0,[(0,2,3),(-1,-1,2)],0,2,3,2,-1,-1,2,2,7,8,8,7,4990974134079495310997423392145113313572328919058767123139212492170774990494208798299712803671166649961034590040352171621721085417230943602760492119212581236254550665842852259592830118193117271146208831699214833428120835384391930954805188388773174052603334153858782182488179371907957868640796566612175757414334897959267345698769196160397106333951806410740147247508378226776581838119930463478415830611634950755530231106498932182496300128565889642667520304331827048890904357226829640226802155621055985940663902060554991264911923833684173187843700990580201612368225178431946667116591896949860864615850116876860261977217537174229449448957792641911589389382834156400269221086108679421174320589532604761860116391684766651221836963842594168321121768101138823846276203239820407034289898439963291461868930319440337566752649278339269162679315634892231408816162603084320381550986034543278904984291217841616941135182816418614493161721569997493818876089527849078182020178553217123466167799832958468925991301930857277864277690557062889908945901412224554838571727425451988888584614955376390842631379974865811826233550274582293109786886082218728310862596582572914709203023969113502222588361035311100721515908947055414725301041924034043336994832001919953227376486437142468235550875003054001532482004735800564523918365547251256557681326535696120415843792065424713381094720333769450454131290978911112042137579188020886296245719090718310259343993782743151830514502920725014221322195035635645419482486626010869071246812569031976553394928328966753976157817030534328546199851159934703342768689451121186386308783987646899258591496427041062450257111446123312371817030797410106125269013207799517106343033778102703886723146410458928734568734476106672602258932113194051309450481397536889948372516936210825315653685783283331268613756257593251922445994662919879817331082312626673563363900060157638498792947244891044968675756411418507675311340403717265613511929400541567452735459201088866445590261790102050131006638211978660413468818536879949411543010172054594696074879246924087134228808245276683981704647226566035582600262175855528793085413631144222459465676306864683758861265348852479768483379243959965846102045651380171288622723183506532372544683857403142840638883243529025486492841,11977111549310952023392489456838526745318220327637040534185163762169877557478829801338429920408018091382558057374946478607358791393763646918533969447694107667275909576944203719484971337896003937849355607358700795223099697243814863411622305595908408129786655696325284600295237776143872260986413311426887588133818595032692043567969271083057599790473761465038981005379375909187497927853054429340022419738442190130086725310592794382550472816649317459155998793636524347142249,[⟨-5,2,0,26⟩,⟨-5,2,1,25⟩,⟨-5,2,2,24⟩,⟨-5,2,3,23⟩,⟨-5,2,4,27⟩,⟨-5,2,5,23⟩,⟨-5,2,6,25⟩,⟨-5,2,7,25⟩,⟨-5,2,8,26⟩,⟨-5,2,9,26⟩,⟨-5,2,10,24⟩,⟨-5,2,11,24⟩,⟨-5,2,12,25⟩,⟨-4,2,0,22⟩,⟨-4,2,1,21⟩,⟨-4,2,2,20⟩,⟨-4,2,3,19⟩,⟨-4,2,4,23⟩,⟨-4,2,5,19⟩,⟨-4,2,6,21⟩,⟨-4,2,7,21⟩,⟨-4,2,8,22⟩,⟨-4,2,9,22⟩,⟨-4,2,10,20⟩,⟨-4,2,11,20⟩,⟨-4,2,12,21⟩]⟩,
⟨2,-2,0,-2,-1,[(-1,2,1),(0,-2,1)],-1,2,1,2,0,-2,1,2,8,7,7,8,4994138987683857705436612878293360559171791053449661111389332402854560003786838276046063636285725860715443710534094231613525106378312227364426755605941192605042358361274989086794190188524282409977786931794079260430253343854212642306387297908259715680525378318326416626114720664198438860786980811145436733514365979696685604359361037854397598323891673687578522350951353986692370700676283787386138544953139971724731076843010516432163224212226478809901614862237748119162076196870385884152369913685702370642197650138983394438633569189240771364504326408559943470474570109199403505013202415849726910801512176237122899229314223454582532789481996862646429468820004861946288386309637239573205890927178823406842454233441129967534876582264702774081129992923490351409734085657731247152517706580182093004797469253307189546452758015604366492978673376580126404701268071580391066860103803520509380191878325043187351813687619279659237576301788336622939029656061986193477379183753187933103374752706846280972822117392574553107535568583523885079350524005978283120589706375774298871642478583711204471784248267197424342877240293692407721855083547066829652496936816959905969745470539125152373369895740354748413033866390045338617634728276879942323960866927368834645757369008250824084977087195952819287346870707706190483766978448553591612837792782865868853480396491053813928063966696157455139229394546322854035884226932539954224869092578396240585586505844633424764420067853737267491773643457374154538056694734307631395073303301833232065678409022313795933898033689474112900991192392667639939694309563237401633885046061411919353634161069452933062240953373769456964144233174122675206717246281509369757930055623830332487290700540891612682990330488573712082786718546772238989747615098887019078024210960891906063523823482606233652081670041878467960961693022802384224187943498055294597966075050839940449015138958977821077972369015854275809237289526289318913757609219682781474980642994147262328310260526994175928425813804072200672616680562598918761127537968392682836698054606387483894495785248128395029929016331390621842708564000195971965767916160555988031090605382257558339754798328342637095781706261362143650399180234689582070775745357577240671449921716517237174973823957233744764118186,11978345666935816624322743912528840900657071504537263663903559254303040917264363718050349099912596423460190649541054443035545058376707111692993868880521542906530888135297695002829554343827506360512588275468964933229266584416714007939394642329035232092423306932174010354349571357330185583848043731575286543448868639116809201133942359697972388481803651176655313455950611054059239068321162471584221630550578678518849913816495738070582972901996132746034531390595307882742250,[⟨-4,-1,0,15⟩,⟨-4,-1,1,16⟩,⟨-4,-1,2,13⟩,⟨-4,-1,3,14⟩,⟨-4,-1,4,16⟩,⟨-4,-1,5,12⟩,⟨-4,-1,6,14⟩,⟨-4,-1,7,14⟩,⟨-4,-1,8,15⟩,⟨-4,-1,9,15⟩,⟨-4,-1,10,13⟩,⟨-4,-1,11,13⟩,⟨-4,-1,12,14⟩,⟨-3,-1,0,11⟩,⟨-3,-1,1,12⟩,⟨-3,-1,2,9⟩,⟨-3,-1,3,10⟩,⟨-3,-1,4,12⟩,⟨-3,-1,5,8⟩,⟨-3,-1,6,10⟩,⟨-3,-1,7,10⟩,⟨-3,-1,8,11⟩,⟨-3,-1,9,11⟩,⟨-3,-1,10,9⟩,⟨-3,-1,11,9⟩,⟨-3,-1,12,10⟩]⟩]

def cfg : GalCert.Cfg 13 := ⟨adj, (0, 0, 0), 56, regsData, 0, 0⟩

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
def hr28 : PLift (cfg.regOk 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr29 : PLift (cfg.regOk 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr30 : PLift (cfg.regOk 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr31 : PLift (cfg.regOk 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr32 : PLift (cfg.regOk 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr33 : PLift (cfg.regOk 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr34 : PLift (cfg.regOk 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr35 : PLift (cfg.regOk 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr36 : PLift (cfg.regOk 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr37 : PLift (cfg.regOk 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr38 : PLift (cfg.regOk 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr39 : PLift (cfg.regOk 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr40 : PLift (cfg.regOk 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr41 : PLift (cfg.regOk 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr42 : PLift (cfg.regOk 42 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hqAll : PLift ((List.range 43).all cfg.certRow = true) := ⟨by decide +kernel⟩

theorem hc : cfg.check = true := by
  have e : cfg.regs.length = 43 := by decide +kernel
  refine GalCert.Cfg.check_of_parts cfg hh (fun r hr => ?_) (fun r hr => ?_)
  · rw [e] at hr; interval_cases r
    exacts [hr0.down, hr1.down, hr2.down, hr3.down, hr4.down, hr5.down, hr6.down, hr7.down, hr8.down, hr9.down, hr10.down, hr11.down, hr12.down, hr13.down, hr14.down, hr15.down, hr16.down, hr17.down, hr18.down, hr19.down, hr20.down, hr21.down, hr22.down, hr23.down, hr24.down, hr25.down, hr26.down, hr27.down, hr28.down, hr29.down, hr30.down, hr31.down, hr32.down, hr33.down, hr34.down, hr35.down, hr36.down, hr37.down, hr38.down, hr39.down, hr40.down, hr41.down, hr42.down]
  · rw [e] at hr; exact GalCert.Cfg.all_range hqAll.down hr

set_option maxHeartbeats 0 in
theorem hV : cfg.vbound 126 = true := by decide +kernel

theorem hball : ∀ n, ball n = GalCert.ball cfg.adj cfg.x0 n
  | 0 => rfl
  | n + 1 => by rw [ball, GalCert.ball, hball n]; rfl

theorem ha (n : ℕ) (hn : 1 ≤ n) : a n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a, hball, hball]
  exact GalCert.Cfg.card_step hc k

set_option maxRecDepth 100000 in
def Avals : List ℕ := [1,4,9,14,18,22,28,33,37,41,47,52,55,60,65,70,74,79,84,88,93,97,102,107,112,116,120,126,130,134,139,145,149,152,158,163,167,171,177,182,185,190,195,200,204,209,214,218,223,227,232,237,242,246,250,256,260,264,269,275,279,282,288,293,297,301,307,312,315,320,325,330,334,339,344,348,353,357,362,367,372,376,380,386,390,394,399,405,409,412,418,423,427,431,437,442,445,450,455,460,464,469,474,478,483,487,492,497,502,506,510,516,520,524,529,535,539,542,548,553,557,561,567,572,575,580,585,590,594,599,604,608,613,617,622,627,632,636,640,646,650,654,659,665,669,672,678,683,687,691,697,702,705,710,715,720,724,729,734,738,743,747,752,757,762,766,770,776,780,784,789,795,799,802,808,813,817,821,827,832,835,840,845,850,854,859,864,868,873,877,882,887,892,896,900,906,910,914,919,925,929,932,938,943,947,951,957,962,965,970,975,980,984,989,994,998,1003,1007,1012,1017,1022,1026,1030,1036,1040,1044,1049,1055,1059,1062,1068,1073,1077,1081,1087,1092,1095,1100,1105,1110,1114,1119,1124,1128,1133,1137,1142,1147,1152,1156,1160,1166,1170,1174]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA0 : (List.range' 0 4).map cfg.Af = [1,4,9,14] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA1 : (List.range' 4 4).map cfg.Af = [18,22,28,33] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA2 : (List.range' 8 4).map cfg.Af = [37,41,47,52] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA3 : (List.range' 12 4).map cfg.Af = [55,60,65,70] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA4 : (List.range' 16 4).map cfg.Af = [74,79,84,88] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA5 : (List.range' 20 4).map cfg.Af = [93,97,102,107] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA6 : (List.range' 24 4).map cfg.Af = [112,116,120,126] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA7 : (List.range' 28 4).map cfg.Af = [130,134,139,145] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA8 : (List.range' 32 4).map cfg.Af = [149,152,158,163] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA9 : (List.range' 36 4).map cfg.Af = [167,171,177,182] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA10 : (List.range' 40 4).map cfg.Af = [185,190,195,200] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA11 : (List.range' 44 4).map cfg.Af = [204,209,214,218] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA12 : (List.range' 48 4).map cfg.Af = [223,227,232,237] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA13 : (List.range' 52 4).map cfg.Af = [242,246,250,256] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA14 : (List.range' 56 4).map cfg.Af = [260,264,269,275] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA15 : (List.range' 60 4).map cfg.Af = [279,282,288,293] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA16 : (List.range' 64 4).map cfg.Af = [297,301,307,312] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA17 : (List.range' 68 4).map cfg.Af = [315,320,325,330] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA18 : (List.range' 72 4).map cfg.Af = [334,339,344,348] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA19 : (List.range' 76 4).map cfg.Af = [353,357,362,367] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA20 : (List.range' 80 4).map cfg.Af = [372,376,380,386] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA21 : (List.range' 84 4).map cfg.Af = [390,394,399,405] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA22 : (List.range' 88 4).map cfg.Af = [409,412,418,423] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA23 : (List.range' 92 4).map cfg.Af = [427,431,437,442] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA24 : (List.range' 96 4).map cfg.Af = [445,450,455,460] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA25 : (List.range' 100 4).map cfg.Af = [464,469,474,478] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA26 : (List.range' 104 4).map cfg.Af = [483,487,492,497] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA27 : (List.range' 108 4).map cfg.Af = [502,506,510,516] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA28 : (List.range' 112 4).map cfg.Af = [520,524,529,535] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA29 : (List.range' 116 4).map cfg.Af = [539,542,548,553] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA30 : (List.range' 120 4).map cfg.Af = [557,561,567,572] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA31 : (List.range' 124 4).map cfg.Af = [575,580,585,590] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA32 : (List.range' 128 4).map cfg.Af = [594,599,604,608] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA33 : (List.range' 132 4).map cfg.Af = [613,617,622,627] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA34 : (List.range' 136 4).map cfg.Af = [632,636,640,646] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA35 : (List.range' 140 4).map cfg.Af = [650,654,659,665] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA36 : (List.range' 144 4).map cfg.Af = [669,672,678,683] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA37 : (List.range' 148 4).map cfg.Af = [687,691,697,702] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA38 : (List.range' 152 4).map cfg.Af = [705,710,715,720] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA39 : (List.range' 156 4).map cfg.Af = [724,729,734,738] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA40 : (List.range' 160 4).map cfg.Af = [743,747,752,757] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA41 : (List.range' 164 4).map cfg.Af = [762,766,770,776] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA42 : (List.range' 168 4).map cfg.Af = [780,784,789,795] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA43 : (List.range' 172 4).map cfg.Af = [799,802,808,813] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA44 : (List.range' 176 4).map cfg.Af = [817,821,827,832] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA45 : (List.range' 180 4).map cfg.Af = [835,840,845,850] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA46 : (List.range' 184 4).map cfg.Af = [854,859,864,868] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA47 : (List.range' 188 4).map cfg.Af = [873,877,882,887] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA48 : (List.range' 192 4).map cfg.Af = [892,896,900,906] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA49 : (List.range' 196 4).map cfg.Af = [910,914,919,925] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA50 : (List.range' 200 4).map cfg.Af = [929,932,938,943] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA51 : (List.range' 204 4).map cfg.Af = [947,951,957,962] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA52 : (List.range' 208 4).map cfg.Af = [965,970,975,980] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA53 : (List.range' 212 4).map cfg.Af = [984,989,994,998] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA54 : (List.range' 216 4).map cfg.Af = [1003,1007,1012,1017] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA55 : (List.range' 220 4).map cfg.Af = [1022,1026,1030,1036] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA56 : (List.range' 224 4).map cfg.Af = [1040,1044,1049,1055] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA57 : (List.range' 228 4).map cfg.Af = [1059,1062,1068,1073] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA58 : (List.range' 232 4).map cfg.Af = [1077,1081,1087,1092] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA59 : (List.range' 236 4).map cfg.Af = [1095,1100,1105,1110] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA60 : (List.range' 240 4).map cfg.Af = [1114,1119,1124,1128] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA61 : (List.range' 244 4).map cfg.Af = [1133,1137,1142,1147] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA62 : (List.range' 248 4).map cfg.Af = [1152,1156,1160,1166] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA63 : (List.range' 252 2).map cfg.Af = [1170,1174] := by decide +kernel

set_option maxRecDepth 100000 in
theorem hAv : (List.range 254).map cfg.Af = Avals := by
  rw [List.range_eq_range']
  exact GalCert.Cfg.rmap_app cfg.Af 0 4 250 hA0 (GalCert.Cfg.rmap_app cfg.Af 4 4 246 hA1 (GalCert.Cfg.rmap_app cfg.Af 8 4 242 hA2 (GalCert.Cfg.rmap_app cfg.Af 12 4 238 hA3 (GalCert.Cfg.rmap_app cfg.Af 16 4 234 hA4 (GalCert.Cfg.rmap_app cfg.Af 20 4 230 hA5 (GalCert.Cfg.rmap_app cfg.Af 24 4 226 hA6 (GalCert.Cfg.rmap_app cfg.Af 28 4 222 hA7 (GalCert.Cfg.rmap_app cfg.Af 32 4 218 hA8 (GalCert.Cfg.rmap_app cfg.Af 36 4 214 hA9 (GalCert.Cfg.rmap_app cfg.Af 40 4 210 hA10 (GalCert.Cfg.rmap_app cfg.Af 44 4 206 hA11 (GalCert.Cfg.rmap_app cfg.Af 48 4 202 hA12 (GalCert.Cfg.rmap_app cfg.Af 52 4 198 hA13 (GalCert.Cfg.rmap_app cfg.Af 56 4 194 hA14 (GalCert.Cfg.rmap_app cfg.Af 60 4 190 hA15 (GalCert.Cfg.rmap_app cfg.Af 64 4 186 hA16 (GalCert.Cfg.rmap_app cfg.Af 68 4 182 hA17 (GalCert.Cfg.rmap_app cfg.Af 72 4 178 hA18 (GalCert.Cfg.rmap_app cfg.Af 76 4 174 hA19 (GalCert.Cfg.rmap_app cfg.Af 80 4 170 hA20 (GalCert.Cfg.rmap_app cfg.Af 84 4 166 hA21 (GalCert.Cfg.rmap_app cfg.Af 88 4 162 hA22 (GalCert.Cfg.rmap_app cfg.Af 92 4 158 hA23 (GalCert.Cfg.rmap_app cfg.Af 96 4 154 hA24 (GalCert.Cfg.rmap_app cfg.Af 100 4 150 hA25 (GalCert.Cfg.rmap_app cfg.Af 104 4 146 hA26 (GalCert.Cfg.rmap_app cfg.Af 108 4 142 hA27 (GalCert.Cfg.rmap_app cfg.Af 112 4 138 hA28 (GalCert.Cfg.rmap_app cfg.Af 116 4 134 hA29 (GalCert.Cfg.rmap_app cfg.Af 120 4 130 hA30 (GalCert.Cfg.rmap_app cfg.Af 124 4 126 hA31 (GalCert.Cfg.rmap_app cfg.Af 128 4 122 hA32 (GalCert.Cfg.rmap_app cfg.Af 132 4 118 hA33 (GalCert.Cfg.rmap_app cfg.Af 136 4 114 hA34 (GalCert.Cfg.rmap_app cfg.Af 140 4 110 hA35 (GalCert.Cfg.rmap_app cfg.Af 144 4 106 hA36 (GalCert.Cfg.rmap_app cfg.Af 148 4 102 hA37 (GalCert.Cfg.rmap_app cfg.Af 152 4 98 hA38 (GalCert.Cfg.rmap_app cfg.Af 156 4 94 hA39 (GalCert.Cfg.rmap_app cfg.Af 160 4 90 hA40 (GalCert.Cfg.rmap_app cfg.Af 164 4 86 hA41 (GalCert.Cfg.rmap_app cfg.Af 168 4 82 hA42 (GalCert.Cfg.rmap_app cfg.Af 172 4 78 hA43 (GalCert.Cfg.rmap_app cfg.Af 176 4 74 hA44 (GalCert.Cfg.rmap_app cfg.Af 180 4 70 hA45 (GalCert.Cfg.rmap_app cfg.Af 184 4 66 hA46 (GalCert.Cfg.rmap_app cfg.Af 188 4 62 hA47 (GalCert.Cfg.rmap_app cfg.Af 192 4 58 hA48 (GalCert.Cfg.rmap_app cfg.Af 196 4 54 hA49 (GalCert.Cfg.rmap_app cfg.Af 200 4 50 hA50 (GalCert.Cfg.rmap_app cfg.Af 204 4 46 hA51 (GalCert.Cfg.rmap_app cfg.Af 208 4 42 hA52 (GalCert.Cfg.rmap_app cfg.Af 212 4 38 hA53 (GalCert.Cfg.rmap_app cfg.Af 216 4 34 hA54 (GalCert.Cfg.rmap_app cfg.Af 220 4 30 hA55 (GalCert.Cfg.rmap_app cfg.Af 224 4 26 hA56 (GalCert.Cfg.rmap_app cfg.Af 228 4 22 hA57 (GalCert.Cfg.rmap_app cfg.Af 232 4 18 hA58 (GalCert.Cfg.rmap_app cfg.Af 236 4 14 hA59 (GalCert.Cfg.rmap_app cfg.Af 240 4 10 hA60 (GalCert.Cfg.rmap_app cfg.Af 244 4 6 hA61 (GalCert.Cfg.rmap_app cfg.Af 248 4 2 hA62 (hA63)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxHeartbeats 0 in
theorem hrec : ∀ k, (([(1, 15), (-1, 14), (1, 13), (-1, 12), (-1, 8), (1, 7), (-1, 6), (1, 5)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide)
    (GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 0 in
theorem hgfw : ∀ n < 126 + 2 * cfg.L, ((GalCert.csOf [1, -1, 1, -1, 0, 0, 0, -1, 1, -1, 1] 15).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem hsmall : ∀ n < 15, GalCert.conv a [1, -1, 1, -1, 0, 0, 0, -1, 1, -1, 1] n = ([1, 3, 6, 8, 9, 9, 10, 8, 7, 3, 2, 0, 0, 0, -1] : List ℤ).getD n 0 := by
  have e : a = fun n => if n = 0 then 1 else if n < 254 then (Avals.getD n 0 : ℤ) else (cfg.A n : ℤ) := by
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

end P313033

open PowerSeries OMA.S_oeis_a313033 in
theorem OMA.solution : type_of% @OMA.S_oeis_a313033.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 15 := ⟨n - 15, by omega⟩
    have h := P313033.hrec k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    rw [show k + 15 - 1 = k + 14 by omega,
      show k + 15 - 2 = k + 13 by omega,
      show k + 15 - 3 = k + 12 by omega,
      show k + 15 - 7 = k + 8 by omega,
      show k + 15 - 8 = k + 7 by omega,
      show k + 15 - 9 = k + 6 by omega,
      show k + 15 - 10 = k + 5 by omega,
      P313033.ha (k + 15) (by omega),
      P313033.ha (k + 14) (by omega),
      P313033.ha (k + 13) (by omega),
      P313033.ha (k + 12) (by omega),
      P313033.ha (k + 8) (by omega),
      P313033.ha (k + 7) (by omega),
      P313033.ha (k + 6) (by omega),
      P313033.ha (k + 5) (by omega)]
    linarith
  · have hD : (X^10 - X^9 + X^8 - X^7 - X^3 + X^2 - X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, -1, 1, -1, 0, 0, 0, -1, 1, -1, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : (-X^14 + 2*X^10 + 3*X^9 + 7*X^8 + 8*X^7 + 10*X^6 + 9*X^5 + 9*X^4 + 8*X^3 + 6*X^2 + 3*X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 3, 6, 8, 9, 9, 10, 8, 7, 3, 2, 0, 0, 0, -1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from P313033.hc P313033.hV a P313033.ha _ _ 15 (by decide) (by decide) P313033.hgfw P313033.hsmall
