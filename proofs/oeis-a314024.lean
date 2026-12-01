import OMAStatements.S_oeis_a314024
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


namespace SGBridge

variable {m : ℕ}

def Rel (E : List (Fin m × Fin m × ℤ × ℤ)) (u v : ℤ × ℤ × Fin m) : Prop :=
  ∃ e ∈ E, u.2.2 = e.1 ∧ v.2.2 = e.2.1 ∧ v.1 = u.1 + e.2.2.1 ∧ v.2.1 = u.2.1 + e.2.2.2

def adjE (E : List (Fin m × Fin m × ℤ × ℤ)) (i : Fin m) : List (ℤ × ℤ × Fin m) :=
  (E.filter (fun e => decide (e.1 = i))).map (fun e => (e.2.2.1, e.2.2.2, e.2.1)) ++
    (E.filter (fun e => decide (e.2.1 = i))).map (fun e => (-e.2.2.1, -e.2.2.2, e.1))

def adjOk (E : List (Fin m × Fin m × ℤ × ℤ)) (adj : Fin m → List (ℤ × ℤ × Fin m)) : Bool :=
  (List.finRange m).all fun i =>
    (adj i).all (fun d => decide (d ∈ adjE E i)) && (adjE E i).all (fun d => decide (d ∈ adj i))

theorem mem_adj {E : List (Fin m × Fin m × ℤ × ℤ)} {adj : Fin m → List (ℤ × ℤ × Fin m)}
    (h : adjOk E adj = true) (i : Fin m) (d : ℤ × ℤ × Fin m) : d ∈ adj i ↔ d ∈ adjE E i := by
  simp only [adjOk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h i (List.mem_finRange i)
  exact ⟨h1 d, h2 d⟩

theorem rel_iff (E : List (Fin m × Fin m × ℤ × ℤ)) (u v : ℤ × ℤ × Fin m) :
    (Rel E u v ∨ Rel E v u) ↔ ∃ d ∈ adjE E u.2.2, v = (u.1 + d.1, u.2.1 + d.2.1, d.2.2) := by
  obtain ⟨ux, uy, ui⟩ := u
  obtain ⟨vx, vy, vi⟩ := v
  simp only [Rel, adjE, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (⟨⟨a, b, dx, dy⟩, he, h1, h2, h3, h4⟩ | ⟨⟨a, b, dx, dy⟩, he, h1, h2, h3, h4⟩)
    · simp only at h1 h2 h3 h4
      subst h1 h2 h3 h4
      exact ⟨_, Or.inl ⟨_, ⟨he, rfl⟩, rfl⟩, rfl⟩
    · simp only at h1 h2 h3 h4
      subst h1 h2
      refine ⟨_, Or.inr ⟨_, ⟨he, rfl⟩, rfl⟩, ?_⟩
      simp only [Prod.mk.injEq, and_true]
      constructor <;> omega
  · rintro ⟨d, (⟨⟨a, b, dx, dy⟩, ⟨he, h1⟩, rfl⟩ | ⟨⟨a, b, dx, dy⟩, ⟨he, h1⟩, rfl⟩), hv⟩
    · simp only at h1
      simp only [Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl, rfl⟩ := hv
      exact Or.inl ⟨_, he, h1.symm, rfl, rfl, rfl⟩
    · simp only at h1
      simp only [Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl, rfl⟩ := hv
      refine Or.inr ⟨_, he, rfl, h1.symm, ?_, ?_⟩ <;> simp only <;> omega

variable [NeZero m] {E : List (Fin m × Fin m × ℤ × ℤ)} {adj : Fin m → List (ℤ × ℤ × Fin m)}

theorem adj_iff (h : adjOk E adj = true) (u v : ℤ × ℤ × Fin m) :
    (SimpleGraph.fromRel (Rel E)).Adj u v ↔ u ≠ v ∧ v ∈ GalCert.nbrs adj u := by
  rw [SimpleGraph.fromRel_adj, rel_iff]
  simp only [GalCert.nbrs, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨hne, d, hd, rfl⟩
    exact ⟨hne, d, (mem_adj h _ d).mpr hd, rfl⟩
  · rintro ⟨hne, d, hd, rfl⟩
    exact ⟨hne, d, (mem_adj h _ d).mp hd, rfl⟩

theorem mem_ball_zero (x0 : ℤ × ℤ × Fin m) : ∀ n, x0 ∈ GalCert.ball adj x0 n
  | 0 => by simp [GalCert.ball]
  | n + 1 => by
    simp only [GalCert.ball, Finset.mem_union]
    exact Or.inl (mem_ball_zero x0 n)

theorem mem_ball_iff (h : adjOk E adj = true) (x0 : ℤ × ℤ × Fin m) :
    ∀ (n : ℕ) (v : ℤ × ℤ × Fin m), v ∈ GalCert.ball adj x0 n ↔
      ∃ p : (SimpleGraph.fromRel (Rel E)).Walk v x0, p.length ≤ n
  | 0, v => by
    simp only [GalCert.ball, Finset.mem_singleton, Nat.le_zero]
    constructor
    · rintro rfl
      exact ⟨SimpleGraph.Walk.nil, rfl⟩
    · rintro ⟨p, hp⟩
      exact SimpleGraph.Walk.eq_of_length_eq_zero hp
  | n + 1, v => by
    simp only [GalCert.ball, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro (hv | ⟨u, hu, hv⟩)
      · obtain ⟨p, hp⟩ := (mem_ball_iff h x0 n v).mp hv
        exact ⟨p, by omega⟩
      · obtain ⟨p, hp⟩ := (mem_ball_iff h x0 n u).mp hu
        by_cases hvu : v = u
        · subst hvu
          exact ⟨p, by omega⟩
        · have hadj : (SimpleGraph.fromRel (Rel E)).Adj u v := (adj_iff h u v).mpr ⟨Ne.symm hvu, hv⟩
          exact ⟨SimpleGraph.Walk.cons hadj.symm p, by simp [SimpleGraph.Walk.length_cons]; omega⟩
    · rintro ⟨p, hp⟩
      cases p with
      | nil => exact Or.inl (mem_ball_zero x0 n)
      | @cons _ w _ hadj q =>
        rw [SimpleGraph.Walk.length_cons] at hp
        have hw : w ∈ GalCert.ball adj x0 n := (mem_ball_iff h x0 n w).mpr ⟨q, by omega⟩
        exact Or.inr ⟨w, hw, ((adj_iff h w v).mp hadj.symm).2⟩

theorem reach_of_ball (h : adjOk E adj = true) {x0 v : ℤ × ℤ × Fin m} {n : ℕ}
    (hv : v ∈ GalCert.ball adj x0 n) : (SimpleGraph.fromRel (Rel E)).Reachable x0 v := by
  obtain ⟨p, -⟩ := (mem_ball_iff h x0 n v).mp hv
  exact ⟨p.reverse⟩

def pathOk (adj : Fin m → List (ℤ × ℤ × Fin m)) :
    ℤ × ℤ × Fin m → List (ℤ × ℤ × Fin m) → ℤ × ℤ × Fin m → Bool
  | u, [], v => decide (u = v)
  | u, w :: ws, v => decide (w ∈ (adj u.2.2).map (GalCert.sh u)) && pathOk adj w ws v

theorem reach_of_path (h : adjOk E adj = true) :
    ∀ (u : ℤ × ℤ × Fin m) (ws : List (ℤ × ℤ × Fin m)) (v : ℤ × ℤ × Fin m),
      pathOk adj u ws v = true → (SimpleGraph.fromRel (Rel E)).Reachable u v
  | u, [], v, hp => by
    simp only [pathOk, decide_eq_true_eq] at hp
    subst hp
    rfl
  | u, w :: ws, v, hp => by
    simp only [pathOk, Bool.and_eq_true, decide_eq_true_eq] at hp
    refine SimpleGraph.Reachable.trans ?_ (reach_of_path h w ws v hp.2)
    by_cases hw : u = w
    · subst hw
      rfl
    · refine SimpleGraph.Adj.reachable ((adj_iff h u w).mpr ⟨hw, ?_⟩)
      simp only [GalCert.nbrs, List.mem_toFinset]
      exact hp.1

def transl (E : List (Fin m × Fin m × ℤ × ℤ)) (tx ty : ℤ) :
    SimpleGraph.fromRel (Rel E) →g SimpleGraph.fromRel (Rel E) where
  toFun v := (v.1 + tx, v.2.1 + ty, v.2.2)
  map_rel' := by
    rintro ⟨ux, uy, ui⟩ ⟨vx, vy, vi⟩ hadj
    rw [SimpleGraph.fromRel_adj] at hadj ⊢
    obtain ⟨hne, hr⟩ := hadj
    refine ⟨?_, ?_⟩
    · intro heq
      apply hne
      simp only [Prod.mk.injEq] at heq ⊢
      exact ⟨by omega, by omega, heq.2.2⟩
    · rcases hr with ⟨e, he, h1, h2, h3, h4⟩ | ⟨e, he, h1, h2, h3, h4⟩
      · exact Or.inl ⟨e, he, h1, h2, by simp only at h3 ⊢; omega, by simp only at h4 ⊢; omega⟩
      · exact Or.inr ⟨e, he, h1, h2, by simp only at h3 ⊢; omega, by simp only at h4 ⊢; omega⟩

theorem reach_transl {u v : ℤ × ℤ × Fin m} (hr : (SimpleGraph.fromRel (Rel E)).Reachable u v)
    (tx ty : ℤ) :
    (SimpleGraph.fromRel (Rel E)).Reachable (u.1 + tx, u.2.1 + ty, u.2.2) (v.1 + tx, v.2.1 + ty, v.2.2) :=
  hr.map (transl E tx ty)

theorem connected (i0 : Fin m)
    (hx : (SimpleGraph.fromRel (Rel E)).Reachable (0, 0, i0) (1, 0, i0))
    (hy : (SimpleGraph.fromRel (Rel E)).Reachable (0, 0, i0) (0, 1, i0))
    (hcls : ∀ i : Fin m, ∃ c : ℤ × ℤ, (SimpleGraph.fromRel (Rel E)).Reachable (0, 0, i0) (c.1, c.2, i))
    (v : ℤ × ℤ × Fin m) : (SimpleGraph.fromRel (Rel E)).Reachable (0, 0, i0) v := by
  have hX : ∀ x y : ℤ, (SimpleGraph.fromRel (Rel E)).Reachable (x, y, i0) (x + 1, y, i0) := by
    intro x y
    simpa [add_comm] using reach_transl hx x y
  have hY : ∀ x y : ℤ, (SimpleGraph.fromRel (Rel E)).Reachable (x, y, i0) (x, y + 1, i0) := by
    intro x y
    simpa [add_comm] using reach_transl hy x y
  have hrow : ∀ x : ℤ, (SimpleGraph.fromRel (Rel E)).Reachable (0, 0, i0) (x, 0, i0) := by
    intro x
    induction x using Int.induction_on with
    | zero => rfl
    | succ k ih => exact ih.trans (hX k 0)
    | pred k ih =>
      refine ih.trans ?_
      have := (hX (-(k : ℤ) - 1) 0).symm
      simpa using this
  have hall : ∀ x y : ℤ, (SimpleGraph.fromRel (Rel E)).Reachable (0, 0, i0) (x, y, i0) := by
    intro x y
    induction y using Int.induction_on with
    | zero => exact hrow x
    | succ k ih => exact ih.trans (hY x k)
    | pred k ih =>
      refine ih.trans ?_
      have := (hY x (-(k : ℤ) - 1)).symm
      simpa using this
  obtain ⟨x, y, i⟩ := v
  obtain ⟨c, hc⟩ := hcls i
  have h2 := reach_transl hc (x - c.1) (y - c.2)
  simp only [zero_add, add_sub_cancel] at h2
  exact (hall (x - c.1) (y - c.2)).trans h2

theorem dist_le_iff (h : adjOk E adj = true) {x0 : ℤ × ℤ × Fin m}
    (hconn : ∀ v, (SimpleGraph.fromRel (Rel E)).Reachable x0 v) (n : ℕ) (v : ℤ × ℤ × Fin m) :
    (SimpleGraph.fromRel (Rel E)).dist x0 v ≤ n ↔ v ∈ GalCert.ball adj x0 n := by
  rw [mem_ball_iff h x0 n v]
  constructor
  · intro hd
    obtain ⟨p, hp⟩ := (hconn v).exists_walk_length_eq_dist
    exact ⟨p.reverse, by rw [SimpleGraph.Walk.length_reverse]; omega⟩
  · rintro ⟨p, hp⟩
    have := SimpleGraph.dist_le p.reverse
    rw [SimpleGraph.Walk.length_reverse] at this
    omega

theorem ncard_zero (h : adjOk E adj = true) {x0 : ℤ × ℤ × Fin m}
    (hconn : ∀ v, (SimpleGraph.fromRel (Rel E)).Reachable x0 v) :
    Set.ncard {v | (SimpleGraph.fromRel (Rel E)).dist x0 v = 0} = 1 := by
  have e : {v | (SimpleGraph.fromRel (Rel E)).dist x0 v = 0} = ↑(GalCert.ball adj x0 0) := by
    ext v
    simp only [Set.mem_setOf_eq, Finset.mem_coe, ← dist_le_iff h hconn 0 v, Nat.le_zero]
  rw [e, Set.ncard_coe_finset]
  simp [GalCert.ball]

theorem ncard_succ (h : adjOk E adj = true) {x0 : ℤ × ℤ × Fin m}
    (hconn : ∀ v, (SimpleGraph.fromRel (Rel E)).Reachable x0 v) (k : ℕ) :
    (Set.ncard {v | (SimpleGraph.fromRel (Rel E)).dist x0 v = k + 1} : ℤ) =
      ((GalCert.ball adj x0 (k + 1)).card : ℤ) - (GalCert.ball adj x0 k).card := by
  have e : {v | (SimpleGraph.fromRel (Rel E)).dist x0 v = k + 1} =
      ↑(GalCert.ball adj x0 (k + 1) \ GalCert.ball adj x0 k) := by
    ext v
    simp only [Set.mem_setOf_eq, Finset.coe_sdiff, Set.mem_diff, Finset.mem_coe,
      ← dist_le_iff h hconn]
    omega
  have hsub : GalCert.ball adj x0 k ⊆ GalCert.ball adj x0 (k + 1) := by
    intro x hx
    simp only [GalCert.ball, Finset.mem_union]
    exact Or.inl hx
  rw [e, Set.ncard_coe_finset]
  have := Finset.card_sdiff_add_card_eq_card hsub
  omega

end SGBridge


namespace P314024
open OMA.S_oeis_a314024

def adjL (i : Fin 12) : List (ℤ × ℤ × Fin 12) :=
  match i.val with
  | 0 => [(-1, 0, 0), (1, 0, 0), (-1, -1, 1), (0, 0, 3)]
  | 1 => [(1, 1, 0), (-1, 0, 1), (1, 0, 1), (0, 0, 2)]
  | 2 => [(0, 0, 1), (-1, 0, 2), (1, 0, 2), (0, 0, 4)]
  | 3 => [(0, 0, 0), (-1, 0, 3), (1, 0, 3), (0, 0, 5)]
  | 4 => [(0, 0, 2), (-1, 0, 4), (1, 0, 4), (0, 0, 6), (1, 0, 6)]
  | 5 => [(0, 0, 3), (-1, 0, 5), (1, 0, 5), (-1, 0, 7), (0, 0, 7)]
  | 6 => [(-1, 0, 4), (0, 0, 4), (-1, 0, 6), (1, 0, 6), (-1, 0, 8), (0, 0, 8)]
  | 7 => [(0, 0, 5), (1, 0, 5), (-1, 0, 7), (1, 0, 7), (0, 0, 9), (1, 0, 9)]
  | 8 => [(0, 0, 6), (1, 0, 6), (-1, 0, 8), (1, 0, 8), (0, 0, 10)]
  | 9 => [(-1, 0, 7), (0, 0, 7), (-1, 0, 9), (1, 0, 9), (0, 0, 11)]
  | 10 => [(0, 0, 8), (-1, 0, 10), (1, 0, 10), (0, 0, 11), (1, 0, 11)]
  | _ => [(0, 0, 9), (-1, 0, 10), (0, 0, 10), (-1, 0, 11), (1, 0, 11)]

theorem hadj : SGBridge.adjOk E adjL = true := by decide +kernel

set_option maxRecDepth 100000 in
noncomputable def regsData : List (GalCert.Region 12) := [
⟨0,0,0,0,0,[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)],0,0,0,0,0,0,0,0,0,0,0,0,2612056120127323984047115620916900812288950321828225722965508775030857549309511338019341442153929100437508367435202620574532139443979332377502211958032897310171267999946272901746516442360830993060953028488725058968427784562588696633661908956690825976234761,589675354007915157441032965666750190662872995318464608,[⟨0,0,0,7⟩,⟨0,0,1,4⟩,⟨0,0,2,3⟩,⟨0,0,3,6⟩,⟨0,0,4,2⟩,⟨0,0,5,5⟩,⟨0,0,6,1⟩,⟨0,0,7,4⟩,⟨0,0,8,0⟩,⟨0,0,9,3⟩,⟨0,0,10,1⟩,⟨0,0,11,2⟩]⟩,
⟨1,-3,-1,0,0,[(1,-3,0),(-1,3,0),(-3,-1,10)],-3,-1,10,10,0,0,0,0,12,0,0,0,79940228677561805095319085242834583602072338915986979304554680390862954700643444577281354043122106650917980131191143684991552172516002155892916656232036369848741443341883827721665475439020820451727922859612309783041563139551376524503605443722509028802391968213143889400797123479969458470446815449398491063760066210215712299231809580634461182347264802740400306868539952808047872821498928902739092273888420606751582440128121472450088300709681074955061064645154054548854960576776921120353519532653450916548045812507,903737706687040560918128695707532023081782165383047040252709943207409687396293449836852139797084862218797153,[⟨-3,-1,0,19⟩,⟨-3,-1,1,9⟩,⟨-3,-1,2,10⟩,⟨-3,-1,3,18⟩,⟨-3,-1,4,11⟩,⟨-3,-1,5,17⟩,⟨-3,-1,6,12⟩,⟨-3,-1,7,16⟩,⟨-3,-1,8,12⟩,⟨-3,-1,9,15⟩,⟨-3,-1,10,13⟩,⟨-3,-1,11,14⟩]⟩,
⟨0,0,0,0,0,[(1,2,0),(-1,-2,0),(2,-1,1),(-2,1,-5)],0,0,0,0,0,0,0,0,0,0,0,0,2684002417357391343829698560591494606638841506653370471341732828801769471676127594544885028837153931102253779252241842143897992484391128884698522799014329420843762630926186713953041196842547509402085470636677918692718142233016482739626640801836357566652428,781798516099496309613954207168358985238205545280831586,[⟨2,-1,0,19⟩,⟨2,-1,1,9⟩,⟨2,-1,2,10⟩,⟨2,-1,3,18⟩,⟨2,-1,4,11⟩,⟨2,-1,5,17⟩,⟨2,-1,6,11⟩,⟨2,-1,7,16⟩,⟨2,-1,8,12⟩,⟨2,-1,9,15⟩,⟨2,-1,10,13⟩,⟨2,-1,11,14⟩]⟩,
⟨1,4,-2,0,0,[(1,2,0),(-1,-2,0),(2,-1,10)],2,-1,10,10,0,0,0,0,24,0,0,0,2502252526077918859630349174584614112250368844943766709330097877910034842066271400439937308689491545669495666647737732938713733185184667229245788820305012377410864815557765299634208674420333668924261838870480785212158360410696678545083378210900645010711299136752640826191980969960422022327610341532600227787889858455392893994665827033283723145012012074725470189728387650629640309822946830662929337689975691263425868271852266766834343044852210627309494352486408761560632866965651031222293167191344667697063553404562211813409941373565108346345035758460340969938133508088249076465343748732784253828086880922594801554929761626659101557744746019881917965779844610693884189885400914547227059807138538424022988646096636341197314062934469601002185704686974243061126245818735917810374952821253383162273245847976125872460864440684837265878470014578120259833731267500954918214054248160415917659947201383588837041525531884202178328155075295133941975561227919066597342779995934497482024794599090508508372369293757063572505383754504072086083387788,2813795685647461788191266285143347175017369279784657460037973744190521637790633495326813583075772052442226774334795862217138548158228741570942266551602802083117867412644614108099543445387744744829015897842006891790435,[⟨4,-2,0,31⟩,⟨4,-2,1,21⟩,⟨4,-2,2,22⟩,⟨4,-2,3,30⟩,⟨4,-2,4,23⟩,⟨4,-2,5,29⟩,⟨4,-2,6,23⟩,⟨4,-2,7,28⟩,⟨4,-2,8,24⟩,⟨4,-2,9,27⟩,⟨4,-2,10,25⟩,⟨4,-2,11,26⟩,⟨6,-3,0,43⟩,⟨6,-3,1,33⟩,⟨6,-3,2,34⟩,⟨6,-3,3,42⟩,⟨6,-3,4,35⟩,⟨6,-3,5,41⟩,⟨6,-3,6,35⟩,⟨6,-3,7,40⟩,⟨6,-3,8,36⟩,⟨6,-3,9,39⟩,⟨6,-3,10,37⟩,⟨6,-3,11,38⟩]⟩,
⟨0,0,0,0,0,[(0,1,0),(0,-1,0),(1,0,1),(-1,0,-3)],0,0,0,0,0,0,0,0,0,0,0,0,39620220173221641187695337862058000197111204938588137023384203360337127998603225593756855145612723867573940397579696751218847404293111675602142732688010810165001307712925514044046953760227431786780955196436066719086856856732763589532287748970303519434012320629947915842244299436345805653402272068992764122756414690906465843609889164983388144824045412784818079672270536932957729658211688976080041844646288001208127049626395856100381738230937528859981332740332346189035405945542619717879132773137798866622786389628246133233108143181085163332408284893631980011030502504324572051985435485422316013868028840392068110461454021309334477483478862298976968018476925991993643707430884263894917365845821157273505927644327253925124430056664785930486899213607366882532772144394017839792128,1877388311225329881805879243170406285492859105695064438280002162801982368618380065854477517754333175595658201258605059786350662741808339731878329035973543956971620,[⟨1,0,0,7⟩,⟨1,0,1,4⟩,⟨1,0,2,3⟩,⟨1,0,3,6⟩,⟨1,0,4,2⟩,⟨1,0,5,5⟩,⟨1,0,6,1⟩,⟨1,0,7,4⟩,⟨1,0,8,1⟩,⟨1,0,9,3⟩,⟨1,0,10,2⟩,⟨1,0,11,2⟩,⟨2,0,0,7⟩,⟨2,0,1,5⟩,⟨2,0,2,4⟩,⟨2,0,3,6⟩,⟨2,0,4,3⟩,⟨2,0,5,5⟩,⟨2,0,6,2⟩,⟨2,0,7,5⟩,⟨2,0,8,2⟩,⟨2,0,9,4⟩,⟨2,0,10,3⟩,⟨2,0,11,3⟩,⟨3,0,0,8⟩,⟨3,0,1,6⟩,⟨3,0,2,5⟩,⟨3,0,3,7⟩,⟨3,0,4,4⟩,⟨3,0,5,6⟩,⟨3,0,6,3⟩,⟨3,0,7,6⟩,⟨3,0,8,3⟩,⟨3,0,9,5⟩,⟨3,0,10,4⟩,⟨3,0,11,4⟩]⟩,
⟨1,3,0,0,0,[(0,1,0),(0,-1,0),(1,0,4)],1,0,4,3,0,0,0,0,3,0,0,0,17996662160227833565339388906559650005804341533230169685685725256954564823954915247799857269214901224586618084814299621027897684975227604964847170676589398628290645008697985949540257150791330917764089660857305577593087249464895146692030005616092757457609694399085832513150856594620127622765918744406161438291143449414234991371983700887955134965160161841636329287677998007312572387889469917155290133377975919537357561650468410435010865439451179227676656742580221438219191098980806306954086692838270561058636893786920244008185085582699566305794091819935986386648962712542355168297754936275703371329251627067312023423805123978385495750453929984289123873980481802646276113042910706539151413057065248137258071572384191644461394438981139944760163080663932998465799097132525009996526326987673297784715171543659184208960913132229677233112189875787159471096557762757179710497973998799397765938316900034449485980472516096058925961842142652240600333994825219565416231117480643697684828007712102113976272064312243303371458248762787348424381888213586458059644269305732335048403822585526388309230188200618819169290640495315915663502855242806531660240833250170215257938247471812922275788458729992066351164484012952861761921247623865986836212994205807532671127762140138337998609669771838402817252954495398781875568558688115220289955240341440463223206398854246716227899071735379984339813463155540287520589200878361076696937099946140255993791836080101548447618017556055112764567803118575659542910854898694977510798429302140682493713933775480337016462940354196923357352708,6757358006955155556786150777538522199596096806717382021060085302383851603294127308768841013516093163580620874950915164562657270120229252983620526129796934889192398757497493955967290188949357570365409644943001163641661048481319662259687595029186221616637518501979633498458706787622248225828526795032831167068171280551172543236,[⟨4,0,0,9⟩,⟨4,0,1,7⟩,⟨4,0,2,6⟩,⟨4,0,3,8⟩,⟨4,0,4,5⟩,⟨4,0,5,7⟩,⟨4,0,6,4⟩,⟨4,0,7,7⟩,⟨4,0,8,4⟩,⟨4,0,9,6⟩,⟨4,0,10,5⟩,⟨4,0,11,5⟩,⟨5,0,0,10⟩,⟨5,0,1,8⟩,⟨5,0,2,7⟩,⟨5,0,3,9⟩,⟨5,0,4,6⟩,⟨5,0,5,8⟩,⟨5,0,6,5⟩,⟨5,0,7,8⟩,⟨5,0,8,5⟩,⟨5,0,9,7⟩,⟨5,0,10,6⟩,⟨5,0,11,6⟩,⟨6,0,0,11⟩,⟨6,0,1,9⟩,⟨6,0,2,8⟩,⟨6,0,3,10⟩,⟨6,0,4,7⟩,⟨6,0,5,9⟩,⟨6,0,6,6⟩,⟨6,0,7,9⟩,⟨6,0,8,6⟩,⟨6,0,9,8⟩,⟨6,0,10,7⟩,⟨6,0,11,7⟩]⟩,
⟨1,3,1,0,0,[(-1,3,0),(1,-3,0),(3,1,10)],3,1,10,10,0,0,0,0,12,0,0,0,81481775404831978515860584306462320229174758924172214424434941714301874069795271497468810722920638908441996303097324966374703376174188466635116724353210157037411254739272411057737938913182818375731228902745265762403623521468534165204783715209070307199588365121227479237473038299592632776267134960465242382685628348448816830779987774045686511472866875533780136880600038409912731403839338192512931722822919615562305535813704148741640300254755383251275902652062976372816409992948906061250789364150318257155773383444,1195379289459639781184354870373209923594242475413197978876267502324707974605882948220448704150026075119424276,[⟨3,1,0,6⟩,⟨3,1,1,16⟩,⟨3,1,2,15⟩,⟨3,1,3,7⟩,⟨3,1,4,14⟩,⟨3,1,5,8⟩,⟨3,1,6,13⟩,⟨3,1,7,9⟩,⟨3,1,8,12⟩,⟨3,1,9,9⟩,⟨3,1,10,11⟩,⟨3,1,11,10⟩]⟩,
⟨0,0,0,0,0,[(-1,-2,0),(1,2,0),(-2,1,1),(2,-1,-5)],0,0,0,0,0,0,0,0,0,0,0,0,2720679905805631915848104801494018606102232653241455734885055020137802066003603676039340981896961154341777647480776270736152040060784304605936166242280941636361998058934569797729475474721623550212630627017079819267792135796704108839159264279634470439563287,780050722128477220791179783547545098421964127342919699,[⟨-2,1,0,7⟩,⟨-2,1,1,16⟩,⟨-2,1,2,15⟩,⟨-2,1,3,8⟩,⟨-2,1,4,14⟩,⟨-2,1,5,9⟩,⟨-2,1,6,13⟩,⟨-2,1,7,9⟩,⟨-2,1,8,12⟩,⟨-2,1,9,10⟩,⟨-2,1,10,11⟩,⟨-2,1,11,11⟩]⟩,
⟨1,-2,1,0,0,[(-1,-2,0),(1,2,0),(-2,1,10)],-2,1,10,5,0,0,0,0,12,0,0,0,82142428298914941816825395946624173348298794823797859886503897880983106334992304254438974405591488967888966355156143499514141466553355161053073525167944282935312331239336940516671207426285334270892042187341137369144340932719706095831898664924191396318871444386275777570373306017962362221581766056619334401838562294231722591460971138418161374276061708929886607717755595909214194054977055506599388297431136046756099698925344067550382922246234130998454161051669129115099706747344401162505639391620802390388562296856,1195522637225227200098118647406474268797317647622615135093013899140183205940405319994402588171007620958289941,[⟨-4,2,0,19⟩,⟨-4,2,1,28⟩,⟨-4,2,2,27⟩,⟨-4,2,3,20⟩,⟨-4,2,4,26⟩,⟨-4,2,5,21⟩,⟨-4,2,6,25⟩,⟨-4,2,7,21⟩,⟨-4,2,8,24⟩,⟨-4,2,9,22⟩,⟨-4,2,10,23⟩,⟨-4,2,11,23⟩]⟩,
⟨0,0,0,0,0,[(0,-1,0),(0,1,0),(-1,0,1),(1,0,-3)],0,0,0,0,0,0,0,0,0,0,0,0,39065731343451701187187705716375120871078563701489823825330985678909590013005528403449839107983969350337336930042625236220330708788935076532328590523650575789559883157582862864655203285739746306108542586809118727390979438178823460516728407020222841978826129012094831340664693455634886744599896432657589042287254756992710740548975289161563724859628871096655594426439305843748321734954994402218601188729926991449131581978775753774350983483277576617737050029241485798452638527138201785971647377709536820786050598482961521218134745286558024805299778525587929046890754734914736841537151207350739659760913199128504751838884690537583356912662535898092844264056820951682189384805352030681583903746832649837893469950931842643255234248282951051604509388058235231806301066831601308570378,1470223448708725212765636978855769894147516742247657661205926639496392529856589046136136517225863551382911454631809292257743080480204585474928240408142740968472969,[⟨-3,0,0,9⟩,⟨-3,0,1,6⟩,⟨-3,0,2,5⟩,⟨-3,0,3,8⟩,⟨-3,0,4,4⟩,⟨-3,0,5,7⟩,⟨-3,0,6,4⟩,⟨-3,0,7,6⟩,⟨-3,0,8,3⟩,⟨-3,0,9,6⟩,⟨-3,0,10,4⟩,⟨-3,0,11,5⟩,⟨-2,0,0,8⟩,⟨-2,0,1,5⟩,⟨-2,0,2,4⟩,⟨-2,0,3,7⟩,⟨-2,0,4,3⟩,⟨-2,0,5,6⟩,⟨-2,0,6,3⟩,⟨-2,0,7,5⟩,⟨-2,0,8,2⟩,⟨-2,0,9,5⟩,⟨-2,0,10,3⟩,⟨-2,0,11,4⟩,⟨-1,0,0,7⟩,⟨-1,0,1,4⟩,⟨-1,0,2,3⟩,⟨-1,0,3,6⟩,⟨-1,0,4,2⟩,⟨-1,0,5,5⟩,⟨-1,0,6,2⟩,⟨-1,0,7,4⟩,⟨-1,0,8,1⟩,⟨-1,0,9,4⟩,⟨-1,0,10,2⟩,⟨-1,0,11,3⟩]⟩,
⟨1,-3,0,0,0,[(0,-1,0),(0,1,0),(-1,0,4)],-1,0,4,3,0,0,0,0,3,0,0,0,18248703931624745215024962178225021058331406442470409455292984130015934087139902343191436047170199209831836788424580291876121015049140886269883910824553371531443162857950370138466904017176459732134182084062399241592360293189813554108121813672086584524522659081198351700145838338415043516193093605643696015066829909528348957589505945063948179489443481262453916554633110969997154237771231757773550441514467996853099580376490262063071624800543505818001528123795302164102125278974764965035572666383305677127361190455174544645377089725623678173755600616232596091555870362586692182201462612586046108415503352527153621436844522609013067111354002438934425760339870461909860708892927706033265880735740914628294039380948940042903203934298731827382955326612056192671959944024443642500220919500596954842615894241251319459678507341004559522413091174399125105044694211881385631509800653743002745052229906722912522195998686625076284779335847250013604814669872554641607653596363747046712248102746931709847409265720802587200836088995174632709293711346304155307776817093035558303890517401178119275071505258897266980295436909749881738897550293796554915377631073366472132317872560667647932304037163076010214658169825721855395065977097970059388443094546417513356515802493125736352903186366092470809105754150512945194649380584973825819053079997047787331837064162257073551657980536747681413372529868769779100663723188772880520973497567818366718918376214665783659920290709681411272615521601300532502538101994703153293401091037109090847416756599649954764690445790830740049535754,5291873533311830353293017098056638086354148336013846034743918876411923693818400196039475787059722922267639671908753998154877511067613025631382789813589079409649083868089471350917211689695113321839643490429730832272362666040727867370593921833429244315184617896671536566228314388668081659667232861900272644374653643702516646282,[⟨-6,0,0,12⟩,⟨-6,0,1,9⟩,⟨-6,0,2,8⟩,⟨-6,0,3,11⟩,⟨-6,0,4,7⟩,⟨-6,0,5,10⟩,⟨-6,0,6,7⟩,⟨-6,0,7,9⟩,⟨-6,0,8,6⟩,⟨-6,0,9,9⟩,⟨-6,0,10,7⟩,⟨-6,0,11,8⟩,⟨-5,0,0,11⟩,⟨-5,0,1,8⟩,⟨-5,0,2,7⟩,⟨-5,0,3,10⟩,⟨-5,0,4,6⟩,⟨-5,0,5,9⟩,⟨-5,0,6,6⟩,⟨-5,0,7,8⟩,⟨-5,0,8,5⟩,⟨-5,0,9,8⟩,⟨-5,0,10,6⟩,⟨-5,0,11,7⟩,⟨-4,0,0,10⟩,⟨-4,0,1,7⟩,⟨-4,0,2,6⟩,⟨-4,0,3,9⟩,⟨-4,0,4,5⟩,⟨-4,0,5,8⟩,⟨-4,0,6,5⟩,⟨-4,0,7,7⟩,⟨-4,0,8,4⟩,⟨-4,0,9,7⟩,⟨-4,0,10,5⟩,⟨-4,0,11,6⟩]⟩,
⟨1,-3,-1,0,0,[(-2,-4,3),(1,-3,1),(-1,3,-1)],-2,-4,3,10,0,0,0,0,12,0,0,0,249510368362251828376181746638408233727111210076886447952808434331785538112338362830349240194727446604889072254902013519573084893644077957957454716234344951947342047259356374950128043847800694460319223645898788699792519884646929793823275002417251575000944912901048440831655782924851433228233702868636510558821581606576439341631935594482414132945629468146380031693338517195080621690609209443873459479221527633266539383855139604865903906662168989029015219180913146576902377718939657285421945152479324745932835131393,1197314488513405941940862721074968301957209641594802748159694714537191007570361545683341603490396302363426923,[⟨-2,-1,0,19⟩,⟨-2,-1,1,8⟩,⟨-2,-1,2,9⟩,⟨-2,-1,3,18⟩,⟨-2,-1,4,10⟩,⟨-2,-1,5,17⟩,⟨-2,-1,6,11⟩,⟨-2,-1,7,16⟩,⟨-2,-1,8,12⟩,⟨-2,-1,9,15⟩,⟨-2,-1,10,13⟩,⟨-2,-1,11,14⟩]⟩,
⟨1,4,-2,0,0,[(1,-3,2),(-2,-4,1),(2,4,-2)],1,-3,2,10,0,0,0,0,24,0,0,0,1182823157099076770558803519951031106412861660656250163837919455528358716080048272791601754439983164003610857667976795812215371153679322373627421691366311024229784696659045887125019876256719767245970364157889372543258226440633692253972036184152654875012799874053795600344814474681079474119765466105151292494007950059053862886108793702446240338007481151729725247480209750694269846508139936572014813425908859470018515864953593431557147862463619807462689939820134999880564378181952703785781665115786627243252201301176712231336250528608465589302708106099381607554047330097330730728687015380348864303319397846477761065900560932724809167767322766517544009526855920878192798101666672373685436272172745500809965888116359626106634830009354052730659419025483601920498942070646218007574398320962220597349869315866449474084816224391884861457680697626400290745473019953801942567130666724344417354034024631280958525467871027755036684688190901241834316616310665144894209812829780237123186040320181431920622045490152540908115580922589954944943052685,3395710717717279172624088926647776886927425549519432507448805109089416095929820518938907082065565188419048537106051406503674047127865259596539815479706139538037234875087920623167412946426724065668447004334027038916716,[⟨1,-1,0,19⟩,⟨1,-1,1,8⟩,⟨1,-1,2,9⟩,⟨1,-1,3,18⟩,⟨1,-1,4,10⟩,⟨1,-1,5,17⟩,⟨1,-1,6,11⟩,⟨1,-1,7,16⟩,⟨1,-1,8,12⟩,⟨1,-1,9,15⟩,⟨1,-1,10,13⟩,⟨1,-1,11,14⟩,⟨3,-2,0,31⟩,⟨3,-2,1,20⟩,⟨3,-2,2,21⟩,⟨3,-2,3,30⟩,⟨3,-2,4,22⟩,⟨3,-2,5,29⟩,⟨3,-2,6,23⟩,⟨3,-2,7,28⟩,⟨3,-2,8,24⟩,⟨3,-2,9,27⟩,⟨3,-2,10,25⟩,⟨3,-2,11,26⟩]⟩,
⟨2,-3,-1,4,-2,[(-2,-4,3),(1,-3,2)],-2,-4,3,10,1,-3,2,10,12,24,2,1,519862261180262616801920298213713193263080019668588776523135701851463248196653522834403076619896170260086721453843587053002170112188714414386019353365420950128790123497783204068759785186181913437242749779457339443671824988233496694755683261880086474712903970953376648578466454283625558957318197187365212575139316322621823152409839086565263445517402854265594767489232637936772139561744457314441219591713925542998808576125561643576926037398432939333810766872336241382906106354306967577553304185598597039444143094235012138393933761066774469234438232853184770791933260837035620281073387501538888142974545215520710106169405992154942850243016373140499325024200903004867590781855617695644716229150150043373174798344558127565520372530676752475436024957493312896778197913452693207004413574703780206017869140731248632008351753135811699544256604833247395820035735329812735758153381771276494456397445740094756645064829505191866292474904594387378787860935503707664833731971886291526997168262065604117074878141228603481904925001045139684687174261410467209794346828499747602919674904391531162339852033482907922798242587544291428524196542601705066449764003803426222263946562743059314243455906687911957995181914044655561664469370532857691997483047542580466452719508956799277486808712555489202461217631854964058095844672704225198017536626914192151877822634124614564466212109693627813207494122042968965824522711072940098308620590260088922636384997323348609445288980475440772625936357128178714898077896581722289003772619150983378580555754022669630342067446643988515270882817054748030971669850688046173467154973613335448233941262760393035987122314966757770683329998581998079944469640517945153729226563618327580930081484068996199716498152877441402263187443453060494916683129538278282425139673610818455140104991177132487080870081565064204093915857440474690683576650916675382449424555386821070899333034672956238874765628753403336350672733335045303493652447521933243663473652566473233898324909599509525476909692330136991368831922711975024225355474658454987739927272459211290820001321213893424600139168627558578338454891552044320269287401552310100757402909928933496218037917339416533322801192087424314804362519414261681951037498629535415407484226404261923203639124593770370856692111842321934725594258757570158841173348659806234407311527535530265748906754683850507557602230767851645661824848860154810703324645622519189609226227678704690195886121216241282677701888907508463507819224180518524314249908917799572493732802007403355483125957424226297733993968258855031044275624692218259008578651285691138276500668037044311716477857119764620700705714783494204200554771275102305629108851215936348354556027687434760507618578185631671786463909036346165559787146402764454082988743392993590335137163517534297912151743332567196602570377094842012036436748640250050310952176680627252423895024394102235937432490151452238835049731146325341955059229318665397514109506479064453387247545735503185213829252550002151621267394258470183728873716206253276218362474986137595181055706693061278788270913935186931867117247453819804729503054155014992041055186043436702377118690590559471327121439637550771534468282772227457472001380951120649814892207798714750045091142149038567627668732587907422287514304290559575092495528709243452876379959823964345139560764245341550791116585778863758468306130742279988433571361446886899018124832650529551569993212099945769943030658744347736812445332999187735340923149509783126254267834900710601468901018755305495523202683971045296439230603549238530871962936596594192263341674335054436044169903465082145877137283869609438597230998056662588456932990304974326706575683136319745613119164852292552160238660842550508195287344986973749263222830811233180214705594660976591335622015104490554843640609050255537739571000015243075717042060237083855995562811570848989886076869536269869193372189923477333985001646421800737631375507539209124046955093469527825158369011399463495916978877847786093430903505589838420103718759798912307810661413476238714128008652382037670350297429799760100059948668750337802602161207149664608883055160665568856292747415404986960190333800766403426896035786082321747428454500685735511672516273322517550416981720366440628527367382315972670690886258785788654187623680144588386039221292706788851274530865598448390550424397218835030287783463592326513730459352944963381767383603559137740285929694351938900802312419683034388763734679917009745918910942988031814483763661468552642855248669517180865053440580443083288034545334450844207205082952711692286509438304938785512000367059791786562072210294572197280933371538244075525435989248798715992926648326974985093959430112867859263363462563649533708501517161730585548848365479687366422910166296282227514356048718224432841776822436164200676259429850773357077129642328894907493901155550956643671870110438970645577045955079813608911928951126977814173350572532252536522491673843975768886978045340050936855402706715292752564087224135010026319477855621330740455973942579570709292827482359442530658226023012867670808613590700296512822195602779780806619694278544453574366536916651770828017715412873504359711865461161903436018244124326782599984202694441774698206963592687872318081563365449447034905324210239841479696884712999893698336093316065468233510796384667049162417208691458156754908283406485276307984982639803731012978348643400858113129542784662440417032927859926005482037152734800896673008832671790785473997501215904664185788500022926354818199109681212410204581671761966053825316895340024883793669139901803556971589057310871992212733072186214627515089946158780611705905927281932599706323102033164234691309005985334517891857014028739026193182563376570730254952041153178458210912108338693251009515132374169456205129809361160251467672626844582751122560486172862787563427138010902822650133973972742716907697783499817880167528867108996755794708057476752675376864299889799134829273235258346314574667499951941241431028740421757075513511505101749805369725546292562470411063662203315036423988139608079904818925695652928524556698376985195974229352221496025968988078968578075495893797515182294194307583066930728496133953087461313235660340560738186807383992407327961847579116458316380890336302752338325300513273879160818304104552702467815849056510653731855287950113973936725555861612023656423075935346860863298686145304504983988276127685873251406002554223974759436428876333921172348267231770801731660617557297231759776484942396686974683010577967189382461849075794912018550674552425160436245471226936902696193394150389965473077578595848719553478351417141931059566025548849690418192889849368317462853122225857395934622232614022407950857578197214881081123029182257960958220038194028855482126699344351897434311688128689611196963596186153937420403645422664184807979420309390544766541385310356986028573311734649466825321502663626422193450996433424496587932753656582634186480290925240013343992946892868642893223470219968604337327053413837230754376301127617284101197832805832549702928644052133047056140923763797870060299014557924139138626108521437814868599096980317005047264134234786474828981077892276308030910956815993244766920475229327650306120718770168253518136185786846458661556646958212757347336563998666418798945852705599231446806465345894438488758270626876910040063147838371274715183992761900917562080079832668080098940976073239529824599033435945082159624974896895495583425951070312569639890112894021151415379932998190354881996941290781509135555563998768960507746502030529952531664514906695304182745842620893372155245377705605594413976923640540339229773383413086531603719754978008579313352912175332941197944531534379671713741304644050720432427896360854008499713702787402379715279249102194366520930107471621229880924747277169570421295674575933275696596672882090635532613163746394262622364071504723877993284354171450551188409016923508540802185942458101628836447515800494787323918603683705910987293214946578328914862610255872823817835693664855346089354820167900418286070766689770377742300091073545480115420458704892309047187003034640711084476344916041927575600640715937691823241088783791426904351051731760648828714266344192541672521874410105443016541492543061606506839494687274345724506195605256784345385746721251914261877207359942949961961185143867295448978485083066901111986508741613020055210593128332399369842409729325116694024148492957959000236769926178513470071826389692913866724050573432762967298134181730813783274461394905334779277059679786199338919216876595989396551674424754844752117792749218897369978971546665942655970183943197126261265944687816211142320783692220438612734532931839214771245879927347460868547238086519836818027668152358132478107480338518450230793259932912166495886448844701019240275218373441373533650494379447948387215151705607125045057428080875288374848625099612485412454570022291575868319624009006228072984418993469356408037210916232149392208678567515116389276115241297706438395079989019543997316883896093105993649106499899655730588508909827253971939141350997378063958539224511960118800736301951275541557241753152975296355284381182450334294985883152590158517446551719645793776965947781321284486069510260432578633942743169450350665142795210726479062340277415170982668397391228124150336251084064244347957010385270920257786179038081099735760627619174503752208446871493345898760849357353775469084281456917375427916594750988324596896357985744594765694832940741912058491973240462708460755382783094467600998750634874670974354026736116139625145005092252420164827717902028885446751167610042384463282781854009679109148828518801672003958241715656478480831935720343112623126864801816160005627611054753944324928261994206567054470121366948488358665107051688927441286373548089247885752754931717017913394261394130987419139692189682547941636184195583516125696977209845756405986474086439097487476337890987218527690236059435986084705547011380455197381322593573583934452039693200299680816381380945881284877768026610035118453648050805292254512673200068131992412469197747312472503807365607371572351232771792619195383805494652068613596028862412761813248662198670201196806764667251596431383925118175461263931465875511355784510476061961725847114468543479700535224311591354293166351193233286980034404922257160639736272034593517561241509104602429592344533322485224702276050629655643662449583231748039808608050729312136867753456854350603122091308388078640138375302611580887816077,15432836195504322792991467333642501531646337421796608260396636080419477108274505734368526213363161576489858793190530450570815130911855803044229914204687329829548158546731048739511168050231166465841090438413287831757236643018279553636679024858500149991343416969849676074100704126758434234678947423643572330274150209374253036533676499096539746487972787559197934704609980580204009871831936759665686004348208230628532434964405094249405456455199291687915656387912787431616667307414618737488747809117650396173978447557367722187934496518236791879469808283557375025302046357579024412810742122629757178932774609758168528810141707896111030738117927835060270509957284455800273380653722810834461516832022463314778520978895604680353156449860750041652857120387040965454126109456471995664219216486802519404819841575918773830464616575579181527258957617271650328746973505462407059974708088703563408170700576953592465386094518061132203741391415194522409768111696235206378311794890407156455087818646877944874058055133515227988519024689185029414265504693450331058069100167854813978048874298782616241527450259220982835133666388308442784573636348971228255867711057579194593014796898346768710123341268481273054377514789591062767668584598029911664727646107100793451462463030995041570503008423485406346569471901747933864633618785415195810711360069644202469707512624889071845990869127246848170103385547330295322637759577419614293234968873821933618657435008201447761952146002107706107987956787817412285163812630735984020700722888610032880531238219758722313294668634095005336499825729045480987341438127460017810235298592962808002733641664616621966772516627538893536971025855868260198809616744785093254237241231170883296971978846382618962047318142371413396039128719611421863320600418351787457730133634074775503231693028278279514382899182103412475572134446685265889056297582793463293404137764122795307032745784259669755650310025759947170494163484381533202709488436502114413462624598114104916076311346922966022977466376866494622585048320221648849948298381151709259975696406183493795489072925206915987726308942077120830358729621557543921606892442675529797846996683627213721797726458846774721915551853,[⟨-2,-2,0,31⟩,⟨-2,-2,1,20⟩,⟨-2,-2,2,21⟩,⟨-2,-2,3,30⟩,⟨-2,-2,4,22⟩,⟨-2,-2,5,29⟩,⟨-2,-2,6,23⟩,⟨-2,-2,7,28⟩,⟨-2,-2,8,24⟩,⟨-2,-2,9,27⟩,⟨-2,-2,10,25⟩,⟨-2,-2,11,26⟩,⟨-1,-2,0,31⟩,⟨-1,-2,1,20⟩,⟨-1,-2,2,21⟩,⟨-1,-2,3,30⟩,⟨-1,-2,4,22⟩,⟨-1,-2,5,29⟩,⟨-1,-2,6,23⟩,⟨-1,-2,7,28⟩,⟨-1,-2,8,24⟩,⟨-1,-2,9,27⟩,⟨-1,-2,10,25⟩,⟨-1,-2,11,26⟩,⟨-1,-1,0,19⟩,⟨-1,-1,1,8⟩,⟨-1,-1,2,9⟩,⟨-1,-1,3,18⟩,⟨-1,-1,4,10⟩,⟨-1,-1,5,17⟩,⟨-1,-1,6,11⟩,⟨-1,-1,7,16⟩,⟨-1,-1,8,12⟩,⟨-1,-1,9,15⟩,⟨-1,-1,10,13⟩,⟨-1,-1,11,14⟩,⟨0,-3,0,43⟩,⟨0,-3,1,32⟩,⟨0,-3,2,33⟩,⟨0,-3,3,42⟩,⟨0,-3,4,34⟩,⟨0,-3,5,41⟩,⟨0,-3,6,35⟩,⟨0,-3,7,40⟩,⟨0,-3,8,36⟩,⟨0,-3,9,39⟩,⟨0,-3,10,37⟩,⟨0,-3,11,38⟩,⟨0,-2,0,31⟩,⟨0,-2,1,20⟩,⟨0,-2,2,21⟩,⟨0,-2,3,30⟩,⟨0,-2,4,22⟩,⟨0,-2,5,29⟩,⟨0,-2,6,23⟩,⟨0,-2,7,28⟩,⟨0,-2,8,24⟩,⟨0,-2,9,27⟩,⟨0,-2,10,25⟩,⟨0,-2,11,26⟩,⟨0,-1,0,19⟩,⟨0,-1,1,8⟩,⟨0,-1,2,9⟩,⟨0,-1,3,18⟩,⟨0,-1,4,10⟩,⟨0,-1,5,17⟩,⟨0,-1,6,11⟩,⟨0,-1,7,16⟩,⟨0,-1,8,12⟩,⟨0,-1,9,15⟩,⟨0,-1,10,13⟩,⟨0,-1,11,14⟩,⟨1,-3,0,43⟩,⟨1,-3,1,32⟩,⟨1,-3,2,33⟩,⟨1,-3,3,42⟩,⟨1,-3,4,34⟩,⟨1,-3,5,41⟩,⟨1,-3,6,35⟩,⟨1,-3,7,40⟩,⟨1,-3,8,36⟩,⟨1,-3,9,39⟩,⟨1,-3,10,37⟩,⟨1,-3,11,38⟩,⟨1,-2,0,31⟩,⟨1,-2,1,20⟩,⟨1,-2,2,21⟩,⟨1,-2,3,30⟩,⟨1,-2,4,22⟩,⟨1,-2,5,29⟩,⟨1,-2,6,23⟩,⟨1,-2,7,28⟩,⟨1,-2,8,24⟩,⟨1,-2,9,27⟩,⟨1,-2,10,25⟩,⟨1,-2,11,26⟩,⟨2,-3,0,43⟩,⟨2,-3,1,32⟩,⟨2,-3,2,33⟩,⟨2,-3,3,42⟩,⟨2,-3,4,34⟩,⟨2,-3,5,41⟩,⟨2,-3,6,35⟩,⟨2,-3,7,40⟩,⟨2,-3,8,36⟩,⟨2,-3,9,39⟩,⟨2,-3,10,37⟩,⟨2,-3,11,38⟩,⟨2,-2,0,31⟩,⟨2,-2,1,20⟩,⟨2,-2,2,21⟩,⟨2,-2,3,30⟩,⟨2,-2,4,22⟩,⟨2,-2,5,29⟩,⟨2,-2,6,23⟩,⟨2,-2,7,28⟩,⟨2,-2,8,24⟩,⟨2,-2,9,27⟩,⟨2,-2,10,25⟩,⟨2,-2,11,26⟩]⟩,
⟨0,0,0,0,0,[(0,-3,1),(2,4,1),(0,3,-3),(-2,-4,-2)],0,0,0,0,0,0,0,0,0,0,0,0,2698647642091574833848096646842822200538044379348321070978383035912996113262057482384734388328465360474944811433560962610426904463281852794250986025736831791777199160363694449130309060087443431489062741380062969061172895898000319372829026122342339732111362,781330852703045422818460877070901098061779896826495086,[⟨3,-1,0,19⟩,⟨3,-1,1,10⟩,⟨3,-1,2,11⟩,⟨3,-1,3,18⟩,⟨3,-1,4,12⟩,⟨3,-1,5,17⟩,⟨3,-1,6,12⟩,⟨3,-1,7,16⟩,⟨3,-1,8,13⟩,⟨3,-1,9,15⟩,⟨3,-1,10,14⟩,⟨3,-1,11,14⟩]⟩,
⟨1,4,-2,0,0,[(0,-3,4),(2,4,1),(-2,-4,-2)],0,-3,4,6,0,0,0,0,24,0,0,0,3788363715281901423261253264010141736571277037096983258940269346148149705910056759535310487677592257987192831531590122158027049655671993483746835147994598730829873523152099974501376692743583928024337047196000563249113192139554309811065741685901572244658925550500319075006940026743014160324230162728279832052578910274572267940707617439305961332161168956525974483710547825016077035724410435044987726475150029438510441153874614610045634969710689058523153392370441272399592591742826323037801887063869553954061964155181367852137840091969312805693092940506950056580677906592421991230562485715575323054955428718746396998068686834140327532301012207384691821752773553773844328545685222522451741338218369128076287864973443123911612953789354541275898673965920303199912056118066389299549047241136314415342028104119494379043514741605972590194940507158063696269670655360822683762215324785430805912908222667884394453962048659608425704061563938256663242935875738207693850570926076231055459712740330632728876015618484414306605288358349115812040683523,2876919242787223382317555097550271430521550218118265919925074645229443891879558063566629728874191853171530922490877234987495307041796070202569737863618409147490696384861978376523650902887562036448384703080389458493551,[⟨5,-2,0,31⟩,⟨5,-2,1,22⟩,⟨5,-2,2,23⟩,⟨5,-2,3,30⟩,⟨5,-2,4,24⟩,⟨5,-2,5,29⟩,⟨5,-2,6,24⟩,⟨5,-2,7,28⟩,⟨5,-2,8,25⟩,⟨5,-2,9,27⟩,⟨5,-2,10,26⟩,⟨5,-2,11,26⟩,⟨7,-3,0,43⟩,⟨7,-3,1,34⟩,⟨7,-3,2,35⟩,⟨7,-3,3,42⟩,⟨7,-3,4,36⟩,⟨7,-3,5,41⟩,⟨7,-3,6,36⟩,⟨7,-3,7,40⟩,⟨7,-3,8,37⟩,⟨7,-3,9,39⟩,⟨7,-3,10,38⟩,⟨7,-3,11,38⟩]⟩,
⟨1,3,0,0,0,[(2,4,3),(0,-3,1),(0,3,-3)],2,4,3,6,0,0,0,0,3,0,0,0,18551181126812073235831248910684763503682756790547949419713668112591554966417005382600264083947990118348537570130470157677670618607998638944777342142580579399554560683479568428248706964591025790002990637437612467708295672261492806020355588638128155097380338358530747025275001964542984443064789714250938880058315137532887407864563030743508060059473599086534265802983926411392826646876022621195684868240525961975332827697175370854732694962610145437380069850976923769107779008369597754719002958454611798329375535514992276698692276829297086428669968513844459375156381755898367834719603105507477503195787701921086971095410105544327881163061397798194368616149798266861381705551847960131812429784617750449653175115890472809267073771626665378773773979377054142971381404020977711272126364116604968464070904947202358590235598259677793078493847762979053848864870568450569772147793813034178856871644851668219565758403665549486100782488755941274372341366714324180281685938796759836374965434046951602675845674371862138699194091853381291288843370465314355884127426921509734989617705906677592740360360069819086828716877156748702376011308995054771249881510295182078540856508065773897105390307207796165324954706532416005167044941700107361700601152356874545504809405254051702545463014350568168518624729005874501589854179097470792762796583636691085358980210085820568803055488671088355285829645294739946554339760553732401577435020454813365177880332873833180663014898410630251627883877293226924178449988144837949789805340207147011064872167223990593443752884823716801448837134,6761706625575363286371409019463607519386411638921415126942742365177520837534214995771041356411075708066898572211829806106266671573811904423417144263741669300134060033550291390164705591527859557530362394242465729767390627809501063612956287176923741111765523570748884742225698742275432309354469640056320688816162272554986766448,[⟨4,-1,0,19⟩,⟨4,-1,1,11⟩,⟨4,-1,2,12⟩,⟨4,-1,3,18⟩,⟨4,-1,4,13⟩,⟨4,-1,5,17⟩,⟨4,-1,6,13⟩,⟨4,-1,7,17⟩,⟨4,-1,8,14⟩,⟨4,-1,9,16⟩,⟨4,-1,10,15⟩,⟨4,-1,11,15⟩,⟨5,-1,0,20⟩,⟨5,-1,1,12⟩,⟨5,-1,2,13⟩,⟨5,-1,3,19⟩,⟨5,-1,4,14⟩,⟨5,-1,5,18⟩,⟨5,-1,6,14⟩,⟨5,-1,7,18⟩,⟨5,-1,8,15⟩,⟨5,-1,9,17⟩,⟨5,-1,10,16⟩,⟨5,-1,11,16⟩,⟨6,-1,0,21⟩,⟨6,-1,1,13⟩,⟨6,-1,2,14⟩,⟨6,-1,3,20⟩,⟨6,-1,4,15⟩,⟨6,-1,5,19⟩,⟨6,-1,6,15⟩,⟨6,-1,7,19⟩,⟨6,-1,8,16⟩,⟨6,-1,9,18⟩,⟨6,-1,10,17⟩,⟨6,-1,11,17⟩]⟩,
⟨2,4,-2,3,0,[(0,-3,4),(2,4,3)],0,-3,4,6,2,4,3,6,24,3,1,8,141924330771378761710924502696913484483205267974060106261095033279482477108861310128444598974572214591219403547864247019093238211269019366358315937744822553533787050415312545881100012107866514913235361165414358495425211538169738163797934887909777468893092750272507639770857451627337319278506534783992679872587753842632709719870835978522749590910984291691853687391106279776739274862483171519033844920759227415334590435544088225750756667346379453395095171405629531169939466709434791705213804785452106714977031909657053387443614205299414550013010650364616692972440645632184056005988005438128682729125179956935609403636978208489414605791980111597289989717512509029423828761687227510560009879486304132043951296750291005434292448399443529333291604614417493195965755621552843602817712561670682466033844627757373830070439556677513589765616393408033424575148787899148224253540953387599989361526368684818588041837418871397766182815266954399302027551474777038601567121314817524801580208802576095439792486203994940790316894772777386249655465966987061244400408893069652037282170836017255067252629328883793487372858687250244993371970611349809724100119646882528119481355417050385392202871849185493442038143122202550162339105586321744182185661665151658783269993098379928764069989555720738097459757536210835893018610994178864514343949633027081925636447945847321696665432139177858990212801881687460134566087158915068255347511055291119990118143171093348266035120362558306516644179676707916352774810487016500425739287149619783628193970767609861329884796767133734740495035251086614073355575663229101412631444285935416127636279015764539878431378627893640576516247533902895449053288993343539267608635423979664468328466063633961307698695936854421280259266875436510799766405404476712852381991675468278478651479221123970272369075088699058575914896233486982752867316318134033918467278115041490709872285995359539864164484353703222277558337056713906874449588070008826926573683999997785491331360703532522878071470832411020890737364857283963949122932660984290352460988685768184206026237571849309096173976419356676069236539683719146419257621857409884384206477229197994179662950368112143296617300979808489076797089681023215653729025487076652601471742766822683710891117240895184554788678590729397904316585250617779547773041503881036844623439604634864540247767996982970639007887773584466309224781204123318568809371798271026220992282171500979768300381395855177878562616462074553047420245658455779623436597510297006162537653843643051415676416685639274639519062852694737519319253930951572817831978498010348093804389543513524476392518238068071306447583030619971147902231251651856337874162931173252585299234512003914139008596657647024155083261825579091717993807978637626099861026099735537214226744819895839908937704271352209631732632945264132440708124814827545781484531879209808236277022627156816853284599459057059787846525062676072881966912460540113503262458628429643678456979078335840280907584874647385170046808386877865548520228189416374473137362696934368515658692003936270887558441573122175590568323310611126129220323336991616173030728849081362994449068374459810503564629186062575565470996878944292220239352322741128560725848365131687272158709262695938551399389559377529186071420209030490565285351912768797983825228141221175351123187550655916681615615019111990182332404757203194971593193706362234652917182962971254912934598912991928311440746380070061821216028156828060047629571300747052593851017231574072771284656492391808824313007055651506492293511622183852557612906777781258190492124768880748797320038121197021894337119518417036844333677734916978927417693824237373778315496844543429966003553213648340825165648491194969573669374296653690744025112778774315517794824138162491079205152367192414028590443955270189145272588044634356912595639931973993703028689213782951164571891181306867622442128545584982872780710048044238278150183682432239715761842927093332019438952712809487115600073609938015688361686026735883261827622214929066660226162035790080352894685447525487323635613772643204111565640772709143400150336124115856103971311112432357166865090115588780291769981150578627980227384925957960399245572221176190011415853718639724847442464357358761139147976626558299024410267148440816565634865494123233418548693928413980869220366847785876575544746203597975855026352185863820963153030113044738482516766554915192311485824891623850140000793543544404836571416120380202557502815377531300224232088215152812435093302617624046790438359707108846174988765499358299629312601425354058306863455210031061806079226994524610889070714260030198297436276721758394087681567823911841891004168967436013799436870463159351691637953420950197359671397754619738088123839136456530928557219177403752432739125012274497860611198217098437287850781081515570216860048306139655448568048153666610275017026449895193015930377421746931100476149093851455962723733449387810705427127441313804873050893437404490102863259890865363810859893602873861978718312199892858301547672155548747528167526813880523986969164413376256326774023428250004150338730493936924012325213680744801702515550519336696843960032214572608605991558825196916180570760897936946868494359114879821256418660772524218430491082914327690970236564205678334199153999943726379675781274243434705413958187529883868059678776502441372981085893195521705327810732815913851087267871134179879523795897467003340450365226081846242580130349525631107988562617140868721279233112078539408902899015824998080004767655179821155574592140860512395930801104474589532615925372227579924745965864596457406964725142823805434713578450071568075722263381024409083456302674089616687523109802001064881159104407166403344139467793416272810211604813758497692703965990922015045722740538898402828164052556418594562391283304567155894507440130060237445267394688870458852067293254856886112924483529397511076844476007671599147925655938107917710132561812143602431200854944549591440611970889202730804696603621681686970223096909816349118597888755664700999141581944180208457968179660898190679703734703507272776681816370535461292517040808577034947364501971338508491497892250577633595896937359695465556645068026710918200206692638743433645680908415943167228936164338163604068377247144907851434094607,15688231988995369577980303285271196950826620221410989432429080642870682419164139452524315086640272546925336124762254219163432858179734134712397933817242135378664476862565004691443250983510747725804262822403532866894296799823369920810854430648567632449516563707839530749729195119465280385268600175902445472028867701030886845419668278817242604515600116838376477768435830654059830173975501706293000850423497877694146876310045983921868488951042767810749935014175780997090350404799310611828570781356988958823046145476314177244340511382141236532993479142115181218443118294679841487511019351388905558309931695080238631949806755234059997516748432388508447515143646853216544818579439526636874088639113332424252656551227356017316610693028696390712574957884002598321899914737174077055543933725915270267734555384159789214284963341340716566472198762886856638106607583086930017558140320731018866792121615475326623569107165752954540053209017109187669865303254051853370566347497799457072455892849992269425982675844167326317141663821451196125259632979861906492290459045225230194236831268259171232162163385990283935064017354760948778694531851186654077940127546933018414029391044674646121782121305232503075828627052548929945700389214611958625334699815924647826400447442875977720518408460271446089370103525787238776995953,[⟨6,-2,0,31⟩,⟨6,-2,1,23⟩,⟨6,-2,2,24⟩,⟨6,-2,3,30⟩,⟨6,-2,4,25⟩,⟨6,-2,5,29⟩,⟨6,-2,6,25⟩,⟨6,-2,7,29⟩,⟨6,-2,8,26⟩,⟨6,-2,9,28⟩,⟨6,-2,10,27⟩,⟨6,-2,11,27⟩,⟨7,-2,0,32⟩,⟨7,-2,1,24⟩,⟨7,-2,2,25⟩,⟨7,-2,3,31⟩,⟨7,-2,4,26⟩,⟨7,-2,5,30⟩,⟨7,-2,6,26⟩,⟨7,-2,7,30⟩,⟨7,-2,8,27⟩,⟨7,-2,9,29⟩,⟨7,-2,10,28⟩,⟨7,-2,11,28⟩,⟨8,-3,0,43⟩,⟨8,-3,1,35⟩,⟨8,-3,2,36⟩,⟨8,-3,3,42⟩,⟨8,-3,4,37⟩,⟨8,-3,5,41⟩,⟨8,-3,6,37⟩,⟨8,-3,7,41⟩,⟨8,-3,8,38⟩,⟨8,-3,9,40⟩,⟨8,-3,10,39⟩,⟨8,-3,11,39⟩,⟨8,-2,0,33⟩,⟨8,-2,1,25⟩,⟨8,-2,2,26⟩,⟨8,-2,3,32⟩,⟨8,-2,4,27⟩,⟨8,-2,5,31⟩,⟨8,-2,6,27⟩,⟨8,-2,7,31⟩,⟨8,-2,8,28⟩,⟨8,-2,9,30⟩,⟨8,-2,10,29⟩,⟨8,-2,11,29⟩,⟨9,-3,0,44⟩,⟨9,-3,1,36⟩,⟨9,-3,2,37⟩,⟨9,-3,3,43⟩,⟨9,-3,4,38⟩,⟨9,-3,5,42⟩,⟨9,-3,6,38⟩,⟨9,-3,7,42⟩,⟨9,-3,8,39⟩,⟨9,-3,9,41⟩,⟨9,-3,10,40⟩,⟨9,-3,11,40⟩,⟨10,-3,0,45⟩,⟨10,-3,1,37⟩,⟨10,-3,2,38⟩,⟨10,-3,3,44⟩,⟨10,-3,4,39⟩,⟨10,-3,5,43⟩,⟨10,-3,6,39⟩,⟨10,-3,7,43⟩,⟨10,-3,8,40⟩,⟨10,-3,9,42⟩,⟨10,-3,10,41⟩,⟨10,-3,11,41⟩]⟩,
⟨2,3,0,3,1,[(1,-3,1),(0,3,1)],1,-3,1,3,0,3,1,3,3,12,4,1,3850375367021912652208461673695463900161999805144376291087827695794770699894556655405221532989513355204708649687960807400920749128228075347277967006007485998655253041354121882787882545195861621648849670836908568375487124817226653988767357531437875267944281578296351696897995436675660790672513483136082439738123409865090267157693503971614496974817890136672329712195836265732901027842975211609986924774912998396193782467899327858911794113798151869869287989959819522304359911711775335420973837453909605339292023179842843526290441207077438828854749998580838694813783222104262403996554937132488596069168757995546678844137700615553784076619391175726209121440574065617110441124905217597681897186499144845537440110140937311139088048153562497065413189660561744785774190347038259541480181294205129157057915030649328355895836886281239583275598449349460696684103260437249072218581434063914795898444115054504472436221008486650635034062598321589234779684267724131357326537153149998593908587923881900510652602427796285042278777368141862001398771699891327888150297666893940131835725731794671518416776595547710281158549589879842667053854703548943518760908499507482275938077109550221439660311184250350320905312917525326576031051321878357017159582034951359666200818550873576824285318269047935533261798645559365691314468559890308926389735837651940270934662094768757758103511344341634907455931559001814734838659959582286531741919945755425202643518774834008658542529233191499361965481624646486370412936657319995969389184522872877242375840367740554374574263280414467705806888284546194209343423512648576146764487360294005916876649473316014639778127652467774025579616238415488284057345789697386276367794620065873002247213913572984838134337197749940245207104719576238826439944312007091714366064084013287334741472685199591580441118931039211500563440918180591714751748069115828213345069308813846843728796470911398469148708627288276058955392670365167217909697667595739312218521148570458598577274764837822067463926922908352919094174484468765068610563395308232416536141097585741355218168871988826571762076649201170140385187674559564261566838387437260364709868512942620356229570164705436411322774753982068985505887349388566916702089617422103292749210251418903628460939059298385360864721376441709290107410670742911317678503717777066369435586887227157761148065800022983285392929311315437756607445697200407755261987492335150084127190425236582523563674769925885070564876523310436339440693609312117452778069530742046628599970035341363764199320899235946660792429658050448062835761909735021896167037248716365155889843945463705505989740365698017938619263200889979028556254705796832005087242522029106322096309421451800319370615929936201034575617231752457622113298449265998221897071556230242211120436402503380256274610184518400422289933483968130304978697581718928744866937344648176334340820085819397890773016850209483539025232018492376272882823694997686132556455491314839451051670554092201098146152125234397569017485600853945404750317032371007657740193063728080804021353411336096529952906833385603118645037059166034122283261314930095140014222548998,89402248626081995817081666337668605563287287182286185695662375436349912207897624640699918350836410372653853273264528796339262045435775668832665749825545833225570289408955567552762411707883975311141742367710607999977807442561346328767130883461984182359672031473081636930541170047883809940319947717637023122309813830820022226068467284891867246870067508300626188406116768325179252668714045687395950762836162350124532761262984608074713594135356907648330389367196025700966047333370429274243137697554898131223742705996765490043322867531356376232764512602489790335370988605013965559423394193590089987663454045825033369714981788886351061724830302443745644550,[⟨4,1,0,7⟩,⟨4,1,1,16⟩,⟨4,1,2,15⟩,⟨4,1,3,8⟩,⟨4,1,4,14⟩,⟨4,1,5,9⟩,⟨4,1,6,13⟩,⟨4,1,7,10⟩,⟨4,1,8,13⟩,⟨4,1,9,10⟩,⟨4,1,10,12⟩,⟨4,1,11,11⟩,⟨5,1,0,8⟩,⟨5,1,1,17⟩,⟨5,1,2,16⟩,⟨5,1,3,9⟩,⟨5,1,4,15⟩,⟨5,1,5,10⟩,⟨5,1,6,14⟩,⟨5,1,7,11⟩,⟨5,1,8,14⟩,⟨5,1,9,11⟩,⟨5,1,10,13⟩,⟨5,1,11,12⟩,⟨6,1,0,9⟩,⟨6,1,1,18⟩,⟨6,1,2,17⟩,⟨6,1,3,10⟩,⟨6,1,4,16⟩,⟨6,1,5,11⟩,⟨6,1,6,15⟩,⟨6,1,7,12⟩,⟨6,1,8,15⟩,⟨6,1,9,12⟩,⟨6,1,10,14⟩,⟨6,1,11,13⟩]⟩,
⟨0,0,0,0,0,[(1,2,1),(-1,3,1),(-1,-2,-1),(1,-3,-4)],0,0,0,0,0,0,0,0,0,0,0,0,2727982831547076258302162003485853673960463381462666461344838030860725688036093497522984375404005448254264325653655440926836463260522692711693405006498182928873268107477825673712467112833387145601942132905894715006066344450171494449418887530063317352660999,780617784764284300789814959583570811752580196394958868,[⟨-1,1,0,6⟩,⟨-1,1,1,16⟩,⟨-1,1,2,15⟩,⟨-1,1,3,7⟩,⟨-1,1,4,14⟩,⟨-1,1,5,8⟩,⟨-1,1,6,13⟩,⟨-1,1,7,8⟩,⟨-1,1,8,12⟩,⟨-1,1,9,9⟩,⟨-1,1,10,11⟩,⟨-1,1,11,10⟩]⟩,
⟨1,3,1,0,0,[(1,2,2),(-1,3,1),(1,-3,-4)],1,2,2,5,0,0,0,0,12,0,0,0,283726090770778539469052540136489108240473661806462931233798525984741731446814806424737409364471223506211877204035676746941149183129596978117089108257641075593347028347484884211314996091785647134847136377258305847519026362967119619904461966818365988504876457143404105239915969383131226016800161181438611088560906610048300449599761106220557209835954371379402710238051578004719571914196496418438441594570446259330488153281998501531175782356306170457512369978946348846371596743468772077880980979731209958488490240776836416557961020507124142231933215707873995567419880645956457723243023940791500135690779478452703144511178369067846533240832618363499431818128446223406992722801654452562754768725905064188990642829008602565721170050534691627411215739936945849907095451742823085258660391066605609127672582347560672329125275268808170478782009145182895670648761024375751596764688487960726957619163351000634483148102624933435906653395306021967363540768214629203724203070235843803918748496256121616864541793314570947683962344751378218051767447951022037547949252861337086782297705783031936584290329558106606164037545062888835417908466343668167646981184700081681342891476630217298357250171203676828792267635835115567619068832867587741528815354430991585304084492857232996536063143340448953054972198725276716033749246672529529542590008569064388268216893414002119121737490456630318564094805474078403697315164162748239513047106130705836388699916324699863183363829256865005682180769534132183378872361828741455718877012365738476629916738070866529724728052450143964470047331114077390736109773119751432613165235437672205229930890079038667589625333759156247404570509403068930438923468717732932982140284899789888474840172470186924356171840189318566704496915263510719676742387869085433641561846239497682781775396628965285092473835297535790259919689580066005422089681035249786792380689514758660161665364328658926922786269300228136738525577983551734506782140336290335808983859793591514551590061460639373517916254178371006897999106067370664756330589499619859861754154238343171634185533034043261141011,16567206648200382229852145424842044562686353806264186168151291262055790565242140820068341087888893018853166888247156346754578144043826631613420573198578621025363836383696991012882233991712437705784816819857176004355743537140548967864696331977707805301925415529656191699440990872017776853256221056642289146556774640036917011017442813236235450616654193283559269420342306018672566140237611778108150977274234523640789435272493708179276585,[⟨0,1,0,5⟩,⟨0,1,1,16⟩,⟨0,1,2,15⟩,⟨0,1,3,6⟩,⟨0,1,4,14⟩,⟨0,1,5,7⟩,⟨0,1,6,13⟩,⟨0,1,7,8⟩,⟨0,1,8,12⟩,⟨0,1,9,9⟩,⟨0,1,10,11⟩,⟨0,1,11,10⟩,⟨1,1,0,5⟩,⟨1,1,1,16⟩,⟨1,1,2,15⟩,⟨1,1,3,6⟩,⟨1,1,4,14⟩,⟨1,1,5,7⟩,⟨1,1,6,13⟩,⟨1,1,7,8⟩,⟨1,1,8,12⟩,⟨1,1,9,9⟩,⟨1,1,10,11⟩,⟨1,1,11,10⟩,⟨2,1,0,5⟩,⟨2,1,1,16⟩,⟨2,1,2,15⟩,⟨2,1,3,6⟩,⟨2,1,4,14⟩,⟨2,1,5,7⟩,⟨2,1,6,13⟩,⟨2,1,7,8⟩,⟨2,1,8,12⟩,⟨2,1,9,9⟩,⟨2,1,10,11⟩,⟨2,1,11,10⟩,⟨2,2,0,17⟩,⟨2,2,1,28⟩,⟨2,2,2,27⟩,⟨2,2,3,18⟩,⟨2,2,4,26⟩,⟨2,2,5,19⟩,⟨2,2,6,25⟩,⟨2,2,7,20⟩,⟨2,2,8,24⟩,⟨2,2,9,21⟩,⟨2,2,10,23⟩,⟨2,2,11,22⟩]⟩,
⟨1,-2,1,0,0,[(-1,3,5),(1,2,1),(-1,-2,-1)],-1,3,5,5,0,0,0,0,12,0,0,0,82362649063060653574141244337148894748952115948322790571248685826634501202762437896803555794313267824843811962952640080274066972363903544925218792180288991671884162081449351437212764689003249724690544306431961287688646160076332368345828241049885971045055620268062895735827810196079849251901083442740149506333638747244635182704165323052284470641131863724633483439442172319631470529973549538719048507753648082218017520670797657109204447580757419561214170814072295618032896475228124664938511571097645676425189031944,1196454399745647273126909291761999073766398308167013720776817591528213296081591762148680510474655832686133270,[⟨-3,2,0,18⟩,⟨-3,2,1,28⟩,⟨-3,2,2,27⟩,⟨-3,2,3,19⟩,⟨-3,2,4,26⟩,⟨-3,2,5,20⟩,⟨-3,2,6,25⟩,⟨-3,2,7,20⟩,⟨-3,2,8,24⟩,⟨-3,2,9,21⟩,⟨-3,2,10,23⟩,⟨-3,2,11,22⟩]⟩,
⟨2,3,1,-2,1,[(1,2,2),(-1,3,5)],1,2,2,5,-1,3,5,5,12,12,1,1,832119901921080899712178290066287432756419596578688345984261600291479805601771565495611679860942495572024708587040119704180024765892562830527292872702003939075613381134196646767726360673851173025728222060001848554331504339475618270651323387940228118511127348532536233960864151701393536709710617276617260419223536638553335321172323247873686193316800545156394184197518579931576404624447476702045778753229440325546750397723790864417587953234128670192791907528791968703834748353541442120913565183141250946395607535717503993123089892028882734089384440230799168886094698999422774016644389449946638924699847608543639507066717659178802906434208093416920189666316337645967493513123857773708251770256142120770400344867418220513128652152623624395105335573300821938742538935824733167203305780840493104417252546321127523927864284955272359338322116959161528260761836265405101863271227734284903885796546584381507562080577639289250930560566416012785361665156157628805575334663134068777848649496779104704561301620106618518410469902228419180928781443902151511969889506418890834061422475154375250489946060078501646592282118813125703944466379062318230539864123230522719176951401210385671478769746793885484007479176378691048223689883464538762478366708525447956421551724557376978458913916654053793080601635039076690655241842221995355869146836929104726458058257123443954159074828084375328980499406652289962345442188834156987142657457150737048466064591981064935268178688336670185210399852605547961582222098907932867370973813814252429158223101280296216403218915770345275850844726577814231793465275177357608035078638811548153570380688237309717867531277235140922360446135658725593214280889359296530795677699911448542479424331792039961527206981862580698444288965010817576124623490378317206369394892271042846684388931149952158180942439115556553780133697393261745725628205028994663855052222817098297765646026675391238902266711269515487704866771756292860453270140853607779550222935201062345241183790603609103719586215448972673052397153740069331042390003704720290319772940746012425936702162004294708569146374015512922702843529855438168857165967931423112286500288700727965473227778897719264173498515248235742371901333974013207820003743676598931211210387333377553733114933901778814662140638911355473131664394822293352790909294784496871607850909519424134991103962910618109749649168443909942972524629072919630378321317198885316478960121806720841460381510517383151751284807318598134298652643523922602794181663589537127770720323017569292986420990603356084497531802477348911529939825995508632811492957469916093716162595263834618760310449348364349252384153328136608805654537844157227924735070417718019808523775719220036182193389134364378834765521264962000551270413984208096362843049364592881893508799332380331992531641128949426136998813005996444697858273041708601361697010673042812996985226491777309903866160170003042561805456897590524111731246791048256790727874480915061922042562459957409543268654889100328037950002683138793952427730497125081564826068565819186535818919970964189209432491404266430572234711439140272134665078218118871604475596281510165148650801081003940733957071350751984123022576541844946174629122017903546317139914950303444090689844071142214033543092640505209977975182486726222351026837528555503310360848461129308482638181201390258553476244369064568859825219642051712678969976555027763368969438687162459267547680019159718181641933284984149934191537752948801703819297606061912494300077479417578923821641533683675936996419340463471634044689047828356564093455686354503395873868392457145483778430324553493291228793391658807792272744027641594822306269832094650604449213872564213802244465981186099465018345344967908781567438592769767844404160005629309239401351166438002006015484737387356339777355309792771277885880835663213984712378228313128028576093545920517502235756696477246381000263827484974579530660766157106841865150248912845086432041769108412285743577345910631908899165606203929984771975556638763717244593106592560406768359022819405610532644586192964529422334954997420670121570532369242862375134532920262929058915423394767376864690825450199415565645581059911174072767895786001436199757697699095643038162100118740852364542164144491474205823372140366332583537224883594764647954234839998486260962341141780307975397090700554274273117063976375748947738111124219588544027360844300532310130681505497486207258643190447274210071296059983100366826476135212717170415955746880859585770701201008056733170767428162702009209448766359392619566091817759135233923117749774059128361064436926463428114375936680529521681422978476932859837200636459920914912660420073730457661540670713640693713163308928688211388087987216412063538631880843311432163628806666998085773572111729062675668703069660774171939710266605626218960428136643133268413660607454130469188109413373212335133148681751176936118485219527591998244762079087454771084871672333176038272264535019730863273870225376818863462239199916056456049971216448859233348783538423922047783425573918341949222957999623116879515853134950119278775290242404660929817708439658963686392880653679671735459062569968094099908882757415516647436729924749108596200218498315265389317799698514927637,2840104878580696068687087019479240451534444928440917124102006247234946673390102293186813894214758890670926894906683897766416536262921451467509326819577715424649452091258476256403014073792830845736932646554947087855822957037048385497286031326969275032754032820867914022961403050315114411182509232417313557345756749408438276068187418544515030252958280571790628025566350482431848768851707221154288646271884328853150263562623015795770832954289909585838538464032042531521009308258123436833042518370296967963007982443644551224422253650609063128556848379639159845734784992717117828698094670703849896446799207644699998561558115742691749612997547883825577482154747810603519723671883032957745271535171224212217851461924950114679399552496668318817064723686388453845708938471498446299408023585274919043653177503510264313199385228653375897970332151351837008177646098808505455677613932510815718016121277902106292228036822284356638445966927077572204017576587128188129597545068170659014944808463379976054230498380528496326791239941858359671947205036402021232581470619733957567864324033304313170952247,[⟨-2,2,0,17⟩,⟨-2,2,1,28⟩,⟨-2,2,2,27⟩,⟨-2,2,3,18⟩,⟨-2,2,4,26⟩,⟨-2,2,5,19⟩,⟨-2,2,6,25⟩,⟨-2,2,7,20⟩,⟨-2,2,8,24⟩,⟨-2,2,9,21⟩,⟨-2,2,10,23⟩,⟨-2,2,11,22⟩,⟨-1,2,0,17⟩,⟨-1,2,1,28⟩,⟨-1,2,2,27⟩,⟨-1,2,3,18⟩,⟨-1,2,4,26⟩,⟨-1,2,5,19⟩,⟨-1,2,6,25⟩,⟨-1,2,7,20⟩,⟨-1,2,8,24⟩,⟨-1,2,9,21⟩,⟨-1,2,10,23⟩,⟨-1,2,11,22⟩,⟨0,2,0,17⟩,⟨0,2,1,28⟩,⟨0,2,2,27⟩,⟨0,2,3,18⟩,⟨0,2,4,26⟩,⟨0,2,5,19⟩,⟨0,2,6,25⟩,⟨0,2,7,20⟩,⟨0,2,8,24⟩,⟨0,2,9,21⟩,⟨0,2,10,23⟩,⟨0,2,11,22⟩,⟨0,3,0,29⟩,⟨0,3,1,40⟩,⟨0,3,2,39⟩,⟨0,3,3,30⟩,⟨0,3,4,38⟩,⟨0,3,5,31⟩,⟨0,3,6,37⟩,⟨0,3,7,32⟩,⟨0,3,8,36⟩,⟨0,3,9,33⟩,⟨0,3,10,35⟩,⟨0,3,11,34⟩,⟨1,2,0,17⟩,⟨1,2,1,28⟩,⟨1,2,2,27⟩,⟨1,2,3,18⟩,⟨1,2,4,26⟩,⟨1,2,5,19⟩,⟨1,2,6,25⟩,⟨1,2,7,20⟩,⟨1,2,8,24⟩,⟨1,2,9,21⟩,⟨1,2,10,23⟩,⟨1,2,11,22⟩]⟩,
⟨0,0,0,0,0,[(0,3,1),(-1,-2,1),(0,-3,-3),(1,2,-1)],0,0,0,0,0,0,0,0,0,0,0,0,2634079447293223699071482262018011317304729050049666119446734938710390030991029283507827053661667468824617540413083763664399665302841957775733028750753660736401148510775054322098377846362006001984666080220086887559863003962987712965066462226948725292430105,780798948168599866275192409533452544914635242028630023,[⟨-3,1,0,8⟩,⟨-3,1,1,16⟩,⟨-3,1,2,15⟩,⟨-3,1,3,9⟩,⟨-3,1,4,14⟩,⟨-3,1,5,10⟩,⟨-3,1,6,14⟩,⟨-3,1,7,10⟩,⟨-3,1,8,13⟩,⟨-3,1,9,11⟩,⟨-3,1,10,12⟩,⟨-3,1,11,12⟩]⟩,
⟨1,-2,1,0,0,[(0,3,4),(-1,-2,1),(1,2,-1)],0,3,4,3,0,0,0,0,12,0,0,0,79279565741941264409105149642494686545607111200478966063384198724410447862321071714065807374111422509293877386744994047323135420980397525924052051374548490012844672985978000832623102429728250911206228886202716336780790389813846749510830042608762667608166017623877203063971022911615637802172562301591597419134102738529843857937089332833932301179743949443212989708908334427007681898918760565484307478930785837983138038269448078732798951390750041980342496890025927187151871719721175548742471132186828204242975695642,1196669421526230008947226810256533490699322919610111698866665552015226807085447905509836065599132392025751560,[⟨-5,2,0,20⟩,⟨-5,2,1,28⟩,⟨-5,2,2,27⟩,⟨-5,2,3,21⟩,⟨-5,2,4,26⟩,⟨-5,2,5,22⟩,⟨-5,2,6,26⟩,⟨-5,2,7,22⟩,⟨-5,2,8,25⟩,⟨-5,2,9,23⟩,⟨-5,2,10,24⟩,⟨-5,2,11,24⟩]⟩,
⟨1,-3,0,0,0,[(-1,-2,2),(0,3,1),(0,-3,-3)],-1,-2,2,3,0,0,0,0,3,0,0,0,19004853854461874746975862726367768018020667040181358074016554690020021661654062288401566474882850734860618660504106905133228830243755107556675352305236599681199240411549647489855777987015856612176002667795044623878186448548002560913600515384476227627590754635533520443617315873048920155346514803103755538903581540659419666073009398199534792281284470905905991562775431572754694504913496056610351417707823749112455477326791168618152229182689438053511320512643748661518522787519204313719675678448755862316744644434984705925385626893833239078962365434148817436140892031420050185656226338255243942617959040019273635163165563099197908669264704576666608501396210847204108906194511485730087430701486814172634632730023969213387773994367522367760608726349253942864766539080693450139550535196175585159898735881019991519201261610801958685981148925562308022238280721865077870444431369403007750672509349629517393435692917211313145329218736086476949250859576159095836106879755945493654369950873634984452263533284888657685176615073682135793725348555188633548561268397095472446524871588195676329765043960786504668435115774041255473607461016379589712432390519228908683300602469118499927756569803706953332533657299632790295593277188536276272900896674296213496675177016946173511176989136927106273276919702832620929044265482074595765325217445659873816660756787453893603653990147623616147010904759827383368083638161321167690088384927028159796240023373486917161597795882490346618378008495291597591856877465804129144300307896098237327705106024313804196985082328046991827899161,6904420377198293713235002974727743260225709936577102113806477167009397834227846763147843266332069497069079089776494955739470080818946110645919009228790362948445107318101842516831776666393967030122037766744899566243932822216643255439369211729344709572169491204780071924998169600402499623315631995625217291607216064049275765145,[⟨-6,1,0,11⟩,⟨-6,1,1,19⟩,⟨-6,1,2,18⟩,⟨-6,1,3,12⟩,⟨-6,1,4,17⟩,⟨-6,1,5,13⟩,⟨-6,1,6,17⟩,⟨-6,1,7,13⟩,⟨-6,1,8,16⟩,⟨-6,1,9,14⟩,⟨-6,1,10,15⟩,⟨-6,1,11,15⟩,⟨-5,1,0,10⟩,⟨-5,1,1,18⟩,⟨-5,1,2,17⟩,⟨-5,1,3,11⟩,⟨-5,1,4,16⟩,⟨-5,1,5,12⟩,⟨-5,1,6,16⟩,⟨-5,1,7,12⟩,⟨-5,1,8,15⟩,⟨-5,1,9,13⟩,⟨-5,1,10,14⟩,⟨-5,1,11,14⟩,⟨-4,1,0,9⟩,⟨-4,1,1,17⟩,⟨-4,1,2,16⟩,⟨-4,1,3,10⟩,⟨-4,1,4,15⟩,⟨-4,1,5,11⟩,⟨-4,1,6,15⟩,⟨-4,1,7,11⟩,⟨-4,1,8,14⟩,⟨-4,1,9,12⟩,⟨-4,1,10,13⟩,⟨-4,1,11,13⟩]⟩,
⟨2,-2,1,-3,0,[(0,3,4),(-1,-2,2)],0,3,4,3,-1,-2,2,3,12,3,1,4,3933626725068330768410396168357102414273271472257857493086471516277211605096903043549495188151748517572533550090778302515775584795411868589383317567322210252594488743443186395741501328938716675827208198464885161192660569207632480914676780700839758218518790333907298292763822129637247708212359472246185262442114284911199310750485818710539406507430486253366507509317919702579401907386111492120791487122374594336700209577430718503606712135828535982442932384870714559923054063175996113988245677259177276251295986743272415977384550426428504186158323832601863057995290379066681455984345242543461818455302074744496679930427809888956982005924264368025011495917882189339958426812672044965026221147605846515585893591160719494925733515416599706789536317614437688881387444023202943366115008547364520082680802606233654616155059817603806416591306347409755275217119329655192791292641486129594616369894647576739552953217888973530905764426600457236922149998176526394057385334734498612279989463776022134936665264480014427052903420090932102550560513030595829701557638403972714522660810078562469597393311319559281541158085336480691668915156507136861727061415050538429209605296913230214577880543280189849662864384298753310606512947522158594543696898795741297926577407076327371016678489824426944020334471072229472455576050003403165412360184027432602552475379362321794040084456648420711257530825023646218811561294424127632502803639080814001724009254752883303351378897785584974160186729437866049891600943577017619315796679889448749618728818760514951961537409342534112828236690901968928953299989888291173734837403556170864116248936692328599485451647986985705854507629045789987364010750484574013967696390684403331806790541528697633688732534183023511448115618508651335705461405358598794011275837868133635054687656661348449356475263169754983122811255317388510819704866827954007230050742800107761512203602413589499768910815077813560674757064640702433528659563084352292159505345509571205392972134342901444858700461629472290380881536632966956240751549396726295031427212926142096254094425323202425164556721635197031657965558224094632311044146072043401287100666952216815364575498798088918297919516867548849646730367473425063509426435817063991374713386554212195942123613583349585752107920622308221542653303529701467406906034201900864613490713326708776797978337967615462241066004449447805298440386781643717098934340779282622736405323497319725076060976346451478272853204034231090888163898803440592602792506006058181707288856165558758799363609660358764210184975159351361624164312885770426847597581154572083726495381720827408324490382127654664323641598258979649418890025909467104872480610438437593032890765513456409489308701048294436098702253125831531519729905243730492542578887447394020120282993883152031430257534029666594876719185632685459016539048267905002214193414526784622024824526911510095254707076675159069018166191312835886831623282157144574957341980259483613521514534467352783572983677642326234987570848049510794984803918625103656005731806921864424040142502378856935283084071010989326153618644121648800931197805102570009013285840593690,89443216548467644552300060989130225957918276584708618203444094788345038608600185524818269963501970652908423911035242709275392456581214620751119237729777547947282336028222501977060322882130329482742174563224901083511311550285861366183888615721231822420014655764481265753865690689962258392295231929307514184866343294230864930067549233910424915359389242980482382505608146253705617037972103422944405288320771789291559257225655638951662747373418964841671204561967051914879354857963805133384783227628061246764377288439776097050928428396250380024955298527931126914503160041565613382804183999176618626801047022388582470708659549246486845903860978710708289946,[⟨-8,2,0,23⟩,⟨-8,2,1,31⟩,⟨-8,2,2,30⟩,⟨-8,2,3,24⟩,⟨-8,2,4,29⟩,⟨-8,2,5,25⟩,⟨-8,2,6,29⟩,⟨-8,2,7,25⟩,⟨-8,2,8,28⟩,⟨-8,2,9,26⟩,⟨-8,2,10,27⟩,⟨-8,2,11,27⟩,⟨-7,2,0,22⟩,⟨-7,2,1,30⟩,⟨-7,2,2,29⟩,⟨-7,2,3,23⟩,⟨-7,2,4,28⟩,⟨-7,2,5,24⟩,⟨-7,2,6,28⟩,⟨-7,2,7,24⟩,⟨-7,2,8,27⟩,⟨-7,2,9,25⟩,⟨-7,2,10,26⟩,⟨-7,2,11,26⟩,⟨-6,2,0,21⟩,⟨-6,2,1,29⟩,⟨-6,2,2,28⟩,⟨-6,2,3,22⟩,⟨-6,2,4,27⟩,⟨-6,2,5,23⟩,⟨-6,2,6,27⟩,⟨-6,2,7,23⟩,⟨-6,2,8,26⟩,⟨-6,2,9,24⟩,⟨-6,2,10,25⟩,⟨-6,2,11,25⟩]⟩,
⟨2,-3,0,-3,-1,[(-1,3,1),(0,-3,1)],-1,3,1,3,0,-3,1,3,3,12,4,1,3943967105966463967105524820673095778334653596054412314431920090118968706778636083383025525893807826173278979509024868206892140488376262815646867400743743381804987727972019336317772676397805173981464806845668742469268853277193439111048630814553017826401735503042473587950541795826923429110385340299195972519204048343975455574160844191592971820494420651208702954465951764654121879003295832687189602298395834072019768694849010498270048528724912102487632853040692247926542105187884578012269923707722403426643982189242736892938277736027443184928136131580067847185964258264558678096515087967748604583332375980683265648177968518228457744747774778670099895751866694288186396425715604496994231456667061029031828644090941650160956967346983756280499755169985233559626693270181183489276359125553611369435038838999727094201818761828696323074938718693221671066688650804097469907757334421442304091730336464588137034967907308152022508506719106076111697765308369479100299280347460570675155203542936826088708406118818613293780772914974251955557221745101480674074728578550351374899905537134889371495024987302127306050349230397974815674212757769483989005632389925413068392210227953056526354127868025420074712584584395122617961466109083391010651891188079880002660400094498600982952305446435411407120255779292464119373546368355749695978667961135583523021108445508548899511053438033465168064594567306500084595130544844568185259951666949865086799622569028188799100787597514423560365758265678807360503414543112166433489927751886848049447807042578948695397233757579524819911599572681042650195020062229662826573967679844809817958376007207417079484695325271251487037767012353301698691130713709152462927058913882719749786668970723151897243913743210167797920047066375405890349332566198067971946151750129105816061424570160343496265645476123573268984803396938332252527474807659300026559860936189324991239396108764228557007794445694383588060327980927142535152485558895827741927925574878455871684327826129488972937895722701419618459677442291279529678357084991294452722144819344520195102819076719986387955802126249046674539601105565397007043095856736184606735786915145974154822452852610187072641372786910811399579630130850136023373340226835002001891576847438830821730469518396192120211919217264585798630692121084708836008557068820344678836259481918212540190606472416443236686604227703101751417702491615074765097443738232764723584006237838751300025062281266380610360349077149644851972360684524206590260141292555842813342444095603963736412741543768447558421586301104199115947816938890512359252708307012741640191071052805879406156981301391974078563012820820659495865306880809053443651806524044710562890127629179346250167342192035012608287547132749976014173848653145478301929776191189216698382424279243172255545683470411094670891624872817948791723065302009070466531336630388669413935218966103582935625659498155690611667728720644227877869773418055181137133457111227905951100892216282509045818486853163607577657979916704562560547548708676861964649558048804080491455253842118283590003440464478455399505454154364284173634817219557570683024098571035,68636632966856283122789064911504802682155315318159597220786626163186498785087281261394834816940545964000250127830431110614157945044478955279148392797903590237881652821106978565593936176658852249156557520955933026456090476120113517860127756216693752588255816852227367959638959220343712575588764660554041011834934039194954151758008202118484701316897589469858638829596303274046916674833208868135770955442187834208916266611027486265138336530541879889913284986651898645859732634828054714765249970250919203016778677294358486866504170333745962608557314811873340479396379215691494017198477635038084595600946265797736966472088088005759383385144725421643628955,[⟨-6,-1,0,21⟩,⟨-6,-1,1,12⟩,⟨-6,-1,2,13⟩,⟨-6,-1,3,20⟩,⟨-6,-1,4,14⟩,⟨-6,-1,5,19⟩,⟨-6,-1,6,15⟩,⟨-6,-1,7,18⟩,⟨-6,-1,8,15⟩,⟨-6,-1,9,18⟩,⟨-6,-1,10,16⟩,⟨-6,-1,11,17⟩,⟨-5,-1,0,20⟩,⟨-5,-1,1,11⟩,⟨-5,-1,2,12⟩,⟨-5,-1,3,19⟩,⟨-5,-1,4,13⟩,⟨-5,-1,5,18⟩,⟨-5,-1,6,14⟩,⟨-5,-1,7,17⟩,⟨-5,-1,8,14⟩,⟨-5,-1,9,17⟩,⟨-5,-1,10,15⟩,⟨-5,-1,11,16⟩,⟨-4,-1,0,19⟩,⟨-4,-1,1,10⟩,⟨-4,-1,2,11⟩,⟨-4,-1,3,18⟩,⟨-4,-1,4,12⟩,⟨-4,-1,5,17⟩,⟨-4,-1,6,13⟩,⟨-4,-1,7,16⟩,⟨-4,-1,8,13⟩,⟨-4,-1,9,16⟩,⟨-4,-1,10,14⟩,⟨-4,-1,11,15⟩]⟩]

noncomputable def cfg : GalCert.Cfg 12 := ⟨adjL, (0, 0, 8), 24, regsData, 0, 8⟩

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
theorem hV : cfg.vbound 66 = true := by decide +kernel

def aZ : ℕ → ℤ
  | 0 => 1
  | n + 1 => ((GalCert.ball adjL (0, 0, 8) (n + 1)).card : ℤ) - (GalCert.ball adjL (0, 0, 8) n).card

theorem ha (n : ℕ) (hn : 1 ≤ n) : aZ n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact GalCert.Cfg.card_step hc k

set_option maxRecDepth 100000 in
def Avals : List ℕ := [1,5,11,15,20,25,29,33,38,43,47,53,58,63,69,73,78,83,87,91,96,101,105,111,116,121,127,131,136,141,145,149,154,159,163,169,174,179,185,189,194,199,203,207,212,217,221,227,232,237,243,247,252,257,261,265,270,275,279,285,290,295,301,305,310,315,319,323,328,333,337,343,348,353,359,363,368,373,377,381,386,391,395,401,406,411,417,421,426,431,435,439,444,449,453,459,464,469,475,479,484,489,493,497,502,507,511,517,522,527,533,537,542,547,551,555,560,565,569,575,580,585,591,595,600,605]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA0 : (List.range' 0 4).map cfg.Af = [1,5,11,15] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA1 : (List.range' 4 4).map cfg.Af = [20,25,29,33] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA2 : (List.range' 8 4).map cfg.Af = [38,43,47,53] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA3 : (List.range' 12 4).map cfg.Af = [58,63,69,73] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA4 : (List.range' 16 4).map cfg.Af = [78,83,87,91] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA5 : (List.range' 20 4).map cfg.Af = [96,101,105,111] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA6 : (List.range' 24 4).map cfg.Af = [116,121,127,131] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA7 : (List.range' 28 4).map cfg.Af = [136,141,145,149] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA8 : (List.range' 32 4).map cfg.Af = [154,159,163,169] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA9 : (List.range' 36 4).map cfg.Af = [174,179,185,189] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA10 : (List.range' 40 4).map cfg.Af = [194,199,203,207] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA11 : (List.range' 44 4).map cfg.Af = [212,217,221,227] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA12 : (List.range' 48 4).map cfg.Af = [232,237,243,247] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA13 : (List.range' 52 4).map cfg.Af = [252,257,261,265] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA14 : (List.range' 56 4).map cfg.Af = [270,275,279,285] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA15 : (List.range' 60 4).map cfg.Af = [290,295,301,305] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA16 : (List.range' 64 4).map cfg.Af = [310,315,319,323] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA17 : (List.range' 68 4).map cfg.Af = [328,333,337,343] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA18 : (List.range' 72 4).map cfg.Af = [348,353,359,363] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA19 : (List.range' 76 4).map cfg.Af = [368,373,377,381] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA20 : (List.range' 80 4).map cfg.Af = [386,391,395,401] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA21 : (List.range' 84 4).map cfg.Af = [406,411,417,421] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA22 : (List.range' 88 4).map cfg.Af = [426,431,435,439] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA23 : (List.range' 92 4).map cfg.Af = [444,449,453,459] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA24 : (List.range' 96 4).map cfg.Af = [464,469,475,479] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA25 : (List.range' 100 4).map cfg.Af = [484,489,493,497] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA26 : (List.range' 104 4).map cfg.Af = [502,507,511,517] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA27 : (List.range' 108 4).map cfg.Af = [522,527,533,537] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA28 : (List.range' 112 4).map cfg.Af = [542,547,551,555] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA29 : (List.range' 116 4).map cfg.Af = [560,565,569,575] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA30 : (List.range' 120 4).map cfg.Af = [580,585,591,595] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA31 : (List.range' 124 2).map cfg.Af = [600,605] := by decide +kernel

set_option maxRecDepth 100000 in
theorem hAv : (List.range 126).map cfg.Af = Avals := by
  rw [List.range_eq_range']
  exact GalCert.Cfg.rmap_app cfg.Af 0 4 122 hA0 (GalCert.Cfg.rmap_app cfg.Af 4 4 118 hA1 (GalCert.Cfg.rmap_app cfg.Af 8 4 114 hA2 (GalCert.Cfg.rmap_app cfg.Af 12 4 110 hA3 (GalCert.Cfg.rmap_app cfg.Af 16 4 106 hA4 (GalCert.Cfg.rmap_app cfg.Af 20 4 102 hA5 (GalCert.Cfg.rmap_app cfg.Af 24 4 98 hA6 (GalCert.Cfg.rmap_app cfg.Af 28 4 94 hA7 (GalCert.Cfg.rmap_app cfg.Af 32 4 90 hA8 (GalCert.Cfg.rmap_app cfg.Af 36 4 86 hA9 (GalCert.Cfg.rmap_app cfg.Af 40 4 82 hA10 (GalCert.Cfg.rmap_app cfg.Af 44 4 78 hA11 (GalCert.Cfg.rmap_app cfg.Af 48 4 74 hA12 (GalCert.Cfg.rmap_app cfg.Af 52 4 70 hA13 (GalCert.Cfg.rmap_app cfg.Af 56 4 66 hA14 (GalCert.Cfg.rmap_app cfg.Af 60 4 62 hA15 (GalCert.Cfg.rmap_app cfg.Af 64 4 58 hA16 (GalCert.Cfg.rmap_app cfg.Af 68 4 54 hA17 (GalCert.Cfg.rmap_app cfg.Af 72 4 50 hA18 (GalCert.Cfg.rmap_app cfg.Af 76 4 46 hA19 (GalCert.Cfg.rmap_app cfg.Af 80 4 42 hA20 (GalCert.Cfg.rmap_app cfg.Af 84 4 38 hA21 (GalCert.Cfg.rmap_app cfg.Af 88 4 34 hA22 (GalCert.Cfg.rmap_app cfg.Af 92 4 30 hA23 (GalCert.Cfg.rmap_app cfg.Af 96 4 26 hA24 (GalCert.Cfg.rmap_app cfg.Af 100 4 22 hA25 (GalCert.Cfg.rmap_app cfg.Af 104 4 18 hA26 (GalCert.Cfg.rmap_app cfg.Af 108 4 14 hA27 (GalCert.Cfg.rmap_app cfg.Af 112 4 10 hA28 (GalCert.Cfg.rmap_app cfg.Af 116 4 6 hA29 (GalCert.Cfg.rmap_app cfg.Af 120 4 2 hA30 (hA31)))))))))))))))))))))))))))))))

set_option maxHeartbeats 0 in
theorem hrec : ∀ k, (([(1, 11), (-1, 10), (-1, 8), (1, 7), (1, 5), (-1, 4), (-1, 2), (1, 1)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide)
    (GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 0 in
theorem hgfw : ∀ n < 66 + 2 * cfg.L, ((GalCert.csOf [1, -1, 0, -1, 1, 0, 1, -1, 0, -1, 1] 11).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem hsmall : ∀ n < 11, GalCert.conv aZ [1, -1, 0, -1, 1, 0, 1, -1, 0, -1, 1] n = ([1, 4, 6, 3, 1, -1, 1, 3, 6, 4, 1] : List ℤ).getD n 0 := by
  have e : aZ = fun n => if n = 0 then 1 else if n < 126 then (Avals.getD n 0 : ℤ) else (cfg.A n : ℤ) := by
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

theorem hrecZ : ∀ n : ℕ, 10 < n → aZ n = aZ (n - 1) + aZ (n - 3) - aZ (n - 4) - aZ (n - 6) + aZ (n - 7) + aZ (n - 9) - aZ (n - 10) := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 11 := ⟨n - 11, by omega⟩
  have h := hrec k
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [show k + 11 - 1 = k + 10 by omega,
    show k + 11 - 3 = k + 8 by omega,
    show k + 11 - 4 = k + 7 by omega,
    show k + 11 - 6 = k + 5 by omega,
    show k + 11 - 7 = k + 4 by omega,
    show k + 11 - 9 = k + 2 by omega,
    show k + 11 - 10 = k + 1 by omega,
    ha (k + 11) (by omega),
    ha (k + 10) (by omega),
    ha (k + 8) (by omega),
    ha (k + 7) (by omega),
    ha (k + 5) (by omega),
    ha (k + 4) (by omega),
    ha (k + 2) (by omega),
    ha (k + 1) (by omega)]
  linarith

open PowerSeries in
theorem hgfZ : PowerSeries.mk aZ * ((X ^ 10 - X ^ 9 - X ^ 7 + X ^ 6 + X ^ 4 - X ^ 3 - X + 1) : PowerSeries ℤ) = (X ^ 10 + 4 * X ^ 9 + 6 * X ^ 8 + 3 * X ^ 7 + X ^ 6 - X ^ 5 + X ^ 4 + 3 * X ^ 3 + 6 * X ^ 2 + 4 * X + 1 : PowerSeries ℤ) := by
  have hD : ((X ^ 10 - X ^ 9 - X ^ 7 + X ^ 6 + X ^ 4 - X ^ 3 - X + 1) : PowerSeries ℤ) = GalCert.polyOf [1, -1, 0, -1, 1, 0, 1, -1, 0, -1, 1] := by
    simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
  have hP : (X ^ 10 + 4 * X ^ 9 + 6 * X ^ 8 + 3 * X ^ 7 + X ^ 6 - X ^ 5 + X ^ 4 + 3 * X ^ 3 + 6 * X ^ 2 + 4 * X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 4, 6, 3, 1, -1, 1, 3, 6, 4, 1] := by
    simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
  rw [hD, hP]
  exact GalCert.Cfg.gf_from hc hV aZ ha _ _ 11 (by decide) (by decide) hgfw hsmall

theorem hpx : SGBridge.pathOk adjL (0, 0, 8) [(1, 0, 8)] (1, 0, 8) = true := by decide +kernel

theorem hpy : SGBridge.pathOk adjL (0, 0, 8) [(0, 0, 6), (-1, 0, 4), (-1, 0, 2), (-1, 0, 1), (0, 1, 0), (0, 1, 3), (0, 1, 5), (-1, 1, 7), (0, 1, 9), (0, 1, 11), (0, 1, 10), (0, 1, 8)] (0, 1, 8) = true := by decide +kernel

def clsW : Fin 12 → (ℤ × ℤ) × List (ℤ × ℤ × Fin 12) := ![
  ((0, 1), [(0, 0, 6), (-1, 0, 4), (-1, 0, 2), (-1, 0, 1), (0, 1, 0)]),
  ((-1, 0), [(0, 0, 6), (-1, 0, 4), (-1, 0, 2), (-1, 0, 1)]),
  ((-1, 0), [(0, 0, 6), (-1, 0, 4), (-1, 0, 2)]),
  ((-1, 0), [(0, 0, 10), (0, 0, 11), (0, 0, 9), (-1, 0, 7), (-1, 0, 5), (-1, 0, 3)]),
  ((-1, 0), [(0, 0, 6), (-1, 0, 4)]),
  ((-1, 0), [(0, 0, 10), (0, 0, 11), (0, 0, 9), (-1, 0, 7), (-1, 0, 5)]),
  ((0, 0), [(0, 0, 6)]),
  ((-1, 0), [(0, 0, 10), (0, 0, 11), (0, 0, 9), (-1, 0, 7)]),
  ((0, 0), []),
  ((0, 0), [(0, 0, 10), (0, 0, 11), (0, 0, 9)]),
  ((0, 0), [(0, 0, 10)]),
  ((0, 0), [(0, 0, 10), (0, 0, 11)])]

theorem hpc : ∀ i : Fin 12, SGBridge.pathOk adjL (0, 0, 8) (clsW i).2 ((clsW i).1.1, (clsW i).1.2, i) = true := by
  decide +kernel

theorem hconn : ∀ v, (SimpleGraph.fromRel (SGBridge.Rel E)).Reachable (0, 0, 8) v :=
  SGBridge.connected 8 (SGBridge.reach_of_path hadj _ _ _ hpx) (SGBridge.reach_of_path hadj _ _ _ hpy)
    (fun i => ⟨(clsW i).1, SGBridge.reach_of_path hadj _ _ _ (hpc i)⟩)

theorem hbr : ∀ n, (a n : ℤ) = aZ n
  | 0 => by
    have h := SGBridge.ncard_zero hadj hconn
    exact congrArg (fun k : ℕ => (k : ℤ)) h
  | k + 1 => SGBridge.ncard_succ hadj hconn k

end P314024

open PowerSeries OMA.S_oeis_a314024 in
theorem OMA.solution : type_of% @OMA.S_oeis_a314024.main := by
  refine ⟨?_, ?_⟩
  · have hm : PowerSeries.mk (fun n => (a n : ℚ)) = PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk P314024.aZ) := by
      ext n
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_map, PowerSeries.coeff_mk, ← P314024.hbr n]
      simp
    have hD : ((X ^ 10 - X ^ 9 - X ^ 7 + X ^ 6 + X ^ 4 - X ^ 3 - X + 1) : PowerSeries ℚ) = PowerSeries.map (Int.castRingHom ℚ) ((X ^ 10 - X ^ 9 - X ^ 7 + X ^ 6 + X ^ 4 - X ^ 3 - X + 1) : PowerSeries ℤ) := by
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, PowerSeries.map_X, map_one, map_ofNat]
    have hN : (X ^ 10 + 4 * X ^ 9 + 6 * X ^ 8 + 3 * X ^ 7 + X ^ 6 - X ^ 5 + X ^ 4 + 3 * X ^ 3 + 6 * X ^ 2 + 4 * X + 1 : PowerSeries ℚ) = PowerSeries.map (Int.castRingHom ℚ) (X ^ 10 + 4 * X ^ 9 + 6 * X ^ 8 + 3 * X ^ 7 + X ^ 6 - X ^ 5 + X ^ 4 + 3 * X ^ 3 + 6 * X ^ 2 + 4 * X + 1 : PowerSeries ℤ) := by
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, PowerSeries.map_X, map_one, map_ofNat]
    rw [hm, hD, hN, ← map_mul, P314024.hgfZ]
  · intro n hn
    rw [P314024.hbr n, P314024.hbr (n - 1), P314024.hbr (n - 3), P314024.hbr (n - 4), P314024.hbr (n - 6), P314024.hbr (n - 7), P314024.hbr (n - 9), P314024.hbr (n - 10)]
    exact P314024.hrecZ n hn
