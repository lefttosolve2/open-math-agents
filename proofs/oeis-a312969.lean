import OMAStatements.S_oeis_a312969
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
    (Nat.add (Nat.mul (Nat.add (Nat.mul b 5) e) (ncases R.kind)) c))) 4095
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


namespace P312969
open OMA.S_oeis_a312969

def adjL (i : Fin 12) : List (ℤ × ℤ × Fin 12) :=
  match i.val with
  | 0 => [(-1, 0, 0), (1, 0, 0), (-1, -1, 1), (0, 0, 3)]
  | 1 => [(1, 1, 0), (-1, 0, 1), (1, 0, 1), (0, 0, 2)]
  | 2 => [(0, 0, 1), (-1, 0, 2), (1, 0, 2), (0, 0, 4)]
  | 3 => [(0, 0, 0), (-1, 0, 3), (1, 0, 3), (-1, 0, 5), (0, 0, 5)]
  | 4 => [(0, 0, 2), (-1, 0, 4), (1, 0, 4), (0, 0, 6), (1, 0, 6)]
  | 5 => [(0, 0, 3), (1, 0, 3), (-1, 0, 5), (1, 0, 5), (0, 0, 7)]
  | 6 => [(-1, 0, 4), (0, 0, 4), (-1, 0, 6), (1, 0, 6), (0, 0, 8)]
  | 7 => [(0, 0, 5), (-1, 0, 7), (1, 0, 7), (0, 0, 9)]
  | 8 => [(0, 0, 6), (-1, 0, 8), (1, 0, 8), (-1, 0, 10), (0, 0, 10)]
  | 9 => [(0, 0, 7), (-1, 0, 9), (1, 0, 9), (0, 0, 11)]
  | 10 => [(0, 0, 8), (1, 0, 8), (-1, 0, 10), (1, 0, 10), (0, 0, 11)]
  | _ => [(0, 0, 9), (0, 0, 10), (-1, 0, 11), (1, 0, 11)]

theorem hadj : SGBridge.adjOk E adjL = true := by decide +kernel

set_option maxRecDepth 100000 in
noncomputable def regsData : List (GalCert.Region 12) := [
⟨0,0,0,0,0,[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)],0,0,0,0,0,0,0,0,0,0,0,0,117097826243000718706093501412228935470959810684871798338163750862573958782241608621636755687549404553875593503523110069445578494701398756579798903605979256690097838790660537125729012826583509871100025745864409481,781237296616173297852946028519723880580978892869730400,[⟨0,0,0,10⟩,⟨0,0,1,1⟩,⟨0,0,2,0⟩,⟨0,0,3,9⟩,⟨0,0,4,1⟩,⟨0,0,5,8⟩,⟨0,0,6,2⟩,⟨0,0,7,7⟩,⟨0,0,8,3⟩,⟨0,0,9,6⟩,⟨0,0,10,4⟩,⟨0,0,11,5⟩]⟩,
⟨1,-2,-1,0,0,[(1,-2,0),(-1,2,0),(-2,-1,5)],-2,-1,5,5,0,0,0,0,12,0,0,0,160740978471462796064756211040151298418699215211151302375768495369379944041031571752921542074013774877319207854624736647955142728234697211657540111524215278680556530949985759121712474844304037456737797264936798607652656693837611451763933762942166916251367879550271480808703181160225611158944153897421240415523066407758167826245888853865133648517149755383054671257501393114250988456630596372638635992671836736214641089571303835,1197314488512738425621156000074742446945335118733649982844678857839494572517292833805742462897885494975168609,[⟨-2,-1,0,22⟩,⟨-2,-1,1,11⟩,⟨-2,-1,2,12⟩,⟨-2,-1,3,21⟩,⟨-2,-1,4,13⟩,⟨-2,-1,5,20⟩,⟨-2,-1,6,14⟩,⟨-2,-1,7,19⟩,⟨-2,-1,8,15⟩,⟨-2,-1,9,18⟩,⟨-2,-1,10,16⟩,⟨-2,-1,11,17⟩]⟩,
⟨0,0,0,0,0,[(1,1,0),(-1,-1,0),(1,-1,1),(-1,1,-2)],0,0,0,0,0,0,0,0,0,0,0,0,120354830901783439532315055472220295884658599598781165453857605510074329906145873354188152943753472704901257354703106691827420036303236067783979476298046564063201068895626469513812296254406256069229343204452655116,781330835575544975996104793378239582480385781845327970,[⟨1,-1,0,22⟩,⟨1,-1,1,11⟩,⟨1,-1,2,12⟩,⟨1,-1,3,21⟩,⟨1,-1,4,13⟩,⟨1,-1,5,20⟩,⟨1,-1,6,14⟩,⟨1,-1,7,19⟩,⟨1,-1,8,15⟩,⟨1,-1,9,18⟩,⟨1,-1,10,16⟩,⟨1,-1,11,17⟩]⟩,
⟨1,2,-2,0,0,[(1,1,0),(-1,-1,0),(1,-1,4)],1,-1,4,4,0,0,0,0,24,0,0,0,10117043886131489051411424871822251016918141227336506200309759063920969962406570953379931071070700842875738789466503990283961324911152031412493343020230165687915751970471872874303258512284666384979571352972907612824281768061885258305409988613682621211768591696171729402065262478861084509789028427637156641818897603862928741741951497067790472569900949535396230075476194059452775324077461149723690901000542293700587520605751037873122997130463735370016474837750497549283700265575897189724678533133339469481753812841071378970329356065521472044225420431676148499182890364454990032787554799711217831402697108430192729709270273846137574488893087630200381431633608163374903403906043983783184169156306162229890316328004256841526849815909258698044365873902587453181999749922163394242389099146870315744041391326991111528183756603740982096787998772529695087739957946139020,2876919242785342153715721850066896607660782300153918072782081983789642384761391593731458519348329867604255979673564830868324593900267836994041270399425589235742191573363268617455663136443125331182778005916213591507043,[⟨2,-2,0,34⟩,⟨2,-2,1,23⟩,⟨2,-2,2,24⟩,⟨2,-2,3,33⟩,⟨2,-2,4,25⟩,⟨2,-2,5,32⟩,⟨2,-2,6,26⟩,⟨2,-2,7,31⟩,⟨2,-2,8,27⟩,⟨2,-2,9,30⟩,⟨2,-2,10,28⟩,⟨2,-2,11,29⟩,⟨3,-3,0,46⟩,⟨3,-3,1,35⟩,⟨3,-3,2,36⟩,⟨3,-3,3,45⟩,⟨3,-3,4,37⟩,⟨3,-3,5,44⟩,⟨3,-3,6,38⟩,⟨3,-3,7,43⟩,⟨3,-3,8,39⟩,⟨3,-3,9,42⟩,⟨3,-3,10,40⟩,⟨3,-3,11,41⟩]⟩,
⟨0,0,0,0,0,[(0,1,0),(0,-1,0),(1,0,1),(-1,0,-2)],0,0,0,0,0,0,0,0,0,0,0,0,647512037757374075745682740644798618289507184715409529310253621701101184283892548027628789829659793075616541811646449692908582953995134199632278377796029101906911582907381150118866913171266205883605491630382273315608345067527684266259442686042400676317262109755965905050366172171636460534083785143631462897576769962188584899627427849659792547424611024326189398972506918218137666029915217110084601446921779406127838549431996137472,1225052193337376670966475789654780132329846012669131510640895823917638077334294701471075399788037824708608100,[⟨1,0,0,10⟩,⟨1,0,1,2⟩,⟨1,0,2,1⟩,⟨1,0,3,9⟩,⟨1,0,4,2⟩,⟨1,0,5,8⟩,⟨1,0,6,2⟩,⟨1,0,7,7⟩,⟨1,0,8,3⟩,⟨1,0,9,6⟩,⟨1,0,10,4⟩,⟨1,0,11,5⟩,⟨2,0,0,10⟩,⟨2,0,1,3⟩,⟨2,0,2,2⟩,⟨2,0,3,9⟩,⟨2,0,4,3⟩,⟨2,0,5,9⟩,⟨2,0,6,3⟩,⟨2,0,7,8⟩,⟨2,0,8,4⟩,⟨2,0,9,7⟩,⟨2,0,10,5⟩,⟨2,0,11,6⟩]⟩,
⟨1,2,0,0,0,[(0,1,0),(0,-1,0),(1,0,3)],1,0,3,2,0,0,0,0,2,0,0,0,4809300636864280006761600654256984472309611814039589006235822576000892167485682902316581402511846914515653906520505518723967811917432257833456952869216072242616753421779144130350492923959381963765718177620962552874375094334221615270546455190796334955111919240367102186827200621489502506682778154308153793343084755138795954083134281113524134799945783572709095716004487343318150411942427473849662524741833287732854411118045819602239029359428413785116423043999814295063999503737609855968518516221433771149743393316585229809490401562350356464303503937092513519738680084605745746140193624004540465385372611482219413865029963250528492884270339495291024566161497079934376225977187354956587808361225890831026103729965028407859928220669718198321817868763316509053086606929373708356666731099056230477410060224401533316081968596485665796760991032659461159162420376654212,2877255901757057721562801608932754234797088098099926543597539773697577123322943411136706577053599886345201620836228089523692574540412230436336301005370307386206603087012301360134938045451483813037481348331466616115588,[⟨3,0,0,11⟩,⟨3,0,1,4⟩,⟨3,0,2,3⟩,⟨3,0,3,10⟩,⟨3,0,4,4⟩,⟨3,0,5,10⟩,⟨3,0,6,4⟩,⟨3,0,7,9⟩,⟨3,0,8,5⟩,⟨3,0,9,8⟩,⟨3,0,10,6⟩,⟨3,0,11,7⟩,⟨4,0,0,12⟩,⟨4,0,1,5⟩,⟨4,0,2,4⟩,⟨4,0,3,11⟩,⟨4,0,4,5⟩,⟨4,0,5,11⟩,⟨4,0,6,5⟩,⟨4,0,7,10⟩,⟨4,0,8,6⟩,⟨4,0,9,9⟩,⟨4,0,10,7⟩,⟨4,0,11,8⟩]⟩,
⟨1,2,1,0,0,[(-1,2,0),(1,-2,0),(2,1,5)],2,1,5,5,0,0,0,0,12,0,0,0,163840656053271740689196886207953403594234666070883869802296263577423335151599697306880218348125366576198571965653459558180595542187584950917855859468915334510747189438855782717618952035744795571049021753023067654948130803375921299390717169912165057701790530866324657185606400851639125955558927471381657628236515714065789207773197543992807499100337491573306547634457429307761267647796534541073234758287662475291009477064605716,901802507906155070846320671547444506054980098149160609471905796731088071336166626659652667185176377404559380,[⟨2,1,0,3⟩,⟨2,1,1,13⟩,⟨2,1,2,12⟩,⟨2,1,3,4⟩,⟨2,1,4,11⟩,⟨2,1,5,5⟩,⟨2,1,6,10⟩,⟨2,1,7,6⟩,⟨2,1,8,9⟩,⟨2,1,9,7⟩,⟨2,1,10,9⟩,⟨2,1,11,8⟩]⟩,
⟨0,0,0,0,0,[(-1,-1,0),(1,1,0),(-1,1,1),(1,-1,-2)],0,0,0,0,0,0,0,0,0,0,0,0,121999506365364678545373908218764577324117922359270660463527420717110003472817415830133625856964680484769258349971470484315560240321725824354962068380982931581128436110747125165148378831497562840383705416160325655,588494579676463684492789793570435835701590377170698259,[⟨-1,1,0,4⟩,⟨-1,1,1,13⟩,⟨-1,1,2,12⟩,⟨-1,1,3,5⟩,⟨-1,1,4,11⟩,⟨-1,1,5,5⟩,⟨-1,1,6,11⟩,⟨-1,1,7,6⟩,⟨-1,1,8,10⟩,⟨-1,1,9,7⟩,⟨-1,1,10,9⟩,⟨-1,1,11,8⟩]⟩,
⟨1,-1,1,0,0,[(-1,-1,0),(1,1,0),(-1,1,4)],-1,1,4,2,0,0,0,0,12,0,0,0,165169093831020703540909805536229570664558119319986304498804820745875631399559875862307874861619305887819544457323678615450657150760854875611011036973785119516464989276612180113262763445883647695367901393208250331034899263510259213495135477935505486898319971495614958569778388643976250386164456801101717746289782969696716311839364526057724902326623060092597383523325905463945158511666802648639475257073278533781064895034392600,901945855670807967216617479371124202144226945092349342491302268779059294797526512714473787212246741905211413,[⟨-2,2,0,16⟩,⟨-2,2,1,25⟩,⟨-2,2,2,24⟩,⟨-2,2,3,17⟩,⟨-2,2,4,23⟩,⟨-2,2,5,17⟩,⟨-2,2,6,23⟩,⟨-2,2,7,18⟩,⟨-2,2,8,22⟩,⟨-2,2,9,19⟩,⟨-2,2,10,21⟩,⟨-2,2,11,20⟩]⟩,
⟨0,0,0,0,0,[(0,-1,0),(0,1,0),(-1,0,1),(1,0,-2)],0,0,0,0,0,0,0,0,0,0,0,0,638447664167293220385751407967572558036740997342872975879742241038235233570444831467323824183682599805008509742342316835128286326021372663380082182713405545911331040270187318919408997997251988579649411957359905020956553867999500316013530676759045651998718447006788714491252477605878789512554809036676366957181376875223418950397939728597332724852339884288682398954827172448178669411638626553945334504365591126605375576009795473802,1225400744347300087600273278856730688261455745024507513781229026440719497776784464063827450799193550379843977,[⟨-2,0,0,11⟩,⟨-2,0,1,3⟩,⟨-2,0,2,2⟩,⟨-2,0,3,10⟩,⟨-2,0,4,3⟩,⟨-2,0,5,9⟩,⟨-2,0,6,4⟩,⟨-2,0,7,8⟩,⟨-2,0,8,5⟩,⟨-2,0,9,7⟩,⟨-2,0,10,5⟩,⟨-2,0,11,6⟩,⟨-1,0,0,10⟩,⟨-1,0,1,2⟩,⟨-1,0,2,1⟩,⟨-1,0,3,9⟩,⟨-1,0,4,2⟩,⟨-1,0,5,8⟩,⟨-1,0,6,3⟩,⟨-1,0,7,7⟩,⟨-1,0,8,4⟩,⟨-1,0,9,6⟩,⟨-1,0,10,4⟩,⟨-1,0,11,5⟩]⟩,
⟨1,-2,0,0,0,[(0,-1,0),(0,1,0),(-1,0,3)],-1,0,3,2,0,0,0,0,2,0,0,0,4876654500520623634041929239689204874423921351814294053891192257289243024786712315495044445596669982854029873433934486749551545471100957995891968505571082455357643562391588388665723865423568693463031120785395235571364133681758892176862013830015648173397418415080033539722662235093874342713575176792537933759305338459304046294341604656553578298715887466510411912057909988991849440269138796147185590456475659025423648537914758106875940271747285421188015794364300288759111930025999393824854800825936531867436058867025041765613005910624071345625765482424504600405396190630643293562566333242463730479751017679816696192979460548365322749366221286429295379681538932140375864618142374279197138267004018577698565014262375804039751375731618368223550147188211086144987376573596422119401266793299545955329014055602616293987630518286779893094153264555532552261900887957898,2878097548484021288941478594476397268088907771929602399253995366893027238864713915109716277597868310443196123919369607823879865597091851886111468447604922587197543576941340069899682966852823140684401826589853312418186,[⟨-4,0,0,13⟩,⟨-4,0,1,5⟩,⟨-4,0,2,4⟩,⟨-4,0,3,12⟩,⟨-4,0,4,5⟩,⟨-4,0,5,11⟩,⟨-4,0,6,6⟩,⟨-4,0,7,10⟩,⟨-4,0,8,7⟩,⟨-4,0,9,9⟩,⟨-4,0,10,7⟩,⟨-4,0,11,8⟩,⟨-3,0,0,12⟩,⟨-3,0,1,4⟩,⟨-3,0,2,3⟩,⟨-3,0,3,11⟩,⟨-3,0,4,4⟩,⟨-3,0,5,10⟩,⟨-3,0,6,5⟩,⟨-3,0,7,9⟩,⟨-3,0,8,6⟩,⟨-3,0,9,8⟩,⟨-3,0,10,6⟩,⟨-3,0,11,7⟩]⟩,
⟨1,-2,-1,0,0,[(-2,-2,3),(1,-2,1),(-1,2,-1)],-2,-2,3,6,0,0,0,0,12,0,0,0,161626484682687422027424301869279414729209177334199077414301264561423313790962944559641365602378278312542760196618997993711758513159692161671647501283117847159279195804903422177602936784576855541480561918219430043134646084033450217395013677291800863548528503942929829644432045629536337587828306907811909753222879501361719176793000093934542806667831618901553065868437990693712706315439924098161601343848339449198734077794979841,1198031228703410087118360346092623039317958698317152128712770047694608079837767657169132537121724151922786411,[⟨-1,-1,0,22⟩,⟨-1,-1,1,11⟩,⟨-1,-1,2,12⟩,⟨-1,-1,3,21⟩,⟨-1,-1,4,13⟩,⟨-1,-1,5,20⟩,⟨-1,-1,6,14⟩,⟨-1,-1,7,19⟩,⟨-1,-1,8,15⟩,⟨-1,-1,9,18⟩,⟨-1,-1,10,16⟩,⟨-1,-1,11,17⟩]⟩,
⟨1,2,-2,0,0,[(1,-2,2),(-2,-2,1),(2,2,-2)],1,-2,2,6,0,0,0,0,24,0,0,0,4782359017529365467627185418966649435733457542156141926531290816851886260898345639791326870601750344107711836590534136588717538720087041916918423863651383028864134319687680206410015363011067569467224845122501939211406215513877185033854879767970431880634821474018008256746211772142735690639812791911082088954977432553573667765681246659897398776515732494232994231694492294000724882211380591251654821094825229172280548688789736199370500082172240867524976601800712139338417130100291446027490435275650220167928651755166819599419977234349828752505376963624493585207760344330381965833082019676185256878014793775244502791011689410704321476914143429274878242620135640595338423826095142838717329924964920312184947371573413028268287394397865044789376810313529522818018232113862211177329312670795920062758012486309132095937313892833575358683379625184325927242543408926731,2878434208158062203939683718833243182695435244393145934375971383271158551201814095428744585304715109896508626508564316048642318994322084450762504469074059286490940212076795152520654175352477815049661433436779444568172,[⟨0,-1,0,22⟩,⟨0,-1,1,11⟩,⟨0,-1,2,12⟩,⟨0,-1,3,21⟩,⟨0,-1,4,13⟩,⟨0,-1,5,20⟩,⟨0,-1,6,14⟩,⟨0,-1,7,19⟩,⟨0,-1,8,15⟩,⟨0,-1,9,18⟩,⟨0,-1,10,16⟩,⟨0,-1,11,17⟩,⟨1,-2,0,34⟩,⟨1,-2,1,23⟩,⟨1,-2,2,24⟩,⟨1,-2,3,33⟩,⟨1,-2,4,25⟩,⟨1,-2,5,32⟩,⟨1,-2,6,26⟩,⟨1,-2,7,31⟩,⟨1,-2,8,27⟩,⟨1,-2,9,30⟩,⟨1,-2,10,28⟩,⟨1,-2,11,29⟩]⟩,
⟨2,-2,-1,2,-2,[(-2,-2,3),(1,-2,2)],-2,-2,3,6,1,-2,2,6,12,24,2,1,199032477798321035160634028965375079180361505696002409021880203992093113044658351390378889875443813101135611810584728783915122530463598718275100587096776314281308246316361967368875643500169838432572912421359209675350356340814892831752460335112910789801491666539742257634866077725446273269725318560497033676465433811432471277324207771415536581919559825811400630515626368217456529176533437374515393369409901908217189039989854959581729613750365071624516263139759343586501297334538214301147459223720479244784161001019178204146388551688078706027048086031496599121468364519578651941567066925250531137984918922451048879836247928568621800214287569719524981447481933790625188391421656351656024531279163211142970487813419792223048513555830289836299322799231562709728475432183446852037733015356079490785697888819628108862188449978885717730498387181435794244237160093062014194344251812633077654756113039946605532146305717928620373833261430339832325243739546307684888230312894197984103535056443110999677165819036067444554828739094531268581085442873398183333759472888182932854844537963277253848843401715989570851984617187389877755396083429063213643063906845486074852724252131555065808544916771837911690893197255161924809238747730591393668551672992521955741123143077968454278823052579158153292829108769720095800579621637636888870680162496540267322506009727168680406951628659729803500365694982788155735713423503452466904075740621635899428508013353588592173470608643904160064815508040919744480835306566458171358557291612934155822957557753133622849848945656863265424183118463758918343633855921779343592278930961994307386633765819786752332943212704222469173530535829073778918581575110621218990757023840718072636338939893329424231149532277699637704860649850657067864355488071798381965646232789082256055561841422853762915351779504645856976724445070014020436638122934116788713517682027252980753430238327547157037522656063070894927387241486785908481292789454996083972707875352508143325428802374395110015962336323760948219212216339006234975332750027432628584334010069432048680191762831339333645644099841068667306606016592001201121304207180448279531410368682211761081017603255485795273281859047321003318076210718835948289593896758289985406510691495603165990764822640379678622738281621368243662848961897641673588715704857565972871194295202221073732319047212640526418830846839937332097519957983537404338964593017423746264897735176585306257594222898899266811786900161484985167034655713721301779423891251079982773505600515057925377320756974427097379909991106111383987734601177605850549929432952590174933752646558338634502765854991724336790199294628248217585832552725490763998759171349258252200858216229588496687198472901574758997991310628102938096056826274121186035578641223897113044453644591467881428829739659458109131096688547582092906439291318844886044530388325110920883442114414791292725129148779880016667754117372209033938637100688099089678252756047715957383812647274303388504395703586083618450287607324979748283281595263507379897094246862791107769134830524595001951566413767215725841877579014833835468913936132771075093391833599553538309610922348113168712917317886822708020994129482544609412242526062580325100849116371833483057743394116604826539278073412672149333027895912903093939322598700197411278884277097524770919076259677753681407147760008593084281932420337182748316747740398010604978375088141865743010705056580236997695634788837916208045631673147343747132033797908653513754151005364431301414833944878800906412164278965025999765622156704517109577823197189075645679381474793552574908032940123075251497419927328820854490187718507943336115649934873312176494019999790189506896905434231131216896639000052842703497174106667032372631822303805867833400396455501779260074798433447409806027123354620899898713525115158604493680905833588648585274793025810604706838239966369849130292580762335740778825801865531178600540113285788207459525946549565543797208492031289491578357838983023082194774023312517845117443327820605474772997363839930436521881008392607885865864816044597964936322372893947648046589644723626611871507673915967143740759007559410697586481845919638461412886739422472781502576246613442983156655100657982870495313246873539957971291246979859376078871630460463747729706040279463464167527917833030969541722626948385298200950313878143418733990444640093696349779635320885313792740019832878398627887850043596723054017264584152822125775539429311918160195392540997595006248105460946528231605565667098766370204838732839914048503058136667504431912048551947785265796212374984505224176533068525041272549000954241167585070455031780837480757597930758663467945270407475411777166680985853503715799028692384240978362755331999149743559701090292912051189064632707963922264517891004659088027876667304034731768315663324872938403685915999746944125305838802761101772606794966524106794629683508910839523755100247832575538903780809689288017708515518581257191786518402670788337338121414504315548624571499149000041150616576184358644442526593997045291612921297619472805945143606747495319473646101513958494890411010571830090886567514819152701452219547969317189879255448873472874782714535646326233334687272927359998633425613640607772683,16014765820173451433395577042899873058700736678122439433711327919273240723597821139319940451381501334311361930017107402331124674688040976499740943513483960033112878516338900365526286740125046906361296692218380334885703620658973508623207348235129348984264834366401251147279354634215110305243934645086297640474031257575991623552695385827838546526519286011009371873985213119066167375803100286578459520864377675647564289249504248955812963235092368798118763222609503544330989354804602811962198361398196933874818985378059119756069603171453242300325690446127129659635945736868425631389120430993268064149469352757987230964552095135533035635483962664547329830935379026443457971116220028602891703988851847701235941884866094580253889686336110716657773895912945603719586168080683665704721697066959818292125218296712479545351215991033173612688053874136236105270638345066380998641011872669241433117461188428271473926752934880194264576541941134900940445600152776965965586762744348146420329092657116837096665179457517378851483416213302500408417844520233988311195554751175954127991718044997249383659318671396606714277891376895047962433703127267576880978256967128334204785450676677781214472829608538955959245798902282871016153839679752360362278535365352703633279147451901661453438050318127546289940505470495582368202861,[⟨-2,-2,0,34⟩,⟨-2,-2,1,23⟩,⟨-2,-2,2,24⟩,⟨-2,-2,3,33⟩,⟨-2,-2,4,25⟩,⟨-2,-2,5,32⟩,⟨-2,-2,6,26⟩,⟨-2,-2,7,31⟩,⟨-2,-2,8,27⟩,⟨-2,-2,9,30⟩,⟨-2,-2,10,28⟩,⟨-2,-2,11,29⟩,⟨-1,-3,0,46⟩,⟨-1,-3,1,35⟩,⟨-1,-3,2,36⟩,⟨-1,-3,3,45⟩,⟨-1,-3,4,37⟩,⟨-1,-3,5,44⟩,⟨-1,-3,6,38⟩,⟨-1,-3,7,43⟩,⟨-1,-3,8,39⟩,⟨-1,-3,9,42⟩,⟨-1,-3,10,40⟩,⟨-1,-3,11,41⟩,⟨-1,-2,0,34⟩,⟨-1,-2,1,23⟩,⟨-1,-2,2,24⟩,⟨-1,-2,3,33⟩,⟨-1,-2,4,25⟩,⟨-1,-2,5,32⟩,⟨-1,-2,6,26⟩,⟨-1,-2,7,31⟩,⟨-1,-2,8,27⟩,⟨-1,-2,9,30⟩,⟨-1,-2,10,28⟩,⟨-1,-2,11,29⟩,⟨0,-3,0,46⟩,⟨0,-3,1,35⟩,⟨0,-3,2,36⟩,⟨0,-3,3,45⟩,⟨0,-3,4,37⟩,⟨0,-3,5,44⟩,⟨0,-3,6,38⟩,⟨0,-3,7,43⟩,⟨0,-3,8,39⟩,⟨0,-3,9,42⟩,⟨0,-3,10,40⟩,⟨0,-3,11,41⟩,⟨0,-2,0,34⟩,⟨0,-2,1,23⟩,⟨0,-2,2,24⟩,⟨0,-2,3,33⟩,⟨0,-2,4,25⟩,⟨0,-2,5,32⟩,⟨0,-2,6,26⟩,⟨0,-2,7,31⟩,⟨0,-2,8,27⟩,⟨0,-2,9,30⟩,⟨0,-2,10,28⟩,⟨0,-2,11,29⟩,⟨1,-3,0,46⟩,⟨1,-3,1,35⟩,⟨1,-3,2,36⟩,⟨1,-3,3,45⟩,⟨1,-3,4,37⟩,⟨1,-3,5,44⟩,⟨1,-3,6,38⟩,⟨1,-3,7,43⟩,⟨1,-3,8,39⟩,⟨1,-3,9,42⟩,⟨1,-3,10,40⟩,⟨1,-3,11,41⟩]⟩,
⟨0,0,0,0,0,[(0,-2,1),(2,2,1),(0,2,-2),(-2,-2,-2)],0,0,0,0,0,0,0,0,0,0,0,0,121011545491639189838471698650389515217495190046548247632050187648505690381754674775164141916733544137235523993404619686442648003649730795933878087767177856476439762633963438312988008685792253559814102036970012674,781892069331775044855026857403845095050008911285485678,[⟨2,-1,0,22⟩,⟨2,-1,1,12⟩,⟨2,-1,2,13⟩,⟨2,-1,3,21⟩,⟨2,-1,4,14⟩,⟨2,-1,5,20⟩,⟨2,-1,6,14⟩,⟨2,-1,7,19⟩,⟨2,-1,8,15⟩,⟨2,-1,9,18⟩,⟨2,-1,10,16⟩,⟨2,-1,11,17⟩]⟩,
⟨1,2,-2,0,0,[(0,-2,3),(2,2,1),(-2,-2,-2)],0,-2,3,4,0,0,0,0,24,0,0,0,10143987046346209055062416898740239379788035058537184755609878341473882072417997504187030483289005149400981167032803637975495009270001997837468520152262272100303245742942050924854123015748000676487981185048725352064789814354510633673056753187389806856038301284948419477994695788436982673145715749543496040218018183009327717047893603739908726184951160465829126459684201217853429675069016743303425345540996232289831876156534974909972331707708231061921941692482444361832998122042423326290531866602383171646977301048154440386881403306148869863458697025178990921131098965467496975043217433664762587585620594164508478965203329658608545611122344116992478367474430722356294547361236261395509261607849145273139286838655301524452638178051861502752261137764429550542209217424685490006630464079170212968909281143123636579706733789618556969559014510705450333494532070453251,2878939196615635554014337675088692041040319558942084473971801745926660204354958790481218361972076631099699950815939543784377536699918518671995725366327744754791353066058377979303554562833450804941909342974491485503599,[⟨3,-2,0,34⟩,⟨3,-2,1,24⟩,⟨3,-2,2,25⟩,⟨3,-2,3,33⟩,⟨3,-2,4,26⟩,⟨3,-2,5,32⟩,⟨3,-2,6,26⟩,⟨3,-2,7,31⟩,⟨3,-2,8,27⟩,⟨3,-2,9,30⟩,⟨3,-2,10,28⟩,⟨3,-2,11,29⟩,⟨4,-3,0,46⟩,⟨4,-3,1,36⟩,⟨4,-3,2,37⟩,⟨4,-3,3,45⟩,⟨4,-3,4,38⟩,⟨4,-3,5,44⟩,⟨4,-3,6,38⟩,⟨4,-3,7,43⟩,⟨4,-3,8,39⟩,⟨4,-3,9,42⟩,⟨4,-3,10,40⟩,⟨4,-3,11,41⟩]⟩,
⟨1,2,0,0,0,[(2,2,3),(0,-2,1),(0,2,-2)],2,2,3,4,0,0,0,0,2,0,0,0,4957486370773262905248817158688525589328544572822482802232135580422551594435202690215672694680694390934191049240752407594721793159215292946644936517898706878936245923652678696165580021551375937547209793087673586921604498860957046470390288806883579673819028741181734423567203831658121800165577647270612588990181013481705040873697882302867481274894450460328318056373709756398775281747040181627559345843758926027871854922629499010119232742120526117440662570907385915549951726664633640342293919721879691034712668803699913966358561885387012757667164257808420203612537846610940872685589895173125820441656004314095364666756885786555915137265761293252258383122088404749484304426923041502070428634946541655479142973989005497968763835772388701319895073325896093059082709185236036811690215245607221519726488289143048602251415639634914718034099488973548622270319296053262,2879107526101493338503199448536066715394997251949834568008742201852683730206749264188659146117859819867336594843460348366627429452534678956499210662231368441907924765537656832137240575993665958366238645596291028484208,[⟨3,-1,0,22⟩,⟨3,-1,1,13⟩,⟨3,-1,2,14⟩,⟨3,-1,3,21⟩,⟨3,-1,4,15⟩,⟨3,-1,5,21⟩,⟨3,-1,6,15⟩,⟨3,-1,7,20⟩,⟨3,-1,8,16⟩,⟨3,-1,9,19⟩,⟨3,-1,10,17⟩,⟨3,-1,11,18⟩,⟨4,-1,0,23⟩,⟨4,-1,1,14⟩,⟨4,-1,2,15⟩,⟨4,-1,3,22⟩,⟨4,-1,4,16⟩,⟨4,-1,5,22⟩,⟨4,-1,6,16⟩,⟨4,-1,7,21⟩,⟨4,-1,8,17⟩,⟨4,-1,9,20⟩,⟨4,-1,10,18⟩,⟨4,-1,11,19⟩]⟩,
⟨2,2,-2,2,0,[(0,-2,3),(2,2,3)],0,-2,3,4,2,2,3,4,24,2,1,12,479348449892315318295313533336083059560368033187104399967088416189206916353471671750251809978646240318037483753553831337265292978452782817354616926792576948655718025079134856356924181300438616963765040756794665982971416431990046781857877145708746580369336444290320269277855797726118059196279951808109690066040001319439226409700614840969260340112214679789985063999167110474706687881695095323285955420752616949455503972444748467974045597816503879513598979136409554840297289231175417932087048026095609159008351956003147524536090667355229231170546595640844771485488572680141160502705357740335507063305083376461196467837038044978949121351926201456672639105843582459965836318721333500767860218029561663008056218590581935264231076635849821283054885087248497808956823865871997184855645276345049953527235279264965354232596836278420417692812394901671217632412719370977440509934015225393739729318732514683125471034310661638963549834722784421661864025749206834260162984408775533308794351503691173086776372614758426071800854183013954296892994325061983770174217876070366034671916121858768682751623295560262360629960370443370604280645327924359047438002914544173453831285338974681679432235272110769433475280276971963033832084710801955356563509872580605778828426864485719476084292296852003079998918514128798796324089294047044784102106667776931460657080477127351900931626859383389094881726862100369044956012534889624931704218046563824909544430936061729231998363426746616941515830324350905074923514159515815019920717227012583658396580665624754865365135599072103164850525775000229499327604080249240674423918971415607577813465030748819258028728990714881777984583182476789641492270213504026087838090738020110456567575713034662068010841271590755326214256048119283249289179273339369923870083633942285509310630119936814540568570996996103091683058517002276220724366375150268380764626042537736838008460701754755803091564825876348142233558768872436793445200044310699980419443541692057973218500399003248047740575036667878486644419315398100374274067698897358048867406914010395794300687570015344311846187501088525979155588704061170989984761566050496531156290585533093503067717199148043079972208275489328506460122910712981049289649472148974383823280230495185752099729319863503726705756361855514675438141825624723450746254541350839854581219307082267582755777296656261759190364615638712025894491971387241158502203322157833676177023064122623166694279620095716032502994057940551963740560096378037560487109856072752052023858219972468390627425875206668959105094631593453981516368135600566119023684039399301272322716367172321596059666553630139425243607396120270635373643736993601709139727519259041891254382553213163625039598216103770852533668442323861238067696802850305067170868053242898281527644236672097383864218721682188748466582662352118454493108715739288966188630585080753667776904740985549571976138485083298816570039131965842688211143035988881458539365224910654228288752354441247115515405634345484887845395311334105886700745623494134158486651253501954993485036645991509514914564966815060409719440887971117208359928837201504368005194702225910091378111937689134148588981876965916135164922423751143462218553021817803361530026598603813129730232185223096207574120969924068384177654739853997880892474003544814724044236590667492701672191444548650084922195361680934598173110902573159921073871694686729714084774932187918143576276079717887987074351574171300312977374097309697255845224934191198223,504833639677819557708630385929044770049991126461988513498962138677155748002908717638153767164978129794337824907492803297258443036009882999764541995231140541939371023677902531974333409715252299681188354099765858380044047702941448746428131817193490284362362043958272352230405290856953621460089748953300753952172926635113763816746986680072551214376821700892132101143136089870410769660950260346013722902239036145197277598220914445179497918492578157788967638424112626850148138700400854348271675535291274338607082795209012836141904806534196422525750596128919148228894783222337143025918451066339359359027580876619954014280255290070186035082920359343882918106956779428296460632702774959351032932745931227340663661425802908835290987723894775594849013255400610578679757300491404159315950590472217415951916945376848148807036890697269149942111711838328957415761506714418236915825,[⟨4,-2,0,34⟩,⟨4,-2,1,25⟩,⟨4,-2,2,26⟩,⟨4,-2,3,33⟩,⟨4,-2,4,27⟩,⟨4,-2,5,33⟩,⟨4,-2,6,27⟩,⟨4,-2,7,32⟩,⟨4,-2,8,28⟩,⟨4,-2,9,31⟩,⟨4,-2,10,29⟩,⟨4,-2,11,30⟩,⟨5,-3,0,46⟩,⟨5,-3,1,37⟩,⟨5,-3,2,38⟩,⟨5,-3,3,45⟩,⟨5,-3,4,39⟩,⟨5,-3,5,45⟩,⟨5,-3,6,39⟩,⟨5,-3,7,44⟩,⟨5,-3,8,40⟩,⟨5,-3,9,43⟩,⟨5,-3,10,41⟩,⟨5,-3,11,42⟩,⟨5,-2,0,35⟩,⟨5,-2,1,26⟩,⟨5,-2,2,27⟩,⟨5,-2,3,34⟩,⟨5,-2,4,28⟩,⟨5,-2,5,34⟩,⟨5,-2,6,28⟩,⟨5,-2,7,33⟩,⟨5,-2,8,29⟩,⟨5,-2,9,32⟩,⟨5,-2,10,30⟩,⟨5,-2,11,31⟩,⟨6,-3,0,47⟩,⟨6,-3,1,38⟩,⟨6,-3,2,39⟩,⟨6,-3,3,46⟩,⟨6,-3,4,40⟩,⟨6,-3,5,46⟩,⟨6,-3,6,40⟩,⟨6,-3,7,45⟩,⟨6,-3,8,41⟩,⟨6,-3,9,44⟩,⟨6,-3,10,42⟩,⟨6,-3,11,43⟩]⟩,
⟨2,2,0,2,1,[(1,-2,1),(0,2,1)],1,-2,1,2,0,2,1,2,2,12,6,1,274968567181719883245071720320672926703512213425724017535165604392634801044260774592121632775679715055420000295829104654839257274663993332565549094297423370012533083132556904042713392521192152323910619669420065650971501561035908196903348059829862865904353955922358563904153447491831124564027648074723503838248805765482949781809984105784581715829766535080600312419425627494799959662372611865604429892321818144513581752090877297570497297873623864479579615515323969239702862578626307659183480139038124100963631479736760127514865179928333258680038976725284753673675991556610401458297843136297768266705828147773618701548823545363292514882192616293739497524611144847707247781888080025385810181780629308145571052699944958142346294016003989958279732430199845333331667226072050958932800133079617779757811391672922781025898248298189908767158810189452335479346663452731503576231233210891564394997755164924576884387971314889193202863582675983036939390174054592643355142680525818881804623049955927943875612753608918516232547517542128688499460061381345073538337161815550660502769123360691958234019027462166934870279126278764729997508592385094371357810980168770833619892243481553080294495081261494542024025910863726933756839700893320956861315425566804347999342874947108852777485548356338769499883700059513318661285469800945347078494544101434677447437384123540463056841630573880349951919333242372955618583988268114797124391294944983245571800318500252168690212517172465976749057536530467813756567770341949964978888105150022634279574123986052696690927879418674524124132795103852374462284959238783656894219776376166579780243164831829488683464158093377172119385893173178940903722663602394094326817290984978451815228390234858746666636877830,12049383993025995602527447724522713083572260746784616569418775793906548669301590908193153050849238545484486136210018512704606319847884878517965256980208117775323716599103026741989083493079736114538038740399732484193739407727871381671352670864093316144773498834315073098719796243702586267353889728060939767814352990863431230664997859737683728251662533466976404807615941827469064437418133174055169539606482256150476316575370346574188550,[⟨3,1,0,4⟩,⟨3,1,1,14⟩,⟨3,1,2,13⟩,⟨3,1,3,5⟩,⟨3,1,4,12⟩,⟨3,1,5,6⟩,⟨3,1,6,11⟩,⟨3,1,7,7⟩,⟨3,1,8,10⟩,⟨3,1,9,8⟩,⟨3,1,10,10⟩,⟨3,1,11,9⟩,⟨4,1,0,5⟩,⟨4,1,1,15⟩,⟨4,1,2,14⟩,⟨4,1,3,6⟩,⟨4,1,4,13⟩,⟨4,1,5,7⟩,⟨4,1,6,12⟩,⟨4,1,7,8⟩,⟨4,1,8,11⟩,⟨4,1,9,9⟩,⟨4,1,10,11⟩,⟨4,1,11,10⟩]⟩,
⟨0,0,0,0,0,[(1,1,1),(-1,2,1),(-1,-1,-1),(1,-2,-2)],0,0,0,0,0,0,0,0,0,0,0,0,122326980881548684647651497548256159381493296110381547649393842966313465997320008672702502561882775482043316309590528836346328906136802847020850593744740364889640294344809703852937226210230920154310644382155489287,589049995971092908461211660224990070697920547514843156,[⟨0,1,0,3⟩,⟨0,1,1,13⟩,⟨0,1,2,12⟩,⟨0,1,3,4⟩,⟨0,1,4,11⟩,⟨0,1,5,4⟩,⟨0,1,6,10⟩,⟨0,1,7,5⟩,⟨0,1,8,9⟩,⟨0,1,9,6⟩,⟨0,1,10,8⟩,⟨0,1,11,7⟩]⟩,
⟨1,2,1,0,0,[(1,1,2),(-1,2,1),(1,-2,-2)],1,1,2,3,0,0,0,0,12,0,0,0,5011372402137183643799043901062467292060554256179359364278767503034109228427531518089376992988386080172805746252372472699693260208581741311510677153647536803899415783283300842270244385329625462973062818880003026536371669748777950363016243834036495630821606719043662260097239596359881796629251067154213067389043814198294289785450974742416354510225984925737815129079675778887454447890029350339297419522659667253176473476586350885620966757846038864897206205500651725014860365551892694878920790561812349480588460645399046158501562518771398474426808150113011408700165021183173215757262853139691199751491430046999111756860860276238362001127245810302810979813673791106117598424914084299114434614106461822712519717751974783609408464740160560672571342170169649080359617852609858357588113915661228185555221960285191738973246441805511286606843251882547873920549404622867,2184916725159809151205096086126028946704594467364019503477379691558942838856956913326662608036496061334927809040084658365336183872997602498040491375706356703891681260348184884987516866461463272289503772045913089048608,[⟨1,1,0,2⟩,⟨1,1,1,13⟩,⟨1,1,2,12⟩,⟨1,1,3,3⟩,⟨1,1,4,11⟩,⟨1,1,5,4⟩,⟨1,1,6,10⟩,⟨1,1,7,5⟩,⟨1,1,8,9⟩,⟨1,1,9,6⟩,⟨1,1,10,8⟩,⟨1,1,11,7⟩,⟨2,2,0,14⟩,⟨2,2,1,25⟩,⟨2,2,2,24⟩,⟨2,2,3,15⟩,⟨2,2,4,23⟩,⟨2,2,5,16⟩,⟨2,2,6,22⟩,⟨2,2,7,17⟩,⟨2,2,8,21⟩,⟨2,2,9,18⟩,⟨2,2,10,20⟩,⟨2,2,11,19⟩]⟩,
⟨1,-1,1,0,0,[(-1,2,3),(1,1,1),(-1,-1,-1)],-1,2,3,3,0,0,0,0,12,0,0,0,165611905966113167347229935966088779198962018876051365140336297339781214954944547587524212783221064801078395218992658536871688909059580107609202758223296619008978657176139736883445023187405410241053590555844463624653397639227976595497426484200429252987643168472047568173339401522175926021946130396597437753330976005973900540123694797472554400277024300013923247689773752048032993268225946340088409235260757833082646442354442248,902877617646534723872009163075257874145052419930675850450162842813575867770835187776220068135035082690461718,[⟨-1,2,0,15⟩,⟨-1,2,1,25⟩,⟨-1,2,2,24⟩,⟨-1,2,3,16⟩,⟨-1,2,4,23⟩,⟨-1,2,5,16⟩,⟨-1,2,6,22⟩,⟨-1,2,7,17⟩,⟨-1,2,8,21⟩,⟨-1,2,9,18⟩,⟨-1,2,10,20⟩,⟨-1,2,11,19⟩]⟩,
⟨2,2,1,-1,1,[(1,1,2),(-1,2,3)],1,1,2,3,-1,2,3,3,12,12,1,1,257241149168452244332374775954098048277644344606790221624600919310213224902405832987772559467487142864216453372782291359024194208125164557170914306603572266680287327165621360882986702808840991422087463900609461938399738254566039936215295598789291472592900474540974073751601430849741529906227175435724315911364194469734808981356487465861993164458681179042454366506657039187150118737572844696860036937497259341102974758791575870862246855298190575303882278621215830023693991897393195269680412239040702400589467623438422622330088936308486172798759902104355983613814049647363707784913181765637971921354478811961236415710307124666257929400743742499772766270797312461703186729226134891150446996828443319989426932991212305935667038954451881618988629561619462767905102189043464742329337342542396676511995143478375974142922595423045851010411487731892070421403787928609712127693709936034853846611394915908137193177756764734381063381968831186670816312201075844790780630069316694672748916111635567164468791984814679887128923976942535685807430431230563855413516005642603230666754480570024764873868139552614845133941599908891208785334385246862324521359425025570776636527624343331210478477631361677467200704483431097556896103155449969846959898561277610977441648077276071885441179379407463441454104771364638470344650834867075788452189808702937506367574966054335304004540991667686971423264632329108082423092786481699288235985996413060216499745279785656932401891907735600623534389549367781463342133524885868112982912238187832264052859307977000241394486048066089333973950790946193922757929132629876852580475849893510022698620107424188798067771670481500884222875150041909440927162215762407184152743058532328654045623940886058395053834562677486892518608301211458521781371170057234602290414239649812717477329410266368211865579903218008564767064885219670933686858964883601852055178864672047222205579890745297507002136374502538309025374612513675372057481622905832568633303608497623446467351285809885320690389619429086277573804127322264217900316254354236515150386938382380647963090567555163399561272619351412306132843036215695794331134889903555585338545593586125734945889054156866349545105047365680437670123534618181708052529623530099499773693183032920146677995581247221340471977612056961271000828290289523499596336163927846570868448197939176485999462780957072011151783499089577185345683438754784181650429798163022443980329899167020416793792066431059249359413903478324766214956193373070986243136387021927769821181783859502759097327201471908582734855444202274328067655975521407211475072518332712501539282822979605,68447156325822657576359215279854296189507572665553261908092710827788199515454885598610315507722502156847085134349500352318592687473473772811152388001595449296388343898661654520988116064054910779777568621173678489746135468844941098079044416824037516698763728895156807281700319966344186703852275545897703936223169134351025508707711532861039847031944095952856338812140884475345449491901304325655558538652481305533716980122070515719865587192089479963381188043068744879670539555737719345650350275188528107896344217867398343983640009889967882216258910652216068069617983839789259391248951398823530225130815434006337623147268541577649743973581980336484188199,[⟨0,2,0,14⟩,⟨0,2,1,25⟩,⟨0,2,2,24⟩,⟨0,2,3,15⟩,⟨0,2,4,23⟩,⟨0,2,5,16⟩,⟨0,2,6,22⟩,⟨0,2,7,17⟩,⟨0,2,8,21⟩,⟨0,2,9,18⟩,⟨0,2,10,20⟩,⟨0,2,11,19⟩,⟨1,2,0,14⟩,⟨1,2,1,25⟩,⟨1,2,2,24⟩,⟨1,2,3,15⟩,⟨1,2,4,23⟩,⟨1,2,5,16⟩,⟨1,2,6,22⟩,⟨1,2,7,17⟩,⟨1,2,8,21⟩,⟨1,2,9,18⟩,⟨1,2,10,20⟩,⟨1,2,11,19⟩,⟨1,3,0,26⟩,⟨1,3,1,37⟩,⟨1,3,2,36⟩,⟨1,3,3,27⟩,⟨1,3,4,35⟩,⟨1,3,5,28⟩,⟨1,3,6,34⟩,⟨1,3,7,29⟩,⟨1,3,8,33⟩,⟨1,3,9,30⟩,⟨1,3,10,32⟩,⟨1,3,11,31⟩]⟩,
⟨0,0,0,0,0,[(0,2,1),(-1,-1,1),(0,-2,-2),(1,1,-1)],0,0,0,0,0,0,0,0,0,0,0,0,118085386388214952653919878227637411720389933068379763853166691809559393956496974029336872461219432881632830385333983527561985525591644550878547735594180982171794339144438628363465874323281437637980823050591957401,589242851388501676652758662311125125155711442222284807,[⟨-2,1,0,5⟩,⟨-2,1,1,14⟩,⟨-2,1,2,13⟩,⟨-2,1,3,6⟩,⟨-2,1,4,12⟩,⟨-2,1,5,6⟩,⟨-2,1,6,12⟩,⟨-2,1,7,7⟩,⟨-2,1,8,11⟩,⟨-2,1,9,8⟩,⟨-2,1,10,10⟩,⟨-2,1,11,9⟩]⟩,
⟨1,-1,1,0,0,[(0,2,3),(-1,-1,1),(1,1,-1)],0,2,3,2,0,0,0,0,12,0,0,0,159412540772894928098892524882406562862876413481631019382445373802127618340319164610224736123949870740017932266245206312984481180014245305361240098468831751336305100767451271161328506283735304041679263814668926855510973161771588142777732769815459525759168438589411352787859102101978850081691196970875069305332622495558014421373665312810307638586626969753189391769895601366100845696748787191794214776593874005459005547285684634,903092639973946828286797794535787123201777588213576273884729155542340098135783412117864827537396603900133384,[⟨-3,2,0,17⟩,⟨-3,2,1,26⟩,⟨-3,2,2,25⟩,⟨-3,2,3,18⟩,⟨-3,2,4,24⟩,⟨-3,2,5,18⟩,⟨-3,2,6,24⟩,⟨-3,2,7,19⟩,⟨-3,2,8,23⟩,⟨-3,2,9,20⟩,⟨-3,2,10,22⟩,⟨-3,2,11,21⟩]⟩,
⟨1,-2,0,0,0,[(-1,-1,2),(0,2,1),(0,-2,-2)],-1,-1,2,2,0,0,0,0,2,0,0,0,5078722667730588078128818283695553564737260670300720734270482851688193361132759717672681390653172575209257788274860626475820716517299690079406969277092124155661708704707245888631033986516840853870790987101383403765834449871782924719399239392950638408689380772351721471472672221578809172819644465606430070218340702091547671951515838371713336774712052167238293872083353010193389259327380783787638745820359592700376848974790066871182710832947224570071422305690616288062423235151452216919566962162801876181346934606999045695520095316001660863983761123198547031399260506382729996017599859263950043765165251570965550217198655184000758969593762119609185724462953533846422087046609768711943313923686194852409529272984665738383275415291929023610666656556610811235980652545536756822511406684058747457524003652394607218436037948015274698906317023323832240066657743638937,2185758373166008162452960867228994435701873090510008799357834064604800550549468068951045918220608530514429305856649408646359548555042544344114363409462110266890464449376653741463599447084151412563092542441959361118617,[⟨-4,1,0,7⟩,⟨-4,1,1,16⟩,⟨-4,1,2,15⟩,⟨-4,1,3,8⟩,⟨-4,1,4,14⟩,⟨-4,1,5,8⟩,⟨-4,1,6,14⟩,⟨-4,1,7,9⟩,⟨-4,1,8,13⟩,⟨-4,1,9,10⟩,⟨-4,1,10,12⟩,⟨-4,1,11,11⟩,⟨-3,1,0,6⟩,⟨-3,1,1,15⟩,⟨-3,1,2,14⟩,⟨-3,1,3,7⟩,⟨-3,1,4,13⟩,⟨-3,1,5,7⟩,⟨-3,1,6,13⟩,⟨-3,1,7,8⟩,⟨-3,1,8,12⟩,⟨-3,1,9,9⟩,⟨-3,1,10,11⟩,⟨-3,1,11,10⟩]⟩,
⟨2,-1,1,-2,0,[(0,2,3),(-1,-1,2)],0,2,3,2,-1,-1,2,2,12,2,1,6,280913833410571108859127561601796632399200286333189148875143357789017800941879198019821798000246382155087994249542236166178605294671619301905080300027534987578435603370328722458933104470825111284893310428143909908203385853472125829392266948586342597455542911213052274463372406933966944089749079386482585810955213703565772432684921473058060812804225989760071995075936569831692431191082283833254126952855049874935227951506604380322476056065196993577168858873600015119196039567088918225445503832567639369778241131015300292130963479911147133039096554739099033142291038863379373393249237856937284261432251280893241869520883178991964256082356872185299678160625068063551080377165522750383665581137169409160450481334550067930668269281047539114445895204605430814656352552732507651428984984264576990002081804871831159646286570272640194875372491986348106034670849901591099515214840032027742894623452081717867045346884456711587388459329935207016370542957360788914656814402879516167309323520887670125423894518738301086038286689199677608966380994353967576935223372446097015948296135924392047223605499238258882304061651612949555304802507519489919362197798876538476913312188916880295125805401514388139294800925396148368214744019494095939272750326308761054873761615539827662128442803535546339501537856903170190367432385394380254375739696358448451172435862747175122544113790852137295434202581214706010086112463344882052139321314831270141110035532785307572475504347657199360980424685063112310640896776974740980274733592134406596709676827083889119741773492599369100246411687846326439655773151915626443734030564239541657273746732287891372371633884901247992475771996273010563739358373009324803387564932379182531072680208080109946441549062554,12056811568302941813192764103898048363386165801788423371075406727029722519540675134758885218449951291113819053324085776432032326253827628515309375662513639663235098018157610009757998122550118401842636155992687566270449178791528501949787269682999286689742277621440965678612347850457364373208558035327249688998055025402552776589890617333865386298653152749417545269430494367479838733544197704754087766452886951530015537524993685317288346,[⟨-5,2,0,19⟩,⟨-5,2,1,28⟩,⟨-5,2,2,27⟩,⟨-5,2,3,20⟩,⟨-5,2,4,26⟩,⟨-5,2,5,20⟩,⟨-5,2,6,26⟩,⟨-5,2,7,21⟩,⟨-5,2,8,25⟩,⟨-5,2,9,22⟩,⟨-5,2,10,24⟩,⟨-5,2,11,23⟩,⟨-4,2,0,18⟩,⟨-4,2,1,27⟩,⟨-4,2,2,26⟩,⟨-4,2,3,19⟩,⟨-4,2,4,25⟩,⟨-4,2,5,19⟩,⟨-4,2,6,25⟩,⟨-4,2,7,20⟩,⟨-4,2,8,24⟩,⟨-4,2,9,21⟩,⟨-4,2,10,23⟩,⟨-4,2,11,22⟩]⟩,
⟨2,-2,0,-2,-1,[(-1,2,1),(0,-2,1)],-1,2,1,2,0,-2,1,2,2,12,6,1,281652275626887298138850396223982279479316414142457457583896609248413841013077131058813238404831969114476199397655092252392985989358048959155545466453048790856177343817918516444539306578931800753208907523694180270822735118838846519011048092858228963853538952209716271360944094275209899894175480679501765245052532518527448552766518210136466417931928852092381829123232066432203399776232607915461647155007141742102121858711213835420346519556182372075359840971735737969588203501774102382629468064963017784401723721625799412170226371735894415629688139701449841653032058573397022813169628454984885503236578420006599474216315925674587141019001001967041405568732611185914662989622982207337517415332983877128066817480200671398301537607372802418851437449202414168984976720229765717076888342985648623937138244081432576470677334654253603391198259554226372820589185614173346029949563511053054365110995634537318194202210829771186333415224688933592305381978944853572805265479934746095364981872797642878671415873502099420175791989686800003767869055103680249541390513563553346512260758673571713159617790063498545843465227801873243774900921377046948003206408666435387131692158617625078193795616665130806492104212309234493050209359099217906008632124596905656709819159368701478420365988822374040810593304824537114263261256327204413316603638691266986883101163215697402569715184040134094758964886399992681321536821836048278888156717611933603703380983423762477629645442009585045493857039610814030418022470296149940705101455360651005477325883213406633514363969123244293235234914842908820369087142268764300323310989768159229781940439646372727955117575590896474474619245839606580613088421720988324514384980448527025977050669818193759498961269147,15890368858116806495193298783989378035756852839740108571133434114451902469856514649981458211207065969975480175729732764423630520320074684417865422768814554907810512889227480719465115478851854519681829313928794319386617970720630321995022633470133256177100150095189072253976174293472401731049544286139220573169847788925060180924293962968205433755719355138641070915840182088501972783122041760290415744751173243878795877955223843458875803,[⟨-4,-1,0,23⟩,⟨-4,-1,1,13⟩,⟨-4,-1,2,14⟩,⟨-4,-1,3,22⟩,⟨-4,-1,4,15⟩,⟨-4,-1,5,21⟩,⟨-4,-1,6,16⟩,⟨-4,-1,7,20⟩,⟨-4,-1,8,17⟩,⟨-4,-1,9,19⟩,⟨-4,-1,10,17⟩,⟨-4,-1,11,18⟩,⟨-3,-1,0,22⟩,⟨-3,-1,1,12⟩,⟨-3,-1,2,13⟩,⟨-3,-1,3,21⟩,⟨-3,-1,4,14⟩,⟨-3,-1,5,20⟩,⟨-3,-1,6,15⟩,⟨-3,-1,7,19⟩,⟨-3,-1,8,16⟩,⟨-3,-1,9,18⟩,⟨-3,-1,10,16⟩,⟨-3,-1,11,17⟩]⟩]

noncomputable def cfg : GalCert.Cfg 12 := ⟨adjL, (0, 0, 2), 24, regsData, 0, 2⟩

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
theorem hV : cfg.vbound 69 = true := by decide +kernel

def aZ : ℕ → ℤ
  | 0 => 1
  | n + 1 => ((GalCert.ball adjL (0, 0, 2) (n + 1)).card : ℤ) - (GalCert.ball adjL (0, 0, 2) n).card

theorem ha (n : ℕ) (hn : 1 ≤ n) : aZ n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact GalCert.Cfg.card_step hc k

set_option maxRecDepth 100000 in
def Avals : List ℕ := [1,4,9,13,19,23,27,31,35,41,45,50,54,58,63,67,73,77,81,85,89,95,99,104,108,112,117,121,127,131,135,139,143,149,153,158,162,166,171,175,181,185,189,193,197,203,207,212,216,220,225,229,235,239,243,247,251,257,261,266,270,274,279,283,289,293,297,301,305,311,315,320,324,328,333,337,343,347,351,355,359,365,369,374,378,382,387,391,397,401,405,409,413,419,423,428,432,436,441,445,451,455,459,463,467,473,477,482,486,490,495,499,505,509,513,517,521,527,531,536,540,544,549,553,559,563,567,571,575]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA0 : (List.range' 0 4).map cfg.Af = [1,4,9,13] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA1 : (List.range' 4 4).map cfg.Af = [19,23,27,31] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA2 : (List.range' 8 4).map cfg.Af = [35,41,45,50] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA3 : (List.range' 12 4).map cfg.Af = [54,58,63,67] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA4 : (List.range' 16 4).map cfg.Af = [73,77,81,85] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA5 : (List.range' 20 4).map cfg.Af = [89,95,99,104] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA6 : (List.range' 24 4).map cfg.Af = [108,112,117,121] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA7 : (List.range' 28 4).map cfg.Af = [127,131,135,139] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA8 : (List.range' 32 4).map cfg.Af = [143,149,153,158] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA9 : (List.range' 36 4).map cfg.Af = [162,166,171,175] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA10 : (List.range' 40 4).map cfg.Af = [181,185,189,193] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA11 : (List.range' 44 4).map cfg.Af = [197,203,207,212] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA12 : (List.range' 48 4).map cfg.Af = [216,220,225,229] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA13 : (List.range' 52 4).map cfg.Af = [235,239,243,247] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA14 : (List.range' 56 4).map cfg.Af = [251,257,261,266] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA15 : (List.range' 60 4).map cfg.Af = [270,274,279,283] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA16 : (List.range' 64 4).map cfg.Af = [289,293,297,301] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA17 : (List.range' 68 4).map cfg.Af = [305,311,315,320] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA18 : (List.range' 72 4).map cfg.Af = [324,328,333,337] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA19 : (List.range' 76 4).map cfg.Af = [343,347,351,355] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA20 : (List.range' 80 4).map cfg.Af = [359,365,369,374] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA21 : (List.range' 84 4).map cfg.Af = [378,382,387,391] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA22 : (List.range' 88 4).map cfg.Af = [397,401,405,409] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA23 : (List.range' 92 4).map cfg.Af = [413,419,423,428] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA24 : (List.range' 96 4).map cfg.Af = [432,436,441,445] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA25 : (List.range' 100 4).map cfg.Af = [451,455,459,463] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA26 : (List.range' 104 4).map cfg.Af = [467,473,477,482] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA27 : (List.range' 108 4).map cfg.Af = [486,490,495,499] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA28 : (List.range' 112 4).map cfg.Af = [505,509,513,517] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA29 : (List.range' 116 4).map cfg.Af = [521,527,531,536] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA30 : (List.range' 120 4).map cfg.Af = [540,544,549,553] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA31 : (List.range' 124 4).map cfg.Af = [559,563,567,571] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA32 : (List.range' 128 1).map cfg.Af = [575] := by decide +kernel

set_option maxRecDepth 100000 in
theorem hAv : (List.range 129).map cfg.Af = Avals := by
  rw [List.range_eq_range']
  exact GalCert.Cfg.rmap_app cfg.Af 0 4 125 hA0 (GalCert.Cfg.rmap_app cfg.Af 4 4 121 hA1 (GalCert.Cfg.rmap_app cfg.Af 8 4 117 hA2 (GalCert.Cfg.rmap_app cfg.Af 12 4 113 hA3 (GalCert.Cfg.rmap_app cfg.Af 16 4 109 hA4 (GalCert.Cfg.rmap_app cfg.Af 20 4 105 hA5 (GalCert.Cfg.rmap_app cfg.Af 24 4 101 hA6 (GalCert.Cfg.rmap_app cfg.Af 28 4 97 hA7 (GalCert.Cfg.rmap_app cfg.Af 32 4 93 hA8 (GalCert.Cfg.rmap_app cfg.Af 36 4 89 hA9 (GalCert.Cfg.rmap_app cfg.Af 40 4 85 hA10 (GalCert.Cfg.rmap_app cfg.Af 44 4 81 hA11 (GalCert.Cfg.rmap_app cfg.Af 48 4 77 hA12 (GalCert.Cfg.rmap_app cfg.Af 52 4 73 hA13 (GalCert.Cfg.rmap_app cfg.Af 56 4 69 hA14 (GalCert.Cfg.rmap_app cfg.Af 60 4 65 hA15 (GalCert.Cfg.rmap_app cfg.Af 64 4 61 hA16 (GalCert.Cfg.rmap_app cfg.Af 68 4 57 hA17 (GalCert.Cfg.rmap_app cfg.Af 72 4 53 hA18 (GalCert.Cfg.rmap_app cfg.Af 76 4 49 hA19 (GalCert.Cfg.rmap_app cfg.Af 80 4 45 hA20 (GalCert.Cfg.rmap_app cfg.Af 84 4 41 hA21 (GalCert.Cfg.rmap_app cfg.Af 88 4 37 hA22 (GalCert.Cfg.rmap_app cfg.Af 92 4 33 hA23 (GalCert.Cfg.rmap_app cfg.Af 96 4 29 hA24 (GalCert.Cfg.rmap_app cfg.Af 100 4 25 hA25 (GalCert.Cfg.rmap_app cfg.Af 104 4 21 hA26 (GalCert.Cfg.rmap_app cfg.Af 108 4 17 hA27 (GalCert.Cfg.rmap_app cfg.Af 112 4 13 hA28 (GalCert.Cfg.rmap_app cfg.Af 116 4 9 hA29 (GalCert.Cfg.rmap_app cfg.Af 120 4 5 hA30 (GalCert.Cfg.rmap_app cfg.Af 124 4 1 hA31 (hA32))))))))))))))))))))))))))))))))

set_option maxHeartbeats 0 in
theorem hrec : ∀ k, (([(1, 11), (-3, 10), (4, 9), (-3, 8), (1, 7), (1, 5), (-3, 4), (4, 3), (-3, 2), (1, 1)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide)
    (GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 0 in
theorem hgfw : ∀ n < 69 + 2 * cfg.L, ((GalCert.csOf [1, -3, 4, -3, 1, 0, 1, -3, 4, -3, 1] 11).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem hsmall : ∀ n < 11, GalCert.conv aZ [1, -3, 4, -3, 1, 0, 1, -3, 4, -3, 1] n = ([1, 1, 1, -1, 5, -5, 5, -1, 1, 1, 1] : List ℤ).getD n 0 := by
  have e : aZ = fun n => if n = 0 then 1 else if n < 129 then (Avals.getD n 0 : ℤ) else (cfg.A n : ℤ) := by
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

theorem hrecZ : ∀ n : ℕ, 10 < n → aZ n = 3 * aZ (n - 1) - 4 * aZ (n - 2) + 3 * aZ (n - 3) - aZ (n - 4) - aZ (n - 6) + 3 * aZ (n - 7) - 4 * aZ (n - 8) + 3 * aZ (n - 9) - aZ (n - 10) := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 11 := ⟨n - 11, by omega⟩
  have h := hrec k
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
    ha (k + 11) (by omega),
    ha (k + 10) (by omega),
    ha (k + 9) (by omega),
    ha (k + 8) (by omega),
    ha (k + 7) (by omega),
    ha (k + 5) (by omega),
    ha (k + 4) (by omega),
    ha (k + 3) (by omega),
    ha (k + 2) (by omega),
    ha (k + 1) (by omega)]
  linarith

open PowerSeries in
theorem hgfZ : PowerSeries.mk aZ * (((X - 1) ^ 2 * (X ^ 2 + 1) * (X ^ 2 - X + 1) * (X ^ 4 - X ^ 2 + 1)) : PowerSeries ℤ) = (X ^ 10 + X ^ 9 + X ^ 8 - X ^ 7 + 5 * X ^ 6 - 5 * X ^ 5 + 5 * X ^ 4 - X ^ 3 + X ^ 2 + X + 1 : PowerSeries ℤ) := by
  have hD : (((X - 1) ^ 2 * (X ^ 2 + 1) * (X ^ 2 - X + 1) * (X ^ 4 - X ^ 2 + 1)) : PowerSeries ℤ) = GalCert.polyOf [1, -3, 4, -3, 1, 0, 1, -3, 4, -3, 1] := by
    simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
  have hP : (X ^ 10 + X ^ 9 + X ^ 8 - X ^ 7 + 5 * X ^ 6 - 5 * X ^ 5 + 5 * X ^ 4 - X ^ 3 + X ^ 2 + X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 1, 1, -1, 5, -5, 5, -1, 1, 1, 1] := by
    simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
  rw [hD, hP]
  exact GalCert.Cfg.gf_from hc hV aZ ha _ _ 11 (by decide) (by decide) hgfw hsmall

theorem hpx : SGBridge.pathOk adjL (0, 0, 2) [(1, 0, 2)] (1, 0, 2) = true := by decide +kernel

theorem hpy : SGBridge.pathOk adjL (0, 0, 2) [(0, 0, 1), (1, 1, 0), (1, 1, 3), (0, 1, 5), (0, 1, 7), (0, 1, 9), (0, 1, 11), (0, 1, 10), (0, 1, 8), (0, 1, 6), (0, 1, 4), (0, 1, 2)] (0, 1, 2) = true := by decide +kernel

def clsW : Fin 12 → (ℤ × ℤ) × List (ℤ × ℤ × Fin 12) := ![
  ((1, 1), [(0, 0, 1), (1, 1, 0)]),
  ((0, 0), [(0, 0, 1)]),
  ((0, 0), []),
  ((1, 1), [(0, 0, 1), (1, 1, 0), (1, 1, 3)]),
  ((0, 0), [(0, 0, 4)]),
  ((0, 1), [(0, 0, 1), (1, 1, 0), (1, 1, 3), (0, 1, 5)]),
  ((0, 0), [(0, 0, 4), (0, 0, 6)]),
  ((0, 1), [(0, 0, 1), (1, 1, 0), (1, 1, 3), (0, 1, 5), (0, 1, 7)]),
  ((0, 0), [(0, 0, 4), (0, 0, 6), (0, 0, 8)]),
  ((-1, 0), [(0, 0, 4), (0, 0, 6), (0, 0, 8), (-1, 0, 10), (-1, 0, 11), (-1, 0, 9)]),
  ((-1, 0), [(0, 0, 4), (0, 0, 6), (0, 0, 8), (-1, 0, 10)]),
  ((-1, 0), [(0, 0, 4), (0, 0, 6), (0, 0, 8), (-1, 0, 10), (-1, 0, 11)])]

theorem hpc : ∀ i : Fin 12, SGBridge.pathOk adjL (0, 0, 2) (clsW i).2 ((clsW i).1.1, (clsW i).1.2, i) = true := by
  decide +kernel

theorem hconn : ∀ v, (SimpleGraph.fromRel (SGBridge.Rel E)).Reachable (0, 0, 2) v :=
  SGBridge.connected 2 (SGBridge.reach_of_path hadj _ _ _ hpx) (SGBridge.reach_of_path hadj _ _ _ hpy)
    (fun i => ⟨(clsW i).1, SGBridge.reach_of_path hadj _ _ _ (hpc i)⟩)

theorem hbr : ∀ n, (a n : ℤ) = aZ n
  | 0 => by
    have h := SGBridge.ncard_zero hadj hconn
    exact congrArg (fun k : ℕ => (k : ℤ)) h
  | k + 1 => SGBridge.ncard_succ hadj hconn k

end P312969

open PowerSeries OMA.S_oeis_a312969 in
theorem OMA.solution : type_of% @OMA.S_oeis_a312969.main := by
  refine ⟨?_, ?_⟩
  · have hm : PowerSeries.mk (fun n => (a n : ℚ)) = PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk P312969.aZ) := by
      ext n
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_map, PowerSeries.coeff_mk, ← P312969.hbr n]
      simp
    have hD : (((X - 1) ^ 2 * (X ^ 2 + 1) * (X ^ 2 - X + 1) * (X ^ 4 - X ^ 2 + 1)) : PowerSeries ℚ) = PowerSeries.map (Int.castRingHom ℚ) (((X - 1) ^ 2 * (X ^ 2 + 1) * (X ^ 2 - X + 1) * (X ^ 4 - X ^ 2 + 1)) : PowerSeries ℤ) := by
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, PowerSeries.map_X, map_one, map_ofNat]
    have hN : (X ^ 10 + X ^ 9 + X ^ 8 - X ^ 7 + 5 * X ^ 6 - 5 * X ^ 5 + 5 * X ^ 4 - X ^ 3 + X ^ 2 + X + 1 : PowerSeries ℚ) = PowerSeries.map (Int.castRingHom ℚ) (X ^ 10 + X ^ 9 + X ^ 8 - X ^ 7 + 5 * X ^ 6 - 5 * X ^ 5 + 5 * X ^ 4 - X ^ 3 + X ^ 2 + X + 1 : PowerSeries ℤ) := by
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, PowerSeries.map_X, map_one, map_ofNat]
    rw [hm, hD, hN, ← map_mul, P312969.hgfZ]
  · intro n hn
    rw [P312969.hbr n, P312969.hbr (n - 1), P312969.hbr (n - 2), P312969.hbr (n - 3), P312969.hbr (n - 4), P312969.hbr (n - 6), P312969.hbr (n - 7), P312969.hbr (n - 8), P312969.hbr (n - 9), P312969.hbr (n - 10)]
    exact P312969.hrecZ n hn
