import OMAStatements.S_oeis_a310374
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


namespace P310374
open OMA.S_oeis_a310374

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 11) := [
⟨0,0,0,0,0,[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)],0,0,0,0,0,0,0,0,0,0,0,0,378510359183468744240902718991964557029571221642700090113436870534146241606381985063009200103488073961636866731081953460780856301576338084779969997877555013041982002375883078782168331532825892917609,17949433557839223146080760105494444615623387390377,[⟨0,0,0,4⟩,⟨0,0,1,6⟩,⟨0,0,2,3⟩,⟨0,0,3,5⟩,⟨0,0,4,2⟩,⟨0,0,5,1⟩,⟨0,0,6,4⟩,⟨0,0,7,0⟩,⟨0,0,8,3⟩,⟨0,0,9,1⟩,⟨0,0,10,2⟩]⟩,
⟨1,-1,-1,0,0,[(1,-1,0),(-1,1,0),(-1,-1,2)],-1,-1,2,2,0,0,0,0,11,0,0,0,1849985658343130164664872800593392572931201046369613903424183702183618380957679170681511441721368452025566065370852850953317852749897683555080105101408849278086708242415566088567436680084054951438389324894085846783343469704657708068271577982492668021929134125552847869973302563501183766501243211514858326442329715883796224914032041745171677522699928953866966716209441655633559599462458271408300410,563984538524187080027645033572782513420253681605634253380988632157903914553537080849778964069949882,[⟨-1,-1,0,15⟩,⟨-1,-1,1,6⟩,⟨-1,-1,2,14⟩,⟨-1,-1,3,7⟩,⟨-1,-1,4,13⟩,⟨-1,-1,5,12⟩,⟨-1,-1,6,7⟩,⟨-1,-1,7,11⟩,⟨-1,-1,8,8⟩,⟨-1,-1,9,10⟩,⟨-1,-1,10,9⟩]⟩,
⟨0,0,0,0,0,[(1,2,0),(-1,-2,0),(2,-1,1),(-2,1,-5)],0,0,0,0,0,0,0,0,0,0,0,0,390193058829234760522332245002229766346523805018407354153384605548741593972729759087494360140915935809084292939573125196505003368065262621737822414395645306477002595402442218796997184634111427657740,23858422126487185585333681171082381186490579689548,[⟨2,-1,0,15⟩,⟨2,-1,1,6⟩,⟨2,-1,2,14⟩,⟨2,-1,3,7⟩,⟨2,-1,4,13⟩,⟨2,-1,5,12⟩,⟨2,-1,6,8⟩,⟨2,-1,7,11⟩,⟨2,-1,8,9⟩,⟨2,-1,9,10⟩,⟨2,-1,10,10⟩]⟩,
⟨1,4,-2,0,0,[(1,2,0),(-1,-2,0),(2,-1,10)],2,-1,10,10,0,0,0,0,22,0,0,0,87880270021720913639464915941991904947089163093113706900928142837559935944911592670252968115357643862921499706828884331658952135679328252401511847322736827911175157109514886869938776362376476788997719228780189131043860518545392117816323489856607912109482821815511545334735980471412671720895195307803780173655738393242831834263022580150037058073780753509268475797413798210376758554392376059591519010422339255727607994002937010926097194942580869906960974349493815072595030415262407965273753262164739866713734132202156839840421614887668887404122567720707832981356681720463585603351880676962634589382299272344977306437956445401545497208904044542465974413060202746196890181488321289211481675321552863119008821793791882044788518652844108706410363717585805157232703669783190401677979984584597923348844,2440578715648210143242910318595008925000619099508778742195372431848168852888058809919210882822836812393502184245700351429998628644957716129407494368059575837236804746134561639783816881633412123074988,[⟨4,-2,0,26⟩,⟨4,-2,1,17⟩,⟨4,-2,2,25⟩,⟨4,-2,3,18⟩,⟨4,-2,4,24⟩,⟨4,-2,5,23⟩,⟨4,-2,6,19⟩,⟨4,-2,7,22⟩,⟨4,-2,8,20⟩,⟨4,-2,9,21⟩,⟨4,-2,10,21⟩,⟨6,-3,0,37⟩,⟨6,-3,1,28⟩,⟨6,-3,2,36⟩,⟨6,-3,3,29⟩,⟨6,-3,4,35⟩,⟨6,-3,5,34⟩,⟨6,-3,6,30⟩,⟨6,-3,7,33⟩,⟨6,-3,8,31⟩,⟨6,-3,9,32⟩,⟨6,-3,10,32⟩]⟩,
⟨0,0,0,0,0,[(0,1,0),(0,-1,0),(1,0,1),(-1,0,-2)],0,0,0,0,0,0,0,0,0,0,0,0,1816407637813283586484222866243696615090820983169051739602003259741197733242022363533690374736601422122876422775521395897790384637480629046893970192306710311025738908934638834856207777835499582269160925805187668579614204428693322788926665291549149614559224119616517639689699110006490386593270928677420334664948439521576959014980652655916139164936120706715969512957709863972447554593367674440646656,1115286201522221772503248570770925262394693378899414419224262822181887028148923437933311483580653632,[⟨1,0,0,4⟩,⟨1,0,1,6⟩,⟨1,0,2,4⟩,⟨1,0,3,5⟩,⟨1,0,4,3⟩,⟨1,0,5,2⟩,⟨1,0,6,5⟩,⟨1,0,7,1⟩,⟨1,0,8,4⟩,⟨1,0,9,2⟩,⟨1,0,10,3⟩,⟨2,0,0,5⟩,⟨2,0,1,7⟩,⟨2,0,2,5⟩,⟨2,0,3,6⟩,⟨2,0,4,4⟩,⟨2,0,5,3⟩,⟨2,0,6,6⟩,⟨2,0,7,2⟩,⟨2,0,8,5⟩,⟨2,0,9,3⟩,⟨2,0,10,4⟩]⟩,
⟨1,2,0,0,0,[(0,1,0),(0,-1,0),(1,0,3)],1,0,3,2,0,0,0,0,2,0,0,0,41573635616792595024684328784610944461426216615071181398113453687100350980060166236985131173703358092085269334817234061506416387017727903297255734333845329447975563833656945374429341159542180297176898511555252091705444423518976162509056973095330802969904194385171672554990755399819978228977113836808840149496719339063855599731441264750349891954652631253137547078046256688035670821139989540978030899308455082262525028532465999251011977111488679988761418412402805623417072167354122263563422165042116767208945667528724423586803040400525028130175804484650157576425438192659722766695168582651937853000683376636888093300431311099508829086827154651053375959823042615081364567390491839339879479536977764203018644640416749955356566184230529472080760383923650938653488917393740527392891529657161551860068,2439556698312956366806537834699710051595303953988969742217344007149118660323212049680095302587866511188020479493819665591322102038290629868235668418725291589690404946745950598081743326634494345261412,[⟨3,0,0,6⟩,⟨3,0,1,8⟩,⟨3,0,2,6⟩,⟨3,0,3,7⟩,⟨3,0,4,5⟩,⟨3,0,5,4⟩,⟨3,0,6,7⟩,⟨3,0,7,3⟩,⟨3,0,8,6⟩,⟨3,0,9,4⟩,⟨3,0,10,5⟩,⟨4,0,0,7⟩,⟨4,0,1,9⟩,⟨4,0,2,7⟩,⟨4,0,3,8⟩,⟨4,0,4,6⟩,⟨4,0,5,5⟩,⟨4,0,6,8⟩,⟨4,0,7,4⟩,⟨4,0,8,7⟩,⟨4,0,9,5⟩,⟨4,0,10,6⟩]⟩,
⟨1,1,1,0,0,[(-1,1,0),(1,-1,0),(1,1,2)],1,1,2,2,0,0,0,0,11,0,0,0,1889109222340182054991740315092912448940035543598162963492392889780882320229248050158466218381954068166230011864079730732788269131291485793537574231662766467933450813655423365091731000143678020246904499951764829256657362139585475158290657209190640854506981201589147926401233551462925012543340591181579562352192982646340508744524185106150226359517189080027295297089740043964612865155769355401768979,839869033196380088604840557776169297854225123257867648859578197358803754183932736727990933703434276,[⟨1,1,0,7⟩,⟨1,1,1,17⟩,⟨1,1,2,9⟩,⟨1,1,3,16⟩,⟨1,1,4,10⟩,⟨1,1,5,10⟩,⟨1,1,6,15⟩,⟨1,1,7,11⟩,⟨1,1,8,14⟩,⟨1,1,9,12⟩,⟨1,1,10,13⟩]⟩,
⟨0,0,0,0,0,[(-1,-2,0),(1,2,0),(-2,1,1),(2,-1,-5)],0,0,0,0,0,0,0,0,0,0,0,0,808433701510064623447456916980441221300317088162147849994754826211845035955205366968927343293176412537643085456057316543881061832654203421788214570726984259715701619805192266733725766152037928886294,17959424596590975457211569700314810623145345785897,[⟨-2,1,0,8⟩,⟨-2,1,1,17⟩,⟨-2,1,2,8⟩,⟨-2,1,3,16⟩,⟨-2,1,4,9⟩,⟨-2,1,5,10⟩,⟨-2,1,6,15⟩,⟨-2,1,7,11⟩,⟨-2,1,8,14⟩,⟨-2,1,9,12⟩,⟨-2,1,10,13⟩]⟩,
⟨1,-4,2,0,0,[(-1,-2,0),(1,2,0),(-2,1,10)],-2,1,10,10,0,0,0,0,22,0,0,0,43492418810366974268878040976084449199061954801377352276805837410239413783245233096035558696136013038629118160633619718690804960998532953002047906192339652038593958265017928140471997119884069148631544141947777377696084529326862955594572191370913293295486267557515375588626728250910933453141848396599058994800826693129727983414024908057533651718511024599264240478106643518072437447890056434188917993086103240974839936868111722102087479463627621131720726936909468038233668792754673901685698864144019339492899487637052126293508733796700844537938937550019553797491143871315846195285053600950391850135081564794312048485644556677419533572095896728266846957510586075115396740404642547044195504297095774123682061334482208943397144098007100672162121501985015830907342872352321578506941364142907787931671,1888689056196128535678183418645066200446561949603431598344125390151574529018845761548973052315040018833805454495080826383256334402813330708521822397806672457343071642602299522903586912939197070091353,[⟨-6,3,0,30⟩,⟨-6,3,1,39⟩,⟨-6,3,2,30⟩,⟨-6,3,3,38⟩,⟨-6,3,4,31⟩,⟨-6,3,5,32⟩,⟨-6,3,6,37⟩,⟨-6,3,7,33⟩,⟨-6,3,8,36⟩,⟨-6,3,9,34⟩,⟨-6,3,10,35⟩,⟨-4,2,0,19⟩,⟨-4,2,1,28⟩,⟨-4,2,2,19⟩,⟨-4,2,3,27⟩,⟨-4,2,4,20⟩,⟨-4,2,5,21⟩,⟨-4,2,6,26⟩,⟨-4,2,7,22⟩,⟨-4,2,8,25⟩,⟨-4,2,9,23⟩,⟨-4,2,10,24⟩]⟩,
⟨0,0,0,0,0,[(0,-1,0),(0,1,0),(-1,0,1),(1,0,-2)],0,0,0,0,0,0,0,0,0,0,0,0,1788462238289598114109621906104577323919761258884294751662343095845240758957770374913341830308717764117704858256142614194250173826791938214729573268775869563153381000259725851157553675776594972310762325986368979771828264946064784387635294234457797760484088717739364208832136933102951915979177043766589035661477814866284791973553253921641795329117456807918304391984287996767368835190888124319965546,292648103282893531845383503875783372616776923294916923402736307681288645356946551833589285733573034,[⟨-2,0,0,6⟩,⟨-2,0,1,7⟩,⟨-2,0,2,4⟩,⟨-2,0,3,6⟩,⟨-2,0,4,3⟩,⟨-2,0,5,3⟩,⟨-2,0,6,5⟩,⟨-2,0,7,2⟩,⟨-2,0,8,4⟩,⟨-2,0,9,3⟩,⟨-2,0,10,3⟩,⟨-1,0,0,5⟩,⟨-1,0,1,6⟩,⟨-1,0,2,3⟩,⟨-1,0,3,5⟩,⟨-1,0,4,2⟩,⟨-1,0,5,2⟩,⟨-1,0,6,4⟩,⟨-1,0,7,1⟩,⟨-1,0,8,3⟩,⟨-1,0,9,2⟩,⟨-1,0,10,2⟩]⟩,
⟨1,-2,0,0,0,[(0,-1,0),(0,1,0),(-1,0,3)],-1,0,3,2,0,0,0,0,2,0,0,0,42213198792078213707534811661666243335234755379373309883651423620476870194338722782911247961298200638911450226887809604068573863166097612646313662170736212749815932172437983282590116506228885790925771783322351821538620936299098610725683853363227529111466244824375527090679162557777343869953489952997315496588922599902231421562687672237629875818422639601645897010521746100063208151634959034412165391870473859826842086190157144812327137738069397998187840017478229937631580709597100361673030028836615968135459354962015933521394778090734815534520272722673657661981304370791790869905393859530748801223044201013295428397370487041993913980624178788377513013380497972402333310792748687720725851673755205964582323629071315864182050407114726236085225653731062440229925789007248502914180612294209554522474,641535224604684287240857083278931724808993371068529792961133330463676281928464406633626292659138978467306735948726763557934307578560095216645673041504016673313819801350019485633083735621258410533290,[⟨-4,0,0,8⟩,⟨-4,0,1,9⟩,⟨-4,0,2,6⟩,⟨-4,0,3,8⟩,⟨-4,0,4,5⟩,⟨-4,0,5,5⟩,⟨-4,0,6,7⟩,⟨-4,0,7,4⟩,⟨-4,0,8,6⟩,⟨-4,0,9,5⟩,⟨-4,0,10,5⟩,⟨-3,0,0,7⟩,⟨-3,0,1,8⟩,⟨-3,0,2,5⟩,⟨-3,0,3,7⟩,⟨-3,0,4,4⟩,⟨-3,0,5,4⟩,⟨-3,0,6,6⟩,⟨-3,0,7,3⟩,⟨-3,0,8,5⟩,⟨-3,0,9,4⟩,⟨-3,0,10,4⟩]⟩,
⟨1,-1,-1,0,0,[(-2,-4,3),(1,-1,1),(-1,1,-1)],-2,-4,3,6,0,0,0,0,11,0,0,0,1861162455296575229647901921874681479232939237774019381632771789673263259419404791306797092795864740748293043152494143993806087192590482174058632017416787898372041503179486468358120589634499745849836570790180120153904719827439009104900287979024411109927758347293483328363090537880404720555725275638276284996619704197277075633202250950406627067104792144449139353361354430555645884514552853576028161,564652055097909395491212982355453216009386631790826950383569913228452830434877635477078232981872705,[⟨0,-1,0,15⟩,⟨0,-1,1,5⟩,⟨0,-1,2,14⟩,⟨0,-1,3,6⟩,⟨0,-1,4,13⟩,⟨0,-1,5,12⟩,⟨0,-1,6,7⟩,⟨0,-1,7,11⟩,⟨0,-1,8,8⟩,⟨0,-1,9,10⟩,⟨0,-1,10,9⟩]⟩,
⟨1,4,-2,0,0,[(1,-1,2),(-2,-4,1),(2,4,-2)],1,-1,2,6,0,0,0,0,22,0,0,0,41317797857649347821789567736551547828784851801297941950875608137268901788176487971930029843828875591686448903164391993761463313355493471530482950365917914932359791253438605343874424128298653793030039282341734171196492882128096648308856713223079263189351021469068729251962686266610749591058053571552754376823305366572022225058055596128705261167976579931674516194079911964962515562849787094068634862747663732233490568944652289283764904047874660812759316373061264235771689210097546770541709156030464618170870862731956411020469500573212422997846925403535568156617858725125625734616855633849161157705581555628648073422209322237626693017402763255342367342246263456425094185233203398313282901611691057087530342067882011860906063244988864342648925858638135876553967182196048109801642910324343740223499,1286574518919472356971089319554952132799890308744872972374134041323219157547059011564580394008502034950329574244864690216528872250269674743378019173688710915748397638884775563196778693046280199249995,[⟨1,-1,0,15⟩,⟨1,-1,1,5⟩,⟨1,-1,2,14⟩,⟨1,-1,3,6⟩,⟨1,-1,4,13⟩,⟨1,-1,5,12⟩,⟨1,-1,6,7⟩,⟨1,-1,7,11⟩,⟨1,-1,8,8⟩,⟨1,-1,9,10⟩,⟨1,-1,10,9⟩,⟨3,-2,0,26⟩,⟨3,-2,1,16⟩,⟨3,-2,2,25⟩,⟨3,-2,3,17⟩,⟨3,-2,4,24⟩,⟨3,-2,5,23⟩,⟨3,-2,6,18⟩,⟨3,-2,7,22⟩,⟨3,-2,8,19⟩,⟨3,-2,9,21⟩,⟨3,-2,10,20⟩]⟩,
⟨2,-1,-1,4,-2,[(-2,-4,3),(1,-1,2)],-2,-4,3,6,1,-1,2,6,11,22,2,1,1680046594135189044589209226680170937786387604964777499709971070021127060135808273285304947283030342151562395900343036586170113050871498989022955342954966410232783068335798511417988413395018162574021077549649904291323201703372387284571415894461647817014391224797688992395917900817751883037095035107731406329356357091702175932988308287820896869821673673729239420652377149963605767781909276908420442253766139927589295360898719052632108534510920668941802165612277068151506454847153735043139265676474335004153116587054705815112383919272315192263822166449101585527127946362627022657885362307917260524020636772211194796881248735979323150858468066216217335677589283911918945133076008326967718565398005715079555525448500999915636796656471576212317333407077019172244170257732498538684851909843331319865807409146998895089928267577259413425706852258435791030073476786827000908372686091232957866000605025232506783449508025542010611831396867466658044191083882741538562400405527614951532134862936661209194628490870144256559232269507712412608204852995811367591816954952479785186220642749978435354971130446830044223190529678655129724827945943612585284281458409391062353951241395725638913495556452192396998044612296680490917827545163920584772379033803983150297972363621365015407043700616687812208818023343129685994462110629592825358591247588117562831735434618687252281350004988139606810977464415325657344832180208638207461520455463179167485081567471148033665055083221459371699392069618700549618146715070066541166980138468130311482476456455638424542609193069597649728100322877253914805344241161787595300264927547685530983132711642878770144362253032341732973206619568259693737557995907773438725198590335430656451398866760027983517365440563431885633584300692042857836157101598750675391274376312609654123287573696934995926550055803550463334962607199053951098367474233673494968225915130852416115859872898720166599029192148778102441642949428672926213841209535788427832744625712529665940929037619401534845052167175146853525983462870233039715515134454924098102152708207385045241721662042663140099672913158574068262946738746108141764918661696660958731561271192918993298320808279836495679211659377206679527827287581289625494014012014727595411394980110102273788140840014102788343659301812372757510035462216659228149627827391383357956268766494271696904953196217436898696605445081684154608676033429697588860956725344048707969527049123002334022999287911062638299462959625380514498054410554738468991470587028746708763067596999578017177019546071377107634299341573238252317165159905699296282706855409893304301502104700266597773949314390015607428000523975973042051071841027051832996913778439563598331176084347117045906741204962186758674158005134921620949652332279643702620176010983247723221167821804072821494351316669249755421960102467427767819497878410520597282629848811026564675228898058822256170470655620915529212037267046275661211805402596555780929850606367071333539679903033685597780780382946955816613395156245909155036415893872045868787504158915001920668875737754420625783414891528444968057499421889058273730417172198991317094133570536997170317515900817693795285581837152766851136496779157208629995529565860669096969838728519720642922387021728770840262939744644390833844415795139909952423806889354468852957519755981841686790674151680620395105987743708043206894417280899104308930118786101796098783709463850978638905578113245450704786379497481170702610207081856783383850250286399747556009606695797604721094722581287379867894064009637003770315373048867238983067058365344689411862452105838410172253399900095371634978715923990786315772708121930756797178819780698818759475127514822974224138608207652852955947536671266833333940866004895895742172114828749710902994621517845376900812160631235377312778140017057015877574877651618911233270747704007339712855421700008092952547378556245317367206688122351161278761555243973726886576486625519702039008902079493171256999343862789275722949276066744988085273708530880035587364581516090871069087153688015302433352933969381139925826079661409245736139151128074191378537381115332083986556933408887291973293420977305963580746765457543348051532193254375646694947831091816290192678631687503180238793863119045781223256174974620121220990353194873421843573590378413153585783808948433268548932240589050326542019710630117645596809033951124195975928808207677966523342515777224473364163610413481796100093438626746832826326712112322026502748282024471443309998585362898797447447285870759512257110304637226859759597737471906992371897448533259591795186514021576933039816001912040307812359736407964878296473192248668271588701993871438942329147013811182467567697131617723563912454201746500953280012076412727677131934998122172725919316345347420399589681470280088524053845132298323800075,3739723871117252551586409250120371476731421580604130507688322613787062155828777095143539548348640538387442135507238806902350706080633677693412007227999995963367452941745823224437874280140457938107663295853438101962713516982121083141468553069695828203289208934006160580711439262704294424392695895102166726719590630695001090322253181266141549228171238294672907050796921489454470450452184866919227855464929790135004154726646304114594913391368853724652141328505764554943779471512147526611832872556793255373044968226477365451825048370228280250595912293890970924199579833948085350222949978986069426626567871357413716078473343948377740360581014307847318499430320695627618964030597919221771195663620339392516332570340672307351324660030405507855573520413391945427978463133521057217938114616020774583743122211082324317977568499192646147613435917896984224754560062392423093596973213775429574170983784573606118784590442854220367339849782317539594870886504254583126125129261725399752820802507408600465222849847101258523970074157110020863125776360092970688697575631973790531428002190117901631145311505641597634622679740614005942955871711772921670136908670767657065659745183620538877621264781041316919615563,[⟨0,-2,0,26⟩,⟨0,-2,1,16⟩,⟨0,-2,2,25⟩,⟨0,-2,3,17⟩,⟨0,-2,4,24⟩,⟨0,-2,5,23⟩,⟨0,-2,6,18⟩,⟨0,-2,7,22⟩,⟨0,-2,8,19⟩,⟨0,-2,9,21⟩,⟨0,-2,10,20⟩,⟨1,-2,0,26⟩,⟨1,-2,1,16⟩,⟨1,-2,2,25⟩,⟨1,-2,3,17⟩,⟨1,-2,4,24⟩,⟨1,-2,5,23⟩,⟨1,-2,6,18⟩,⟨1,-2,7,22⟩,⟨1,-2,8,19⟩,⟨1,-2,9,21⟩,⟨1,-2,10,20⟩,⟨2,-3,0,37⟩,⟨2,-3,1,27⟩,⟨2,-3,2,36⟩,⟨2,-3,3,28⟩,⟨2,-3,4,35⟩,⟨2,-3,5,34⟩,⟨2,-3,6,29⟩,⟨2,-3,7,33⟩,⟨2,-3,8,30⟩,⟨2,-3,9,32⟩,⟨2,-3,10,31⟩,⟨2,-2,0,26⟩,⟨2,-2,1,16⟩,⟨2,-2,2,25⟩,⟨2,-2,3,17⟩,⟨2,-2,4,24⟩,⟨2,-2,5,23⟩,⟨2,-2,6,18⟩,⟨2,-2,7,22⟩,⟨2,-2,8,19⟩,⟨2,-2,9,21⟩,⟨2,-2,10,20⟩,⟨3,-3,0,37⟩,⟨3,-3,1,27⟩,⟨3,-3,2,36⟩,⟨3,-3,3,28⟩,⟨3,-3,4,35⟩,⟨3,-3,5,34⟩,⟨3,-3,6,29⟩,⟨3,-3,7,33⟩,⟨3,-3,8,30⟩,⟨3,-3,9,32⟩,⟨3,-3,10,31⟩,⟨4,-3,0,37⟩,⟨4,-3,1,27⟩,⟨4,-3,2,36⟩,⟨4,-3,3,28⟩,⟨4,-3,4,35⟩,⟨4,-3,5,34⟩,⟨4,-3,6,29⟩,⟨4,-3,7,33⟩,⟨4,-3,8,30⟩,⟨4,-3,9,32⟩,⟨4,-3,10,31⟩]⟩,
⟨0,0,0,0,0,[(0,-2,1),(2,4,1),(0,2,-2),(-2,-4,-2)],0,0,0,0,0,0,0,0,0,0,0,0,392529599566146270678545470018205388464103059951777056794282026693205617379796271938460903202976808997404354198628165034356062922101242811839920749900182207212278447119363567197946405433326470176770,23844326226150580941924328120329150146066087223362,[⟨3,-1,0,15⟩,⟨3,-1,1,7⟩,⟨3,-1,2,15⟩,⟨3,-1,3,8⟩,⟨3,-1,4,14⟩,⟨3,-1,5,13⟩,⟨3,-1,6,9⟩,⟨3,-1,7,12⟩,⟨3,-1,8,10⟩,⟨3,-1,9,11⟩,⟨3,-1,10,11⟩]⟩,
⟨1,4,-2,0,0,[(0,-2,3),(2,4,1),(-2,-4,-2)],0,-2,3,4,0,0,0,0,22,0,0,0,133163553390076237080238313667551236614410880313774013435610661084492979769659930044732898248829172073984766322572043650313087303131821142373957216318591567200460775444552034366288971944183027469012515361300144457816687295146155713415877730292365163006784752110398828725180061272999876024459035958632510318598788763631453205850710324759621946877535815098523754946436639940122917131477517649072984676063746982295040448278435277186819901932483055519957316841297652384322306370230411526223448757763740659329838858411621393460865391767313374058978890799598646768252801925135006047996234752445465548465499210018727552167797436551405169082810824761262579838105590941709026141797880513207539063905644629755163798232183726486209483077528654928570824201016353220732512152479090036980572420362244947193859,2490657592705861846122729729141269426475577848191241329247540625111613323405149734995549521825045676966031169438466422450563656940755548388139361559758846841941285290013507834522349331130392588165187,[⟨5,-2,0,26⟩,⟨5,-2,1,18⟩,⟨5,-2,2,26⟩,⟨5,-2,3,19⟩,⟨5,-2,4,25⟩,⟨5,-2,5,24⟩,⟨5,-2,6,20⟩,⟨5,-2,7,23⟩,⟨5,-2,8,21⟩,⟨5,-2,9,22⟩,⟨5,-2,10,22⟩,⟨7,-3,0,37⟩,⟨7,-3,1,29⟩,⟨7,-3,2,37⟩,⟨7,-3,3,30⟩,⟨7,-3,4,36⟩,⟨7,-3,5,35⟩,⟨7,-3,6,31⟩,⟨7,-3,7,34⟩,⟨7,-3,8,32⟩,⟨7,-3,9,33⟩,⟨7,-3,10,33⟩]⟩,
⟨1,2,0,0,0,[(2,4,3),(0,-2,1),(0,2,-2)],2,4,3,4,0,0,0,0,2,0,0,0,42980743292080477136333599490269542488103194276627618588292492118859270542660302143056939230443336543350372989889664581119853048298143332364931426726967928288207783881410846739735677066007884163196686043069107988767970887228822914869274366118988218496099624194957252253542022792375593687212332055023206053191132579215733309980322481859397535056583703695347672598939686054722315911751243866003606080410956992388950527515314230824307353278326400257727279817526117329773698436282554375164501358328487960154719673113397057834486002460845027303035417558427291219988295899189881330018426903270330117760323122187849378551758623696785845523837973371008706433054537332914895854344554989965609950221376530399766767527646191747494605255165943096201274344618735896165514892537446901134523220241089893433358,2441162726422447681870761008525016203377255419235326849238293043713654206877215805504295292344403245230252408694982408839414147665239307521674384652962599778762213850887531343371594714948158325534734,[⟨4,-1,0,16⟩,⟨4,-1,1,8⟩,⟨4,-1,2,16⟩,⟨4,-1,3,9⟩,⟨4,-1,4,15⟩,⟨4,-1,5,14⟩,⟨4,-1,6,10⟩,⟨4,-1,7,13⟩,⟨4,-1,8,11⟩,⟨4,-1,9,12⟩,⟨4,-1,10,12⟩,⟨5,-1,0,17⟩,⟨5,-1,1,9⟩,⟨5,-1,2,17⟩,⟨5,-1,3,10⟩,⟨5,-1,4,16⟩,⟨5,-1,5,15⟩,⟨5,-1,6,11⟩,⟨5,-1,7,14⟩,⟨5,-1,8,12⟩,⟨5,-1,9,13⟩,⟨5,-1,10,13⟩]⟩,
⟨2,4,-2,2,0,[(0,-2,3),(2,4,3)],0,-2,3,4,2,4,3,4,22,2,1,11,19140401125821237412666842966471553378051330333774718539810525315646181822655123651132642203838161626749534054548749594471929682911580673730727464161957271881566914110997629606925748162316040242427158198636842013943373414901873467441113633741544755041562558151372620333647964178866491501370020027029783152161915843388182787694936141039196808639512456758783886530832252733410696385280784604773931551020716368437431363504868830962916750642625650052924641657451236776343044664240337835909196674548119273086140273205844208823497742330148580418984773172342102866447111261974559186141335113003756950669775973982979528441591636099739926085606716636351209485102041335702450754893342236699453515013867380929017827772116488741267225352550515988969292448405511139501599234808050316440699225131583622745782081302929913855784239511918978861853461187021871140731606619601602963472380795083723871377144393573422440326887443501674365419962675487425774032297158968615986918672149429706098759626922266868167114789795683227932611985929569783789467924790757726400881188634779622983051563626790091379936301178936241981085550569485648869559311670983810820181114284308547100563324066832755769285987520229902395880868033589114179707040936573094579800025832037953170300707063958879987872527718234104393249023716549678072109863019225526180871767578088378309354706215118864662925652808177824552702009344570974717663817398277170406404957027379602474573893231980116926504668718485187755863144748221474866309485133171799553304567843564129570852238968841104008913136930490106807191270637491493785605834221763632117938583491730041621442944894726880638851105168201146407599713453151783577626522688203226170257819873711131671425611377411710360250279358130056721390456318442905819835478599584695017120307481623544085701087997892172437336302699915471186111196235382988801698828387667285115957936614015421692045554522895682203028930113196519736541396273162475412564027868562030282681949822012310367495032440599436794021134016039943037470183369299659390312033216284126860359806345815944712089616659935207045078342483987402546390702005583966847587996580481376408793867191895558546160509601334044808350551519125955484517373797619497582821897076743198260053718598548018187988570944852235401753910177392677879452812046354807497998049115349418254066624450920252159209931954933837941288180662546950921530685320381235050888586193010110851340084858888815421079452364161286711201136634473685849069869039320760506804107430546059205612127320497953009200207255325497097139870010523430788510865284853520613245701082345253930574176118886058496552618756325644783802931164615180619608885304848171237203123311943185863118232193578349746605668958923054181076933497549328541792142227316995822532058057234605003296840190206673711974981442830025178468342000139325364708319235802827653032373068291632481072410498014841750363714904990359144844413120393222273930035873979914042144321390367921838375102941037306361180406801600989468401638167152162904819247769409851328662577053862092673257342057950343183315313334069571288519320740079747955336761641649052363842046528192932917406614874881379942431024911748231949565466750759178120993569828879,278563787390154343289855506265810865973165080024797487472067514899856864337084399059683344546055918371542175442919366208143458213975772653869492852674813530610435176382133235572263784050783752079388421907703356051124695237973042804897795881195921333733495542475235104010487135758738230252418349299805224896204112533911945077306272891753956026394135347849222487697445673982845408059877944363764948652293894141851259361593845615734686716626247324755383199787903192925978660504628499865610057687763021274379097451595670423825758491379377915494842700980096663022377038384819626621102236235510751764999849338177024129914321949997052248763534219604228262685966530805290001943518119146346618817783811617219780808446132634576516913942433940766491917738500212864361098363992035791436633387266747570565135,[⟨6,-2,0,27⟩,⟨6,-2,1,19⟩,⟨6,-2,2,27⟩,⟨6,-2,3,20⟩,⟨6,-2,4,26⟩,⟨6,-2,5,25⟩,⟨6,-2,6,21⟩,⟨6,-2,7,24⟩,⟨6,-2,8,22⟩,⟨6,-2,9,23⟩,⟨6,-2,10,23⟩,⟨7,-2,0,28⟩,⟨7,-2,1,20⟩,⟨7,-2,2,28⟩,⟨7,-2,3,21⟩,⟨7,-2,4,27⟩,⟨7,-2,5,26⟩,⟨7,-2,6,22⟩,⟨7,-2,7,25⟩,⟨7,-2,8,23⟩,⟨7,-2,9,24⟩,⟨7,-2,10,24⟩,⟨8,-3,0,38⟩,⟨8,-3,1,30⟩,⟨8,-3,2,38⟩,⟨8,-3,3,31⟩,⟨8,-3,4,37⟩,⟨8,-3,5,36⟩,⟨8,-3,6,32⟩,⟨8,-3,7,35⟩,⟨8,-3,8,33⟩,⟨8,-3,9,34⟩,⟨8,-3,10,34⟩,⟨9,-3,0,39⟩,⟨9,-3,1,31⟩,⟨9,-3,2,39⟩,⟨9,-3,3,32⟩,⟨9,-3,4,38⟩,⟨9,-3,5,37⟩,⟨9,-3,6,33⟩,⟨9,-3,7,36⟩,⟨9,-3,8,34⟩,⟨9,-3,9,35⟩,⟨9,-3,10,35⟩]⟩,
⟨2,2,0,1,1,[(1,-1,1),(0,2,1)],1,-1,1,2,0,2,1,2,2,11,11,2,22648523771562917151485083341342314882494254322142771857067999342498615640930521686559712888652312093931236321840581332843908950798149329483129802313254372752557546488932518598354016688685824377174204568414107735449857575529497444058820459978708490293349000089033160485350923669413285853101077952211419136017211048068846144016869009161763163256539416253239612443346726951041489192359790529280245664977664445959574611200185324464504929669555801003341874771241841288875179721503462603626820152388653901713444413053028506633728246970342293169993505052157151346092351663305259810675854576246737253896030920252628394354144824046496460645363845633411075286346125384204789601067990685493011297871383225088117472093727156298897441107936340380434789178073436832469474539186231341207974386276581330862384330487153457798848914307313906761265478997143291543928311732132729110869381218345389970223266438893121157324201701975204776418241974671342841680496242048755964116881297665268715089144059410610386672085213117042357025046038558541793734852179468756232870081657554296393110570260425325297108460014603866556423709557306961249174547691129494045515147800923147408748253192177016044291204558661771933834526122208753407982660331128255664678913634887097475789833207626069636306956349628189735296195167737376252458636146885561834612753426603222299527795899562401025849300211373191961624206813395341356233291610035735288769461678325210644060362488232617124551367982680684385370219787543585928244259902137627206527699743512072808499389370007496503718000426887691092265278620065237311309818613867898052485126,11680079919975612319149317323807318618284355869079178846233420060714717660830366840842903872965586811826348318382328378103515371559725849384559779960339666393225616969019982402755397784090997793459148324451469506405697919878815724963904833190997024414144546633446476013806369136590145736118863778393135366379615337142727242749871943226764963932648608625225790228225754294004004708994580198255570950,[⟨2,1,0,8⟩,⟨2,1,1,17⟩,⟨2,1,2,10⟩,⟨2,1,3,16⟩,⟨2,1,4,11⟩,⟨2,1,5,11⟩,⟨2,1,6,16⟩,⟨2,1,7,12⟩,⟨2,1,8,15⟩,⟨2,1,9,13⟩,⟨2,1,10,14⟩,⟨3,1,0,9⟩,⟨3,1,1,18⟩,⟨3,1,2,11⟩,⟨3,1,3,17⟩,⟨3,1,4,12⟩,⟨3,1,5,12⟩,⟨3,1,6,17⟩,⟨3,1,7,13⟩,⟨3,1,8,16⟩,⟨3,1,9,14⟩,⟨3,1,10,15⟩]⟩,
⟨1,1,1,0,0,[(2,4,3),(-1,1,1),(1,-1,-1)],2,4,3,6,0,0,0,0,11,0,0,0,1822040255488093528476660644167606504412760853528172338476899456448899597269361179984123283305608024391979517494531049617919952480771455545760074696826371622908018494432083673692880604733799724128631842548021015620376267638331078139950776093890908386082151031592107214314908941780041320058562669465451416094404131801209203157076416133778113083098528217016590136371581097639776357310800207731970420,840736804411998825596839902511803596927975884855874196733200295268647275134049205784194374289268768,[⟨0,1,0,7⟩,⟨0,1,1,17⟩,⟨0,1,2,8⟩,⟨0,1,3,16⟩,⟨0,1,4,9⟩,⟨0,1,5,10⟩,⟨0,1,6,15⟩,⟨0,1,7,11⟩,⟨0,1,8,14⟩,⟨0,1,9,12⟩,⟨0,1,10,13⟩]⟩,
⟨1,-4,2,0,0,[(-1,1,2),(2,4,1),(-2,-4,-2)],-1,1,2,6,0,0,0,0,22,0,0,0,43620275244793585815007561692658459846371815731256594715097138319729511507754111690129660707309487335849965942738772054336304410021999037106276910878398769731636285017794763050730588531086627201911240973653861387793567082778579746142741012439467879567718584453041198424258254920965867007531638155334078395463228939071804324649609254750161244571335647157356998126422336864396359851157122916993787331618778143679897491935638762703068733012321373550097640501207508902288442815301252184007076165988116712900603153255632628866903816969961470548456083688744217990338014243825854508442974016360703262340174960997809589822868359714257826364595165010913534081579417104556280871808237341993590288735228737740979572916096720469989938688235681983410608818482394958912621690400893925063898655855124046840168,1890441086861028152111881426454491093299599912491144235567657730956975075272309271623654872076832436323253984626408057629212882340845190131903701788817672330011109705310703692694161303508757960695862,[⟨-3,2,0,18⟩,⟨-3,2,1,28⟩,⟨-3,2,2,19⟩,⟨-3,2,3,27⟩,⟨-3,2,4,20⟩,⟨-3,2,5,21⟩,⟨-3,2,6,26⟩,⟨-3,2,7,22⟩,⟨-3,2,8,25⟩,⟨-3,2,9,23⟩,⟨-3,2,10,24⟩,⟨-1,1,0,7⟩,⟨-1,1,1,17⟩,⟨-1,1,2,8⟩,⟨-1,1,3,16⟩,⟨-1,1,4,9⟩,⟨-1,1,5,10⟩,⟨-1,1,6,15⟩,⟨-1,1,7,11⟩,⟨-1,1,8,14⟩,⟨-1,1,9,12⟩,⟨-1,1,10,13⟩]⟩,
⟨2,1,1,-4,2,[(2,4,3),(-1,1,2)],2,4,3,6,-1,1,2,6,11,22,2,1,1720409334291630905483960154889752523800748991863258631437273145818418416499215562732899490322358848732958823553369165094778195870543300241795433606526663437058501628730758370976072620569506989221169383188737548597011829324142269990419767431216408755115354933679334989013097203850664307792184825446236484423073556913089710687126753430820657690431224129495901336822252571172164879856000452396940627244004657323865170654752085402810889846855494343013853959701377194587885474725518287102355306258320903626242170230155772707952017213935300468873073002507305042360348589639141246023939506569818340460967431996919512625047796940783683982618918544455836037993612535715031430247837973699657419197935560793459225635834660351856734253243776541394275995657661258719901493309174550006112739277280217636249264685946125776927793429277083846925024215872860615458099007833348366587161118137505338383354148942698535483061471210927669736944694745865498596611421246937816535894820841562466067373144540059980666293650852921252028858257149448911341741473135221867018280897652300087233743749668706488544549141640246264077409171727857561657280169067698227689679633900865202642590228287563226466743143840096814884209253104343088916371133481906343960848191132518978708579894613015059776604581593956637752095015558292454694717980593688655216666425686627403027882808575958323762508610982716028656463680180111504978854289315312664010001580787637764356468466732328746201274984668676430680280572223754392913692434503459902762152663745861985372737022859670825023563200701886691484472033378372374008402559011894088545717306700337832083990357711242389592635910678950384699731537341992328877713618094724126577781604645128991771897470995121005922957324515745508712261531118020210063588344229809141790271056124505680069486885888600923951655384039642032634935817895307867957800592225630446450423789913098474841864336550602526880984251601325509467767867088385075159530268244818936158735508807042445206925095590559155689199614054215874811462854786448281594088145962622661700718461804994939853170517536854072903900396089749063618798878646990839970941535228858346600946833900172442771213410650829677543771835529100113367825726235418515818744460699252795329770444774365681781549998234948151898549947915934599873451342292419490818057472201573218876833724271972297249822546391995041595575545011499647282887729049490167607438510759877271764146242739835617505608312977330252611571362235367655504469569483125004851547400577854084117297819631362638308923868514693248711430973712618759033233923509480810331916294896357773870729699034426790591740117411178375080259660295433842558303597711991295098686991138861899613426534482584796719436461379295794060759108787192513879986958680002529128751323578447849394378594434959803228125442761775801470511091493027918686532927184644217111572162633957477893522011604216097292971864675140586530033938184682865878340960760435936645042210892744994890459552369280900156916007495178838586275252846417354955624714496849741171583338926577240667074769645169665384855440243309243465923301517316864814047788358446658006553062996411080567682809227673264746785275446180771205548520437891699083611964634279264734277791709432396070302601511749730385771607093509471479104276554129712769453240770713052383230330449762580240825976851880663077978876996433930494414403672864073283730833721456401633178234929527936254083720648626218407174131440428347291816652213586346190531862077971729479309153554991560098670263343801410209356953959458621850810568007063296377453129969993283070503473368476632847140580733988420661799496806202773235342103524817871967859143927911603844826795159827223326272230360743610806832364025912430255169123809883758398745788919129535534993303511987858067701927337001131102914136995634675278592912256003951023002770323233084304516739334284781858762874870360308021419567261556241771661626812165544196730382171412691479325111082010033784727756012357919792618698229065952716870994112238055666938747781360159243926783589226752310057587188843821012348141779127248765416436384914459362189412003715149301436771172791182103876074848361149681044054927103150410467976729273986544679343102002759187642519960775423186489123751710133957613184760179308421322986646999580756545231218827460743044667536148255897861083943258924679210308860687026168820198530588723245512509082298194020017663484913995572547108713261631850064710748996855821779223430369240086777531831205587205979371673169139931610564167508557236224852031210093616701874331565360977388904849356941824909139060948293549184230816104278443781869005508840975176478600938373972698974941105399978445077613044369739821618699499421689988987484581646808991927951408476652568377840517420137260066501136324579809736895608265344242132676727156,5253029607438645421414931090654800872499450191020629555722465146263656502862625830211535015227978460444823504827056854363309707607192545840652034745092382187673723697176121718127024986754028663597758735683402385416517643992484100002163525180795336117516445806719297946178104343752182913801548629203219576232355060884902547134463517113811455115361650252786241440984100687360340398452346786574197437872383106687216271489176928764895407162023251435526485062408150095948961267016232156184860951475578793216667594850764848957485233937693175133556684142776669838816912089058958786611194323198240619914703829509563459051760851494466556693421961920502924114066698991409133695945965033902539118872781652405860786085403549249073172737206549482251011138758533240205336888834694657106529049896594248764457002056478777028821711004650882951093593569741320795912123793074506668432460646591876396037741477398481805057189251915852727089392241546785407585651923517271647137876747699307394789649649651108903921273727407529770061136486815349930489564266700067354683000321918934775956226613546598501335228080647658860974711509781382220449854618624557773118306356291936642083627850178591645153464906116783288263048,[⟨-4,3,0,29⟩,⟨-4,3,1,39⟩,⟨-4,3,2,30⟩,⟨-4,3,3,38⟩,⟨-4,3,4,31⟩,⟨-4,3,5,32⟩,⟨-4,3,6,37⟩,⟨-4,3,7,33⟩,⟨-4,3,8,36⟩,⟨-4,3,9,34⟩,⟨-4,3,10,35⟩,⟨-3,3,0,29⟩,⟨-3,3,1,39⟩,⟨-3,3,2,30⟩,⟨-3,3,3,38⟩,⟨-3,3,4,31⟩,⟨-3,3,5,32⟩,⟨-3,3,6,37⟩,⟨-3,3,7,33⟩,⟨-3,3,8,36⟩,⟨-3,3,9,34⟩,⟨-3,3,10,35⟩,⟨-2,2,0,18⟩,⟨-2,2,1,28⟩,⟨-2,2,2,19⟩,⟨-2,2,3,27⟩,⟨-2,2,4,20⟩,⟨-2,2,5,21⟩,⟨-2,2,6,26⟩,⟨-2,2,7,22⟩,⟨-2,2,8,25⟩,⟨-2,2,9,23⟩,⟨-2,2,10,24⟩,⟨-2,3,0,29⟩,⟨-2,3,1,39⟩,⟨-2,3,2,30⟩,⟨-2,3,3,38⟩,⟨-2,3,4,31⟩,⟨-2,3,5,32⟩,⟨-2,3,6,37⟩,⟨-2,3,7,33⟩,⟨-2,3,8,36⟩,⟨-2,3,9,34⟩,⟨-2,3,10,35⟩,⟨-1,2,0,18⟩,⟨-1,2,1,28⟩,⟨-1,2,2,19⟩,⟨-1,2,3,27⟩,⟨-1,2,4,20⟩,⟨-1,2,5,21⟩,⟨-1,2,6,26⟩,⟨-1,2,7,22⟩,⟨-1,2,8,25⟩,⟨-1,2,9,23⟩,⟨-1,2,10,24⟩,⟨0,2,0,18⟩,⟨0,2,1,28⟩,⟨0,2,2,19⟩,⟨0,2,3,27⟩,⟨0,2,4,20⟩,⟨0,2,5,21⟩,⟨0,2,6,26⟩,⟨0,2,7,22⟩,⟨0,2,8,25⟩,⟨0,2,9,23⟩,⟨0,2,10,24⟩]⟩,
⟨0,0,0,0,0,[(0,2,1),(-2,-4,1),(0,-2,-2),(2,4,-2)],0,0,0,0,0,0,0,0,0,0,0,0,382015170567373395601688347335697691307900134624285884562560205887891439450925984386119420721191017788278754181366830935159682160607361099235430525885081223285611578008913109535487801506794672193912,6267412151305835628211572403197726799496543412618,[⟨-3,1,0,9⟩,⟨-3,1,1,17⟩,⟨-3,1,2,9⟩,⟨-3,1,3,16⟩,⟨-3,1,4,10⟩,⟨-3,1,5,11⟩,⟨-3,1,6,15⟩,⟨-3,1,7,12⟩,⟨-3,1,8,14⟩,⟨-3,1,9,13⟩,⟨-3,1,10,13⟩]⟩,
⟨1,-4,2,0,0,[(0,2,3),(-2,-4,1),(2,4,-2)],0,2,3,4,0,0,0,0,22,0,0,0,86984837864719546384267062730236830397791509871519875294260294929402070814898469246241466406809733470280184681551181133407564934957775389399426324616743710771904986539814865400186590484854584073702761358829843482105419594945702490767344523938872557067386429758093333005654956819088193747376018603926867304083636621254560922807263513106347428624294517535292087535719964392946487165622233179124592556845945870730236502306445226178330967801455420105183666635072805997268350945768558072120613032317751370761493285750291240277208343750089760961578852836566877605612502240062789436455396704362492868928963718854342167230248603062894005603998879672300601323842827651489183665083225148238922949275784963533163253918238243793548099592652817418664538891864821378558685396841277426503340500714321616540025,692636123407274446858012474194531212398139808405744627308717932738641066540941225580043640776220952748616852959928237054300086812199056435907942786188343353885943871250567290663747406665517052502777,[⟨-7,3,0,31⟩,⟨-7,3,1,39⟩,⟨-7,3,2,31⟩,⟨-7,3,3,38⟩,⟨-7,3,4,32⟩,⟨-7,3,5,33⟩,⟨-7,3,6,37⟩,⟨-7,3,7,34⟩,⟨-7,3,8,36⟩,⟨-7,3,9,35⟩,⟨-7,3,10,35⟩,⟨-5,2,0,20⟩,⟨-5,2,1,28⟩,⟨-5,2,2,20⟩,⟨-5,2,3,27⟩,⟨-5,2,4,21⟩,⟨-5,2,5,22⟩,⟨-5,2,6,26⟩,⟨-5,2,7,23⟩,⟨-5,2,8,25⟩,⟨-5,2,9,24⟩,⟨-5,2,10,24⟩]⟩,
⟨1,-2,0,0,0,[(-2,-4,3),(0,2,1),(0,-2,-2)],-2,-4,3,4,0,0,0,0,2,0,0,0,44004031883508463209007425116078576958142639503130705161154061361656141778017390524714298613498480100409079564017646480859906789452989036687106247420181949648209935095744940489637893958205712629599925762691697285332046373932732038146124964286843958865370010562494855925182243036916576704031408247724817492158373057228507188143018711905039786732351436951117118009551694362981769157459279922225661785512760133005933377715624651838043719602204002350125364765074982280324536489503502116207335184002799329683202288186826090276493383475950569168682868277705768782698276334052425437690331843999095611314307172888652509048007048803470018237631907247184626785219331335198197040313186248885348282998462173617428029289515094625069577079619772189333999475297085081654201695544610255011182977899001575604600,643579255924892090766829742335537452838414507535419742573945553760663680950309304843281466122177902063744133985113671387476814269853189098490786768899417343550955421338821464586087090438878242611594,[⟨-5,1,0,11⟩,⟨-5,1,1,19⟩,⟨-5,1,2,11⟩,⟨-5,1,3,18⟩,⟨-5,1,4,12⟩,⟨-5,1,5,13⟩,⟨-5,1,6,17⟩,⟨-5,1,7,14⟩,⟨-5,1,8,16⟩,⟨-5,1,9,15⟩,⟨-5,1,10,15⟩,⟨-4,1,0,10⟩,⟨-4,1,1,18⟩,⟨-4,1,2,10⟩,⟨-4,1,3,17⟩,⟨-4,1,4,11⟩,⟨-4,1,5,12⟩,⟨-4,1,6,16⟩,⟨-4,1,7,13⟩,⟨-4,1,8,15⟩,⟨-4,1,9,14⟩,⟨-4,1,10,14⟩]⟩,
⟨2,-4,2,-2,0,[(0,2,3),(-2,-4,3)],0,2,3,4,-2,-4,3,4,22,2,1,11,19287493157659165617496502518889479610828916434697028375893912888817822105834499905679521137700182003142829044358811395920432495035361943075376334242442809093285421879349907660001401776528588917142453757008377558066060989943565470776254567902038186263786165969403663534304965741300254925430149935811546303177758759735259806095220410261341940532114398833662034752885676899059602387110039291133041481173274426000201985566760682499565163561763377771763762655680412336496669030768542006158878362188925308099523338820799554055966947897685593365249785967500099920597633258908108227027120109838738909402327845110282527613539955836313076418846695971938116290089829168331090962397785101465071873557164097347444957128464616252290727529868003992938992576739933785169373811389781278364607100978570735122045770468133585832990470225587009473400483973234522181225875272557756299922745262491972755089414034150300519696953593593219325404496062102866315219317559675762287542828368332701064124368208270406909761782850934361528190920571199512192065726645966539714044434129387982447284105193525651387105955890597484921619660330974343914747845836030834986121655503328271447696423813686518685587032220114718552963138589653737403781641777167200975322474265192187067275216722196169355802936176725042554658390275865619893038570105955231157679740591968637255280676788122186838261656722251421878343749942090081822429308132425767393395382738558274909911251527330112153171263784308360863646833407382789343720248383219366418258133916191722188135697052853474287832419011470144488496413814646132456031870737689026787773134595383452737595274822223277010768947242771781405094822676821361544698962152238745453729531683867941514761113289346981159124069293027220925196204911139213646724463649187422344152521539259244209445489959093067064712180480123800453003924865462390896275247612202330943173242737892929341102379794252929095181483647884597274034470874056657838366811008796329499873368283519139073021351691866455787442709892785692888387262249569186345142980709964018226044999502342906273474502309603753010417515929324249806048569367482731270326478789370655524507145720851337192477678237977191671411846805096427864888215793287728535618786824027206657965304066290883358635755274079593123433468392441139638288986001170316795009217341993405912567275682643329925221181869268281897380456014705270843712286337477209945090669313493236891750930912790341935530112836027930978643305391163254578732237124441177968034130697505807282088493234295904477642627658566762019066482667424618498382519937552651399101768750920983677512953417208200232838527943632460040288743636137419490480347699256097473383607161095918309370952842426225528169332829321895300776795242856558527478532769243201658275181089835115942276979836252113817375421983567827448796297772386718353331944949766458519889934147759157902839952696959505335128552501566726764019667944984886607417401859252891276667321322299444480486622502277145471201870861829709216518503011404478791002020957701649654031456160363432556717063841488162787974473732712913928568726809425851618599392035738314292299469566647176647451424021031636161614381110255510568375182276773466573372837564793,81738688369240744168150018587324992949434094456903711979740907876508143935970087043778861181193677650714765001617296058333860930148002844639720743811388810200718494985503437144084722886335839633754646386946002595153285244220163246255039241228699020525603701858105509992813665879547141698522312313019012039995407497353735567310470170569242360942191902964390051942097349126856417470172134561751960336981344044349188701237081797941450485230776527698619396218813725029421329610975339499603027625135565413439716787488747768743035458617951280234927167964318024745822796790295853718984881894167835176476054546224736856191602089618705626959241652398278274390479244044490366508919454021772853397898790392869867333915782226868146051193007606307773404216124347636867948693398748680517999915243264928424697,[⟨-9,3,0,33⟩,⟨-9,3,1,41⟩,⟨-9,3,2,33⟩,⟨-9,3,3,40⟩,⟨-9,3,4,34⟩,⟨-9,3,5,35⟩,⟨-9,3,6,39⟩,⟨-9,3,7,36⟩,⟨-9,3,8,38⟩,⟨-9,3,9,37⟩,⟨-9,3,10,37⟩,⟨-8,3,0,32⟩,⟨-8,3,1,40⟩,⟨-8,3,2,32⟩,⟨-8,3,3,39⟩,⟨-8,3,4,33⟩,⟨-8,3,5,34⟩,⟨-8,3,6,38⟩,⟨-8,3,7,35⟩,⟨-8,3,8,37⟩,⟨-8,3,9,36⟩,⟨-8,3,10,36⟩,⟨-7,2,0,22⟩,⟨-7,2,1,30⟩,⟨-7,2,2,22⟩,⟨-7,2,3,29⟩,⟨-7,2,4,23⟩,⟨-7,2,5,24⟩,⟨-7,2,6,28⟩,⟨-7,2,7,25⟩,⟨-7,2,8,27⟩,⟨-7,2,9,26⟩,⟨-7,2,10,26⟩,⟨-6,2,0,21⟩,⟨-6,2,1,29⟩,⟨-6,2,2,21⟩,⟨-6,2,3,28⟩,⟨-6,2,4,22⟩,⟨-6,2,5,23⟩,⟨-6,2,6,27⟩,⟨-6,2,7,24⟩,⟨-6,2,8,26⟩,⟨-6,2,9,25⟩,⟨-6,2,10,25⟩]⟩,
⟨2,-2,0,-1,-1,[(-1,1,1),(0,-2,1)],-1,1,1,2,0,-2,1,2,2,11,11,2,23184174624505146022314980628477855043684679260807472386117350183607755810250749861481459881333302748936954917110924956451136288681291986279386253359502522354409557278730281940279950744719364826579873445979433767083360183281660305144854023697150037857920305155576531064237684799608788451587599479963507308935064274643990508576777715458342332648101177330688520974838652505208082847692255368940179029268987812879089488936521385594306351413151051430459424330377112275552421653576768791470377346719143404942992145113853254726152830806326918136610445420568990201827567489852202729270824278291618578001107558534617093736528037576471288578137503754153437619814573388434702503314836907339746355404437480906841320066951385909243397975045637497276537938532278494968975042868378486822382559286506745621268388599553364069453232980608365301021019721937200148676293060754282533078137769132938784157864686743711862238172823724271281614264141338635952829063400578806498315762846198160905850069667229761990190950356470084179657710160941618935010141497211131990263108789956774336204990327262309152156028040894331125328947703073812299241545267529249937057562381612862929030666231329288018032247858090251798236586143296345960997627412531158126925109776398310564364909677033646835137870507411084917475567337947118597989757280283703405776414870289079326080327092487201517817559524284534340961761756010650820245434637200121134112182023865130630194332456478077503531503693669475124272775683076044642281683739460198325995892110438801040350662684019384588853866026332103316367744713194497445732477406915424689824122,6164835867342707470974246977085773827974423306488701776269678120644893867641452072268329344493425605852917236804458970657651940711235166801400279913093477540536297684850304384683333580033217195654210730767913713723653964244483889567935968215140399739756051472646564265104422069444530749536028205668149996037973350930927705263371765445017431282360803129272955774491332489888823495935039499759591866,[⟨-3,-1,0,17⟩,⟨-3,-1,1,8⟩,⟨-3,-1,2,15⟩,⟨-3,-1,3,9⟩,⟨-3,-1,4,14⟩,⟨-3,-1,5,14⟩,⟨-3,-1,6,9⟩,⟨-3,-1,7,13⟩,⟨-3,-1,8,10⟩,⟨-3,-1,9,12⟩,⟨-3,-1,10,11⟩,⟨-2,-1,0,16⟩,⟨-2,-1,1,7⟩,⟨-2,-1,2,14⟩,⟨-2,-1,3,8⟩,⟨-2,-1,4,13⟩,⟨-2,-1,5,13⟩,⟨-2,-1,6,8⟩,⟨-2,-1,7,12⟩,⟨-2,-1,8,9⟩,⟨-2,-1,9,11⟩,⟨-2,-1,10,10⟩]⟩]

def cfg : GalCert.Cfg 11 := ⟨adj, (0, 0, 7), 22, regsData, 0, 7⟩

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
def hqAll : PLift ((List.range 27).all cfg.certRow = true) := ⟨by decide +kernel⟩

theorem hc : cfg.check = true := by
  have e : cfg.regs.length = 27 := by decide +kernel
  refine GalCert.Cfg.check_of_parts cfg hh (fun r hr => ?_) (fun r hr => ?_)
  · rw [e] at hr; interval_cases r
    exacts [hr0.down, hr1.down, hr2.down, hr3.down, hr4.down, hr5.down, hr6.down, hr7.down, hr8.down, hr9.down, hr10.down, hr11.down, hr12.down, hr13.down, hr14.down, hr15.down, hr16.down, hr17.down, hr18.down, hr19.down, hr20.down, hr21.down, hr22.down, hr23.down, hr24.down, hr25.down, hr26.down]
  · rw [e] at hr; exact GalCert.Cfg.all_range hqAll.down hr

set_option maxHeartbeats 0 in
theorem hV : cfg.vbound 61 = true := by decide +kernel

theorem hball : ∀ n, ball n = GalCert.ball cfg.adj cfg.x0 n
  | 0 => rfl
  | n + 1 => by rw [ball, GalCert.ball, hball n]; rfl

theorem ha (n : ℕ) (hn : 1 ≤ n) : a n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a, hball, hball]
  exact GalCert.Cfg.card_step hc k

set_option maxRecDepth 100000 in
def Avals : List ℕ := [1,4,10,14,18,23,27,32,36,40,46,50,54,60,64,68,73,77,82,86,90,96,100,104,110,114,118,123,127,132,136,140,146,150,154,160,164,168,173,177,182,186,190,196,200,204,210,214,218,223,227,232,236,240,246,250,254,260,264,268,273,277,282,286,290,296,300,304,310,314,318,323,327,332,336,340,346,350,354,360,364,368,373,377,382,386,390,396,400,404,410,414,418,423,427,432,436,440,446,450,454,460,464,468,473,477,482,486,490,496,500,504,510,514,518,523,527,532,536]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA0 : (List.range' 0 4).map cfg.Af = [1,4,10,14] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA1 : (List.range' 4 4).map cfg.Af = [18,23,27,32] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA2 : (List.range' 8 4).map cfg.Af = [36,40,46,50] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA3 : (List.range' 12 4).map cfg.Af = [54,60,64,68] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA4 : (List.range' 16 4).map cfg.Af = [73,77,82,86] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA5 : (List.range' 20 4).map cfg.Af = [90,96,100,104] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA6 : (List.range' 24 4).map cfg.Af = [110,114,118,123] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA7 : (List.range' 28 4).map cfg.Af = [127,132,136,140] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA8 : (List.range' 32 4).map cfg.Af = [146,150,154,160] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA9 : (List.range' 36 4).map cfg.Af = [164,168,173,177] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA10 : (List.range' 40 4).map cfg.Af = [182,186,190,196] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA11 : (List.range' 44 4).map cfg.Af = [200,204,210,214] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA12 : (List.range' 48 4).map cfg.Af = [218,223,227,232] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA13 : (List.range' 52 4).map cfg.Af = [236,240,246,250] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA14 : (List.range' 56 4).map cfg.Af = [254,260,264,268] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA15 : (List.range' 60 4).map cfg.Af = [273,277,282,286] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA16 : (List.range' 64 4).map cfg.Af = [290,296,300,304] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA17 : (List.range' 68 4).map cfg.Af = [310,314,318,323] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA18 : (List.range' 72 4).map cfg.Af = [327,332,336,340] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA19 : (List.range' 76 4).map cfg.Af = [346,350,354,360] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA20 : (List.range' 80 4).map cfg.Af = [364,368,373,377] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA21 : (List.range' 84 4).map cfg.Af = [382,386,390,396] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA22 : (List.range' 88 4).map cfg.Af = [400,404,410,414] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA23 : (List.range' 92 4).map cfg.Af = [418,423,427,432] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA24 : (List.range' 96 4).map cfg.Af = [436,440,446,450] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA25 : (List.range' 100 4).map cfg.Af = [454,460,464,468] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA26 : (List.range' 104 4).map cfg.Af = [473,477,482,486] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA27 : (List.range' 108 4).map cfg.Af = [490,496,500,504] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA28 : (List.range' 112 4).map cfg.Af = [510,514,518,523] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA29 : (List.range' 116 3).map cfg.Af = [527,532,536] := by decide +kernel

set_option maxRecDepth 100000 in
theorem hAv : (List.range 119).map cfg.Af = Avals := by
  rw [List.range_eq_range']
  exact GalCert.Cfg.rmap_app cfg.Af 0 4 115 hA0 (GalCert.Cfg.rmap_app cfg.Af 4 4 111 hA1 (GalCert.Cfg.rmap_app cfg.Af 8 4 107 hA2 (GalCert.Cfg.rmap_app cfg.Af 12 4 103 hA3 (GalCert.Cfg.rmap_app cfg.Af 16 4 99 hA4 (GalCert.Cfg.rmap_app cfg.Af 20 4 95 hA5 (GalCert.Cfg.rmap_app cfg.Af 24 4 91 hA6 (GalCert.Cfg.rmap_app cfg.Af 28 4 87 hA7 (GalCert.Cfg.rmap_app cfg.Af 32 4 83 hA8 (GalCert.Cfg.rmap_app cfg.Af 36 4 79 hA9 (GalCert.Cfg.rmap_app cfg.Af 40 4 75 hA10 (GalCert.Cfg.rmap_app cfg.Af 44 4 71 hA11 (GalCert.Cfg.rmap_app cfg.Af 48 4 67 hA12 (GalCert.Cfg.rmap_app cfg.Af 52 4 63 hA13 (GalCert.Cfg.rmap_app cfg.Af 56 4 59 hA14 (GalCert.Cfg.rmap_app cfg.Af 60 4 55 hA15 (GalCert.Cfg.rmap_app cfg.Af 64 4 51 hA16 (GalCert.Cfg.rmap_app cfg.Af 68 4 47 hA17 (GalCert.Cfg.rmap_app cfg.Af 72 4 43 hA18 (GalCert.Cfg.rmap_app cfg.Af 76 4 39 hA19 (GalCert.Cfg.rmap_app cfg.Af 80 4 35 hA20 (GalCert.Cfg.rmap_app cfg.Af 84 4 31 hA21 (GalCert.Cfg.rmap_app cfg.Af 88 4 27 hA22 (GalCert.Cfg.rmap_app cfg.Af 92 4 23 hA23 (GalCert.Cfg.rmap_app cfg.Af 96 4 19 hA24 (GalCert.Cfg.rmap_app cfg.Af 100 4 15 hA25 (GalCert.Cfg.rmap_app cfg.Af 104 4 11 hA26 (GalCert.Cfg.rmap_app cfg.Af 108 4 7 hA27 (GalCert.Cfg.rmap_app cfg.Af 112 4 3 hA28 (hA29)))))))))))))))))))))))))))))

set_option maxHeartbeats 0 in
theorem hrec : ∀ k, (([(1, 13), (-1, 12), (-1, 2), (1, 1)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide)
    (GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 0 in
theorem hgfw : ∀ n < 61 + 2 * cfg.L, ((GalCert.csOf [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1] 13).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem hsmall : ∀ n < 13, GalCert.conv a [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1] n = ([1, 3, 6, 4, 4, 5, 4, 5, 4, 4, 6, 3, 1] : List ℤ).getD n 0 := by
  have e : a = fun n => if n = 0 then 1 else if n < 119 then (Avals.getD n 0 : ℤ) else (cfg.A n : ℤ) := by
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

end P310374

open PowerSeries OMA.S_oeis_a310374 in
theorem OMA.solution : type_of% @OMA.S_oeis_a310374.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 13 := ⟨n - 13, by omega⟩
    have h := P310374.hrec k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    rw [show k + 13 - 1 = k + 12 by omega,
      show k + 13 - 11 = k + 2 by omega,
      show k + 13 - 12 = k + 1 by omega,
      P310374.ha (k + 13) (by omega),
      P310374.ha (k + 12) (by omega),
      P310374.ha (k + 2) (by omega),
      P310374.ha (k + 1) (by omega)]
    linarith
  · have hD : (X^12 - X^11 - X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : (X^12 + 3*X^11 + 6*X^10 + 4*X^9 + 4*X^8 + 5*X^7 + 4*X^6 + 5*X^5 + 4*X^4 + 4*X^3 + 6*X^2 + 3*X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 3, 6, 4, 4, 5, 4, 5, 4, 4, 6, 3, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from P310374.hc P310374.hV a P310374.ha _ _ 13 (by decide) (by decide) P310374.hgfw P310374.hsmall
