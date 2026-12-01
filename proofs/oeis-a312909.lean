import OMAStatements.S_oeis_a312909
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
  Nat.land (Nat.shiftRight T (Nat.mul B k)) 65535

def ci (k j : ℕ) : ℕ := (if k = 0 then 0 else 1) + (if j = 0 then 0 else 2)
def kkOf (c : ℕ) : ℕ := c % 2
def jjOf (c : ℕ) : ℕ := c / 2

def findOut (R : Region m) (B : Base m) (b e c : ℕ) : Tgt :=
  let kk := kkOf c; let jj := jjOf c
  let d := (C.adj B.i).getD e edflt
  let vx := B.x + d.1 + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux
  let vy := B.y + d.2.1 + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy
  let pk := Nat.land (Nat.shiftRight R.outN (Nat.mul 13
    (Nat.add (Nat.mul (Nat.add (Nat.mul b 5) e) (ncases R.kind)) c))) 8191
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
  let pk := Nat.land (Nat.shiftRight R.predN (Nat.mul 16
    (Nat.add (Nat.mul b (ncases R.kind)) c))) 65535
  let r2 := Nat.land pk 31
  let b2 := Nat.land (Nat.shiftRight pk 5) 255
  let e2 := Nat.shiftRight pk 13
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


namespace P312909
open OMA.S_oeis_a312909

def adjL (i : Fin 12) : List (ℤ × ℤ × Fin 12) :=
  match i.val with
  | 0 => [(-1, 0, 0), (1, 0, 0), (0, -1, 1), (-1, 0, 3)]
  | 1 => [(0, 1, 0), (-1, 0, 1), (1, 0, 1), (0, 0, 2)]
  | 2 => [(0, 0, 1), (-1, 0, 2), (1, 0, 2), (0, 0, 4)]
  | 3 => [(1, 0, 0), (-1, 0, 3), (1, 0, 3), (0, 0, 5)]
  | 4 => [(0, 0, 2), (-1, 0, 4), (1, 0, 4), (-1, 0, 6), (0, 0, 6)]
  | 5 => [(0, 0, 3), (-1, 0, 5), (1, 0, 5), (0, 0, 7), (1, 0, 7)]
  | 6 => [(0, 0, 4), (1, 0, 4), (-1, 0, 6), (1, 0, 6), (0, 0, 8)]
  | 7 => [(-1, 0, 5), (0, 0, 5), (-1, 0, 7), (1, 0, 7), (0, 0, 9)]
  | 8 => [(0, 0, 6), (-1, 0, 8), (1, 0, 8), (0, 0, 10)]
  | 9 => [(0, 0, 7), (-1, 0, 9), (1, 0, 9), (0, 0, 11)]
  | 10 => [(0, 0, 8), (-1, 0, 10), (1, 0, 10), (0, 0, 11), (1, 0, 11)]
  | _ => [(0, 0, 9), (-1, 0, 10), (0, 0, 10), (-1, 0, 11), (1, 0, 11)]

theorem hadj : SGBridge.adjOk E adjL = true := by decide +kernel

set_option maxRecDepth 100000 in
noncomputable def regsData : List (GalCert.Region 12) := [
⟨0,0,0,0,0,[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)],0,0,0,0,0,0,0,0,0,0,0,0,277195172783697359679883827564941764840349729390602177650043352743830431054995195356700325810885710744029020924134584668212911720119465782330789592930323927653504513436524307849080345553170990405297982766367054886196585223731055468938,3206974773220999951221595262864824965591503217505284915690,[⟨0,0,0,10⟩,⟨0,0,1,1⟩,⟨0,0,2,0⟩,⟨0,0,3,9⟩,⟨0,0,4,1⟩,⟨0,0,5,8⟩,⟨0,0,6,2⟩,⟨0,0,7,7⟩,⟨0,0,8,3⟩,⟨0,0,9,6⟩,⟨0,0,10,4⟩,⟨0,0,11,5⟩]⟩,
⟨0,0,0,0,0,[(1,-1,0),(-1,1,0),(-1,-1,1),(1,1,-2)],0,0,0,0,0,0,0,0,0,0,0,0,580677778344066226899311173484564092414071173420121413029070127561791066830556554084472474501899696614349150372023274672561112793495886592934718231791774258729556066995077441842812272293191435282062495194292985882069552703982351253532,3171918939185216682003037082742614381200314449498221445244,[⟨-1,-1,0,22⟩,⟨-1,-1,1,11⟩,⟨-1,-1,2,12⟩,⟨-1,-1,3,21⟩,⟨-1,-1,4,13⟩,⟨-1,-1,5,20⟩,⟨-1,-1,6,14⟩,⟨-1,-1,7,19⟩,⟨-1,-1,8,15⟩,⟨-1,-1,9,18⟩,⟨-1,-1,10,16⟩,⟨-1,-1,11,17⟩]⟩,
⟨1,-2,-2,0,0,[(1,-1,0),(-1,1,0),(-1,-1,4)],-1,-1,4,4,0,0,0,0,24,0,0,0,72669293255128805587267879987139333186546096829264667723898696945233766826652164346034847935252074918764033109528974008693512887012862764744379538761661083404953114484448616874123833143217104708014944416250476316466048171286780265441572473294940561380759763571069458757695941673148195317840859082966897074079216987467852142846218809341837704972555314667597212714941904602014849798089565706619730491458261063100694957611131387866310340098186682976486467206905256024267780247236043905924583254334669936412672588651898490282199955788886395137174092125707681803787429322636594447564745915350265825673686899736484376370526101109112242723217637075202093727562434097871852395889985794848596845344484899764517846128678569513812824206513507573986751341583482015315281379050469415768915738900879267872281549107663304638261668421945142401249761405099430045701119740918763750133032182421629255888654840806793152209870469985759776971687799203270213662,793659283211473287467103760644942143277291177124718312416628950722552839786919462006834932442263046095526314918175672334057508569739121398780730597422002020194515378304605379122247063844049878287964516350120645160411616891625144446,[⟨-3,-3,0,46⟩,⟨-3,-3,1,35⟩,⟨-3,-3,2,36⟩,⟨-3,-3,3,45⟩,⟨-3,-3,4,37⟩,⟨-3,-3,5,44⟩,⟨-3,-3,6,38⟩,⟨-3,-3,7,43⟩,⟨-3,-3,8,39⟩,⟨-3,-3,9,42⟩,⟨-3,-3,10,40⟩,⟨-3,-3,11,41⟩,⟨-2,-2,0,34⟩,⟨-2,-2,1,23⟩,⟨-2,-2,2,24⟩,⟨-2,-2,3,33⟩,⟨-2,-2,4,25⟩,⟨-2,-2,5,32⟩,⟨-2,-2,6,26⟩,⟨-2,-2,7,31⟩,⟨-2,-2,8,27⟩,⟨-2,-2,9,30⟩,⟨-2,-2,10,28⟩,⟨-2,-2,11,29⟩]⟩,
⟨0,0,0,0,0,[(1,2,0),(-1,-2,0),(2,-1,1),(-2,1,-5)],0,0,0,0,0,0,0,0,0,0,0,0,284921660411129149449812172547346748223653292411521542989779871408951803642705144014868275919344195808549468160650758105094331762188368037790691482797321773667921160612098993823551683638992237374017328580588137316052829423515088314381,3170482227538702788031104148652366442708851449013645672557,[⟨2,-1,0,22⟩,⟨2,-1,1,11⟩,⟨2,-1,2,12⟩,⟨2,-1,3,21⟩,⟨2,-1,4,13⟩,⟨2,-1,5,20⟩,⟨2,-1,6,14⟩,⟨2,-1,7,19⟩,⟨2,-1,8,15⟩,⟨2,-1,9,18⟩,⟨2,-1,10,16⟩,⟨2,-1,11,17⟩]⟩,
⟨1,4,-2,0,0,[(1,2,0),(-1,-2,0),(2,-1,10)],2,-1,10,10,0,0,0,0,24,0,0,0,150129964861188799954454385056048784640426372674683211023799225076719732527673585059227694120406641311381808097541937790903282193377137929787778674493378587195051033162592984452481621594204170804720897639098167925777720365695838722075063100186904913702269729178865781674490225586359062777285836932416153788385732620340686599030591834685642868846080636346131475072573048954491469093319613998042499005790857655163072488102693102069080903227169417788034645317611311609270986421788862739984816087505900893084557214378626034975970626594512808020409882858592365394273827394609149283671092929109634226922602128534667269044579740025151473713691377523773810637948476763808937670009981089988077068406912523298800308563972986483793324785614269814808129257979196148473918703308922316126728137297443066075234304191923368761399262659641723448550416892732244334304626336925003166644843580573462882008785941422417395818818715408038519735078850239094956429,784159630279957145757349643249491762654086358796181208565590450803194057047534157469208775754674083747265879108367104579400439671512874631858584276982584399639605789970692107863007279013792775454708862505219607585504149870052442605,[⟨4,-2,0,34⟩,⟨4,-2,1,23⟩,⟨4,-2,2,24⟩,⟨4,-2,3,33⟩,⟨4,-2,4,25⟩,⟨4,-2,5,32⟩,⟨4,-2,6,26⟩,⟨4,-2,7,31⟩,⟨4,-2,8,27⟩,⟨4,-2,9,30⟩,⟨4,-2,10,28⟩,⟨4,-2,11,29⟩,⟨6,-3,0,46⟩,⟨6,-3,1,35⟩,⟨6,-3,2,36⟩,⟨6,-3,3,45⟩,⟨6,-3,4,37⟩,⟨6,-3,5,44⟩,⟨6,-3,6,38⟩,⟨6,-3,7,43⟩,⟨6,-3,8,39⟩,⟨6,-3,9,42⟩,⟨6,-3,10,40⟩,⟨6,-3,11,41⟩]⟩,
⟨0,0,0,0,0,[(0,1,0),(0,-1,0),(1,0,1),(-1,0,-2)],0,0,0,0,0,0,0,0,0,0,0,0,1767417678958532549670539944644671362021398917543128032539383963458687609104820880848751837708420980151960447749257018405756225646627467274161353399986640124569273541236157910277677098533916157175007038957417756902266356574638145912500090651266376845614716031594436890156027245572563693846778911720936095332398912205325505439694679721746101612258097778344762443040448447813710532685027014329500671912244084051099467471651909824022037054675856711022709640176060964315136,19896633220732983248495641051244013803368159698919215146059934622044248350484160300506061652228366001177271283482720,[⟨1,0,0,10⟩,⟨1,0,1,2⟩,⟨1,0,2,1⟩,⟨1,0,3,9⟩,⟨1,0,4,2⟩,⟨1,0,5,8⟩,⟨1,0,6,3⟩,⟨1,0,7,7⟩,⟨1,0,8,4⟩,⟨1,0,9,6⟩,⟨1,0,10,5⟩,⟨1,0,11,5⟩,⟨2,0,0,10⟩,⟨2,0,1,3⟩,⟨2,0,2,2⟩,⟨2,0,3,10⟩,⟨2,0,4,3⟩,⟨2,0,5,9⟩,⟨2,0,6,4⟩,⟨2,0,7,8⟩,⟨2,0,8,5⟩,⟨2,0,9,7⟩,⟨2,0,10,6⟩,⟨2,0,11,6⟩]⟩,
⟨1,2,0,0,0,[(0,1,0),(0,-1,0),(1,0,3)],1,0,3,2,0,0,0,0,2,0,0,0,71471446585722762107278259425367715824286670711905218269735783429398455996719369205269561250023215595035289285883846421330599246674471985758078633721533305599084585076125932414175670592103105811615527204725209846273587740088680125730084559225909350322015107385201624603782358477557477231199944097063956324731955064835307825985308599998727691942671929188467187186463877773772261793389934549582678759987155237478170448379378281863565767850620123466573988815063065643557362969231987890747697430527158688338827446667743955857783891590412469870455759397094560485045909198657502024923334059157405558617664391640266243382306429210095692532286617701794350208861134024571169684070851840016983016877185617700016547451654710194111087644424770027068819719584377247809223076442255519814944895448930172321793886677817005761062148975614308800410568350010031706472080941531755486816670248470000088213826432695601510530444726466590083602111232190111072645,783993800927048750287380884898353768013623111622175891182891443885863821188455824644380901433067861082769337241224742038817999080019953030788033163066260062200458286943565975490307290303289057984697098425368285203343420686395122053,[⟨3,0,0,11⟩,⟨3,0,1,4⟩,⟨3,0,2,3⟩,⟨3,0,3,11⟩,⟨3,0,4,4⟩,⟨3,0,5,10⟩,⟨3,0,6,5⟩,⟨3,0,7,9⟩,⟨3,0,8,6⟩,⟨3,0,9,8⟩,⟨3,0,10,7⟩,⟨3,0,11,7⟩,⟨4,0,0,12⟩,⟨4,0,1,5⟩,⟨4,0,2,4⟩,⟨4,0,3,12⟩,⟨4,0,4,5⟩,⟨4,0,5,11⟩,⟨4,0,6,6⟩,⟨4,0,7,10⟩,⟨4,0,8,7⟩,⟨4,0,9,9⟩,⟨4,0,10,8⟩,⟨4,0,11,8⟩]⟩,
⟨1,1,1,0,0,[(-1,1,0),(1,-1,0),(1,1,2)],1,1,2,2,0,0,0,0,12,0,0,0,1831598248391685299879454554790153902691408938580414343817559157758354018164560125074547813372264587132748830448171508536075197671207523490567421201530906884621148503637199156829867076569910363552913003355983158531103958814272804457758881102318018474700444264574179301317127099664081756954067215091100581246340637395731035843639739039315411099070348395453958923656753221277606012552936687233114237040120426910843838487068591532338093331544210122851566063084265382518805,14953342428256591647515565258423688937818486383654183557496892837938246964373148145032451625438997280435854619516949,[⟨1,1,0,3⟩,⟨1,1,1,13⟩,⟨1,1,2,12⟩,⟨1,1,3,5⟩,⟨1,1,4,11⟩,⟨1,1,5,6⟩,⟨1,1,6,11⟩,⟨1,1,7,6⟩,⟨1,1,8,10⟩,⟨1,1,9,7⟩,⟨1,1,10,9⟩,⟨1,1,11,8⟩]⟩,
⟨0,0,0,0,0,[(-1,-2,0),(1,2,0),(-2,1,1),(2,-1,-5)],0,0,0,0,0,0,0,0,0,0,0,0,288803998039760050383337960953548356158498314587118383478937390921208765038892998039026748813213431941979864837961703647563078880797777927705533695102336546840773260957853014467860531093323529367190774451154740616397090292387400548376,2382276835311971035463247078214214698697882213908813971476,[⟨-2,1,0,4⟩,⟨-2,1,1,13⟩,⟨-2,1,2,12⟩,⟨-2,1,3,4⟩,⟨-2,1,4,11⟩,⟨-2,1,5,5⟩,⟨-2,1,6,10⟩,⟨-2,1,7,6⟩,⟨-2,1,8,9⟩,⟨-2,1,9,7⟩,⟨-2,1,10,8⟩,⟨-2,1,11,8⟩]⟩,
⟨1,-2,1,0,0,[(-1,-2,0),(1,2,0),(-2,1,10)],-2,1,10,5,0,0,0,0,12,0,0,0,1846409015971271824701451217348425713208552905108130296062203600345347703181511439540183047948479072752483532903868359830954791463694262418326278713127090190856508565541646819530246292544493306087205554926859314116363721918215396324767266018180114350883499527108618013582440694833331523807224472810378152417510218890993137323244627886294643813854213953762898377044761690833473037486563672914528954272740612661711019018116431971445064608067125851950664573272734644248601,14954544899264813516066361838071265337623450274935826713976909108787750041168785940731782169430107550372903507066902,[⟨-4,2,0,16⟩,⟨-4,2,1,25⟩,⟨-4,2,2,24⟩,⟨-4,2,3,16⟩,⟨-4,2,4,23⟩,⟨-4,2,5,17⟩,⟨-4,2,6,22⟩,⟨-4,2,7,18⟩,⟨-4,2,8,21⟩,⟨-4,2,9,19⟩,⟨-4,2,10,20⟩,⟨-4,2,11,20⟩]⟩,
⟨0,0,0,0,0,[(0,-1,0),(0,1,0),(-1,0,1),(1,0,-2)],0,0,0,0,0,0,0,0,0,0,0,0,1737802773114889942531022619745519772768395316532424783055044856736331891232164742753800913660736210533801334490494768046182953059144401292122697850434203943764277840067241571957464257470295233887567761192553400869350480622821357894238730385709520768703315223183712799813874053616329761129380843600764666255225468942793971143695511898442351763949548516481578695743431557205865846290573805836842674933167774085364705657585611133976144645510531155930043423615913781445003,15205259754386509241844875087094998074739476528848417004592827296292848768945725498121625246321235979023552814383498,[⟨-2,0,0,11⟩,⟨-2,0,1,3⟩,⟨-2,0,2,2⟩,⟨-2,0,3,9⟩,⟨-2,0,4,3⟩,⟨-2,0,5,8⟩,⟨-2,0,6,3⟩,⟨-2,0,7,8⟩,⟨-2,0,8,4⟩,⟨-2,0,9,7⟩,⟨-2,0,10,5⟩,⟨-2,0,11,6⟩,⟨-1,0,0,10⟩,⟨-1,0,1,2⟩,⟨-1,0,2,1⟩,⟨-1,0,3,9⟩,⟨-1,0,4,2⟩,⟨-1,0,5,8⟩,⟨-1,0,6,2⟩,⟨-1,0,7,7⟩,⟨-1,0,8,3⟩,⟨-1,0,9,6⟩,⟨-1,0,10,4⟩,⟨-1,0,11,5⟩]⟩,
⟨1,-2,0,0,0,[(0,-1,0),(0,1,0),(-1,0,3)],-1,0,3,2,0,0,0,0,2,0,0,0,72469626779722208287766097176380475005705888167428173961631877942931779853728519013318144127570730906180373083782063753362096615783879854707865763534859507423320088771771969130432764550827646940245827045630522630956216297708864526931757579645925357420893183879195108520164388295940499155771393205748123771958851306055389557539431262221847695393260845104176571041741240244232917834087599960047696952996165783623610378853704190925971414649247068846125380719194497655390612447692196336217204275890500100332113037722726819154522552508455611419068629195014459705101181951501665386296448062777360789396803614011745735636556088332237003726164904538032570405670745647004914895319481996788581525618563703446297241040016209944641776262093114349463775158281736003513673347498936453220173286371329387803707635534484415045257501874971669103455834058689446399855124667104301502606640666929587641988440847378523101793162413306637535700848789304256848267,599141452237035101168758134935533040795060113486132984562227946575528659907304060839188804150114048555556172927957198491298201783186877210153411738985677671831200960525251689981259593894618453453548140598893683628251143332986290571,[⟨-4,0,0,13⟩,⟨-4,0,1,5⟩,⟨-4,0,2,4⟩,⟨-4,0,3,11⟩,⟨-4,0,4,5⟩,⟨-4,0,5,10⟩,⟨-4,0,6,5⟩,⟨-4,0,7,10⟩,⟨-4,0,8,6⟩,⟨-4,0,9,9⟩,⟨-4,0,10,7⟩,⟨-4,0,11,8⟩,⟨-3,0,0,12⟩,⟨-3,0,1,4⟩,⟨-3,0,2,3⟩,⟨-3,0,3,10⟩,⟨-3,0,4,4⟩,⟨-3,0,5,9⟩,⟨-3,0,6,4⟩,⟨-3,0,7,9⟩,⟨-3,0,8,5⟩,⟨-3,0,9,8⟩,⟨-3,0,10,6⟩,⟨-3,0,11,7⟩]⟩,
⟨1,-2,-2,0,0,[(-2,-4,3),(2,-2,1),(-2,2,-2)],-2,-4,3,12,0,0,0,0,24,0,0,0,73068549480775135249494107547402314822790507650440975414691448424254689736347267016171991856037422431489097824040104265703676217227582450903897484751416845821461550544412705578604189229221739687199191496253544707037025945950769359056815301971358905800587907284013981246681293994320516031606795555108665948633759831743633617035511190665235504672482619746290152904858131223420063731214793120087990567217667049401241296874025510350424520952752204251789738208895928789441912903057579384557255621755879555252074704470012398645526714196250155649511196669787091355671777642899198387364575704240949232708228658852051796461903760452166799974152800317412547250098123574786529008565985732618754423822305083853236608771203250489177473479732868159902802876533961740915278295613652768216214389328223918367895861937107181417349073724318200296505886294695375233935443150110522764955213404356928560076380985462721905081163985350344691106194143779809673602,783899040935368385420372933121649116189445162025140109420131877977460022470792233055345838084180926914825165824166223042872016335109356142227860665534153657158716503888124743718188572174960049203853986430284647110099555351783408098,[⟨-1,-2,0,34⟩,⟨-1,-2,1,23⟩,⟨-1,-2,2,24⟩,⟨-1,-2,3,33⟩,⟨-1,-2,4,25⟩,⟨-1,-2,5,32⟩,⟨-1,-2,6,26⟩,⟨-1,-2,7,31⟩,⟨-1,-2,8,27⟩,⟨-1,-2,9,30⟩,⟨-1,-2,10,28⟩,⟨-1,-2,11,29⟩,⟨0,-1,0,22⟩,⟨0,-1,1,11⟩,⟨0,-1,2,12⟩,⟨0,-1,3,21⟩,⟨0,-1,4,13⟩,⟨0,-1,5,20⟩,⟨0,-1,6,14⟩,⟨0,-1,7,19⟩,⟨0,-1,8,15⟩,⟨0,-1,9,18⟩,⟨0,-1,10,16⟩,⟨0,-1,11,17⟩]⟩,
⟨1,4,-2,0,0,[(2,-2,3),(-2,-4,1),(2,4,-2)],2,-2,3,12,0,0,0,0,24,0,0,0,71072173929805900465095250484314916882033386772408985318380270705925661578136457299909821710935079751007685931317080202906336849178076230252802607325420524860059819388057021554139823616043570718207484726120741924503400055517641285883176679376631243102102893865329163879610098629514901734323173206864105809805491575561169716008700494543968869468290179518207277712415570617806097016958940960989484419291288868785503359889956393464876000422338429418149356331364716548329368037641672198745546325992786568714709793239330996985827005098275083085113057915881864961688995774502230427362177917705609546740352840576661975922667441488273000595462701035333801031694697507275362605966179385993799885064183045255969712251287534559205822901811053756240893086388324805974103829868375631556885331613182357481112278855693752981256961456945149983007507572097941145233654420137257260983900296126281711980253388382473925496400799091680893160410368963821814156,856958716211635224268360869792282721031480015920101472434262351624029058306957893686158042379460020926261260583078121932929446066865844347127090910663222904627517846698092898135126585844329143899701481580178705418330626822276776428,[⟨1,-1,0,22⟩,⟨1,-1,1,11⟩,⟨1,-1,2,12⟩,⟨1,-1,3,21⟩,⟨1,-1,4,13⟩,⟨1,-1,5,20⟩,⟨1,-1,6,14⟩,⟨1,-1,7,19⟩,⟨1,-1,8,15⟩,⟨1,-1,9,18⟩,⟨1,-1,10,16⟩,⟨1,-1,11,17⟩,⟨3,-2,0,34⟩,⟨3,-2,1,23⟩,⟨3,-2,2,24⟩,⟨3,-2,3,33⟩,⟨3,-2,4,25⟩,⟨3,-2,5,32⟩,⟨3,-2,6,26⟩,⟨3,-2,7,31⟩,⟨3,-2,8,27⟩,⟨3,-2,9,30⟩,⟨3,-2,10,28⟩,⟨3,-2,11,29⟩]⟩,
⟨2,-2,-2,4,-2,[(-2,-4,3),(2,-2,3)],-2,-4,3,12,2,-2,3,12,24,24,1,1,16337352291635245643390954157860814108085830002152003443046759953431733171727468033538796125351754884704517579209930022238836898275381072194190633677899145725203153229418930591609301560328479549654542172462140590216878036210043138802003719140940902531535816223943671691489937807504504368607098514521993076571553221093761789744413587717174106075446776408149592313252612225669057872070828102540923780290395176238710962382012449674308930008499406516781506413873175409840984733979302997135477590649284778206148689428100319760316344253089718226055063644826013643727333749129419630468040713408457327492413738701252637558609259574977107803107735651206584274357673698568111739013527937268004413236245046525412543025342347087441305753827628837418728461289994340093561230072764399379174970179707281381266761666392379193320422935132755349526437886421111016971192197812072566573045998992491141381425056609046440963475808763710269380625463026296536664671392630636254305042419019058232377800542269737386473627335892038179544930815156710113746054301637004644353409223557508928894053746824040639973057612232678907540437218194908121935533502649485943279350604488682832720559058983585840205984236756971312191084320997871519491974865791442909483738603961460120119233137236405087806123529161086435122597242447972563631915596931318917967913312099371555765311512535164223865364719986772978906798079111076277764484616012294383830956058637579438678287072829871563804025743322299060922763156126563604948408704519087469558779524092494301707305240212892595150405286074105159601326543731187370101469208816446629760980151991940800760036015187855463474135492543831045540347640310773818898993571298746299715393602542906580646813796699141279291974071207328996180590123349535008467665712109723788803858398211107099720560009189483924593725557462575366626113663583196094686676890190677275003301401926113229177603469733738646969564922450077057681222682676162720926413261621245328051369338569005500668720347146603043781095658144246308280782571298877454514661041638975836591030258938244881254709448959165464464882783966388264600032331355489150094532982116484475609658047261479659820151635084180912300999062032991818283924484904039610932752443771726537045691352263896686770396376339706699848409318038135804819893252628144639629318536755268634369248554113822646816244946790634940686079814617996579750325430870561676442136957647755945635840404990201162644412105126105154830421682315318902302744286077786012344160557985716489473757394476683156400024753467652428447391816994473542970665180993667882894527981191697342527583012622969574727021427890008680053530693291908954302976633496233524079013147694029284617307055535705737290939927150184759209914631850524769583659357701642605759750241621080155535009857124377996699198234782811032596100880709757646059345737452218565034188241327237887380036270570110012226318661352755396069839577648075939438407427660700082633615498193836564657282631651323838932429134438402843314785381945324122155964843595655855652402351613114909393231113234970462249996468074920170400455853235143912011191150704836820953379818706406193359628196566757346525263958573425580225510141320512299168012152520758891144913058163336344023131448516795923057238300760144857295046016760734662610730177471997362594129659534751308645047232440694253588468734858649582396884907402089791867199574589874129272488649849103846877839160308473046364938214194905201684945454228091877841132342703370799002781104943430360841199281745976666089208551612658033876451930424184246856785283015431646004086499811492768075134118395466689767194647391061166427738389159476037292078050144492659963454997104611106290613828967807140993040343601320140903264010268067344963420259109615308387345681976548416488934847273654135808584202489365129983470885912900505863275995679283131485661870100261273594361538316013819690136410732071040501751150292352451200235527546306991138484395659262761318074324521706871703970036740332366796432683355939706504704095262787998684555742580493670024004071535749060085482295442071375317390008304228436142644012059499385878066492799017626663766255929789612398538494033692196176953805567573031233284828841102724780791604577513016848116389469039671241266424628975948035399615619121097526859445737989268826414903448786289448846280329595641745939500049860517592508804795678253932389089420415918311221507816529943654030390612045526464630560432108772666299167958595756591941639409389759943599153223644268622088166486998380395346615770645870501692867017647899267391300075783881118974400923429114585763623215259662291760819625759516868958391903904622756017518381363974773960217650334270030840922422210330802326735489318279135289657900768908235244637577406477087020109822930328474233961916878231776965780506277140201729803604023985479604797710087841130427840167890460021089435259384878034782374418016452330274966321526636245334952146527024763439265562635671355974298932648042382176665016028594420484746851020312058032069827594160942366880195583692481715725752817970955009947710157628684329557665602128958887421151748711310183704327658475592320620803358925683981365643797367333184878678764840435263212764235344100232712637253762050180499396672822750350849203702247782983887859272335779575719821185101936508949438706042353184414145434735269518695550693892632851833125681625170622085629675433098518051535800758906749760925148370098581875082501598768902488200901396067559734163377060282952515558214229360558258493211130603155479434239519343651269109306647374656773321016396761506279058070829216213495733454692212877826655456541162851348698837242787492630700800676232372810295646724148625489030697956340803921711890546570739533367111907069066273602757388837271958905490571765911637185889336369912131195519250933631768473910998222759169950225551799543356563168355639798456063677822786940405907035879400038013534882583226897653184860684719613190347142344278544109696909501534001653449942820584758101617004785572216931288722703301862795166060390057362251440868283481486616913009882567726618860081162794510699157607187654712550562687367585075553892107345461606400093031816539732145541872423610533191602213721705413466192653341656056112260898762014813865276745758369863079960362182904920509766216165179271594863791999816587622589353333825436954464210271616015913287578243626983428038355574591340678282883687858205358915281912088461330816423208392816090167912463674652450327495723056595162186047204417069856030973788958916350982877036007132804235609312942282726015601854345620530314296539289772116516637438056258401617189060580027235581324682861540936664914688260867307174084396253141342198554948778866923944096513823001731686604866476584091361751603127195439781461896586359236619791961453116107008058392640065263843031171005725210302455613322954769309883611110335869418471771099203846327651339724094565884595203333944944220851540538990224914438006756541110853217342040165534252946147691037473378669762615407329942270214614598921541975487104390335891954690331923369763953760146165366640380204405118281650163332984776137502489621774831574340335867808173152210625417744732688523602195018348113678818255110334870200740172519000882254410820426954919828360715065156009441708982001134320664690522924439027385404432116386680247010244695500327259109454655281749488336591802450061954971429889348605912998462374284042744569745638722756116213894578934325969991175296729294925297975447099702542899975901770350047538812410304003832409423678645658337732405162079032077750348047794107877480135945675029282005868210811085856532608817104258298691007275852426725708295490434993522795166435042160010817028296249264950529212052568477514515377754689151248998619966908955293682019821185087362733911375861153558639445961127169297122109136292889515234908760777746753175653958362730370694133097906700958418541674929112772948913808896937065431989173123329183241240461448425400651630738294336585840180755074444074247531515772645269224223361986546415677369812443602107187577842171006070558095711797450190190991394002027262666154457788280884259768609191786529826912393935725625108011050603705523743701756028452212877892741079221299345554190646727490737138143338531091398419258925754080400768567019807970119512348967182052333193533141893973265731846782275253427967757126544710785421228934908495331484710418864213580900394553347288471155543683866870190285719539218471338124406517220651997214777387206483686346519644869684036640856110704154627715034704195936689560997822129295343626198810555076756217451694648277153323488903399348324067762865201280237575384190907612684963658558625235138273559562521204040667580220571434997145851627323499044543826264126878835762075091867262604148755114242364569270518020011618583561051837128440441347551193417754998702095659330067168339479724216243941263656573701901913939680450491741822179650640188313355506896837297011391956552004033364622661657575236122910148162328808275923461701816034929729357608055806112770559698454574388970672305464644875159731771070172709053542265416210643077521377200902925340502410419057969948152425187982570974515653157885633410585575281366907476355046753389948295818917231966779986028312490482037694694148375161991700796663803458625932922956205525351894263359446401256668619201101485213132176460542122558944937675952244569576739042638329402543824160359716688223690349524339455565629028233540532704376326711467020183276373063227239722147815576924509182504846474555709339052197411397479012162630492956252543837809578585475567926571722922063797640970764892093803541468798851399060929291593579224055112872572306007385910169913643853634195265621913619220408463528775786582275883903318269442697417271055126870379309505115899229466164804323359516168244443930097285128871218787891754582790127376339705023118477732105302166137234959395038495392495874394397600945521227796025067263034377255279986423170349778092622102214714373531169697842448417097737002551134217681185414805184859777578297925326176590759828488763371912149185274135994200685874770380102757386683932279069557286225157525637857979152427760727363260566988941758449285477860142536062139845042121976825378621000698130578696626973045028392117527852109599194600170807115896343330525313979952293582632886131418609530854978343966084968506929816152344246338851652053431969898120780965015472063096674672649299500775003672095179184971487508117072774440514037733294127620682648699102056961110960114167462982614329785762574965291692967762710152919893709309535875261983113037768321835895263945908207829854768011496720764955177178461453179913339733957793517780413915422455187671881955353501144737355444018178997140940108038577396432326815749084718966298175581846171423654580004404101094672863569748948961061608881906355676069923904696518442075723540686290547095108188866505335269994148113336871228903137146324469471114632188118368679454091074427213731324183487771980462067712292772038132921615604759749562646888603341268812887855446960557179527541925732273991752853683423483056862356540455021801126728937912509225525482342867137523520573046179600849535582555184151683185670598730822530154398425805956855753304995858328006941148106291981463921743972156767511396609580844330218885156145211546109698288148050718475476359703090996870882021854245786039189900,110531773769176180740474701522036820325929641972273965518960159045382019267784192522916730792450636672354068067435921043567365629589480885702447248715878620576246896037309460386203635166040190397671320330048096753258024837836071874278245037615276709122009256230038681828813468013973993037370290349322544437954194966866888011976897071583885266519978927541732718704601398484537254694853770569308359608795439675461114427977757150922370136115047778563959962823311847772747555872507372062060916998842703646369129469991426916198054724780718376467546936511198312642838120250376214479270591581900366229649571697515217307489469902058448787749342813360378360208948838862049823764572335049419717586568135629964144785679969224074997034362991303041873106942065043265436325821088990543675958117142843895024915667602665167108555345443899756122644680067879510371163937749110653154411092551429076841713985489776470870336004004125265141820649208303755859055211908759033533216413745338252070773234389723853388924711201445282348255927818122026263549804668439447580682409392671975869074265447634912260342537879426701151639226726438020459066145535739455992513843774152041285575134162421216512985815971364457105006618400048470422303275738146721552247108686466626951404165588704403720495607612817536960074927585063134390626547218018676703651423274179141815121732601999997470580827660237995760593974225954538972986554210370795918555500911991999069363569781776297771409344100768480125440734892115538152667073848527060989224417626482364951840331356377801077434682256815881613736614900429382939646580988318917432004055197904354919605510290955920670409825411223889583947179953156401164374474457357066366941332651443451489866353935293372530181677262130361273328604050434098660156532509789995603631578789869674146955154900948279014802728012123302221261752714631827185120364043507517368157244532964046529255401769381781556960564164468675221507228773448297726780597019049149886087383856462336792148012526685731617106432692192542158442760926476077838031300228955751415006831270407438300734694944843460219700449887111754857146086828149827707907774387424120127722803059168781933123128120930323488527269220116950276395411853133874230955610001761767068446740041006052253778062337425675041077985480490376488276586317207719128873487952861993524807745408539913867722158899046393525623360056162430008192544051379246723613854433022238945422982143614837991328027080257382855714860871058757896817719304736133040901310092004741173055334003020831204730520655659883614824787302286552349061911075742529191740487284262377647185912215361089647220537537691257195775432181056054211389985719807311720837550211548735527443745467074403361389552871373038706191170062648693562438251219157893909056781938452802317003648084047261598188,[⟨-1,-3,0,46⟩,⟨-1,-3,1,35⟩,⟨-1,-3,2,36⟩,⟨-1,-3,3,45⟩,⟨-1,-3,4,37⟩,⟨-1,-3,5,44⟩,⟨-1,-3,6,38⟩,⟨-1,-3,7,43⟩,⟨-1,-3,8,39⟩,⟨-1,-3,9,42⟩,⟨-1,-3,10,40⟩,⟨-1,-3,11,41⟩,⟨0,-3,0,46⟩,⟨0,-3,1,35⟩,⟨0,-3,2,36⟩,⟨0,-3,3,45⟩,⟨0,-3,4,37⟩,⟨0,-3,5,44⟩,⟨0,-3,6,38⟩,⟨0,-3,7,43⟩,⟨0,-3,8,39⟩,⟨0,-3,9,42⟩,⟨0,-3,10,40⟩,⟨0,-3,11,41⟩,⟨0,-2,0,34⟩,⟨0,-2,1,23⟩,⟨0,-2,2,24⟩,⟨0,-2,3,33⟩,⟨0,-2,4,25⟩,⟨0,-2,5,32⟩,⟨0,-2,6,26⟩,⟨0,-2,7,31⟩,⟨0,-2,8,27⟩,⟨0,-2,9,30⟩,⟨0,-2,10,28⟩,⟨0,-2,11,29⟩,⟨1,-4,0,58⟩,⟨1,-4,1,47⟩,⟨1,-4,2,48⟩,⟨1,-4,3,57⟩,⟨1,-4,4,49⟩,⟨1,-4,5,56⟩,⟨1,-4,6,50⟩,⟨1,-4,7,55⟩,⟨1,-4,8,51⟩,⟨1,-4,9,54⟩,⟨1,-4,10,52⟩,⟨1,-4,11,53⟩,⟨1,-3,0,46⟩,⟨1,-3,1,35⟩,⟨1,-3,2,36⟩,⟨1,-3,3,45⟩,⟨1,-3,4,37⟩,⟨1,-3,5,44⟩,⟨1,-3,6,38⟩,⟨1,-3,7,43⟩,⟨1,-3,8,39⟩,⟨1,-3,9,42⟩,⟨1,-3,10,40⟩,⟨1,-3,11,41⟩,⟨1,-2,0,34⟩,⟨1,-2,1,23⟩,⟨1,-2,2,24⟩,⟨1,-2,3,33⟩,⟨1,-2,4,25⟩,⟨1,-2,5,32⟩,⟨1,-2,6,26⟩,⟨1,-2,7,31⟩,⟨1,-2,8,27⟩,⟨1,-2,9,30⟩,⟨1,-2,10,28⟩,⟨1,-2,11,29⟩,⟨2,-4,0,58⟩,⟨2,-4,1,47⟩,⟨2,-4,2,48⟩,⟨2,-4,3,57⟩,⟨2,-4,4,49⟩,⟨2,-4,5,56⟩,⟨2,-4,6,50⟩,⟨2,-4,7,55⟩,⟨2,-4,8,51⟩,⟨2,-4,9,54⟩,⟨2,-4,10,52⟩,⟨2,-4,11,53⟩,⟨2,-3,0,46⟩,⟨2,-3,1,35⟩,⟨2,-3,2,36⟩,⟨2,-3,3,45⟩,⟨2,-3,4,37⟩,⟨2,-3,5,44⟩,⟨2,-3,6,38⟩,⟨2,-3,7,43⟩,⟨2,-3,8,39⟩,⟨2,-3,9,42⟩,⟨2,-3,10,40⟩,⟨2,-3,11,41⟩,⟨2,-2,0,34⟩,⟨2,-2,1,23⟩,⟨2,-2,2,24⟩,⟨2,-2,3,33⟩,⟨2,-2,4,25⟩,⟨2,-2,5,32⟩,⟨2,-2,6,26⟩,⟨2,-2,7,31⟩,⟨2,-2,8,27⟩,⟨2,-2,9,30⟩,⟨2,-2,10,28⟩,⟨2,-2,11,29⟩,⟨3,-4,0,58⟩,⟨3,-4,1,47⟩,⟨3,-4,2,48⟩,⟨3,-4,3,57⟩,⟨3,-4,4,49⟩,⟨3,-4,5,56⟩,⟨3,-4,6,50⟩,⟨3,-4,7,55⟩,⟨3,-4,8,51⟩,⟨3,-4,9,54⟩,⟨3,-4,10,52⟩,⟨3,-4,11,53⟩,⟨3,-3,0,46⟩,⟨3,-3,1,35⟩,⟨3,-3,2,36⟩,⟨3,-3,3,45⟩,⟨3,-3,4,37⟩,⟨3,-3,5,44⟩,⟨3,-3,6,38⟩,⟨3,-3,7,43⟩,⟨3,-3,8,39⟩,⟨3,-3,9,42⟩,⟨3,-3,10,40⟩,⟨3,-3,11,41⟩,⟨4,-3,0,46⟩,⟨4,-3,1,35⟩,⟨4,-3,2,36⟩,⟨4,-3,3,45⟩,⟨4,-3,4,37⟩,⟨4,-3,5,44⟩,⟨4,-3,6,38⟩,⟨4,-3,7,43⟩,⟨4,-3,8,39⟩,⟨4,-3,9,42⟩,⟨4,-3,10,40⟩,⟨4,-3,11,41⟩]⟩,
⟨0,0,0,0,0,[(0,-2,1),(2,4,1),(0,2,-2),(-2,-4,-2)],0,0,0,0,0,0,0,0,0,0,0,0,286473231060378229225087202039759136048484553313446395236769570536039878011738227376374373464718275632105948972856428107748843538615992817032915205769046858088935268114125834307692293730608614079220961671762425724916673150188007858179,3169524435363948868491298279246630357678167141717085913187,[⟨3,-1,0,22⟩,⟨3,-1,1,12⟩,⟨3,-1,2,13⟩,⟨3,-1,3,21⟩,⟨3,-1,4,14⟩,⟨3,-1,5,20⟩,⟨3,-1,6,15⟩,⟨3,-1,7,19⟩,⟨3,-1,8,16⟩,⟨3,-1,9,18⟩,⟨3,-1,10,17⟩,⟨3,-1,11,17⟩]⟩,
⟨1,4,-2,0,0,[(0,-2,3),(2,4,1),(-2,-4,-2)],0,-2,3,4,0,0,0,0,24,0,0,0,227191356957205256322930356845934907680104437352003987105878752593146351731351331528891402211432253663418714147463113327644133177138676408502800908341606003699805750174073029505669502160911660525554412541376500681148232627909552093563511228348011784859121297726392158154591882240972209830219958362791732633411726245283351615816826272513115872531201143730146733354115599605238004003187557141467417896193829707752687039139505077782364649500497032779045365530276047812253658450955021476662431230909701014236480656512384749130511440570712292691609495856797659588402903516026233559250178708337008411949817969826417178765443894829286216922720254541833481033658145888415087057891674774375804632221011313291028742338190367421526571361656722814662884811467514569616051397477585580622623296479385678265457572831783365843887729982441802557732609751497552352812374812552037966481048288982827763841681662611996156093084851351585741063653521927142670340,793043345614992636199150950801108380720419408729438306620322621645536004403020342351182937289901308493589461451769235593740640818022659742897116145267598606052811916331800119537827098790624799197150765240069894879629504365736493156,[⟨5,-2,0,34⟩,⟨5,-2,1,24⟩,⟨5,-2,2,25⟩,⟨5,-2,3,33⟩,⟨5,-2,4,26⟩,⟨5,-2,5,32⟩,⟨5,-2,6,27⟩,⟨5,-2,7,31⟩,⟨5,-2,8,28⟩,⟨5,-2,9,30⟩,⟨5,-2,10,29⟩,⟨5,-2,11,29⟩,⟨7,-3,0,46⟩,⟨7,-3,1,36⟩,⟨7,-3,2,37⟩,⟨7,-3,3,45⟩,⟨7,-3,4,38⟩,⟨7,-3,5,44⟩,⟨7,-3,6,39⟩,⟨7,-3,7,43⟩,⟨7,-3,8,40⟩,⟨7,-3,9,42⟩,⟨7,-3,10,41⟩,⟨7,-3,11,41⟩]⟩,
⟨1,2,0,0,0,[(2,4,3),(0,-2,1),(0,2,-2)],2,4,3,4,0,0,0,0,2,0,0,0,73667496620479606273583984822094195612329851947138634468563120010229497298345873724562400789879934358975465764524247999485934423424888525985721481310848946480671246611668999180669237870440819312654550408255060684716427572095424140913812271269249555184301116994987274085636647638033998216090275173239793451248438904796629312764691818731726535334208285907183826562545440585302152647390290448659193709454935008509654163870691218354799920443382604254405833679417242201332766174601652214159990850983603538467828390126622426773301136645477118450197378283791662991250887265269336707430854944793691213006577089600686246592711027833867846685499447014365113338508567816165793754702281940812846799646550779396696201788743204423664216623233790872324128366907874187996682612971553502424563411957434566049091348001348510541066652387877660130687996358992655444028982590044140336625034129623104298017710621077900173433096876840447489378660069413854781455,784254389910268522901810407662877877697117820498170148644133979514433082811703709679090084842188525914248009253202078607330564541922647593997844789691474869164775487696939420910815591939168019668599272938602044232525870244501192815,[⟨4,-1,0,22⟩,⟨4,-1,1,13⟩,⟨4,-1,2,14⟩,⟨4,-1,3,22⟩,⟨4,-1,4,15⟩,⟨4,-1,5,21⟩,⟨4,-1,6,16⟩,⟨4,-1,7,20⟩,⟨4,-1,8,17⟩,⟨4,-1,9,19⟩,⟨4,-1,10,18⟩,⟨4,-1,11,18⟩,⟨5,-1,0,23⟩,⟨5,-1,1,14⟩,⟨5,-1,2,15⟩,⟨5,-1,3,23⟩,⟨5,-1,4,16⟩,⟨5,-1,5,22⟩,⟨5,-1,6,17⟩,⟨5,-1,7,21⟩,⟨5,-1,8,18⟩,⟨5,-1,9,20⟩,⟨5,-1,10,19⟩,⟨5,-1,11,19⟩]⟩,
⟨2,4,-2,2,0,[(0,-2,3),(2,4,3)],0,-2,3,4,2,4,3,4,24,2,1,12,993461914552648058625718712168433886068327497769023578360615410518230389931090316426551850776844856214748182020710250067038606177965410067928066100000766034050076564643962955743719537486442491767579747284037395602914179216008789747057810555542207157798037625736256607220287714537700063464273942467670629419606877685682075424062083136488032910993693937123559786859505222779031289137503439943046432044122846139811937059357291226124244664257423708082147072354093881002693354939496833240951871891529974359299778221524706731188945890993520131947269839204888656600394921950141287757603744078173932065402710538017935593682522566453273944926196326038166368528378079526723637843509960756555719540118933765326160758767095102199035899665812266514036822483452137341253973832183312736427524479580382223689573492695015314746741825997574311717402894775405908429564376569822647150712826203863354974481766020580098284285120885638834732298228454489463474658661776829542505329081484010049882712337059564772045965295829869449248589110842136486046331078008853373542131758323730181892400597723795789597344739191232391555399098582221298460137290056949285483274314739057922797557565836048050395965664041772698746693929170246359110808802238826411288539564192846542165632802888092869871301935147579185077419576875430562251366173308180274851111068286253875503409178262394875557264709011380319111387775297174685903313077778159045797648138594576239417233557333230997730530542726582032929231969115215710617444796234522484932911103252573669430763088550896637077514289880909281883860577239644870666197955302897646273530734760597457839711598124813814061163025190471423231556043541976591188308050122685355916295175849947266392911139184198970061803167252348118907190320320941472345559920469643530827460997411957065410374858122623641125791731132853157035423960171234941616897145918897937397870872771436842796194201599035400406737791668831793509202737978039130241857077047677091784981311921918313038245214556258604581722468416008834694371977591827761116234294572362522587012380955005995711758783213809505148394615266429707302066560562527145435012266928332149322839305530982675894444260884236700826209214882807885423617831605973295956857609309178426895281558241125800349761023048588444864203925931700918561144371720271158074026423197227736730674794559365101412037520966237134421892267240313768847174074621234976983196270681604524524288392202749189531845575093583151840631989840849576619436200263696469872499148646477932321420345261007953014368551924749280133597425058447415356474457635965410110327296472258327598529636690787635443083078596283494213180620124599665655423384694221986233564471229152588304708538514392763333906906498234596011793303427358227570869366362415569463287440146157802118718269751281445371009520417558365063087202354200479874549606047200869668134120423964138344041703772458748846301507481168807944559189594049354010070739323715330853472961276288953089083085459025593552844756107263093233628666624941851237363210690712283442626632893325829325889774707839109634261025588891222229415016413459528977050523996253856132463344468308457233803983963335249716651805550233957937756454990659988859827369589377115599638691712448009159646336065909224736885344417411789902420512142064037904639639629574208657056924625857339165892278033689243460758637809881316526171084517009798584117648752517399673035053352399176631583902519595106057735125348786755707407530393142318607056880091658690942626534512505863157651963341348200353742347013623013519731538664275769063140624304795615905046464427062442658095347807222252484187875253928445258193004497119674910208456940347875983219927552192927999959914711096765477038494024813713813032003454051873651050637680754938909301476415312428519611600863248,3002893011172075370699986054416701911067408059157396820548392878313413310353835796712188633814431512826906417533599411973690372288169859311275037226322213147585568022814889918891441360801000139763137282873715953622928466141202360985284256215227993077360230769637584082719899800011325614532192302114808593586090800292668222789158184343206047312887089814752559382270825030289684460040287301647809270496646785006602917839480218751188215144163889376961859574716935732132207149760554563858761691479139386630802362649671226503129782636332549140466826066064818732301710046611957901767940918840149047796519023269164033340992620072993929991393357113504466790509933682481873554897679428374290371132130813564491050767880212996551793670631991527255891826235176391787261864630288171097774541955984167663279132963754021265039994913808756010405361640853283555090662143186880265040440919931454863877732274101600776283258648283081361908039792,[⟨6,-2,0,34⟩,⟨6,-2,1,25⟩,⟨6,-2,2,26⟩,⟨6,-2,3,34⟩,⟨6,-2,4,27⟩,⟨6,-2,5,33⟩,⟨6,-2,6,28⟩,⟨6,-2,7,32⟩,⟨6,-2,8,29⟩,⟨6,-2,9,31⟩,⟨6,-2,10,30⟩,⟨6,-2,11,30⟩,⟨7,-2,0,35⟩,⟨7,-2,1,26⟩,⟨7,-2,2,27⟩,⟨7,-2,3,35⟩,⟨7,-2,4,28⟩,⟨7,-2,5,34⟩,⟨7,-2,6,29⟩,⟨7,-2,7,33⟩,⟨7,-2,8,30⟩,⟨7,-2,9,32⟩,⟨7,-2,10,31⟩,⟨7,-2,11,31⟩,⟨8,-3,0,46⟩,⟨8,-3,1,37⟩,⟨8,-3,2,38⟩,⟨8,-3,3,46⟩,⟨8,-3,4,39⟩,⟨8,-3,5,45⟩,⟨8,-3,6,40⟩,⟨8,-3,7,44⟩,⟨8,-3,8,41⟩,⟨8,-3,9,43⟩,⟨8,-3,10,42⟩,⟨8,-3,11,42⟩,⟨9,-3,0,47⟩,⟨9,-3,1,38⟩,⟨9,-3,2,39⟩,⟨9,-3,3,47⟩,⟨9,-3,4,40⟩,⟨9,-3,5,46⟩,⟨9,-3,6,41⟩,⟨9,-3,7,45⟩,⟨9,-3,8,42⟩,⟨9,-3,9,44⟩,⟨9,-3,10,43⟩,⟨9,-3,11,43⟩]⟩,
⟨2,2,0,1,1,[(1,-1,1),(0,2,1)],1,-1,1,2,0,2,1,2,2,12,6,1,121118344740063708391762330560087553049287834993560385256577182220057255534804532035021619838922641396747239754877015499478298504235210859406435294248409180868151200964069568071668330226314358218641070325086088731818854706393435160471559052583199124639054667818316501001728911411367708684557864402558244731270813555100658194151865391790924755635038122372184591952648350491339013146929692517989653080456419891251569881840623659884437498979838476836208115895192119620546863252461974983732574005952360153558739721124137444085226424543757292159448345187308262707617067488481394754064534524566000309655560566988923766995036399366740141792551506923236462033490923254209325616194462708303296408525213523059646639493410749092704162339597246183997981756125598799406959132480766571524786937584208666196306437193713053661285506931776267199563173832243837699817216709806756068264910090991378816416874491379665962269537975764282339668004342961745138240508389635934564990541442002071585701209396630547217931439952617206531471343268096912913708102965831120731856906217644704810344519215392364012992857611837253424878312041361902428287947635255249648994431583776796032781929405418097995965442817801072593347027392448842218419665051133537138055855309228772000173939539898307603548215706529400696620356314356488263540827464281891543524160503067066130956723649180070057417551036383490551115770881024493774818305300443640750679977500375467890529219159879289956404928248904109823343063486113143339654371155052594832018154278587253018089706090669191959878201931814303312634656599000436349893403703379309761197540028353953624410447857086501041953331997306782045106771674784360484959489120116317387666171608640758272102219917503845167844315157849522532908815060902369308488806913108028883974292467866820134425446991625414245887070673057622443169717683902857831653620865817198425866997189294387711074311,929295248203459684360073534176984214749931767176690312230129316766560783875773981637195748454001729488807514433987405600508689024059622428060995496552761318496218274366751658381963229364215069204918723782983025120576723865080487096871952660897606452832617114456749913889863762925972472175876499571700124970777750889908185776623365744719386511795906716420978116770230433037976557773547859600018842867958757524294793153287257776012257042535179872401564180078075911,[⟨2,1,0,4⟩,⟨2,1,1,14⟩,⟨2,1,2,13⟩,⟨2,1,3,6⟩,⟨2,1,4,12⟩,⟨2,1,5,7⟩,⟨2,1,6,12⟩,⟨2,1,7,7⟩,⟨2,1,8,11⟩,⟨2,1,9,8⟩,⟨2,1,10,10⟩,⟨2,1,11,9⟩,⟨3,1,0,5⟩,⟨3,1,1,15⟩,⟨3,1,2,14⟩,⟨3,1,3,7⟩,⟨3,1,4,13⟩,⟨3,1,5,8⟩,⟨3,1,6,13⟩,⟨3,1,7,8⟩,⟨3,1,8,12⟩,⟨3,1,9,9⟩,⟨3,1,10,11⟩,⟨3,1,11,10⟩]⟩,
⟨0,0,0,0,0,[(1,2,1),(-1,1,1),(-1,-2,-1),(1,-1,-2)],0,0,0,0,0,0,0,0,0,0,0,0,289578741093744236494990279970838055594613940888681755109111247400694177717868712942700307203794299635455270823155641599588764590549596200085241662212802989960572804253148033242780826067993239680836445818998894001372396121906120663048,2383438179589301079889554842112742058884137885152872497173,[⟨-1,1,0,3⟩,⟨-1,1,1,13⟩,⟨-1,1,2,12⟩,⟨-1,1,3,3⟩,⟨-1,1,4,11⟩,⟨-1,1,5,4⟩,⟨-1,1,6,10⟩,⟨-1,1,7,5⟩,⟨-1,1,8,9⟩,⟨-1,1,9,6⟩,⟨-1,1,10,8⟩,⟨-1,1,11,7⟩]⟩,
⟨1,1,1,0,0,[(1,2,2),(-1,1,1),(1,-1,-2)],1,2,2,3,0,0,0,0,12,0,0,0,74466062560140749964511475891896172086593843415412165855790206808191740373957055604576308677559835172001872924742426286056495848899518250067226072821002404494773922154701834293594263821630765102450157462199184638159983283607867127195489737900581611407544245146496737886736090610868870620478024630252248864106770488335225462583966043311037315140258607353957001021130197632260352388155183971456040265783096923393479225109807079007273400250511896754902779317324654695891839074377530684374303597335409306626083229181053870868367183641947958471075052344150459353336513468847998345257438796299008153755021191494089070509940265550404190040074320604111447267527900857761515448087874116751647855548139605826964907884174509221902829219641961820269490305575208223396740299728353298526770454993805429645604712910724090933326860089459997899607433150313678062575309187553499553101347367137067697873891595664348493937923327029163173880556950673163460628,598620274226116657438483449277820644066296362453915174186287179121115832368222426679611939960149155565364715188980264029970698797720863431744655588036552593153721130668286562258063975018985720666933690944534824646674028528753115168,[⟨0,1,0,2⟩,⟨0,1,1,13⟩,⟨0,1,2,12⟩,⟨0,1,3,4⟩,⟨0,1,4,11⟩,⟨0,1,5,5⟩,⟨0,1,6,10⟩,⟨0,1,7,5⟩,⟨0,1,8,9⟩,⟨0,1,9,6⟩,⟨0,1,10,8⟩,⟨0,1,11,7⟩,⟨0,2,0,14⟩,⟨0,2,1,25⟩,⟨0,2,2,24⟩,⟨0,2,3,15⟩,⟨0,2,4,23⟩,⟨0,2,5,16⟩,⟨0,2,6,22⟩,⟨0,2,7,17⟩,⟨0,2,8,21⟩,⟨0,2,9,18⟩,⟨0,2,10,20⟩,⟨0,2,11,19⟩]⟩,
⟨1,-2,1,0,0,[(-1,1,3),(1,2,1),(-1,-2,-1)],-1,1,3,3,0,0,0,0,12,0,0,0,1851345937222658813428291270556102201731348206801031339195324971104957533701452057943272601955602325573689650056834808081275580734086070855716891461633332272098887996433546453994299859183925390892547918969351309366168748964234484341241507194379877998516435306522837034922011463878997490356332950171965973209727325159419778254500010006145496848384100507096405892085509062531039425748860029189950196731420448427392983049744760543227217982627255414246832302041754884972553,14962360969388979670533754363109250533721111531224156678835035190577801791667055894859833726414968769215108352507927,[⟨-3,2,0,15⟩,⟨-3,2,1,25⟩,⟨-3,2,2,24⟩,⟨-3,2,3,15⟩,⟨-3,2,4,23⟩,⟨-3,2,5,16⟩,⟨-3,2,6,22⟩,⟨-3,2,7,17⟩,⟨-3,2,8,21⟩,⟨-3,2,9,18⟩,⟨-3,2,10,20⟩,⟨-3,2,11,19⟩]⟩,
⟨2,1,1,-2,1,[(1,2,2),(-1,1,3)],1,2,2,3,-1,1,3,3,12,12,1,1,405195174627453035544426762647153872617348000924362337155623387366611352284140165277844805710813293091788699185140794177097600412790128839882372398309711117074703887899109567366624843645731167440281442885016353392673935112000725293725522512779033147593654391987180739195468301516783599010486986165897366874339035434136245741446398625622474050203719427982496153135049271389614385282439341654752787436084463609242225539528961384462948952716578868027357721377373351313762642083163457032162703713795526404508244951625312298178809680549323490101573336489534426868058386262242745245826600065572623817715489794577609154863760044163942179512890732782366068597454869174104387157108819476878118507781222003841974498150233777753989734853928607955310451361687165998845389162620878199661633551556921749942427199675498807653774219530409585222871050588161526379027245306500204837369571354988902908341855039232083683972227035712395117798243809944561135338883731562117543864470380467648346275351636047625142370898731964092781616784946915939177750708080142480163049286112632488106011695871142279228541570600775272614702148503860061806653923096392646775015922310371680236373393428785938249714712921948301074187739191434748722613047460380813137577136921554913749331147377079268271812549345585069862873167526012026384294095170980688459007883635504905154573923175628863064609959465032641424555586242443993239945323424849998567141267952438740951928390094354463669014210175406797499758597664168627684659253775917155151954305662072506705536047486128268958451588860344615789844361655777734809163397395289205847802010030275532919324527811168366190881814561347824372540113197102591756074445841190928221306758419427019689632027228105567981012450405934927996375896052021914583950718681601706734883344523901513670608016645002046137744717230653924696822290279081795790591796136353828493113531503902003114034708108622425201755941933757983281201879751865728355951835250203399899057481064802578722405126045264311471714916471448339331083063425647013002626521909581805406518707110436953900604094891340037853792317913018709873572198033967900621979008446465379259558492443958989892380405390964961101785485124193261300774922168039500906669854326417006966289984255552232967758967894537366539113569392361562433936484786335570946061878764450070253259835981122905757007969891319140452496907326185665942936782597516801421317688628435034571950134543438430989353228918278279494694733694097459020190469523882586220479604119325380516543483314007388180326422637253682348217747107308157572518029809428829078004969495095473555555861684254888237845091085207550264823687084840933127005598166107803936858329171345870890432755666086498839636338759077753543673304858405763263520862308962643812515606363618087894206083685628381454216053677851099136061285952642505674104954902,1464902516420808471896730165525559894731319694377529813868930231427635998626835422230484323247433310216955641651307636841831649030302713767608140073503077627379534632505042448188437125533905321049544194522926969035640006085616206595819686131466994394753554060208476603306690905745085762728112655401426674497394210468001321077140726658269281989175032049095993520417118161378511796504172994418787576955423570601773214841564157182198988785563175985626930009185592751990606101250935518649476338787348060446815765250246371852408401843471809805747324396887652302278517673995056946192263248634420996942535595172319898817723652709068689471736759481902636723214997796894100578300381135839232237048889384,[⟨-2,2,0,14⟩,⟨-2,2,1,25⟩,⟨-2,2,2,24⟩,⟨-2,2,3,15⟩,⟨-2,2,4,23⟩,⟨-2,2,5,16⟩,⟨-2,2,6,22⟩,⟨-2,2,7,17⟩,⟨-2,2,8,21⟩,⟨-2,2,9,18⟩,⟨-2,2,10,20⟩,⟨-2,2,11,19⟩,⟨-2,3,0,26⟩,⟨-2,3,1,37⟩,⟨-2,3,2,36⟩,⟨-2,3,3,27⟩,⟨-2,3,4,35⟩,⟨-2,3,5,28⟩,⟨-2,3,6,34⟩,⟨-2,3,7,29⟩,⟨-2,3,8,33⟩,⟨-2,3,9,30⟩,⟨-2,3,10,32⟩,⟨-2,3,11,31⟩,⟨-1,2,0,14⟩,⟨-1,2,1,25⟩,⟨-1,2,2,24⟩,⟨-1,2,3,15⟩,⟨-1,2,4,23⟩,⟨-1,2,5,16⟩,⟨-1,2,6,22⟩,⟨-1,2,7,17⟩,⟨-1,2,8,21⟩,⟨-1,2,9,18⟩,⟨-1,2,10,20⟩,⟨-1,2,11,19⟩]⟩,
⟨0,0,0,0,0,[(0,2,1),(-1,-2,1),(0,-2,-2),(1,2,-1)],0,0,0,0,0,0,0,0,0,0,0,0,279525466330732399939001437383445857697529720608179559668272302778171516602484865140428645908571227963333773670035137143856953827399351914758395809546227055040471459448273588178484731533393241541139370694659362242062722994845769597338,2383809266547124459500216217390696252950512004332960350216,[⟨-3,1,0,5⟩,⟨-3,1,1,14⟩,⟨-3,1,2,13⟩,⟨-3,1,3,5⟩,⟨-3,1,4,12⟩,⟨-3,1,5,6⟩,⟨-3,1,6,11⟩,⟨-3,1,7,7⟩,⟨-3,1,8,10⟩,⟨-3,1,9,8⟩,⟨-3,1,10,9⟩,⟨-3,1,11,9⟩]⟩,
⟨1,-2,1,0,0,[(0,2,3),(-1,-2,1),(1,2,-1)],0,2,3,2,0,0,0,0,12,0,0,0,1782229052797967263627056683275108818473067587913627482540915498685655737042948020776167420946760845738870052152643463639435016912624018886694176189099742931151670064572944401810927197384482077328858894260158355511991887661917955961029632369891028623783337666686166455427005607823933311424645944480409863122434104698839965052145044213122013951954203648366713755009602077720761447588917829818216728223476016794525390541961477940137719963594605408667603206432803200917915,14964164676461467182126103692133899336712037239955439665199473571520251787553879733176042076845547546972411530903561,[⟨-5,2,0,17⟩,⟨-5,2,1,26⟩,⟨-5,2,2,25⟩,⟨-5,2,3,17⟩,⟨-5,2,4,24⟩,⟨-5,2,5,18⟩,⟨-5,2,6,23⟩,⟨-5,2,7,19⟩,⟨-5,2,8,22⟩,⟨-5,2,9,20⟩,⟨-5,2,10,21⟩,⟨-5,2,11,21⟩]⟩,
⟨1,-2,0,0,0,[(-1,-2,2),(0,2,1),(0,-2,-2)],-1,-2,2,2,0,0,0,0,2,0,0,0,75464216096227876437622776197144579448982543109526962561552823893584232166761763838905672041351626911816526407717009792807535054666393669319146391156654473685361648408820793816229465126222836706184329798835699814223244702607907123755001247378068823485485814563902819238232135532938540157515870565501234061473460129058490822529356850565875738290700994400537445238910932543357111014785588915127728736430430667070399141592860218022666648931062916057239987226962591376605186702612807720116732215301109396354583886607945114490379230455452813127953790455721986893637888879379597449961623151066203227259510489084790096835372928008723432844202676320850666478511259086603199028210282367338579799239849906810898672513566088349034162462268111992211170079366797316069952880634016471170923880310451037769249265821759573695477600132249836918906485224073490214062014714284824540351787082664196563713523554330845210993264512461697603831738604896793084314,598738723716464367491574982928983148948901527364580420147636844583813849338891873503272896369375036872905917229433460309725895276418198128163296400580251108587979831337962746923123136908691214979154216757292950862839950487110418842,[⟨-5,1,0,7⟩,⟨-5,1,1,16⟩,⟨-5,1,2,15⟩,⟨-5,1,3,7⟩,⟨-5,1,4,14⟩,⟨-5,1,5,8⟩,⟨-5,1,6,13⟩,⟨-5,1,7,9⟩,⟨-5,1,8,12⟩,⟨-5,1,9,10⟩,⟨-5,1,10,11⟩,⟨-5,1,11,11⟩,⟨-4,1,0,6⟩,⟨-4,1,1,15⟩,⟨-4,1,2,14⟩,⟨-4,1,3,6⟩,⟨-4,1,4,13⟩,⟨-4,1,5,7⟩,⟨-4,1,6,12⟩,⟨-4,1,7,8⟩,⟨-4,1,8,11⟩,⟨-4,1,9,9⟩,⟨-4,1,10,10⟩,⟨-4,1,11,10⟩]⟩,
⟨2,-2,1,-2,0,[(0,2,3),(-1,-2,2)],0,2,3,2,-1,-2,2,2,12,2,1,6,123730061058961017728457880983149281204802101299674517432154595154830762545243883660834258311652728022205923643184197333857053643406356644452156523796246382352106857233733162547798214359949870340794352541710190159453498060109160796859891607417560408310391943744642580227266409872830997001797146984655190189945688242186074438671973822512098674410670772249458547506510328401742337679467157802930218529327102631281115742296322547623383177874158066430434307901342105729194115236690874326448510175428559543999412650425887948069424240543273614772639075774989687354601101818706887732350336655787257208714391205657197923965969780964260788242316047114584095605070078700237690310177079836285570608800760332982051881263681347716954465101844884736758330351405524699049912874035736690194856619171536006954097423652786883074949978333382783233582783936978798677588658261044892318581717935238700547706403029678959202687256648608270179129608929919788971953802580085330481947040963647022823673395113317632465237828505523599448617455836656496759048309697378691292740453689516978956602080629687943075265516916717041347070838005176327684352414216513097648029826920760627603290905553679667369163508381831490905098062018133680904480597938010894178490855787595047856673064989956491281257840056214372040271033392385579678645670078071796085569483786985057935123398507060286688735401051573181058614902326960746358542593528266647339916153584686488493949407118139916149161130522109811546699032805093662811284982089475389103134874638882078334890382713485051330703282338905998335603985404421145357713615385341426046708205408910228116158957521531343551492232773859432373127577628903217162502252245540220314431027565737173260803939616369068159614903939255636154108948955198504118090385575788208527862796187393982144947260567359120796896140627998893367197529447318645773937860479460088757434382589447639879868827,929589480284261824584964770793830442154853718429830669259463914364309738712039240344169018188921501818738370418773457165823776247932453266994301826992296395177650188755785837470101492444404809622449175721230980326867041994105008604617096785362213817269141451867806194330013092733136614029401214608576823904950551689557332363523377500841802145656547030671514892567569759244819775622662692206168234446680205287382720795090264220689662442271881786472455672927289755,[⟨-7,2,0,19⟩,⟨-7,2,1,28⟩,⟨-7,2,2,27⟩,⟨-7,2,3,19⟩,⟨-7,2,4,26⟩,⟨-7,2,5,20⟩,⟨-7,2,6,25⟩,⟨-7,2,7,21⟩,⟨-7,2,8,24⟩,⟨-7,2,9,22⟩,⟨-7,2,10,23⟩,⟨-7,2,11,23⟩,⟨-6,2,0,18⟩,⟨-6,2,1,27⟩,⟨-6,2,2,26⟩,⟨-6,2,3,18⟩,⟨-6,2,4,25⟩,⟨-6,2,5,19⟩,⟨-6,2,6,24⟩,⟨-6,2,7,20⟩,⟨-6,2,8,23⟩,⟨-6,2,9,21⟩,⟨-6,2,10,22⟩,⟨-6,2,11,22⟩]⟩,
⟨0,0,0,0,0,[(-2,2,1),(0,-2,1),(2,-2,-2),(0,2,-2)],0,0,0,0,0,0,0,0,0,0,0,0,274091937328505833652778294091340446457467873498208538610151114610814698311393344500183912152755100012444042440939528167629708745763643333690729752948047112378212656591506069426667332520420113396229201407107033155360311840639761260957,2387281261723027923766065973009412305419353498075831861757,[⟨-2,-1,0,22⟩,⟨-2,-1,1,12⟩,⟨-2,-1,2,13⟩,⟨-2,-1,3,21⟩,⟨-2,-1,4,14⟩,⟨-2,-1,5,20⟩,⟨-2,-1,6,14⟩,⟨-2,-1,7,19⟩,⟨-2,-1,8,15⟩,⟨-2,-1,9,18⟩,⟨-2,-1,10,16⟩,⟨-2,-1,11,17⟩]⟩,
⟨1,-2,0,0,0,[(-2,2,3),(0,-2,1),(0,2,-2)],-2,2,3,4,0,0,0,0,2,0,0,0,76063163200233407832630011461932896477049275643264673196076610529746211074571890044888245192790816156264298230648175426707190541375470556898554059590103283411370989466296987475604056460834814487400592287770278548408136022810809279050584744807754783559179381422480716763198679649447533494682844057672220888076733953264824717723876529239482166397593065189349253657147433935827284686088182340354721415761623590766038276930398262999065068659998761090964930600319988622100309609941566021695754800696039921531707759107103211647081690282895986114685081594499102068864682766054027325663091606698846497145470635808461391513320903192512872359174236787215487245594524034375263251075317478589456627090152988493321169977011860290854194865899826704880205356126740293706854445176055545750594334204507251374810947870199412908047830487559209233051606098910999257357545425049473866601144688572322003611320636646527509387470850091427176097568879157758370205,599567870573212910901460990368390674822596909828669042226079368045127658732234081045690879727894010766124614573356533521115559495298186126005455336259437962410944704541440032478264450298949397726098611259310295712831644428079530397,[⟨-4,-1,0,24⟩,⟨-4,-1,1,14⟩,⟨-4,-1,2,15⟩,⟨-4,-1,3,22⟩,⟨-4,-1,4,16⟩,⟨-4,-1,5,21⟩,⟨-4,-1,6,16⟩,⟨-4,-1,7,21⟩,⟨-4,-1,8,17⟩,⟨-4,-1,9,20⟩,⟨-4,-1,10,18⟩,⟨-4,-1,11,19⟩,⟨-3,-1,0,23⟩,⟨-3,-1,1,13⟩,⟨-3,-1,2,14⟩,⟨-3,-1,3,21⟩,⟨-3,-1,4,15⟩,⟨-3,-1,5,20⟩,⟨-3,-1,6,15⟩,⟨-3,-1,7,20⟩,⟨-3,-1,8,16⟩,⟨-3,-1,9,19⟩,⟨-3,-1,10,17⟩,⟨-3,-1,11,18⟩]⟩,
⟨1,-2,-2,0,0,[(0,-2,3),(-2,2,1),(2,-2,-2)],0,-2,3,4,0,0,0,0,24,0,0,0,147334995611939633055395176723945888930782051139109310324855373430933903387886902751902033981876329529609983296077812195183903913748059291349269696483999277618776305030171322934053045261255899501838618565239181401612213289613091144341946231374199937267271632234972015289803474595397846452913073464788892265016273316664287612236142140490741503919176301888027952488271826953893557329148973149603784121606109498360678082279794472700486839096733305257015925487733323487460671177083757864069745036377515152407684249986428243827342021067922251285066067959100976536754190259529136266018619462195582103270248255114561445116061232275452777731292717936783176400488463612098017482607283618728693638188311845357344707861341833273446109984758895158858645904182109371500762809656006616180487251088077090156887136438282869866716882409822146045737825844227555794107289220009895237849866469160239616644651210791256287432351248568954243091992434040714289567,599591560480778344765554941725359529815013173012031198429336159353957903650869217621693644238758796331241328909938648442068622437809633134054304517671540133936137854983151146188644232233052646577002878649132309268051811441974379007,[⟨-4,-3,0,46⟩,⟨-4,-3,1,36⟩,⟨-4,-3,2,37⟩,⟨-4,-3,3,45⟩,⟨-4,-3,4,38⟩,⟨-4,-3,5,44⟩,⟨-4,-3,6,38⟩,⟨-4,-3,7,43⟩,⟨-4,-3,8,39⟩,⟨-4,-3,9,42⟩,⟨-4,-3,10,40⟩,⟨-4,-3,11,41⟩,⟨-3,-2,0,34⟩,⟨-3,-2,1,24⟩,⟨-3,-2,2,25⟩,⟨-3,-2,3,33⟩,⟨-3,-2,4,26⟩,⟨-3,-2,5,32⟩,⟨-3,-2,6,26⟩,⟨-3,-2,7,31⟩,⟨-3,-2,8,27⟩,⟨-3,-2,9,30⟩,⟨-3,-2,10,28⟩,⟨-3,-2,11,29⟩]⟩,
⟨2,-2,0,-2,-2,[(-2,2,3),(0,-2,3)],-2,2,3,4,0,-2,3,4,2,24,12,1,1004769753558338889331699236829231471055179500741371947725678127420582624946620433220106485803524364409059454388132197977195694006496559506814216074326604042784361753478236808051996776042454273865282050644267883151135312755067896943032168682914872256423049943957907155687126924406140694139901352446585905503343364785805945064256605433538935648663988107882885468483148935993323535190087681712552274832712586731045202071664307181881749949340563151097910241628932533691479269401365706531540916939666783596198545756994600269018091729291412545394840049550045067993549787719700237306872364844636613375979860544805569249727744597854900207971775105875392778966428561610283003079383008983181476636225525488629590300532632034275599017078752205408020654216175061971604865873901390169298248814275626314501938423518735715845417935929635926939864795942592809306110868777889135177505753902007386670922141146480754476369532603929648486623930878961727746661213286956065406319724603062263507169807615567976802289638262323108336453624010537638892530063815641883407408422294117423856581754263771979469287290693053675975286110239942000612764143677045823503125352568645990041697518777104287574418818010351170537009546163199456269379963098393244290346130530791311552866951542213598570105541334330716628579164976828757849610097520111348348580579851256555106715810049640454568058394488370991461567793522190087087101436953904996003077803331148452810405512202071861750301603990227207654245319827078603994484691338381645304634753529789658790524951367487144639660247780159275296495051156328437495368189977609813857365592810580869932643101941109310082396888960073312218789118475403251400886287400920036200186215559813132176302354527951946970534415893462101650202095771217339183384042451749052999467910350190061598704338029306272615522331820742758527394251623841352446167050307541585694189485716164890195955313303644860312782643369151660441829536519727481553521729546039372601222958645330917424514999714972284955427365031781349945462676047357763717884562340546394000799027779004078866282718340606602043901189147415956037271550860849092407462960159414365445764664895460975457165638867169181027698303499876292968063899760480451138392849415820221739687444243100963935612908020542807847953221556441796050478301137659784986891468217225376952366791683743750940875168530318810563766457741039579524746572158218592140070126077581617083467322125966954131908007646932722004829725666130067585725598417201871016641655179357007112380086630639745403315310877054354756811899365787578408770610553126608026582282574408948782563079452474359849599022700026686102446046577526774974179783263443742949034828220031019044815392558925963172854342516475724830732967765487592059687585116124975686280211381376694373571985618497706393798039736848061462040365842401235188258480921190691140989469725789534358356555500271003797733109083662918697523371556651609566945266416675532853959696848373180971042052798722882505208419015852474439743907441636348825524873580719656905996563478807538848160903040389539602753618074522630135226157669122430331827560732232658613547733017763641469919400877782135379622941046677809971597968822923682951016845889557649015616856936046119357412424654451793114104115691866538725897255983401865054290878537157423684971987131155895239926837005289635362775383866789517440975321752215893786107470715059945896762123819019722339042068892666325999523476072954879288930565089745653375368750204514364136431180071066087390274791594278653617581932943065516926391302435870124719334081216720420714189123036636800097745036152941067478023510161441869004149774233679035628026654078053743411751045937376261390678082315713851215217261231877829051216131120435371405345961562022964043031838348879496818805378900383,2311874795960221810044904409036962039658702172133084141735143220822273212424090430214464747094231795440552273375195967757367387228559731001908648272735383247462735632816614479554741839805200837394713151014746668942841007247131249631113355479805786798614416675200712752973030767284968816436328309720679372814298493394370917940229103912429245547585683016412839986672508610416841873201615707323037586616099159285067489144003212654764077321070251206826710443998842578745178525671176348047371976139715600866654682107009630378680746208754836322051418363484902065229573815693418575045900516603950115690563533488548851119391746956053557260784450741056656296053329141923871443147518336496094082939727809439630877048647937059578047965380555798354691754321737454309652408416437658767632588134090072246462889347554660131242806793217940301022216735681613928256915781454531822909580035647293038000865415543322201451447820852142315558338975,[⟨-6,-3,0,48⟩,⟨-6,-3,1,38⟩,⟨-6,-3,2,39⟩,⟨-6,-3,3,46⟩,⟨-6,-3,4,40⟩,⟨-6,-3,5,45⟩,⟨-6,-3,6,40⟩,⟨-6,-3,7,45⟩,⟨-6,-3,8,41⟩,⟨-6,-3,9,44⟩,⟨-6,-3,10,42⟩,⟨-6,-3,11,43⟩,⟨-5,-3,0,47⟩,⟨-5,-3,1,37⟩,⟨-5,-3,2,38⟩,⟨-5,-3,3,45⟩,⟨-5,-3,4,39⟩,⟨-5,-3,5,44⟩,⟨-5,-3,6,39⟩,⟨-5,-3,7,44⟩,⟨-5,-3,8,40⟩,⟨-5,-3,9,43⟩,⟨-5,-3,10,41⟩,⟨-5,-3,11,42⟩,⟨-5,-2,0,36⟩,⟨-5,-2,1,26⟩,⟨-5,-2,2,27⟩,⟨-5,-2,3,34⟩,⟨-5,-2,4,28⟩,⟨-5,-2,5,33⟩,⟨-5,-2,6,28⟩,⟨-5,-2,7,33⟩,⟨-5,-2,8,29⟩,⟨-5,-2,9,32⟩,⟨-5,-2,10,30⟩,⟨-5,-2,11,31⟩,⟨-4,-2,0,35⟩,⟨-4,-2,1,25⟩,⟨-4,-2,2,26⟩,⟨-4,-2,3,33⟩,⟨-4,-2,4,27⟩,⟨-4,-2,5,32⟩,⟨-4,-2,6,27⟩,⟨-4,-2,7,32⟩,⟨-4,-2,8,28⟩,⟨-4,-2,9,31⟩,⟨-4,-2,10,29⟩,⟨-4,-2,11,30⟩]⟩]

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
def hqAll : PLift ((List.range 32).all cfg.certRow = true) := ⟨by decide +kernel⟩

theorem hc : cfg.check = true := by
  have e : cfg.regs.length = 32 := by decide +kernel
  refine GalCert.Cfg.check_of_parts cfg hh (fun r hr => ?_) (fun r hr => ?_)
  · rw [e] at hr; interval_cases r
    exacts [hr0.down, hr1.down, hr2.down, hr3.down, hr4.down, hr5.down, hr6.down, hr7.down, hr8.down, hr9.down, hr10.down, hr11.down, hr12.down, hr13.down, hr14.down, hr15.down, hr16.down, hr17.down, hr18.down, hr19.down, hr20.down, hr21.down, hr22.down, hr23.down, hr24.down, hr25.down, hr26.down, hr27.down, hr28.down, hr29.down, hr30.down, hr31.down]
  · rw [e] at hr; exact GalCert.Cfg.all_range hqAll.down hr

set_option maxHeartbeats 0 in
theorem hV : cfg.vbound 70 = true := by decide +kernel

def aZ : ℕ → ℤ
  | 0 => 1
  | n + 1 => ((GalCert.ball adjL (0, 0, 2) (n + 1)).card : ℤ) - (GalCert.ball adjL (0, 0, 2) n).card

theorem ha (n : ℕ) (hn : 1 ≤ n) : aZ n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact GalCert.Cfg.card_step hc k

set_option maxRecDepth 100000 in
def Avals : List ℕ := [1,4,9,13,17,23,27,31,37,41,45,50,54,58,63,67,71,77,81,85,91,95,99,104,108,112,117,121,125,131,135,139,145,149,153,158,162,166,171,175,179,185,189,193,199,203,207,212,216,220,225,229,233,239,243,247,253,257,261,266,270,274,279,283,287,293,297,301,307,311,315,320,324,328,333,337,341,347,351,355,361,365,369,374,378,382,387,391,395,401,405,409,415,419,423,428,432,436,441,445,449,455,459,463,469,473,477,482,486,490,495,499,503,509,513,517,523,527,531,536,540,544,549,553,557,563,567,571,577,581]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA0 : (List.range' 0 4).map cfg.Af = [1,4,9,13] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA1 : (List.range' 4 4).map cfg.Af = [17,23,27,31] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA2 : (List.range' 8 4).map cfg.Af = [37,41,45,50] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA3 : (List.range' 12 4).map cfg.Af = [54,58,63,67] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA4 : (List.range' 16 4).map cfg.Af = [71,77,81,85] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA5 : (List.range' 20 4).map cfg.Af = [91,95,99,104] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA6 : (List.range' 24 4).map cfg.Af = [108,112,117,121] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA7 : (List.range' 28 4).map cfg.Af = [125,131,135,139] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA8 : (List.range' 32 4).map cfg.Af = [145,149,153,158] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA9 : (List.range' 36 4).map cfg.Af = [162,166,171,175] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA10 : (List.range' 40 4).map cfg.Af = [179,185,189,193] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA11 : (List.range' 44 4).map cfg.Af = [199,203,207,212] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA12 : (List.range' 48 4).map cfg.Af = [216,220,225,229] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA13 : (List.range' 52 4).map cfg.Af = [233,239,243,247] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA14 : (List.range' 56 4).map cfg.Af = [253,257,261,266] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA15 : (List.range' 60 4).map cfg.Af = [270,274,279,283] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA16 : (List.range' 64 4).map cfg.Af = [287,293,297,301] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA17 : (List.range' 68 4).map cfg.Af = [307,311,315,320] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA18 : (List.range' 72 4).map cfg.Af = [324,328,333,337] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA19 : (List.range' 76 4).map cfg.Af = [341,347,351,355] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA20 : (List.range' 80 4).map cfg.Af = [361,365,369,374] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA21 : (List.range' 84 4).map cfg.Af = [378,382,387,391] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA22 : (List.range' 88 4).map cfg.Af = [395,401,405,409] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA23 : (List.range' 92 4).map cfg.Af = [415,419,423,428] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA24 : (List.range' 96 4).map cfg.Af = [432,436,441,445] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA25 : (List.range' 100 4).map cfg.Af = [449,455,459,463] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA26 : (List.range' 104 4).map cfg.Af = [469,473,477,482] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA27 : (List.range' 108 4).map cfg.Af = [486,490,495,499] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA28 : (List.range' 112 4).map cfg.Af = [503,509,513,517] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA29 : (List.range' 116 4).map cfg.Af = [523,527,531,536] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA30 : (List.range' 120 4).map cfg.Af = [540,544,549,553] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA31 : (List.range' 124 4).map cfg.Af = [557,563,567,571] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA32 : (List.range' 128 2).map cfg.Af = [577,581] := by decide +kernel

set_option maxRecDepth 100000 in
theorem hAv : (List.range 130).map cfg.Af = Avals := by
  rw [List.range_eq_range']
  exact GalCert.Cfg.rmap_app cfg.Af 0 4 126 hA0 (GalCert.Cfg.rmap_app cfg.Af 4 4 122 hA1 (GalCert.Cfg.rmap_app cfg.Af 8 4 118 hA2 (GalCert.Cfg.rmap_app cfg.Af 12 4 114 hA3 (GalCert.Cfg.rmap_app cfg.Af 16 4 110 hA4 (GalCert.Cfg.rmap_app cfg.Af 20 4 106 hA5 (GalCert.Cfg.rmap_app cfg.Af 24 4 102 hA6 (GalCert.Cfg.rmap_app cfg.Af 28 4 98 hA7 (GalCert.Cfg.rmap_app cfg.Af 32 4 94 hA8 (GalCert.Cfg.rmap_app cfg.Af 36 4 90 hA9 (GalCert.Cfg.rmap_app cfg.Af 40 4 86 hA10 (GalCert.Cfg.rmap_app cfg.Af 44 4 82 hA11 (GalCert.Cfg.rmap_app cfg.Af 48 4 78 hA12 (GalCert.Cfg.rmap_app cfg.Af 52 4 74 hA13 (GalCert.Cfg.rmap_app cfg.Af 56 4 70 hA14 (GalCert.Cfg.rmap_app cfg.Af 60 4 66 hA15 (GalCert.Cfg.rmap_app cfg.Af 64 4 62 hA16 (GalCert.Cfg.rmap_app cfg.Af 68 4 58 hA17 (GalCert.Cfg.rmap_app cfg.Af 72 4 54 hA18 (GalCert.Cfg.rmap_app cfg.Af 76 4 50 hA19 (GalCert.Cfg.rmap_app cfg.Af 80 4 46 hA20 (GalCert.Cfg.rmap_app cfg.Af 84 4 42 hA21 (GalCert.Cfg.rmap_app cfg.Af 88 4 38 hA22 (GalCert.Cfg.rmap_app cfg.Af 92 4 34 hA23 (GalCert.Cfg.rmap_app cfg.Af 96 4 30 hA24 (GalCert.Cfg.rmap_app cfg.Af 100 4 26 hA25 (GalCert.Cfg.rmap_app cfg.Af 104 4 22 hA26 (GalCert.Cfg.rmap_app cfg.Af 108 4 18 hA27 (GalCert.Cfg.rmap_app cfg.Af 112 4 14 hA28 (GalCert.Cfg.rmap_app cfg.Af 116 4 10 hA29 (GalCert.Cfg.rmap_app cfg.Af 120 4 6 hA30 (GalCert.Cfg.rmap_app cfg.Af 124 4 2 hA31 (hA32))))))))))))))))))))))))))))))))

set_option maxHeartbeats 0 in
theorem hrec : ∀ k, (([(1, 11), (-1, 10), (-1, 8), (1, 7), (1, 5), (-1, 4), (-1, 2), (1, 1)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide)
    (GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 0 in
theorem hgfw : ∀ n < 70 + 2 * cfg.L, ((GalCert.csOf [1, -1, 0, -1, 1, 0, 1, -1, 0, -1, 1] 11).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem hsmall : ∀ n < 11, GalCert.conv aZ [1, -1, 0, -1, 1, 0, 1, -1, 0, -1, 1] n = ([1, 3, 5, 3, 1, 1, 1, 3, 5, 3, 1] : List ℤ).getD n 0 := by
  have e : aZ = fun n => if n = 0 then 1 else if n < 130 then (Avals.getD n 0 : ℤ) else (cfg.A n : ℤ) := by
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
theorem hgfZ : PowerSeries.mk aZ * ((X ^ 10 - X ^ 9 - X ^ 7 + X ^ 6 + X ^ 4 - X ^ 3 - X + 1) : PowerSeries ℤ) = (X ^ 10 + 3 * X ^ 9 + 5 * X ^ 8 + 3 * X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + 3 * X ^ 3 + 5 * X ^ 2 + 3 * X + 1 : PowerSeries ℤ) := by
  have hD : ((X ^ 10 - X ^ 9 - X ^ 7 + X ^ 6 + X ^ 4 - X ^ 3 - X + 1) : PowerSeries ℤ) = GalCert.polyOf [1, -1, 0, -1, 1, 0, 1, -1, 0, -1, 1] := by
    simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
  have hP : (X ^ 10 + 3 * X ^ 9 + 5 * X ^ 8 + 3 * X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + 3 * X ^ 3 + 5 * X ^ 2 + 3 * X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 3, 5, 3, 1, 1, 1, 3, 5, 3, 1] := by
    simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
  rw [hD, hP]
  exact GalCert.Cfg.gf_from hc hV aZ ha _ _ 11 (by decide) (by decide) hgfw hsmall

theorem hpx : SGBridge.pathOk adjL (0, 0, 2) [(1, 0, 2)] (1, 0, 2) = true := by decide +kernel

theorem hpy : SGBridge.pathOk adjL (0, 0, 2) [(0, 0, 1), (0, 1, 0), (-1, 1, 3), (-1, 1, 5), (-1, 1, 7), (-1, 1, 9), (-1, 1, 11), (-1, 1, 10), (-1, 1, 8), (-1, 1, 6), (0, 1, 4), (0, 1, 2)] (0, 1, 2) = true := by decide +kernel

def clsW : Fin 12 → (ℤ × ℤ) × List (ℤ × ℤ × Fin 12) := ![
  ((0, 1), [(0, 0, 1), (0, 1, 0)]),
  ((0, 0), [(0, 0, 1)]),
  ((0, 0), []),
  ((-1, 1), [(0, 0, 1), (0, 1, 0), (-1, 1, 3)]),
  ((0, 0), [(0, 0, 4)]),
  ((-1, 1), [(0, 0, 1), (0, 1, 0), (-1, 1, 3), (-1, 1, 5)]),
  ((-1, 0), [(0, 0, 4), (-1, 0, 6)]),
  ((-1, 1), [(0, 0, 1), (0, 1, 0), (-1, 1, 3), (-1, 1, 5), (-1, 1, 7)]),
  ((-1, 0), [(0, 0, 4), (-1, 0, 6), (-1, 0, 8)]),
  ((-1, 0), [(0, 0, 4), (-1, 0, 6), (-1, 0, 8), (-1, 0, 10), (-1, 0, 11), (-1, 0, 9)]),
  ((-1, 0), [(0, 0, 4), (-1, 0, 6), (-1, 0, 8), (-1, 0, 10)]),
  ((-1, 0), [(0, 0, 4), (-1, 0, 6), (-1, 0, 8), (-1, 0, 10), (-1, 0, 11)])]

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

end P312909

open PowerSeries OMA.S_oeis_a312909 in
theorem OMA.solution : type_of% @OMA.S_oeis_a312909.main := by
  refine ⟨?_, ?_⟩
  · have hm : PowerSeries.mk (fun n => (a n : ℚ)) = PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk P312909.aZ) := by
      ext n
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_map, PowerSeries.coeff_mk, ← P312909.hbr n]
      simp
    have hD : ((X ^ 10 - X ^ 9 - X ^ 7 + X ^ 6 + X ^ 4 - X ^ 3 - X + 1) : PowerSeries ℚ) = PowerSeries.map (Int.castRingHom ℚ) ((X ^ 10 - X ^ 9 - X ^ 7 + X ^ 6 + X ^ 4 - X ^ 3 - X + 1) : PowerSeries ℤ) := by
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, PowerSeries.map_X, map_one, map_ofNat]
    have hN : (X ^ 10 + 3 * X ^ 9 + 5 * X ^ 8 + 3 * X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + 3 * X ^ 3 + 5 * X ^ 2 + 3 * X + 1 : PowerSeries ℚ) = PowerSeries.map (Int.castRingHom ℚ) (X ^ 10 + 3 * X ^ 9 + 5 * X ^ 8 + 3 * X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + 3 * X ^ 3 + 5 * X ^ 2 + 3 * X + 1 : PowerSeries ℤ) := by
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, PowerSeries.map_X, map_one, map_ofNat]
    rw [hm, hD, hN, ← map_mul, P312909.hgfZ]
  · intro n hn
    rw [P312909.hbr n, P312909.hbr (n - 1), P312909.hbr (n - 3), P312909.hbr (n - 4), P312909.hbr (n - 6), P312909.hbr (n - 7), P312909.hbr (n - 9), P312909.hbr (n - 10)]
    exact P312909.hrecZ n hn
