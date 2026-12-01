import OMAStatements.S_oeis_a315902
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
    (Nat.add (Nat.mul (Nat.add (Nat.mul b 6) e) (ncases R.kind)) c))) 8191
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
  let pk := Nat.land (Nat.shiftRight R.predN (Nat.mul 16
    (Nat.add (Nat.mul b (ncases R.kind)) c))) 65535
  let r2 := Nat.land pk 63
  let b2 := Nat.land (Nat.shiftRight pk 6) 127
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


namespace P315902
open OMA.S_oeis_a315902

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 14) := [
⟨0,0,0,0,0,[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)],0,0,0,0,0,0,0,0,0,0,0,0,5007229412522190645196412687606520971296112072035107228352232128316954492645536950928747641787852911115860073697034676549463238248555373766440583826169276083067382276464932754587869183841290497715400190850457352975596401113879996156092843436265146153103316960856423633774740279739787882422223021643265871389159391536370987123658,17165903543599291399358031460331721305726523581394476547907960972426,[⟨0,0,0,4⟩,⟨0,0,1,4⟩,⟨0,0,2,3⟩,⟨0,0,3,3⟩,⟨0,0,4,4⟩,⟨0,0,5,4⟩,⟨0,0,6,2⟩,⟨0,0,7,3⟩,⟨0,0,8,1⟩,⟨0,0,9,1⟩,⟨0,0,10,2⟩,⟨0,0,11,2⟩,⟨0,0,12,0⟩,⟨0,0,13,1⟩]⟩,
⟨0,0,0,0,0,[(1,-1,0),(-1,1,0),(-1,-1,1),(1,1,-2)],0,0,0,0,0,0,0,0,0,0,0,0,22468877400580818991466019951723752434212098558007010508277148195588583162043393095751481823616304157311200837584007890747990419803527382631085183439646236243953647449762998358514799983030685198876346593896761283427873563826103733358469927954018275592947144717969162452412717987065214953231677838883069351030986155005495864434781,7030217135028428239060111233656361726203048257452776401321536332061,[⟨-1,-1,0,12⟩,⟨-1,-1,1,12⟩,⟨-1,-1,2,11⟩,⟨-1,-1,3,6⟩,⟨-1,-1,4,11⟩,⟨-1,-1,5,6⟩,⟨-1,-1,6,10⟩,⟨-1,-1,7,6⟩,⟨-1,-1,8,9⟩,⟨-1,-1,9,8⟩,⟨-1,-1,10,9⟩,⟨-1,-1,11,7⟩,⟨-1,-1,12,9⟩,⟨-1,-1,13,8⟩]⟩,
⟨1,-2,-2,0,0,[(1,-1,0),(-1,1,0),(-1,-1,4)],-1,-1,4,4,0,0,0,0,16,0,0,0,1622621390708240205892861307737536508629580728130852111825686492401569782103203673771385918031038129080944328332125639770862853188941010806890168623781733595473476662076717524793431183384343673077523158682907761516196714299369630923461074641743259226620768270310696818109837419396104393029597524047721635124888226966724716794643901786365734746992408827131345121959430585199294277892944825497894323903278139778072417641990362045002568035621584690974328174136034152269319047315223030495677868329493091498620233244899958450295662356000767986990795921021053172362005598912996492854180229243782697878351312259102152275577128253778213366531053456366235453531252018699994720597632698401886415010893097208682484376296284796589053670942020215788775012847317959885676475175295002124930901438408160576070648267137236381174103326505668099104822531883211760651425870965550856190385940231010620490452949673532557838861496686959367208815561046171258810693936553593481830927272709087005891722601087686149924182040216007680197534808862972976720000939792816869295718990588018372888107668204267905239290811069196170691307509565433040768252329446119039294676773986758163903770191381763920683800268648948895291639234424008557865183818077513126103784809551588006617942409297182309670568158147155224183283320455652355528618559760314916959,144989783154420171130922807239986674677015752457482458448666415316791992051298838548652384517922673552023971039929465570135389489661446994884055997046272456780004794459564038831799590325687883352321266820128723112814865608508765906872972811157860301550691323080700010783,[⟨-3,-3,0,28⟩,⟨-3,-3,1,28⟩,⟨-3,-3,2,27⟩,⟨-3,-3,3,22⟩,⟨-3,-3,4,27⟩,⟨-3,-3,5,22⟩,⟨-3,-3,6,26⟩,⟨-3,-3,7,22⟩,⟨-3,-3,8,25⟩,⟨-3,-3,9,24⟩,⟨-3,-3,10,25⟩,⟨-3,-3,11,23⟩,⟨-3,-3,12,25⟩,⟨-3,-3,13,24⟩,⟨-2,-2,0,20⟩,⟨-2,-2,1,20⟩,⟨-2,-2,2,19⟩,⟨-2,-2,3,14⟩,⟨-2,-2,4,19⟩,⟨-2,-2,5,14⟩,⟨-2,-2,6,18⟩,⟨-2,-2,7,14⟩,⟨-2,-2,8,17⟩,⟨-2,-2,9,16⟩,⟨-2,-2,10,17⟩,⟨-2,-2,11,15⟩,⟨-2,-2,12,17⟩,⟨-2,-2,13,16⟩]⟩,
⟨0,0,0,0,0,[(1,2,0),(-1,-2,0),(2,-1,1),(-2,1,-5)],0,0,0,0,0,0,0,0,0,0,0,0,5078477377877344022145877185599972578506169800267002230536828853678594933303408186869404324811085637716398457617451051221586373209285012124588196496727083114156354853521230890297643069382445752269964904632375236687891380057220177746669938853405143222866897678617255669496594187434281538977440129706667612945887331103708618522700,13718370302346829941940913396574356215921641191146750250427892310284,[⟨2,-1,0,12⟩,⟨2,-1,1,12⟩,⟨2,-1,2,11⟩,⟨2,-1,3,7⟩,⟨2,-1,4,12⟩,⟨2,-1,5,8⟩,⟨2,-1,6,10⟩,⟨2,-1,7,9⟩,⟨2,-1,8,10⟩,⟨2,-1,9,8⟩,⟨2,-1,10,10⟩,⟨2,-1,11,9⟩,⟨2,-1,12,9⟩,⟨2,-1,13,9⟩]⟩,
⟨1,2,-1,0,0,[(1,2,0),(-1,-2,0),(2,-1,10)],2,-1,10,5,0,0,0,0,8,0,0,0,269800817241911310819604132327645157173222657589040745047036357827187237579465715675505431008663476260518147904902241188276182216452951548012377216908611054336616403496448875315659444958298107680658779023339776733183063029409053213593906843946909932786579801864568676264670524792249177668665420420504734594218579092645030309398578799874385752625263270555768892845474871672251610284030859234911963289939051146145865493310169795709764653106876822907816703452970451587656497919283397907476715049188789957742910055828453653512911792114292649884974420984916342042634772502768192408376322851547789265239859393146673134319398985039804082601556082171414484693401678,369857599417612762198112036340557983255994697655237390849161193007498852017164994614690755828213539074257992388767422047978422212108558,[⟨4,-2,0,20⟩,⟨4,-2,1,20⟩,⟨4,-2,2,19⟩,⟨4,-2,3,15⟩,⟨4,-2,4,20⟩,⟨4,-2,5,16⟩,⟨4,-2,6,18⟩,⟨4,-2,7,17⟩,⟨4,-2,8,18⟩,⟨4,-2,9,16⟩,⟨4,-2,10,18⟩,⟨4,-2,11,17⟩,⟨4,-2,12,17⟩,⟨4,-2,13,17⟩]⟩,
⟨0,0,0,0,0,[(0,1,0),(0,-1,0),(1,0,1),(-1,0,-2)],0,0,0,0,0,0,0,0,0,0,0,0,266057718304663684728742662608963869174477111778762903152933918435447870494406855278213124593086913397642018439838726024063852986937565744095686771707742492511101533152375871530745565859391378902250645874485431758470701514175190824251595371264688298470165745921024194175804524322931948428510011433930811934388568292215533251225314400072787990692670917665646688269077094560717150358884049733091016025577934404095127801354446166392254959424721027869548529188996628373602475377821502129778783347457121324815892948929674313621102842957043666116987204559877912291224778397115041899703579572624777741708590231805642062223420526203467740445865254768846071241113664,472791618928846979582386418810121012385481243348808061196385499698492421170334187196440471199687471538120684717848003097294611069362240,[⟨1,0,0,5⟩,⟨1,0,1,5⟩,⟨1,0,2,4⟩,⟨1,0,3,4⟩,⟨1,0,4,5⟩,⟨1,0,5,5⟩,⟨1,0,6,3⟩,⟨1,0,7,5⟩,⟨1,0,8,3⟩,⟨1,0,9,3⟩,⟨1,0,10,4⟩,⟨1,0,11,4⟩,⟨1,0,12,2⟩,⟨1,0,13,3⟩,⟨2,0,0,6⟩,⟨2,0,1,7⟩,⟨2,0,2,6⟩,⟨2,0,3,6⟩,⟨2,0,4,7⟩,⟨2,0,5,7⟩,⟨2,0,6,5⟩,⟨2,0,7,7⟩,⟨2,0,8,5⟩,⟨2,0,9,5⟩,⟨2,0,10,6⟩,⟨2,0,11,6⟩,⟨2,0,12,4⟩,⟨2,0,13,5⟩]⟩,
⟨1,2,0,0,0,[(0,1,0),(0,-1,0),(1,0,3)],1,0,3,2,0,0,0,0,4,0,0,0,748902193318584007295326416468531731085489080731129319088477167978426098607799263418072707106630395518802446974092579064963966794133824633590248001942434903511428329489472094657991645293721742526993818700557521260233933004010850841610955581995041600154405190646490870321148295070261344718748860342242251737881228337534469415452946516581309093804601449909510900164393798762339857085396895067177754336017820305886541772019169572507836738363071520661931286037309242791746296804833590232134229024543996315863278262029848971423576074652401903191563419207811348035433149891975727332266922927134800701344343787370866080855058961929402622067996504776812672587246758179987416887782079182273448967778331868058640187467142260030560434874314793607057360445990080076042812984182415240990512820272685547125496872750750163693183903519181468774849992670292753392695623228913509001804079353294708622763180844181082649831703497215917301020256383515395713019083704986997769260423689572420896907841480588914058943599236732962492947136250397030419372438908401250484254022970864555804013661842414590742668878363989568893470884624637229904271377289228047941283437625852569868589053811141222731965494034977914128944448895182962397875415911836352675034882095934498719149624632393706490012145907002887723378234471537529664530298988452692933,343651420801267579549143128118861836196306894830107791297934639938930206888294291726364134916223636582933293535417719357209789485943517071887663851779445572213297261092699817923129350438248424237971813394939857883538525221588241538852414694246949753705693184220851495877,[⟨3,0,0,8⟩,⟨3,0,1,9⟩,⟨3,0,2,8⟩,⟨3,0,3,8⟩,⟨3,0,4,9⟩,⟨3,0,5,9⟩,⟨3,0,6,7⟩,⟨3,0,7,9⟩,⟨3,0,8,7⟩,⟨3,0,9,7⟩,⟨3,0,10,8⟩,⟨3,0,11,8⟩,⟨3,0,12,6⟩,⟨3,0,13,7⟩,⟨4,0,0,10⟩,⟨4,0,1,11⟩,⟨4,0,2,10⟩,⟨4,0,3,10⟩,⟨4,0,4,11⟩,⟨4,0,5,11⟩,⟨4,0,6,9⟩,⟨4,0,7,11⟩,⟨4,0,8,9⟩,⟨4,0,9,9⟩,⟨4,0,10,10⟩,⟨4,0,11,10⟩,⟨4,0,12,8⟩,⟨4,0,13,9⟩]⟩,
⟨1,1,1,0,0,[(-1,1,0),(1,-1,0),(1,1,2)],1,1,2,2,0,0,0,0,8,0,0,0,270831903167931018916113279403561397906096809737062337635707478375315771774919228986538701074309203642236353961841933469426077990458215488943809398402025086165152896781389605410327527532965212637354441415131989510609993289905890323677383223343548786314889256145713810183866959962974269733665917344544529515558413718478158934722582182842966321885091450220697829994014815950916773232744204764196750722876620967193986351833651795743447927398960447010209166000895492313170434905010700480829831219216844954617863847059139445770658089690139075724391753857008320124999185363585549794747547438702756215197639747290152577539986053014510585545997450627293385356656726,369181057689052666549248614238746438679795793840075552563179842167659982822107771513024060653680368787333180420176366537717538064982213,[⟨1,1,0,5⟩,⟨1,1,1,6⟩,⟨1,1,2,7⟩,⟨1,1,3,11⟩,⟨1,1,4,8⟩,⟨1,1,5,12⟩,⟨1,1,6,7⟩,⟨1,1,7,11⟩,⟨1,1,8,8⟩,⟨1,1,9,10⟩,⟨1,1,10,9⟩,⟨1,1,11,10⟩,⟨1,1,12,9⟩,⟨1,1,13,9⟩]⟩,
⟨0,0,0,0,0,[(-1,-2,0),(1,2,0),(-2,1,1),(2,-1,-5)],0,0,0,0,0,0,0,0,0,0,0,0,5110865692058147119897920000988987264777769176188836782250540182922440752906594805939826356032311650940277452557039012879123254552735882220049917356135751846666515580790790615475041647895242557055682067066268528529916774533385910057048810852359899215478026191038391364968652048624560172121907093302722268817353496539560602181721,3636774936456566267456928627481117511085995445592454266903945961674,[⟨-2,1,0,6⟩,⟨-2,1,1,5⟩,⟨-2,1,2,6⟩,⟨-2,1,3,11⟩,⟨-2,1,4,6⟩,⟨-2,1,5,11⟩,⟨-2,1,6,7⟩,⟨-2,1,7,10⟩,⟨-2,1,8,8⟩,⟨-2,1,9,9⟩,⟨-2,1,10,7⟩,⟨-2,1,11,9⟩,⟨-2,1,12,9⟩,⟨-2,1,13,8⟩]⟩,
⟨1,-2,1,0,0,[(-1,-2,0),(1,2,0),(-2,1,10)],-2,1,10,5,0,0,0,0,8,0,0,0,271862989088829267816513309922688423849519597542343989799511164676749658918244490593046576326170133241381686669064045429791124720230946482734613193357520001893177634517506501922422124197474826463120410575150178663776996074381512674725173635768523303508927662120641258120232899561875918945843888756747757493248299018226711334430389542893172682798977037893754554340421651972132458417277789855791296354693216602827065523890097573140299874503881555429273546085747733418809408595903801331966049925136908482020333906278247440228661479690738883824420764500825014305581803726250343392609070838253654700206295561288450872494989992896658395982097230552518373822644314,98054187314554695594538542045888842925412822273993260458029009683367094789183149014944741634906647737833870377437888693871581538837595,[⟨-4,2,0,14⟩,⟨-4,2,1,13⟩,⟨-4,2,2,14⟩,⟨-4,2,3,19⟩,⟨-4,2,4,14⟩,⟨-4,2,5,19⟩,⟨-4,2,6,15⟩,⟨-4,2,7,18⟩,⟨-4,2,8,16⟩,⟨-4,2,9,17⟩,⟨-4,2,10,15⟩,⟨-4,2,11,17⟩,⟨-4,2,12,17⟩,⟨-4,2,13,16⟩]⟩,
⟨0,0,0,0,0,[(0,-1,0),(0,1,0),(-1,0,1),(1,0,-2)],0,0,0,0,0,0,0,0,0,0,0,0,263996007957555348320435533846854494750072460464212467604123411134220590312992759119387457237064108326779299677146938715652312332326679356822383277794734816586792508765533930431403459012151040896149883486318138024183020170839297680268606883831799794318122036317868548303409042483146777306145883706176847483251295126371947223577928219428855923672526938574929959054330644731095131941595591680615024765812608184760451618991140193230071361860707103415644803445496615620591302380859468974088993183095017041326051418923570812100841097425139433673552943796700150696054059234150201834697253262624142041934525697290218896532498814369803995962721809712556368836256715,190233161859076178597696331714794425237882163241994658815400250209451033153249090948799620249521786260131079079620450415539802537075851,[⟨-2,0,0,7⟩,⟨-2,0,1,6⟩,⟨-2,0,2,5⟩,⟨-2,0,3,5⟩,⟨-2,0,4,4⟩,⟨-2,0,5,4⟩,⟨-2,0,6,5⟩,⟨-2,0,7,3⟩,⟨-2,0,8,4⟩,⟨-2,0,9,4⟩,⟨-2,0,10,3⟩,⟨-2,0,11,3⟩,⟨-2,0,12,4⟩,⟨-2,0,13,3⟩,⟨-1,0,0,5⟩,⟨-1,0,1,5⟩,⟨-1,0,2,4⟩,⟨-1,0,3,4⟩,⟨-1,0,4,3⟩,⟨-1,0,5,3⟩,⟨-1,0,6,3⟩,⟨-1,0,7,2⟩,⟨-1,0,8,2⟩,⟨-1,0,9,2⟩,⟨-1,0,10,1⟩,⟨-1,0,11,1⟩,⟨-1,0,12,2⟩,⟨-1,0,13,1⟩]⟩,
⟨1,-2,0,0,0,[(0,-1,0),(0,1,0),(-1,0,3)],-1,0,3,2,0,0,0,0,4,0,0,0,753739944603385963340096677499410475135386958004880155439336255763392977846944321098155541695529009794944514334640683582628970620375405808098432268747518474758138258860040904100442300716908733744149830931525964401451482372535834630869585606887830688777520345381712203030307575442122299582516268622714951994755917166240000706633504562869744552592201959508439979134998097788235481967566010408821434731507518772202786966646123068290128155958763138313669669772121562877631753601270637139357041382564778300616661330804213602332121820394104092541762157279460271166499246182602656918625962008821671821467249022121598218377459511889580872204208744056978470954355548122018629065060308289952832784988959284624536461534847353349726660516288059612222375315373716115603005188215883856592936421854777678969395006293036789591000874136234408785918640981875319026767947718202189618272871298682210590871345872834272575667767720681628009251644878912478155787272589684437969060295854953284013551544101800327675060206519495651156009947909064460479887249358368469520792848485982982984303348914017366309002762164393685409830095803338034666582721533537820000646607353063777678475878379547453519013858312820234994526219687732172658837256024560745599039856405115924225401459347800993737827427303845097581596705828002376057009322651889001419,138355367848535554206984496542648583373914463108718179288715127247151966103290505288733449143721129942577651849799735286217877361630991706544704021571830569942336358320187366329160802946845093948923644100980542767394733054530699884992201549560580943680177146329574352011,[⟨-4,0,0,11⟩,⟨-4,0,1,10⟩,⟨-4,0,2,9⟩,⟨-4,0,3,9⟩,⟨-4,0,4,8⟩,⟨-4,0,5,8⟩,⟨-4,0,6,9⟩,⟨-4,0,7,7⟩,⟨-4,0,8,8⟩,⟨-4,0,9,8⟩,⟨-4,0,10,7⟩,⟨-4,0,11,7⟩,⟨-4,0,12,8⟩,⟨-4,0,13,7⟩,⟨-3,0,0,9⟩,⟨-3,0,1,8⟩,⟨-3,0,2,7⟩,⟨-3,0,3,7⟩,⟨-3,0,4,6⟩,⟨-3,0,5,6⟩,⟨-3,0,6,7⟩,⟨-3,0,7,5⟩,⟨-3,0,8,6⟩,⟨-3,0,9,6⟩,⟨-3,0,10,5⟩,⟨-3,0,11,5⟩,⟨-3,0,12,6⟩,⟨-3,0,13,5⟩]⟩,
⟨0,0,0,0,0,[(-1,-2,1),(2,-2,1),(1,2,-1),(-2,2,-4)],0,0,0,0,0,0,0,0,0,0,0,0,4994285157074442922779397529210081333553282594268017140006839532335173305741485822167637152842526902831711390731603782912005797173894937561268381391995669762720607273437997775093955102268993602699497001551272641253873862139031439664649603147659945927462577865230802949873363937554205821701557231955308457496673121902667618167501,13722089565931333471025292371182520395094629035221197039684920552333,[⟨1,-1,0,12⟩,⟨1,-1,1,12⟩,⟨1,-1,2,11⟩,⟨1,-1,3,6⟩,⟨1,-1,4,11⟩,⟨1,-1,5,6⟩,⟨1,-1,6,10⟩,⟨1,-1,7,7⟩,⟨1,-1,8,9⟩,⟨1,-1,9,7⟩,⟨1,-1,10,9⟩,⟨1,-1,11,8⟩,⟨1,-1,12,8⟩,⟨1,-1,13,8⟩]⟩,
⟨1,-2,-2,0,0,[(-1,-2,2),(2,-2,1),(-2,2,-4)],-1,-2,2,6,0,0,0,0,16,0,0,0,5989025784957909882474144643488255975925408843000136858044497381422050434946246756412616398971178432200276318604814774070483771051047168808150068306714823459339479228557526841461746116173595993553488347801630425738944815064986042947883182981570031433264971079161895965645749845338051254088347865166890045380453169783967402176299743721779001232511381729586974904366804253524685436672271196891613271529908421873460585738277770120867459945854634894105429158958208225426687043824729199523640704010909876944343307584723643478629495978581499497408761981823636367309762519388082324914709127152225023126918497532481718934973773266649398334814161092237871729468030095906594098325995133638095119801087833358988929412522986265184366837429315211329507559840655026774780006261771680949535088711695407806654677382571091376600119471880080663898306730393639553200008575054260419654815883539778983550268155428458799537170005810179983331138886256814687524480725156313360442435819936075278357831466548839805667816613155340926236564097124015815328643092240319689670298717304057785862677715368202205738656273727585401819126137575701290514535401291930043799491028897591465716510225133082054156600887437432679617002178179665722449576128273479204109445701603779756264070827548175218460600985883654404349346862289858123812635239343977433082641262704054285810386530285692030695192764585458332262807626847604552462965215928077350854008206174652195986087614704681278768612250378165728338710874932992929996930449560258637560837058245728710138273907079370141370143460735239053016975258652613338300015293922507747281607791150594286967485465404275326784631927760324344149581086360239998452832767388617449384624622574839752307483161401597876837294525037574277312525697527077275889324478453066005034959341902883653951857238149830080666152979867688273519935284519947488106640327456300838864246704141640623072288967693297617603795853790321098333313051631788298550491265687252988230590290834667855818211600884267356732808790424595232193071613003898021167348672702214691912426265392228449576235017092619739236823952459518202280228148833443672683094455243429168634268543105950619411604582845671765141259142077096547300037206121237674802591980839046806641542222499604239168687952011515387960583533308746847077699744932458233857356921374671783184415340685656960929060823906375337719791495705668329566833413185416919097513736447319299126036144826468690897069809235483042535886656580187093299823212557118342209150599306445475711554173186740475587625254503657530690153648233000441639900085638436942279173303317424351626128160734502315879806263681399460990553651838887504589,153505505431584198605066287188313931634802077478128970250816868989938656498246705654007393671933515770706862465232463607852069636050115171128819830757266108373161251603042576502798191247237610002522479555904809668093695793883199794990749895390104464186765484846215300626813506493051406387080278259972718353010408669680324968531955128159705023651913386208986476690611585202931251118474585504756013736997199127467885599300488541384008235013242782924764920820191007524049728399940260226918983139179228629254339043684851673203937803464885480333,[⟨-1,-3,0,28⟩,⟨-1,-3,1,28⟩,⟨-1,-3,2,27⟩,⟨-1,-3,3,21⟩,⟨-1,-3,4,27⟩,⟨-1,-3,5,21⟩,⟨-1,-3,6,26⟩,⟨-1,-3,7,22⟩,⟨-1,-3,8,25⟩,⟨-1,-3,9,23⟩,⟨-1,-3,10,25⟩,⟨-1,-3,11,23⟩,⟨-1,-3,12,24⟩,⟨-1,-3,13,24⟩,⟨-1,-2,0,20⟩,⟨-1,-2,1,20⟩,⟨-1,-2,2,19⟩,⟨-1,-2,3,13⟩,⟨-1,-2,4,19⟩,⟨-1,-2,5,13⟩,⟨-1,-2,6,18⟩,⟨-1,-2,7,14⟩,⟨-1,-2,8,17⟩,⟨-1,-2,9,15⟩,⟨-1,-2,10,17⟩,⟨-1,-2,11,15⟩,⟨-1,-2,12,16⟩,⟨-1,-2,13,16⟩,⟨0,-2,0,20⟩,⟨0,-2,1,20⟩,⟨0,-2,2,19⟩,⟨0,-2,3,13⟩,⟨0,-2,4,19⟩,⟨0,-2,5,13⟩,⟨0,-2,6,18⟩,⟨0,-2,7,14⟩,⟨0,-2,8,17⟩,⟨0,-2,9,15⟩,⟨0,-2,10,17⟩,⟨0,-2,11,15⟩,⟨0,-2,12,16⟩,⟨0,-2,13,16⟩,⟨0,-1,0,12⟩,⟨0,-1,1,12⟩,⟨0,-1,2,11⟩,⟨0,-1,3,5⟩,⟨0,-1,4,11⟩,⟨0,-1,5,5⟩,⟨0,-1,6,10⟩,⟨0,-1,7,6⟩,⟨0,-1,8,9⟩,⟨0,-1,9,7⟩,⟨0,-1,10,9⟩,⟨0,-1,11,7⟩,⟨0,-1,12,8⟩,⟨0,-1,13,8⟩]⟩,
⟨1,2,-1,0,0,[(2,-2,5),(-1,-2,1),(1,2,-1)],2,-2,5,6,0,0,0,0,8,0,0,0,265332778346952803911907509138160054154816044830632473601412489792607193337565344481575756199570219702284662541967858102276860165094123927319992058654619397144811257001537860383403345928246427308485329274986745237669177929061827903022140311369637809005183685835161513720567902444159022559471973466673581827290548224515111026676320847869101658725404743626593230525907153141547956029463904572640414042215678367758509027062679831660562278744824820517841932365577503830328704780134384004827584526361263384708997152161175709490156723264626578105233034654069630595050251064845047485334472578166731928952876502836013797989811358654023541451658023807780678559986127,369968507909252113154632517873954081696459971712007330502117647246386636408398515227339275321128040152369306499588392369193903358685839,[⟨3,-2,0,20⟩,⟨3,-2,1,20⟩,⟨3,-2,2,19⟩,⟨3,-2,3,14⟩,⟨3,-2,4,19⟩,⟨3,-2,5,14⟩,⟨3,-2,6,18⟩,⟨3,-2,7,15⟩,⟨3,-2,8,17⟩,⟨3,-2,9,15⟩,⟨3,-2,10,17⟩,⟨3,-2,11,16⟩,⟨3,-2,12,16⟩,⟨3,-2,13,16⟩]⟩,
⟨2,-2,-2,2,-1,[(-1,-2,2),(2,-2,5)],-1,-2,2,6,2,-2,5,6,16,8,1,2,50793929466741253778593493243944935708559538508273003886469442067226341224854801576296552512296943924590145464845569565871878696780032687060007877584868844688738258834832494298403748746043655928388071942264205482549993845917875340967287134822143585210464752826073041596310636910017402634828369077216499591281228607184042852948433624403531626538679573913005679826399236413242299632836641105738388999067803699426988195143103581683467079226418719562099359312244124674698371270161247792557988259639692805956020043536457306103646571004744851516646450486087185320313378269160752262103312496132832632984406898298420911406443035012525934878504705295482090569176073272259281159509558945932977467494623668758918219607322596734957541104720296989718335076978873559165099228669945946148479499662889845310844628939985806409914085099884009072556368139409902250358418103569791620669037696961594723637697754446198709425809793109905011552670857060602829039270944536735208039312331945254045819708463052989935544243764648057058206284844917506190357787741287804311058406277540066571459555787152771462688796374273719585930160361645136879117230398971753424379317688967192823430602800755110308742532596912196827901980542220302895439514190961542037340701333938989110269045339599327557582508274284847390539023514119856480753394941321611990651729321403172757207518637551705951235060434793948671287284444276579072373823143153129985868706220158094141533536202244179012005802622986018411968940460144481244957359132562867059299567104671227159313629303427952109352932870524862849193755662957986169524965840018257611264501690916781266628507778533422885114941469959038021279188979599924274154101885092769139140252144274970195125516180747933926491715725988325947440925115851238870318030526530054550020685523081220924660243924214499831718774599308609281698204035450398210831376449761498944864404572209988565962048665568426500010933333230019214943542509476122320223779617673620497156287964619031581543199427566371324047548128712089304173499370112464376105192654478735333795511111760474377545363968965309364579820245076907222284488830159568508353325105572571327061618937766146277049932935587266229761885107557763816941232805712558950486205019302992227581686955595004961040332692279551692070343750281400826743946326445303319248746347396723256251710818369502872144843589075574194459189651791826438134625245994047786751919860382900956924333777539787200695974914829290222898363059258107092892666211283696946600927706325938558138652391227424314503296386049105216978340332347967061943122073674044085663207607162462434687658530422708840994466117571304219447837833880839347127824862951179025237390342126877864675414652553127620860272877844209241062691165933313883135264658279402744128080043076761524347348867909810176940613311627764587171520978333902395129123244677442800709448260336337462794830847706648101329683457467394909610674982590531185670528450084610233373521740719095937185588586577305680820656302253847047356244341058921136329338861526173011512407003751065639376818292107918481327198300909645916882743094280941124193883636814517719600643298106924968697021182562423878678608525681288250007492123754901641620591316156829734722060635658629018842255712398789431147613826432130250541300019147860993345256439442550858547424193221997354425775319584489508387943711385342816174365028858391862755851511459493125326919433467309024974034110202016080278368581795886493988168435641003553408576758357496683367495139297824509681396606369172603419906143580381472953004958306484854970741595945816914594250362806779517579388041773728262267476332205023774051862826229645861568157710462325705968938378766609896731052264746722005521284770659158477180061630012817913047788797021447157225242672217396675727843042221917859121786434420493124553246480098434899866188860181178182077729524041709906564642509755967107700129842670874335857398486794435244618428262330489279023217159388899951238481206514674563030490210472956951318166586462367370447015218370011293457772513013070357228262948762212313424394728656651589727496611075375741983505138384597659143543250062074320549333156789220188803319145517820733087834641035207614247330719741568956275532836644517412576438902017595135388294414273516719718909805709429272722903899309610378322913013216384235093717227134283325026951380317057720746230567377687079006302279261064809341882257074765251311530873951259413521477630895606086135080588371232463473203269840954226845858499140901902581038636106227742149497222609036632467472719700097216284925350877604300005805030806980309211331080689942418401115596309972647355737036123266460253974563108109841091640652669010492439202768120063176343841294861656411334032893325620088689811211580406642171605912608840021623584009789501012644742991477701421579014430227948951870195377615765499342165933377239834090776146257934666004075397001237327603743236457064525714454950448937519563919108601862593408176005259814353093434413160431408378043280785464152420413710916142918498826057625398180687671919631551134414388551807385505084221731222366275062109324677235995243938093769433470010976293781418497112253193612584541763148055440689495801032543361689299840034095501285672188854037060643998275735817880531811395872775342662128793847404748828051389643625648747536124962842171469632822807038857893294531352894503263433612005408695563641587190308775221051529794981149880982801515101763507225717380115073373924385802217820807509789849007180912576729944668488779800679280795074307887589395745557383582618193415294390678502302001830928903517999614018439078282585358227487595299138510161171570644549526614211124605218605752299707179704248102356383167538209096429663181441522421397032793531400526005514517180166938376959252519454776905562245194780573335026178991500084345209586751661078958715790963326648746426553479997281811440764647433164365014440436494080110300194373580113791398127324010415352783266351421402958073908610775691384119534280267526962903531106723374700948784988209950245687055452102502546112781009581295150790694096828859201250868761342047505521322484940323675583015971006238810982142577487202894145208011189821662269328963624192263884659321539857892587207650730764842653687624596753732467494183705619985211763836436681110666618550361234770659133704686248198855784089519422746159385506576550550381623564321280498599899573095398140967117291998032667427379182860756502392899138564317934756142278081514481477186232060815532180110002066358148612280241451862011183282199667929305049959582112944770956497585508873517020780469825898329244894672298391926661736979675290529558780474874691516833871917048692048707958995188174967639138841889250801221235612897734055949062346811265159234022486909341204236625563679940480789997288603748695491778683040006101097563778340698410835811407183340399071382086641660291420991603962000460482250763102229827650200815831068614943951936066419741632219594245538605359732646067575506262919021346316535617594822198183679394121227604268163897394704651440469236873094710363430039128047484704980557668200232723984572069005117052929516948700995741418163918281788085126636030103946819466726002204271368640964403319371626468461931316242941171762671829686633478775670308016674936196621928225830406639928843120020223610079590265834926564146304049482899450555528471996945316216639236923961433971175817693188290228494837453496451701566585406494098508303062817374149387156728335785224458671872147912480554105195556978109382775179094423159989428528297762406104413479210626787116421220441552416498648457912613198554001874894810905855191621353938198580330028519607669329716501636655017221691607534404515001354240381577293726428852578050697020038527845816398550167012520583710873096602177942967996822692161122888172081526559286364519309556154765341004684738990590456153732335734415317227375329657204768382490703608241430480534021940304056426148068781918178091085,12552292077957746607673866163285827502728846622582228726501830325087828273605516450358723508048308571835750949987326076237268657506875326755646413205137999032496475285602035603493363799979431322969908186026908088736072327017517578607611350158148177086779319958855096715930632340941960788858076689120985453778490014542399336921034848760619543617122713407311038266549896241759402082260037821952439853568532445565182944961959561320565462523971627386848468488838126342676667016249094120296635308234608675380714855151976856913993851340103356257228317747958583170857252486850972088716957680530533969342056436850103374044498808784650945143673418043686004449953385922903385962501003499735639983574496318622904994148035035742332479724999083480440958353278950074342029013903470020119640625177858922564994522678097410374010580497261368879237616272532531953019816505797127361054447313640794500465577463403907129880639260310850736396496214568645759993783957112507776701069825441633203332336282105338092737072933979109651989454386738467315682087566198542576201161792927928149957990497975455547144938017616526168679475102443979259761621362010301367313687003203094708535257508256482853362420695589742601631940020735039033888104491430547150719054579302612843058131412631029979856368492484232935940268653365651920438426811198299816892373776728087090810936680790702796852624660765342532161725510370300906698767869200510809853782610324735927600602248537636544459717470167677827155330870906486479880296711946472005377616857440662550327005336038508334170711681388387007282834873850423441262161617837717100509930871732261114082908134894805261,[⟨0,-3,0,28⟩,⟨0,-3,1,28⟩,⟨0,-3,2,27⟩,⟨0,-3,3,21⟩,⟨0,-3,4,27⟩,⟨0,-3,5,21⟩,⟨0,-3,6,26⟩,⟨0,-3,7,22⟩,⟨0,-3,8,25⟩,⟨0,-3,9,23⟩,⟨0,-3,10,25⟩,⟨0,-3,11,23⟩,⟨0,-3,12,24⟩,⟨0,-3,13,24⟩,⟨1,-4,0,36⟩,⟨1,-4,1,36⟩,⟨1,-4,2,35⟩,⟨1,-4,3,29⟩,⟨1,-4,4,35⟩,⟨1,-4,5,29⟩,⟨1,-4,6,34⟩,⟨1,-4,7,30⟩,⟨1,-4,8,33⟩,⟨1,-4,9,31⟩,⟨1,-4,10,33⟩,⟨1,-4,11,31⟩,⟨1,-4,12,32⟩,⟨1,-4,13,32⟩,⟨1,-3,0,28⟩,⟨1,-3,1,28⟩,⟨1,-3,2,27⟩,⟨1,-3,3,21⟩,⟨1,-3,4,27⟩,⟨1,-3,5,21⟩,⟨1,-3,6,26⟩,⟨1,-3,7,22⟩,⟨1,-3,8,25⟩,⟨1,-3,9,23⟩,⟨1,-3,10,25⟩,⟨1,-3,11,23⟩,⟨1,-3,12,24⟩,⟨1,-3,13,24⟩,⟨1,-2,0,20⟩,⟨1,-2,1,20⟩,⟨1,-2,2,19⟩,⟨1,-2,3,13⟩,⟨1,-2,4,19⟩,⟨1,-2,5,13⟩,⟨1,-2,6,18⟩,⟨1,-2,7,14⟩,⟨1,-2,8,17⟩,⟨1,-2,9,15⟩,⟨1,-2,10,17⟩,⟨1,-2,11,15⟩,⟨1,-2,12,16⟩,⟨1,-2,13,16⟩,⟨2,-3,0,28⟩,⟨2,-3,1,28⟩,⟨2,-3,2,27⟩,⟨2,-3,3,21⟩,⟨2,-3,4,27⟩,⟨2,-3,5,21⟩,⟨2,-3,6,26⟩,⟨2,-3,7,22⟩,⟨2,-3,8,25⟩,⟨2,-3,9,23⟩,⟨2,-3,10,25⟩,⟨2,-3,11,23⟩,⟨2,-3,12,24⟩,⟨2,-3,13,24⟩,⟨2,-2,0,20⟩,⟨2,-2,1,20⟩,⟨2,-2,2,19⟩,⟨2,-2,3,13⟩,⟨2,-2,4,19⟩,⟨2,-2,5,13⟩,⟨2,-2,6,18⟩,⟨2,-2,7,14⟩,⟨2,-2,8,17⟩,⟨2,-2,9,15⟩,⟨2,-2,10,17⟩,⟨2,-2,11,15⟩,⟨2,-2,12,16⟩,⟨2,-2,13,16⟩]⟩,
⟨0,0,0,0,0,[(0,-2,1),(1,2,1),(0,2,-2),(-1,-2,-1)],0,0,0,0,0,0,0,0,0,0,0,0,5091441401583258738641110143566351869062282791498265045770157504008734350573231490768731268992473861073250284463955897389893541723312343801659633880789736943549066942480727113216693975116110909142271334827018027200938322810602986194069416823641506497130595058970368163924550112614850903432594681330522955366285424171538867839043,13723718135665452947043540336236522485871556533873090261862405136451,[⟨3,-1,0,13⟩,⟨3,-1,1,13⟩,⟨3,-1,2,12⟩,⟨3,-1,3,9⟩,⟨3,-1,4,13⟩,⟨3,-1,5,10⟩,⟨3,-1,6,11⟩,⟨3,-1,7,11⟩,⟨3,-1,8,11⟩,⟨3,-1,9,10⟩,⟨3,-1,10,12⟩,⟨3,-1,11,11⟩,⟨3,-1,12,10⟩,⟨3,-1,13,11⟩]⟩,
⟨1,2,-1,0,0,[(0,-2,3),(1,2,1),(-1,-2,-1)],0,-2,3,2,0,0,0,0,8,0,0,0,270488207915593834041143845836270680345770433457861151446358881572914043877837218510941554725408787180700934467279842099560988026806788104833663929710075419102775980757771482640442574976175149366348987394209141920999352404400995611950963672827818311544280294365765406001507786502605524384340272572203936843146304135588158142251553811236468983999981203639001633451655104181459317456843717656338481064068945844874208493298060595565633385791474496833391206541594588155507634854288718237142763038549490998729262832806485935625107795894233131511906957876235209469385007869838531469118174242783202856168268010384592671419185092846588296066673216758821601126416452,370001780441675485811964336209200641017602234030358096589244657296107772378771532005379309770202626468111924615935046377386390870843460,[⟨5,-2,0,21⟩,⟨5,-2,1,21⟩,⟨5,-2,2,20⟩,⟨5,-2,3,17⟩,⟨5,-2,4,21⟩,⟨5,-2,5,18⟩,⟨5,-2,6,19⟩,⟨5,-2,7,19⟩,⟨5,-2,8,19⟩,⟨5,-2,9,18⟩,⟨5,-2,10,20⟩,⟨5,-2,11,19⟩,⟨5,-2,12,18⟩,⟨5,-2,13,19⟩]⟩,
⟨1,2,0,0,0,[(1,2,2),(0,-2,1),(0,2,-2)],1,2,2,2,0,0,0,0,4,0,0,0,760513079836414690207298570457316936446265208413743276164535304370363917382511627777196649500120654191815007028286177160488186576542278564279392127071366470504805803154493067102980871400235370411152333439835727240712675677691818658244005001985222195607848842819798234893574521196328268383468287530542896237667635502492389609000244084555027709063285205682032260650505236270337894228727430150210476917244489436725037162249641721870807494027127050789012039840843539871624840329181727873270933096889401983783607118034458942507736220076619063355011363385622767336658338433212017783188574796445075749683237864699674686143009553279844427588001797931557183461369354241529435397921197991234740084982691609482363146139361935047563860401118085107097543264819655209070443210501810048680088916399419027018756116773101235067829230059177883613486680949756285958217285846824381866875165071449940735098094905863155196668302897111898751485153867281584957896661063056411229403595537720348290348040277639778854753992239238526219307123462211871518398189988729141823636163588296565471358230670214409188966815052428808437902239952969518942639651330786873130604826551715975889277789790550610199230592742814990527724739391022603535900135405774887019026121310509311232855632043671552581677414016403652035956503264076071607488750522811957328,276162570344871497451680210878135154027943475872983135288439584297536611754365404961236400515112598224213191476328442353329111656991001917267106563071932852918212777617448405747937691213394306300621112371184321796036962754979491069992050692287239839761037694276992131152,[⟨4,-1,0,14⟩,⟨4,-1,1,15⟩,⟨4,-1,2,14⟩,⟨4,-1,3,11⟩,⟨4,-1,4,15⟩,⟨4,-1,5,12⟩,⟨4,-1,6,13⟩,⟨4,-1,7,13⟩,⟨4,-1,8,13⟩,⟨4,-1,9,12⟩,⟨4,-1,10,14⟩,⟨4,-1,11,13⟩,⟨4,-1,12,12⟩,⟨4,-1,13,13⟩,⟨5,-1,0,16⟩,⟨5,-1,1,17⟩,⟨5,-1,2,16⟩,⟨5,-1,3,13⟩,⟨5,-1,4,17⟩,⟨5,-1,5,14⟩,⟨5,-1,6,15⟩,⟨5,-1,7,15⟩,⟨5,-1,8,15⟩,⟨5,-1,9,14⟩,⟨5,-1,10,16⟩,⟨5,-1,11,15⟩,⟨5,-1,12,14⟩,⟨5,-1,13,15⟩]⟩,
⟨2,2,-1,2,0,[(0,-2,3),(1,2,2)],0,-2,3,2,1,2,2,2,8,4,1,2,6035036859976283435641524795428414484737032930917502641532320690494581289785499989273709307825785456273817287988840231075906115584970815644190025528395393592241017958524750078619525850558452507905487647003435803664466612687001478532148908046196069663747825722340550617655066757526589419883536837350488216841333858125236326576939964126020391719010505462900896088706917504657267150589746959771562020387539344014939473075800133194524919187433172468577225570089520151719010331993347401670163268730239451263812639697329371666254853568292809701189513965767985297828244422569811593715424965071517160996220450601309486561931038134519518415065194994811219451020652541501978737832846380684577677960318052034388376941369077305784060330203067962024201641683934858497300991187080006327065576029648991959593622695060463842512799702788527046357737142053354288324649775290681489986106112275237408150190521724803597894433238989196073961208720557921991189333814426336871303010049921685140270449461981256476271286935405540921430686461191027919232528711124601732771638886789603566428368237027564691548233968766326206365610328744557663056481226744666309095830418368720493233909634399876186527424005898712215777997345788176016640742618810585518058938207445614444115430880138571502383377880404150945336445334742368615880701616107949288539442112079156610269451100577710894956807308829435955140693110407330709620342165698462551891621792527693376811375892524413129454610946390378740645970370594754260463969404820248690643810037852803509643995471320479835784969738543938184041015150577273810657283325993244256704275187989057511022121520992871536570537458462501625435436967224085072400070627815545961399905884011105770464461983478715397161600119316433683279828955296246285733110364583766810152698953574160433984605743813039041256779594352064993177860686420935836180838046483833317007525844882681642957261264641640597582876715662371365854684304560504664774131059392104701149421191109820367468892227230862578597441201748994216476398626786081793248874096775891376744067376514365679171623193830877767470702579261269938520537963141147489805580048435366756844852192561845420507297584435735048587669607961344912393347123088140065394803573133387558398234359789555007048033351747190051078527924468356293164165158507364047302246056590198376489770376848853473127630128742287969437070614519725874048578254297120567809590668808559337303444444755254748316827166506658911670145954328900119370230399854030774687874705063838966894322297499350255896882732436726535749906802989034846989838503177242823483815060483720760753358534509225502527256036797523478034232836182269108305,145899434336745167671381358320697069643399339145731385358551013685416766726900618735297487715392545232607112402391356175728318903560653338758038997727420532776190373319398805472970874127905078914495416610850431951564111978286312625411545643837436078691573742668944343491765736913087962535176603185701146699111282520354594287419399896976977255027023719668359817688604147724013803179080495925928044784404689996051427749917963216519050301180741080185086673905730352896445020009903007130769508938410773630369709498513634085033244839213827973201,[⟨6,-2,0,22⟩,⟨6,-2,1,23⟩,⟨6,-2,2,22⟩,⟨6,-2,3,19⟩,⟨6,-2,4,23⟩,⟨6,-2,5,20⟩,⟨6,-2,6,21⟩,⟨6,-2,7,21⟩,⟨6,-2,8,21⟩,⟨6,-2,9,20⟩,⟨6,-2,10,22⟩,⟨6,-2,11,21⟩,⟨6,-2,12,20⟩,⟨6,-2,13,21⟩,⟨7,-2,0,24⟩,⟨7,-2,1,25⟩,⟨7,-2,2,24⟩,⟨7,-2,3,21⟩,⟨7,-2,4,25⟩,⟨7,-2,5,22⟩,⟨7,-2,6,23⟩,⟨7,-2,7,23⟩,⟨7,-2,8,23⟩,⟨7,-2,9,22⟩,⟨7,-2,10,24⟩,⟨7,-2,11,23⟩,⟨7,-2,12,22⟩,⟨7,-2,13,23⟩]⟩,
⟨2,2,0,1,1,[(1,-1,1),(0,2,1)],1,-1,1,2,0,2,1,2,4,8,2,1,6042705267676380363100224587897582969036216329900099469656964102582596514265110033295899251352110892976581148316773236400394942288426612666045442609495825868006760624568119690451670102890503225939387060132870209471576443917223463671758092955950970453056873787497460153088950454085957819115294304189561538204150001522585788093338888368147365488092294690381402970667735166881685303228003129582769529967047269680127650782659829523709155648816079581147294856324992856262103276867041082364525697772714329814051112345765723011662252285081458438596787938738034563467629460573206702202420314691784169202004398647478136481026734106530526886965164501905696251351076522314055210439600287753234163760990210768973443191692837424112199480331032452434056721197346913302671760545842876277529834808983075958507055333782615927688340814506220375933101140110338624293466254349499137811641221944507527149854854661321210711582069526504698925716338123194708140154771448511280285225892951946671461928641334510574755043226663052828073165297707090856307221725559107122919711118199963775151554978010932469858387573946108693345097803001357145488153816547524488012216158744875700422519146459893116452925081711882464748349017110031661670970099056314523417235592080894563458284979250960460899786919331941151256000509048730400777717430811786512046696822013751233935827106253235791031334727061370288555671863534979247635327417668086147820801413132618296484836848106319550886679551974789532448454550698547492735412016658091925902431539546695092356177127969153764156748454655127324223159250336180853047762058631783527991465909321177981834838467609272618826225612900889263323053072753536902973555745502474208316335005480886747020625171171254594302570179144498969651417186330471927096518477981623874233383739729931264167587132304900408284500980522407668535186159864983599046884712578727222914064681832071336686299249558731090984046811775887284791966001214552007306295717025547380127154340342672810755079736770913232305455446871660954647395136770476108644257398658540179783717133334706071085777042818625130075131416339615063752957530660695365195997496463372633774151505633400962644295939058608963596949220457651753917316004620607596513265598863443166652792075599433256481789805341845228332018873450589986872502366886112059195707332789096076386305839271992468132674049929390661270960941919304981022288224794984957842133784178723063781497669434408758628359243656801444738923000401547903450900576122591965165311391625358495290595057123390848575261917309439863119624530866018143196841754916394720445867383626482081301769638371200841354592866013052287525734314566926106695,145631135076310976785386198048219186075946551353399854254200379230239985671710320181224041222107515833044815657371584656097578930025997581645319470991347286308726292567674768673218224985536838444151495737663315181173474359371972119399705682053028983832882204152737482717474116339896850725230574970892930468299420205082504165589059758568187068758536813001480145684980377165291277338263811865724863163281010374689890842210877390359834902468721022606632544720185114803044648423200137703431486854032231393028251632742265179973956480804754579527,[⟨2,1,0,7⟩,⟨2,1,1,8⟩,⟨2,1,2,9⟩,⟨2,1,3,12⟩,⟨2,1,4,10⟩,⟨2,1,5,13⟩,⟨2,1,6,9⟩,⟨2,1,7,13⟩,⟨2,1,8,10⟩,⟨2,1,9,11⟩,⟨2,1,10,11⟩,⟨2,1,11,12⟩,⟨2,1,12,10⟩,⟨2,1,13,11⟩,⟨3,1,0,9⟩,⟨3,1,1,10⟩,⟨3,1,2,11⟩,⟨3,1,3,14⟩,⟨3,1,4,12⟩,⟨3,1,5,15⟩,⟨3,1,6,11⟩,⟨3,1,7,15⟩,⟨3,1,8,12⟩,⟨3,1,9,13⟩,⟨3,1,10,13⟩,⟨3,1,11,14⟩,⟨3,1,12,12⟩,⟨3,1,13,13⟩]⟩,
⟨0,0,0,0,0,[(1,2,1),(-1,1,1),(-1,-2,-1),(1,-1,-2)],0,0,0,0,0,0,0,0,0,0,0,0,5117352843658227896605873107860361201196408233983062200229025864550787702459956030581873423103267315839444003767315276120316443298791977525895197233317409492918713251598665317997299280490872319578437426628179873946652199387298347412682295045979991756201819017752674331188832292272010152054734489566769360985004208699857466097736,13699446573905587169806911888352555870722092630255409412500424909898,[⟨-1,1,0,5⟩,⟨-1,1,1,4⟩,⟨-1,1,2,5⟩,⟨-1,1,3,11⟩,⟨-1,1,4,5⟩,⟨-1,1,5,11⟩,⟨-1,1,6,6⟩,⟨-1,1,7,10⟩,⟨-1,1,8,7⟩,⟨-1,1,9,9⟩,⟨-1,1,10,7⟩,⟨-1,1,11,9⟩,⟨-1,1,12,8⟩,⟨-1,1,13,8⟩]⟩,
⟨1,1,1,0,0,[(1,2,2),(-1,1,1),(1,-1,-2)],1,2,2,3,0,0,0,0,8,0,0,0,764383375342358251177955955120245338233190584307947928523221349834343253183804100668208662942529384723824553069753245462313400907937580693426838305166638777390177409160419585737866162926216684650726083841221792329381530140119250274987263084988777587527211558830353253971123729122498573239665600791895790209042406500423775545387725178372147789918257164157811657707803809923611553844637057670322700564352878398954725528164185894501216022698242420512478046037265345822825171584697974653575556092600620796133910140110874112919187860779310142485524043304640656586513914478258465890732709568436658402620384831364952949362738140077282090183076892624742517289915339233456805526190060222001181744029948176303939975455169932527545138763862612443544391798820468765264889453494248363594941361827786176667061588978417067109907450531002378846796993177675048319192705147802896846211894666044983754783458610933037047399249854377307346264040990819197896308420812039773652784255767717586137843810069581683054939418215622254904240321650188554232666019844607800131000203285175200647460874970987698552189557036971831454520767770080143706763988414904965886581629698602300175965297398367750515424436953400662753908545377352593300497708935341984038151692193612616281720639688101646499193191420278056873142446585719441198931005318354354261,275678894879128424998465320018018549270338870027504776334864899875589759285419315300990307130868993294939492024615123407685690296428595283613780985183366206007039111346056682265893492019079869067685677976106435669689769031637952130571401076155487710328518135473204846784,[⟨0,1,0,4⟩,⟨0,1,1,5⟩,⟨0,1,2,6⟩,⟨0,1,3,11⟩,⟨0,1,4,6⟩,⟨0,1,5,11⟩,⟨0,1,6,6⟩,⟨0,1,7,10⟩,⟨0,1,8,7⟩,⟨0,1,9,9⟩,⟨0,1,10,8⟩,⟨0,1,11,9⟩,⟨0,1,12,8⟩,⟨0,1,13,8⟩,⟨0,2,0,12⟩,⟨0,2,1,12⟩,⟨0,2,2,13⟩,⟨0,2,3,19⟩,⟨0,2,4,13⟩,⟨0,2,5,19⟩,⟨0,2,6,14⟩,⟨0,2,7,18⟩,⟨0,2,8,15⟩,⟨0,2,9,17⟩,⟨0,2,10,15⟩,⟨0,2,11,17⟩,⟨0,2,12,16⟩,⟨0,2,13,16⟩]⟩,
⟨1,-2,1,0,0,[(-1,1,3),(1,2,1),(-1,-2,-1)],-1,1,3,3,0,0,0,0,8,0,0,0,272206684464081473398101540852920296356678718047303746185678183399822914435509867865862176203040785268706143193180076036249634287386977428656884498376813175095431253294244275709865979456764124768645943181924855277481399290473935965112450141524269127011623101808978357328565233490093397737507386902210233875275081939757477019990767891795701010338840612778336159154705956179670997678455743528963076384152296410191579729674173896622986907416507299959017892665145521202308928066948736214924561873207670891276266143384214395544036444817669281627452524450753394132754705816569696672378164203232196993597523010477284149130745257066663711433019997387971767298498633,369358511257128077104488303464823588802473224028899926278899085236981405267608237681461547969079340808091266187128230372821918522433753,[⟨-3,2,0,13⟩,⟨-3,2,1,12⟩,⟨-3,2,2,13⟩,⟨-3,2,3,19⟩,⟨-3,2,4,13⟩,⟨-3,2,5,19⟩,⟨-3,2,6,14⟩,⟨-3,2,7,18⟩,⟨-3,2,8,15⟩,⟨-3,2,9,17⟩,⟨-3,2,10,15⟩,⟨-3,2,11,17⟩,⟨-3,2,12,16⟩,⟨-3,2,13,16⟩]⟩,
⟨2,1,1,-2,1,[(1,2,2),(-1,1,3)],1,2,2,3,-1,1,3,3,8,8,1,1,102588504096695786505334535813473295812541527224135576746434475580012551649847987744051424657431678221492940267628227371263188822099472000116757047046721095124793599946212918455499761075688447218626066362783627275305707581613424015901226690968232176247060081469048388376810803173347103432208295855697730374875511705656599776323239395252183869171677206053981882624127333265636866537093602351181177555917558207504747831710329950715217973333157272673678566238751375329430367718094666143865407497733337958815342224295484552014665844484964759653716505581578823961027518890114982338478293655328857083669532307944173253287352815772995776053974210717451260360981431176065395194936195221373041578552093983934756950327443900917017324958382692983528988999798172779807232434083695606463182406208431281530084957484790703015816002474503914008524906154491270480009141874002584785326568028458108523022141241893748987466154064965360159292296231669713447530328019509559498505681770612620677358542716200615392404173072414976445413241891362862245932000314598875111291868474886943102009196621314419340526642541279252251786746231904737975909561226896621989716856313589093071817395588712879163285449591735982054418346285482125178068048834811030691726194878465545670165770126212411701802975120593496615141959994151061335656951229743795338289299753168202462411881686761753957177375349203860764818392727330477125845109249274153519814442944345422832529014518864898521179652551668833795482872979003851482277610600503530819118964130706104429847530583199903507773346053191164206902533224337063839332148978155072922530709876933774518617397748984435502225879075898076223390186941964566839114205813666604035248059567805214922052164537808774611493962230000278257987317946880840933470488351615244720480872329164102446217216871368538510274971560101856308576777776148039221595766128202178848344756497191359809317263651611236103739429173057996630751391560972527956408634249843107159717925674361909402614365426474764920505926897786709808509653017910783489838732779085541874239750855880315011721640078537842200767885404960907544733636381518623458785491246626542357792169783143059630855119416655664498317601434199359266045654296683408160233261990223364826499093170712097263084082568078825802800501236592684908864601972760589661613550891670339937937057046627730007454246421491548210836018167591505761365584721221598871739390107334513812679015437410034342607689387202089003213141221296715544273863576054565695220016788489312092923948467116572098069720155065935297682520264027921259149233384596746703658159158311650250487070148605601956907764074548099523371911866393582365779359839828001048123637727689422949965218451626153588973843548619028232927897096714169498766081406518684157029341308697757145364571171862587830559728879285698494934495641497751497796125081971980536376799459007323816745456658863537411234131467944335247304194834402606433511827462563179832306451006524369243738784460597470461546321988501932976805780277773953751663122841704513906585694064476353903992949020540651686746814473864755768751422524546323732653195386141560891676954923646405404947141251327796827761492096181365824906267548131811354091320618871216852202854890787067758179997962762622446706281480535610451257778471326277030758239027850921206840784109865899425436972788183237138515072472198181813892381437834349105800737583376320954171213171525650413764902617568122500607113528483567485561838194015119996805869063776427527764373731219674792216937128591225457771476169270978021567744974811346679126067670130428618487029746335775483551575609492648345328124401157312280504015993209761756685580110638063602508161300249827873097369687488238955900831355107618098125779035554721151101408970240314983738116795722151150632409694403709924275349066758106319882896933413450373612808074519788276559684017617617096832571373234585717017363232891207808948083040970689805124061494236836595973791953147701097114727694308082384983,78961004109539106446780276470631441198802264767500658085930294762634041011205364214209379213799124949652174147580854884859715500083436921628625909903993851850926220562480807056724877800132444668473230616588911959065028584104000134698619491594565349747818837314060305595544045929462949211359185390211024067336397130829156829978716017979619012314645408570505358413860917309666035228401134748587312156671212006278627232045462678330469607162620482944748330343496194290289593095826629872133303898164844689279881133397136315233466267065740115154666958882375598907919502990008064027145000311670431341540162180042998891769851508726237201067307654578250646026123922865846259661044379677676900823154703575901360679152319665451930537325254380938977787849935888029913964105018586376740641732749957769181387505021891403976,[⟨-2,2,0,12⟩,⟨-2,2,1,12⟩,⟨-2,2,2,13⟩,⟨-2,2,3,19⟩,⟨-2,2,4,13⟩,⟨-2,2,5,19⟩,⟨-2,2,6,14⟩,⟨-2,2,7,18⟩,⟨-2,2,8,15⟩,⟨-2,2,9,17⟩,⟨-2,2,10,15⟩,⟨-2,2,11,17⟩,⟨-2,2,12,16⟩,⟨-2,2,13,16⟩,⟨-2,3,0,20⟩,⟨-2,3,1,20⟩,⟨-2,3,2,21⟩,⟨-2,3,3,27⟩,⟨-2,3,4,21⟩,⟨-2,3,5,27⟩,⟨-2,3,6,22⟩,⟨-2,3,7,26⟩,⟨-2,3,8,23⟩,⟨-2,3,9,25⟩,⟨-2,3,10,23⟩,⟨-2,3,11,25⟩,⟨-2,3,12,24⟩,⟨-2,3,13,24⟩,⟨-1,2,0,12⟩,⟨-1,2,1,12⟩,⟨-1,2,2,13⟩,⟨-1,2,3,19⟩,⟨-1,2,4,13⟩,⟨-1,2,5,19⟩,⟨-1,2,6,14⟩,⟨-1,2,7,18⟩,⟨-1,2,8,15⟩,⟨-1,2,9,17⟩,⟨-1,2,10,15⟩,⟨-1,2,11,17⟩,⟨-1,2,12,16⟩,⟨-1,2,13,16⟩]⟩,
⟨0,0,0,0,0,[(0,2,1),(-1,-2,1),(0,-2,-2),(1,2,-1)],0,0,0,0,0,0,0,0,0,0,0,0,5026679797097859458636470040461476616619892346342814700286850471991212822832390224450954126160986994201377489182626886796647323964215747474603657769115158624596115574295401752835790544873013516111752946328340193458618632757813469544543193401279258304213521699485849129880109386327871657603115152905611655289249005364904360895451,3643716105340371233465151697134600098390969892742985679128998143051,[⟨-3,1,0,8⟩,⟨-3,1,1,7⟩,⟨-3,1,2,8⟩,⟨-3,1,3,12⟩,⟨-3,1,4,7⟩,⟨-3,1,5,11⟩,⟨-3,1,6,9⟩,⟨-3,1,7,10⟩,⟨-3,1,8,9⟩,⟨-3,1,9,10⟩,⟨-3,1,10,8⟩,⟨-3,1,11,10⟩,⟨-3,1,12,10⟩,⟨-3,1,13,9⟩]⟩,
⟨1,-2,1,0,0,[(0,2,3),(-1,-2,1),(1,2,-1)],0,2,3,2,0,0,0,0,8,0,0,0,267051254926169198445519903495544958902432515476514710889936397099683901389527910162826767855226421451713950227205952100509357568365130701722558625191810712483593936822186648298365887941459833557022945856330900726579571823034176676778028784279712781062066880924773963974750004379457613400185446368152695966030489507324465287748768608825448871534362710767758618344260313718479569415296308481267114483661910869184337929303596773680497924744147671466902155453865605469209810752074599280148909606477442945852073683434368158398922830175850077343005681721011436200317371519572157921143894643466662735906669313603489399293081753619112250000825574423796732953068508,98242731709185840369787364394417877306167341148617685591362995534457122364971854126552262117236255658923742183229199932153952890282203,[⟨-5,2,0,16⟩,⟨-5,2,1,15⟩,⟨-5,2,2,16⟩,⟨-5,2,3,20⟩,⟨-5,2,4,15⟩,⟨-5,2,5,19⟩,⟨-5,2,6,17⟩,⟨-5,2,7,18⟩,⟨-5,2,8,17⟩,⟨-5,2,9,18⟩,⟨-5,2,10,16⟩,⟨-5,2,11,18⟩,⟨-5,2,12,18⟩,⟨-5,2,13,17⟩]⟩,
⟨1,-2,0,0,0,[(-1,-2,2),(0,2,1),(0,-2,-2)],-1,-2,2,2,0,0,0,0,4,0,0,0,769221008529532712054174746353342324099329618987693785776581968574302857629575712774101990145127027854681428411532919687857842580491403085738331983587455982415444205756878938284133080071066550521784481673499429691441212525268372252041844266771618656566292181275798619930857563096211267805609818492463243043101479229490292175232418713134088742033595911898846971884537881196462640897788116243245110827051296125220738609235212546964623316548027326791780313345808022406396378747248097245129568709051431338241718322414925078844482543494028264333608274851282526676953112694561175796680305372132423425347057364157555133266497527444783268636631602663178371289766259101738316298006375278224285065748546407578135783047932786785790390488628065857875884072622715443414118857506838962107178717449325361127582278924710315748234875547104814780968334900536553877674587279648539177372548975774180893564144179371729156796294075269807207457129244656401185909553008019451443213584855525573682933790500088717005381494670331386828867758813826519058046509815125222522976848357894873090367693790139603802869214928066810559538912451340670107892396866423064328602332617815311469890034524262315179598970912690483941822966054364637769613256836457818873102106561440716579168582233160438243382685983761956974730549590094498309926832704929358811,78637570050018368461269999810846505887606464544708729730708920153001307438922598409397066158420032732911122955289644392534355502223943816604533612568415304197574698080048054250535218579373311995160445864046362960853029696949904291795752457824112660489448999597374137419,[⟨-5,1,0,12⟩,⟨-5,1,1,11⟩,⟨-5,1,2,12⟩,⟨-5,1,3,15⟩,⟨-5,1,4,11⟩,⟨-5,1,5,14⟩,⟨-5,1,6,13⟩,⟨-5,1,7,13⟩,⟨-5,1,8,13⟩,⟨-5,1,9,14⟩,⟨-5,1,10,12⟩,⟨-5,1,11,13⟩,⟨-5,1,12,14⟩,⟨-5,1,13,13⟩,⟨-4,1,0,10⟩,⟨-4,1,1,9⟩,⟨-4,1,2,10⟩,⟨-4,1,3,13⟩,⟨-4,1,4,9⟩,⟨-4,1,5,12⟩,⟨-4,1,6,11⟩,⟨-4,1,7,11⟩,⟨-4,1,8,11⟩,⟨-4,1,9,12⟩,⟨-4,1,10,10⟩,⟨-4,1,11,11⟩,⟨-4,1,12,12⟩,⟨-4,1,13,11⟩]⟩,
⟨2,-2,1,-2,0,[(0,2,3),(-1,-2,2)],0,2,3,2,-1,-2,2,2,8,4,1,2,6104052529048619427696706260993813805402643148844031520630454447021628666255657277509001063756324320316164346512819621421488077022551698502221790598454185286815561083550438920353469552953084143132471109200285116057522796360501574518207000482911624733566513961441085982123519074229978867254691047173544899258347371477844723754732302562106301415074977943708370653268800917069265925686630030643026180252927748768402922284137658544222398537304989985090443414291551673716721981778299066557939399147308986359273817575169907282082429537688402395594759416818565905120943379583040127408546214639966400733043059974482960079452384411974060442978484790553832040806080522737712380339808369895073589768509998529957050924030089954341650189433732559392771488839981623598807710131263041599010028855670207846926604010477936965806154571168067665926412561300068139034844295482983704484429091651515175082326721208400506337429650078108342593575425255080854964330383069387809383912013386336290915129874338918746614102018907553864300898945614827451262345423844415603691655824891548180674263228225950939820555938135018313717005003576250857316810427048611797891107412408652650709965844144301176255616786539322712826245228925401923698692064865133296730827348781860380422141233563261370192591416031725244953881427364314216668130808428400286453747649465167907584590196614534880879153800061261856326983266497870433774648478504209308448610843477212598655528917751560271443751428841441608425006819591663167201572776391487733176905521461809190478732747847198313906760277097851410372312272432334063847405399737605252573162984239633881899501746178311505345155264248209725402401770470576338153745017075932499856267578622668000426280606045652302855901681857435621112786679498139020344435106808294123475763302985576627898599545358108068492272442350699548179136497682741109577883318168799421747289536281767936474569733453967088761344853555643959341262637633575835748820627181940425635041221523868224391156148819555869322029998407515874141036196860183822074305538955032594361953980814461811682850072932732818245849613193620451861872674239172377450586200420846049532452916637682447512323330519566828453244732393034084325612837202558922505306953238914599908307138839363992525805217893200994049014471241096332740995179497562800985017682095419386350323625196799864958468121965843917638905931055810914400247901039776169994686959592412233235383039357079778712978634020419492510447538055379336722624622090457642301545126500104669126509200838322299407118181101359275669976933705414998900951950469684822781679657717627203103248903023612238554755903989100798087439356809145189340,41548056901523274349289198910011658028643415367739865478855955124074229459528366824448538342915974686495384745339010400716241845316621439897893311314561050256967012163148476793546728425278635952887541763439432790061408461806506030234146105078899941943995575859112577531157311839351437047940707443581126814359347175163927763858244898049000809056356268510867608094489080226618811983740498502251038333967821855826317021606554294123530172192156792257735166593996658137650974896638950371185476347676436155002515285057553730139882419288740225243,[⟨-7,2,0,20⟩,⟨-7,2,1,19⟩,⟨-7,2,2,20⟩,⟨-7,2,3,23⟩,⟨-7,2,4,19⟩,⟨-7,2,5,22⟩,⟨-7,2,6,21⟩,⟨-7,2,7,21⟩,⟨-7,2,8,21⟩,⟨-7,2,9,22⟩,⟨-7,2,10,20⟩,⟨-7,2,11,21⟩,⟨-7,2,12,22⟩,⟨-7,2,13,21⟩,⟨-6,2,0,18⟩,⟨-6,2,1,17⟩,⟨-6,2,2,18⟩,⟨-6,2,3,21⟩,⟨-6,2,4,17⟩,⟨-6,2,5,20⟩,⟨-6,2,6,19⟩,⟨-6,2,7,19⟩,⟨-6,2,8,19⟩,⟨-6,2,9,20⟩,⟨-6,2,10,18⟩,⟨-6,2,11,19⟩,⟨-6,2,12,20⟩,⟨-6,2,13,19⟩]⟩,
⟨0,0,0,0,0,[(-2,2,1),(0,-2,1),(2,-2,-2),(0,2,-2)],0,0,0,0,0,0,0,0,0,0,0,0,4981344855278328599178025930727629473267231394767063243023235355579804832601096689279700932224299790063419211617386803645471356683778170075806338948616190795983439439114763683455832360093487592522812518317478903035111700239969551745963027159234107882686973365696802936974050197163643359144562250681459881843429429070025205203934,7041683441445920171930135645885656093412883975172403964544135537822,[⟨-2,-1,0,13⟩,⟨-2,-1,1,13⟩,⟨-2,-1,2,12⟩,⟨-2,-1,3,8⟩,⟨-2,-1,4,11⟩,⟨-2,-1,5,7⟩,⟨-2,-1,6,11⟩,⟨-2,-1,7,7⟩,⟨-2,-1,8,10⟩,⟨-2,-1,9,9⟩,⟨-2,-1,10,10⟩,⟨-2,-1,11,8⟩,⟨-2,-1,12,10⟩,⟨-2,-1,13,9⟩]⟩,
⟨1,-2,0,0,0,[(-2,2,3),(0,-2,1),(0,2,-2)],-2,2,3,4,0,0,0,0,4,0,0,0,772123848256617877950719254648320383623282493502352254143094971717294524240238898000101783818555252693881067753780547233875651942522124531689577133534993455830985925496324110471675242052221977894067479268716457203876158272530700340538580521872283298245472794656115530269982433475061595384988695004190972452751061844090041013083392378828132360085117906148265466571341207175899040777839357623623245485712343652040712008575233848939623704066721165144208544927649123672967507058971970592883140969849980993032876179162869143726244562038910181260122141038918576038186809070312835320537223283250684455225827133751507378608098603102250540350916480526667671053057419584892105890336114309374598983024570201768476700968272812986613023586678941042604688588294071302977126999471336146304933487841304175361989778162145745677569878066019263053809011102783265312270445982190941895704944457762934442387456451769148051761122775920767712738963802342902500865127382278636139819036300782307811680946982155345340832481887349487326822854804857215117277411561227829070328436263871321469051304041341087717229555353292246946020953606181529182150409612160576970126975084949354688281000958260472668474054632188430349502033552973401961614059312210124717258969559707003460542504037744473705024415332346526537607581823232043412959897443802792926,145215498357667981919120068510188773116823433134899804199874248149416880307538991077741387034023871520130273276539698380839656446391971296155686932563160179297008099266843986411573292044527272775819919532583374049197345907532005457509970624186776076790909127585521607838,[⟨-4,-1,0,17⟩,⟨-4,-1,1,16⟩,⟨-4,-1,2,15⟩,⟨-4,-1,3,12⟩,⟨-4,-1,4,14⟩,⟨-4,-1,5,11⟩,⟨-4,-1,6,15⟩,⟨-4,-1,7,11⟩,⟨-4,-1,8,14⟩,⟨-4,-1,9,13⟩,⟨-4,-1,10,13⟩,⟨-4,-1,11,12⟩,⟨-4,-1,12,14⟩,⟨-4,-1,13,13⟩,⟨-3,-1,0,15⟩,⟨-3,-1,1,14⟩,⟨-3,-1,2,13⟩,⟨-3,-1,3,10⟩,⟨-3,-1,4,12⟩,⟨-3,-1,5,9⟩,⟨-3,-1,6,13⟩,⟨-3,-1,7,9⟩,⟨-3,-1,8,12⟩,⟨-3,-1,9,11⟩,⟨-3,-1,10,11⟩,⟨-3,-1,11,10⟩,⟨-3,-1,12,12⟩,⟨-3,-1,13,11⟩]⟩,
⟨1,-2,-2,0,0,[(0,-2,3),(-2,2,1),(2,-2,-2)],0,-2,3,4,0,0,0,0,16,0,0,0,1611978078643614385242445217505975440136894796052086009227884892251930138278651962854619260807931803392500607968854243701997971503843072128455549165883700857150297902278801930802116664298688713394695130676632637710699878758048517327472046760372612919838259404702303735324681166764477174820250235644934771499494766850602457637705248080173490059157923889122480741740136200905699030290533339290903464945437731408586872717136622939452411402624441718264820104694817926704221407177443324592327161112180940986159297611163113330388634174150145306285172125514271492324887520766617331854137314193633991419076247008904680841049707851418281507992967642041534543468851295061185426538209796997317409660229655432872132549665632994145209124785235228929832819943356045328934003415106430063830212523920802359844300080918332610238399829223816203318651574433973481474766852655975827581039074482637170184364126134801906507001044634592343084854059501681602992628808734986366612386473746201086036058611685161098251215043631749715740587685719061108012896998804359470989403437827380618748993962319315931476205626786017198156029479945668503331853093410915771966640416079066744488744017335097307198199435255548910154917742497437179074629978685627137916135801755842712317918708276973699943115323171008963533169267724266850408623113985760953312,145223559615486486004667521625352785792487188949416404471672439228083751872932661798265789277664493524449867995765188140773633159329108808014934670295735104402421866473847376537132152337221931979012611332639471126520454784666802771829167519426497688822516046505275565216,[⟨-4,-3,0,29⟩,⟨-4,-3,1,29⟩,⟨-4,-3,2,28⟩,⟨-4,-3,3,24⟩,⟨-4,-3,4,27⟩,⟨-4,-3,5,23⟩,⟨-4,-3,6,27⟩,⟨-4,-3,7,23⟩,⟨-4,-3,8,26⟩,⟨-4,-3,9,25⟩,⟨-4,-3,10,26⟩,⟨-4,-3,11,24⟩,⟨-4,-3,12,26⟩,⟨-4,-3,13,25⟩,⟨-3,-2,0,21⟩,⟨-3,-2,1,21⟩,⟨-3,-2,2,20⟩,⟨-3,-2,3,16⟩,⟨-3,-2,4,19⟩,⟨-3,-2,5,15⟩,⟨-3,-2,6,19⟩,⟨-3,-2,7,15⟩,⟨-3,-2,8,18⟩,⟨-3,-2,9,17⟩,⟨-3,-2,10,18⟩,⟨-3,-2,11,16⟩,⟨-3,-2,12,18⟩,⟨-3,-2,13,17⟩]⟩,
⟨2,-2,0,-2,-2,[(-2,2,3),(0,-2,3)],-2,2,3,4,0,-2,3,4,4,16,4,1,1248429343043329889266433923417158387588674690524464643070379977202809852742134691405300716455769664978982382037742776131924884164043516842819095557623377519677648880116945423388671456188770905981667788064679250900809499218914733420535201975708980614001915284040614854017691703831589279778825365333629646221861063875789824589239499125241789733333249643539453815201464919226607404800125833335524893161571107029905616736612854431435791378230388453411782289210054310391290140836151836416272405188776214679746194037349447144526668045808350701656321736846052281330384383272029300722826452043474622235063636074000557305349392959272837917318653996357247310506465543726836603871770971607446138223028734390057257504607831356792692567175852700574458517336876406527531246357322935149889798668182082014748474351630430685423257352056462034803581553176947413448971930948614256951360269943340508581140211220810376792120603207565038957076764322292148108379447658786752379006723341960389699945762882404913355952571563506503492619412546612457587513657383339667350509203035272681043556606123301023002889848631386387644704516307761640340799531072053208540944587722198028441299435048234561232087433474158292503025731465991741718970092652019470969408848236248768369368851446360527770304028376131489510392354951161636616524179106267691037754870435440298947349323134477000333576726107815281410811030510098977435873287328131979705800258068454905721398044894140695451524202672445934971041787790909374110243131287563604562889811338588114915153887765832262386599193944041833832639201782438052143008812836889833839458309727616347937251807498734476664831990030850882593031357775013016774289937034382207965055527134190631681305381128520210057349449427364985097479521915448643655600228147502476625740410079763415393853545031971330328876793611965652553341304377392786241185279458946650719128552110812860875348998851755070737219919522553016771252484570398595525514858185431872043392500594874166875998336996200089974782889660855441310976274101372725128334641303548662777782820381247755074817905538961835392157747450976522544019599515214208427407134491675406839904703056924337054126939072254649412035499376511285329178784299979633703334177944970984731073617040680252622328217111989122687871625647049642446039226518330488523446435881821490266895283113174873121541385475105938263556104709872007127575317978509597421439585300670686747780264034064878461117009397412433066298933540697401134450725311815735411864676766702082478631230066564602741145660433584982372662229292863363780944652684686019436105815124613539221143192809199097615112683006998754261190179070858282385763443642203823433297956064202080344205958064714882842331668122573519543741337774481166861764891078312518454924648729266952030944417241270472909433525910645887881843651326450608044270995029022911560969915791130097085617274389823753417165406481406353778894756300617056494193816973739867916234388410994490869862292120523065641083609206633209680070231151762518957176382040951671104346976787199413164495764468470960308439917147867428357861142673505389987505570089502171848489038129525649259863610768127227746762004297217855093324326900571172075110176853944334489558742005456463003753869498798640698980072484250878309195562442023502728626651779508693788732840075555959566607489664257139363669429067049701452657947869560794382639114938581439100734866822504107215304491360707445051557993420082380617883522934471693148320276480915938341658431185436642153907012613993668367217220118892231649095761332835276580232003670085157199304100128805703549060134638425469720979671035935018354911127813897845637425397829219416978948547429565928950692684255558889367680221782831479703891255855377011552837991808346687209731374411985737340825550459313719062679144971717436118730267628704163361897260979203225200876417192736758552070935695332476122578564038911214618022435431841238266507646807430477887874981395347771518257715157616597727413706785028854585103505452218677277320662108265926618397652338758019655799579336487660049666189703298101521451098396123819153600574848276934602148203887749764895934051370257730741746944467111329520304073823008947495003374347044694917298509797281400484952196313447916075552187168582894571120169900331769153458161924859222609743232575776744794268214661558673604112320414620066310055378630433478352521815132420645106287451497819342532420315462234116723429852495944976480891820862233148620304637641388987605508703539002779464792126809832404348743826215532538571115162369582084919418762083866602199559347412426246673606237634549395446896075951627351679440011899133166681609250280433028366968023307701968744012087142271200705131836609457196674779529413055399855244085057194656802493363166424959389652861963441455493219610780412658427960147942499610129833980701903026175727124339070456733578700247382352600190013548880860020811181090562194579784719304646127469803292118894740082946154221433318255172198345804011580476776474961966412044354500789427629193705311858711310834170569152949889617049480200694387208833100470164880779590872781147681266923045549332972087551425166253694705212162335629534805527166025565591424942850397046380263189854091277821828550361765499803846873440751032447731215946634797559612841438273913750496,23543541055543318937994047447518813273698930200397055785501042341821869475478947192194582238262830874808615360946707616271459726872137716910285256440928762671402962512702271484611228167347122483110296614971169139679733345098527517101425727845710688593649361227683829803668516065810900826997139717280367177797628590991420278847495393144291480405098076504971319645429902593699619196912860795675234731407560558860217630239782713346918673459207096115511511631129542521073181471369311991484085640464195029755433743456228348721688871872635224885079253341162979749724281250035475310915990120495718297378020566331035679552409555006549477344664695585696851048444195415363935183993359974437116908927360873023274694120628359711725840351400369200467335475894949595299546550961779264825156876866351192192178050955084280674413041385534225583758261085974903472095801436120956115699392761732977497464311274421191962925792641066769572566029128141966693270253057034304309914407338995608572502780821458299245060589938740476306801349654691450975535904122390904017470658534023888079233008406896845984,[⟨-6,-3,0,33⟩,⟨-6,-3,1,32⟩,⟨-6,-3,2,31⟩,⟨-6,-3,3,28⟩,⟨-6,-3,4,30⟩,⟨-6,-3,5,27⟩,⟨-6,-3,6,31⟩,⟨-6,-3,7,27⟩,⟨-6,-3,8,30⟩,⟨-6,-3,9,29⟩,⟨-6,-3,10,29⟩,⟨-6,-3,11,28⟩,⟨-6,-3,12,30⟩,⟨-6,-3,13,29⟩,⟨-5,-3,0,31⟩,⟨-5,-3,1,30⟩,⟨-5,-3,2,29⟩,⟨-5,-3,3,26⟩,⟨-5,-3,4,28⟩,⟨-5,-3,5,25⟩,⟨-5,-3,6,29⟩,⟨-5,-3,7,25⟩,⟨-5,-3,8,28⟩,⟨-5,-3,9,27⟩,⟨-5,-3,10,27⟩,⟨-5,-3,11,26⟩,⟨-5,-3,12,28⟩,⟨-5,-3,13,27⟩,⟨-5,-2,0,25⟩,⟨-5,-2,1,24⟩,⟨-5,-2,2,23⟩,⟨-5,-2,3,20⟩,⟨-5,-2,4,22⟩,⟨-5,-2,5,19⟩,⟨-5,-2,6,23⟩,⟨-5,-2,7,19⟩,⟨-5,-2,8,22⟩,⟨-5,-2,9,21⟩,⟨-5,-2,10,21⟩,⟨-5,-2,11,20⟩,⟨-5,-2,12,22⟩,⟨-5,-2,13,21⟩,⟨-4,-2,0,23⟩,⟨-4,-2,1,22⟩,⟨-4,-2,2,21⟩,⟨-4,-2,3,18⟩,⟨-4,-2,4,20⟩,⟨-4,-2,5,17⟩,⟨-4,-2,6,21⟩,⟨-4,-2,7,17⟩,⟨-4,-2,8,20⟩,⟨-4,-2,9,19⟩,⟨-4,-2,10,19⟩,⟨-4,-2,11,18⟩,⟨-4,-2,12,20⟩,⟨-4,-2,13,19⟩]⟩]

def cfg : GalCert.Cfg 14 := ⟨adj, (0, 0, 12), 16, regsData, 0, 12⟩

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
def hqAll : PLift ((List.range 33).all cfg.certRow = true) := ⟨by decide +kernel⟩

theorem hc : cfg.check = true := by
  have e : cfg.regs.length = 33 := by decide +kernel
  refine GalCert.Cfg.check_of_parts cfg hh (fun r hr => ?_) (fun r hr => ?_)
  · rw [e] at hr; interval_cases r
    exacts [hr0.down, hr1.down, hr2.down, hr3.down, hr4.down, hr5.down, hr6.down, hr7.down, hr8.down, hr9.down, hr10.down, hr11.down, hr12.down, hr13.down, hr14.down, hr15.down, hr16.down, hr17.down, hr18.down, hr19.down, hr20.down, hr21.down, hr22.down, hr23.down, hr24.down, hr25.down, hr26.down, hr27.down, hr28.down, hr29.down, hr30.down, hr31.down, hr32.down]
  · rw [e] at hr; exact GalCert.Cfg.all_range hqAll.down hr

set_option maxHeartbeats 0 in
theorem hV : cfg.vbound 45 = true := by decide +kernel

theorem hball : ∀ n, ball n = GalCert.ball cfg.adj cfg.x0 n
  | 0 => rfl
  | n + 1 => by rw [ball, GalCert.ball, hball n]; rfl

theorem ha (n : ℕ) (hn : 1 ≤ n) : a n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a, hball, hball]
  exact GalCert.Cfg.card_step hc k

set_option maxRecDepth 100000 in
def Avals : List ℕ := [1,6,8,14,18,26,26,34,36,50,42,58,54,70,56,78,72,94,72,102,90,114,86,122,108,138,102,146,126,158,116,166,144,182,132,190,162,202,146,210,180,226,162,234,198,246,176,254,216,270,192,278,234,290,206,298,252,314,222,322,270,334,236,342,288,358,252,366,306,378,266,386,324,402,282,410,342,422,296,430,360,446,312,454,378,466,326,474,396,490,342,498,414]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA0 : (List.range' 0 4).map cfg.Af = [1,6,8,14] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA1 : (List.range' 4 4).map cfg.Af = [18,26,26,34] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA2 : (List.range' 8 4).map cfg.Af = [36,50,42,58] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA3 : (List.range' 12 4).map cfg.Af = [54,70,56,78] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA4 : (List.range' 16 4).map cfg.Af = [72,94,72,102] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA5 : (List.range' 20 4).map cfg.Af = [90,114,86,122] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA6 : (List.range' 24 4).map cfg.Af = [108,138,102,146] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA7 : (List.range' 28 4).map cfg.Af = [126,158,116,166] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA8 : (List.range' 32 4).map cfg.Af = [144,182,132,190] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA9 : (List.range' 36 4).map cfg.Af = [162,202,146,210] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA10 : (List.range' 40 4).map cfg.Af = [180,226,162,234] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA11 : (List.range' 44 4).map cfg.Af = [198,246,176,254] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA12 : (List.range' 48 4).map cfg.Af = [216,270,192,278] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA13 : (List.range' 52 4).map cfg.Af = [234,290,206,298] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA14 : (List.range' 56 4).map cfg.Af = [252,314,222,322] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA15 : (List.range' 60 4).map cfg.Af = [270,334,236,342] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA16 : (List.range' 64 4).map cfg.Af = [288,358,252,366] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA17 : (List.range' 68 4).map cfg.Af = [306,378,266,386] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA18 : (List.range' 72 4).map cfg.Af = [324,402,282,410] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA19 : (List.range' 76 4).map cfg.Af = [342,422,296,430] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA20 : (List.range' 80 4).map cfg.Af = [360,446,312,454] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA21 : (List.range' 84 4).map cfg.Af = [378,466,326,474] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA22 : (List.range' 88 4).map cfg.Af = [396,490,342,498] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA23 : (List.range' 92 1).map cfg.Af = [414] := by decide +kernel

set_option maxRecDepth 100000 in
theorem hAv : (List.range 93).map cfg.Af = Avals := by
  rw [List.range_eq_range']
  exact GalCert.Cfg.rmap_app cfg.Af 0 4 89 hA0 (GalCert.Cfg.rmap_app cfg.Af 4 4 85 hA1 (GalCert.Cfg.rmap_app cfg.Af 8 4 81 hA2 (GalCert.Cfg.rmap_app cfg.Af 12 4 77 hA3 (GalCert.Cfg.rmap_app cfg.Af 16 4 73 hA4 (GalCert.Cfg.rmap_app cfg.Af 20 4 69 hA5 (GalCert.Cfg.rmap_app cfg.Af 24 4 65 hA6 (GalCert.Cfg.rmap_app cfg.Af 28 4 61 hA7 (GalCert.Cfg.rmap_app cfg.Af 32 4 57 hA8 (GalCert.Cfg.rmap_app cfg.Af 36 4 53 hA9 (GalCert.Cfg.rmap_app cfg.Af 40 4 49 hA10 (GalCert.Cfg.rmap_app cfg.Af 44 4 45 hA11 (GalCert.Cfg.rmap_app cfg.Af 48 4 41 hA12 (GalCert.Cfg.rmap_app cfg.Af 52 4 37 hA13 (GalCert.Cfg.rmap_app cfg.Af 56 4 33 hA14 (GalCert.Cfg.rmap_app cfg.Af 60 4 29 hA15 (GalCert.Cfg.rmap_app cfg.Af 64 4 25 hA16 (GalCert.Cfg.rmap_app cfg.Af 68 4 21 hA17 (GalCert.Cfg.rmap_app cfg.Af 72 4 17 hA18 (GalCert.Cfg.rmap_app cfg.Af 76 4 13 hA19 (GalCert.Cfg.rmap_app cfg.Af 80 4 9 hA20 (GalCert.Cfg.rmap_app cfg.Af 84 4 5 hA21 (GalCert.Cfg.rmap_app cfg.Af 88 4 1 hA22 (hA23)))))))))))))))))))))))

set_option maxHeartbeats 0 in
theorem hrec : ∀ k, (([(1, 15), (-1, 11), (-1, 7), (1, 3)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide)
    (GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 0 in
theorem hgfw : ∀ n < 45 + 2 * cfg.L, ((GalCert.csOf [1, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 1] 15).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem hsmall : ∀ n < 15, GalCert.conv a [1, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 1] n = ([1, 6, 8, 14, 17, 20, 18, 20, 17, 18, 8, 10, 1, 0, -4] : List ℤ).getD n 0 := by
  have e : a = fun n => if n = 0 then 1 else if n < 93 then (Avals.getD n 0 : ℤ) else (cfg.A n : ℤ) := by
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

end P315902

open PowerSeries OMA.S_oeis_a315902 in
theorem OMA.solution : type_of% @OMA.S_oeis_a315902.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 15 := ⟨n - 15, by omega⟩
    have h := P315902.hrec k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    rw [show k + 15 - 4 = k + 11 by omega,
      show k + 15 - 8 = k + 7 by omega,
      show k + 15 - 12 = k + 3 by omega,
      P315902.ha (k + 15) (by omega),
      P315902.ha (k + 11) (by omega),
      P315902.ha (k + 7) (by omega),
      P315902.ha (k + 3) (by omega)]
    linarith
  · have hD : (X^12 - X^8 - X^4 + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : (-4*X^14 + X^12 + 10*X^11 + 8*X^10 + 18*X^9 + 17*X^8 + 20*X^7 + 18*X^6 + 20*X^5 + 17*X^4 + 14*X^3 + 8*X^2 + 6*X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 6, 8, 14, 17, 20, 18, 20, 17, 18, 8, 10, 1, 0, -4] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from P315902.hc P315902.hV a P315902.ha _ _ 15 (by decide) (by decide) P315902.hgfw P315902.hsmall
