import OMAStatements.S_oeis_a311542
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
  Nat.land (Nat.shiftRight T (Nat.mul B k)) 16383

def ci (k j : ℕ) : ℕ := (if k = 0 then 0 else 1) + (if j = 0 then 0 else 2)
def kkOf (c : ℕ) : ℕ := c % 2
def jjOf (c : ℕ) : ℕ := c / 2

def findOut (R : Region m) (B : Base m) (b e c : ℕ) : Tgt :=
  let kk := kkOf c; let jj := jjOf c
  let d := (C.adj B.i).getD e edflt
  let vx := B.x + d.1 + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux
  let vy := B.y + d.2.1 + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy
  let pk := Nat.land (Nat.shiftRight R.outN (Nat.mul 11
    (Nat.add (Nat.mul (Nat.add (Nat.mul b 5) e) (ncases R.kind)) c))) 2047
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
  let pk := Nat.land (Nat.shiftRight R.predN (Nat.mul 14
    (Nat.add (Nat.mul b (ncases R.kind)) c))) 16383
  let r2 := Nat.land pk 63
  let b2 := Nat.land (Nat.shiftRight pk 6) 31
  let e2 := Nat.shiftRight pk 11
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


namespace P311542
open OMA.S_oeis_a311542

def adjL (i : Fin 10) : List (ℤ × ℤ × Fin 10) :=
  match i.val with
  | 0 => [(0, 0, 1), (-1, 0, 5), (0, 0, 6), (0, -1, 7)]
  | 1 => [(0, 0, 0), (-1, 0, 2), (0, 0, 4), (0, 0, 6)]
  | 2 => [(1, 0, 1), (0, 0, 3), (1, 0, 7), (0, 0, 9)]
  | 3 => [(0, 0, 2), (0, 0, 4), (0, 0, 8), (0, 0, 9)]
  | 4 => [(0, 0, 1), (0, 0, 3), (0, 0, 5), (0, 0, 6)]
  | 5 => [(1, 0, 0), (0, 0, 4), (0, 0, 6), (0, -1, 9)]
  | 6 => [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, -1, 8)]
  | 7 => [(0, 1, 0), (-1, 0, 2), (0, 0, 8), (-1, 0, 9)]
  | 8 => [(0, 0, 3), (0, 1, 6), (0, 0, 7), (0, 0, 9)]
  | _ => [(0, 0, 2), (0, 0, 3), (0, 1, 5), (1, 0, 7), (0, 0, 8)]

theorem hadj : SGBridge.adjOk E adjL = true := by decide +kernel

set_option maxRecDepth 100000 in
noncomputable def regsData : List (GalCert.Region 10) := [
⟨0,0,0,0,0,[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)],0,0,0,0,0,0,0,0,0,0,0,0,921779250382111730663786927990779690816054704899238159100489472427709371942981754404149738136144949963811123799846634530725252363178349373574430257516542063490533440,539029535115801708228552873982263130324992,[⟨0,0,0,0⟩,⟨0,0,1,1⟩,⟨0,0,2,4⟩,⟨0,0,3,3⟩,⟨0,0,4,2⟩,⟨0,0,5,2⟩,⟨0,0,6,1⟩,⟨0,0,7,3⟩,⟨0,0,8,4⟩,⟨0,0,9,4⟩]⟩,
⟨0,0,0,0,0,[(1,-1,0),(-1,1,0),(-1,-1,1),(1,1,-2)],0,0,0,0,0,0,0,0,0,0,0,0,924698274758470549845717565477255066770744520991271991684832454206881616899297646538422408110873253278350549971798634449831530796695568720430448556108308613958430785,551387124363178589481328837016630977380417,[⟨-1,-1,0,6⟩,⟨-1,-1,1,5⟩,⟨-1,-1,2,2⟩,⟨-1,-1,3,3⟩,⟨-1,-1,4,4⟩,⟨-1,-1,5,5⟩,⟨-1,-1,6,5⟩,⟨-1,-1,7,4⟩,⟨-1,-1,8,3⟩,⟨-1,-1,9,2⟩]⟩,
⟨1,-1,-1,0,0,[(1,-1,0),(-1,1,0),(-1,-1,4)],-1,-1,4,2,0,0,0,0,6,0,0,0,3410676253221360811447874175031892269107104111090628073074565071238152416969936968115559899574460441561596962401796845818991913737430980692569934127869386893370956425566639968019750785023185395812255230635173008811161726632184252354908332800828919066965020412317402063103983503941973205682202749811522793865872759165273625455628354,771944973672346454583705337002627698690616956657848245562545755964978232222075093058,[⟨-2,-2,0,12⟩,⟨-2,-2,1,11⟩,⟨-2,-2,2,8⟩,⟨-2,-2,3,9⟩,⟨-2,-2,4,10⟩,⟨-2,-2,5,11⟩,⟨-2,-2,6,11⟩,⟨-2,-2,7,10⟩,⟨-2,-2,8,9⟩,⟨-2,-2,9,8⟩]⟩,
⟨0,0,0,0,0,[(1,0,0),(-1,0,0),(0,-1,1),(0,1,-3)],0,0,0,0,0,0,0,0,0,0,0,0,43881464589838930158957403763365486109291491364054464080795559131344234077041407398086558148205722439389914712037038395983172258273676105085304300299913768157222233498864240524503442534693757487938382649572564581462420262010062033060479148071191632838558823365359209699985040175483386729003524572297739671146448282573762450884930753768386081555162247784484180659724344308354851558510855892165515743230254521974699734983195723265529039511472694529334039368181705389710539018578486777975217611253827,1068352954718831742042346205613058558962859102784944326202344900884136460692682000513942801035580565897033780994607276259360835,[⟨0,-3,0,12⟩,⟨0,-3,1,11⟩,⟨0,-3,2,10⟩,⟨0,-3,3,10⟩,⟨0,-3,4,11⟩,⟨0,-3,5,12⟩,⟨0,-3,6,12⟩,⟨0,-3,7,9⟩,⟨0,-3,8,9⟩,⟨0,-3,9,9⟩,⟨0,-2,0,8⟩,⟨0,-2,1,7⟩,⟨0,-2,2,7⟩,⟨0,-2,3,6⟩,⟨0,-2,4,7⟩,⟨0,-2,5,8⟩,⟨0,-2,6,8⟩,⟨0,-2,7,5⟩,⟨0,-2,8,5⟩,⟨0,-2,9,6⟩,⟨0,-1,0,4⟩,⟨0,-1,1,3⟩,⟨0,-1,2,4⟩,⟨0,-1,3,3⟩,⟨0,-1,4,4⟩,⟨0,-1,5,5⟩,⟨0,-1,6,4⟩,⟨0,-1,7,1⟩,⟨0,-1,8,2⟩,⟨0,-1,9,3⟩]⟩,
⟨1,0,-2,0,0,[(1,0,0),(-1,0,0),(0,-1,4)],0,-1,4,2,0,0,0,0,8,0,0,0,104191044289637324194334518905072701753339997118572386838783801479325883196934996529425319875244142385661226175710849068997365108372678709994575788878615412303359816555401976364986745801848153445524127104944574759152110189338472959749318567821348942040006156052394732396405827555067890972102439006533935251534281997551243416981348115563790718925406818328399569090540199629626534152121308213170189902378733771403312804304614333455643677781781250775209285936265289372277993413539003426490938606571066671609082597953961378988750540088869803188142438790184333766260004825674164389733695006836558631035524151280660303778943664268191968694240111980528070638939152719940,1489958418061907608487960213941608298445427129195628300696784750668032241569400664634570067653218468750630863515766064362711616100064728438884460493643315879100239904836,[⟨0,-5,0,20⟩,⟨0,-5,1,19⟩,⟨0,-5,2,18⟩,⟨0,-5,3,18⟩,⟨0,-5,4,19⟩,⟨0,-5,5,20⟩,⟨0,-5,6,20⟩,⟨0,-5,7,17⟩,⟨0,-5,8,17⟩,⟨0,-5,9,17⟩,⟨0,-4,0,16⟩,⟨0,-4,1,15⟩,⟨0,-4,2,14⟩,⟨0,-4,3,14⟩,⟨0,-4,4,15⟩,⟨0,-4,5,16⟩,⟨0,-4,6,16⟩,⟨0,-4,7,13⟩,⟨0,-4,8,13⟩,⟨0,-4,9,13⟩]⟩,
⟨0,0,0,0,0,[(2,1,0),(-2,-1,0),(1,-2,1),(-1,2,-5)],0,0,0,0,0,0,0,0,0,0,0,0,931337683092163610970451110200234417980799637548718447928553047134878709780275533107418378208229045339557871479011598179771623016983045636310442305490384234636777541,550536366519734896236383775250063225307205,[⟨1,-2,0,9⟩,⟨1,-2,1,8⟩,⟨1,-2,2,9⟩,⟨1,-2,3,8⟩,⟨1,-2,4,9⟩,⟨1,-2,5,10⟩,⟨1,-2,6,9⟩,⟨1,-2,7,7⟩,⟨1,-2,8,7⟩,⟨1,-2,9,8⟩]⟩,
⟨1,1,-2,0,0,[(2,1,0),(-2,-1,0),(1,-2,10)],1,-2,10,5,0,0,0,0,8,0,0,0,3437218490931458579990678685979069522406222254684184442596666135209737328938953880390458095688394874101014686613566096506232087662572842690418040537323570881150279683225125693842782824687963253839144966347460250429957022121204611012434569770244723967071427568836802252875484473770283463827730645368609398788617650626934448800804934,769810556372466949096565614347905728035402399686329243612162746557962205699024977990,[⟨2,-4,0,17⟩,⟨2,-4,1,16⟩,⟨2,-4,2,17⟩,⟨2,-4,3,16⟩,⟨2,-4,4,17⟩,⟨2,-4,5,18⟩,⟨2,-4,6,17⟩,⟨2,-4,7,15⟩,⟨2,-4,8,15⟩,⟨2,-4,9,16⟩]⟩,
⟨0,0,0,0,0,[(1,1,0),(-1,-1,0),(1,-1,1),(-1,1,-4)],0,0,0,0,0,0,0,0,0,0,0,0,7690479810773643028278841078629306258118779785253460869740004597291966490176435957676238903691347256335530781638788093424612158677858340407498642826151161774709570772261587778495070496488500174742335240138241050162104370582303899036272965151090844859021253256817199085001903014147157798914685415967916468212503863743731226693998663,770181582101440611511989660023682605578596012403891256447285342659668586743371710535,[⟨1,-1,0,6⟩,⟨1,-1,1,5⟩,⟨1,-1,2,7⟩,⟨1,-1,3,6⟩,⟨1,-1,4,6⟩,⟨1,-1,5,7⟩,⟨1,-1,6,6⟩,⟨1,-1,7,4⟩,⟨1,-1,8,5⟩,⟨1,-1,9,6⟩,⟨2,-2,0,11⟩,⟨2,-2,1,10⟩,⟨2,-2,2,12⟩,⟨2,-2,3,11⟩,⟨2,-2,4,11⟩,⟨2,-2,5,12⟩,⟨2,-2,6,11⟩,⟨2,-2,7,9⟩,⟨2,-2,8,10⟩,⟨2,-2,9,11⟩]⟩,
⟨1,2,-2,0,0,[(1,1,0),(-1,-1,0),(1,-1,6)],1,-1,6,4,0,0,0,0,10,0,0,0,104551580802420752126542369851850250962791143821522216500253370490965352831451551586903094797772077711923964363797865999889323495996169096196503949933854061034612141265662183401704004594181965497983089033905942184259347659258292327069169828204679897795379476222613766721239919786655747860609320246155166804811149708255861708179989029839656615176186833233686385393349399989282523636951483544946929622726537070170078511033920631321418811458675086727854527036548124584122814787597949988361203294032031679016329020194230566818377862544403597708095649319285608445591622810495760688440380920938808969317778917780172987590460568545586986837725842587729957145579628937288,1496178110169611304365489710583111119763864533226300564051469628107348457401871193299758515085273804708502625500418312863633865568720575932896209812497343255642299826248,[⟨3,-3,0,16⟩,⟨3,-3,1,15⟩,⟨3,-3,2,17⟩,⟨3,-3,3,16⟩,⟨3,-3,4,16⟩,⟨3,-3,5,17⟩,⟨3,-3,6,16⟩,⟨3,-3,7,14⟩,⟨3,-3,8,15⟩,⟨3,-3,9,16⟩,⟨4,-4,0,21⟩,⟨4,-4,1,20⟩,⟨4,-4,2,22⟩,⟨4,-4,3,21⟩,⟨4,-4,4,21⟩,⟨4,-4,5,22⟩,⟨4,-4,6,21⟩,⟨4,-4,7,19⟩,⟨4,-4,8,20⟩,⟨4,-4,9,21⟩]⟩,
⟨1,1,0,0,0,[(0,1,0),(0,-1,0),(1,0,1)],1,0,1,1,0,0,0,0,3,0,0,0,3457125124126678949136427097933686402561860722090494442703084568990992877147310951309717105615792447880481838376070018901302427923129470945943589518924026951610766560747827466542688324612940988026668890590184599259648421327130884982026360834320336002738006433356754808749895170326944612155931731674407710633877582031600899672131657,752379546371454370492423497306626119896733529019015425570316229129452739716166336832,[⟨1,0,0,3⟩,⟨1,0,1,4⟩,⟨1,0,2,7⟩,⟨1,0,3,6⟩,⟨1,0,4,5⟩,⟨1,0,5,5⟩,⟨1,0,6,4⟩,⟨1,0,7,5⟩,⟨1,0,8,6⟩,⟨1,0,9,7⟩]⟩,
⟨1,1,1,0,0,[(-1,1,0),(1,-1,0),(1,1,2)],1,1,2,2,0,0,0,0,6,0,0,0,3463760715986019469255162094525973996523391454178752255235422644569000869258277695259718392458840938451585999862595034383851888000317050117958107976691533704797405517928211089672402775526907469045199029362391120224215587325793782690896727166827918765285965927803829600305492285185051451640894393947553072556125592199650302157279306,752498124595195584482270537696123452994415037512704602738476802865923909510101483851,[⟨1,1,0,6⟩,⟨1,1,1,7⟩,⟨1,1,2,10⟩,⟨1,1,3,9⟩,⟨1,1,4,8⟩,⟨1,1,5,8⟩,⟨1,1,6,7⟩,⟨1,1,7,9⟩,⟨1,1,8,10⟩,⟨1,1,9,10⟩]⟩,
⟨0,0,0,0,0,[(-1,0,0),(1,0,0),(0,1,1),(0,-1,-2)],0,0,0,0,0,0,0,0,0,0,0,0,7714942926676383264855129089117244078899695822442785316937889398560392988832609439657676499503595452089687187907919672610430560303177755361407094120227673999641828104378179371516358275074721435122773717566804204064147717143006692418973061110910010518339273869462678695272081276227961401762700496311655453952473942849869579026331723,828492016803362519585466668589778169624953913070253131198911149795790310356983923136,[⟨0,1,0,4⟩,⟨0,1,1,5⟩,⟨0,1,2,8⟩,⟨0,1,3,7⟩,⟨0,1,4,6⟩,⟨0,1,5,5⟩,⟨0,1,6,5⟩,⟨0,1,7,7⟩,⟨0,1,8,8⟩,⟨0,1,9,8⟩,⟨0,2,0,8⟩,⟨0,2,1,9⟩,⟨0,2,2,12⟩,⟨0,2,3,11⟩,⟨0,2,4,10⟩,⟨0,2,5,9⟩,⟨0,2,6,9⟩,⟨0,2,7,11⟩,⟨0,2,8,12⟩,⟨0,2,9,12⟩]⟩,
⟨1,0,2,0,0,[(-1,0,0),(1,0,0),(0,1,3)],0,1,3,2,0,0,0,0,8,0,0,0,104912089702057093061383007531093051859719527817527204536638810099316599402927152530840447204342430037100628713239133028616954429987395370111895620217405914686375501475598655858440118213302424133128794642268239306864430835466424656424811303512543589829837087108830346696736496287762687906394009158201599798494292332764904102103177043176684494733634441325558197319268316264521163027149535754396820448779514538571162915406335646626473501083444858848226941291992206781784356444070875050554364590723808704274131136301650632881654920408039345087782881241501733485142514831261438837159331179624544132327768767943253146380348172835826294065590570812526209516857798582348,1609744820598173878332458194087203489433454264672857301959059012251805378469505759173017130807045638770178367026367008109442487777038109565568105178714896562259959678027,[⟨0,3,0,12⟩,⟨0,3,1,13⟩,⟨0,3,2,16⟩,⟨0,3,3,15⟩,⟨0,3,4,14⟩,⟨0,3,5,13⟩,⟨0,3,6,13⟩,⟨0,3,7,15⟩,⟨0,3,8,16⟩,⟨0,3,9,16⟩,⟨0,4,0,16⟩,⟨0,4,1,17⟩,⟨0,4,2,20⟩,⟨0,4,3,19⟩,⟨0,4,4,18⟩,⟨0,4,5,17⟩,⟨0,4,6,17⟩,⟨0,4,7,19⟩,⟨0,4,8,20⟩,⟨0,4,9,20⟩]⟩,
⟨0,0,0,0,0,[(-2,-1,0),(2,1,0),(-1,2,1),(1,-2,-5)],0,0,0,0,0,0,0,0,0,0,0,0,945737733597126672077112801572530442595689894978681227385043235321979269744945717426638491852052703543670217720849546225771611981054796658955177641599000373088647245,534691002436768036035667889236825698681229,[⟨-1,2,0,9⟩,⟨-1,2,1,9⟩,⟨-1,2,2,10⟩,⟨-1,2,3,10⟩,⟨-1,2,4,9⟩,⟨-1,2,5,8⟩,⟨-1,2,6,8⟩,⟨-1,2,7,11⟩,⟨-1,2,8,11⟩,⟨-1,2,9,11⟩]⟩,
⟨1,-1,2,0,0,[(-2,-1,0),(2,1,0),(-1,2,10)],-1,2,10,5,0,0,0,0,8,0,0,0,3490302945784382415850336157124678607245174588319956017133695382303834807158465750220168369278276656701135699933989367326898139067978891113986042549872528159614881679061764542393121192423403222991761854073907515930808868594426506614618692959778475799662791590892054120687526324631745803807713109518701554357908216159924238069952590,745383424413887193470632684920808084024856151044968689118438191665434018055870185870,[⟨-2,4,0,17⟩,⟨-2,4,1,17⟩,⟨-2,4,2,18⟩,⟨-2,4,3,18⟩,⟨-2,4,4,17⟩,⟨-2,4,5,16⟩,⟨-2,4,6,16⟩,⟨-2,4,7,19⟩,⟨-2,4,8,19⟩,⟨-2,4,9,19⟩]⟩,
⟨0,0,0,0,0,[(-1,-1,0),(1,1,0),(-1,1,1),(1,-1,-4)],0,0,0,0,0,0,0,0,0,0,0,0,7741400950813072434153183411748444916416619265466821900079239478000895822856607633814938810604753949617044476676559322143252897947924671781797394665605566729618384036120851733378678389598991947338593694862533932681829803341859837465267273979624801817023512447918049992593350159476813708503363972366920820784973451576200233152895055,821377779801462498119748218402356013236129895616028179976629486691459903721595715983,[⟨-2,2,0,11⟩,⟨-2,2,1,11⟩,⟨-2,2,2,10⟩,⟨-2,2,3,11⟩,⟨-2,2,4,10⟩,⟨-2,2,5,9⟩,⟨-2,2,6,10⟩,⟨-2,2,7,13⟩,⟨-2,2,8,12⟩,⟨-2,2,9,11⟩,⟨-1,1,0,6⟩,⟨-1,1,1,6⟩,⟨-1,1,2,6⟩,⟨-1,1,3,6⟩,⟨-1,1,4,5⟩,⟨-1,1,5,4⟩,⟨-1,1,6,5⟩,⟨-1,1,7,8⟩,⟨-1,1,8,7⟩,⟨-1,1,9,7⟩]⟩,
⟨1,-2,2,0,0,[(-1,-1,0),(1,1,0),(-1,1,6)],-1,1,6,4,0,0,0,0,10,0,0,0,105272612461966215900137504620966425076232537615285446482345207654865330587421417446645350840743999427874423667957268373598456343926864323023019714766412672120144085445430938212861753971792876989673558748498703410842181947589429102076579390067393214410256987919166140797795144370362256189956848903580804890135248080890049522291384057839199016776325212323544013137587034436224220078864408481018970956164251855840305114333207105615916074179619529474980331777089242163359861482776809511847205077964069082194929469604485960982370939871504633873795889708906181727804765909465762624407500721484132953290315056988855067372411579262892315975547468285127053998838381707344,1595923313878433310547781581883254198626941567444635804062936192783282300888938707225257308542778720314532230522869569319007300481927655932865772915595858233747417858448,[⟨-4,4,0,21⟩,⟨-4,4,1,21⟩,⟨-4,4,2,20⟩,⟨-4,4,3,21⟩,⟨-4,4,4,20⟩,⟨-4,4,5,19⟩,⟨-4,4,6,20⟩,⟨-4,4,7,23⟩,⟨-4,4,8,22⟩,⟨-4,4,9,21⟩,⟨-3,3,0,16⟩,⟨-3,3,1,16⟩,⟨-3,3,2,15⟩,⟨-3,3,3,16⟩,⟨-3,3,4,15⟩,⟨-3,3,5,14⟩,⟨-3,3,6,15⟩,⟨-3,3,7,18⟩,⟨-3,3,8,17⟩,⟨-3,3,9,16⟩]⟩,
⟨0,0,0,0,0,[(0,-1,0),(0,1,0),(-1,0,1),(1,0,-1)],0,0,0,0,0,0,0,0,0,0,0,0,952364232249770003832114219313770201145345088607859851020768343382863764129914186334042258247941165205259083748057296736927406529669413721318387773843495944836517969,535031305573850702263825963263173918474641,[⟨-1,0,0,3⟩,⟨-1,0,1,3⟩,⟨-1,0,2,2⟩,⟨-1,0,3,3⟩,⟨-1,0,4,2⟩,⟨-1,0,5,1⟩,⟨-1,0,6,2⟩,⟨-1,0,7,5⟩,⟨-1,0,8,4⟩,⟨-1,0,9,3⟩]⟩,
⟨1,-1,0,0,0,[(0,-1,0),(0,1,0),(-1,0,2)],-1,0,2,1,0,0,0,0,3,0,0,0,3516845137616110583127694726046286787416316948572164346920216680392375826552898141406333331927373924789578301515332999823097865407263161663455779063459648857129594491921704627939849285205510223034887279553485943845592183063092460200383459628416443379037327030862666311173483417297450811422802117184487678451851340772292801815810130,745857737761192504381577859708361051023316426388868718331597497277397085840688316818,[⟨-2,0,0,6⟩,⟨-2,0,1,6⟩,⟨-2,0,2,4⟩,⟨-2,0,3,5⟩,⟨-2,0,4,5⟩,⟨-2,0,5,4⟩,⟨-2,0,6,5⟩,⟨-2,0,7,7⟩,⟨-2,0,8,6⟩,⟨-2,0,9,5⟩]⟩,
⟨0,0,0,0,0,[(-2,0,1),(1,-1,1),(2,0,-2),(-1,1,-1)],0,0,0,0,0,0,0,0,0,0,0,0,956528082993838791386444917601655461272547370914982588993425346789441448198491199921187923890830109988849642118825647854030620251970120563870578020415052425175109715,550025911813674844084379073362720624509011,[⟨-1,-2,0,10⟩,⟨-1,-2,1,9⟩,⟨-1,-2,2,6⟩,⟨-1,-2,3,7⟩,⟨-1,-2,4,8⟩,⟨-1,-2,5,9⟩,⟨-1,-2,6,9⟩,⟨-1,-2,7,7⟩,⟨-1,-2,8,6⟩,⟨-1,-2,9,6⟩]⟩,
⟨1,-1,-1,0,0,[(-2,0,3),(1,-1,1),(-1,1,-1)],-2,0,3,2,0,0,0,0,6,0,0,0,3530117267394519976172587480064998383142791088622708291817473833370352436838264849777886106932700584573059258865926947802178633382759225093054508210316283994530922179416498791157309474010384283558019910697205874743028503439873619910800865187297855931750314262660834535069470636284803971203429884701284502508609923460748242084601940,766727526851988029440541306136891894691193047780689116692501490946193786095040528468,[⟨-2,-3,0,16⟩,⟨-2,-3,1,15⟩,⟨-2,-3,2,12⟩,⟨-2,-3,3,13⟩,⟨-2,-3,4,14⟩,⟨-2,-3,5,15⟩,⟨-2,-3,6,15⟩,⟨-2,-3,7,13⟩,⟨-2,-3,8,12⟩,⟨-2,-3,9,12⟩]⟩,
⟨1,0,-2,0,0,[(1,-1,2),(-2,0,1),(2,0,-2)],1,-1,2,2,0,0,0,0,8,0,0,0,105723264950256883551753419241320461942882767137091235947895311231650964390726177218791539915792653273989475230597646721734012655478651876625611319677154941946500148349182536534774293265053563005136753712708288709293881815096315506621722764842015818876127417493517255825299892034590623288314895509286983827507430978258249769913484612879666420497343310963269646989002681046709067344665286663897624120883320114464578468436958042547614014401776273337401729318036204206109795379668901234695280383153921482312202330373556163727551953359473881932969221591015996470756331361246976713701303648981640900083325170877078392946679844497271340947911570251695367025603165464661,1493874497588956266849497337243763574068360880009745834209046041402858652458814046557126316140672044739836825287318037697303507016043285611647847173241155249163092705365,[⟨-1,-4,0,18⟩,⟨-1,-4,1,17⟩,⟨-1,-4,2,14⟩,⟨-1,-4,3,15⟩,⟨-1,-4,4,16⟩,⟨-1,-4,5,17⟩,⟨-1,-4,6,17⟩,⟨-1,-4,7,15⟩,⟨-1,-4,8,14⟩,⟨-1,-4,9,14⟩,⟨-1,-3,0,14⟩,⟨-1,-3,1,13⟩,⟨-1,-3,2,10⟩,⟨-1,-3,3,11⟩,⟨-1,-3,4,12⟩,⟨-1,-3,5,13⟩,⟨-1,-3,6,13⟩,⟨-1,-3,7,11⟩,⟨-1,-3,8,10⟩,⟨-1,-3,9,10⟩]⟩,
⟨2,-1,-1,0,-2,[(-2,0,3),(1,-1,2)],-2,0,3,2,1,-1,2,2,6,8,4,3,19522308696229971493963354992459816803073264592687588147633022852465993178196154612750006450345569690814149052001023347112361156332627766876129188982700562643122669475103631700249086664977867047828926407415545966726091132335613417630345503933250134283284536585097101736994273149442629986374522217002228570838187300818717679136745243552591536616196476121625906025812798875252305275331310817103057734436436146230648501622015658192956538838043851375873555728567664729679759038431124739499277705287599722991231134356942746051840945185166916772800295753571304307099552730084250688239037360570326123809921041137678179940844189742055695008255278689375077664679693887243194992025780000288088090801473724159403619187512121287356902884951714641351357296668136205504038936560206328706436752194029047842192126480703938967879948690287875838546924288458490770245327156391681924931997232328679250554501244661095622899759903185783310948537195382755490906282836142426430247058426815093156417934576967712552107955938151346044247948718114669696197442932013438633212411840969289429432727301809866049371415699682931225397243888489071725865925422513830767292174399434575111419824725765169090959213197055543697160082146296024711719029541929801726287164677065098356945486676991379480951375830445358700655510311552731073414062954480528824463303815254,5638695684690847095767395818012237736376856133066098196525924639403374354047245835296462054418344363299203183961656898569341639050099043870642980427043773214387842402923995033481456385587726555872164406121361306588859633076211089236055582590407498788439877576405306437964392604965593959950679169100071737385932459286857812223785428156502,[⟨-2,-5,0,24⟩,⟨-2,-5,1,23⟩,⟨-2,-5,2,20⟩,⟨-2,-5,3,21⟩,⟨-2,-5,4,22⟩,⟨-2,-5,5,23⟩,⟨-2,-5,6,23⟩,⟨-2,-5,7,21⟩,⟨-2,-5,8,20⟩,⟨-2,-5,9,20⟩,⟨-2,-4,0,20⟩,⟨-2,-4,1,19⟩,⟨-2,-4,2,16⟩,⟨-2,-4,3,17⟩,⟨-2,-4,4,18⟩,⟨-2,-4,5,19⟩,⟨-2,-4,6,19⟩,⟨-2,-4,7,17⟩,⟨-2,-4,8,16⟩,⟨-2,-4,9,16⟩]⟩,
⟨0,0,0,0,0,[(-2,-1,1),(2,0,1),(2,1,-2),(-2,0,-2)],0,0,0,0,0,0,0,0,0,0,0,0,7794511289436949751309268393540696067970569953232124363281369999124349576440421252810015186087206759046575317299000534921937975473933827470380626934869530759689903889419860670696618523982765526267730713934705249377908583001653933415519018284196807363831548739265933355077292352055801582014772991207748369107359796345699662890410071,767098545343957219950631799037175197064701586144108189951401966250108923469988167767,[⟨1,-4,0,16⟩,⟨1,-4,1,15⟩,⟨1,-4,2,15⟩,⟨1,-4,3,14⟩,⟨1,-4,4,15⟩,⟨1,-4,5,16⟩,⟨1,-4,6,16⟩,⟨1,-4,7,13⟩,⟨1,-4,8,13⟩,⟨1,-4,9,14⟩,⟨1,-3,0,12⟩,⟨1,-3,1,11⟩,⟨1,-3,2,12⟩,⟨1,-3,3,11⟩,⟨1,-3,4,12⟩,⟨1,-3,5,13⟩,⟨1,-3,6,12⟩,⟨1,-3,7,10⟩,⟨1,-3,8,10⟩,⟨1,-3,9,11⟩]⟩,
⟨1,0,-2,0,0,[(-2,-1,3),(2,0,1),(-2,0,-2)],-2,-1,3,2,0,0,0,0,8,0,0,0,105993671132985801932373286522789173890448971278848602210720443935888687731099176644987604516694160628393876386919296894796602371473708971439742183666974358304930283157399822356330359127900575056742376479340585271358076121426166313797318013059164353653087365359426458282943372282074194764510663001683784817247471900557258280554320423395732799850486168801596527052623998053036916946720895471437641276135126966785731450246896970566443985489427162297651716756101905895898949406350393500798945317574666581689322489610049541436700528742155134238174154226073927895219689981420597589986724543081801989462143303245516801471497410989511872444784913182631808642708842659928,1494565586986795042232990494819333097189145521700562000786362208660772403138451395786380505339993148335160694274860026375073575458121380827096440612157693525282484781144,[⟨1,-6,0,24⟩,⟨1,-6,1,23⟩,⟨1,-6,2,22⟩,⟨1,-6,3,22⟩,⟨1,-6,4,23⟩,⟨1,-6,5,24⟩,⟨1,-6,6,24⟩,⟨1,-6,7,21⟩,⟨1,-6,8,21⟩,⟨1,-6,9,21⟩,⟨1,-5,0,20⟩,⟨1,-5,1,19⟩,⟨1,-5,2,18⟩,⟨1,-5,3,18⟩,⟨1,-5,4,19⟩,⟨1,-5,5,20⟩,⟨1,-5,6,20⟩,⟨1,-5,7,17⟩,⟨1,-5,8,17⟩,⟨1,-5,9,17⟩]⟩,
⟨1,1,-2,0,0,[(2,0,3),(-2,-1,1),(2,1,-2)],2,0,3,2,0,0,0,0,8,0,0,0,106083788075503944803943304884292431088391910117704304219972903411201069548806900108217847659764627136259660808041652134906731876449080634840135252152184939634610954399107501664146119979576048736000040134289202235413309683167084097947719814213138076221310841405323698059512906398241369145335208332828703137005179070457813994603834199599935151267286552546977904146696809855384069533839944000277714458581033057136737089581730959864625879384069737850027180066914276190055236057892186620977741535341550973151248770110738745270656810317727087545310950439354244039591992163675652513592885662367154066525137121840377906849477638890313002480180005657802968756323382118489,1490419149013502012184201859986143728096072100635583462024835702396795830320573187314355174021800304663069299599458783638335735320429475608559042363084233562464282099801,[⟨2,-6,0,24⟩,⟨2,-6,1,23⟩,⟨2,-6,2,23⟩,⟨2,-6,3,22⟩,⟨2,-6,4,23⟩,⟨2,-6,5,24⟩,⟨2,-6,6,24⟩,⟨2,-6,7,21⟩,⟨2,-6,8,21⟩,⟨2,-6,9,22⟩,⟨2,-5,0,20⟩,⟨2,-5,1,19⟩,⟨2,-5,2,20⟩,⟨2,-5,3,19⟩,⟨2,-5,4,20⟩,⟨2,-5,5,21⟩,⟨2,-5,6,20⟩,⟨2,-5,7,18⟩,⟨2,-5,8,18⟩,⟨2,-5,9,19⟩]⟩,
⟨2,0,-2,1,-2,[(-2,-1,3),(2,0,3)],-2,-1,3,2,2,0,3,2,8,8,1,1,19588824228415348636411211283319021046818348273030911754059063864624325887602811692784835326108797668025361855956751221761115657219666027160552899502471789452304852034829181990254044798522461228460665751598213278233309084626048078245688800261920594581670217949770353112520401221235081972573332525853633989484525978497522075123210544426959377435465273883622656843343757937207927570574042788147364752697972164885871660925395480980474967872412284102524922024572194323947362324287599782147390332259139500890007718258104652921060238443116778065125779493055144123236438317746640084172566615803084492201556299448304936022786227183984476628701095431385625997757380455550208679558668390709365097199195623742520150206300759920633084923381718219299260297695208901963923405769648847527940379507278279024332529109426342881345049599261620682521048072190920800018286064955916814388116662167766936618735960196136251749142831332084613588796244343220058605456770904192203405325521381257320838154705060625646151609348742047195406724989245166507317656384537077521378177828733542425788849274559253415823738215942963389758170880386075566334217478690483981220470236057108381906464368049990000178690807181764920520153027720395048679457538386161783488270492121449550873487784999822171509916792857633312173516583639040093024904940044516784030001320026,5642173088120254001174463013238401529574125231188895672199836376165341389909664552151264951381668139799917331340497779749931714905998185965793135608267009930665186819013954833293067139994972555100707053904232392582833320368458902722867809464750582592130140173143327863328479971020935674199120503269393320125061509095342165450836445397082,[⟨2,-8,0,32⟩,⟨2,-8,1,31⟩,⟨2,-8,2,30⟩,⟨2,-8,3,30⟩,⟨2,-8,4,31⟩,⟨2,-8,5,32⟩,⟨2,-8,6,32⟩,⟨2,-8,7,29⟩,⟨2,-8,8,29⟩,⟨2,-8,9,29⟩,⟨2,-7,0,28⟩,⟨2,-7,1,27⟩,⟨2,-7,2,26⟩,⟨2,-7,3,26⟩,⟨2,-7,4,27⟩,⟨2,-7,5,28⟩,⟨2,-7,6,28⟩,⟨2,-7,7,25⟩,⟨2,-7,8,25⟩,⟨2,-7,9,25⟩]⟩,
⟨0,0,0,0,0,[(-2,-2,1),(2,1,1),(2,2,-2),(-2,-1,-1)],0,0,0,0,0,0,0,0,0,0,0,0,970366913550443925966262161305385548619207921106791884319777246817265568955816803197721906502386449317118055817762755484148173824922846530160268237561405504384579675,604984868499899034284585781565353661677659,[⟨2,-3,0,14⟩,⟨2,-3,1,13⟩,⟨2,-3,2,14⟩,⟨2,-3,3,13⟩,⟨2,-3,4,14⟩,⟨2,-3,5,15⟩,⟨2,-3,6,14⟩,⟨2,-3,7,12⟩,⟨2,-3,8,12⟩,⟨2,-3,9,13⟩]⟩,
⟨1,1,-2,0,0,[(-2,-2,3),(2,1,1),(-2,-1,-1)],-2,-2,3,2,0,0,0,0,8,0,0,0,3583201723830263166025118941676062681888667538748392760418781861826715018504648208493767499895557839723264110223338708997067074293191114789739507507808289738876746489807955044524245351886410108175240586006688235401833199840560194311040286470600353520042308002279962566941097477941147770803811367826746723097164947677582821272248412,770047713046119604784891252254413668775011913090806866420498025687076292398692106332,[⟨3,-5,0,22⟩,⟨3,-5,1,21⟩,⟨3,-5,2,22⟩,⟨3,-5,3,21⟩,⟨3,-5,4,22⟩,⟨3,-5,5,23⟩,⟨3,-5,6,22⟩,⟨3,-5,7,20⟩,⟨3,-5,8,20⟩,⟨3,-5,9,21⟩]⟩,
⟨1,2,-2,0,0,[(2,1,2),(-2,-2,1),(2,2,-2)],2,1,2,2,0,0,0,0,10,0,0,0,106444310255235713400123143310998019012171702311380882280264736545590327217390996625772941032756379559469817960071755343667847745472160393841661840781281095766202746588174931766171190927096837371915103118340142588492116467446251043612515076621080241945849038528918955442582574694222726305683062762511911372381414917066005877597883220823414470556127227128220633543317358067201240802550070159848975134630541127353287965768300825809099361419805618059222125936492890557867593638648345594782758320184441257440381251776535598054810887968488962057482149443701350750727348294367779371405105147541392134387700319834617461844296171650723793194001980521122954665078647089245,1638309271502388635399673868563006646006007594572357265175358683720871992685356307533238059917772732835878089769360749461057850243153873228110816597255229049423040823389,[⟨3,-4,0,19⟩,⟨3,-4,1,18⟩,⟨3,-4,2,19⟩,⟨3,-4,3,18⟩,⟨3,-4,4,19⟩,⟨3,-4,5,20⟩,⟨3,-4,6,19⟩,⟨3,-4,7,17⟩,⟨3,-4,8,17⟩,⟨3,-4,9,18⟩,⟨4,-5,0,24⟩,⟨4,-5,1,23⟩,⟨4,-5,2,24⟩,⟨4,-5,3,23⟩,⟨4,-5,4,24⟩,⟨4,-5,5,25⟩,⟨4,-5,6,24⟩,⟨4,-5,7,22⟩,⟨4,-5,8,22⟩,⟨4,-5,9,23⟩]⟩,
⟨2,1,-2,2,-2,[(-2,-2,3),(2,1,2)],-2,-2,3,2,2,1,2,2,8,10,5,4,19655339760600120823617991038663552616307668525491989432815714244357339059921581485582248910972402784083303627752098937131638151547044274638406096696873534807986936466838527985754083450609137903009744297853740519761698070966915795465031935426768638278040789584947681220838798927287700258067236883667265793818867945311896111538914979144994505721738362065015675518878378181430257006765963985048535940123921394309739080719817715370410852236055873553980514306453633766798078845504486126472033225243432992414623467155936053363623396860423444314356581608683161391697090951237874144274635430677065148424588723290566372917740053200797525757561287944721632785882585708876040301898902031180953029940619561439851190714299509766975779514316560124254354438109564154538712174778479362507203880804368130852168918605825661676171354604338783113802743112956429413441050620891232642405088217220162727561925637404493786892297452473680568725651794661613263894777036183298292909253144169253356494733639340377762526849140989027552403000737174439773854849758741705688982357531247338680001601436040326266532037338417748326382963913068851192470150331714933936969430108441273360080546263613869767888134760431767277089285926499275544110731643890134730704736250609136780079382647686580303785564997498845137430360768834185441017739232153938130971293577310,5645650544601720127808881246898520546900966315639949327752536379244641912015622855028920821423185237825820049483903947519682472347889253774291104092615087467784813398146383120596937499598505187192882119984428948827972647748791018721552730808799577114797926790683701611335447261302402458823666166796821783416266883920355341792343385145438,[⟨4,-6,0,27⟩,⟨4,-6,1,26⟩,⟨4,-6,2,27⟩,⟨4,-6,3,26⟩,⟨4,-6,4,27⟩,⟨4,-6,5,28⟩,⟨4,-6,6,27⟩,⟨4,-6,7,25⟩,⟨4,-6,8,25⟩,⟨4,-6,9,26⟩,⟨5,-7,0,32⟩,⟨5,-7,1,31⟩,⟨5,-7,2,32⟩,⟨5,-7,3,31⟩,⟨5,-7,4,32⟩,⟨5,-7,5,33⟩,⟨5,-7,6,32⟩,⟨5,-7,7,30⟩,⟨5,-7,8,30⟩,⟨5,-7,9,31⟩]⟩,
⟨2,2,-2,1,0,[(0,-1,1),(2,2,1)],0,-1,1,2,2,2,1,2,10,3,3,10,19671968643646313870881004944889700380586288346422573187763021185813583320246916758194277757630555868959358847727954083886982202258168530062244494016295334039457369186556499912133452096066829990623307855021564936592385695546685327800816790838563984535887284647048741110093127351674699896193615879928194728025904794176936037879557351687135038148476305614700332415364273048991253323551568502296848489855618955977746294596960917722599742784571791543876583339631849117967391508054334501947771369403586196793524653106426463081493406913801863385440440031474789920173109866195208641054114401230680366043715972171953268977284445734946299715198148419965158381869782994201398085541678838243582359067610671692055055268284207940677446387564088925681285781349163575428908417835557140314927549484767433281351527361966766696066654232296551217184746825607270006482495513825646135213468589891892240963081557642042465441233425624831737173520858513510846831322551845851204833537009171721731658413878745921387180460406946356231556007378917574414676553945738400326879412402651036800321284462375503025132763029161092433360814144555151434251597266437268409638705132931871778165818374436017382475977094429677259322586517027761216658096294349663170131480538139138285133602267760485314158223742357754454040988209076860295245273429945711785897430808671,5646519961780623148117571774465726989041912577614539556090272556011405214794526216764100303720443788213098241221138616761934477537889187165790533559153402039031515934408070237797314142162479323392741145095086086999886488565718489033766540461923047787004706684509302465589978602963187176511734373109274362266502270036031485361026136932679,[⟨2,-1,0,8⟩,⟨2,-1,1,8⟩,⟨2,-1,2,10⟩,⟨2,-1,3,9⟩,⟨2,-1,4,9⟩,⟨2,-1,5,10⟩,⟨2,-1,6,9⟩,⟨2,-1,7,7⟩,⟨2,-1,8,8⟩,⟨2,-1,9,9⟩,⟨3,-2,0,13⟩,⟨3,-2,1,13⟩,⟨3,-2,2,15⟩,⟨3,-2,3,14⟩,⟨3,-2,4,14⟩,⟨3,-2,5,15⟩,⟨3,-2,6,14⟩,⟨3,-2,7,12⟩,⟨3,-2,8,13⟩,⟨3,-2,9,14⟩]⟩,
⟨2,1,0,1,1,[(1,-1,1),(0,1,1)],1,-1,1,1,0,1,1,1,3,6,2,1,49031086582590906100545530529286623152242781769047158642903533231277652164145767825548579021219999084996143372004973287142454588411914034855729587899364318127611110158967186272096658084535771117789473730267421143576085708266519000642792810057694886372395224696039877191534938362847111507954975271454639744666748876847079756186147900381385371783417646568822818357358838829732224470497246873373708384254435515299020542896732869962916986466795042184052558096997932222785005263456619222041522941454023051410246882878367778505035589700946627361262801321316258678239068545080020103151250921924006147103329326275362578460759649879173559100117891323482099054223661662304,1466922585684158898688858210470311686977440740365615139810512487698444784439424483139610696458050123093215370523972576574689168843298674109804915424318170938193634394442,[⟨2,1,0,9⟩,⟨2,1,1,10⟩,⟨2,1,2,13⟩,⟨2,1,3,12⟩,⟨2,1,4,11⟩,⟨2,1,5,11⟩,⟨2,1,6,10⟩,⟨2,1,7,11⟩,⟨2,1,8,12⟩,⟨2,1,9,13⟩]⟩,
⟨2,1,1,0,2,[(2,0,1),(-1,1,1)],2,0,1,2,-1,1,1,2,6,8,4,3,19705226409738095009243318287047267293748738192026775956530905200046561131536217318828118305379030889897711318427720250817853362436018451474366290397663259912005765658511323341998268238182785523094189424351859125180317991921759631740841904646645309514556853813472291641097181803771008754367646118154048286461850238851327679364962079396969487644154018509512243068256326641708204202375023796510684497532866290908442900750804272583287947608100980127065212166540771449850287394905286314048348318104923077917212575867627163281174618304977242187777796813704859576766102547173818458943633462238818974081182504014874948533760299921271425746312713454187423960963326825259989897907782381044124127099258362507308394378766916413355026661133392979763664848204356216504454263620098874035117793440337957513438228667090397127190044390949890331400055360026377875517136869123751826972225380969330239311613199137940672501147840052024687456715089257063215813045797609145789025542683843433887211692076788478241906895757481699509093351049739330928163190587597262830021547205651889769047286994305110710425246775888738611461274983582184365173683604963594787874580667275542319276750691789816298367691473852160210504998797051887205270181347541527464331264229938069221190024532641480635910762920973783716856616794784026982847790841679242810447725004897,6093373119649020370450535512667210527113679088160532705957843252464968115369912314938584351987246818474484256526992557586379551593094809562718200347015031366838203323745164156033474882128145547098959186484172878093006976841627778930146091856188587870509591923121163081340402028364658451894303235491151894758076112734817263094502771934155,[⟨1,2,0,10⟩,⟨1,2,1,11⟩,⟨1,2,2,14⟩,⟨1,2,3,13⟩,⟨1,2,4,12⟩,⟨1,2,5,11⟩,⟨1,2,6,11⟩,⟨1,2,7,13⟩,⟨1,2,8,14⟩,⟨1,2,9,14⟩,⟨1,3,0,14⟩,⟨1,3,1,15⟩,⟨1,3,2,18⟩,⟨1,3,3,17⟩,⟨1,3,4,16⟩,⟨1,3,5,15⟩,⟨1,3,6,15⟩,⟨1,3,7,17⟩,⟨1,3,8,18⟩,⟨1,3,9,18⟩]⟩,
⟨0,0,0,0,0,[(2,1,1),(-2,0,1),(-2,-1,-1),(2,0,-2)],0,0,0,0,0,0,0,0,0,0,0,0,982967124374523557761187891066152334765223958934063597973334603539796432834479078171484658666759432287912335657169449711117305467349759864371675026497137432244990050,536477593908613564307585735455073003667917,[⟨-1,3,0,12⟩,⟨-1,3,1,13⟩,⟨-1,3,2,14⟩,⟨-1,3,3,14⟩,⟨-1,3,4,13⟩,⟨-1,3,5,12⟩,⟨-1,3,6,12⟩,⟨-1,3,7,15⟩,⟨-1,3,8,15⟩,⟨-1,3,9,15⟩]⟩,
⟨1,0,2,0,0,[(2,1,2),(-2,0,1),(2,0,-2)],2,1,2,2,0,0,0,0,8,0,0,0,106985094255445242402619758268835482167186835981887338436560906766862115674066273457362018157048062122473832307749900884925449404459402733360495684343243317382016476897225867359697522986212350171566148684841848086676407149647887783081576392823315569133958469175496634518546805245131159689693600161515208383092601300775363416945889681061475788216957881585796658607865593352425696615804802678450634633489833834887570703847692046800121523277940011598520857137717340521891045256882737000803454795953141313309784645333404198509935034599548474934355194978382626514894262235103817419890442214365375748993758217199435088342833901017601832634876069229278492853379757447267,1600300124357076374571507613197203498020772536425432956645311954333932841039972268311547021767365408860149513636325233209131069331684952108426926108749511142881478885858,[⟨-1,4,0,16⟩,⟨-1,4,1,17⟩,⟨-1,4,2,18⟩,⟨-1,4,3,18⟩,⟨-1,4,4,17⟩,⟨-1,4,5,16⟩,⟨-1,4,6,16⟩,⟨-1,4,7,19⟩,⟨-1,4,8,19⟩,⟨-1,4,9,19⟩,⟨-1,5,0,20⟩,⟨-1,5,1,21⟩,⟨-1,5,2,22⟩,⟨-1,5,3,22⟩,⟨-1,5,4,21⟩,⟨-1,5,5,20⟩,⟨-1,5,6,20⟩,⟨-1,5,7,23⟩,⟨-1,5,8,23⟩,⟨-1,5,9,23⟩]⟩,
⟨1,-1,2,0,0,[(-2,0,3),(2,1,1),(-2,-1,-1)],-2,0,3,2,0,0,0,0,8,0,0,0,3636286178683186624697117319534217565143355073488888386523286100360502342438398213846090574459463611105713888686488656817600160772630277941550372951748796823268397469242821126043137430707963498538966474669408958987254182676600811646673774262728344424534165266184292068899895652472515369618291479697120437198128364830300820549607524,747992147824066404949533086699100872102280593484649055481091970503152902420273791438,[⟨-2,5,0,20⟩,⟨-2,5,1,21⟩,⟨-2,5,2,22⟩,⟨-2,5,3,22⟩,⟨-2,5,4,21⟩,⟨-2,5,5,20⟩,⟨-2,5,6,20⟩,⟨-2,5,7,23⟩,⟨-2,5,8,23⟩,⟨-2,5,9,23⟩]⟩,
⟨2,0,2,-1,2,[(2,1,2),(-2,0,3)],2,1,2,2,-2,0,3,2,8,8,1,1,19771741941923472151690723851235842125968877618913184503139184456198423012813131943355995880138768283131840257953711700818101301190464180617139303553512179496655371688784677369333889682217832585081974434790964228668303879052307635216765777194042498555651641046518311445659878931927600628128147841609400953281978306466762923612178303373153945053821819153839307536338037861340002621612818376858399057597913369730665302894872357558445187035032281800962958938436435607162397606203665724375163959018912386519407790650276085645737352227384420398677117741549975441193055204107421922668296442249549442483021012175193493331043982689881746905632536572294106283459195006566817883057059246989449220885121645927034272625577345428100414448045698325705424598764959320140242057508085913888240602026778314548902757675163431910181009741934404705430425175418738163980051804022531716050566491722752806315373030265929494979440814698960095732633637390530090961467099000497118676382325848339855738952125599879475006939664992809249848607980474887344596127763620595566341724077300653335662785301325611518405064282613500815329549969318140174668249701673444337296547410754894778649236018878178046279265026077783139993738655255689596674899069851987253790022834471142345400779437370795112383446215629810319012714685564723620888415961477622758389823252581,6041211272427028471706412458336560920173698792999454822328606493304900411305701304227676701646762918046056886844067755083800367650972166447754803929037281115238758112578870077599784818559374940900280329931349982280805751929833999258047962284178054580777373217941804743450018416395996066862057286357043940167274839598792341815520447250916,[⟨-2,6,0,24⟩,⟨-2,6,1,25⟩,⟨-2,6,2,26⟩,⟨-2,6,3,26⟩,⟨-2,6,4,25⟩,⟨-2,6,5,24⟩,⟨-2,6,6,24⟩,⟨-2,6,7,27⟩,⟨-2,6,8,27⟩,⟨-2,6,9,27⟩,⟨-2,7,0,28⟩,⟨-2,7,1,29⟩,⟨-2,7,2,30⟩,⟨-2,7,3,30⟩,⟨-2,7,4,29⟩,⟨-2,7,5,28⟩,⟨-2,7,6,28⟩,⟨-2,7,7,31⟩,⟨-2,7,8,31⟩,⟨-2,7,9,31⟩]⟩,
⟨0,0,0,0,0,[(2,2,1),(-2,-1,1),(-2,-2,-2),(2,1,-1)],0,0,0,0,0,0,0,0,0,0,0,0,990184708706795068018761892288014910145354484110328983542881901058551163112710932958693886145595428637278349216555133486153455919495346659231097280669053993642524774,536817897240610338479449660084781761266086,[⟨-2,3,0,14⟩,⟨-2,3,1,14⟩,⟨-2,3,2,14⟩,⟨-2,3,3,14⟩,⟨-2,3,4,13⟩,⟨-2,3,5,12⟩,⟨-2,3,6,13⟩,⟨-2,3,7,16⟩,⟨-2,3,8,15⟩,⟨-2,3,9,15⟩]⟩,
⟨1,-1,2,0,0,[(2,2,3),(-2,-1,1),(2,1,-1)],2,2,3,2,0,0,0,0,8,0,0,0,3656191831014550399884673035700700248945762118541398684650413625036503795353301043253056525035838166670209837936039135811792951573727124451770171651841218415400778574359701367274123938278189768856510763226017934471010559585296075386006832334552032800663800183431042724871165499113549316322538583268867872072508506497277813709813863,748347882834545388480375849463184516241890360337115337001047182540099967216500982183,[⟨-3,5,0,22⟩,⟨-3,5,1,22⟩,⟨-3,5,2,22⟩,⟨-3,5,3,22⟩,⟨-3,5,4,21⟩,⟨-3,5,5,20⟩,⟨-3,5,6,21⟩,⟨-3,5,7,24⟩,⟨-3,5,8,23⟩,⟨-3,5,9,23⟩]⟩,
⟨1,-2,2,0,0,[(-2,-1,2),(2,2,1),(-2,-2,-2)],-2,-1,2,2,0,0,0,0,10,0,0,0,107435761886353249893210365318973058698346282525748961319808656007010127313553497843613621047767848339667767377086860243226094576646002302238551107187879064799368964952671473310648757265278490928312394529706059511329932802879321207753798724679291415204470958736018026333327405987280285748205922927566430760596666735555220397372006144393769956629167794147075498207826116093849519951881807291168296616426032314769990598342153106614696058599298014612691736155738291881346773705860140991040012660666340189146279442941269064681680703895691631733925439409629381720637620168154839707657650265620242751568723626252457153200676961657609372079149490929503319634538041393256,1601451916588298230878777772071317444339857013530426628114101849187279548589855865470528353637114272962857159806498949251202146671404519172905775516393074510974893556136,[⟨-4,5,0,24⟩,⟨-4,5,1,24⟩,⟨-4,5,2,23⟩,⟨-4,5,3,24⟩,⟨-4,5,4,23⟩,⟨-4,5,5,22⟩,⟨-4,5,6,23⟩,⟨-4,5,7,26⟩,⟨-4,5,8,25⟩,⟨-4,5,9,24⟩,⟨-3,4,0,19⟩,⟨-3,4,1,19⟩,⟨-3,4,2,18⟩,⟨-3,4,3,19⟩,⟨-3,4,4,18⟩,⟨-3,4,5,17⟩,⟨-3,4,6,18⟩,⟨-3,4,7,21⟩,⟨-3,4,8,20⟩,⟨-3,4,9,19⟩]⟩,
⟨2,-1,2,-2,2,[(2,2,3),(-2,-1,2)],2,2,3,2,-2,-1,2,2,8,10,5,4,19838257474108244338747636988587383726749810127725793664587028961409684285867902608461828922954993034734874442494729744231170846697869506460303442709549397237663135269155438062833364638212838628014966028267238192883833320173909154866630953205205620432972339925224781962044047691482784339836346820450144768096984603571456070601371357683770980902271227088751183729249208811863340144019022179033827451328912814798659793302249304580696125695167386884182383146600398504001404742217449233851159711821653918223576248808887763648486718120761346036966484197332836873567896291179933874682679594073052957045109071330496289654849775633396594232969595691985360342324422662796840706364683804867740188184376305764601006589047920668336675376992132799287471345227115948155488268112322505448101321955985050301287703946190192482843259883587376588465837548462335257965435519703680892783490539118934273406185982208144326841562297824480046862253967081142960424034211200810183948831859013412130327677407314555692760248804704615552926136551123043418709363734115931916532287276020838233381491975168314892099657724796819663157520683675202398982076445232974124861558023065608561981409658086725358683636776122887286705603663217205262312108734787132210987488055130981481452712441062742508006115745614550251638637820703830609829927864475972100596707838057,6044688728908494598340830691996679937507079847001160932508571971671216900169350494481425353879014734215205264456715695340839683659488272963072671877858557095866087266507676073068505684783036579132411903652560773079729440811474442496491061667103093361761217452047224178320732955776175770488734503957114232475683242708715743386015344771497,[⟨-5,7,0,32⟩,⟨-5,7,1,32⟩,⟨-5,7,2,31⟩,⟨-5,7,3,32⟩,⟨-5,7,4,31⟩,⟨-5,7,5,30⟩,⟨-5,7,6,31⟩,⟨-5,7,7,34⟩,⟨-5,7,8,33⟩,⟨-5,7,9,32⟩,⟨-4,6,0,27⟩,⟨-4,6,1,27⟩,⟨-4,6,2,26⟩,⟨-4,6,3,27⟩,⟨-4,6,4,26⟩,⟨-4,6,5,25⟩,⟨-4,6,6,26⟩,⟨-4,6,7,29⟩,⟨-4,6,8,28⟩,⟨-4,6,9,27⟩]⟩,
⟨0,0,0,0,0,[(0,1,1),(-2,-2,1),(0,-1,-1),(2,2,-2)],0,0,0,0,0,0,0,0,0,0,0,0,997928640244360895063991344035981867486568565592661917978260861522878459429917666338629625667725344640564877557637600964730949123142756669428090789919652883456548970,537158200182768246622098968268807753859498,[⟨-2,1,0,8⟩,⟨-2,1,1,8⟩,⟨-2,1,2,7⟩,⟨-2,1,3,8⟩,⟨-2,1,4,7⟩,⟨-2,1,5,6⟩,⟨-2,1,6,7⟩,⟨-2,1,7,10⟩,⟨-2,1,8,9⟩,⟨-2,1,9,8⟩]⟩,
⟨1,-2,2,0,0,[(0,1,2),(-2,-2,1),(2,2,-2)],0,1,2,2,0,0,0,0,10,0,0,0,107706139560403066569844451661353289507372106568984394793227131765840456887383326163453347478816229870610991130553603030609846224174747230907362134266724860526898288103737826781866314826953445403815720842310984936453393555342575181944854586441881559846549072534123236916219206083612068800255551112187671733667478947246463045470764408232101272333100654413881249808366299585411126996490114958600956461696678484978298561313919053179173977411544570159987350564916660683690211686167784972333718236965433627587037747201618235257783023140350116199292778128039213963315833458386673175405769336712621514219780274871731877838807246458915072952298843619646041176209778497643,1602142991927031348069644820325084686014220935083612985205620685238405131003098589697104912888640268769260504284990068815468093567793294535756757063632630444822023029163,[⟨-4,3,0,18⟩,⟨-4,3,1,18⟩,⟨-4,3,2,17⟩,⟨-4,3,3,18⟩,⟨-4,3,4,17⟩,⟨-4,3,5,16⟩,⟨-4,3,6,17⟩,⟨-4,3,7,20⟩,⟨-4,3,8,19⟩,⟨-4,3,9,18⟩,⟨-3,2,0,13⟩,⟨-3,2,1,13⟩,⟨-3,2,2,12⟩,⟨-3,2,3,13⟩,⟨-3,2,4,12⟩,⟨-3,2,5,11⟩,⟨-3,2,6,12⟩,⟨-3,2,7,15⟩,⟨-3,2,8,14⟩,⟨-3,2,9,13⟩]⟩,
⟨1,-1,0,0,0,[(-2,-2,3),(0,1,1),(0,-1,-1)],-2,-2,3,2,0,0,0,0,3,0,0,0,3689369621031711300636947823235583571836843381210335506823171296160544289170783102058633999158674434443533518590511738514582118868139264043830899396247874092633575031761956343078069100764292847536332273473753230321798477262361389655416946736689052272219215091077178462930003306980443698526645278956586744822324937649487459364593772,748940774518677028329811150899071634651020738373613203902165411360440618281056534956,[⟨-3,1,0,11⟩,⟨-3,1,1,11⟩,⟨-3,1,2,9⟩,⟨-3,1,3,10⟩,⟨-3,1,4,10⟩,⟨-3,1,5,9⟩,⟨-3,1,6,10⟩,⟨-3,1,7,12⟩,⟨-3,1,8,11⟩,⟨-3,1,9,10⟩]⟩,
⟨2,-2,2,-1,0,[(0,1,2),(-2,-2,3)],0,1,2,2,-2,-2,3,2,10,3,3,10,19904773006293016526104283361924905239326673192021101260648768830023819373906557492697992224561022072341205997155342871052686991816844874014914569452616648692251036485644410539894739527072721261272045491954286558508532244215864480838452920011752480282439058029151795302350181435421542159588421987238099600399748675919402826754624784595197020592114542691328931926587221676560692096723361195747839769778504774075333612329930860386474912848487462810582556181389454203719262414316078928277881109164970605063025743828395173939187730804806374976786243975096564313528723569205833911165138273840106403986500226175970722583846279963000787940208628396546137398925760944060274500033985684773821252805855176487750807559214332506051898055988395647370369083800117841145979233102505867166345056841882372787508470551031486763504693579741024634949075931294425295790008295414303018366437663100270977661983997850232744082540691996460527266017029400226618680266658923380691517161167823173037232613494617570709896582328131639633588940652934873757339037605050397857886756112358330765097761826824970579873829535842497869321499008767266182874940937454521362605719849725813935007196450107559166441729918358874037224049625729160400470478479380186599580247088012431843742760817315023159486331937705390976335413308369026451967289592321469274777717008493,6048166185389960724975248925656799019128371802561901867475846388874163563474660599974625160240433168108467453377218053633465512958812015078615317675528792533783748473075430655893881523752159076982884994310583470358503985830025100222832502237556926949482986596484926816715355784602650866369981664390862280471048660319879822834732217614765,[⟨-5,3,0,21⟩,⟨-5,3,1,21⟩,⟨-5,3,2,19⟩,⟨-5,3,3,20⟩,⟨-5,3,4,20⟩,⟨-5,3,5,19⟩,⟨-5,3,6,20⟩,⟨-5,3,7,22⟩,⟨-5,3,8,21⟩,⟨-5,3,9,20⟩,⟨-4,2,0,16⟩,⟨-4,2,1,16⟩,⟨-4,2,2,14⟩,⟨-4,2,3,15⟩,⟨-4,2,4,15⟩,⟨-4,2,5,14⟩,⟨-4,2,6,15⟩,⟨-4,2,7,17⟩,⟨-4,2,8,16⟩,⟨-4,2,9,15⟩]⟩,
⟨2,-1,0,-1,-1,[(-1,1,1),(0,-1,1)],-1,1,1,1,0,-1,1,1,3,6,2,1,50292916016701709806550336979246426675377508939526755222568055615466302824626017473964915502043188693514395603530558475411147348226672684808778266908956007608963937032355326032875458032299933224249068716080319189077896379463635283044282011700789272872929407242039964723432550163466647428678528491319874518222159692223590321530326076025639607880540555435988882842855794164788019501289759336843553683226105718198076907179939195203973093024864078537706894438321541534970934626693988959162687724130656045977464012164889759387122530161326904191559235116193965035494860634332761264787240525255085599245905421972858244758487017004843607619554080404401631662079108935790,1499633485026831432469687178638744081018431866218945220419365253858306343867839978254451951066925996722087363221864102344263339851650086877364864252526580388806098911342,[⟨-2,-1,0,9⟩,⟨-2,-1,1,8⟩,⟨-2,-1,2,5⟩,⟨-2,-1,3,6⟩,⟨-2,-1,4,7⟩,⟨-2,-1,5,7⟩,⟨-2,-1,6,8⟩,⟨-2,-1,7,7⟩,⟨-2,-1,8,6⟩,⟨-2,-1,9,5⟩]⟩]

noncomputable def cfg : GalCert.Cfg 10 := ⟨adjL, (0, 0, 0), 120, regsData, 0, 0⟩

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
def hr43 : PLift (cfg.regOk 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr44 : PLift (cfg.regOk 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr45 : PLift (cfg.regOk 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr46 : PLift (cfg.regOk 46 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hqAll : PLift ((List.range 47).all cfg.certRow = true) := ⟨by decide +kernel⟩

theorem hc : cfg.check = true := by
  have e : cfg.regs.length = 47 := by decide +kernel
  refine GalCert.Cfg.check_of_parts cfg hh (fun r hr => ?_) (fun r hr => ?_)
  · rw [e] at hr; interval_cases r
    exacts [hr0.down, hr1.down, hr2.down, hr3.down, hr4.down, hr5.down, hr6.down, hr7.down, hr8.down, hr9.down, hr10.down, hr11.down, hr12.down, hr13.down, hr14.down, hr15.down, hr16.down, hr17.down, hr18.down, hr19.down, hr20.down, hr21.down, hr22.down, hr23.down, hr24.down, hr25.down, hr26.down, hr27.down, hr28.down, hr29.down, hr30.down, hr31.down, hr32.down, hr33.down, hr34.down, hr35.down, hr36.down, hr37.down, hr38.down, hr39.down, hr40.down, hr41.down, hr42.down, hr43.down, hr44.down, hr45.down, hr46.down]
  · rw [e] at hr; exact GalCert.Cfg.all_range hqAll.down hr

set_option maxHeartbeats 0 in
theorem hV : cfg.vbound 96 = true := by decide +kernel

def aZ : ℕ → ℤ
  | 0 => 1
  | n + 1 => ((GalCert.ball adjL (0, 0, 0) (n + 1)).card : ℤ) - (GalCert.ball adjL (0, 0, 0) n).card

theorem ha (n : ℕ) (hn : 1 ≤ n) : aZ n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact GalCert.Cfg.card_step hc k

set_option maxRecDepth 100000 in
def Avals : List ℕ := [1,4,8,12,17,23,26,29,36,39,43,50,52,57,61,63,73,77,75,83,91,91,95,102,105,111,114,115,127,130,125,137,146,142,147,156,159,164,165,166,182,185,175,190,201,193,200,209,211,218,217,219,237,237,225,243,257,245,251,263,264,272,269,269,292,291,276,297,311,296,303,317,317,325,321,321,348,344,325,350,366,349,355,370,370,378,374,372,402,398,375,405,421,399,407,423,424,432,425,424,457,452,425,457,476,451,460,477,476,485,477,476,512,505,475,511,532,502,511,530,529,540,529,527,567,558,526,564,586,554,563,585,582,592,581,578,623,612,575,618,641,606,615,637,635,646,634,630,677,665,625,672,696,657,667,691,689,699,685,681,732,720,675,725,751,708,720,744,741,753,737,734,787,772,725,778,807,760,771,798,794,807,789,784,842,826,776,832,861,811,823,852,847,860,841,836,898,879,825,885,916,864,875,905,900,913,894,887,952,933,875,940,971,914,927,958,954,967,945,939,1007,987,925,992,1026,966,980,1012,1006,1020,997,991,1062,1040,975,1046,1082,1017,1031,1065,1059,1075,1049,1042,1117,1093,1026,1099,1136,1069,1083,1120,1112,1127,1101,1093,1173,1147,1075,1153,1191,1121,1135,1172,1165,1181,1154,1145,1227,1200,1125,1207,1246,1172,1187,1226,1219,1234,1205,1196,1282,1255,1175,1260,1301,1223,1240,1279,1271,1288,1257,1249,1337,1307,1225,1313,1357,1275,1291,1333,1324,1342,1309,1299,1392,1361,1276,1367,1411,1326,1343,1387,1377,1395,1361,1351,1448,1414,1325,1420,1466,1379,1395,1440,1430,1448,1414,1402,1502,1468,1375,1475,1521,1429,1447,1493,1484,1502,1465,1454,1557,1522,1425,1527,1576,1481,1500,1547,1536,1555,1517,1506,1612,1575,1475,1581,1632,1532,1551,1600]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA0 : (List.range' 0 4).map cfg.Af = [1,4,8,12] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA1 : (List.range' 4 4).map cfg.Af = [17,23,26,29] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA2 : (List.range' 8 4).map cfg.Af = [36,39,43,50] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA3 : (List.range' 12 4).map cfg.Af = [52,57,61,63] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA4 : (List.range' 16 4).map cfg.Af = [73,77,75,83] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA5 : (List.range' 20 4).map cfg.Af = [91,91,95,102] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA6 : (List.range' 24 4).map cfg.Af = [105,111,114,115] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA7 : (List.range' 28 4).map cfg.Af = [127,130,125,137] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA8 : (List.range' 32 4).map cfg.Af = [146,142,147,156] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA9 : (List.range' 36 4).map cfg.Af = [159,164,165,166] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA10 : (List.range' 40 4).map cfg.Af = [182,185,175,190] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA11 : (List.range' 44 4).map cfg.Af = [201,193,200,209] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA12 : (List.range' 48 4).map cfg.Af = [211,218,217,219] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA13 : (List.range' 52 4).map cfg.Af = [237,237,225,243] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA14 : (List.range' 56 4).map cfg.Af = [257,245,251,263] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA15 : (List.range' 60 4).map cfg.Af = [264,272,269,269] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA16 : (List.range' 64 4).map cfg.Af = [292,291,276,297] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA17 : (List.range' 68 4).map cfg.Af = [311,296,303,317] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA18 : (List.range' 72 4).map cfg.Af = [317,325,321,321] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA19 : (List.range' 76 4).map cfg.Af = [348,344,325,350] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA20 : (List.range' 80 4).map cfg.Af = [366,349,355,370] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA21 : (List.range' 84 4).map cfg.Af = [370,378,374,372] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA22 : (List.range' 88 4).map cfg.Af = [402,398,375,405] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA23 : (List.range' 92 4).map cfg.Af = [421,399,407,423] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA24 : (List.range' 96 4).map cfg.Af = [424,432,425,424] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA25 : (List.range' 100 4).map cfg.Af = [457,452,425,457] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA26 : (List.range' 104 4).map cfg.Af = [476,451,460,477] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA27 : (List.range' 108 4).map cfg.Af = [476,485,477,476] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA28 : (List.range' 112 4).map cfg.Af = [512,505,475,511] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA29 : (List.range' 116 4).map cfg.Af = [532,502,511,530] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA30 : (List.range' 120 4).map cfg.Af = [529,540,529,527] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA31 : (List.range' 124 4).map cfg.Af = [567,558,526,564] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA32 : (List.range' 128 4).map cfg.Af = [586,554,563,585] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA33 : (List.range' 132 4).map cfg.Af = [582,592,581,578] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA34 : (List.range' 136 4).map cfg.Af = [623,612,575,618] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA35 : (List.range' 140 4).map cfg.Af = [641,606,615,637] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA36 : (List.range' 144 4).map cfg.Af = [635,646,634,630] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA37 : (List.range' 148 4).map cfg.Af = [677,665,625,672] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA38 : (List.range' 152 4).map cfg.Af = [696,657,667,691] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA39 : (List.range' 156 4).map cfg.Af = [689,699,685,681] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA40 : (List.range' 160 4).map cfg.Af = [732,720,675,725] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA41 : (List.range' 164 4).map cfg.Af = [751,708,720,744] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA42 : (List.range' 168 4).map cfg.Af = [741,753,737,734] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA43 : (List.range' 172 4).map cfg.Af = [787,772,725,778] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA44 : (List.range' 176 4).map cfg.Af = [807,760,771,798] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA45 : (List.range' 180 4).map cfg.Af = [794,807,789,784] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA46 : (List.range' 184 4).map cfg.Af = [842,826,776,832] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA47 : (List.range' 188 4).map cfg.Af = [861,811,823,852] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA48 : (List.range' 192 4).map cfg.Af = [847,860,841,836] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA49 : (List.range' 196 4).map cfg.Af = [898,879,825,885] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA50 : (List.range' 200 4).map cfg.Af = [916,864,875,905] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA51 : (List.range' 204 4).map cfg.Af = [900,913,894,887] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA52 : (List.range' 208 4).map cfg.Af = [952,933,875,940] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA53 : (List.range' 212 4).map cfg.Af = [971,914,927,958] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA54 : (List.range' 216 4).map cfg.Af = [954,967,945,939] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA55 : (List.range' 220 4).map cfg.Af = [1007,987,925,992] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA56 : (List.range' 224 4).map cfg.Af = [1026,966,980,1012] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA57 : (List.range' 228 4).map cfg.Af = [1006,1020,997,991] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA58 : (List.range' 232 4).map cfg.Af = [1062,1040,975,1046] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA59 : (List.range' 236 4).map cfg.Af = [1082,1017,1031,1065] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA60 : (List.range' 240 4).map cfg.Af = [1059,1075,1049,1042] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA61 : (List.range' 244 4).map cfg.Af = [1117,1093,1026,1099] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA62 : (List.range' 248 4).map cfg.Af = [1136,1069,1083,1120] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA63 : (List.range' 252 4).map cfg.Af = [1112,1127,1101,1093] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA64 : (List.range' 256 4).map cfg.Af = [1173,1147,1075,1153] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA65 : (List.range' 260 4).map cfg.Af = [1191,1121,1135,1172] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA66 : (List.range' 264 4).map cfg.Af = [1165,1181,1154,1145] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA67 : (List.range' 268 4).map cfg.Af = [1227,1200,1125,1207] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA68 : (List.range' 272 4).map cfg.Af = [1246,1172,1187,1226] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA69 : (List.range' 276 4).map cfg.Af = [1219,1234,1205,1196] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA70 : (List.range' 280 4).map cfg.Af = [1282,1255,1175,1260] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA71 : (List.range' 284 4).map cfg.Af = [1301,1223,1240,1279] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA72 : (List.range' 288 4).map cfg.Af = [1271,1288,1257,1249] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA73 : (List.range' 292 4).map cfg.Af = [1337,1307,1225,1313] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA74 : (List.range' 296 4).map cfg.Af = [1357,1275,1291,1333] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA75 : (List.range' 300 4).map cfg.Af = [1324,1342,1309,1299] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA76 : (List.range' 304 4).map cfg.Af = [1392,1361,1276,1367] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA77 : (List.range' 308 4).map cfg.Af = [1411,1326,1343,1387] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA78 : (List.range' 312 4).map cfg.Af = [1377,1395,1361,1351] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA79 : (List.range' 316 4).map cfg.Af = [1448,1414,1325,1420] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA80 : (List.range' 320 4).map cfg.Af = [1466,1379,1395,1440] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA81 : (List.range' 324 4).map cfg.Af = [1430,1448,1414,1402] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA82 : (List.range' 328 4).map cfg.Af = [1502,1468,1375,1475] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA83 : (List.range' 332 4).map cfg.Af = [1521,1429,1447,1493] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA84 : (List.range' 336 4).map cfg.Af = [1484,1502,1465,1454] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA85 : (List.range' 340 4).map cfg.Af = [1557,1522,1425,1527] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA86 : (List.range' 344 4).map cfg.Af = [1576,1481,1500,1547] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA87 : (List.range' 348 4).map cfg.Af = [1536,1555,1517,1506] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA88 : (List.range' 352 4).map cfg.Af = [1612,1575,1475,1581] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA89 : (List.range' 356 4).map cfg.Af = [1632,1532,1551,1600] := by decide +kernel

set_option maxRecDepth 100000 in
theorem hAv : (List.range 360).map cfg.Af = Avals := by
  rw [List.range_eq_range']
  exact GalCert.Cfg.rmap_app cfg.Af 0 4 356 hA0 (GalCert.Cfg.rmap_app cfg.Af 4 4 352 hA1 (GalCert.Cfg.rmap_app cfg.Af 8 4 348 hA2 (GalCert.Cfg.rmap_app cfg.Af 12 4 344 hA3 (GalCert.Cfg.rmap_app cfg.Af 16 4 340 hA4 (GalCert.Cfg.rmap_app cfg.Af 20 4 336 hA5 (GalCert.Cfg.rmap_app cfg.Af 24 4 332 hA6 (GalCert.Cfg.rmap_app cfg.Af 28 4 328 hA7 (GalCert.Cfg.rmap_app cfg.Af 32 4 324 hA8 (GalCert.Cfg.rmap_app cfg.Af 36 4 320 hA9 (GalCert.Cfg.rmap_app cfg.Af 40 4 316 hA10 (GalCert.Cfg.rmap_app cfg.Af 44 4 312 hA11 (GalCert.Cfg.rmap_app cfg.Af 48 4 308 hA12 (GalCert.Cfg.rmap_app cfg.Af 52 4 304 hA13 (GalCert.Cfg.rmap_app cfg.Af 56 4 300 hA14 (GalCert.Cfg.rmap_app cfg.Af 60 4 296 hA15 (GalCert.Cfg.rmap_app cfg.Af 64 4 292 hA16 (GalCert.Cfg.rmap_app cfg.Af 68 4 288 hA17 (GalCert.Cfg.rmap_app cfg.Af 72 4 284 hA18 (GalCert.Cfg.rmap_app cfg.Af 76 4 280 hA19 (GalCert.Cfg.rmap_app cfg.Af 80 4 276 hA20 (GalCert.Cfg.rmap_app cfg.Af 84 4 272 hA21 (GalCert.Cfg.rmap_app cfg.Af 88 4 268 hA22 (GalCert.Cfg.rmap_app cfg.Af 92 4 264 hA23 (GalCert.Cfg.rmap_app cfg.Af 96 4 260 hA24 (GalCert.Cfg.rmap_app cfg.Af 100 4 256 hA25 (GalCert.Cfg.rmap_app cfg.Af 104 4 252 hA26 (GalCert.Cfg.rmap_app cfg.Af 108 4 248 hA27 (GalCert.Cfg.rmap_app cfg.Af 112 4 244 hA28 (GalCert.Cfg.rmap_app cfg.Af 116 4 240 hA29 (GalCert.Cfg.rmap_app cfg.Af 120 4 236 hA30 (GalCert.Cfg.rmap_app cfg.Af 124 4 232 hA31 (GalCert.Cfg.rmap_app cfg.Af 128 4 228 hA32 (GalCert.Cfg.rmap_app cfg.Af 132 4 224 hA33 (GalCert.Cfg.rmap_app cfg.Af 136 4 220 hA34 (GalCert.Cfg.rmap_app cfg.Af 140 4 216 hA35 (GalCert.Cfg.rmap_app cfg.Af 144 4 212 hA36 (GalCert.Cfg.rmap_app cfg.Af 148 4 208 hA37 (GalCert.Cfg.rmap_app cfg.Af 152 4 204 hA38 (GalCert.Cfg.rmap_app cfg.Af 156 4 200 hA39 (GalCert.Cfg.rmap_app cfg.Af 160 4 196 hA40 (GalCert.Cfg.rmap_app cfg.Af 164 4 192 hA41 (GalCert.Cfg.rmap_app cfg.Af 168 4 188 hA42 (GalCert.Cfg.rmap_app cfg.Af 172 4 184 hA43 (GalCert.Cfg.rmap_app cfg.Af 176 4 180 hA44 (GalCert.Cfg.rmap_app cfg.Af 180 4 176 hA45 (GalCert.Cfg.rmap_app cfg.Af 184 4 172 hA46 (GalCert.Cfg.rmap_app cfg.Af 188 4 168 hA47 (GalCert.Cfg.rmap_app cfg.Af 192 4 164 hA48 (GalCert.Cfg.rmap_app cfg.Af 196 4 160 hA49 (GalCert.Cfg.rmap_app cfg.Af 200 4 156 hA50 (GalCert.Cfg.rmap_app cfg.Af 204 4 152 hA51 (GalCert.Cfg.rmap_app cfg.Af 208 4 148 hA52 (GalCert.Cfg.rmap_app cfg.Af 212 4 144 hA53 (GalCert.Cfg.rmap_app cfg.Af 216 4 140 hA54 (GalCert.Cfg.rmap_app cfg.Af 220 4 136 hA55 (GalCert.Cfg.rmap_app cfg.Af 224 4 132 hA56 (GalCert.Cfg.rmap_app cfg.Af 228 4 128 hA57 (GalCert.Cfg.rmap_app cfg.Af 232 4 124 hA58 (GalCert.Cfg.rmap_app cfg.Af 236 4 120 hA59 (GalCert.Cfg.rmap_app cfg.Af 240 4 116 hA60 (GalCert.Cfg.rmap_app cfg.Af 244 4 112 hA61 (GalCert.Cfg.rmap_app cfg.Af 248 4 108 hA62 (GalCert.Cfg.rmap_app cfg.Af 252 4 104 hA63 (GalCert.Cfg.rmap_app cfg.Af 256 4 100 hA64 (GalCert.Cfg.rmap_app cfg.Af 260 4 96 hA65 (GalCert.Cfg.rmap_app cfg.Af 264 4 92 hA66 (GalCert.Cfg.rmap_app cfg.Af 268 4 88 hA67 (GalCert.Cfg.rmap_app cfg.Af 272 4 84 hA68 (GalCert.Cfg.rmap_app cfg.Af 276 4 80 hA69 (GalCert.Cfg.rmap_app cfg.Af 280 4 76 hA70 (GalCert.Cfg.rmap_app cfg.Af 284 4 72 hA71 (GalCert.Cfg.rmap_app cfg.Af 288 4 68 hA72 (GalCert.Cfg.rmap_app cfg.Af 292 4 64 hA73 (GalCert.Cfg.rmap_app cfg.Af 296 4 60 hA74 (GalCert.Cfg.rmap_app cfg.Af 300 4 56 hA75 (GalCert.Cfg.rmap_app cfg.Af 304 4 52 hA76 (GalCert.Cfg.rmap_app cfg.Af 308 4 48 hA77 (GalCert.Cfg.rmap_app cfg.Af 312 4 44 hA78 (GalCert.Cfg.rmap_app cfg.Af 316 4 40 hA79 (GalCert.Cfg.rmap_app cfg.Af 320 4 36 hA80 (GalCert.Cfg.rmap_app cfg.Af 324 4 32 hA81 (GalCert.Cfg.rmap_app cfg.Af 328 4 28 hA82 (GalCert.Cfg.rmap_app cfg.Af 332 4 24 hA83 (GalCert.Cfg.rmap_app cfg.Af 336 4 20 hA84 (GalCert.Cfg.rmap_app cfg.Af 340 4 16 hA85 (GalCert.Cfg.rmap_app cfg.Af 344 4 12 hA86 (GalCert.Cfg.rmap_app cfg.Af 348 4 8 hA87 (GalCert.Cfg.rmap_app cfg.Af 352 4 4 hA88 (hA89)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxHeartbeats 0 in
theorem hrec : ∀ k, (([(1, 23), (3, 21), (-1, 20), (5, 19), (-4, 18), (6, 17), (-8, 16), (6, 15), (-11, 14), (6, 13), (-11, 12), (6, 11), (-8, 10), (6, 9), (-4, 8), (5, 7), (-1, 6), (3, 5), (1, 3)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide)
    (GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 0 in
theorem hgfw : ∀ n < 96 + 2 * cfg.L, ((GalCert.csOf [1, 0, 3, -1, 5, -4, 6, -8, 6, -11, 6, -11, 6, -8, 6, -4, 5, -1, 3, 0, 1] 23).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem hsmall : ∀ n < 23, GalCert.conv aZ [1, 0, 3, -1, 5, -4, 6, -8, 6, -11, 6, -11, 6, -8, 6, -4, 5, -1, 3, 0, 1] n = ([1, 4, 11, 23, 42, 67, 95, 125, 150, 168, 176, 171, 158, 132, 105, 73, 48, 25, 11, 3, -1, -1, -1] : List ℤ).getD n 0 := by
  have e : aZ = fun n => if n = 0 then 1 else if n < 360 then (Avals.getD n 0 : ℤ) else (cfg.A n : ℤ) := by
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

theorem hrecZ : ∀ n : ℕ, 22 < n → aZ n = -3 * aZ (n - 2) + aZ (n - 3) - 5 * aZ (n - 4) + 4 * aZ (n - 5) - 6 * aZ (n - 6) + 8 * aZ (n - 7) - 6 * aZ (n - 8) + 11 * aZ (n - 9) - 6 * aZ (n - 10) + 11 * aZ (n - 11) - 6 * aZ (n - 12) + 8 * aZ (n - 13) - 6 * aZ (n - 14) + 4 * aZ (n - 15) - 5 * aZ (n - 16) + aZ (n - 17) - 3 * aZ (n - 18) - aZ (n - 20) := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 23 := ⟨n - 23, by omega⟩
  have h := hrec k
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [show k + 23 - 2 = k + 21 by omega,
    show k + 23 - 3 = k + 20 by omega,
    show k + 23 - 4 = k + 19 by omega,
    show k + 23 - 5 = k + 18 by omega,
    show k + 23 - 6 = k + 17 by omega,
    show k + 23 - 7 = k + 16 by omega,
    show k + 23 - 8 = k + 15 by omega,
    show k + 23 - 9 = k + 14 by omega,
    show k + 23 - 10 = k + 13 by omega,
    show k + 23 - 11 = k + 12 by omega,
    show k + 23 - 12 = k + 11 by omega,
    show k + 23 - 13 = k + 10 by omega,
    show k + 23 - 14 = k + 9 by omega,
    show k + 23 - 15 = k + 8 by omega,
    show k + 23 - 16 = k + 7 by omega,
    show k + 23 - 17 = k + 6 by omega,
    show k + 23 - 18 = k + 5 by omega,
    show k + 23 - 20 = k + 3 by omega,
    ha (k + 23) (by omega),
    ha (k + 21) (by omega),
    ha (k + 20) (by omega),
    ha (k + 19) (by omega),
    ha (k + 18) (by omega),
    ha (k + 17) (by omega),
    ha (k + 16) (by omega),
    ha (k + 15) (by omega),
    ha (k + 14) (by omega),
    ha (k + 13) (by omega),
    ha (k + 12) (by omega),
    ha (k + 11) (by omega),
    ha (k + 10) (by omega),
    ha (k + 9) (by omega),
    ha (k + 8) (by omega),
    ha (k + 7) (by omega),
    ha (k + 6) (by omega),
    ha (k + 5) (by omega),
    ha (k + 3) (by omega)]
  linarith

open PowerSeries in
theorem hgfZ : PowerSeries.mk aZ * (((X - 1) ^ 2 * (X ^ 2 + 1) ^ 2 * (X ^ 4 + 1) * (X ^ 2 - X + 1) * (X ^ 2 + X + 1) ^ 2 * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) : PowerSeries ℤ) = (-X ^ 22 - X ^ 21 - X ^ 20 + 3 * X ^ 19 + 11 * X ^ 18 + 25 * X ^ 17 + 48 * X ^ 16 + 73 * X ^ 15 + 105 * X ^ 14 + 132 * X ^ 13 + 158 * X ^ 12 + 171 * X ^ 11 + 176 * X ^ 10 + 168 * X ^ 9 + 150 * X ^ 8 + 125 * X ^ 7 + 95 * X ^ 6 + 67 * X ^ 5 + 42 * X ^ 4 + 23 * X ^ 3 + 11 * X ^ 2 + 4 * X + 1 : PowerSeries ℤ) := by
  have hD : (((X - 1) ^ 2 * (X ^ 2 + 1) ^ 2 * (X ^ 4 + 1) * (X ^ 2 - X + 1) * (X ^ 2 + X + 1) ^ 2 * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) : PowerSeries ℤ) = GalCert.polyOf [1, 0, 3, -1, 5, -4, 6, -8, 6, -11, 6, -11, 6, -8, 6, -4, 5, -1, 3, 0, 1] := by
    simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
  have hP : (-X ^ 22 - X ^ 21 - X ^ 20 + 3 * X ^ 19 + 11 * X ^ 18 + 25 * X ^ 17 + 48 * X ^ 16 + 73 * X ^ 15 + 105 * X ^ 14 + 132 * X ^ 13 + 158 * X ^ 12 + 171 * X ^ 11 + 176 * X ^ 10 + 168 * X ^ 9 + 150 * X ^ 8 + 125 * X ^ 7 + 95 * X ^ 6 + 67 * X ^ 5 + 42 * X ^ 4 + 23 * X ^ 3 + 11 * X ^ 2 + 4 * X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 4, 11, 23, 42, 67, 95, 125, 150, 168, 176, 171, 158, 132, 105, 73, 48, 25, 11, 3, -1, -1, -1] := by
    simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
  rw [hD, hP]
  exact GalCert.Cfg.gf_from hc hV aZ ha _ _ 23 (by decide) (by decide) hgfw hsmall

theorem hpx : SGBridge.pathOk adjL (0, 0, 0) [(0, 0, 6), (0, 0, 5), (1, 0, 0)] (1, 0, 0) = true := by decide +kernel

theorem hpy : SGBridge.pathOk adjL (0, 0, 0) [(0, 0, 1), (-1, 0, 2), (0, 0, 7), (0, 1, 0)] (0, 1, 0) = true := by decide +kernel

def clsW : Fin 10 → (ℤ × ℤ) × List (ℤ × ℤ × Fin 10) := ![
  ((0, 0), []),
  ((0, 0), [(0, 0, 1)]),
  ((-1, -1), [(0, -1, 7), (-1, -1, 2)]),
  ((-1, -1), [(-1, 0, 5), (-1, -1, 9), (-1, -1, 3)]),
  ((-1, 0), [(-1, 0, 5), (-1, 0, 4)]),
  ((-1, 0), [(-1, 0, 5)]),
  ((0, 0), [(0, 0, 6)]),
  ((0, -1), [(0, -1, 7)]),
  ((0, -1), [(0, 0, 6), (0, -1, 8)]),
  ((-1, -1), [(-1, 0, 5), (-1, -1, 9)])]

theorem hpc : ∀ i : Fin 10, SGBridge.pathOk adjL (0, 0, 0) (clsW i).2 ((clsW i).1.1, (clsW i).1.2, i) = true := by
  decide +kernel

theorem hconn : ∀ v, (SimpleGraph.fromRel (SGBridge.Rel E)).Reachable (0, 0, 0) v :=
  SGBridge.connected 0 (SGBridge.reach_of_path hadj _ _ _ hpx) (SGBridge.reach_of_path hadj _ _ _ hpy)
    (fun i => ⟨(clsW i).1, SGBridge.reach_of_path hadj _ _ _ (hpc i)⟩)

theorem hbr : ∀ n, (a n : ℤ) = aZ n
  | 0 => by
    have h := SGBridge.ncard_zero hadj hconn
    exact congrArg (fun k : ℕ => (k : ℤ)) h
  | k + 1 => SGBridge.ncard_succ hadj hconn k

end P311542

open PowerSeries OMA.S_oeis_a311542 in
theorem OMA.solution : type_of% @OMA.S_oeis_a311542.main := by
  refine ⟨?_, ?_⟩
  · have hm : PowerSeries.mk (fun n => (a n : ℚ)) = PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk P311542.aZ) := by
      ext n
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_map, PowerSeries.coeff_mk, ← P311542.hbr n]
      simp
    have hD : (((X - 1) ^ 2 * (X ^ 2 + 1) ^ 2 * (X ^ 4 + 1) * (X ^ 2 - X + 1) * (X ^ 2 + X + 1) ^ 2 * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) : PowerSeries ℚ) = PowerSeries.map (Int.castRingHom ℚ) (((X - 1) ^ 2 * (X ^ 2 + 1) ^ 2 * (X ^ 4 + 1) * (X ^ 2 - X + 1) * (X ^ 2 + X + 1) ^ 2 * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) : PowerSeries ℤ) := by
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, PowerSeries.map_X, map_one, map_ofNat]
    have hN : (-X ^ 22 - X ^ 21 - X ^ 20 + 3 * X ^ 19 + 11 * X ^ 18 + 25 * X ^ 17 + 48 * X ^ 16 + 73 * X ^ 15 + 105 * X ^ 14 + 132 * X ^ 13 + 158 * X ^ 12 + 171 * X ^ 11 + 176 * X ^ 10 + 168 * X ^ 9 + 150 * X ^ 8 + 125 * X ^ 7 + 95 * X ^ 6 + 67 * X ^ 5 + 42 * X ^ 4 + 23 * X ^ 3 + 11 * X ^ 2 + 4 * X + 1 : PowerSeries ℚ) = PowerSeries.map (Int.castRingHom ℚ) (-X ^ 22 - X ^ 21 - X ^ 20 + 3 * X ^ 19 + 11 * X ^ 18 + 25 * X ^ 17 + 48 * X ^ 16 + 73 * X ^ 15 + 105 * X ^ 14 + 132 * X ^ 13 + 158 * X ^ 12 + 171 * X ^ 11 + 176 * X ^ 10 + 168 * X ^ 9 + 150 * X ^ 8 + 125 * X ^ 7 + 95 * X ^ 6 + 67 * X ^ 5 + 42 * X ^ 4 + 23 * X ^ 3 + 11 * X ^ 2 + 4 * X + 1 : PowerSeries ℤ) := by
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, PowerSeries.map_X, map_one, map_ofNat]
    rw [hm, hD, hN, ← map_mul, P311542.hgfZ]
  · intro n hn
    rw [P311542.hbr n, P311542.hbr (n - 2), P311542.hbr (n - 3), P311542.hbr (n - 4), P311542.hbr (n - 5), P311542.hbr (n - 6), P311542.hbr (n - 7), P311542.hbr (n - 8), P311542.hbr (n - 9), P311542.hbr (n - 10), P311542.hbr (n - 11), P311542.hbr (n - 12), P311542.hbr (n - 13), P311542.hbr (n - 14), P311542.hbr (n - 15), P311542.hbr (n - 16), P311542.hbr (n - 17), P311542.hbr (n - 18), P311542.hbr (n - 20)]
    exact P311542.hrecZ n hn
