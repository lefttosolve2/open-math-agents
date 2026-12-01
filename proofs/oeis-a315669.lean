import OMAStatements.S_oeis_a315669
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


namespace P315669
open OMA.S_oeis_a315669

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 9) := [
⟨0,0,0,0,0,[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)],0,0,0,0,0,0,0,0,0,0,0,0,670430920709250639504562491182763729843537876736578445784569486525271637771752153376728271996169568489434101768465286429239625615134205654702110985827772507175956934411478658539759433898327760403546324581040714,11226595851420490945870199383312723680969354,[⟨0,0,0,5⟩,⟨0,0,1,3⟩,⟨0,0,2,4⟩,⟨0,0,3,2⟩,⟨0,0,4,3⟩,⟨0,0,5,2⟩,⟨0,0,6,1⟩,⟨0,0,7,0⟩,⟨0,0,8,1⟩]⟩,
⟨0,0,0,0,0,[(1,-2,0),(-1,2,0),(-2,-1,1),(2,1,-5)],0,0,0,0,0,0,0,0,0,0,0,0,1428209014204041094347861333974482133261752348392966278328789365716008719499174571508256114876313958965769214995187617930526332840507153220934629204356844344383624533698024617740957984187569142007202595495182364,11227022205207988170909413747287392862748764,[⟨-2,-1,0,14⟩,⟨-2,-1,1,7⟩,⟨-2,-1,2,13⟩,⟨-2,-1,3,8⟩,⟨-2,-1,4,12⟩,⟨-2,-1,5,11⟩,⟨-2,-1,6,8⟩,⟨-2,-1,7,9⟩,⟨-2,-1,8,10⟩]⟩,
⟨1,-4,-2,0,0,[(1,-2,0),(-1,2,0),(-2,-1,10)],-2,-1,10,10,0,0,0,0,18,0,0,0,6412475100727914971436377201468053748608923323718124343172575895567297978245395624543605591998743938591082532509493509937312957343002052751248003571851806839112417162303287527984459354846312125184459439964449357293626699776272334060780392443373099069729611511912628533553877481966769311220677204981279258175779070014498023281828000949702921754486209645519201014898916132516708837063586130124096367636792213473685691067103510687614352301217959404810450164384524774435790938121203558609917946894137534387252672988424583350220156002470338438721634244582851809557790234451625014994853838470835460301923233643327979324471816754104899093778125344357153289688974905662283857370548678588847597872762179098627293348380104194218552521690487254184693820154042332666333186358977989371105809656800678221681544091054426257753696394315864953384165986057568286,125606934018196867951341472352206044300712739800830865521318016297922178934799425084461483141748408881829039624479346915616212729495973690560845847060027875536696815747219550,[⟨-6,-3,0,32⟩,⟨-6,-3,1,25⟩,⟨-6,-3,2,31⟩,⟨-6,-3,3,26⟩,⟨-6,-3,4,30⟩,⟨-6,-3,5,29⟩,⟨-6,-3,6,26⟩,⟨-6,-3,7,27⟩,⟨-6,-3,8,28⟩,⟨-4,-2,0,23⟩,⟨-4,-2,1,16⟩,⟨-4,-2,2,22⟩,⟨-4,-2,3,17⟩,⟨-4,-2,4,21⟩,⟨-4,-2,5,20⟩,⟨-4,-2,6,17⟩,⟨-4,-2,7,18⟩,⟨-4,-2,8,19⟩]⟩,
⟨0,0,0,0,0,[(1,3,0),(-1,-3,0),(3,-1,1),(-3,1,-10)],0,0,0,0,0,0,0,0,0,0,0,0,696118313709087903853254089799461661549689172633995099256270437653086718170523685997130512669151528837156843727611766714823415318569836859699953928983279663165921924077683352229930202648579365702644140308275213,11227830440068966426954563214754413271662669,[⟨3,-1,0,14⟩,⟨3,-1,1,7⟩,⟨3,-1,2,13⟩,⟨3,-1,3,8⟩,⟨3,-1,4,12⟩,⟨3,-1,5,11⟩,⟨3,-1,6,9⟩,⟨3,-1,7,9⟩,⟨3,-1,8,10⟩]⟩,
⟨1,6,-2,0,0,[(1,3,0),(-1,-3,0),(3,-1,20)],3,-1,20,20,0,0,0,0,18,0,0,0,13399201715444639355952898151389616322893505053986256879012872228713008628510082493918035831960595207368445966548644200236191685997779618669507657225358531883186443814896637557088050333657200787972626378616476883243205642732191591188749820444363217431466198182407932483781022592389633019869620906661907536781733038065558776130417833849003914888302014369176506732294542864517709514249753500688837278224925457351469741280222338382851964287637064923505958442546511501727472419233370918928846035171569844230902728863450468961732080303070992692809554412686592733328737641100364593672661618888152032419329674597616640124830297864362415663486075963809147473694356852577401417258285579025727737627820990220054951468771085606149689414498186650679462747852328942034650163174322234476169327144690770874438188458491736170322048506928953248354519896113389869,125614482079570417923694274203097213342563565913045914596897704007507428771205079112106234856984015628962010737612053455395660361309962374657452215032470961030740288650166637,[⟨6,-2,0,23⟩,⟨6,-2,1,16⟩,⟨6,-2,2,22⟩,⟨6,-2,3,17⟩,⟨6,-2,4,21⟩,⟨6,-2,5,20⟩,⟨6,-2,6,18⟩,⟨6,-2,7,18⟩,⟨6,-2,8,19⟩,⟨9,-3,0,32⟩,⟨9,-3,1,25⟩,⟨9,-3,2,31⟩,⟨9,-3,3,26⟩,⟨9,-3,4,30⟩,⟨9,-3,5,29⟩,⟨9,-3,6,27⟩,⟨9,-3,7,27⟩,⟨9,-3,8,28⟩]⟩,
⟨0,0,0,0,0,[(0,1,0),(0,-1,0),(1,0,1),(-1,0,-3)],0,0,0,0,0,0,0,0,0,0,0,0,297939961325067151533822189519825024433991002859281205653550897931286528549862267453588217371264539465794224783652499124646168450296838832935084964654595752169373247941989665422321741979650222948814571087485441582642871812127284663041499415338981393082127455273729553912055534862539788447699120278146710212949378052757274139554186393825959995279568020066770044656411954826438936199932869974618982781623558122668676512979947353041731007574433085165867765906598480410898410521279627192767647006333366064982130730532394353426820053077412582466116887213922045398636660162168958030409194944224847858952363132166955226072851348602359382016,7024688790668147069632398188000577238284212290736737236029744996358115491967615062945669349109694601099745392153726327167065079872,[⟨1,0,0,5⟩,⟨1,0,1,3⟩,⟨1,0,2,4⟩,⟨1,0,3,2⟩,⟨1,0,4,3⟩,⟨1,0,5,2⟩,⟨1,0,6,2⟩,⟨1,0,7,1⟩,⟨1,0,8,2⟩,⟨2,0,0,5⟩,⟨2,0,1,4⟩,⟨2,0,2,5⟩,⟨2,0,3,3⟩,⟨2,0,4,4⟩,⟨2,0,5,3⟩,⟨2,0,6,3⟩,⟨2,0,7,2⟩,⟨2,0,8,3⟩,⟨3,0,0,6⟩,⟨3,0,1,5⟩,⟨3,0,2,6⟩,⟨3,0,3,4⟩,⟨3,0,4,5⟩,⟨3,0,5,4⟩,⟨3,0,6,4⟩,⟨3,0,7,3⟩,⟨3,0,8,4⟩]⟩,
⟨1,3,0,0,0,[(0,1,0),(0,-1,0),(1,0,4)],1,0,4,3,0,0,0,0,3,0,0,0,2775275496956902877998013872147165259234829018088553953206917856634369319472285408557145196266959991426895746947742045736736298943078955458713945832518985695072987497462424719091729006982307833286433448186424417794902163760592210112523655498524061783518349599019095366791613092541486953035931270417484699321194220609423594042535247946311738439888900174362982619043744040015311589256111834849500471258621940873864421998780239967137682707689502973663956067292132417429965361960708490861806723204004157322103584641775234255416144661023111506641261133564917724773387849720212625347370989551165693025700122973693467230875410411156938395389526931072544656907740879613018967538168155808901150365716745596782964197012899730121200469387687681244590688762315308092590650423361691094630958277044590915441255660380954372999575783507466902895505870409654835593643382911030183850853873666800662865767055144414804610754391137644558885174721666042249556432386040947068779262423457060626929194443826022076869225910145953569164141090094197416803884455963759594627304840177458028957106399305287567825948863415979272315389683814906545613399148264348277315542916101500654900826502639732201857800432385374129702437989224256234152769740675600262234023528134057559909171477573214409679487557,77910444709948387467324614387559892193306773860710801540654844825577848513465794171921283008102729669716557189211146661402577791641496628181028911999940665520023156186563669539368173524897955219822087458418789097988231634324812833319183620377326650229875171909,[⟨4,0,0,7⟩,⟨4,0,1,6⟩,⟨4,0,2,7⟩,⟨4,0,3,5⟩,⟨4,0,4,6⟩,⟨4,0,5,5⟩,⟨4,0,6,5⟩,⟨4,0,7,4⟩,⟨4,0,8,5⟩,⟨5,0,0,8⟩,⟨5,0,1,7⟩,⟨5,0,2,8⟩,⟨5,0,3,6⟩,⟨5,0,4,7⟩,⟨5,0,5,6⟩,⟨5,0,6,6⟩,⟨5,0,7,5⟩,⟨5,0,8,6⟩,⟨6,0,0,9⟩,⟨6,0,1,8⟩,⟨6,0,2,9⟩,⟨6,0,3,7⟩,⟨6,0,4,8⟩,⟨6,0,5,7⟩,⟨6,0,6,7⟩,⟨6,0,7,6⟩,⟨6,0,8,7⟩]⟩,
⟨1,2,1,0,0,[(-1,2,0),(1,-2,0),(2,1,5)],2,1,5,5,0,0,0,0,9,0,0,0,14863109569165886760363695206920261567381791637088875912639181803573569541676872688009410388516757622396868864365833537599224630529226704779056891195786174033030614517114004633152725276143321043329356909479163915564365423575072176968255736184114880494283612013634997059147643743048690993742204963711491050096550291499984520367213728664734717097438677502486651420935203870263426789430638011750792959433551152191112265769845,319490433739831519433985875056249885823277048051037846262882656796504021065647380587381,[⟨2,1,0,5⟩,⟨2,1,1,12⟩,⟨2,1,2,7⟩,⟨2,1,3,11⟩,⟨2,1,4,8⟩,⟨2,1,5,8⟩,⟨2,1,6,10⟩,⟨2,1,7,9⟩,⟨2,1,8,9⟩]⟩,
⟨0,0,0,0,0,[(-1,-3,0),(1,3,0),(-3,1,1),(3,-1,-10)],0,0,0,0,0,0,0,0,0,0,0,0,708962010209022889831552369669673510360457541750647681667307928315866663170743304477227709373296432527024897803175022839913095737758981295220976756441623301196425973090271233619216581836398819845444725998551064,5636523569002037823878557365285331673825322,[⟨-3,1,0,6⟩,⟨-3,1,1,12⟩,⟨-3,1,2,6⟩,⟨-3,1,3,11⟩,⟨-3,1,4,7⟩,⟨-3,1,5,8⟩,⟨-3,1,6,10⟩,⟨-3,1,7,9⟩,⟨-3,1,8,8⟩]⟩,
⟨1,-3,1,0,0,[(-1,-3,0),(1,3,0),(-3,1,20)],-3,1,20,10,0,0,0,0,9,0,0,0,15025252582928844856692789549513810387834400724374152273137618183585349684375163945728646297023128038007641778195761892810380712127303012362479087236372041365028492340143079932988188399337235206535603887289142746328179876587395386749197360908950024660913972273040285431844781708079727607785995135082789772676167837717695957679197047836840676382223596826829209734456921694816934531307980701414294043011693665709050493607961,125713843509180380828149122328104295878376586036284628242462416914590304993667089908058,[⟨-6,2,0,15⟩,⟨-6,2,1,21⟩,⟨-6,2,2,15⟩,⟨-6,2,3,20⟩,⟨-6,2,4,16⟩,⟨-6,2,5,17⟩,⟨-6,2,6,19⟩,⟨-6,2,7,18⟩,⟨-6,2,8,17⟩]⟩,
⟨0,0,0,0,0,[(0,-1,0),(0,1,0),(-1,0,1),(1,0,-3)],0,0,0,0,0,0,0,0,0,0,0,0,291116807022051602126949289998070441856455581943485916256969481356812033583687888324258124014662913210373544769156338228697378512268579237748394736951539971302678756366637360507608008661841460774339117737971833648061161041082503041413271909429874930325540382814987614118750383778610931442718615001637536838289522896925166748315253626727553847434025491372923729773460353326300359603184533757124579154056036142897822709803214676242197235420654286908537228254471511515648710057820213460366585271083002001458657387258146591596507556458481892497869236814930696284925854309478767694412034723189476187571627448584382139898723011609431728715,2810599019818928335763526217993740584662715614087085893902990723713215368262224937145126836712263796542684928111327897849265013387,[⟨-3,0,0,7⟩,⟨-3,0,1,5⟩,⟨-3,0,2,5⟩,⟨-3,0,3,4⟩,⟨-3,0,4,4⟩,⟨-3,0,5,4⟩,⟨-3,0,6,3⟩,⟨-3,0,7,3⟩,⟨-3,0,8,3⟩,⟨-2,0,0,6⟩,⟨-2,0,1,4⟩,⟨-2,0,2,4⟩,⟨-2,0,3,3⟩,⟨-2,0,4,3⟩,⟨-2,0,5,3⟩,⟨-2,0,6,2⟩,⟨-2,0,7,2⟩,⟨-2,0,8,2⟩,⟨-1,0,0,5⟩,⟨-1,0,1,3⟩,⟨-1,0,2,4⟩,⟨-1,0,3,2⟩,⟨-1,0,4,3⟩,⟨-1,0,5,2⟩,⟨-1,0,6,1⟩,⟨-1,0,7,1⟩,⟨-1,0,8,1⟩]⟩,
⟨1,-3,0,0,0,[(0,-1,0),(0,1,0),(-1,0,4)],-1,0,4,3,0,0,0,0,3,0,0,0,2828237477005152297985184834049899920272326737460941061624730961754925936754716188760021807539557420580314975031485311240509940314981618111098685481414453424725385734108203306424683044182414154099907545673309229220683803990654607085995658020016279076395272516159937247267721939487958620467923918502163635644267181060632882903870287095644956223726428814222881308238465657137066637696992897031206501258382670714925063784081516567955787791603970287748044696717636487778506422767153550097257965008299162783456493377062987911287278063468551116052943252816736931949725202390349792397473160670097804548899677882856380746683523774216256938511678630749553344440835574633523378991936407549755621839339778495711294170157924919628881018240082097126364034481980826168615287013879857471359812272063659135203964783685286029187324401582549659560295204623897170334072185682104110981103296841753126270970155941400559241704867404692456373120526052709216513181565418977837407737375704688692466941118393196738174611116737914868688238464924572576466830469580344466462491152055088644601253265581709972036410431017015048902073255137248037664369636294718845277482347068907827816294843402256438186727548893772464558869497629962425895390340312827573424827026925994080420961572027124558032626251,31192331469464258495457804099893076845261380311526884697592323997499337607993746637094359646681828776751821680490206198874273819766130413876488716592448055021633011906666114908944886984004518824891336276552419072248283403463819063526853651256237743640517755531,[⟨-6,0,0,10⟩,⟨-6,0,1,8⟩,⟨-6,0,2,8⟩,⟨-6,0,3,7⟩,⟨-6,0,4,7⟩,⟨-6,0,5,7⟩,⟨-6,0,6,6⟩,⟨-6,0,7,6⟩,⟨-6,0,8,6⟩,⟨-5,0,0,9⟩,⟨-5,0,1,7⟩,⟨-5,0,2,7⟩,⟨-5,0,3,6⟩,⟨-5,0,4,6⟩,⟨-5,0,5,6⟩,⟨-5,0,6,5⟩,⟨-5,0,7,5⟩,⟨-5,0,8,5⟩,⟨-4,0,0,8⟩,⟨-4,0,1,6⟩,⟨-4,0,2,6⟩,⟨-4,0,3,5⟩,⟨-4,0,4,5⟩,⟨-4,0,5,5⟩,⟨-4,0,6,4⟩,⟨-4,0,7,4⟩,⟨-4,0,8,4⟩]⟩,
⟨1,-4,-2,0,0,[(-2,-6,3),(2,-4,1),(-2,4,-2)],-2,-6,3,20,0,0,0,0,18,0,0,0,47806437578330425879702066244664729720645029309582539060679878262298881384773747787142371215116281351498942072414984917458530762290304602812340147277632454071519499696187952568188203594371493631757583067102792519614315708778401162913164737888387237660201388425703476509593635573011667265973877473401185030092714198619909522505434948190221665355349074408737090917931027854537220165224610899880927429769222766488230191991185393196342791088204998406805461778569193693835407266710299161381779555738878984525921711754809555107115908921306555576286227338641327873352447753768407269373068683559638934187583077100990470717694252645748482639642491523547875922714952726602409337447599190988963012811493799202828172995323789116809697943718903104652280976300194312321299999337355530447781463998449434870096799595055518931146866032004756934691757291200594210,125644674239648097018099432313782663463543757323365791130999174547161880298930633564541450775434147451869031544428801798028813837443473336976721508545599941048953159681196386,[⟨-3,-2,0,23⟩,⟨-3,-2,1,15⟩,⟨-3,-2,2,22⟩,⟨-3,-2,3,16⟩,⟨-3,-2,4,21⟩,⟨-3,-2,5,20⟩,⟨-3,-2,6,17⟩,⟨-3,-2,7,18⟩,⟨-3,-2,8,19⟩,⟨-1,-1,0,14⟩,⟨-1,-1,1,6⟩,⟨-1,-1,2,13⟩,⟨-1,-1,3,7⟩,⟨-1,-1,4,12⟩,⟨-1,-1,5,11⟩,⟨-1,-1,6,8⟩,⟨-1,-1,7,9⟩,⟨-1,-1,8,10⟩]⟩,
⟨1,6,-2,0,0,[(2,-4,3),(-2,-6,1),(2,6,-2)],2,-4,3,20,0,0,0,0,18,0,0,0,6221057933201429371860582982138777372639772873615593181056667632401261987582305973567974183932370344499689306168004730476658071259065045692882117306845444994623307445853023339690986973812824279316091969438681068288234467901360409684525448277606415831050077545197777742092474870181139831812506203826222841526910666731730925683353268644907939663918237519233827832291978381697303615482491385932645669016045643072942817611886791703110636125942753956183501404113119750357541470510962805607182211927630315285989619135106279308890954144837128470284591560288084182090099589622944150386023943924248593019330231795113631240571693455316561869213299648316466957798287739716221830677872471131656823394713907787705505009530489496092701537989633941431204989500538433387152869324551806614302909741879733766527769608950646705926281071993610473739943577310055246,125648448264224779356163551024415806189540062773800912274436192058898159873931470140861423110863163030263433429087709389350079999209054187038713566835140359479906771420466062,[⟨2,-1,0,14⟩,⟨2,-1,1,6⟩,⟨2,-1,2,13⟩,⟨2,-1,3,7⟩,⟨2,-1,4,12⟩,⟨2,-1,5,11⟩,⟨2,-1,6,8⟩,⟨2,-1,7,9⟩,⟨2,-1,8,10⟩,⟨5,-2,0,23⟩,⟨5,-2,1,15⟩,⟨5,-2,2,22⟩,⟨5,-2,3,16⟩,⟨5,-2,4,21⟩,⟨5,-2,5,20⟩,⟨5,-2,6,17⟩,⟨5,-2,7,18⟩,⟨5,-2,8,19⟩]⟩,
⟨2,-4,-2,6,-2,[(-2,-6,3),(2,-4,3)],-2,-6,3,20,2,-4,3,20,18,18,1,1,1705355974905588791207644388522066621718493833983376166918400714267511094725672586506641560473409534460013348116542704255497377959650654928266064836898845977252528165833361292472593682593040525415194415245966188472172819672513671549017236869017872972330849764997029624863428928677841474658920867356492028040835909394612649781405298573393287237305179367410220343508948263667134229167941844286747969429615687002076217366992144149099656126313342385951506550252671108026467825156451324586347655714295084590676670055862641000685115972119509803884420973149395235861092117301881604040396277227153754230094916025832149818017105585834940652041123587902456689990161441128391532527066763234158111388690029893984138610535191380693385376997432068750581175739325056591378791012111859454637487517376790306617196804572649635362244754632628670892440028357640597795197145843036173977537114531857646315905451032773118688706454653584404535598673150850547175478444108594280682580245491097048999677771052567663015306898199405264703978817409706978168146605808205163470485891352491149244758377052651405918456695623146038646393337553653538519203123044073128882103401692572077653082240499037181030936857133798914716938527126325271461879670920483253938593337523786719478876960462189321730402235954206223667710942847896312649321000665361335979113506795286997842580074838901735441248597138502488707000464061367472062848810939788956085735288198675694240465308697199768067456795695994045811185579604612454614281153196003538515984712473098611921629691521855930618891274862236304235190023802374343626237842032247216766039481234861909118393136244805786789205552408095473351597647100810156277403821605398892066248378853998325982869370481378758497675134249146131926226444706096151310447557729499578854312757276823796092072358878004882639242730429612289591544098558295914604198784349725122590720381662926871221175497164293191975161515181807625801742960092819302609375153191604955603299577910643020318385667439334042453978188432372076633597025557073849149453878622738728609132897532807946171140922400090013530619544983036983752907156988073689589094690419042300809849506083868653477109173969694144348805439485292586293089996553020893228504320686085818596462629065082036251626946179362821963659872970243882525716925467918310023695216603467124663926982650293629904481863469340094754201739329836740122044882357043395503328405659391118704558316070759483139692016070690323713572384746854999681830647083145131543561390061493410968471241681347699361467709240246415922305598361429543209327259929290966093446631378988131375504109504905133707313239762272320261172977369417994504197343974060384651571482627962339196202387636066961622879931531825895359627788951720834809838126170556237649172194689902622428474073952542996011404086610335562501919839895624543879021105246457609589957639411095330090392823560674238752602979992105624924068420783201597879488133630205997669599579342429101088609509189950726241441068556375595129941467609686676219369673146983191600324547857687002252781641371254391928451286182329687597577525732435509625728965864651225022807422555035970048368818919783705327706803045587317241172627440985357120139579698253751813985661858685075488572408457193348890283315198764895449855402812775479420268224409990694218936218391406595253454075017359147956364957162669928906480295824001839647776135615553359075462139842101829716507744306606427184508258612153056671154883997152779407020351883168352101791359257788172536802316525661335908274712184697054966390012111148439013702998654549906297991521333233602083784459172769319482738567356192256041276716885745381514865243552939156715505576772020483576057029615545420166793959184422531012949988488783198806126482271178331396412751881146408615478417673928627784455223919872854189618308698605627156571374298131045369050252001330601205549398298574079385737236316538569603317584843177592133960410292895269405521520264328031689333079252542001131524592131872164930775872723186487800815508315119710303084043502676881635695226970738855569214236463606653423087608711321826116168264462618257963831355352502570949956349103984132545470359542414606819506158388442240683607140385791092028911169881913654916999003020078585354484387599531695545104740965993465401401414123499088387103931243668866056913378848295240412896917759080077703298575536196569960931273383603250758880790569570353853896422056183590679044442044716069047702471783881812288410007941097477726100026387152739000460103137260872010581346742522101329602608495028595059549564843841515858348459884165948206005408161025695306168395655794464317581799701912145179614151158421248689098435103422713233356500821857787537549327435277777878751904956532210198200645330667873480466338771877217837071976655490288367205745823109130821450233224259024940031251586978313726242950287687939958494735250537063315196594064833261997631076313714564104429874460210415225354476501957473318863459756588974042947366718176247806150132298535660463891643198943927923712699032872311644849971969967714223198385039112996134257705243829002759849906610563864186741286558063246285296417848798208721750533761525796262301474736574487660273604729069907272679974037113151780330850223545958604694212119475578013882445479281255144787983647187779010993345786591330073309454235147877104126059143057466289493787494680933697259126810834046011965589894083403856503442742100795530190250961964365392324861267656324846390573735237225068805229514290657527204947665363559345347472501308025100051605806220051213539448353587090290543289150468975320798804441220316939229362414341159711623309271315463451805610916270068798866172191147329643885227535129945457627649494212490331410790519867518963002940500598056150904149007400423924544346197572885923086501292056469087962327064515725141310366414122505016825618218819215967498728099987702035152923816906687760366660154421384792115467437136493394912564905024655039784171413442180875939336815727855261707424176982463158105852114940555662930143949086391829085377939762295789282288342078873208122006076147642269614744838300464793937797909869170023847442128898227633243214556651683169399413315491757349045354750674762785425129272887451172220490801533267876625445521029271882772819158420436214710346136026892587742619202472204116480045564767594845640714342757992791110169145278144773576554901007514254094083490390594975452645908770648185169224877522600854084573183135028381827952075542618305242108604502569229492990859628915128166228876553107535297910849253413865477932207891027354526794817905255826408498399970018653105288293220395589985183637883370882879818433705399163431789054527473367282132288391400372333274472539087151496149413475974404828661375591778227993313700362039346489482930208668756402323197674452905439044130584803115125504258582121714978698623683174264573719238169223676035698913628060768498535569302752381661553889572993134485080146291023371102092190130218664986088379179730604258962570421539085233200385157301176857483731390996153102275954478487111834163974040970273399893822437374974509707324171332468512025623952435672054875629549697725431872909061630326456815794003977417053237610099361006708275135444422574145049551664476880258943465452265886484857559993438949904328336503236543038744940767428730327984987216265079272943714342954901495428139331561563971720238927522520601314239227555520475088390491667908000424638068858850173239377193913835659069290192471990669949541846500366227390589540833410619192397443689473437015186182082784949818026589358604635106726562243371605266747357481035948573933088232513274493074473603635957961250408152884826111108185310480371078719587118854321382459464803167509030308964880148357986036531944847198499731923877853987492164933003993310251055284534335223652962629504470852847256359792499522936762033456861269226991706196856296263478299631087608228646928160232440055218490405248593046886976174024303772983696237407894686049760391021834185229901112398521842932513942475236077100168996739458920627584081234150315707671626039087969550195594459832143414451250173681626017326109246706523209687617513358674654129660932090668463847263006077425942685200998388102703331315952414307339827468099597726398118861007998496453568161833560990058391967872631771074634305942723759870449073652158986859632487747284104745007397893187078706413192258160072154433781589671272184049136751989933720742776620276377116395902441301718545853079927973317728059398650995428891447523404848137291785822684986630687977668124811237208689289395216178635124212428090661256186389831194155146195595631189620270753480588112513526364505293690029374544646019726941223274268848733115812288675810733472121240659220636838741378481951096284395609852625447305612802186822256986167796208776668534624665741826215438068525701680380593669878284905282719391524095800471812787079280134581370651889830958162612834773178460615304028118747300976266652732704803063452302396099970571082850110226785536098497940028758538288423923995203566036518722287675230689670759052470142011913289146414363423787594747365655706859612093361759076864223405358261923285731445360665504369252131440946493222213583570821608156434845989989173987482123564158392461786408978850711672639677841549577484213174514005325664156246480132249425044302509566349957218286851146408882195295844347662414051401250333942501944320029154342924109997946344497197604045639158773412510511937706253423742223844717959656207625021003520458727994753702002214724250705147815256833510222757214490514048384248799180882450654364229506765322479306030199060365135023117872618564355727437320102625010283653220568398231384951305629244939193611494312422540286862421269228691913622543457851868045048023702595156547123430394388610250865522980463451216303091265361347670670159113702880832725065709720029720706603796769415960888894280631855432777475106218910083429905912418629091724532622836661820701409802292000195742937382870310205289936477973595281728950925038202642318168812732463895787136172809995452763434710773940300101560692251503826793174282421185039074519835058217540982899182420956167923524657454164487187210594674141516708798413238182590616058981335501889087744604511461926881017025628978983637411562928696268582569566229363036221342495246163187904645647552925661135842245391667973397960060917094461001992242258264645004885104870980448812995190066810588434394849363532746243117818877201114453654649910701108848457958739111134565657698714292000314752220302574285489131740178527051793901732483594967572689547575418956675562206954998471052012097688723089478676621088615089256977732859846790902969506592666568451029522192932934877594242804473293595196563155014471681184105932266941049762555673356396873814972801008609237741560647393650249502806975366339542994730707027996915551617864192112607294574005901916770813457550046382516933288621743635326421051252975047396874682755102004253007476493885938816696928736805198332833658734389876019027727142720907053424490513483487172131517519522145276024842320520009422573643896994222220156616025591354811511675411616300061800885689012131715607554863357241173811668684790707850457783635900318854191375272598403476603801441832145046212975783556333183314835919796477301817108716980761351038406306507791537527721076153738448432958480676544182946086157594027002194875518311624698470777205148403023584869764526177804283406940551098806637179901593070659742523237792907680465002201218645808681311357078544083702156994598319262582020121830954553184654212135411931312032483473593140694789023466327834526584965000639046364565507689080788705545953562406654610256545930616383451776369932759722317964511206851496531982092230562868536422659297278112129364474197709367017884493271985406576146043813154062253488795953638475632392125924171968742999568741700201637175064773471578015581340398833194913961135212100887373362092759768302778207226456530782010483669277313186674002153518434155419580041690651428252175542881828063065804656153891244807967021797774516339700608544463983242687906800099603758170182020831289323437479234892849122320075911030860589822921628013203630718331146253226829687283081774610429284632530408854709691987342329700621290830389160759143064696712238733209305168796707221116233486683671420895683151130707619421285536849193003340528101843837791196289178784023800700864615890672285567310828546713189687543069157441257034168917522827152034508808580627443397812772015124184530331096436581523659909030769442814992287361314091624352090547749389963154524913177468387919224884687912216272571281987831650356414093944631354517564846666031193341409550420589315368148658588855952934210601467284231119866514900210874536290331707998927991700449256809334215506480279120704271149021202970431873518998332512120987534837734479927895713757516789645676164008476007991159764303420896737765993862436680268356943908988566733391085442293265712295173352218922869946503878365288948781740693829887888941635151411592972032698916216800045541415299119350108545342712479861963844238375704808308809671449841542755520213237370371113269225819892183407505645303305751673017840294120486974931659687202386104010356695779719457005649919036317884516616580160322785401246015394101634988881430020906559127318184080786595529836549145108340922746972712940405500922197648674021790224095477717268813964245939231902044821950668385369371225933686185789299126398198174065980467463277141842057266324875364658943649136834185473614323770117955460289428738581289672675883541472781293464832874042171471648263048640364672763330799008724067597637431599943325914600699295243823770112389255924691939908953871931946077820241983125335631838997574833861087725830890000546811006781161166511793133281121699361631729151742403141661925718773138318609428684639031875613618611198716684776483839551256711815250064229943572805352910774651163994541412488161569983703673868067808704922538095626394800220292515324111876318537876097758538663670928008517547847499323567827148294809670564832415500312631209293876597957942942829010672567745284211065412615623666416803853139927489740507172265117689820385380363815763545575067164213253007255533735008923845851320042037187068975210068335493837810354462141196070043958483538069147911559750251862591240255114755387673243649146150703904055124790073422005697093217941845944128101061116929582911744772391904078746209307189307473836564297419975186722273716445420937433231108355876819297282049473881705135833285744527233154526284358892003281424601696648064964885691562690064968450749737107061549378869030800188143371784529119374708016029312932297483266404911170057884568723058538905615806453538208688609853590531101316669413964947079692840830825003850619289164107259378462249984128623920277132022145104246287342534489000051785484953810934986636716499806981476512755012466461702888548035516794710658709039538328458820070806378496137739623373672227221450070358639967642046465169737731644257410979385943688364081744348646052928481930342769627090321693032720794838449606477199921267408167769445536813942021186117221845618409520688516890090216549138518570359585259434466049971032131089619075790920324793153150193446536790057553578803909724123756646912195762397269184199016941352935960567405128438143938427085862027774241237274052642293476872902084225703609874847612926053710924792986053547817428045669462725855412887440274984309275694776893994505882613133753108902197549171488779801705344766678568266927649325626171804938959743476452614912784740736686042032118294223627665953551606307051448765179555886355140009883947879344116519785219490843089710885698434854617864183495708967209420051142450046118876421145690150235776723922048073128134241263158107821255032115781701481177306663010998544582662189748252087106604877452509215506228255819044635131075824939369260693532283172530261799133687414873248061522250008653328280342842408492002942988519278799942531070645354624824458241112231036102760882924679026991875532318633545008035919375749855233153042793371705459983260362468087647228400238504608548022335453455306665956362706726390749498877694540158994227498746580612559158410960786430766284837749472425349943243029519007939545567697535744754922620212682577448319651146687550310287149079412657216313491659638380821468578753839940332035515485012551366716623522843273085009413453654785736892324462960629587324613496371101026345722109651142971575394080331002756494828427092483214694416982227721652770958093862971555943767546894334300282028929258194242369371168319860429606870544261280031050808080800942845046199942198642745112219463996584923820642802156554134500770472671119037250646917570905656854670162495527891164579434706033577573196986335304870647658644706217917469199767216252972038434014491678042292869031596017043387155304981167375205439889154262140980517662306469650999142691482444156261006950374660641268525485323962955285688704255594361173747792055288471281477256037039879366615109138499920361484999876445729546161474382,430813432227160786143792064622851738256553058675995078238367254898641413551594765012127626826881144013011814922447690374481636402394710837802417727606756019997002090698774114347932009482088013915757547987364174070120470879023470521919096184966663219809416828184617272268192845012897406331816356314698434419254496972240567565936625607608189896677461084230155670270867334069354603147893359041452912648561873963365646028560029035687142484572993996087714507298721030933601807934301196530213481327678736558492524496513382651287755948069323839618555216900304834415414719856528353838910475149496236073425511597804428510633185561360439651833840581827777501910136539846324771442319238738249331879168710216394297113559545833710434806597501695888101267444928382218738959380982063341630017838340171963925345038280220052698717511866717068612344062109128257602631250864445255148819239348526549285522403308130362463463057072094971066151127927873469164898603832215004049483126475198196282827749051118124363096887150631474696744307100428494870735391651895130312113427950054005650496056578321379490900129137334649395749204789096242665729534933272914910328194851502787853171300933193816332764031749832993859626986154374062975206948328811291690970065920434583773994646492009007343530717289068404923671926499987129853004578844099604796904204384460628107508490292819900533895562123892939599766772595651350650748116911995132173637208713670254967687923799033444456892202262653701216420856843449542395010444931144783987006138026403085537447332605424226467880777473428552851596378075017106816183305791913369604097675455086233428388637948018025657176940052131719641977870545692316831931751928306974207640981363829891340335970884917286696082032835289833348476776744321832514517121362367102420774404677677767867525143051872417305996780227118195462870032291978062392438538110430165375984029818097343295988445869674087808655333533845225830369133184262187162922161693126582124367547169540506632126294782822655760528501768160211545623178252520856661670056128801750150546598294293916780727423769268136331754720124528734220202732040720718477121303063900028466835809068953255701850924860044588649891625088742911828537672924888976112881757015823566296896862033428894029802336928543883896164214983989266009685477933052765399324924474958852775371098169269182659120661075608723198990585737312726197964111127184593367072316224249532700972355646472175649571569276315025311068649729897384774242839406432772648227455802303800916899389777552759149037845835119861759121445729074324906708463579769391695796331083946037655544847892610285796998567639866254386718412743458732838417015255498874755989109420092434377765036553305199998731208272589452296565031052164781263491143162002379207502471726377831871681935525485824513099808617428692164941553950579162721934049032409108654320775018483148273514921867582991207016106834333353158246192130352592785465416394362029794700893526806780683492834823805805756819309775750217552616659299381036538284085512278093623365275178697556277003517546662868526081765177911035005531190115202267889300738606747303139431063527856810330454139731342884365475465876920022122274325687849397618795974671815528938697995014331193292342392040445192998702885822831631979591345569847972935959521972855099721255516228208306970948543196064019557812991406132773230956030702592994903966418078374101853620185899296629213443582556971833462247333999199933570350088585814617244051767384515079887766202239886,[⟨-2,-3,0,32⟩,⟨-2,-3,1,24⟩,⟨-2,-3,2,31⟩,⟨-2,-3,3,25⟩,⟨-2,-3,4,30⟩,⟨-2,-3,5,29⟩,⟨-2,-3,6,26⟩,⟨-2,-3,7,27⟩,⟨-2,-3,8,28⟩,⟨-2,-2,0,23⟩,⟨-2,-2,1,15⟩,⟨-2,-2,2,22⟩,⟨-2,-2,3,16⟩,⟨-2,-2,4,21⟩,⟨-2,-2,5,20⟩,⟨-2,-2,6,17⟩,⟨-2,-2,7,18⟩,⟨-2,-2,8,19⟩,⟨-1,-3,0,32⟩,⟨-1,-3,1,24⟩,⟨-1,-3,2,31⟩,⟨-1,-3,3,25⟩,⟨-1,-3,4,30⟩,⟨-1,-3,5,29⟩,⟨-1,-3,6,26⟩,⟨-1,-3,7,27⟩,⟨-1,-3,8,28⟩,⟨-1,-2,0,23⟩,⟨-1,-2,1,15⟩,⟨-1,-2,2,22⟩,⟨-1,-2,3,16⟩,⟨-1,-2,4,21⟩,⟨-1,-2,5,20⟩,⟨-1,-2,6,17⟩,⟨-1,-2,7,18⟩,⟨-1,-2,8,19⟩,⟨0,-3,0,32⟩,⟨0,-3,1,24⟩,⟨0,-3,2,31⟩,⟨0,-3,3,25⟩,⟨0,-3,4,30⟩,⟨0,-3,5,29⟩,⟨0,-3,6,26⟩,⟨0,-3,7,27⟩,⟨0,-3,8,28⟩,⟨0,-2,0,23⟩,⟨0,-2,1,15⟩,⟨0,-2,2,22⟩,⟨0,-2,3,16⟩,⟨0,-2,4,21⟩,⟨0,-2,5,20⟩,⟨0,-2,6,17⟩,⟨0,-2,7,18⟩,⟨0,-2,8,19⟩,⟨0,-1,0,14⟩,⟨0,-1,1,6⟩,⟨0,-1,2,13⟩,⟨0,-1,3,7⟩,⟨0,-1,4,12⟩,⟨0,-1,5,11⟩,⟨0,-1,6,8⟩,⟨0,-1,7,9⟩,⟨0,-1,8,10⟩,⟨1,-4,0,41⟩,⟨1,-4,1,33⟩,⟨1,-4,2,40⟩,⟨1,-4,3,34⟩,⟨1,-4,4,39⟩,⟨1,-4,5,38⟩,⟨1,-4,6,35⟩,⟨1,-4,7,36⟩,⟨1,-4,8,37⟩,⟨1,-3,0,32⟩,⟨1,-3,1,24⟩,⟨1,-3,2,31⟩,⟨1,-3,3,25⟩,⟨1,-3,4,30⟩,⟨1,-3,5,29⟩,⟨1,-3,6,26⟩,⟨1,-3,7,27⟩,⟨1,-3,8,28⟩,⟨1,-2,0,23⟩,⟨1,-2,1,15⟩,⟨1,-2,2,22⟩,⟨1,-2,3,16⟩,⟨1,-2,4,21⟩,⟨1,-2,5,20⟩,⟨1,-2,6,17⟩,⟨1,-2,7,18⟩,⟨1,-2,8,19⟩,⟨1,-1,0,14⟩,⟨1,-1,1,6⟩,⟨1,-1,2,13⟩,⟨1,-1,3,7⟩,⟨1,-1,4,12⟩,⟨1,-1,5,11⟩,⟨1,-1,6,8⟩,⟨1,-1,7,9⟩,⟨1,-1,8,10⟩,⟨2,-4,0,41⟩,⟨2,-4,1,33⟩,⟨2,-4,2,40⟩,⟨2,-4,3,34⟩,⟨2,-4,4,39⟩,⟨2,-4,5,38⟩,⟨2,-4,6,35⟩,⟨2,-4,7,36⟩,⟨2,-4,8,37⟩,⟨2,-3,0,32⟩,⟨2,-3,1,24⟩,⟨2,-3,2,31⟩,⟨2,-3,3,25⟩,⟨2,-3,4,30⟩,⟨2,-3,5,29⟩,⟨2,-3,6,26⟩,⟨2,-3,7,27⟩,⟨2,-3,8,28⟩,⟨2,-2,0,23⟩,⟨2,-2,1,15⟩,⟨2,-2,2,22⟩,⟨2,-2,3,16⟩,⟨2,-2,4,21⟩,⟨2,-2,5,20⟩,⟨2,-2,6,17⟩,⟨2,-2,7,18⟩,⟨2,-2,8,19⟩,⟨3,-4,0,41⟩,⟨3,-4,1,33⟩,⟨3,-4,2,40⟩,⟨3,-4,3,34⟩,⟨3,-4,4,39⟩,⟨3,-4,5,38⟩,⟨3,-4,6,35⟩,⟨3,-4,7,36⟩,⟨3,-4,8,37⟩,⟨3,-3,0,32⟩,⟨3,-3,1,24⟩,⟨3,-3,2,31⟩,⟨3,-3,3,25⟩,⟨3,-3,4,30⟩,⟨3,-3,5,29⟩,⟨3,-3,6,26⟩,⟨3,-3,7,27⟩,⟨3,-3,8,28⟩,⟨3,-2,0,23⟩,⟨3,-2,1,15⟩,⟨3,-2,2,22⟩,⟨3,-2,3,16⟩,⟨3,-2,4,21⟩,⟨3,-2,5,20⟩,⟨3,-2,6,17⟩,⟨3,-2,7,18⟩,⟨3,-2,8,19⟩,⟨4,-3,0,32⟩,⟨4,-3,1,24⟩,⟨4,-3,2,31⟩,⟨4,-3,3,25⟩,⟨4,-3,4,30⟩,⟨4,-3,5,29⟩,⟨4,-3,6,26⟩,⟨4,-3,7,27⟩,⟨4,-3,8,28⟩,⟨4,-2,0,23⟩,⟨4,-2,1,15⟩,⟨4,-2,2,22⟩,⟨4,-2,3,16⟩,⟨4,-2,4,21⟩,⟨4,-2,5,20⟩,⟨4,-2,6,17⟩,⟨4,-2,7,18⟩,⟨4,-2,8,19⟩,⟨5,-3,0,32⟩,⟨5,-3,1,24⟩,⟨5,-3,2,31⟩,⟨5,-3,3,25⟩,⟨5,-3,4,30⟩,⟨5,-3,5,29⟩,⟨5,-3,6,26⟩,⟨5,-3,7,27⟩,⟨5,-3,8,28⟩]⟩,
⟨0,0,0,0,0,[(0,-3,1),(2,6,1),(0,3,-3),(-2,-6,-2)],0,0,0,0,0,0,0,0,0,0,0,0,701255792309108623338546135671183863124840925350577515818207731224794165739477446198189465342402622975613433119112252080350542926268158416674610895879222829159155893049626953185710362850728488944848899421003779,14026312573703003471414900219560270850375747,[⟨4,-1,0,14⟩,⟨4,-1,1,8⟩,⟨4,-1,2,13⟩,⟨4,-1,3,9⟩,⟨4,-1,4,12⟩,⟨4,-1,5,11⟩,⟨4,-1,6,10⟩,⟨4,-1,7,10⟩,⟨4,-1,8,11⟩]⟩,
⟨1,6,-2,0,0,[(0,-3,4),(2,6,1),(-2,-6,-2)],0,-3,4,6,0,0,0,0,18,0,0,0,27229092069233223925304094366943712953471614522429771620720874137991765429964635254346303417218378575330370510502645064499451689874407049889572678114179588192886464108953682867916972548002971207956956824010760566484314732841657351319790237393085719941226599474542622506603602151246530730074494810273938469891512781976220064824909805393545933876819181599302086546062362543877479355442613547291403460945049556041257625695014303403137141393942806384737919888398855518070214385349330153597193104358667998915114983042114226981067823352344935038638286519219407769018450476860771993283659076668417671925456466086673231417620442534005883157652358353038165605075043657944853653964162828980951249010591061185290749467447424806082237406586416251438724882422957854909512531611084662362857842618785335290596699922227139382107167718190078405913777663222251524,156652022649606126336965165078496282035187240864589543356617158049897751755851742324438529086135384706189391047693309329528049681787340128674034147295397941879971786598400068,[⟨7,-2,0,23⟩,⟨7,-2,1,17⟩,⟨7,-2,2,22⟩,⟨7,-2,3,18⟩,⟨7,-2,4,21⟩,⟨7,-2,5,20⟩,⟨7,-2,6,19⟩,⟨7,-2,7,19⟩,⟨7,-2,8,20⟩,⟨10,-3,0,32⟩,⟨10,-3,1,26⟩,⟨10,-3,2,31⟩,⟨10,-3,3,27⟩,⟨10,-3,4,30⟩,⟨10,-3,5,29⟩,⟨10,-3,6,28⟩,⟨10,-3,7,28⟩,⟨10,-3,8,29⟩]⟩,
⟨1,3,0,0,0,[(2,6,3),(0,-3,1),(0,3,-3)],2,6,3,6,0,0,0,0,3,0,0,0,2891794697422882335021346764422690748987291065329824022774990674113955882910233657696232432014533373688655132361877310095938198426421310476484647101031802611525402650768419653882381917794221324307914588620203666376384288950155746824199720560202574199625971928907563419660472727877627670905354338628843784481345673859780068396910067966094967675335747949743655277467773421454396115600938450348175457815146685156738654573827409150378373790633266511809020817417726303443789484262643564001974591256922694436504374913586437693389849354668341856558500873182679929458777642796814832068786078667387999025491802022496454331403264419654130302386520694034135693472894793335320228778929381592962927163301350791280148381931281503501214545142626181931680087113948098550158324713861564292001796955258763966196352726800150173353480587116850242596879492625280635639956717089104720326974886301470881717957983027246996336832416092802817497945519167233754494108198448322101604295424411647773261835972122556335456710153948281308287300379608956175467612807343625075973818143953807680723738560685929118458895561744628636190639655860318438224550073069653470263755980379325427274768694784553314301877952565283661618022876272748475814206516079055997019810975602743944222585216711935726321278991,77931090696246366461283086953789024940075157334985431132802451587234563050452140622171351983675172714346285696209305049275781114835665902144541328479739386661457658451551971263099470204641426078255160891253778534929906349050392205258440545290046882183812038735,[⟨5,-1,0,14⟩,⟨5,-1,1,9⟩,⟨5,-1,2,14⟩,⟨5,-1,3,10⟩,⟨5,-1,4,13⟩,⟨5,-1,5,12⟩,⟨5,-1,6,11⟩,⟨5,-1,7,11⟩,⟨5,-1,8,12⟩,⟨6,-1,0,15⟩,⟨6,-1,1,10⟩,⟨6,-1,2,15⟩,⟨6,-1,3,11⟩,⟨6,-1,4,14⟩,⟨6,-1,5,13⟩,⟨6,-1,6,12⟩,⟨6,-1,7,12⟩,⟨6,-1,8,13⟩,⟨7,-1,0,16⟩,⟨7,-1,1,11⟩,⟨7,-1,2,16⟩,⟨7,-1,3,12⟩,⟨7,-1,4,15⟩,⟨7,-1,5,14⟩,⟨7,-1,6,13⟩,⟨7,-1,7,13⟩,⟨7,-1,8,14⟩]⟩,
⟨2,6,-2,3,0,[(0,-3,4),(2,6,3)],0,-3,4,6,2,6,3,6,18,3,1,6,7873580695437116250271760264731193378385120760312535009115127894422583765160342745803308326331420155515754148511637247882151259010516643180158174806719188745640777279690246407081174921829866496627570865740025973360390755130603128250323056573685533215373661014601451546775541289889212685303776399981728346723149054437570313228070478466169139686316528519525129811695175128136600797855591863846888339114591956194055723451190762343267861237019446975579021494124880409602724522759747028060882114160982827625605144581475629334526964890277850570178654084097286973516512754563552567661319353417615250435940483197699118481782945174976867741570184001810619467262798350011977410111621501712171269749623411716400782486943298698697514394162080025080253674306764100805160177011946907596723444869346136765082619041433369158882893474721859741371786370712879979773823175199581564183374387903911273077114759104804831023508937909264819325526231172022580094958315461458319931156740667932779553554450501080952407566347209309313606290988334202510296817076048934416737409906361827912052545075704594158976799967832549890996555684211604330928417149390627149809146932481679413127046419012555098367968015347503941766990314502862835670247121232101064662583821959960000298839572875213927003220561516408407955658742994038447320949131630367059876404322854126158068977880770026746584564920846547001350047570637747813803171777755555504730878376061741108177367286448009899473593050066304975180412729297206323434079071767260464176695969742358829957337540205083067661509610783219037081604860013252195989949666644964921869518146545947270007857034286030002901988079045542750589571823915421988036607305667506061607838634921890660262852586365435927222801798252174888342926192279596408961935951358027531657564298874592837238862104106222628852211747511076599930073634461141597511743590075992802567993038547789326835686450198058000011352558027859107197863325588336185155938677750078328668189922623932875067979869773637427030400826790863146653296566121658836435964945126493594171482260483687912986140140224195536957662962901795270270466613950308973994356188396688353800435312063160510179419827583185029110924419905650265310764697607317631876669681351742926715168136925152500492886202669383394972747558406915556860154809082314592777000647860538768947698906983257268956592010985081175491952328550067392455116938374823611912780268496091294677385072680433905623181627117909146919224029321193309536321011477252561457787038585815032770551070530895199746912994552843378778700811312419284116101997238075637135462528839211787605810463283519117778662237163309582677422823993570260197052994345369832038760787586993813996326871724121953842873255241463769027655464482236752873069217637690800267709064314057340113141461225383922796135154531784541473430505413707687591541918243682109117836083734320130246551339793495494831119557515912786577356909613624895022444961556489706446519966948213380496681324015101572535158795483708872742355051088827927176204771526250397101950679020304342233531951714713482621550502242787378085837284520647685267656997292982406145879670380801646482032408974269734231058321998891484743422049860343418411291949995334101317010078345109562327121668664470563011369261061557875131861089086149077254127926281328320802694458325665975434291471328935113928416380613668125185536393236614818526125758070984732426201013416332493282574855673897745097313119287981828683165398403607086153033265558467676177518560683518062093393256634988394704344264287104349872214538682836089980525340263790149457885357379107748295736057203033828246446789654046884831366178549391025936821177981581826982760713274763763262673175456478852753336978711324995671332672525984711991011063165191808108108912775620409563212932827003110425017727802315824002995670903578225946960963682247089671508857215966132131662367268994851150663807076841794829634086282187524795100060445132701956268892241876532517690439584986206803978056557395767775997851501169689119782046505128545070034960148641461218213591054056744578176411238931591116890991851902755175702851347298401390649325542780899633525315103373240762500917607033379666368041739003730217582349417705849217373235400114563860507397633824223109324529050441220852157400781539186549050086529774396606103493740764086853403929695966124492591256114587579039512561602681972794422021149774707548458837951664666911173171105327579690014772503613595444460572810819777710543970097620067133996194746793841130290475135504269614259761507303783418976119322516928981923928727177253698640453389606740761419184497152345401105063268837258893785918564444498111650143396690531704186527233749777708842401391440089678976027650460936200413434893604728384165824487651891300273451939366175787124851225962028174604845160253284070865730593384990301644990338309150805406498207429858067838979441348026409775101652747949901991361711188215376116019647755653513676897996582334296351799583591077982567576271981693239149906343697682256707939196859830867922712707358628903830343092909425516757413439256047133017837003027430840062085038096,148051954386430699786401319124044150070743470781965169772071517480102564181738799686077203092147081832868649146099125503940636490588291104238503183531479397550406266554060509022453347190814218183569949372752104958629944286696183274864974965898650347072569597681157355875230081844346798001473681613116181236376630874428595032706262556936406002593279727374519101922990065970854688991343795843212371187953394212118437045280001956995393702955324075052985855703614364689862636221197224742772670675043670545252107929072009286633916169908180501924144132145218306659549305323776520995135161656281582430074594304861691641482009832803793861170660849229470927687619046219897581591432095251666674092550113442077662481362982057333000522013791983200412633207159939579121673951608161743826337993741719762750898365466111055713408390775395798210214828270317144287802942585524127164097517454900169951859036602378983763182787987214409644181279098025301492346529329097947182633901959392440798895491214670706724503678677023370044426013518403903049337351439401040,[⟨8,-2,0,23⟩,⟨8,-2,1,18⟩,⟨8,-2,2,23⟩,⟨8,-2,3,19⟩,⟨8,-2,4,22⟩,⟨8,-2,5,21⟩,⟨8,-2,6,20⟩,⟨8,-2,7,20⟩,⟨8,-2,8,21⟩,⟨9,-2,0,24⟩,⟨9,-2,1,19⟩,⟨9,-2,2,24⟩,⟨9,-2,3,20⟩,⟨9,-2,4,23⟩,⟨9,-2,5,22⟩,⟨9,-2,6,21⟩,⟨9,-2,7,21⟩,⟨9,-2,8,22⟩,⟨10,-2,0,25⟩,⟨10,-2,1,20⟩,⟨10,-2,2,25⟩,⟨10,-2,3,21⟩,⟨10,-2,4,24⟩,⟨10,-2,5,23⟩,⟨10,-2,6,22⟩,⟨10,-2,7,22⟩,⟨10,-2,8,23⟩,⟨11,-3,0,32⟩,⟨11,-3,1,27⟩,⟨11,-3,2,32⟩,⟨11,-3,3,28⟩,⟨11,-3,4,31⟩,⟨11,-3,5,30⟩,⟨11,-3,6,29⟩,⟨11,-3,7,29⟩,⟨11,-3,8,30⟩,⟨12,-3,0,33⟩,⟨12,-3,1,28⟩,⟨12,-3,2,33⟩,⟨12,-3,3,29⟩,⟨12,-3,4,32⟩,⟨12,-3,5,31⟩,⟨12,-3,6,30⟩,⟨12,-3,7,30⟩,⟨12,-3,8,31⟩,⟨13,-3,0,34⟩,⟨13,-3,1,29⟩,⟨13,-3,2,34⟩,⟨13,-3,3,30⟩,⟨13,-3,4,33⟩,⟨13,-3,5,32⟩,⟨13,-3,6,31⟩,⟨13,-3,7,31⟩,⟨13,-3,8,32⟩]⟩,
⟨2,3,0,2,1,[(1,-2,1),(0,3,1)],1,-2,1,3,0,3,1,3,3,9,3,1,252743061174090902594411569849492805646790384281765252210029857895090088015084401782744356208167310019187458993124253546593307341058970989086356162927698494655400738309327058366925710116148051974390821146910822127102962507765383762596947485224298065373167508265285449920774788104113388061142417582149994101821707158497067741356650270274219332903229746590504135311623445165421738724469934474977724198247374378643624378972123667600117592772487783349008249330106308847515539978815295959981057679415069499363121608057194008933338011148452006917125964945847565492890392178343460277031835472740546404887151959778915518821647219489622609282112305459477120684559864106886607310430631391052336006074221429336902899096094699444336717052235912177428698359723198891815182743888431298940909023946425545298226526912687891579500331538357921025436517651050648476967845761628098928180030513048881397442006918255778571103745839489847777341171882541374517030779626879745153779388840887720660992488026971828185728511751885677326619688648140873455498729438802876179632985704288355354441060440996330477153774544577016664737523004358257935027440173480263607694365126212563463558900880151104864145035061328593610588805265812206825401622922828556763649874520263712137470409623310094315004443188419127851137854736276986046225047717330573702380504947861735943721752139059849171612276401399936875262549305082176488868488915793487877683182216077271602072124076997737150019838230144017770380752701975756764189881714560559532278412762328830535747956027496790784356741414119237779629506695151659726462348443223827077128657446797039331393550963058696064336483729388457454597750483358106705484737077813818540021097821091097143296669788090778156148839657285718799978884169889558541582852983198029831644602862128194036842767716203783589683281781631294645664737345545583746436216708441057357011922608911417711811766541142254251481749419746086140291005110013862760949210978427966120952335656310363497170579571422752182738488833665721323415788462552804612903531742994974873057434383467445846328459836191514243249253379690892174652576115647545436162297905083338691878357162926550228725793144447138869937450500282123328888436573495957127109643563704907439378615002431737332997684662201089374561383999931824233987280884736503704764542459554341912840707900611793462060903779537519206843183287018287626003712939328672745973074899224344724478784632392147608574287595705931526212314373210217857455373898047606929123585065739503530504918631148304293700803381375842104731871744778247,9586231815763935740255971685996563069229642871002656663535120364095270419862205131813587587778760450126027375257106473065085275502640453797163183261551040341292627809009789592470629611883973309538749288370783183431337463856772145073642652223493377458788596872863193030219345749594652422896674647688806962950459524367593767294378964527849525474671127088062123697945599806950200634269494140125553846529123998026191202495577605151647075231690127713349371319864602018099086472418480575174793207998069856393382003713227579399,[⟨3,1,0,6⟩,⟨3,1,1,12⟩,⟨3,1,2,8⟩,⟨3,1,3,11⟩,⟨3,1,4,9⟩,⟨3,1,5,9⟩,⟨3,1,6,11⟩,⟨3,1,7,10⟩,⟨3,1,8,10⟩,⟨4,1,0,7⟩,⟨4,1,1,13⟩,⟨4,1,2,9⟩,⟨4,1,3,12⟩,⟨4,1,4,10⟩,⟨4,1,5,10⟩,⟨4,1,6,12⟩,⟨4,1,7,11⟩,⟨4,1,8,11⟩,⟨5,1,0,8⟩,⟨5,1,1,14⟩,⟨5,1,2,10⟩,⟨5,1,3,13⟩,⟨5,1,4,11⟩,⟨5,1,5,11⟩,⟨5,1,6,13⟩,⟨5,1,7,12⟩,⟨5,1,8,12⟩]⟩,
⟨0,0,0,0,0,[(1,3,1),(-1,2,1),(-1,-3,-1),(1,-2,-4)],0,0,0,0,0,0,0,0,0,0,0,0,711530749509061284630417736086890117200758090689568941695532308420370301017997772035957277440401732625640405558890867317221538418943041276264969263419658541293715324996062461978491130996925338474129874213208072,11211794939227374596335855140951241799254346,[⟨-2,1,0,5⟩,⟨-2,1,1,12⟩,⟨-2,1,2,5⟩,⟨-2,1,3,11⟩,⟨-2,1,4,6⟩,⟨-2,1,5,7⟩,⟨-2,1,6,10⟩,⟨-2,1,7,9⟩,⟨-2,1,8,8⟩]⟩,
⟨1,2,1,0,0,[(1,3,2),(-1,2,1),(1,-2,-4)],1,3,2,5,0,0,0,0,9,0,0,0,1233316298128939124534462206548171328755835157792573672903689220149536281762665482586291287510477970222392313284598748235752936575526481814503838896561279892659493366755709489854023457325822964406952627753268554321691446110991294175371718740419903833546525187378248071353410271590926891819943218061243538614015299338709353501365553827714648678557670154671130182774167965444321396612989671206736688526819888095593172019003962261568521392863542834324965485262498514833348481330161576219890438323327667069447966270102672852428122088679685413352361953431271102562655583690561742785934629824993859562161392850444480757829141700077960167259852139475681181349521297557051109676232063111765880696262789169449212599335249056962958355701434510733487041144026634247542270268871820845627561056369842171337730240238937003397262778897985851111493149491144006398077155011705165648566184491786799209488961403920548389494379170093083410632589903350610293075479778268089842667430411198465978827361188398343105258157544157081126425142684508968590194626400507608249096763039606422821445404678319891498426633993132020979226640406576368163005490823096581634869700110385616269370118795026667581447086100466924651924290824362117530128868806996259918344541783237670066241637515701221492289990665326538983332376423630394940581966873147343016034266730039871541110502002693669521675216795068644413740798897920155071171917210664158324579928085141383052116739789648026175459832195417038435561225782109922005450982252074788573754188412355707172048720517383682129449960345954326987223150086591383524791625526631248080708900731739632050380671892553021692043041468348541767449429089192010866408835698340994850744691031973908,31562064690757632100223791900023111093739474301199000541623456217762139333400311113277931935933662889056031952119731325131101632601999068258779432231063575665409180575174760138579275585765660490640138076752980452763971582207817636961650194523788125949607297475634310245827117770809089127997389723305828128870365316633522199313619992008909288456810,[⟨-1,1,0,4⟩,⟨-1,1,1,12⟩,⟨-1,1,2,5⟩,⟨-1,1,3,11⟩,⟨-1,1,4,6⟩,⟨-1,1,5,7⟩,⟨-1,1,6,10⟩,⟨-1,1,7,9⟩,⟨-1,1,8,8⟩,⟨0,1,0,4⟩,⟨0,1,1,12⟩,⟨0,1,2,5⟩,⟨0,1,3,11⟩,⟨0,1,4,6⟩,⟨0,1,5,7⟩,⟨0,1,6,10⟩,⟨0,1,7,9⟩,⟨0,1,8,8⟩,⟨0,2,0,13⟩,⟨0,2,1,21⟩,⟨0,2,2,14⟩,⟨0,2,3,20⟩,⟨0,2,4,15⟩,⟨0,2,5,16⟩,⟨0,2,6,19⟩,⟨0,2,7,18⟩,⟨0,2,8,17⟩,⟨1,1,0,4⟩,⟨1,1,1,12⟩,⟨1,1,2,6⟩,⟨1,1,3,11⟩,⟨1,1,4,7⟩,⟨1,1,5,7⟩,⟨1,1,6,10⟩,⟨1,1,7,9⟩,⟨1,1,8,8⟩]⟩,
⟨1,-3,1,0,0,[(-1,2,5),(1,3,1),(-1,-3,-1)],-1,2,5,5,0,0,0,0,9,0,0,0,15079300254183164222135823202599493545148405261743395591773145543839047112525722327513077541959305389616278401007184448857769671452612814120314146244429232609691170196681410809860851994301394020677407015100591180689027640352217344057351280041105038247612775826378895229148690557205478462466169446762120275446706442481238759335634297175040072930689419211653550497148774884068812369228002088123488562465517847004815055462409,250046549778165569576641095575217891974010672717815669069467967318793189146505317663354,[⟨-5,2,0,14⟩,⟨-5,2,1,21⟩,⟨-5,2,2,14⟩,⟨-5,2,3,20⟩,⟨-5,2,4,15⟩,⟨-5,2,5,16⟩,⟨-5,2,6,19⟩,⟨-5,2,7,18⟩,⟨-5,2,8,17⟩]⟩,
⟨2,2,1,-3,1,[(1,3,2),(-1,2,5)],1,3,2,5,-1,2,5,5,9,9,1,1,30183410557736869393622705876631406328144810423486455317799680777377263599324780606953908857520351054228482447770588673268168120020496179836756142093786500968251353337274429982473421577378017456676001862628742307543802470105652820336728559996043788234938062616378929699107406333319986632494797439645628216643763767017383211743504374874394702709357892903322311021652254213897289794151777054402700333348239146346818117598228294031617705582193036521653107542065079681014890127716053081585849406392051672483031586530546046006575213719560076850088816612787746436047298995465639806278832718567445483033546048520712035812889157992472818404013283983213671517914794990954298597757484574178819206357437354188517060472410885469389175323356131951967858836330841358931913909517113814774884480605273167382241985546988754402675084549161240311718188632472146321556041004102891923357152021295160983014864699852149141479829193127682390678047046462893742973768415204363575101248633901669571413350730999993879438559875158954936977684279753386311697750689063657357007793416777532495872979600466142725713064168115112264044492360180954048645460802107940082384226844472707519298496407607717226936442237785299948887115900064023438940335537476453920058119291117823883989779772423388719597033328372030139356296835816332439667080320330752408604976334553142091321426460218070939469210491729648214717945613546271681168736899933636154664443377286100623542860173241738430366089220925068775766196668528986216640409126018337216430554153209698457351390615343088624671928223204286241111402156999381181580550112253508311996699384322301909324185146870856477969783898925927323533636975400528124333146406257474104446512860287601602912047182075006390875181805751048803158194733380702240029319785663521688129233423970832711150454889636983469660860969793672268039571834751657510723407321379726572590253543040481433178288248029040964017715322820008385301834695818547879133961512174365839768294454429220789858105399421491733904725965338243713306780540370485468141104715144958409631464399383361605854681498865101938544833563636266725372467463254502040737162452773289895700771698129642010634058728559561202756181249479368536410875474386263621644231839225285293937273658011027646689292254529400594919808555804577732148762320730430689555916181218656345227003352957867278635721425368309844411369156181664135529101980646124802985122136926899205898143713908836293840606865101661336551444862687463718855000700369245933558014136640929881166366570463810587702767587913097247057860334707627477871566880764265548182792892713182631219533491041385076522910056892910599045068236254744147410334001921882809032594837128219460239494286059484054696094839804683725377985132278260479097927887429780757092845052728377790067657722134477299660448506969002118511904924886184583728447613967954266746628253185103975197063986360800719626073865623664413575535895858484905598014846308534349849648147117196854691601821505226565687966224762478255990856670694293577961230089487104108664266462990096443893900940706838440730836683871808776483692810692265108102494307029760266282363460036638127921045357378306850989171297770248116421756827232958522586223231114857990269271610110256839930414217683646699270965776833864097074156560579728315742567409835891021185506937910406159406002341161474955195608115056275493148055005838499926846909365508228700254892408031883992227871197526206561920885668836825982829990621233229241464323986838724806169404235235448519414847911101541623731326934883196461997928816487171192778500753364429390263091269516604941363120115874180681751952615069695692309641109220216334112058503436621569979846101323009207158424564689921578153010369158608280779839164479989480204525159982154597836632907081207657932082003759838526199541374599159929524438382729328945294930858102061991495416274122886215591013770263220510812422042857454076632593214985539129276574042765791202679723077485896130039117653938272590533780019227130928785309797424066725458279506127398169071404013415759128055072639455821995572910371509697452883230048626379111859100340206548295434410125365808993545999757659017287017337405982966587385096402253270943309635795106244460825357857481333540382457595845507477002886725689366,481622528657724287248984119375360674424329258596957390807572924838521818167312413129836496784067279735829076581472251848802944366870140358379301085888012592736828287195866604180320436938367351287527930314262842103943947593865008026473590570197204499478140857629758539168731514732159992110226498854524816988452554108795154638293311691266022587855716727174254911546725939481715927361658163603018531119638535888318419350913241388637035547752747974750149263947363681999477163670856235102263027480908558187798223851410131477176508059171732648921912706245039211046532435880457471016907587692777005127887716170852005288198587319269194072074842692118017292619061942849793947144664084954454666343120180594739463416565045123512687339091915916196076669926799437794573694737665852309563614165291338099682156872190720835481511375956522817169685095655091335593946851660833811284024,[⟨-4,2,0,13⟩,⟨-4,2,1,21⟩,⟨-4,2,2,14⟩,⟨-4,2,3,20⟩,⟨-4,2,4,15⟩,⟨-4,2,5,16⟩,⟨-4,2,6,19⟩,⟨-4,2,7,18⟩,⟨-4,2,8,17⟩,⟨-3,2,0,13⟩,⟨-3,2,1,21⟩,⟨-3,2,2,14⟩,⟨-3,2,3,20⟩,⟨-3,2,4,15⟩,⟨-3,2,5,16⟩,⟨-3,2,6,19⟩,⟨-3,2,7,18⟩,⟨-3,2,8,17⟩,⟨-3,3,0,22⟩,⟨-3,3,1,30⟩,⟨-3,3,2,23⟩,⟨-3,3,3,29⟩,⟨-3,3,4,24⟩,⟨-3,3,5,25⟩,⟨-3,3,6,28⟩,⟨-3,3,7,27⟩,⟨-3,3,8,26⟩,⟨-2,2,0,13⟩,⟨-2,2,1,21⟩,⟨-2,2,2,14⟩,⟨-2,2,3,20⟩,⟨-2,2,4,15⟩,⟨-2,2,5,16⟩,⟨-2,2,6,19⟩,⟨-2,2,7,18⟩,⟨-2,2,8,17⟩,⟨-1,2,0,13⟩,⟨-1,2,1,21⟩,⟨-1,2,2,14⟩,⟨-1,2,3,20⟩,⟨-1,2,4,15⟩,⟨-1,2,5,16⟩,⟨-1,2,6,19⟩,⟨-1,2,7,18⟩,⟨-1,2,8,17⟩]⟩,
⟨0,0,0,0,0,[(0,3,1),(-1,-3,1),(0,-3,-3),(1,3,-1)],0,0,0,0,0,0,0,0,0,0,0,0,678137138609309753791643830869470669389008296771555297490333318143393503907774927553000696087372283006579554451944045975250926514400214658114640322725051893543503887667890152949747029272215145366206219507941978,5632440261728624996266782215838331781530219,[⟨-4,1,0,7⟩,⟨-4,1,1,12⟩,⟨-4,1,2,7⟩,⟨-4,1,3,11⟩,⟨-4,1,4,8⟩,⟨-4,1,5,9⟩,⟨-4,1,6,10⟩,⟨-4,1,7,10⟩,⟨-4,1,8,9⟩]⟩,
⟨1,-3,1,0,0,[(0,3,4),(-1,-3,1),(1,3,-1)],0,3,4,3,0,0,0,0,9,0,0,0,14322632856622693105933385142717432600052842001153673644914211699661817149216538771189562928620919498791277969207947212764356508791693572922027762242357547667138129501546556539424968759796781087262360032765692263867600273738862180496817462541437704003698423748627359918165517219581254911228448601950239796731351355545919654082116066159724862635043778019129066442838861896156473328502924703850488330762368027123744338829915,125615190849228152912941419454176972153498643527488742904578987830450940928274030346298,[⟨-7,2,0,16⟩,⟨-7,2,1,21⟩,⟨-7,2,2,16⟩,⟨-7,2,3,20⟩,⟨-7,2,4,17⟩,⟨-7,2,5,18⟩,⟨-7,2,6,19⟩,⟨-7,2,7,19⟩,⟨-7,2,8,18⟩]⟩,
⟨1,-3,0,0,0,[(-1,-3,2),(0,3,1),(0,-3,-3)],-1,-3,2,3,0,0,0,0,3,0,0,0,2987126002931564860720840243475839571993880863416300960558973900947833975344372649998432269491767015426242735309896998889012581217195512597820426283503391078425434110123068198112776091211532739478364498099993357538721921665774764706445901506670780383915488460472113721260975909467285485963028446778987194840205099012166239360091526262962927857970182704813123229713138805021407971737826575480117089121314569214243975433903130254448687786714824246629669983318532021428738246733676965185771607051791702306570329862721114393351782438778717619381006077381487190189811385944996190201603370515318286934899037214591384940180219234632163879262585937376939946448113903342200023767934061839029301565889223207305182013400721930602349016481274521082917547205879729054739762431200594242092059099520258024201096468473835530453969556572856814493362023144443335861836056898365729568542944251404166126587734280678286326007636389843417935345754427020382343081855460235821563717375021464695001291692848754215434843414336652155510762071360802666738988760611950541146908202164072726145685030081680140584896107328129572493333601228087237186792092170210945934566970886675764034299508017552261829725860048118009948175782026121052337933629110019806783227477845792397584810618723480518760546906,31100362960218374650101746228650517924011362117666462629907351550213912603513265502638150679972732482475489174829901647544208577269573928083450036083833284792921807068166854763612627735888674005841980725009607800945425407874665392497568065928391723790675690091,[⟨-7,1,0,10⟩,⟨-7,1,1,15⟩,⟨-7,1,2,10⟩,⟨-7,1,3,14⟩,⟨-7,1,4,11⟩,⟨-7,1,5,12⟩,⟨-7,1,6,13⟩,⟨-7,1,7,13⟩,⟨-7,1,8,12⟩,⟨-6,1,0,9⟩,⟨-6,1,1,14⟩,⟨-6,1,2,9⟩,⟨-6,1,3,13⟩,⟨-6,1,4,10⟩,⟨-6,1,5,11⟩,⟨-6,1,6,12⟩,⟨-6,1,7,12⟩,⟨-6,1,8,11⟩,⟨-5,1,0,8⟩,⟨-5,1,1,13⟩,⟨-5,1,2,8⟩,⟨-5,1,3,12⟩,⟨-5,1,4,9⟩,⟨-5,1,5,10⟩,⟨-5,1,6,11⟩,⟨-5,1,7,11⟩,⟨-5,1,8,10⟩]⟩,
⟨2,-3,1,-3,0,[(0,3,4),(-1,-3,2)],0,3,4,3,-1,-3,2,3,9,3,1,3,260095586562674165121230977271969712471258045717898469530035385072320730167739432249062486453303147865836765869546334189640364796235931112667133721650726186272176544994767169993709017214888300057626210862267849582265403765697468318231354991568889913659225450224518376820474917488228201112410177110171306357128241714368957386558821314552879240481690238904952219620818452160981399486520354161187483589589938982619580587179500788267458137277612504448184169493854178860108829460877001953908582920822338216112842639873933082083623387064651725421335837503359065043256757726216680880090672858803214461574751960892222708044585440925103868281040422675428894120985478281135147257985442039154869452458292000389776234186314352496054859578375729234042304739634986971790343104914281700295597012310769734811317451782791100439949981092154233598361026011065986328443071874496283759949651862117298879265264702977447806460684973397193816288601970880254955863287669560742775364900726019014071674630996237905121513277761105285463352589104453203471737425518785368279742174397070906229016023008190484679720771450165029372656832161378656347631506742411457309971325200507645583312633921673563896030801389827155930957281825872214407077904322707070125034155172822410984109540687987674454271695458538413735975493810841305080701322230569582208726601569289895534207158826033468410526387343699460663759793150460335783101464769863218808638005457204037371880494573408778259787948093081652040695464317176363471717940001448980803734893553300204197374776928346197982301518394569469835589750309506771580738067813379647665986704302150211865149720474006159141918308543950799187803597757399289415729171822785178200657636200949062873215874908422029441099623541590612608826261031948745084036677528733896584732105751171935326949888685446157880072755426174783118559930465494508198047429348262080012113285716209548369302893014612308314682069802324351216656860933848107114972485359815487180833709302467492553101368980220006537050047297060663598779719524880896852297899086542875510386875277869848534412723607599624495969741574109030155731442729577570329483472989876010229616355082225380018961020686102614433153448064726574540317953216316510060449926070453081480787475336917949680917774028407539513541121955460565661608876221572944893594518833161907266067544340053131946746751416328343342618259640033646219087768090701776530695163177455321664210241415796116485206011120347163938844163574733449096245037948450548572961217077940562363369105472430357003893798862335609000924325650063963,3825673660839046196447531302741685008879862416552517468776907012162768016041896396400704511795766456762604455234560797803454437775295846415813678870823273686631748912888194944515242160817929468568531026404977323374095614690048129051762648335903343277749401826026016163786691968344849339555692000614868360582233402603540350159333334553903117879130077938877309262570432623362597067639832884809642597469660195034939444628011111990179598478878004180853635916202244413917731584744510054729496828978454148454114314616991072314,[⟨-10,2,0,19⟩,⟨-10,2,1,24⟩,⟨-10,2,2,19⟩,⟨-10,2,3,23⟩,⟨-10,2,4,20⟩,⟨-10,2,5,21⟩,⟨-10,2,6,22⟩,⟨-10,2,7,22⟩,⟨-10,2,8,21⟩,⟨-9,2,0,18⟩,⟨-9,2,1,23⟩,⟨-9,2,2,18⟩,⟨-9,2,3,22⟩,⟨-9,2,4,19⟩,⟨-9,2,5,20⟩,⟨-9,2,6,21⟩,⟨-9,2,7,21⟩,⟨-9,2,8,20⟩,⟨-8,2,0,17⟩,⟨-8,2,1,22⟩,⟨-8,2,2,17⟩,⟨-8,2,3,21⟩,⟨-8,2,4,18⟩,⟨-8,2,5,19⟩,⟨-8,2,6,20⟩,⟨-8,2,7,20⟩,⟨-8,2,8,19⟩]⟩,
⟨0,0,0,0,0,[(-2,4,1),(0,-3,1),(2,-4,-2),(0,3,-3)],0,0,0,0,0,0,0,0,0,0,0,0,660155963509452171027779943369546260973952386854516192547351022251114338667659253135082150919297530588327242654073083679469017199644518905025377329261471024176250212226387579224683462835688555045131477314675293,5651836045743638538333934616113765822382749,[⟨-3,-1,0,14⟩,⟨-3,-1,1,8⟩,⟨-3,-1,2,13⟩,⟨-3,-1,3,9⟩,⟨-3,-1,4,12⟩,⟨-3,-1,5,11⟩,⟨-3,-1,6,9⟩,⟨-3,-1,7,10⟩,⟨-3,-1,8,10⟩]⟩,
⟨1,-3,0,0,0,[(-2,4,3),(0,-3,1),(0,3,-3)],-2,4,3,6,0,0,0,0,3,0,0,0,3018905259585845954932456839591668903503628269310292084554304663085158495107722414623982738762859318826830332981888471101022139469541835412905287557162699288011155984972558654263933261874636230316876684564947999626745463391758576250556491757308390302753199965068339515598583160947097976981525302848023956815424104561216204574665447128017513154457634265230424317472334469552187109651492667591630253056411650791965462776225712074856067228368939658686427588200507659748111769223960741432922217189886147592258409181550876606220889896730119354008561801033417155695392343662141165719910771210845863953620627699513789705124995475802164207763401938039238429464745899379019284910389066399820466243236969210130751810054401213705873388693056534006168461728477318848493299805513801156561734660058683361089460832494806345541356874420678762677090014329202960486301353947470794900430865631545997559679367562722431552126832741003506562359501961048934068897244644812916748896442401317976358814511818099642304512068174483605435752922493241228331794943488433210765512457017731822625823915917562312969457611606705720999186116482729294882500705442223464303272329117922752994409647016423036434227397535237580495450437467265787871392127712028819680938717287975801032337606246030382702764637,31226115814519662734700030570470165104133921782444296533771242377645573414370818208629050600315346320727965374555416198346087101417905135641947182751742448877362881166289193762190755036739237725062540080615825703631075994328765241046717637185203495921902240413,[⟨-6,-1,0,17⟩,⟨-6,-1,1,11⟩,⟨-6,-1,2,15⟩,⟨-6,-1,3,12⟩,⟨-6,-1,4,14⟩,⟨-6,-1,5,14⟩,⟨-6,-1,6,12⟩,⟨-6,-1,7,13⟩,⟨-6,-1,8,13⟩,⟨-5,-1,0,16⟩,⟨-5,-1,1,10⟩,⟨-5,-1,2,14⟩,⟨-5,-1,3,11⟩,⟨-5,-1,4,13⟩,⟨-5,-1,5,13⟩,⟨-5,-1,6,11⟩,⟨-5,-1,7,12⟩,⟨-5,-1,8,12⟩,⟨-4,-1,0,15⟩,⟨-4,-1,1,9⟩,⟨-4,-1,2,13⟩,⟨-4,-1,3,10⟩,⟨-4,-1,4,12⟩,⟨-4,-1,5,12⟩,⟨-4,-1,6,10⟩,⟨-4,-1,7,11⟩,⟨-4,-1,8,11⟩]⟩,
⟨1,-4,-2,0,0,[(0,-3,4),(-2,4,1),(2,-4,-2)],0,-3,4,6,0,0,0,0,18,0,0,0,13064221672273289556695258801949306035890959402291709627640864461624435771119880712205609641330907260287052257381752887280471207989765089683398162016995411278104466341446119182422280864597112994044187940582481561003155622131522573508473133260712824883312839064800063732238833756242826445091510163700671517075858539879611683185503873395866266014141364353536268009789396060104967572385821035279234611659666612666687913473744678136759874012706814557178032082142890119836793219501494878989384494591743145096229832575544098542576888266908101727033232483549920734567568762989180488977376432463075862155696406137490338254600003932855326895972208111160020631671895610950146882612611054532129641394768028024844778079170654310827948939535306091911510678475793093653720120920746196109236662154213832743196743018244930301769816633118584766409831894949290591,63773390159339132861167187881138057051976754080019165028086186127679510700117554038948715238103795891632881267963853376845779688562361343580736199073862735351441723941143199,[⟨-7,-3,0,32⟩,⟨-7,-3,1,26⟩,⟨-7,-3,2,31⟩,⟨-7,-3,3,27⟩,⟨-7,-3,4,30⟩,⟨-7,-3,5,29⟩,⟨-7,-3,6,27⟩,⟨-7,-3,7,28⟩,⟨-7,-3,8,28⟩,⟨-5,-2,0,23⟩,⟨-5,-2,1,17⟩,⟨-5,-2,2,22⟩,⟨-5,-2,3,18⟩,⟨-5,-2,4,21⟩,⟨-5,-2,5,20⟩,⟨-5,-2,6,18⟩,⟨-5,-2,7,19⟩,⟨-5,-2,8,19⟩]⟩,
⟨2,-3,0,-4,-2,[(-2,4,3),(0,-3,4)],-2,4,3,6,0,-3,4,6,3,18,6,1,7963037676505768731035323630563734370602712789159898631082471908091304562339534776435303648197796346901480443723087870102711701721515675824189412673246685705573692962270428715891227309495341276514094341645629032899249855190215638415970838168930145071673976926850267515750268315927751284648935061915807330222417151743738464069567913181823033880002710610010264269667819778951148773555837907815760307810458099507138841837682667014776609902639664691168713451387353804916982361281915420737000980507049581520743107551205563535240970947999617950976593608581632883038368161962956502605447424150187063583642821946448935770260176504825452692684345275433728349056281222110150200623070395236881112550462316410511355070191821117005787833898377645606115601437266922667460991767508295348977260520666491637214002585608713059500631391956986589962082653679370640841715228788267336881106589843985106386315096003511851312736274409893208230367393864941231321965836544867874206016066413667667608469893300975693184317152079631256796502854420552633169563015943085937109601918401542532442816477750026431079178388399573429266888372871769716310273535786484857927107213325383416319174961210214045789862912842299816685138958828019004801661301293636036833669862954182540946068099680504793230743973374308463717038170553875780087961100635101820984558719080291474580227025781010380812746037140433266259075764434959018591334926683825924889594226287712480673989781944247827510734681065453351623906197051921725825262405888948940565660846217918724062059347449392230450873674848225046371214978416786977289913258140247679486524990697047823137725904830047159851147365070013942280052298956160248133194803498845676605005792269814243269897520031435501403830011432247509901751979991313694240301146535657593840527001804025287613604521523589040374503331274183362479907183935890874759187073192171011937745331535403391333428980292651648224177578535444555070416885271325122655313362287879858210862428791295734539352806764502202723964035176535065305079994838467132922447646535495225436277549602535167585705824761903858329131653058974349731378796741791254896861040985851091402488953476946176874141775350424499121870479109411655404045512984173152793435295239984055723551376685566830723240017819517931037281651366758996691677012393008921334699076368480176392058474207080210249968149290783526800468949350399633483144156939224406383435646432823985820871215361551226017480310030361375288736282251469264141678743628702015625029189843790638188480952429316900221813630450424715091124723762499952341988588797115052270679717977874265737225329708561401642246398692492968643337300368268996545376482956399116762266377066539779572842616429008717585828645917043022821370588044571877515911673584660268257846954092021763351531529476383248648081639000709672081679357204436350943407204203474896526489670094863669768441427357876738364677602829285663797714994681303800677311902329924360400833434301507318907756901414619900804997527494283718254046035221344534326684339560914666316823403698853396005133768446024570824538301345120293069200471832417405771986257020824183245651562719143169880516148475923449997617175172337529882354213759685971127938492404214204569136114224531356744528463927819513778101086699518013023045975182021725967525000411602114864406013936953629039014096712225601839601288129057285695624902737340089599968107365463040398771116311831499560525986769322501475606624240511217580278097933419177502219523881469078229486244882058667151556217627068171456584246516565422699432139558837116229172098974759971979476085520623661220209868860509059865793070028827823752568104418683979795487652574540045441630185792977865057012492484595832653230154556418393858047182251160054780107139750908977852714951109237258576201769338603853759096766518381829374430356822053311244044774070592864853978361526122653796037088555538059237942301265113638806555109627714655334596501927799867549388023634498648402087501046812564285905840714093292397152767223362586894312999334557665505407433448681761942261348262031134846261051475382740877949922271326338259525795920648290981096814313177870194675842939434013433880134939722491904866693872866425581124511181944266023599571065628838814682754993538446696422259283366333217825477476265930919375689452475450717651581394114047141268906435919704691555875304919694938970932741175605543294982780551722800803226659065610275061345745878439501890204083382162256241600971120724622649061874228543706431816294434315595008208127413795000880036997097414231130891420975542721422266387780642396027288375292227404800095317563209667811916905269210806603583348545524882724063492453225739389922536695430230590966137476862083044520371440226733846471002421830083553149082845929664242715219898605107941849947170897110174844479741955965910952152673455592452350660583199298622241872016246493451908483085014892207525688565738966063981888481096011346433574872138357176487512532114245447845815273675689189733820022574701198445183088095815027011716028183181752739729704139374285078795865817208928589026990298091258072721085241279696601866847,61136980468754119956655109710114278277108536922529303736714063427308909787571884474072171955005640493820121832927544855346725364710940281176194970913932229136286694409021839417471619120431640177312046797564288215943512659596567485692924425001629009048370919420101162611295812050286091402327701272546389960913725422410987062674806609666120934643394204305383437044813465549506557039886641723014087557951250340593321335471612940997243489511581967939455322418579403445542059758747764504019118411934853196000571816675881295976212384817253597246957423371066239438431490443660399769221228623015046765363447102756685246417490028545051046890519566414100126443844090246073910310324269178663631258704818748003734848296651651762502916511620928545998968304825749851419699216752518600687672153311711248997020945004926561918677822572509734913238006607881141690350168129700029635109176973237514624874748130161613534295371705523001771612642457475459858540612376848387685940101938535790370255227346543586444857787242618344541081255068913819437471099430847135,[⟨-10,-3,0,35⟩,⟨-10,-3,1,29⟩,⟨-10,-3,2,33⟩,⟨-10,-3,3,30⟩,⟨-10,-3,4,32⟩,⟨-10,-3,5,32⟩,⟨-10,-3,6,30⟩,⟨-10,-3,7,31⟩,⟨-10,-3,8,31⟩,⟨-9,-3,0,34⟩,⟨-9,-3,1,28⟩,⟨-9,-3,2,32⟩,⟨-9,-3,3,29⟩,⟨-9,-3,4,31⟩,⟨-9,-3,5,31⟩,⟨-9,-3,6,29⟩,⟨-9,-3,7,30⟩,⟨-9,-3,8,30⟩,⟨-8,-3,0,33⟩,⟨-8,-3,1,27⟩,⟨-8,-3,2,31⟩,⟨-8,-3,3,28⟩,⟨-8,-3,4,30⟩,⟨-8,-3,5,30⟩,⟨-8,-3,6,28⟩,⟨-8,-3,7,29⟩,⟨-8,-3,8,29⟩,⟨-8,-2,0,26⟩,⟨-8,-2,1,20⟩,⟨-8,-2,2,24⟩,⟨-8,-2,3,21⟩,⟨-8,-2,4,23⟩,⟨-8,-2,5,23⟩,⟨-8,-2,6,21⟩,⟨-8,-2,7,22⟩,⟨-8,-2,8,22⟩,⟨-7,-2,0,25⟩,⟨-7,-2,1,19⟩,⟨-7,-2,2,23⟩,⟨-7,-2,3,20⟩,⟨-7,-2,4,22⟩,⟨-7,-2,5,22⟩,⟨-7,-2,6,20⟩,⟨-7,-2,7,21⟩,⟨-7,-2,8,21⟩,⟨-6,-2,0,24⟩,⟨-6,-2,1,18⟩,⟨-6,-2,2,22⟩,⟨-6,-2,3,19⟩,⟨-6,-2,4,21⟩,⟨-6,-2,5,21⟩,⟨-6,-2,6,19⟩,⟨-6,-2,7,20⟩,⟨-6,-2,8,20⟩]⟩]

def cfg : GalCert.Cfg 9 := ⟨adj, (0, 0, 7), 18, regsData, 0, 7⟩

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
theorem hV : cfg.vbound 50 = true := by decide +kernel

theorem hball : ∀ n, ball n = GalCert.ball cfg.adj cfg.x0 n
  | 0 => rfl
  | n + 1 => by rw [ball, GalCert.ball, hball n]; rfl

theorem ha (n : ℕ) (hn : 1 ≤ n) : a n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a, hball, hball]
  exact GalCert.Cfg.card_step hc k

set_option maxRecDepth 100000 in
def Avals : List ℕ := [1,6,12,17,21,25,29,34,40,46,52,58,63,67,71,75,80,86,92,98,104,109,113,117,121,126,132,138,144,150,155,159,163,167,172,178,184,190,196,201,205,209,213,218,224,230,236,242,247,251,255,259,264,270,276,282,288,293,297,301,305,310,316,322,328,334,339,343,347,351,356,362,368,374,380,385,389,393,397,402,408,414,420,426,431,435,439,443,448,454,460,466,472,477,481,485,489,494]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA0 : (List.range' 0 4).map cfg.Af = [1,6,12,17] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA1 : (List.range' 4 4).map cfg.Af = [21,25,29,34] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA2 : (List.range' 8 4).map cfg.Af = [40,46,52,58] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA3 : (List.range' 12 4).map cfg.Af = [63,67,71,75] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA4 : (List.range' 16 4).map cfg.Af = [80,86,92,98] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA5 : (List.range' 20 4).map cfg.Af = [104,109,113,117] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA6 : (List.range' 24 4).map cfg.Af = [121,126,132,138] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA7 : (List.range' 28 4).map cfg.Af = [144,150,155,159] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA8 : (List.range' 32 4).map cfg.Af = [163,167,172,178] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA9 : (List.range' 36 4).map cfg.Af = [184,190,196,201] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA10 : (List.range' 40 4).map cfg.Af = [205,209,213,218] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA11 : (List.range' 44 4).map cfg.Af = [224,230,236,242] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA12 : (List.range' 48 4).map cfg.Af = [247,251,255,259] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA13 : (List.range' 52 4).map cfg.Af = [264,270,276,282] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA14 : (List.range' 56 4).map cfg.Af = [288,293,297,301] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA15 : (List.range' 60 4).map cfg.Af = [305,310,316,322] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA16 : (List.range' 64 4).map cfg.Af = [328,334,339,343] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA17 : (List.range' 68 4).map cfg.Af = [347,351,356,362] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA18 : (List.range' 72 4).map cfg.Af = [368,374,380,385] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA19 : (List.range' 76 4).map cfg.Af = [389,393,397,402] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA20 : (List.range' 80 4).map cfg.Af = [408,414,420,426] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA21 : (List.range' 84 4).map cfg.Af = [431,435,439,443] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA22 : (List.range' 88 4).map cfg.Af = [448,454,460,466] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA23 : (List.range' 92 4).map cfg.Af = [472,477,481,485] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA24 : (List.range' 96 2).map cfg.Af = [489,494] := by decide +kernel

set_option maxRecDepth 100000 in
theorem hAv : (List.range 98).map cfg.Af = Avals := by
  rw [List.range_eq_range']
  exact GalCert.Cfg.rmap_app cfg.Af 0 4 94 hA0 (GalCert.Cfg.rmap_app cfg.Af 4 4 90 hA1 (GalCert.Cfg.rmap_app cfg.Af 8 4 86 hA2 (GalCert.Cfg.rmap_app cfg.Af 12 4 82 hA3 (GalCert.Cfg.rmap_app cfg.Af 16 4 78 hA4 (GalCert.Cfg.rmap_app cfg.Af 20 4 74 hA5 (GalCert.Cfg.rmap_app cfg.Af 24 4 70 hA6 (GalCert.Cfg.rmap_app cfg.Af 28 4 66 hA7 (GalCert.Cfg.rmap_app cfg.Af 32 4 62 hA8 (GalCert.Cfg.rmap_app cfg.Af 36 4 58 hA9 (GalCert.Cfg.rmap_app cfg.Af 40 4 54 hA10 (GalCert.Cfg.rmap_app cfg.Af 44 4 50 hA11 (GalCert.Cfg.rmap_app cfg.Af 48 4 46 hA12 (GalCert.Cfg.rmap_app cfg.Af 52 4 42 hA13 (GalCert.Cfg.rmap_app cfg.Af 56 4 38 hA14 (GalCert.Cfg.rmap_app cfg.Af 60 4 34 hA15 (GalCert.Cfg.rmap_app cfg.Af 64 4 30 hA16 (GalCert.Cfg.rmap_app cfg.Af 68 4 26 hA17 (GalCert.Cfg.rmap_app cfg.Af 72 4 22 hA18 (GalCert.Cfg.rmap_app cfg.Af 76 4 18 hA19 (GalCert.Cfg.rmap_app cfg.Af 80 4 14 hA20 (GalCert.Cfg.rmap_app cfg.Af 84 4 10 hA21 (GalCert.Cfg.rmap_app cfg.Af 88 4 6 hA22 (GalCert.Cfg.rmap_app cfg.Af 92 4 2 hA23 (hA24))))))))))))))))))))))))

set_option maxHeartbeats 0 in
theorem hrec : ∀ k, (([(1, 11), (-1, 10), (-1, 2), (1, 1)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide)
    (GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 0 in
theorem hgfw : ∀ n < 50 + 2 * cfg.L, ((GalCert.csOf [1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1] 11).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem hsmall : ∀ n < 11, GalCert.conv a [1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1] n = ([1, 5, 6, 5, 4, 4, 4, 5, 6, 5, 1] : List ℤ).getD n 0 := by
  have e : a = fun n => if n = 0 then 1 else if n < 98 then (Avals.getD n 0 : ℤ) else (cfg.A n : ℤ) := by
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

end P315669

open PowerSeries OMA.S_oeis_a315669 in
theorem OMA.solution : type_of% @OMA.S_oeis_a315669.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 11 := ⟨n - 11, by omega⟩
    have h := P315669.hrec k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    rw [show k + 11 - 1 = k + 10 by omega,
      show k + 11 - 9 = k + 2 by omega,
      show k + 11 - 10 = k + 1 by omega,
      P315669.ha (k + 11) (by omega),
      P315669.ha (k + 10) (by omega),
      P315669.ha (k + 2) (by omega),
      P315669.ha (k + 1) (by omega)]
    linarith
  · have hD : (X^10 - X^9 - X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : (X^10 + 5*X^9 + 6*X^8 + 5*X^7 + 4*X^6 + 4*X^5 + 4*X^4 + 5*X^3 + 6*X^2 + 5*X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 5, 6, 5, 4, 4, 4, 5, 6, 5, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from P315669.hc P315669.hV a P315669.ha _ _ 11 (by decide) (by decide) P315669.hgfw P315669.hsmall
