import OMAStatements.S_oeis_a315681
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
  Nat.land (Nat.shiftRight T (Nat.mul B k)) 131071

def ci (k j : ℕ) : ℕ := (if k = 0 then 0 else 1) + (if j = 0 then 0 else 2)
def kkOf (c : ℕ) : ℕ := c % 2
def jjOf (c : ℕ) : ℕ := c / 2

def findOut (R : Region m) (B : Base m) (b e c : ℕ) : Tgt :=
  let kk := kkOf c; let jj := jjOf c
  let d := (C.adj B.i).getD e edflt
  let vx := B.x + d.1 + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux
  let vy := B.y + d.2.1 + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy
  let pk := Nat.land (Nat.shiftRight R.outN (Nat.mul 14
    (Nat.add (Nat.mul (Nat.add (Nat.mul b 6) e) (ncases R.kind)) c))) 16383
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
  let pk := Nat.land (Nat.shiftRight R.predN (Nat.mul 17
    (Nat.add (Nat.mul b (ncases R.kind)) c))) 131071
  let r2 := Nat.land pk 63
  let b2 := Nat.land (Nat.shiftRight pk 6) 255
  let e2 := Nat.shiftRight pk 14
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


namespace P315681
open OMA.S_oeis_a315681

def adjL (i : Fin 12) : List (ℤ × ℤ × Fin 12) :=
  match i.val with
  | 0 => [(-1, 0, 0), (1, 0, 0), (-1, 0, 1), (0, -1, 3)]
  | 1 => [(1, 0, 0), (-1, 0, 1), (1, 0, 1), (0, 0, 2)]
  | 2 => [(0, 0, 1), (-1, 0, 2), (1, 0, 2), (0, 0, 4)]
  | 3 => [(0, 1, 0), (-1, 0, 3), (1, 0, 3), (0, 0, 5)]
  | 4 => [(0, 0, 2), (-1, 0, 4), (1, 0, 4), (0, 0, 6), (1, 0, 6)]
  | 5 => [(0, 0, 3), (-1, 0, 5), (1, 0, 5), (-1, 0, 7), (0, 0, 7)]
  | 6 => [(-1, 0, 4), (0, 0, 4), (-1, 0, 6), (1, 0, 6), (-1, 0, 8), (0, 0, 8)]
  | 7 => [(0, 0, 5), (1, 0, 5), (-1, 0, 7), (1, 0, 7), (0, 0, 9), (1, 0, 9)]
  | 8 => [(0, 0, 6), (1, 0, 6), (-1, 0, 8), (1, 0, 8), (0, 0, 10), (1, 0, 10)]
  | 9 => [(-1, 0, 7), (0, 0, 7), (-1, 0, 9), (1, 0, 9), (-1, 0, 11), (0, 0, 11)]
  | 10 => [(-1, 0, 8), (0, 0, 8), (-1, 0, 10), (1, 0, 10), (-1, 0, 11), (0, 0, 11)]
  | _ => [(0, 0, 9), (1, 0, 9), (0, 0, 10), (1, 0, 10), (-1, 0, 11), (1, 0, 11)]

theorem hadj : SGBridge.adjOk E adjL = true := by decide +kernel

set_option maxRecDepth 100000 in
noncomputable def regsData : List (GalCert.Region 12) := [
⟨0,0,0,0,0,[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)],0,0,0,0,0,0,0,0,0,0,0,0,118566480115465429322586030963521815066641310279902163949448471016264856504137182645444797990377517776778346652448814817149874955388522757819283974777670665358595662935547452645849759092092863051718812788986670617026676321259371142437250933344076294903034227532397727375150120834731477744377378994456842,16195021323481553898410020950158518659338927119329251981003082,[⟨0,0,0,5⟩,⟨0,0,1,4⟩,⟨0,0,2,3⟩,⟨0,0,3,6⟩,⟨0,0,4,2⟩,⟨0,0,5,5⟩,⟨0,0,6,1⟩,⟨0,0,7,4⟩,⟨0,0,8,0⟩,⟨0,0,9,3⟩,⟨0,0,10,1⟩,⟨0,0,11,2⟩]⟩,
⟨1,-3,-1,0,0,[(1,-3,0),(-1,3,0),(-3,-1,10)],-3,-1,10,10,0,0,0,0,12,0,0,0,682031263538013332020574389986253964746366526793701404165386117950980354020957177235357390259274897946785277375907202672962899610378888928408486203826612768182099425596992904361786528204877300817842827852860031998745307585556295532726407719528494774207572944292319923578263566891940245812572106378569777696130994710760312875498594984402053921020353659407435430311970325463283961954978485029436310628994171789658775953529909450168136299529321911078942293830894344752560935462813131079027809490421896641181278910327717558750085649686633933989762043352878856842600750958793341494246850344577313420120450140448,337374529217200585612868879799557946139975471048934762614509788476254077302342087909551118536951898512611978220839546915168,[⟨-3,-1,0,17⟩,⟨-3,-1,1,16⟩,⟨-3,-1,2,15⟩,⟨-3,-1,3,9⟩,⟨-3,-1,4,14⟩,⟨-3,-1,5,10⟩,⟨-3,-1,6,13⟩,⟨-3,-1,7,10⟩,⟨-3,-1,8,12⟩,⟨-3,-1,9,11⟩,⟨-3,-1,10,12⟩,⟨-3,-1,11,11⟩]⟩,
⟨0,0,0,0,0,[(1,4,0),(-1,-4,0),(4,-1,1),(-4,1,-17)],0,0,0,0,0,0,0,0,0,0,0,0,120583447599665237188183437409398156132926001410385982771098033507467308424858135999798573939406232805614055206440356100001555253311959360517036571238628206258514307501294391660258718281442823000957225889440994904229455480645407796072232064622375115685811101493695588603307943451833344179507146940222478,16182839825476394333000106791851791308256996410323320541809742,[⟨4,-1,0,17⟩,⟨4,-1,1,16⟩,⟨4,-1,2,15⟩,⟨4,-1,3,8⟩,⟨4,-1,4,14⟩,⟨4,-1,5,9⟩,⟨4,-1,6,13⟩,⟨4,-1,7,10⟩,⟨4,-1,8,12⟩,⟨4,-1,9,10⟩,⟨4,-1,10,11⟩,⟨4,-1,11,11⟩]⟩,
⟨1,8,-2,0,0,[(1,4,0),(-1,-4,0),(4,-1,34)],4,-1,34,34,0,0,0,0,24,0,0,0,5145691983435093555798302316600651972749980727268521908394580718998140075756911047558937500900306298609248720970453686542720043973871412917814128826227909922379048728280327695495945438635806385959043819616130474130443923526916054160606780324062627501448841168024441958454673025022143261681458104944885481701741035337298566179260480026621031722596518670616193046367446474403040824048189226225925494357889760859950647563891580444206290963447200436642879445806288984410989446489043041955248785083402394985086300991630569567305220355510898763606180325024452552222240777658708191015559633257326528460306393815531106294812126386180056662485493293644990056331072213646861119791171701435806651261288815189360009585004466274824988562035298697444289797732873729964726960238485967619716155361307732487193852256554028696970833051481917382599866649994269782759550807925231481546539910552138852024607599173716741999260271955356913848129349966996594236440252566243816333803926075358995228073105829271755277404541609853313857298224415145900552562077770159517817270071625432074893045494519850159442078557251568453170977284475635640400827999023769283373331520041772163671249467087224795258817189127974861753145586520459723753626382,277614896918994746337635347925041501453813991836315636595994684996817401462637673632580412415727211933788933096983477858956794056876714243791673481404205162358230271378768066150686580838421901758467438783967882843300765344051900608838783117040462,[⟨8,-2,0,29⟩,⟨8,-2,1,28⟩,⟨8,-2,2,27⟩,⟨8,-2,3,20⟩,⟨8,-2,4,26⟩,⟨8,-2,5,21⟩,⟨8,-2,6,25⟩,⟨8,-2,7,22⟩,⟨8,-2,8,24⟩,⟨8,-2,9,22⟩,⟨8,-2,10,23⟩,⟨8,-2,11,23⟩,⟨12,-3,0,41⟩,⟨12,-3,1,40⟩,⟨12,-3,2,39⟩,⟨12,-3,3,32⟩,⟨12,-3,4,38⟩,⟨12,-3,5,33⟩,⟨12,-3,6,37⟩,⟨12,-3,7,34⟩,⟨12,-3,8,36⟩,⟨12,-3,9,34⟩,⟨12,-3,10,35⟩,⟨12,-3,11,35⟩]⟩,
⟨0,0,0,0,0,[(0,1,0),(0,-1,0),(1,0,1),(-1,0,-4)],0,0,0,0,0,0,0,0,0,0,0,0,2450488689829843307069761430735107982865154527336043036471076759910313117284449520638020244386976439505934668178864240530318675770869596105286979956244436965574467195190814307639559705074231532197009922976957911218461321633695213917036242061211760363759479921988705943448832047859498037688646265973727101600110143557894804800874369487761001933513327690719102103507289246617132979404915019788080948531625402282118708131348117156668150440942735886357304137340575908909303570849675906601746417376878350489796418174627472771117998096849863455919773378721677647757744358982200860377658260173897929351389785802510628208000135982056810588655091239253412260591233397600797615805734076676856675853713981447553276011965124814248356244331325549632114252563109085957339058676359645102557758775434539187750289424512738767283336580301260675297703982268982657224821021364950780635987658807965669205026536811420288735720716984348742400367625313517513517679207455525930545659349829181049549881932328340220067899191232378387168807803591332058846377972627802408378545341125490053034121815331343357552387649925600215172004325224865344575031231536615471051644331104832079822545806571462077873193347679810044455608100609159336281833472,282952660404891981799202497914156009250690863914942643247711518338224800859197196459555248501694634542524912374724680174561241643015357363765080276546929448452122448432046945027976254625428551098029798776435765456641348841187737963064665490063424,[⟨1,0,0,5⟩,⟨1,0,1,4⟩,⟨1,0,2,3⟩,⟨1,0,3,6⟩,⟨1,0,4,2⟩,⟨1,0,5,5⟩,⟨1,0,6,1⟩,⟨1,0,7,4⟩,⟨1,0,8,1⟩,⟨1,0,9,3⟩,⟨1,0,10,1⟩,⟨1,0,11,2⟩,⟨2,0,0,5⟩,⟨2,0,1,5⟩,⟨2,0,2,4⟩,⟨2,0,3,6⟩,⟨2,0,4,3⟩,⟨2,0,5,5⟩,⟨2,0,6,2⟩,⟨2,0,7,4⟩,⟨2,0,8,2⟩,⟨2,0,9,3⟩,⟨2,0,10,2⟩,⟨2,0,11,3⟩,⟨3,0,0,6⟩,⟨3,0,1,6⟩,⟨3,0,2,5⟩,⟨3,0,3,6⟩,⟨3,0,4,4⟩,⟨3,0,5,5⟩,⟨3,0,6,3⟩,⟨3,0,7,5⟩,⟨3,0,8,3⟩,⟨3,0,9,4⟩,⟨3,0,10,3⟩,⟨3,0,11,4⟩,⟨4,0,0,7⟩,⟨4,0,1,7⟩,⟨4,0,2,6⟩,⟨4,0,3,7⟩,⟨4,0,4,5⟩,⟨4,0,5,6⟩,⟨4,0,6,4⟩,⟨4,0,7,6⟩,⟨4,0,8,4⟩,⟨4,0,9,5⟩,⟨4,0,10,4⟩,⟨4,0,11,5⟩]⟩,
⟨1,4,0,0,0,[(0,1,0),(0,-1,0),(1,0,5)],1,0,5,4,0,0,0,0,4,0,0,0,138719604451922233705224116331137101314572016116308419583665912873738263024785301395946561903872395102507527519153885606571194305266068697394761987999201585630742978045642315399409012089252057602628956589201779540788744928483810819239372739878723878428914257837569680053454665638457651422475977929444193686049995200231476026578052349562077222960594031505253479475607385027428994167036245983771786255383480430710807150726522780771371647933021568507451595716755534078564780067495915452452707628273438921626314953949193630708479258860583415247099785306567904724334775711789623674551520518274180296949493743492895920821811008013937848732921961426530150610570439153726833797696821084843191076223158554378233689870184853142494063092092175405420324518083744308574052563541262498014312093794117689944380634604929243316055319504354953768051027323376313858019329741514655231935999865190436162070198513651382559470361903387213859432566858553804812298596451863882683972233691273901397911546917580116687109950290195930385866688824052820457185481882368146287230930747607209827043430846920359451344010361477591963465622699792237751728612429351081112406054095529964820373401327413259035505488994734058741346659002976998435323220766159518575082946533414266760071596955475555796470319444878803649092640293889518663917097567451812272895009177663455068172270372738847681586759694541405013393755982095849547565477557132568144537006744003191629162463634364954896084739280095611166724530583748986347675710999583600505666724405762590583654489833488608150980758217929189540228458281656466654111710157733671152852223923333259907082451635705290619880101686634660717707930082828176892632168547718446176181573166349016353549534747227159863288820587138046092569449556928831642494954412697836309706941985719731236419593573598068207989605134432396700103958328558296362390572536518765463863559261081152560849896031754212660915069326153935393664623899431434023455882080905522281665208407336322792725159462374565011928106924722419838491067300194505079011206959925666163011876522351760173500645452963373952074784338874074396529968588222178515420393355979253859763439373833118430625569613077762850584058084521268935994352656241346206841298135580179138160414406781479194174427940957657274125511314248113115604121655714230600661530996230802600553475757676474160928899106865014811916263299866968088519237018849226833467854619645564320259286935859685903101838936328452,123650363017979005757628611636158125496438580456127409457515104061647623404048408363271210649723335917379669956719593885300116044842934879047623294436936797766158648419386782224286198283879327703658310340718723800427549261454225731098262772398287717497472222959090207546158137390926049241141753629709036169509782585851730866967264954774027444636810118858483234048336869812475459984564065369193602790806344756301218783558331064655968601848925625771399654514195614127650549077666260664743250180,[⟨5,0,0,8⟩,⟨5,0,1,8⟩,⟨5,0,2,7⟩,⟨5,0,3,8⟩,⟨5,0,4,6⟩,⟨5,0,5,7⟩,⟨5,0,6,5⟩,⟨5,0,7,7⟩,⟨5,0,8,5⟩,⟨5,0,9,6⟩,⟨5,0,10,5⟩,⟨5,0,11,6⟩,⟨6,0,0,9⟩,⟨6,0,1,9⟩,⟨6,0,2,8⟩,⟨6,0,3,9⟩,⟨6,0,4,7⟩,⟨6,0,5,8⟩,⟨6,0,6,6⟩,⟨6,0,7,8⟩,⟨6,0,8,6⟩,⟨6,0,9,7⟩,⟨6,0,10,6⟩,⟨6,0,11,7⟩,⟨7,0,0,10⟩,⟨7,0,1,10⟩,⟨7,0,2,9⟩,⟨7,0,3,10⟩,⟨7,0,4,8⟩,⟨7,0,5,9⟩,⟨7,0,6,7⟩,⟨7,0,7,9⟩,⟨7,0,8,7⟩,⟨7,0,9,8⟩,⟨7,0,10,7⟩,⟨7,0,11,8⟩,⟨8,0,0,11⟩,⟨8,0,1,11⟩,⟨8,0,2,10⟩,⟨8,0,3,11⟩,⟨8,0,4,9⟩,⟨8,0,5,10⟩,⟨8,0,6,8⟩,⟨8,0,7,10⟩,⟨8,0,8,8⟩,⟨8,0,9,9⟩,⟨8,0,10,8⟩,⟨8,0,11,9⟩]⟩,
⟨0,0,0,0,0,[(-1,3,0),(1,-3,0),(3,1,1),(-3,-1,-10)],0,0,0,0,0,0,0,0,0,0,0,0,121268948814240920013649451851941738923120200395238622357401056778771471896638871112812077663806816543850935974914716144346822212399819501926435722690390708917191916422864995671614280956103600771082199863343411479367199561034045813524389505346902899533308006054068094792165983255685748163394464364433945,16196229733656454036853291565888155931922719741705809767696068,[⟨3,1,0,7⟩,⟨3,1,1,9⟩,⟨3,1,2,10⟩,⟨3,1,3,18⟩,⟨3,1,4,11⟩,⟨3,1,5,17⟩,⟨3,1,6,11⟩,⟨3,1,7,16⟩,⟨3,1,8,12⟩,⟨3,1,9,15⟩,⟨3,1,10,13⟩,⟨3,1,11,14⟩]⟩,
⟨1,6,2,0,0,[(-1,3,0),(1,-3,0),(3,1,20)],3,1,20,20,0,0,0,0,24,0,0,0,7817028380435681657738047203807888080238234622424029114460077130412177547153682356300755876162827245927045169513946447173134122633201559403084470585463698559908012074119536791619410824315467229032606921371512659917726626764786559261947376460807060801003645281782241044355424375903359771599877245268703189974015759029967887570979133847630805065618866319323390983809955695091900194835317007052550207755076867331913446895117514616657002942993638070808939375078447101313333051137532246672288424747584845892685866772916563880606371388265021073108194398908892654102501540991568315726983318483932040172996412096217807577820328887659517802726714953736537686151460056719070631728077175555448158093363945654644703345924138633712986903361164142067976152349281011050086950946737025755699643809816160997291722094065663418870484568078477466852099670513229069269494814700632432115883791514867950852296538569976795953393895288515241569579884606041791786741131061308762317485852433734096215835277256623147719534161393941036592987780936598592453477765212071392313013393167000955913135552139258048187654512777078156425065773772685592022900886109262151217234797136976530101810702652415956773016935780584856551749320243541948129239321,277841611146013820611907513964175914886604137519594413572148395938403996212595935023145022346022905379173919550647690005982515493906980084355276386691563849461283631565740956053508312004157879067296232891454056326767344821893749659288607944212693,[⟨6,2,0,19⟩,⟨6,2,1,21⟩,⟨6,2,2,22⟩,⟨6,2,3,30⟩,⟨6,2,4,23⟩,⟨6,2,5,29⟩,⟨6,2,6,23⟩,⟨6,2,7,28⟩,⟨6,2,8,24⟩,⟨6,2,9,27⟩,⟨6,2,10,25⟩,⟨6,2,11,26⟩,⟨9,3,0,31⟩,⟨9,3,1,33⟩,⟨9,3,2,34⟩,⟨9,3,3,42⟩,⟨9,3,4,35⟩,⟨9,3,5,41⟩,⟨9,3,6,35⟩,⟨9,3,7,40⟩,⟨9,3,8,36⟩,⟨9,3,9,39⟩,⟨9,3,10,37⟩,⟨9,3,11,38⟩]⟩,
⟨0,0,0,0,0,[(-1,-4,0),(1,4,0),(-4,1,1),(4,-1,-17)],0,0,0,0,0,0,0,0,0,0,0,0,121891584571745127810889161360219862401615171486342321919420137998663631739851853455075360517329675713818155192180826741083264682748536228952818944033911564842720862330988479496209934473188647052638196861934672963319917916481490089877907465238176619598538940349530850911215804231980117734491683203448860,16196590610861926220344119058016452184877347297513639152451608,[⟨-4,1,0,9⟩,⟨-4,1,1,9⟩,⟨-4,1,2,10⟩,⟨-4,1,3,18⟩,⟨-4,1,4,11⟩,⟨-4,1,5,17⟩,⟨-4,1,6,12⟩,⟨-4,1,7,16⟩,⟨-4,1,8,12⟩,⟨-4,1,9,15⟩,⟨-4,1,10,13⟩,⟨-4,1,11,14⟩]⟩,
⟨1,-4,1,0,0,[(-1,-4,0),(1,4,0),(-4,1,34)],-4,1,34,17,0,0,0,0,12,0,0,0,335274626564433885440425580753351386287078234851686975016305622706087932179964194230636290513666145511058899575326578260242784669184645884259398012497879466206708643617990588027257798695568986079404872691035710974083400485038585730076968850359496891286304876792085954379181761273235715283550055820915252714224363855535460971470190975934606820453349832571977014442374889965463813419632624278784635037743817905025897041999291723442095044377444468117883554036899633620851236999641951600871387422470707394297504314976157095887227878680335424573924440875467622440971427655874634130521426726019597914750807654429,416436361105100893537351671872374946246017330677111148139784008353536858135980579045389679238368168824131920316487343276058,[⟨-8,2,0,21⟩,⟨-8,2,1,21⟩,⟨-8,2,2,22⟩,⟨-8,2,3,30⟩,⟨-8,2,4,23⟩,⟨-8,2,5,29⟩,⟨-8,2,6,24⟩,⟨-8,2,7,28⟩,⟨-8,2,8,24⟩,⟨-8,2,9,27⟩,⟨-8,2,10,25⟩,⟨-8,2,11,26⟩]⟩,
⟨0,0,0,0,0,[(0,-1,0),(0,1,0),(-1,0,1),(1,0,-4)],0,0,0,0,0,0,0,0,0,0,0,0,2433211990547994223149339517942636938779635635506396624660462599162533301973282005380467353676746273370951442617697422034629236699991769901196862162627862505069227918177094599480680510047410995454405895208165052756837579309858890182705406593961819358671096028444668997038615054669342712076830642149440453769892660306253399690052416329775012603343290652798172134995351786669679421081259130011230720737035701951634897070768482121105618799320232017969217701808288337914654109532498727599428682017124312632326574044394258196507575227799482468040274608752688716860490974378131340439637914072286405286101371564458466437494423122921864322936608331663481938847679537915077652551080752427323182051924416223922186483932024974373764230147939418615630538328171204234188675341665886912984859759542029535786001283017064795651752788841413940357209265510994311301287520959393930172664785412848749595597750063588567632561060380902205596457867868219935889783829549223914920283523271550203888746738617332735146434984216016555723698401469600531244662505375321924240542395467305868152268189385146640089074521992777459449826163247085195008828767549750632499747411244684103711479859153707403244592660552427733669934634218670679834921227,220633000442748429853224417427724601365027556718909260732471159102551160322246112724158977976743829107015113210767328513540515174792235338061616405152833412273390418436305814743739783355362503716863724157523989329660896261869420001617609445606154,[⟨-4,0,0,9⟩,⟨-4,0,1,7⟩,⟨-4,0,2,6⟩,⟨-4,0,3,8⟩,⟨-4,0,4,5⟩,⟨-4,0,5,7⟩,⟨-4,0,6,5⟩,⟨-4,0,7,6⟩,⟨-4,0,8,4⟩,⟨-4,0,9,6⟩,⟨-4,0,10,5⟩,⟨-4,0,11,5⟩,⟨-3,0,0,8⟩,⟨-3,0,1,6⟩,⟨-3,0,2,5⟩,⟨-3,0,3,7⟩,⟨-3,0,4,4⟩,⟨-3,0,5,6⟩,⟨-3,0,6,4⟩,⟨-3,0,7,5⟩,⟨-3,0,8,3⟩,⟨-3,0,9,5⟩,⟨-3,0,10,4⟩,⟨-3,0,11,4⟩,⟨-2,0,0,7⟩,⟨-2,0,1,5⟩,⟨-2,0,2,4⟩,⟨-2,0,3,6⟩,⟨-2,0,4,3⟩,⟨-2,0,5,5⟩,⟨-2,0,6,3⟩,⟨-2,0,7,4⟩,⟨-2,0,8,2⟩,⟨-2,0,9,4⟩,⟨-2,0,10,3⟩,⟨-2,0,11,3⟩,⟨-1,0,0,6⟩,⟨-1,0,1,4⟩,⟨-1,0,2,3⟩,⟨-1,0,3,6⟩,⟨-1,0,4,2⟩,⟨-1,0,5,5⟩,⟨-1,0,6,2⟩,⟨-1,0,7,4⟩,⟨-1,0,8,1⟩,⟨-1,0,9,3⟩,⟨-1,0,10,2⟩,⟨-1,0,11,2⟩]⟩,
⟨1,-4,0,0,0,[(0,-1,0),(0,1,0),(-1,0,5)],-1,0,5,4,0,0,0,0,4,0,0,0,139893524273838098954323409975531050312283492854350141980360361499864283567994997505213905096855219600583821832915289023823822455174147440722187229272937269805557601539596456410594828322758199369613923018625119721102187647027755693302115827084826168178421295230680069335378266495100208846244600744412117365437818277587322946676693365273344909768466531831713934792852599176661082472635739201558318179616323374320175803690879155113976912060055210871070810405808124253522963829271219179399985605857891878550632306462322743406329324918963455579765121141220949552641932169485624513065500923695915827104820858038186381993192586902715038339005920423807908645834890733554130667695569535125062882637854764489189249603775429650641504234183409164805137440303300821099931443426418587063722963990764186417535470460370831163427148555257737973121191601064462750630264772960779212194016843302222686422473235668152598227022737427309571020939648666621769818054829146218972072067886820047002281320772940661235701406475796056985977367025501935803488545231229968611169070186550764469905979410811150499860975029672459657598802109605563130124138382645510583310507683763673549598860406153120417514863893090353897547512973628456429603245795911240230246334334491790215874229728890392952251103736010221441498559052321162169513217447468618015678132252699056686340860068603411100649510779220321281991215301587025876790495910386307927098900495253752177021981562244921979654966619443495058037171257472091498079439008181159327639434202193229004839144848747713211728504069727890309411047729460815141480080237481498657782187551096971329204238391522955559768920736044816856107277051014869941209722226652800038384228571112630250184193934599616749408636748145416369924208409024186775310603172927091616679731232067539501364467364718829084510110355027291463704784287851175919463380777635975900933172415739838813854689357695121347167665955914714378062656254829791992303429171893376882647634469861116432894030124442578444533850939131499872352752871976150167406720746251039247568354884519676101918625256549315847380263377389241166440428756281602069572275479493142228877442299880724209270627233731629381784242267208489748964079843572493616961518666576265686654854097124133191134786294219954165359642285366546209326610183536922475476170109702566437174627090382193871700164223930504101606696306357778619466333023972018345463672339654076515378618789040538106489412092348683,96431518883789099466547334901362315970510475886728916535220609846863837686513969028891364347645461226111366212121028496445393917048832092461717128892575772177482460866563298523109755034699150462053508825520755679777548248408191765179789586673713738402823530595920373146048906454572783909970289556751812542255218300817676826624138588737241147064631418965195082807734918161667341975676482253039250500761945373360034584813836007381703126641158756439795239809869623953005606612691774058526016267,[⟨-8,0,0,13⟩,⟨-8,0,1,11⟩,⟨-8,0,2,10⟩,⟨-8,0,3,12⟩,⟨-8,0,4,9⟩,⟨-8,0,5,11⟩,⟨-8,0,6,9⟩,⟨-8,0,7,10⟩,⟨-8,0,8,8⟩,⟨-8,0,9,10⟩,⟨-8,0,10,9⟩,⟨-8,0,11,9⟩,⟨-7,0,0,12⟩,⟨-7,0,1,10⟩,⟨-7,0,2,9⟩,⟨-7,0,3,11⟩,⟨-7,0,4,8⟩,⟨-7,0,5,10⟩,⟨-7,0,6,8⟩,⟨-7,0,7,9⟩,⟨-7,0,8,7⟩,⟨-7,0,9,9⟩,⟨-7,0,10,8⟩,⟨-7,0,11,8⟩,⟨-6,0,0,11⟩,⟨-6,0,1,9⟩,⟨-6,0,2,8⟩,⟨-6,0,3,10⟩,⟨-6,0,4,7⟩,⟨-6,0,5,9⟩,⟨-6,0,6,7⟩,⟨-6,0,7,8⟩,⟨-6,0,8,6⟩,⟨-6,0,9,8⟩,⟨-6,0,10,7⟩,⟨-6,0,11,7⟩,⟨-5,0,0,10⟩,⟨-5,0,1,8⟩,⟨-5,0,2,7⟩,⟨-5,0,3,9⟩,⟨-5,0,4,6⟩,⟨-5,0,5,8⟩,⟨-5,0,6,6⟩,⟨-5,0,7,7⟩,⟨-5,0,8,5⟩,⟨-5,0,9,7⟩,⟨-5,0,10,6⟩,⟨-5,0,11,6⟩]⟩,
⟨0,0,0,0,0,[(-2,-8,1),(1,-3,1),(2,8,-10),(-1,3,-2)],0,0,0,0,0,0,0,0,0,0,0,0,120225047049675504179281671539714235403168749027621715671351532943193669099017328556753168325958104954283951406749414260313671849546258179994196376276723456069638729143899566955003136300629129317244417388842786307498597325436267620132003403095240784402553097424578006684412534836338564461098907375731469,16184797969934986961884890829856471317852092349073500128412493,[⟨-1,-1,0,17⟩,⟨-1,-1,1,16⟩,⟨-1,-1,2,15⟩,⟨-1,-1,3,7⟩,⟨-1,-1,4,14⟩,⟨-1,-1,5,8⟩,⟨-1,-1,6,13⟩,⟨-1,-1,7,8⟩,⟨-1,-1,8,12⟩,⟨-1,-1,9,9⟩,⟨-1,-1,10,11⟩,⟨-1,-1,11,10⟩]⟩,
⟨1,-3,-1,0,0,[(-2,-8,11),(1,-3,1),(-1,3,-2)],-2,-8,11,14,0,0,0,0,12,0,0,0,2477811159573173066908966332823399298135535953522618868635822638159322901410604083700399101724845695167345418437523371884897861984759899623203284876829748404520974430870282100926693099411685691371115312394743411380765334393590646985572571020722739402964805716130735618654926282963218868678879420138232809966527147170212454583135413171321338857831918334883526976292661610437511147388791467717147188428420316444543332327232020579299780641798041943575751194059339917281590379141109968820661523099423109691299546190037280557023303892760001448334161924467087231002149030346019109738778740988151509501530221503280881529400873653440675165645525222101616972913195248387563042023037973167583337907763780691587707356105546011340610812190832667041041325515098103864926329750574570378242448059862318300005525689342895266890134263364009865226873079395126923149140493441097393978532584732639949294158714909389330861683138518477314278395228774214220534101250061289961299957983426648527017163853442567424029123528714110632582223911915602280750132245675892754706849539949723747191148577985002349613753762410506959200383659822658773824310955950367680586859843483943071785911033542187486542346582708155209768786220551235337369895693,220462909153982130354742543892880837615005659776856241298840360944120894723193281402148936205003966300398337788301484445231346365466253921479317253265190679838780123375692352994586406849991345104604769122070834056667884005786165908310170304906061,[⟨-4,-2,0,29⟩,⟨-4,-2,1,28⟩,⟨-4,-2,2,27⟩,⟨-4,-2,3,19⟩,⟨-4,-2,4,26⟩,⟨-4,-2,5,20⟩,⟨-4,-2,6,25⟩,⟨-4,-2,7,20⟩,⟨-4,-2,8,24⟩,⟨-4,-2,9,21⟩,⟨-4,-2,10,23⟩,⟨-4,-2,11,22⟩,⟨-2,-1,0,17⟩,⟨-2,-1,1,16⟩,⟨-2,-1,2,15⟩,⟨-2,-1,3,8⟩,⟨-2,-1,4,14⟩,⟨-2,-1,5,9⟩,⟨-2,-1,6,13⟩,⟨-2,-1,7,9⟩,⟨-2,-1,8,12⟩,⟨-2,-1,9,10⟩,⟨-2,-1,10,11⟩,⟨-2,-1,11,10⟩]⟩,
⟨1,8,-2,0,0,[(1,-3,3),(-2,-8,1),(2,8,-10)],1,-3,3,14,0,0,0,0,24,0,0,0,25103748812813496322066812172429637686062089153012278834877116768811760091202173367536316663097263559216088346496620020991957337462810604595310813556539408678096801184346263129313433319046565692017464313352900596406925197163859194391007721440351455704170923562098242947119095313608497624634952094957869372880380990927064831627010457685374923882022642348471741811671003755921820000248013953126771069526616304170958842203966533137456778975257809871521760984388903332089963485535120726075407475707158833984810633944904658655224091756562705080999680710072510444895556689873339206093731941587772616343534370538830457599331446804917594422914817469467907272643914223600093253375395409149328929944177315325228069491775395693168389585837870812618271365623337487363568251501578446810203153357286668860908694924403241461556315941387034565500039938161454142057321088041360171848557451725460892675977049918958338519891935855183233546665538291454571873270637178186830022949230082121182042720227910271664449538035136758017297049718256768443114573288289274680802475710248767336851620561201722852833680785603059564914475595517535936416334805639165236757924890267036630953749384125675067139624530177808256695678732020149544964520512029531675314272921717900643234910115634259471439136812825840042390292245316720685721055122865688742729226698925832979111270627338917660427606686928977981296371624132346614410237944750819281061089495258772263257023321505590844189452254162100762201805644287886112155660088365334136036045917266086185652511393672723555402977143043941388790022474835101539080029579217105978607112475017190255720967069824164988060563895637273032541838446832922767519326592593327729143839193891174078971525109944624527982226871765659799669285521929360774240752672214792645385917123697879717645863630873226352628166648557495192088131485341544006704263275558850040643782184147088582002487279974979672826085154941643470844577781948305497570647502225148257685993111224080480948668023690401121317041058593874193902951103763001163763805282846467490511979810871856783471701385161607477791418282682726500845257524336135769124175011207944600928684504416487618808277611715196238000975144995501454352227790095167042414774103794720842407919408409445453266319621823672079714895638933670900691681693642003172248991279216107473437035655699773442280605075195769132486038226785295961365112390596522613314612175546369351592605856150137826912067669249475519318930479940542599011430285115473090978939200413007375624764859016182586816069798050334221377822297252217579890854196689317911988442950053202106315243670545503468492458223073908852086563369737123532200261269402278975205105006655296954265424214040346415506643162108555408163910202570651716741201262523599837591204211419475498135517364877776456415192841154720548304298288619042989638362000875055195932525228432128776745291831462132540672345909017780649110094681110490689914136312373319553967292942399578790611874522945500337267005462463590599098784778714551127596730552059236030646279011414920845462695341518457252935101423926244803423462840190170532986839586598885068563960786541600358108636895866915449502553573666887452458514996108185564584809221737130610058888398401950981276561451114013895647920415933515272887958153073256668382798947958162919339446197093010544845848073882304427653593571720819301136956615818073835314890106914609458014082269296641225402138498219624477519580585202788670651665396480852788718537986270293066031438075034686934654773074592834850858146942489381741112430294313093561925206526218788626588798597494099993927903983269320478452909873128836897334273012236741719551408357742056567996784246870798231299483725768227791787664866580293952392750269524109171839999856566205254472042977701080632896328033881140521349638633200248558153016422254610201823920173200625290987146682635583263877893384699589410186461894541673849794492962394649121238874834739721871600237930154480363599813211631233923744823656765124039984606821920974727419994196825085544644124708255388764511070267296136365008696760473507348149988496414643102428749495252523873644729080333218009368184426171947124907852056984151586209761083528932692213472007931828145081172715541758857729756778029933213981957509523748954521353379642103885842032546093493349656124483431606579749282971168181143562275463200290755552988473373039024474063128048317867768560268659492454978393439374672428335092940420568121593860742242039270465455511401933617620189980064909400881295697176548605352854947133360350044189888195060970935235282251763585010729538781933749968331875597955876428086654593210868977486475487720712411105081856562724584043585030320714879766828664557999629247387222842756723671513108529985141165614606390462045767397461171034785105676536859283725138661365081330614726871886122785590055875889228467484256401050301359800641835436757619961461203041001101306302070990756161955357113956987827455818285035009384425929148095605616344467013074252537188286668263076659989106716858642089739792971398336469581864969337310641423429704064278505948660688822940603396633385652593546058312349989878045613973167125260996824382817729578084364822630483224572310301528346760491789667630395765571495932223260668729468670567612299634991819056550702204149966098580326469304330775831141127219119217257440068675043264055327239844952756714636527351843327955178220630717638916243895482201819004265398850558065467332018066310062210333588481054976068648448585427213943206387297460995248102250900354524126256613847926889433829486695185184314749022452003955548948122652310069249636473369213381649439924762445312881181583682878762899810014957095893877223170426331168308497489382951410257311636565298929188590005246123115490019509407694371044929897887129626015756277524189930924311339752734698188432070754631657352783837334767864302366987152271290305178159721584692066031465846874624633045463299334610525148711473514358575118659862851542617053448459598828379834613072818985021828318809230738903020981725563773413430399528775573057208332542741501650950313633790543197756864262499026668773146636,10872266147807657035549402547492829716792158043784903375249762092968219629302423413982721718547978933250213799536592540329420583151772363314808074772027746858400926377435537789573466151001971701223490333800945802791762315951755215499499853931986567343177899222751213059413720428875213724729089398197537640929691487497587460865096102317792120367700698710863884900283154808699492977687197280197209207658654272100720292817709004198202241181491597369716519789343920873443592004368321328197654633191944518810091525969457318751135694617692590180014789063868286997078484685243559532087865879748392366724433105366731024139696906513658834150253713399359058610384150189073322464782894327235196549297774986116824610348160700003420032327101998087644392235206184074892068426331547566023691891340598415021010332618547521233073550532930031427964026244991890131813637370659281784475926728051496792798418090916344662147202594485355143471199866733805451419919692981889647982014405684254397685968534308809933984676338842292901059441551773586124769250203641420168073109177009372376937415543387302867927464471758911393211250752368525613764128172269967776171855167667433060677352316326813279969301468583687323444604847584143048972274074674268370370636,[⟨0,-1,0,17⟩,⟨0,-1,1,16⟩,⟨0,-1,2,15⟩,⟨0,-1,3,6⟩,⟨0,-1,4,14⟩,⟨0,-1,5,7⟩,⟨0,-1,6,13⟩,⟨0,-1,7,8⟩,⟨0,-1,8,12⟩,⟨0,-1,9,9⟩,⟨0,-1,10,11⟩,⟨0,-1,11,10⟩,⟨1,-1,0,17⟩,⟨1,-1,1,16⟩,⟨1,-1,2,15⟩,⟨1,-1,3,6⟩,⟨1,-1,4,14⟩,⟨1,-1,5,7⟩,⟨1,-1,6,13⟩,⟨1,-1,7,8⟩,⟨1,-1,8,12⟩,⟨1,-1,9,9⟩,⟨1,-1,10,11⟩,⟨1,-1,11,10⟩,⟨2,-1,0,17⟩,⟨2,-1,1,16⟩,⟨2,-1,2,15⟩,⟨2,-1,3,6⟩,⟨2,-1,4,14⟩,⟨2,-1,5,7⟩,⟨2,-1,6,13⟩,⟨2,-1,7,8⟩,⟨2,-1,8,12⟩,⟨2,-1,9,9⟩,⟨2,-1,10,11⟩,⟨2,-1,11,10⟩,⟨3,-2,0,29⟩,⟨3,-2,1,28⟩,⟨3,-2,2,27⟩,⟨3,-2,3,18⟩,⟨3,-2,4,26⟩,⟨3,-2,5,19⟩,⟨3,-2,6,25⟩,⟨3,-2,7,20⟩,⟨3,-2,8,24⟩,⟨3,-2,9,21⟩,⟨3,-2,10,23⟩,⟨3,-2,11,22⟩,⟨3,-1,0,17⟩,⟨3,-1,1,16⟩,⟨3,-1,2,15⟩,⟨3,-1,3,7⟩,⟨3,-1,4,14⟩,⟨3,-1,5,8⟩,⟨3,-1,6,13⟩,⟨3,-1,7,9⟩,⟨3,-1,8,12⟩,⟨3,-1,9,9⟩,⟨3,-1,10,11⟩,⟨3,-1,11,10⟩,⟨4,-2,0,29⟩,⟨4,-2,1,28⟩,⟨4,-2,2,27⟩,⟨4,-2,3,18⟩,⟨4,-2,4,26⟩,⟨4,-2,5,19⟩,⟨4,-2,6,25⟩,⟨4,-2,7,20⟩,⟨4,-2,8,24⟩,⟨4,-2,9,21⟩,⟨4,-2,10,23⟩,⟨4,-2,11,22⟩,⟨5,-2,0,29⟩,⟨5,-2,1,28⟩,⟨5,-2,2,27⟩,⟨5,-2,3,18⟩,⟨5,-2,4,26⟩,⟨5,-2,5,19⟩,⟨5,-2,6,25⟩,⟨5,-2,7,20⟩,⟨5,-2,8,24⟩,⟨5,-2,9,21⟩,⟨5,-2,10,23⟩,⟨5,-2,11,22⟩,⟨6,-2,0,29⟩,⟨6,-2,1,28⟩,⟨6,-2,2,27⟩,⟨6,-2,3,18⟩,⟨6,-2,4,26⟩,⟨6,-2,5,19⟩,⟨6,-2,6,25⟩,⟨6,-2,7,20⟩,⟨6,-2,8,24⟩,⟨6,-2,9,21⟩,⟨6,-2,10,23⟩,⟨6,-2,11,22⟩,⟨7,-3,0,41⟩,⟨7,-3,1,40⟩,⟨7,-3,2,39⟩,⟨7,-3,3,30⟩,⟨7,-3,4,38⟩,⟨7,-3,5,31⟩,⟨7,-3,6,37⟩,⟨7,-3,7,32⟩,⟨7,-3,8,36⟩,⟨7,-3,9,33⟩,⟨7,-3,10,35⟩,⟨7,-3,11,34⟩,⟨7,-2,0,29⟩,⟨7,-2,1,28⟩,⟨7,-2,2,27⟩,⟨7,-2,3,19⟩,⟨7,-2,4,26⟩,⟨7,-2,5,20⟩,⟨7,-2,6,25⟩,⟨7,-2,7,21⟩,⟨7,-2,8,24⟩,⟨7,-2,9,21⟩,⟨7,-2,10,23⟩,⟨7,-2,11,22⟩]⟩,
⟨2,-3,-1,8,-2,[(-2,-8,11),(1,-3,3)],-2,-8,11,14,1,-3,3,14,12,24,2,1,1782479484036581836755312310228372253023033471339071708934385970928558844806534710386304609658385719545682472884665323977798631690492203491089199796070464932980744246661573832815919540380488928937200769467958457703383684956047773314616608314528984613352196276086156643866870924299545048773562022883842136711710376660644733942150562719008767394713367845446351256019807828451386737630622274211097417433299732356751891531752439963031306809048123500917934866030878597576902961560853895396324243822649439804468095042504245348801974670347660845049317264615351522915536147717737544941608467347989952091610864877456297504499190635815317050734697413201473512537888946344952413229156763613980687744611476686965993893474253382075093923256537882377207014119645810063256762291866291331947006065324618185531450549619492452228929594335088847491646269028191313262618668375435069233980376431774663887707660551344592537040028484996046220491831434480512118015831456015179422745324350896115026158434235472831834529037094718751678825566047970402384635832276946637239202232857700492069907961120859615398830318076509084114005292946127668364513403993611467680122875497620893299971925998963691418390572246639132185012111932606679100173088156652101484423949469229515014947791414447387270659842992817446558425301262891564315319661475431545485073746003502105393683800257369856480701207722066823280241461510636075236463051589997909299813865075289159132132843673205344648154398687528426934476754694771286026363347445931755444134797205628652736699123125568356971812568096847209961582972151561162252602808522522999959766091884118558791266240177186334299723886336614241882972423489509307468833882408328985610920734201147079990616840927920829808155894930384016464995278439525824352913636876468650868685436183272012318612579303695802481317495387481509559095931433474043860908615249409176536761563552033734416439304655109084275975735267378867179236724577278872698556292350561483772971593533001809341557039170678829364222655036352611940560964368258130400790205019011479984492581862774075902259335556466241634039671343192475509438098886613370134087894886602661823020640692097238275691181025579022886225594947569245998675343643861499614092764836856505803591492272778222570907218540501043981633164745535387317618009004383747695806497649194380076185723906902497522665751062797666726126438457145010924171076625873204241776264804537333858411392789473617450118122088821907749358362969586305646503194136548188743908644794673140007745826665096920576701048364568149914975769834670069704969044593655551941980086003129658797632120639838539313641030072211602187414694471516080213082611866285552628544083165687454144788892116348678650987979304701334349418563743786913335005797845433126091729572531176131670799925062207767832582743283622860349991656788364739331552041867094814944374437294418662642914404835553030038186764470943755982304272531741940161008521291057957963299639827000471106715372039969649349668408198149365696024166328688214345583548933758155816413752836971790485422640101577661566917724433581190122297554550004325470069373371676660560866814712224510110716578211125161078830487008594751189625016676027813028777232422477026411655662052175696851770564306339994210729431403082066348752567673500372199407594290561793676486566912755055770763643721516159356735883288345883494881544384218810641789601568128615844217837094104968795940756535300184688653905078065340213138632997414112190636953559421335810835574398363801444661965967113681570497221211418562774102594684306222668493343193060066068649623677910623040619866383662925110839311232143296938907128832598266598419648102744832554452691349346482517667393219942719730402256179386078682368528220651966430352835797812040060610640091394920444059484262635222485316005194156477205412773792433955828503541518389109014303562972383053312769277011862390898125530870857631719436549228461064103703576900776012516659043090780240693027356980147000584302768966132446928140572623584403672977666721010945317970623627371124901635044793170327269952167196256813555780210458658715852396373200130409362633452896915318287960616512921605488540303773636528043860174209380060391737348960996363466473305158303184666230570282200828105411947479401072528203717670125893008292849919993600152270267817851228922729774832403258364678671366579792736464413371579504172696062012588376417863967234514946455506190046766313798247397880668360689256754651604918937595576818389891962768893447450015176551011727334882027715820467225464995998849572594699881713611414767278245829702370987100321720677690174532044880481204034457408361060228344425294908336944927197710749106321271098110799337197133582001554807314266434009633883104471260380818156767396578581942868992312702763228610353624004060604545091523656624004215258968912226882082117618917873786541734151124768361860439189168320920919164088307036363156876951977357925082664676728802030623897981356817690080828826107425685265462883505816970904477475451833810107189201227255456989268873636939723761285646377456011978767115032774448591690051739502568495838454072560152711631564774798180921611473100919186943325554690885085784429412031702358887340121230926750496299063989132424608358702350201231854623865415286034231490411684379870132012449002968636882396200568121713694086703654114914228173571443741815287633234745585331687705515278384010032140353240462797002491071245260164542007304080407381078294541158857709333903768417802256001450552659645606027372928250579401582967836403899626293276509789237865902280187222400760502231709993046765615730452701348878837601737816748722159594781323735387518382944771233021399643418309527433807322620933447719381690647944519438370052578250431183840866686259425243519543228915569068848429706236021588998680859995193412272204279801602185398524501077207481629027688830803524581349505575968498304147986877320048676898663859188228536097304069491913814395824079301091939913962100112190255637593127143605021793834804739056931272338771817377639054247673492145467051662540386797989572618367305960269846614228232288578574604530672542814719965803057923331726857894103549984469432944987254838988654645473324655952688035919870635770992357016901879022160742100580538648982312054063855807805343221603567564552877963286651160090357041467743286190862719579983704254638279896905414270832099050098572117179207472674056818085074530160378680496130024786808611545006800703871439814856146046456522776697701078403771246400665128800856961718188125762285090229164761991557616555461892528345915022562850112764928588599446001281789000789453725700822041799418845970989438069660161281223675695090948975469723786584262520339003496346304426750591514335694524096996408333908247754806918710456528763304963159657591444469487194375985810702945304614437294352143013643096788049997064054372413308476896777593352599639846934558339683543854114883707091879775201986463708814067392974921030962528211277741226309550085904161394705461129867000300405130630168693842723192930462056213542094717301047160127599071220350770170818462693795351628160109868932980326075207726791961284077181757614328058343306085144828758095945056118083182641162838843999142477792731251312541198617914985356828487865775388013935473207861957377514404875659610668446947066821054888941034079981640750250899038739527415616907154546692274702280098295326629162988439373737975953723192265146058040703056646967284018673155397214867089517046274757769708608008519026514242449480799644356943934531661483902574100426773188926988735126517673521851583545160484590121013543953626391125398815036781602936146864342051725598582397331704434957664101896760917041808244406416791885775374467091778326560523079260209925478736007944302869691406739628642696026209581831021656516566189140578834078186829719409951415515399473367395983230934039916501652135180868988788936229800975234553808474408455882140698749868720709986325486704028287217704674313169539900164333887423302345506613962285494341928642347481844265660355834816283581862167594792837056449079471137458777564821779246717218920442903875988336847448416711529330653880332751781801865850137659052121583896324090345370289422708220826992271225517517186478077391524097349068979007384232632002544887487799429936203644826286918124150336935276781601531516719230186220697598256044316994010420744983316248716665627028410486110607155360844923249215559081403400263463276286585590382597584740456533729719796649620754097439526940130287908013874144312527226391386164472253082921361729088368403119725863795855712526338173910363146145441877729994324409809385263714302780873486720904697346936877022651040614831123605264820723059727271544223871078665233134024099272053408013311878226705534703786113953494218385884076716356324574123027779825014065446705850547289941156124467632268715178607269835110572682177113234683122964114044941273849252038182531167568129619459287329448390169228637636785449539573334345935065769614418901019708304980861312366801462200443741418074222055493627482881364730102439643157321536369402795914810822107035940338987511360317106343140311553522921324745346942523765359651324075171100722539361584923673335410146694345555737678267525430628617757929251733427536164530486192087476329692988863797262446382951076300899385317421680220739121785480103542593061977038653508686619581907920979950598659044119054636850358910593854896606378446751525929446370253837894931776777627672058575771299313282596577628954280753214901093482904767539186576126474656038141328555790971213830574316863843149171437599071066608955467439246476175415397816383501452514592071707947462162348623495133066780480332312433513013871876296442262925684559885339554273146018211319340161711439183069188990952549044579325735189669241563559071958639121109979242556003281195090451678430379271017450743052251104237214608921495109673494312007781866956330187403757860648127247932121328115048437808038675237402948975601104760893967462229259334197689689959138717298560447455398301232097637238711667543571941732669274726579810984916036311366830888198769411483913847945158038399825725252952270454967533913657364317691236497518719720165757745054599683581328871149297673428361504458963228691967278095685380692133897218432627598628786117162944727281294118863838379687746182873971117697269173680447775179559824395423742512017095029090210800116801155556288276010255312563144484194536024819318313835789788127670440565141277995880400607717231355073786922391772037854714129107824829307207488876800828357430579712507872860072806056548003917250109542010391661760319051634232873130901683517798763353799481932505060943439505056642289308305541095779636038400231172233171417204343997553557015923975939586436352275429540212588360545985377486339926737007039620929904225156795766013735841062054051172789013652331956630240375791759322918343681745416903048910114705330957980047419825327929672645571570209356912893410880190186198196045626310192794959951394252275143103321477846458043554449157102283979564625380729852870990977328957364680214678793120049975268316231472973108191672671183924249516785233454642672640451933028259662212580006588548030370873226956196870416190017079340811334317142545299559748499338300696129106056896235230567262060830512663345276361247424611656965898327693206231796456488538442156035340003053507647836380097487345476525798495082689729108566401190297126790851079472926045529098444758093801979025296461794248552424417534073421579052180860841158130331128086167742256837774032875788219997347673968340636189830597113187601519573188853448514202690056146676614518125605800664627918489083758464113798539038143084880048245009359631752814264268249993692064510952208779211925652740335144906622732897459499996269763605473322237089829197129656178035284132432811141873411292462299075402277763869336634063450677724878094008987614934974764588820354948509044194566268169101506947516201854484073284390141510344226380817856569868312742384300624131532963375967473568424383290012113968168657943884453815383528892590133324888719239514688387243266909772013563138840780750764162377773706146067654745923743706934269439618951158500012898895155955385897926800858728027865831137698141283605286077244643483965105688900626021010028999536285842461503596141915283839807267852948448064930897570194799369115499468277980309287334773276469272130941863509326431478823080240699640392473613844981106200591296512711501398839419092116713550748505882937267934744288500437666755671994507851906641136117002234434527159868809332840110844730126476434727333745271763524041791434908241062135677233699464916520220845355130158186899606600457928373116082246805982841817055110932166250339779037367220943134309755233607740761505756163490259331825534141471908050077989778372225960588686928025042544211396347948703856080740859947407344030361138441930099909395277001581947813677885519695260497627279924599696681631297482832900599022190408669511082120652886489552587265843132739595236885600350784952625633249523056050596383739428127032118790633140352042757299524178447273840923576925712409741956584938365737097068965021205717906470102966682269585124122167904833909687894977737236251763244225932823126897396016139122563432068538923571095879632726396048402361963287199124536645203186100451617705861555308352433409394453537101047919555466080458402065348285938261408945640470219118480531962838900801668581587960052217591210571058409088665839126560768573071367881846342002110643260570104292832258088195110903001679197042440099882128985759160638863435317971635397320482462879079870608147321375637143314369948973385095103421976996235586149274410792153087694593751330775572024737133205540098075657486040749135606012361622295524224780655940670331113328241465964950889526673856517792699271410175546770788802130969804634304525706434353604267192593262103312690449942839573311827325731975064632902735221074574568535081578113370308801514515021536666566536466528395888373092639545748317252117622301696632829564898309392597846258141682805238864573104497379560694178395590331711964743646920505485242900969117738237317620656018370143146721060188868455914662836240600659648414821104374234325580299938596069132021135944196405700321478809422571855265474869007430265616015670581247096622291650061142317124235932032873874239539537743394530422042583457775704394551712864750690956989616394671503102466022942391547952211618252631162105662543112466561531914546848303524598325029310188006451967916426040589277111419166353319853269073585051972514264005290733299248508624143267313784767023252370671392172326826303227747244178695503312685112981922381651877063971085678141561407148800894733759370528979870783862858809183176307284071769166922740556790717067872166734601946026967086766314854742766881447819449351036713599585572548830315389754507059461274847379249548273893079294976996050295724098395408268738117439206134753601307000784213190815996978224246247370685218880548186667294177723306335431746759738138820999757064355522966675584667943198915084045816027777982907150883049880503713462432349827891503680504343576032007162634488893431566632354632275799776449709713397708667639631686721088263014111202977761385303172450309025977005483888408706533743979957895378227022257093429079554116278011333660271728711337481616044509483612697940076260566637845873328100858345156031935749684891036981823302626252332925459826821741908508957356932636554135437839657939518702164381904408187685227362141368271780284790216216756203415784271582696433897034550300648599982525469216740589801491743422037381356791666189247522119399132306129615152693610556305885296335787446701673743668014462297087028223798715869719212466094430476457585589638237083686353016735082125781403966965138327557759414851826252447481436633442438308173071367899211465889977382886526298970908366464746079237398453815284983715043326772571086289026757032425262471603050379646603998872580824890069476942316910063756433936761508416554870429520905893383683810817805276564571712134658643260937175537750674476335929091212714349680559867153376761942588664505764820686405188604022258849337151274852261595298239150855710856267546751777100342073647361095532940953862677313464431142844463744666903824181587280776674629422335351866390273649877112816112740570886800726745881001963887959760043950859639887639141743657088951148683257802716666736878441266127328197694259263555965711924747638016914611446470274866422205812516991459374250673620167184560858915616755697099506575223607422278026703405537469858520064912064688758343736192372232127413186046503554023628649727658989623336415410114853976089555725965029131099204545950326792001289328777666087334843522704903899365622651501224356515810988601523583175260779171936765820514126618766691213920667685998255552583740284180835384696303007842783199518184651420223190553118566652811843726154639510633477307602997470984009197817073732065542709405291180620799160882568648910028554692108304118972363471276176815009280352560402602588546463634954610698794262157653376887211941738650493844537666961658727777457945491680685061965195017142285,6535549512695962258526022461417252292496396329842139717990088958722599975947878581602606081666967427660977694663294862465029190566791694157390013605232946922633420539070849948073627183938289711158382875716996712873635194868245546701503283566503803774338857708221703650678991151268510465000552924738053293828224210938060238685035621957297556356180088415235325681480974139142239807652036301322509311451774273456492359106115118242157844464603634932948805623097795961592461149889223405502866011168630841821654514734783522486046933596923452766459210335574557988293888354399793694067524216342018059832711874822464931878141455319681834781674172729285128865953877216922119364132008895219605961537607247433221112597275422104341971348623731472212580969518540570446014805680816324866098363450015585213733739981301521826978504184549251574471042796378501769410449516320167125334151593411885411947995446379721152951481932200975441766208851367071375571023467988556961980301786959087063272875387505037476086681071372550912645508304740018660877311456865063088043641940140506560504225879889858979629271580203488624064216983455020552471982698296088618719066587259174712961072970411993926439276422371849903585864295778266423865062584782335057379490687987681210078410091164480765566771610142371998566173566067161547004537256346406663628296427852417499227816272681244264362304487676255834223435607574873572178249111456485687202090056925021253826718016390272876621229374788099025553983665198863609987825707166720523587928409121934364907140225855105173874170958818389476438142323106513554872460880861008933760722310142891922516417370806649482961835412298183366338054447473023175503796721349402282606930351354145227118386284032165777840474703467139359244915262249258702841439457801120503622885522519029531077709870112124752586230832806575015681608284098232222709373822932017049818280984709454552987839442776564827587435678694136866390388941996730718837791943519514989949866389732948445668210248683730880737917342481802523689617483522147760376886537462484072735803422857262623640631961051915328157691846237491113327897097199501961083363944196844380601905479509254671733210086739605669787853737688939984606426586346704493807545979532961984520135048737450700118285495707894046050716112248969451507127612795270873035246858292932857321567074562187979895183107352515763873942924656758767314756579541925124741993480406264966873576658728402497444220843336888755843531837908203852814861682334720488932506222939055983780695357348987452389008153638984076469255008608653503598105605621326773078088603851781423293141802985038987396940410893225321648481394529811518197893400612801553129848791873863016169767184719890634235958377232830751215962202023530360105669726767724300337725129633537005142539950968296526077859742603637965093004698499617441185422076269369336603065594189788082583338120700747396308049363734850843031219896489558504238801545978475200252594675023107696010199872923205766844503609888642289284597023920820843961370391034809198338274837977392902421140808610848737568749429925463906953925747570139580767654004657473459353495350017330596391352916107928562384841986418566341075253912977044204874388703943425777516130191838984428426816973941204737266043562232532344770576935929147853946446767700472055052413627116276716226744810214156675228459453206188761278984394204741964596269023129493033361879353732217637071565639320390700741503694417995348190071533251409346637,[⟨-3,-2,0,29⟩,⟨-3,-2,1,28⟩,⟨-3,-2,2,27⟩,⟨-3,-2,3,18⟩,⟨-3,-2,4,26⟩,⟨-3,-2,5,19⟩,⟨-3,-2,6,25⟩,⟨-3,-2,7,20⟩,⟨-3,-2,8,24⟩,⟨-3,-2,9,21⟩,⟨-3,-2,10,23⟩,⟨-3,-2,11,22⟩,⟨-2,-2,0,29⟩,⟨-2,-2,1,28⟩,⟨-2,-2,2,27⟩,⟨-2,-2,3,18⟩,⟨-2,-2,4,26⟩,⟨-2,-2,5,19⟩,⟨-2,-2,6,25⟩,⟨-2,-2,7,20⟩,⟨-2,-2,8,24⟩,⟨-2,-2,9,21⟩,⟨-2,-2,10,23⟩,⟨-2,-2,11,22⟩,⟨-1,-2,0,29⟩,⟨-1,-2,1,28⟩,⟨-1,-2,2,27⟩,⟨-1,-2,3,18⟩,⟨-1,-2,4,26⟩,⟨-1,-2,5,19⟩,⟨-1,-2,6,25⟩,⟨-1,-2,7,20⟩,⟨-1,-2,8,24⟩,⟨-1,-2,9,21⟩,⟨-1,-2,10,23⟩,⟨-1,-2,11,22⟩,⟨0,-3,0,41⟩,⟨0,-3,1,40⟩,⟨0,-3,2,39⟩,⟨0,-3,3,30⟩,⟨0,-3,4,38⟩,⟨0,-3,5,31⟩,⟨0,-3,6,37⟩,⟨0,-3,7,32⟩,⟨0,-3,8,36⟩,⟨0,-3,9,33⟩,⟨0,-3,10,35⟩,⟨0,-3,11,34⟩,⟨0,-2,0,29⟩,⟨0,-2,1,28⟩,⟨0,-2,2,27⟩,⟨0,-2,3,18⟩,⟨0,-2,4,26⟩,⟨0,-2,5,19⟩,⟨0,-2,6,25⟩,⟨0,-2,7,20⟩,⟨0,-2,8,24⟩,⟨0,-2,9,21⟩,⟨0,-2,10,23⟩,⟨0,-2,11,22⟩,⟨1,-3,0,41⟩,⟨1,-3,1,40⟩,⟨1,-3,2,39⟩,⟨1,-3,3,30⟩,⟨1,-3,4,38⟩,⟨1,-3,5,31⟩,⟨1,-3,6,37⟩,⟨1,-3,7,32⟩,⟨1,-3,8,36⟩,⟨1,-3,9,33⟩,⟨1,-3,10,35⟩,⟨1,-3,11,34⟩,⟨1,-2,0,29⟩,⟨1,-2,1,28⟩,⟨1,-2,2,27⟩,⟨1,-2,3,18⟩,⟨1,-2,4,26⟩,⟨1,-2,5,19⟩,⟨1,-2,6,25⟩,⟨1,-2,7,20⟩,⟨1,-2,8,24⟩,⟨1,-2,9,21⟩,⟨1,-2,10,23⟩,⟨1,-2,11,22⟩,⟨2,-3,0,41⟩,⟨2,-3,1,40⟩,⟨2,-3,2,39⟩,⟨2,-3,3,30⟩,⟨2,-3,4,38⟩,⟨2,-3,5,31⟩,⟨2,-3,6,37⟩,⟨2,-3,7,32⟩,⟨2,-3,8,36⟩,⟨2,-3,9,33⟩,⟨2,-3,10,35⟩,⟨2,-3,11,34⟩,⟨2,-2,0,29⟩,⟨2,-2,1,28⟩,⟨2,-2,2,27⟩,⟨2,-2,3,18⟩,⟨2,-2,4,26⟩,⟨2,-2,5,19⟩,⟨2,-2,6,25⟩,⟨2,-2,7,20⟩,⟨2,-2,8,24⟩,⟨2,-2,9,21⟩,⟨2,-2,10,23⟩,⟨2,-2,11,22⟩,⟨3,-3,0,41⟩,⟨3,-3,1,40⟩,⟨3,-3,2,39⟩,⟨3,-3,3,30⟩,⟨3,-3,4,38⟩,⟨3,-3,5,31⟩,⟨3,-3,6,37⟩,⟨3,-3,7,32⟩,⟨3,-3,8,36⟩,⟨3,-3,9,33⟩,⟨3,-3,10,35⟩,⟨3,-3,11,34⟩,⟨4,-4,0,53⟩,⟨4,-4,1,52⟩,⟨4,-4,2,51⟩,⟨4,-4,3,42⟩,⟨4,-4,4,50⟩,⟨4,-4,5,43⟩,⟨4,-4,6,49⟩,⟨4,-4,7,44⟩,⟨4,-4,8,48⟩,⟨4,-4,9,45⟩,⟨4,-4,10,47⟩,⟨4,-4,11,46⟩,⟨4,-3,0,41⟩,⟨4,-3,1,40⟩,⟨4,-3,2,39⟩,⟨4,-3,3,30⟩,⟨4,-3,4,38⟩,⟨4,-3,5,31⟩,⟨4,-3,6,37⟩,⟨4,-3,7,32⟩,⟨4,-3,8,36⟩,⟨4,-3,9,33⟩,⟨4,-3,10,35⟩,⟨4,-3,11,34⟩,⟨5,-3,0,41⟩,⟨5,-3,1,40⟩,⟨5,-3,2,39⟩,⟨5,-3,3,30⟩,⟨5,-3,4,38⟩,⟨5,-3,5,31⟩,⟨5,-3,6,37⟩,⟨5,-3,7,32⟩,⟨5,-3,8,36⟩,⟨5,-3,9,33⟩,⟨5,-3,10,35⟩,⟨5,-3,11,34⟩,⟨6,-3,0,41⟩,⟨6,-3,1,40⟩,⟨6,-3,2,39⟩,⟨6,-3,3,30⟩,⟨6,-3,4,38⟩,⟨6,-3,5,31⟩,⟨6,-3,6,37⟩,⟨6,-3,7,32⟩,⟨6,-3,8,36⟩,⟨6,-3,9,33⟩,⟨6,-3,10,35⟩,⟨6,-3,11,34⟩]⟩,
⟨0,0,0,0,0,[(0,-4,1),(2,8,1),(0,4,-4),(-2,-8,-2)],0,0,0,0,0,0,0,0,0,0,0,0,120886779562504100882344292839624723834459779983858691428553495189422600981725365272256586051441524787845250458860597713600132355304340203059366583929570379237502409128219874840208914057166711342545707501801599850350285278737158707126116802963212434191699756860973826417619044932123516834676024377901058,16185581346223889772798101827827008536038868933488611701030978,[⟨5,-1,0,17⟩,⟨5,-1,1,16⟩,⟨5,-1,2,15⟩,⟨5,-1,3,9⟩,⟨5,-1,4,14⟩,⟨5,-1,5,10⟩,⟨5,-1,6,13⟩,⟨5,-1,7,11⟩,⟨5,-1,8,13⟩,⟨5,-1,9,11⟩,⟨5,-1,10,12⟩,⟨5,-1,11,12⟩]⟩,
⟨1,8,-2,0,0,[(0,-4,5),(2,8,1),(-2,-8,-2)],0,-4,5,8,0,0,0,0,24,0,0,0,13114775634818799042610315027446526326125940293495736947416069064182789316020785483440605196460147900055742865558010410013887090853566793130064981810299984831118850998625630208874350623101477361062855651058802317766990067885879835298503994311191949599895439626894327689881199205625406720626875968806981929924302793496998552152123864784692459130347082346930142499816796666778896352575536952395242885120366663676477554372345524311526570362451017548665905003083056118577382752173933261664210631710441073482972816697425666112533949541143738323988882485038281975089726665430659000976514354136283195676692346563777642312703824129271451917688478716028940385653368554973150368166631583013259367698502201052611623861785540039005500899084643135238687350877126838999978444575651397179064720161825439759411749170998399982132477935368946835909497020746680147572464177918301930433345824073846658404778656329676772932620072122516702682828165542148741096890805960612805028936607914318044762019274403586950730638690648988025948252460193155004209714657554614125591091468899488764986935988352946130644667063283364829922422674238248971876141625898405171720057785055380206676288349456924394502171638780023979158312828572914071919181827,277661573375673611667057862026305329387148005304170507966339113435230662273313117066558260276693075256540504905626346269458346124657129994276873693713330206735982269506986386176953785955917508752024776893472888408220648352659127385775887746465859,[⟨9,-2,0,29⟩,⟨9,-2,1,28⟩,⟨9,-2,2,27⟩,⟨9,-2,3,21⟩,⟨9,-2,4,26⟩,⟨9,-2,5,22⟩,⟨9,-2,6,25⟩,⟨9,-2,7,23⟩,⟨9,-2,8,25⟩,⟨9,-2,9,23⟩,⟨9,-2,10,24⟩,⟨9,-2,11,24⟩,⟨13,-3,0,41⟩,⟨13,-3,1,40⟩,⟨13,-3,2,39⟩,⟨13,-3,3,33⟩,⟨13,-3,4,38⟩,⟨13,-3,5,34⟩,⟨13,-3,6,37⟩,⟨13,-3,7,35⟩,⟨13,-3,8,37⟩,⟨13,-3,9,35⟩,⟨13,-3,10,36⟩,⟨13,-3,11,36⟩]⟩,
⟨1,4,0,0,0,[(2,8,3),(0,-4,1),(0,4,-4)],2,8,3,8,0,0,0,0,4,0,0,0,141263123271838817151688291031254852701792555769347239029735377911527540181377240606067221548637472042304169044847572189268574254215632654300553471240305271188795035109015174900438389122405355051235676106864580593718188914690539034243857141602317425783429861933660827731953673753668765897706623527578291326927163215098089478714229087275413442699864878596126311322446621243828383255928974632036764955832916847699490454907542539423689955012953655679740610140959408923270335689088313230567446233118105335328713895049612982115547793768647669856244088165228606555001069167778834752123901030992657728509591296686100579578855559102990597157852229485536860199897050001667622619644375042515171438813997034670201552410793305313632188543093957549775298174870533178696932782038963329474606073432987368192079774735008103344337840809436704419242206479788392581952631532446256796518759547975829337861121760973782951490357465659975116457015492464928576758019747065468762845626937810383504877069695306229653011641793898415869107089379439132929884578345233602110830635189470215521644071166582158572467976801457635385321756123366738562725572272987872668907476393465438258198737048242992621464806223623228692997777512150390361903930892659254804059412208841510167668593471890682187070511249612933468313047426783385849692456247921348774851632591794759752268977177485703280607864483807401846132551649010331091900803552390610372148200419572717963725858323525487810705262193548614865129197749782895786947936436079842883991366079972433841493145643241120279578407868798658843600588582352150698783371937368014816448256925529974325337939985490840187922876797935487004411042127682644192741030630388225880161975010794396456428887667612183484338796625072974705419612920804984679337757914003499384399457678366748901700671453223262053908320064708289279137759769164065965302671452229610260441979973992548527819173219944821321479303199264080686232161857823634183414508609234156765040494482946989904494552152470671919423375540611445476097204801694189507879155789530226777441422609305543836653197077622192910465076430900253080951101531392817697631077526237742114293650275930834130041457931698420805217693362289529621220937918454969777174842899033261074136465843971432568776499740272534864615622616286717212052608785041786104616176525694463364480904792371320279980447597769865410201212444314603773700590929705518309096879304512642463115730901399708558917469852696592,123576058280697038785987721925327439538021058707820477056206520990938640154799777881753850829382420933866014589094576075375933793446780810589002982519182345611124337119120179933375096922057571507926570508495049441476538518744745118120976898969590585024699907768207162237095339717778325636369417973204611403412623681946030503587868808342778823733443322274979275691768883426272016966226327376372760582626981884941460916892659848702249341795259551785373713319010233201891944995831794214197526608,[⟨6,-1,0,17⟩,⟨6,-1,1,17⟩,⟨6,-1,2,16⟩,⟨6,-1,3,10⟩,⟨6,-1,4,15⟩,⟨6,-1,5,11⟩,⟨6,-1,6,14⟩,⟨6,-1,7,12⟩,⟨6,-1,8,14⟩,⟨6,-1,9,12⟩,⟨6,-1,10,13⟩,⟨6,-1,11,13⟩,⟨7,-1,0,18⟩,⟨7,-1,1,18⟩,⟨7,-1,2,17⟩,⟨7,-1,3,11⟩,⟨7,-1,4,16⟩,⟨7,-1,5,12⟩,⟨7,-1,6,15⟩,⟨7,-1,7,13⟩,⟨7,-1,8,15⟩,⟨7,-1,9,13⟩,⟨7,-1,10,14⟩,⟨7,-1,11,14⟩,⟨8,-1,0,19⟩,⟨8,-1,1,19⟩,⟨8,-1,2,18⟩,⟨8,-1,3,12⟩,⟨8,-1,4,17⟩,⟨8,-1,5,13⟩,⟨8,-1,6,16⟩,⟨8,-1,7,14⟩,⟨8,-1,8,16⟩,⟨8,-1,9,14⟩,⟨8,-1,10,15⟩,⟨8,-1,11,15⟩,⟨9,-1,0,20⟩,⟨9,-1,1,20⟩,⟨9,-1,2,19⟩,⟨9,-1,3,13⟩,⟨9,-1,4,18⟩,⟨9,-1,5,14⟩,⟨9,-1,6,17⟩,⟨9,-1,7,15⟩,⟨9,-1,8,17⟩,⟨9,-1,9,15⟩,⟨9,-1,10,16⟩,⟨9,-1,11,16⟩]⟩,
⟨2,8,-2,4,0,[(0,-4,5),(2,8,3)],0,-4,5,8,2,8,3,8,24,4,1,6,24454483036999765193672988554403006772979258284144422592103668832267157902917162347864405889335931133832516438443493685929246797328844843699688719300004236971178731040746254997165732758786098149615713386230450666796604987230081239407557348692780808233746339613884898394113420054659366907278963215243967881178356179633007118003429846548506669158226783152268499866921716295095214188218916199326143037401097271993499050235607063477122336625577634996036792079524771160216949754375335870379363973305973395538334461980605477861769833688553025375743611871219213530065857307110109821845138413376604957475776743827304893282476622562733574619397752870302408985666445311853147204766086781957765123527298261119484596582390503771775339511106253712860137706969140349044073877600167274534126538267390057688664683629343366625287391481408597232154583661653126194267558605340392421513184099549839001304970667808730091234342802992711468860732081665001124701990940734290977166361975900224847211875209930275746494083489315181760251826841560293341177283120808282273704026282534856284821959226800491334042245246080137740458511922078046380988165449158816132482540104264662005331543887262442136774620029626938641059694053434037954816196923817537089121625273542505746066071461733649750435903276604098634492114630218000739486160183302106177338871233881204165578886676243817621551351314157189175815186742758903804496833905218345448672777551297944373676321766160629563415433785853265553800000004729598520147416586249846518295287335443262203409827040525397314894647456103707529287474891817557989203620968563303850795197353337689741868077480682588635019574865128783423055010398847271855497427523098257453841510095953730539210009505264597729487710033338211999566249406374054576421324101873764682443275989070521258984052368802192932680853909745250660424489691292595833888162099650655722107053315287500007444843880541613567044720568033488308560709475996755654707357917970760574954674391890427805803964672805181572205816724266963524144720175110804909991072429436254935094457986471979783520917977351137504801726107032116270378599468412596569074528528816563578151829359444292994357932725742167797129508684026485865206567140428410298645758482891639085762170302779224672160010246893351050386440507773879092560479326449042519902139342577181537453800575439229339802203046240788960185303435583137069069833015270549787445285757327850775841283647998754719113469354925936705457399106583487196804394345861597928160470359384816821150539734918302148716702410629725655168058600626466784803988923780150328229069569297201926196532520859166562451643492523929107736153657693147516164725645706701533951169290423211692922737635934085984954845469280753662120134990179578814755057265247277514985855681738860214304251173053333226600084598605465192987854477048180616376568215817295237121884368524192368952230636484933737503561206623604690847449542815226356816259785125560617996021464898564850327776085571448670014234300040393738698676479784581898372480921674087134595596307694065612200976630600053832753222665115734309825686786176132475799464548788787573434201559652517440378419285880502666521544471773353178542936751914510222735263362605288451492127060373834669309229983993348665737360656307020413501384466223183788557340414519850904353279128739463383523881019452437791089402458015357488882978933981299583303794528513655053686719978396588383739993659102261351753305340143177308546498321243912901302966012259827727321784322303056648447784555212761478942049110652241141573864220458931855445227837267805651937475405008263824406248016231149634747777003211929536463170587550509382661378584191696962254856721782068141541330799092245610947010422980825979898725473143137211787449974260716423827803495161955378623037261755368824497587989810471121100981759404578480450363515896782525497857272241451718781066184225609471902263634803729776426922421775880085246055572077829369714849489623905357246002381339640630629787510641094539631334674650281661182140938109273242144747457407004543772327474732262668277702910077840583375210825216478908346616140263181891483446650370122298245813044007157574685460354111267750281434197502421176418591725261945925767710557346501237605160255641371792723687142084873685274510659984145701739424358471402487933338734706069455168213493139980465789428200210241683544422264740308614254998283466142557533003651943692420586900579435480914345325598492982970090299211117398239024443873111493888651303327036006160032582849543570635968437585152118415555473163052532353177072954313397572368227544606905773965719812946428267583713340706075107701500405517797469901226172578095256981430518874781542881292375531338602764201802106264156452550431283813091298342218846901116502983896890629325034558239602141877091618914216711152279817008476440585502304819763450498412305637196712859438728186978424701647031529049325674376368696206910542369716504032049924658999518644821281925124328777064409668468634017068385502681301687047048435664956074303511463164240472901296143731779838565647647613933322685456554695070231584897792382285136953045075520411327285502713708410333378285716635007203309921384121962908428944893671887388481878865466586221468284850808766330350652917837561344702278164754439932886643604674870855186922697912878454175379481777232617414224313996834956425087138135889101529757619703158458809926079780945096712995906219791592991431368457211962674976422906821917697535143603558761799480336404394017282964657200490322632836690612307969774251556493896879213831706780609825496208892928258341552863752304054978608778454759436117940052296894046942416710457884799237656879246987496187017057960365647667896822994074739790321354935590596918903924685784982724075696950621975229017491276812271685190091272154002565539997382946743210030522190037372144901399610539938859185439252228149176700888107029097498683098468625353587291040129202911006552699817725538561580454631415647913472332609727846675848779291011770383927130504229436365260409628804408573109178945566818041192219428995549996811758645248959037379305067476358235898528951898714783541255175461099152845253416027063853280678078257579241897110031291387535547990984677297552318947325338143885861162574805621251443338038204510297167949666835000927106891579038099608944444872945581304220765831728686172074108212051218957927911513494309601215423172060200626083286899030193254315493949598540755417110976011848744266278328282627216368769957331468314603492999058074699559951908493424426370459255094133112139933503089205020298441169002176885775510582653717966165807584122904623586594808001306541459016369443597601240757542057101951321045989182347317694963831418757380369113590766731368849544425178861453583022096693860235810178518027022519961589534075576716498737619543625712705649146575442805353642691645660972001508884769647035648014486098360639590130601016229202549319115724127044757778776700873563906588479257859906764056385866005149348225245131625885447029733906579632405124971704014529531432091624959372474331117520571643370377015864307587901486747366487518922069571829071549179992953699858274226464970077036363608172368760607705799417635538343787874585917815465826381323218685042343249090635746218620832170617129070195313437798820287927355343044140890038366512398724399920226467443271985265756592512889702576989972351734335056004349614632692057664982898609640457695129583007488356549948674290785733411458720407070661162727846028474389809511979090157748351583188386087549979052981666396905694995315358723568216198920808225344475466295763201809518295796021015970329221003667918936083292593241120362793995162542271216769022376667337820508623994566328281147162463998300273918808333272190267035468672318954431043418479536080760177797280541314692923864510061810703058244402228657382203973822705918366990019842519224505692015081160454861555556784721511005352322002953643515161828315852402895976876508092970921661458296805434443519200794367186760534532998962813134016831994980842708218061204537372303645917337621331195541310838577102908005335580756805213663360112940153202727558101055374318870510181892194134590759095647005054849797376052548861313081625310811252930081404344704726683977419681721395974174610424226947042408706113811668099342247669871028100300640891803158461343356723268383344444242843108721936650135248894499684681763609688654835839451470613017797834364628407619135496552025837751761531223641969515913574702165925390313237597116568551285860556190010305172245120878777719492083354004694266846084466069690964865910365148142261366118792984084753009250333347211477109275674316169617366213223214418274195879275997159590775199771291709672993451383071795434301355161889105144993044565612945480204744816455147917084028877870463375467301091549453152998652490736941541994307400534606720144928796458395677704814030881419462976500169793623613129912723525677628203200247975149955868141248708069421925507724605385249461607333118431596602756832314686133002911777617954586020538893924238403960429566212105879423497164836149889875588707744178492116668274962162594213603987393958928811024482092762421365037953261777934842271661920321870585315878798505755879879548091046761239399609053343545445068976682606048453836148205072062308576490422701049047505554397201803587563680457419558555533652432482529098642350989510848544531498654131268119523439288328062307232218990529069729316250370108966449055927281871131069948031047444828650610991923579009160511745148722261815021611503249487327474845006600906023290384657720536142577454523578373753658625426560217845770295964430067084301408802367310225758083047736439406903911618512996948822988018895958106053767449778712701630041597060508917019991458788408998732777831177066648281396035601,891763078522416534200466736736549225749837359978844361334337375442410809498711063649292892865950484932146010190491223965622216285826461703010371911304779645846027894034929966824394242105882948727549977420493137061217987782290724891286444603890137844008022396801721117527477784452731279586437472358344005485441358735790176469553156328735168072578616028732785132513425140796269342929044131538249174184172419838713818756273654613192093212160847844657533182926186697567385335086998952221725636240179605551323546125433116927638020256807363895803454567730832319979235371050945453366019714672114082590612565868633024362353809844470745101889044791947397096737353798660393114635443756974351910857549301698484212926465457779815750219456183537833147961732856761432072814255397600733076961109647603245559424198647352036451633528276180097360790042590722803608193238923556880178812098298830057235740236915036962938026167667493894077668081555189687915893181665602523810586646466296011678210402589422027252886224229326547498350553996928394416643621923438991962387230419004766221479956496431859498190871530415972018305740318653502834069959605059435943355458059260600744780116575250498368673627533175027378521090918328772141728344084805015086423808353904698326420749112631211952807184888632605305061628759929458987674383366846638935624827263543128765178621433368044551102953528448337074652092891509185319544404310829289084812747786671454667588015647773524820539100160419589030546257148707574614058891805871029597250248501360317183147256788354603729433172352000825046688002172123840582897694089380727337314862771160967532907118597674623245666274175354427231373021427214258136432706971658991321577121365202073308888338528975934096387909961039037720641114619685675898715030796815663159072572592919715228259728627777980559103922920997989691677296007595678653606823402598372384236129235946416084098003380593814190312046994346934490598797822971629265078530179162597616358912129962248110161,[⟨10,-2,0,29⟩,⟨10,-2,1,29⟩,⟨10,-2,2,28⟩,⟨10,-2,3,22⟩,⟨10,-2,4,27⟩,⟨10,-2,5,23⟩,⟨10,-2,6,26⟩,⟨10,-2,7,24⟩,⟨10,-2,8,26⟩,⟨10,-2,9,24⟩,⟨10,-2,10,25⟩,⟨10,-2,11,25⟩,⟨11,-2,0,30⟩,⟨11,-2,1,30⟩,⟨11,-2,2,29⟩,⟨11,-2,3,23⟩,⟨11,-2,4,28⟩,⟨11,-2,5,24⟩,⟨11,-2,6,27⟩,⟨11,-2,7,25⟩,⟨11,-2,8,27⟩,⟨11,-2,9,25⟩,⟨11,-2,10,26⟩,⟨11,-2,11,26⟩,⟨12,-2,0,31⟩,⟨12,-2,1,31⟩,⟨12,-2,2,30⟩,⟨12,-2,3,24⟩,⟨12,-2,4,29⟩,⟨12,-2,5,25⟩,⟨12,-2,6,28⟩,⟨12,-2,7,26⟩,⟨12,-2,8,28⟩,⟨12,-2,9,26⟩,⟨12,-2,10,27⟩,⟨12,-2,11,27⟩,⟨13,-2,0,32⟩,⟨13,-2,1,32⟩,⟨13,-2,2,31⟩,⟨13,-2,3,25⟩,⟨13,-2,4,30⟩,⟨13,-2,5,26⟩,⟨13,-2,6,29⟩,⟨13,-2,7,27⟩,⟨13,-2,8,29⟩,⟨13,-2,9,27⟩,⟨13,-2,10,28⟩,⟨13,-2,11,28⟩,⟨14,-3,0,41⟩,⟨14,-3,1,41⟩,⟨14,-3,2,40⟩,⟨14,-3,3,34⟩,⟨14,-3,4,39⟩,⟨14,-3,5,35⟩,⟨14,-3,6,38⟩,⟨14,-3,7,36⟩,⟨14,-3,8,38⟩,⟨14,-3,9,36⟩,⟨14,-3,10,37⟩,⟨14,-3,11,37⟩,⟨15,-3,0,42⟩,⟨15,-3,1,42⟩,⟨15,-3,2,41⟩,⟨15,-3,3,35⟩,⟨15,-3,4,40⟩,⟨15,-3,5,36⟩,⟨15,-3,6,39⟩,⟨15,-3,7,37⟩,⟨15,-3,8,39⟩,⟨15,-3,9,37⟩,⟨15,-3,10,38⟩,⟨15,-3,11,38⟩,⟨16,-3,0,43⟩,⟨16,-3,1,43⟩,⟨16,-3,2,42⟩,⟨16,-3,3,36⟩,⟨16,-3,4,41⟩,⟨16,-3,5,37⟩,⟨16,-3,6,40⟩,⟨16,-3,7,38⟩,⟨16,-3,8,40⟩,⟨16,-3,9,38⟩,⟨16,-3,10,39⟩,⟨16,-3,11,39⟩,⟨17,-3,0,44⟩,⟨17,-3,1,44⟩,⟨17,-3,2,43⟩,⟨17,-3,3,37⟩,⟨17,-3,4,42⟩,⟨17,-3,5,38⟩,⟨17,-3,6,41⟩,⟨17,-3,7,39⟩,⟨17,-3,8,41⟩,⟨17,-3,9,39⟩,⟨17,-3,10,40⟩,⟨17,-3,11,40⟩]⟩,
⟨0,0,0,0,0,[(2,-6,1),(0,4,1),(-2,6,-4),(0,-4,-4)],0,0,0,0,0,0,0,0,0,0,0,0,332978196867569573547767821105141333074715381084625055467034834001200898937605556330368977508356540295049349601912471609020074821106463521206573576432549237608375717778799629692637379549288695666032360213809815230914834563198237607106907422443557052951023802533638796230665672698114281157884053758489917376838523207079059711389712599880622951586438285718566237620016268679573231890675185344085520008228719068274122551479157124041552890858411236951882294150086796108438999415323040707720831305568752015103811482653010113307305884757988302475296074568967176756512656954058341204960763956199993027431479181318,420365209430598930530625784122904035439624887818267006752526307484247863930869279351568239510241168881711454372211307593734,[⟨4,1,0,8⟩,⟨4,1,1,10⟩,⟨4,1,2,11⟩,⟨4,1,3,18⟩,⟨4,1,4,12⟩,⟨4,1,5,17⟩,⟨4,1,6,12⟩,⟨4,1,7,16⟩,⟨4,1,8,13⟩,⟨4,1,9,15⟩,⟨4,1,10,13⟩,⟨4,1,11,14⟩,⟨5,1,0,9⟩,⟨5,1,1,11⟩,⟨5,1,2,12⟩,⟨5,1,3,18⟩,⟨5,1,4,13⟩,⟨5,1,5,17⟩,⟨5,1,6,13⟩,⟨5,1,7,16⟩,⟨5,1,8,14⟩,⟨5,1,9,15⟩,⟨5,1,10,14⟩,⟨5,1,11,15⟩]⟩,
⟨1,4,0,0,0,[(2,-6,5),(0,4,1),(0,-4,-4)],2,-6,5,8,0,0,0,0,4,0,0,0,141850089153358028716256946731282026098843449535433120440366792920248142602129226577633527620506335951488009396930730631429508088588608952048043813526713814009883971354408911708368245360825346770144919072479073144394214449969014776167968926615454398249856539801989554119299598703332869238144464819455390782514201987759615659976423719055414108793542766386327734056332598832228242276442681243174836963628940636235340448180085560651148025877553368104252511017292544163673078482106553147806158633290911884591619942405242531077840328292938325336762027972723980166759321373246865310756175682610510457510259770388289213190695267408019976179592568794351310915746772279853877444222285882966332921215658051562353631534275057101405287458803876960544872692463830061583086667487118541316320451423211890747876537439321665045005004009809369132306387128484278591242069415639503734935761615810445430011012315217555880875425256374966525238039432942718561603378578543061799263338416879316321259747712379479670336270581975603436916697610290207352878660436790010064874663882850790159315228244145524642627496946408660904495426472484758940624587102916802809464087098767733456258462662905599496272121606242651480195828968668325765407701814643432619132419124745634316356410866807336886023590515585751916903538524204103202273126882458239833977013035606695875974248315828010428828867689083780103653926344784688369420589919250486861699171292064680265515389076787032920531282786010592827202705369453512470775934092559757341657119527930961570665823646364369909158177859254254580798213156890389893862139842391399762738837470504240394125824022846322296563003744676699917343254776206049306906349540189629263959124283948879175345569302327033552029860430959492911886954222930828737829088749896418926704169434896164874793508396457919858682514638658347210794345335024966788718825614995562005322207150164080262194372279826451621826238930059881491406881077644422323095301671454974991647031581632613912568303399725249613913738179703028490818917005864086066554850755629780859262904947616275856564784175613011168974523152984184126156378838991458195904519324924705268278525631685049659655186508766405511198855910818858031306859478814314634903597371965332932352546745752768182540781224325844785408716440777288157391218459962100206223467213236099016412192792306219792646580778242225007246859271460306454684716817832542335144768914276728682768166074586431534426113211450132,123673674307239971244091287524915839568839680009496137043587088547340760707560654977158511197973987320181540684786766214182800813721891197402556772439989724724902833822335549041077473033062976147881686188191246566618095467291378648779921937440350785575859525915543145620335126051493865153733753213614497863067159967485518360061440193416106310539853551688300874003618133325292555667447960159619086512101002940561748832713486961941342571764197593643245847571736422620937956216636508906147431188,[⟨6,1,0,10⟩,⟨6,1,1,12⟩,⟨6,1,2,13⟩,⟨6,1,3,18⟩,⟨6,1,4,14⟩,⟨6,1,5,17⟩,⟨6,1,6,14⟩,⟨6,1,7,17⟩,⟨6,1,8,15⟩,⟨6,1,9,16⟩,⟨6,1,10,15⟩,⟨6,1,11,16⟩,⟨7,1,0,11⟩,⟨7,1,1,13⟩,⟨7,1,2,14⟩,⟨7,1,3,19⟩,⟨7,1,4,15⟩,⟨7,1,5,18⟩,⟨7,1,6,15⟩,⟨7,1,7,18⟩,⟨7,1,8,16⟩,⟨7,1,9,17⟩,⟨7,1,10,16⟩,⟨7,1,11,17⟩,⟨8,1,0,12⟩,⟨8,1,1,14⟩,⟨8,1,2,15⟩,⟨8,1,3,20⟩,⟨8,1,4,16⟩,⟨8,1,5,19⟩,⟨8,1,6,16⟩,⟨8,1,7,19⟩,⟨8,1,8,17⟩,⟨8,1,9,18⟩,⟨8,1,10,17⟩,⟨8,1,11,18⟩,⟨9,1,0,13⟩,⟨9,1,1,15⟩,⟨9,1,2,16⟩,⟨9,1,3,21⟩,⟨9,1,4,17⟩,⟨9,1,5,20⟩,⟨9,1,6,17⟩,⟨9,1,7,20⟩,⟨9,1,8,18⟩,⟨9,1,9,19⟩,⟨9,1,10,18⟩,⟨9,1,11,19⟩]⟩,
⟨1,6,2,0,0,[(0,4,5),(2,-6,1),(-2,6,-4)],0,4,5,8,0,0,0,0,24,0,0,0,743294460176884137540453619665078901057638289173200101395024754855852776479123134614281662944140797481288138304788100766766307964353510779682747521671013689306960983233684682818185405252320191321069630444695835672805640152236842778741935347414660520464944796691131837096629321627625339914283178716835659637316550809768274691794819541544282791396157217266815012710414790314437848703358240376708824538110230257602537124766671351184422847040387602502694633935209347461059876438282811840866842202768872420909577600526111195496871556487903703124190107368154717360445626653311421481223476719436211814893371151484094870535748431893542956373079486250041281797208262256660826681267151459818251914438022470312667088050888079970337845874489912098180075345853939902086815102133599358907333296288780402833369529886102171811818250454359288799519390978248910780422980814839595261364205667087198098175209794781775331897517062666076736066355792282579529545367340723139079149775960549762109200635419924932501504106262857873198988849772923039604585343877694413118678806804942032470018269919211561139873466075780717866275072726930064189435489191580712993562518097077651132573373824652034961451568459905100313397231988980266075439137853090884511785811476880914880784034518438685460274812411964332951936950067619130728414205563269008119862592617332136863454046150871941148601492960491625047425492604338140460504064828914153645650272932366451714090727565258581656032119905191910283710053569392595181442182256813180979948857962564984863264968630744882173095331309591793395127659755085756509703415337424749983948026302266182542965348384313914646647354487687026630447071790543816388580499820174606913251487870172707804504271047649910061722858739072477078998049778031790251593155348011842529193873214842972299751029533306143857226659012275638215209927588916679540173350628717407268589831894505416033240651624010662731154467612653437520380523677289602896078447226209901020521969076513201733822561112286662999211099146346055251310985628779548217331387495562958382252844622346425419625512506648056711495095031376230309489981443942337647911664086926489341554734083228058382430080907029915031260291213087144881389519826231653517201212846064383837783045826696592168505302281188158222872375494695933099025897870700034797098805397800677601330088717060160722571430003125945871142872612626055299717930963787210134484531466240251984820768290039461412092743193313287,123675131262818781586834082058788348288053027723082412818864846442659521759074234324903745160759727374431622146286607463419598838413810547064134259673773278611116692857692609949286645201280473863045777373117277188833281638119038440090090880624641107320966934771370451708430073665263817706362350960296898998080325836030650701944912011868296343034572525533908474263270030777769625975709678995976069144683424087508763298575476619740696270955453054347250730980939611123089856114772623326303895559,[⟨7,2,0,20⟩,⟨7,2,1,22⟩,⟨7,2,2,23⟩,⟨7,2,3,30⟩,⟨7,2,4,24⟩,⟨7,2,5,29⟩,⟨7,2,6,24⟩,⟨7,2,7,28⟩,⟨7,2,8,25⟩,⟨7,2,9,27⟩,⟨7,2,10,25⟩,⟨7,2,11,26⟩,⟨8,2,0,21⟩,⟨8,2,1,23⟩,⟨8,2,2,24⟩,⟨8,2,3,30⟩,⟨8,2,4,25⟩,⟨8,2,5,29⟩,⟨8,2,6,25⟩,⟨8,2,7,28⟩,⟨8,2,8,26⟩,⟨8,2,9,27⟩,⟨8,2,10,26⟩,⟨8,2,11,27⟩,⟨10,3,0,32⟩,⟨10,3,1,34⟩,⟨10,3,2,35⟩,⟨10,3,3,42⟩,⟨10,3,4,36⟩,⟨10,3,5,41⟩,⟨10,3,6,36⟩,⟨10,3,7,40⟩,⟨10,3,8,37⟩,⟨10,3,9,39⟩,⟨10,3,10,37⟩,⟨10,3,11,38⟩,⟨11,3,0,33⟩,⟨11,3,1,35⟩,⟨11,3,2,36⟩,⟨11,3,3,42⟩,⟨11,3,4,37⟩,⟨11,3,5,41⟩,⟨11,3,6,37⟩,⟨11,3,7,40⟩,⟨11,3,8,38⟩,⟨11,3,9,39⟩,⟨11,3,10,38⟩,⟨11,3,11,39⟩]⟩,
⟨2,4,0,6,2,[(2,-6,5),(0,4,5)],2,-6,5,8,0,4,5,8,4,24,6,1,24480258513191596303086757891201879466912447898817145931044853946335779433505640203813864018629343727537892147207629839674510634912874155457969939418673460697320855012570403002817912598578876656005150509647217643171592514487190711577811941497390481932879073130905829654605756373717291667530824642827929980785743620799093386038801141273573092248833878407351861565732676306547376431612697198838150217461216037785750047216429556902764920014154698282377891986443834652403487159485173702968307796228224500273906418884561863957505283685319117202594094501991487290015416790092588247393541303564439862075551435934482975827565594340493621313094238626262976560971249982101680554779530526106284891813652471243705863419402380574974478252361039081334800047895774661382069077690258954976163954228211254082396563475344325098888195799129010026917939208816352298299098882941968702202041068932235139025142410723214328789207386465510076885624209492893463396970030767181414620304021821956365353061438087123545300184052809992774347826501886658457428407117962150891988382301760825195423763566652440936617830876771899655498053125914754085567689694893140600070999206414079302754424439130005001955222098539741642689566189102837304788185021467424006293403640451804848010907107591824217758207086059556453732089558900195427539723039075204213684170602104117053901752818718331347478847299448639214225062076143014463546872027952762578575924153223106075950491286984157383588117338949684448590490069719389853617341794057147923479746674741018139419074203638205376118957073008676929333823616156455465531142133175980626172636570331334802681426183160303554157244214103660206502176524329313897868513973582745926858998075226070140177106507345715212000243701701856668438019007667807283527723993342693658512214445440214489709978884441207329006254961398361160488231025902713048016824322958274451325459560479452322018117102012029919584597592469596055513641533030949399713768024104594603533865368088909354121079251720914223306864941383536939782037866136544802751999613496259558826067049941691253246461369209943776311160280562812010803784693431397011223125682028100802627656243121302211700853765873819454260934169725338811008249653177300202636749875376828204906644454232254145181779082920999874709641188139820520186894543934125256453100161562781612026984686446861698548101101532119052999883158883851924751225686815613121998214031538644126526782464857566000396361811196606523072371572468381608744451281050951143006130731387499892663297930834203479376717713356760870223443091339831556931204152196040410896284881920440474935360802184811070514150104188022117980158321525759021465088221421890037809799134049055169275004720697158010160533650735072730976620410128330888552586124785608849218688774923533563314414572186904460305999549609512555448631331815025354854450118069700387352544557937952194307000063772085057539255327085003071116199087428078404241736960032925771325463105915832288266557153891113763999472021043875443932077696422162269357354690760568929885961595208333043892010270104370562432863941379638159721399740390452688806511722142127147971403531475941395765529865852578233210144218963678062390561825383190239907750855898495212253799356640270160544117773275445719934810098120378888461226564312545234050619836232368285495847180456633987321997298089290287414819432714526567139240445798969729152433640341342601124216563817497539125632870344387909190071857378290685594402216277992414611017357979455121750934723110179952205012842175687890856673340601035637476746034261157718830606981353136172563828353268724669157342147967882373685009467241736429120246292652263953954371300644745047565437339036032340789131608349343974555199701591832220468766256421203888584017945468256460632753256407339162677731807866930852546887056088630521701025885134777154913361083173379953784108267074674462615086790085077745370408287859368587997748865476615443465598982337119204659542676764185641980167672599127281662201806164763327486995623293168545334269904815214892864909294096576004427413755041965323184557298197317970420344992977830767669458042362619986756332975246442207704170457876447133566694772532965046493054353940239200339931188726721329103538044118432586017459823952601951039330146066492906345979764688146791368198470734238617330716735567086686853219016352830534566645171854490874136048292418892489829057058134691548980342802120721359795026035156802045036473860841881312419497589458437890608757695283627826373495788965416485270171486484487383535642947774076559634980123215781494980335045146086583992923930934749702645298477508725439896257649322492594477109511258858495132689259315507559725746862210432146608248011285441927420971780202224181422170513333450397301466637497984383591854749911068126280088931512311556558446027746512949366363003179965294432812573427398595744225566600296803000846569655225063308005630684664697809311574204228301065545437402293793158242618189798576065395080566299245599873479301564320962600665926284400258191937505836739500877416443278911757345676495103014724125967402959435689815581383729400765329382839659444839438223344188144698393318748030354667376156954834387414529967696650798717296298152582760639942962322627426297945930306893601757804263110926933369433150517963965120806729503108967257860660084892350172008545649024056563116849190878216460788318865823752932332002794819672024033406756480916004675397962138840124826634719611730889597081012758939230634709736165438493938592606409532983705013141052434276907963882758857145239805301037636170931334537337703824666550695176861663258904589238135483347421216360998919713421607072492265159106829749106829309945811812582405101974519810890080498394354290657926065151505035247150009120255367220191990081543585384912722541225583634931212436462332562741429612264832011518459906568781343304875108865465044840434876824659113792170282423984056535472159183658193210740809655647089008806132000235940006821104950097503848349034428368808410493773861156609907333140344213490822619664488367378899990476141521621988332007350854049567854680928644803745256649957607912825195153936445308361544815788858392229635526929691316097566763948870488333195678892917774560638121782574457602637606572204780303210967311818658217486622662184749427618705069402845580997049532182533748311487075382594619903777621868872198687522622880032673480970802112801093529975269329255154852931895098054983211712988561339094434198923425352036985623796748765879548946692473694401315794716617114343336841500466343177082740468486431680911847416807115657230086133256051859596696545559614764162159387687240447888665887644798558826754162559269756533514177556452204934354094916029100382911817368079479742171275032083569533264696111739999177350969016271562126923996976900756964269695419043273650365442371376955178808071350236468177059823170093627518958729269695203120685291237042352860784693258634995220024801894798045588845554857707869229685439128432982002318525427358974638849806795116567683676119570950223111264787126262453796807208068866513069900455526679038979808550718941872020053718857060652348092446351961483305473838555346837197562779253682629373170637353218841065155231783385910754809260151880064382025812773221651487236502630004033646217363124981145066155662847033955871322041513941739059781672646524035182714162725619329400196389881480177781556912954466905782755669683751901769076054407483005327146755862546841366307478304530156915444728212878528620499533708899876201978827714358198463009126280313401975485281102078144173524273173094931272729731496348859678422730735342807857650125298308728183161031338280936598952936609394611098539121074302360088601674921821791718903155241666212323836372568992325868238765760464367334668634646550278439058064148926938331796664835577522639373424218502723998894875734132949001194376255593084790337577739096303978297178505321213826701040221005836792544477662772771989676225534103955906172866918824510704642242433790758495977281540023110489859022894858560905092166471861517051629355428447764126846611921489587628784862999181606586400774696716265039209121394619548345816504176461731332464570242770803059919298398253516326007221491476166759231851709762230313063451418189081445267239983416002799030614218923594816463117929874971804076853614823900426844814875140265226613153932201213989001850785805683496606434454240917219876567997429461387539923862249373188568621071632037871206917327807578275302938679787607102573078768499275593110937043312793161381037800080461660550465607545981109223705063659953797613826625803667263187191217099397747691541358728704031658450110168365092029641437298706319458741218738122384462767420694501423406717589050192129877210187125545150270592786539678901805732692295173328625080557664720977748020239944568091362099148013094412672244369534717450727758008115712596305734735882272540843899933056804309701338469762002672900395739905025982723167299260719926851916064400326568409097300107981682903041698186824288460828296809696327761427781465838558837149713164916476561695682457347328324580951104897624279032090586096274844109728262623177691116739508111056580347609256953914972471362277583266309562084406857593816335400580304311736320286885772780342237187317225394085672978854829146821355072138739650035713398295195625609325722625940493440448951888658434860389099859917716171107752487756431556661218369160115056821016132574585473017863112123532488293319268559384523230481212902363270948289016865644714359289617774514380326757897856071315501312918282434975100425106212944936909918387120714773834287405733045948202134640490175275831859416576582044937700832292623233007099262876093128986895433031990927909032321981395209199697064485623435151286828852088021192843013362759696776115352391500566,892453022764028580080296701833437807135366683534976457934578275834241626845328168062259844181944687486246891973789557947910105165118619432128727406250505630557061417908503781607655499232633446631418408305643715483586905337769822187967063857766568816216698146268509868093701518916615387606987684822901362849129816125820350267673417936625378389869870264245065819919127963546760019512067730914316497322503997815087134786977770206867026357036549170634672339700150361618181383419512192343949466652125547881086502277558542860982159311284980993494487927983226028201257460226279761981205431197476931245640832919981354931062387827499711640526205171618828736622461899652229082323374505311283527851529188912357381843904698987250130408868905405294852385950308917828428693973024324348353182789700822813793035628448374824712671353283128211117211107757199792858828468002755741830088439976000178299657805141722110707190336875856960511713406229484083068613048332005317378483578749498463141877233898966098347076874609833730898934472363645586873753758913471440464403021443949106384350713541453263909920780088229551839883699723891124858007047205654821911427990745114329514293693055571866501403986695458781091756309637630596136261909780941048396949827540753050364175372229934179885320519111720014506437819773395470625676468388850374421725642219705756233417707877040302924628484371493619332410473846979348442031280928369788594830612570855362697693295878021395800672171094389249479673357942375656598365815059740374665941028083520330986418610532844504608596008207790766522757676831802682673800180654963110232152683547126703817632952096935472216625636456739568945666368441041316320602444824998151394193601886039718386864217465003661118557792650426503610647227884940581093871651472982892633095061487701229803689767539587067941321305502671571337329688882187124976758295710933540045283246193957749902214295989866474533299411657645502261151515444369601892776545239588155261958670241462362194710,[⟨9,2,0,22⟩,⟨9,2,1,24⟩,⟨9,2,2,25⟩,⟨9,2,3,30⟩,⟨9,2,4,26⟩,⟨9,2,5,29⟩,⟨9,2,6,26⟩,⟨9,2,7,29⟩,⟨9,2,8,27⟩,⟨9,2,9,28⟩,⟨9,2,10,27⟩,⟨9,2,11,28⟩,⟨10,2,0,23⟩,⟨10,2,1,25⟩,⟨10,2,2,26⟩,⟨10,2,3,31⟩,⟨10,2,4,27⟩,⟨10,2,5,30⟩,⟨10,2,6,27⟩,⟨10,2,7,30⟩,⟨10,2,8,28⟩,⟨10,2,9,29⟩,⟨10,2,10,28⟩,⟨10,2,11,29⟩,⟨11,2,0,24⟩,⟨11,2,1,26⟩,⟨11,2,2,27⟩,⟨11,2,3,32⟩,⟨11,2,4,28⟩,⟨11,2,5,31⟩,⟨11,2,6,28⟩,⟨11,2,7,31⟩,⟨11,2,8,29⟩,⟨11,2,9,30⟩,⟨11,2,10,29⟩,⟨11,2,11,30⟩,⟨12,2,0,25⟩,⟨12,2,1,27⟩,⟨12,2,2,28⟩,⟨12,2,3,33⟩,⟨12,2,4,29⟩,⟨12,2,5,32⟩,⟨12,2,6,29⟩,⟨12,2,7,32⟩,⟨12,2,8,30⟩,⟨12,2,9,31⟩,⟨12,2,10,30⟩,⟨12,2,11,31⟩,⟨12,3,0,34⟩,⟨12,3,1,36⟩,⟨12,3,2,37⟩,⟨12,3,3,42⟩,⟨12,3,4,38⟩,⟨12,3,5,41⟩,⟨12,3,6,38⟩,⟨12,3,7,41⟩,⟨12,3,8,39⟩,⟨12,3,9,40⟩,⟨12,3,10,39⟩,⟨12,3,11,40⟩,⟨13,3,0,35⟩,⟨13,3,1,37⟩,⟨13,3,2,38⟩,⟨13,3,3,43⟩,⟨13,3,4,39⟩,⟨13,3,5,42⟩,⟨13,3,6,39⟩,⟨13,3,7,42⟩,⟨13,3,8,40⟩,⟨13,3,9,41⟩,⟨13,3,10,40⟩,⟨13,3,11,41⟩,⟨14,3,0,36⟩,⟨14,3,1,38⟩,⟨14,3,2,39⟩,⟨14,3,3,44⟩,⟨14,3,4,40⟩,⟨14,3,5,43⟩,⟨14,3,6,40⟩,⟨14,3,7,43⟩,⟨14,3,8,41⟩,⟨14,3,9,42⟩,⟨14,3,10,41⟩,⟨14,3,11,42⟩,⟨15,3,0,37⟩,⟨15,3,1,39⟩,⟨15,3,2,40⟩,⟨15,3,3,45⟩,⟨15,3,4,41⟩,⟨15,3,5,44⟩,⟨15,3,6,41⟩,⟨15,3,7,44⟩,⟨15,3,8,42⟩,⟨15,3,9,43⟩,⟨15,3,10,42⟩,⟨15,3,11,43⟩]⟩,
⟨0,0,0,0,0,[(1,4,1),(-2,6,1),(-1,-4,-1),(2,-6,-12)],0,0,0,0,0,0,0,0,0,0,0,0,122058803418194594905659684668363906354674036869049079574561481442440604392704527754152041531131629951690407415554886065870976059032327246193592769285545989989649585072829879616918177728379109888425672762945292637053533102140392288662429280385039156750097039896718422587025383722052099443103031942856712,16199753681658046482564641072564497299596981666636682228793369,[⟨-3,1,0,8⟩,⟨-3,1,1,8⟩,⟨-3,1,2,9⟩,⟨-3,1,3,18⟩,⟨-3,1,4,10⟩,⟨-3,1,5,17⟩,⟨-3,1,6,11⟩,⟨-3,1,7,16⟩,⟨-3,1,8,12⟩,⟨-3,1,9,15⟩,⟨-3,1,10,13⟩,⟨-3,1,11,14⟩]⟩,
⟨1,6,2,0,0,[(1,4,2),(-2,6,1),(2,-6,-12)],1,4,2,14,0,0,0,0,24,0,0,0,1429325987674629945735004225954576525202333534241620225071602042160104862375609866183272271532820756267117222502558434892303340671280224980818856799189285338298935414112313088843296029433398295783705524087800053345218491442353686542646934930933446198638761036374176174999290869163803450416967102264016718715189697646815345368320071326178271436448747075752265133682341758987721315488320629912433945740168479860864271783275249669018772761884839239975885686890736477167703673970243225991365875521864008900034636808767097186063731512782791422489163700615333585206020013369669540600420302291163327311831889950964700345474884607654600656242403483169711959732076345293468724941679407602282587468085289857666082982181174771539593434219016666476412495603481632532223090484328071589102526837519582906179094037913355777802302177424654143099855851440643824087972799579459745498971115852704401520301574659635873721714319994360891255101884511478078974480622796907596594766557402409877005226775134177905091308337422111461068210341255188207493861935707987084598922404051161075905787401671408355116682221379762831740098463264635714278223857074106836703767622840838337843301544425128919059513498879663994614570605971956202580120556662301183815169565676752053294621564655000468495332532491522163792761594204078851137597316357554851011855544779779005944234355289153771236091442779399582882529264540234299433657918989320025092503698542217885928152666260063550086063733663742191940693067270668734584604953795792160531770282711113476556159410442109877628816110336191261791148529802225352951748789820179076962536142984748505691863323084742522182143744337414835350934233892120833006688077345788821930088202341416904684102235661721543298867980559405829215981160867468186006460307271111013733285313821976178625801538755279260096528945967487670451911667224656207972733483331433609778457101747222118965430102804245805133909740732959219750551621798674103708444477467633234442450801327437802235827238003390798365816201404450340125914395324096624221025176223244213056625580684463154883634340312123665400872581114962056732189206661703026128550640081880310593677270568437953980841207319006645988411943695124352106181190322628187441779221497864692406448097939910589001151200544869263837234208553098391325245320176747563658381082648177383468583084433377748119838099271277410832289115253025370960616645899947110467304485150872422210694998670309395398248475724505371561178066355238652230758845906097590217997340436868003386685719783196910072933225740066120582833692230297312469964631494253622372596778444739077989675044512501890285798406770412306196196770089393795115244555738268408422048511251637870838679148033501047476968780383071937200812769931118208689087820674183128141273612471141412511129845172634297934919389505610694797500833081673330608149877100780992502217026336040421602770796827296605999046141400228291788296486722087451704159942905713201862386852363162462679030692823973308908805966069454322471738391647612577722968649147534470535724598248731824345098335036747156865131256671108289645740057409602201788520101591779536872893630105653741962848260644408387795767798320826328436653965228690553828106648611408476382472683602943326936478766221151023481734475521222348736782188914734431576608583397223023979275252056340479813786200769005885765012587756760069833341365447257054054869000032985054537071698126240295748059254493024631596792747277669118088923434176743005741198807084224226859083294058669136531377743994044687533493077112668041356757813752773666344585476393329390584096834465379932703757415348768588590720153865664511462946913902002334554596460863743813241770076070795019047312263133362216820406457728096467613705206076084230097539582065446632813557246641373132004309036856845974544499269566202865775214804090050566727103694063622119742868042610244034408054215035903845544505067258821735009142964860920118412106874297346449799067333361159939053526514455456169611619117654474727332663790258948351616416282115972082811398441867642102793006611052751461730293148145413569676979543365602443117796372364413442497183945613431281419762107629482328359488627135667785311831530823230125310784413607215749472218859481003320002457096144169489577908544941561000467909063945202173321535479499063016661069053085725700816327907691687245933209650103486185109582963897031868453758474153756785736170858111058841563238324377954244063123752435788788079538004496299276197798103109956772823365375048509995595753335037653993720745844478744656901982867446019474335237573431046498185849200454267225542327249644504369343938591517690330100226089809775241837926365313260089340521498306027022828222883934039324182462952862106656321083662896719180795721837433485432756874313536312999490500922105949388782553181012759780887388452283438583675974773996306676298856671402167809354667476291947722506454855070507276297991691668558706002295394085492130823932164038845269865779198247334654342827353829175103653505903148685788730305814046086328035010016486664414260036120621749841346538514009049274804868898118773107428190459522126080886489691840812542784915007686330661629130681693565561687980085351903917230637356344945713121020785198802567122682776825592746881926893981514251762564174876555492843131745997005181545019972010907241479558956221322927252087560489420480811517461745082821640036221779585802785386101556294995732363072255686831834505322473519741412694004089805520126384954077109052192269678602763339456876773856222027686808041234668098182576172537272649238352839413993582470834293345038846384301356580861844430659419787590331932023543965744300059967857726712695360997480344971346882432401151774152959155987351764596320003349414278672161407875620114623664151353756260720288283550073089071392624638810346318845225833399917245298670318497455779918915073615836940767790207810434392359216719614231999745471973493370723847319131524740877929287596989232338663940118458613024146705826182275847031796498805463265994681827141233650446757576011791783477802010383227328983585220012895759863099962479645245178938413986484409481224766519269813567663734657475795745745777246778181039763152950756049600619056545818804298404495385808856554650306869958379824729040494004446849211945687732415025656511520982165046969770019788019957829106501849271466556113830915024389662576365640967642804727985074041115250251742830016347831239348759970229827533792369568759049797591859703207729229748433391539259162165466730120083443416817358364692110032928386250964081388665350662681347648104370454787005509495312465441749953946220086296653130387288472749501127650996137803996645616944777904127792745038037770382600737936960346614429810525541030180760327996603895014967780710777806910509777640036197911863765511830634625167916768372338877988333746029114992839983798864861674675893298619071114859918758041507131267411345975005742529575988673425039954918589325187302842065163944144083210949363127728483804042392833476371826698254953218252655927352462974379252133850578105177889515394755578415418231178375109917539554088469696924807800565643149322478382614444285680918180665917699928370614831030373767014051229809294808454490820820686297429776518650428642130298178974076475840143517014581470804913752281722310638903560434743574601349336362200323540737909916277555224,4836720741209578713655643102792444533459933519336438265543893250726193295570103688398950695586092635936499962888995165244698052053424317572050643537342671816419579417005741325098459720034480768226493941426074460108583618508387409212607289819476491089432767459158552071123985697070793811757579923800353773478132491733990037664286666371521656904095077361762001038899359552625450515373520495445534556184670796541184478432235263426031804099439429608814197291715299270035162210006103663650014030119660872643204324311619958809422299202613328880684302213404663540113058394396327580446345984483149084090554627026013334971910185931519361694398163277275382985750290323513869216748406559280594275949362794848638750975633566531223969995105311654588068719436050302491462602527189015410189868059211042371456197755112607563650787444481807208459359380401975156362382827573502327434547166607662299960191835427628520541783284377387940184008295796797719815098898266174188515526831240393015063412788756030652621953004438783074966090659483680902255943002273413095458782779986619630408413780402122969692153016767012144436911946514825437881663336219244096394940362923924902256152856102483994154139445979324608607949990989591624205303126962406555345654037153569320367189215883905788607201332611598430125566182047422761664874779666720409324825170287035253833649196878186638237415862347270769807993183639855581804688015958444128398228451799498787686485912648494803638637649397399102185955460169991882,[⟨-2,1,0,7⟩,⟨-2,1,1,8⟩,⟨-2,1,2,9⟩,⟨-2,1,3,18⟩,⟨-2,1,4,10⟩,⟨-2,1,5,17⟩,⟨-2,1,6,11⟩,⟨-2,1,7,16⟩,⟨-2,1,8,12⟩,⟨-2,1,9,15⟩,⟨-2,1,10,13⟩,⟨-2,1,11,14⟩,⟨-1,1,0,7⟩,⟨-1,1,1,8⟩,⟨-1,1,2,9⟩,⟨-1,1,3,18⟩,⟨-1,1,4,10⟩,⟨-1,1,5,17⟩,⟨-1,1,6,11⟩,⟨-1,1,7,16⟩,⟨-1,1,8,12⟩,⟨-1,1,9,15⟩,⟨-1,1,10,13⟩,⟨-1,1,11,14⟩,⟨0,1,0,7⟩,⟨0,1,1,8⟩,⟨0,1,2,9⟩,⟨0,1,3,18⟩,⟨0,1,4,10⟩,⟨0,1,5,17⟩,⟨0,1,6,11⟩,⟨0,1,7,16⟩,⟨0,1,8,12⟩,⟨0,1,9,15⟩,⟨0,1,10,13⟩,⟨0,1,11,14⟩,⟨0,2,0,19⟩,⟨0,2,1,20⟩,⟨0,2,2,21⟩,⟨0,2,3,30⟩,⟨0,2,4,22⟩,⟨0,2,5,29⟩,⟨0,2,6,23⟩,⟨0,2,7,28⟩,⟨0,2,8,24⟩,⟨0,2,9,27⟩,⟨0,2,10,25⟩,⟨0,2,11,26⟩,⟨1,1,0,7⟩,⟨1,1,1,8⟩,⟨1,1,2,9⟩,⟨1,1,3,18⟩,⟨1,1,4,10⟩,⟨1,1,5,17⟩,⟨1,1,6,11⟩,⟨1,1,7,16⟩,⟨1,1,8,12⟩,⟨1,1,9,15⟩,⟨1,1,10,13⟩,⟨1,1,11,14⟩,⟨1,2,0,19⟩,⟨1,2,1,20⟩,⟨1,2,2,21⟩,⟨1,2,3,30⟩,⟨1,2,4,22⟩,⟨1,2,5,29⟩,⟨1,2,6,23⟩,⟨1,2,7,28⟩,⟨1,2,8,24⟩,⟨1,2,9,27⟩,⟨1,2,10,25⟩,⟨1,2,11,26⟩,⟨2,1,0,7⟩,⟨2,1,1,8⟩,⟨2,1,2,9⟩,⟨2,1,3,18⟩,⟨2,1,4,10⟩,⟨2,1,5,17⟩,⟨2,1,6,11⟩,⟨2,1,7,16⟩,⟨2,1,8,12⟩,⟨2,1,9,15⟩,⟨2,1,10,13⟩,⟨2,1,11,14⟩,⟨2,2,0,19⟩,⟨2,2,1,20⟩,⟨2,2,2,21⟩,⟨2,2,3,30⟩,⟨2,2,4,22⟩,⟨2,2,5,29⟩,⟨2,2,6,23⟩,⟨2,2,7,28⟩,⟨2,2,8,24⟩,⟨2,2,9,27⟩,⟨2,2,10,25⟩,⟨2,2,11,26⟩,⟨3,2,0,19⟩,⟨3,2,1,20⟩,⟨3,2,2,21⟩,⟨3,2,3,30⟩,⟨3,2,4,22⟩,⟨3,2,5,29⟩,⟨3,2,6,23⟩,⟨3,2,7,28⟩,⟨3,2,8,24⟩,⟨3,2,9,27⟩,⟨3,2,10,25⟩,⟨3,2,11,26⟩,⟨3,3,0,31⟩,⟨3,3,1,32⟩,⟨3,3,2,33⟩,⟨3,3,3,42⟩,⟨3,3,4,34⟩,⟨3,3,5,41⟩,⟨3,3,6,35⟩,⟨3,3,7,40⟩,⟨3,3,8,36⟩,⟨3,3,9,39⟩,⟨3,3,10,37⟩,⟨3,3,11,38⟩,⟨4,2,0,19⟩,⟨4,2,1,20⟩,⟨4,2,2,21⟩,⟨4,2,3,30⟩,⟨4,2,4,22⟩,⟨4,2,5,29⟩,⟨4,2,6,23⟩,⟨4,2,7,28⟩,⟨4,2,8,24⟩,⟨4,2,9,27⟩,⟨4,2,10,25⟩,⟨4,2,11,26⟩,⟨5,2,0,19⟩,⟨5,2,1,20⟩,⟨5,2,2,21⟩,⟨5,2,3,30⟩,⟨5,2,4,22⟩,⟨5,2,5,29⟩,⟨5,2,6,23⟩,⟨5,2,7,28⟩,⟨5,2,8,24⟩,⟨5,2,9,27⟩,⟨5,2,10,25⟩,⟨5,2,11,26⟩]⟩,
⟨1,-4,1,0,0,[(-2,6,13),(1,4,1),(-1,-4,-1)],-2,6,13,14,0,0,0,0,12,0,0,0,335733906838859090289256414691229783606508739649304970048773575090481391533026992346062107821553375176292891983914697005482102743592502472755990053622261503126802529509250742300448955990850617695098922442569366169230583252004374604873934259974498260318376154511315716680269188286883943005635895962792550334409256265372214796487077102463745139819419927425985901827956449362074486903450945025073262434447837065695931626209010378652076241399587937913862509362617985346449861805124582145410375426705030765617819539035704511026452408836559019932084508367286005719175715402440684389320177742284455405171301826569,416522100529528968324446136892579095464376695397594718708627836143849544501797269641805025033303992258259318382681086361627,[⟨-7,2,0,20⟩,⟨-7,2,1,20⟩,⟨-7,2,2,21⟩,⟨-7,2,3,30⟩,⟨-7,2,4,22⟩,⟨-7,2,5,29⟩,⟨-7,2,6,23⟩,⟨-7,2,7,28⟩,⟨-7,2,8,24⟩,⟨-7,2,9,27⟩,⟨-7,2,10,25⟩,⟨-7,2,11,26⟩]⟩,
⟨2,6,2,-4,1,[(1,4,2),(-2,6,13)],1,4,2,14,-2,6,13,14,24,12,1,2,1785046122386366886007403024181332358196201919592959443454942015334771982581606010694040694219300013960791724238912721909556753179280076196228097650741115275405762689018169490282896317810080791327737629263822238156269779034707821398206999330660441787689425516619705132155415840278680927900265966263043958020871353063211184507914546117123587625325892643464382003238017763033753155482804344843518044074885545771909327417705120432801988677320031271773150465928284221189575598165740705691353964707925908210558999349674535074409869777060824957870627280822178581001096903938668662315959658707599338592300288383016065745149328296510892520277399683649647789075656278898892209632023330027106506915007196792518740274864372016635865234647937555504275751443462818812427575356036893415235041640847782153877595323746952073626671848600837296588096099118559565139331074897801103187323762703283465051509041401340655644072054704270280250343681231008911613324691895381192468673792819036264654807198829619385648731969105800082151936170143260934379180996162389868229594456745794756933475856602268088340000758171807404785234078452286636075686461266932107923398419325049371836315761404313628846036243577313478916354592599142965911193387534312117020958450567231544841387867805128162889688959257577010163283737646125267533042629325521446878165738831290975849080977547912266999769664776328751224711452651191391845126162095523579667909637464921692408378551666482926619248751141444802070144854685503538239983224837436026863312457215593924017033858582390622005159968630696788853343000005989881641634457667201045838476144446226110241482407784426393427160739095461297712093364532084771124259075477251308825674260775714241090962278207032857977637638456924515666597353707062326875278823533686390203498920096253862023378585386261814909368515920678865988093224027011075721298858482102085756522101516691606091893307634641104215022620265127944136350538072609215800523423526730789870487007892349283806855479750459386118041315330222999821824819620973203389698281071531590757738770499501414248062559907664132889541849617620514311026450565902789590826893884117998716031319481679054483630614889500847249182061605339911331414251862704423293473946642994634409082215723717579592117164894568639591250206035625589891627943082497866568558703655571652967511847412629314430622566758458201792163619010561050891974814291333402175583760029059210956086716773459859378566677838722832536763853997781266593759926344509519784645599048866656166825493734315914861658752593127371816988305236043441372467197257684105679049570047089923313944248019421842171047200210301988505287098708622840749663745628114268886002488398419873202028783971873664915423156963260268969670189452129076244824702434037852335112807790948170045452086191658522342275434141273012418594411000018607235644775138250745732512575196676873029470327753003809851263885329231283428989691801077099251515725026550053501666039728274679345932733187954938865803784464980448021674267820548090754339230944679958176173119756133933667544842776753042065033229636992783811055702395293775590671095737444107149039798948315001134534299925871279911364401834027145215218547091589617180466741402240437421647148029992038033577674709888275326826856882874296131989162284914631632475023013271860854047660584423764355880465600434631568275494465568468547486291226796880402395276625823125347463673061821086745612967143953467238313978935632421600683036522909472771072385974386730100142237127685095165254170523672314252453995318666485974108059412160089838668708186784030576074311643283429332956861414675583743423813129905433865296137212367540386358764605172782048842450494581210592155600415564555155503078309430846682946049135881830253741903156496040926171993815543638618849574024307478592711585250560125724308605743611667688290630706481593581228954172291342499909333750978366738545555808118416163276386462759957508841400531766705018024177725713154855550116198557343460141516531359728305653754418128238691470255294145933547041028245967233919997726381193985993411571045987438228204909978686664839949750931062656315586696418075283228375747522645164729120216836162346227765370796248295746076254051385343833661999946808031302582063910007408837866282888879286482391163370083731308220065333530003990673067721737388949876882507539612350090066456966234785007367449158353640804958753684932008044726812039675051360733954522692855159911081163310263623189855821090208259576571237264371145284783542651459603782368686449157102283834298799162748561145690697576086005165589585442512221417189387767789412687691785013327424156156331665870308403114057463446506840993459452957963055624921710235772838398152104825459442071839362023978562985310407943915673839201195961536186409797916030081345287295332555296403661673045289235584168214826243078796185600428176282138939537125901286264490877590432266748773696700091290080413788577694574710065067421894701752078700725534253291056467115854665052430046432223146591476815670037258470886633906690590621748203446636266927278071013590481004927857642366136453569824476863709972239171228527371952850141647119525114918325279572377656654669815665047000604014008476258098166933577112351211402627877796984055744560625025223013284320353435340605584382250461788426956692007929990221660315004760946678659094577453057626094353814549891405708270650410980466905791748099271600248145497190902460150777979937850220527888963057048820433458147811818525111777155915852970996982612619765659866078381584032436835651223800446663096144253174271060092953585525381310271653555918650988745965622959881309906127422933279149688840392307031386240246542663380894101547474936815761712405101167351562746160625429937317589212756811039329140800869743967909136061286532303385689565159265443709687325304738756625242346359727583273935237916996123320075660019250529842716705733060049331612838548566670540628657723878827959957633528191981100069100332928510804145601966169280541768079696882756315057668073608712732452085848662023263155803475401339919906700192347711299419014579640716472894724534090439585331623422738114246756096719072442175030428473205973729015970994920165707505621692669016744868761044108054858620239070649491835787818751002744971759196826035988371080375409737430492520145006876338367997709775973967053494320673198595753703802881293330700825078194052024982401535415283275060264802232545511566152134378474846184616385826225432024868247404829390617209442055866330012761587311930980582453003605791013252409996164159814818599280906211943229059602411271551910524180078582539024490109046845734418027166843796391756713301740607324950550410051444252036604822848068372815319210273098337755093810772923810101998064426709375771067448823255950460833381690255907100668817576136784686998764691778284801026788867667635929196285673485313345813855440719212420428246954573374185714552465894819641123115472460514378087682176579924317563974725838827563561835316317476695021130409542580625029154229215032567193029904163601364398670551088494442670711134389161907805161650998463044065002906084795680751599342973853363794972259352270063207700753705804015634731465319949553213899088253261608359125097271542658418218594529382220087024955652333498842313223661292736361051409959526685683336723031701597279059463162733240552291278078758767989207480982502434015381206571964860000816079573340107403504675182793697254676769035088716104302107361807907320273439185902601658515448403866178987008223898015530351183386559598274264990003964027739945553952220875288866442653807705093438385666336357313232195261123129247225480365706719926757566035388688841569196984134608105548146453435547420550124281146763796251474389786891384782683090900666753565850525502056226833988922499288854048734449197228754085254802522240300392641213344578483419107033570897140446304463836090565769482986359063222601357675206334084924790744367199627452428398593094537562635219877873160023624689556509670356807178090197534427516761785951665377413181851325203971410272974392174175772248316832946352072838502224027592741622567210475194025494575599372696805263890839206988321815519970875143054897292663641692091089037198197574030204438298223767736415709600342634742427064355711573715264416614150513723894932062353635726591391627280395233348332851057751889146553637191172884788471043891927649968858777146632566155144021907842708401979913144624303215306715953803594082647111362808011008043677643034511517293869204495485320539585980867621924212399165491866328327555516131162184644399325520559479769046811324551475592072128745530391636819085984839600249982092932087580563344786756337231077084043848523105899857085757767033701172384868782119662336074465113420536577132527102993039114807963910771163962330529106224924873713454358992215759206362833126508473757570240650867828082562655536858182676727239012719294018442446978688356432705477794156444004916375631480910763065870557708991664447006446854434556916930370395285528616365423285694126896453026428804376639437920048119041036095328438676367441676417000817768142549456117500207589617331482202410993776001259435524811432592412647342337410247244921695436901533951174440415732612523167966792667547528706359967624408058608545123627240754081582588645841335944914528164503708028326894183938306883776427141372117637868010040959452313710676175087818479557046815480331182183154343256467391012028178153341311085153382908596882285296990038527211588998369754295147027989019865768069868183359486329824866985957623334274169989729479779427431739402832339807408115961748978282203953936290659622285950737061429358248664218324318123049532185358914649154045629635724779992234434781658159528221353571919293668939019895315633613052315710224420799236261841050151856849357684771126708503944664849386597601567653167190847081425105778423341099672172636700509766084671737754993866929957162993178344434397265314466270250477949891643743616106306013228428346928637678322605874638830084015871837517346369148718331286968927116055830714490921084780820204581486637746382305673208128555261919462755959381637541802835696993444023302802618486105728194623586294333937207167794881673596002561802707722118340091544912985122115864720525826857488763182082261441937866002549579592556365260035156741427487301527769360979063249111709090512864002468095179135140890470745803459529384260843787074584263466145246970808375054646811914759070713059959596267613352732862109431716356526046721711639526083207208708872718568079944683503658862002875207033618650258514584525394571382607652789424944463322971614141865887850001517815656506670643571578336866746333146020902432453631305377447274296898821709274972179783498527694795000174122093887397650099082696876339925537906388300423266315539886532378585235923154258060924723080621035996308364168064075944930143992418349069055973194726220534004122007245120781227552752069375821042464268756761837679585186031902797776638407146466978506057236281769977618204671771555918862638952012814897602547961524362412560721913616323961634732393168395283315904878495567996789633694954801482770605504064540858661113237195653371826598118701940236461383526215556969972974180053794868632247240037733017360774992162349597894913413291752848447254097321680695435845050175902969949061023686110304008261219007713236382390608217346985615327086590016144665886175770142514457129300733446859801777333722864056831884570056297097172439910033044237069996322236080042132262524360471555933241715239923563114222149465340328566735893751719375170652801297267492262330945121134371336552653347547997157357940033331833550733327890474667870178003483329565494806188940030538368901001020940612187219397403591777902909653447561527941113020900412538111807276971534480137542182358153182898765836558031027799224835249461919936817027101413307636447132847743221904246513949793579652367067289663933522298569984233327819216811299747021665184932048177848913357508807289151110815678000542817506891151657484007664444059486875106150362415336543468913740913026692063336939245320019657588977653068596359515841184718115406665997036470026451106700487256922455490107362887802214129025978009032414524274552869755033125434777186131363355787411530886892851774362474070171356992674487394214561008446436720063429129313365005308812811580425827523838529566189530144764941089304189314022770526656972891845447852897830321480860474826132070614149061363607633772308379077522773007988685998266460979707056467866109032017658891075969800174550116388016820996674642527183752227706695437521520347444288665943945290609404538356835214845594334999898666674126596023950531642921929376352639199833474775604193614251720852569643423473489787755247000811919045865037923862064830046587339944052160698189748333249203895836495573444508134895312271820540327384415245599478338292115145416992488476907589092104778518823441167255889570162857735114145692828629237550467225453169924726204381681498547028919341561731942867428555354584618346617620867289640829036994369399264771717489710193489791066947814073107659567341519486104230816063689246776518699080951450830185609751790147109144960059046223916222817603833930733674599687918951791749564051871898810367740456802526972512663845380571674683171054953142072086447528322581532876844438919028748949993340695911258339840006316407245070222890194680633746215839018301303870374314196111827455649791404984290971159114259518202612712943561478581340395837175119952814190951254677488462887373509132626032203865724155512106429854458818973019344939300074793089487534681666432748665244172915871656643530042922862396651972819351829503628880270017267501971697514526435268884387517260150668351048580201239310590094522867452211813982813465814904476720986054310988726437901118028866884049376173280669262774225516142474974046828935812787798171934451152298027524896447924343514347255518585803842283655421132972914073227308502348104706796336255477387294123197785305857697032979953555180069905479840991524845499856868850053467480257452569844741629051743395447811418433214866208845320901947788165758041614298158003857669829757075861806783686209294548149780268683763195059243451029544746524227928111606034283794360543826366097057884628556098247478671809883657943553051767237037764785275626262023400782611650811214885208320570322836103749799774391098664286141777395298360857561511687004629643385074593195409321573377466151421905949411814194749702556484957395795678002670254291100106313168565770416160253554148366747483436099656724481327911719507896813372450622640490810016933998559714855197225078091538001352640553786339241883393478509416087339136590031450237042840971429565395107883712556461246232970085230044253044863139338334988279762917121933977750300988043700120387593664946412715411269955786143698382870788607587423158614336968820998298964317363000558832036585707566408419851821459773238466224306396449416596003760672887325702755788213881634587184907902660730300831554270896864382605936654485058728652780954345006314345588492567474933908884724798137401946772047575498893581335962196845665216037286887989018977743209759219563338726416093648658876530916613595145657427734351008053583538681266907249652995694185222412122946686683304417331172911147251526533234528639895394767136426562630670631115195445138734865302988355885822858709537226190439552773889965929971468513124959361329966774601414109749951133041363691197591158242676726707415308430537355680859869851228024318940408413542815825599116048240176491481422530011519034899012328472612396056441334208986058590321083163833798858031804953829785592823731359654773416271016836029183396155067267707057282127768428566559100605630167266857102971229529108937793551795437538458476605375695851419834081471383706273197544721646415849800623148267886156573685173036210179438029290725685467312183166317644624632285727054665105808416112548606881703723121078150491052081597602400627567936849447144296323961028648615704455668639688103193079093724712820808527342977038226300852415700524959325521586128232314621740572557477312021289985420627776415592816320581542584252775062033666005710581313353173236504603268090578298599303346796603316958234175179800303144074347436867768437688987823625913343571800734344344900199519550863782621039242149011087068199805841836706870592191058804527669590668248190498074580007435532978555790861635494078317129757362175558947899054328847987064703898337778304191103085525290707870840333132302494840466954912756886867857861285380241469754672382983668913649150436764782803593791614479774222729499880107762276614354571975879581021599269439051265324188220369468863171940410618256613335028135143594726968659277589888662967873950673636792598503717255149262322439386584180480268203478502671292660969222285891896898272593111362033624219365346817285859589499136516294192321665740504803894885925924034595274658843041461121817389767553390858974558404584934429580168115425002657375341477666088884281733775815370448614565441943147010398283870180005353114693745528839944894293338239373621209025404668939326045748289754390226972413342526432990500524377350847020318746,6540919551757153600029547069393444172209118551530682092988790309467612288689002001065546751781715830196600830234252053692095139969273129723410935112260038650662556947100568969708788661882505464469192428374703372756353422957624707562450486362697339111515387778917327790823572233688741187540246117255403213145228640288071156396750595509658872835863893774498636329023757936519202267726049128473250159053480297950190303018493546873283054015443235565863977966835335250645723869021204003061236273446622741881980134766139178775939703746348180966334912529589989017276043483231497545089387305511722984037409144901533146379924691797968397719986925585437848478466525478761915054077183051929870824176910556956554085902213544923771447550398188613992527885735883033132813498259681655870980096678452268566216821997349476142506798821789214802282848884437138632965858457421727475936920697486151007347781794766348879358987549595993007203377486479269047221990161161394173741467079234855478092454389019549907724773064479442834544685750586892942649837205576571888584869646263071607789632086091301937130915172373313839385420465018757632208530027793734566781327409080078364846325497184027746335647191686127334206416364778879412931520976428727658365222761818651530076683996924093180678172163303434628493344964338471771786209188269979772942122617142077415587470387782592572826939377925567749543986007404353014612499911482145692605361280586668415849685960387230571710217196088035255039738819513415439084520364425089650307598601214888109247594320513032778411457826773194984469207923295629573079855706468412677804105719722329923143811012345893321559424844810873478452683990543663763330798579330777265357553084400899300752812256780397283414272272995279582339283904628253568339922144507010084446209458568995670066250177149135473174428404554580898799364532227945415271572497711879816550371010295076736332213410601503275215695497419077403521100941534408371722499253624944267571778017888032704703770231305078975015056620350398793967442698642622583219879368767852928484464316468770992623452996633003549150478323561648196257797814108523043491308617359363807225586500655507290339432775241462686159154966659513941043445006436388597875425587457610751841161675747176402171214566288523341711087836560899998119694171402597376953279604819721414688946279563023647208789880466070272531280638828262102897987345760296739100976535904582546541866002499825426459602992115479090014642281619979845098068698445887524778991632311071649747796910185917898197064429895289941990692460975626000352969363085846444939840296338215374392624808917092929572426127438869709532549647481236181738147035509299516508613990004544303338854439034299751916268526008830332386600576176490378167860104712757095971350481939787978286273337788941283832807570634339569695443938638834504900800452976836494306048261823031112576240356509197511416487014059740682342093136012060450432619437733619012969947123759797741679118423378907593762279350054379089102956485493521911537171328186922054908685316113975237570713309944926241391900450283040781246425641744806613982129502442937978571686343615604081648223241525368602013976798608307983801805071231818631237208993609590088994749348342732127786177738442060321614768458976924545569791336266913988463376218854380500706497524030465360740926831228355667746353861795815438221548022781508923990722598551454065414106607748115752041938603617376142435046426963830872664093033168777906654,[⟨-6,2,0,19⟩,⟨-6,2,1,20⟩,⟨-6,2,2,21⟩,⟨-6,2,3,30⟩,⟨-6,2,4,22⟩,⟨-6,2,5,29⟩,⟨-6,2,6,23⟩,⟨-6,2,7,28⟩,⟨-6,2,8,24⟩,⟨-6,2,9,27⟩,⟨-6,2,10,25⟩,⟨-6,2,11,26⟩,⟨-5,2,0,19⟩,⟨-5,2,1,20⟩,⟨-5,2,2,21⟩,⟨-5,2,3,30⟩,⟨-5,2,4,22⟩,⟨-5,2,5,29⟩,⟨-5,2,6,23⟩,⟨-5,2,7,28⟩,⟨-5,2,8,24⟩,⟨-5,2,9,27⟩,⟨-5,2,10,25⟩,⟨-5,2,11,26⟩,⟨-4,2,0,19⟩,⟨-4,2,1,20⟩,⟨-4,2,2,21⟩,⟨-4,2,3,30⟩,⟨-4,2,4,22⟩,⟨-4,2,5,29⟩,⟨-4,2,6,23⟩,⟨-4,2,7,28⟩,⟨-4,2,8,24⟩,⟨-4,2,9,27⟩,⟨-4,2,10,25⟩,⟨-4,2,11,26⟩,⟨-4,3,0,31⟩,⟨-4,3,1,32⟩,⟨-4,3,2,33⟩,⟨-4,3,3,42⟩,⟨-4,3,4,34⟩,⟨-4,3,5,41⟩,⟨-4,3,6,35⟩,⟨-4,3,7,40⟩,⟨-4,3,8,36⟩,⟨-4,3,9,39⟩,⟨-4,3,10,37⟩,⟨-4,3,11,38⟩,⟨-3,2,0,19⟩,⟨-3,2,1,20⟩,⟨-3,2,2,21⟩,⟨-3,2,3,30⟩,⟨-3,2,4,22⟩,⟨-3,2,5,29⟩,⟨-3,2,6,23⟩,⟨-3,2,7,28⟩,⟨-3,2,8,24⟩,⟨-3,2,9,27⟩,⟨-3,2,10,25⟩,⟨-3,2,11,26⟩,⟨-3,3,0,31⟩,⟨-3,3,1,32⟩,⟨-3,3,2,33⟩,⟨-3,3,3,42⟩,⟨-3,3,4,34⟩,⟨-3,3,5,41⟩,⟨-3,3,6,35⟩,⟨-3,3,7,40⟩,⟨-3,3,8,36⟩,⟨-3,3,9,39⟩,⟨-3,3,10,37⟩,⟨-3,3,11,38⟩,⟨-2,2,0,19⟩,⟨-2,2,1,20⟩,⟨-2,2,2,21⟩,⟨-2,2,3,30⟩,⟨-2,2,4,22⟩,⟨-2,2,5,29⟩,⟨-2,2,6,23⟩,⟨-2,2,7,28⟩,⟨-2,2,8,24⟩,⟨-2,2,9,27⟩,⟨-2,2,10,25⟩,⟨-2,2,11,26⟩,⟨-2,3,0,31⟩,⟨-2,3,1,32⟩,⟨-2,3,2,33⟩,⟨-2,3,3,42⟩,⟨-2,3,4,34⟩,⟨-2,3,5,41⟩,⟨-2,3,6,35⟩,⟨-2,3,7,40⟩,⟨-2,3,8,36⟩,⟨-2,3,9,39⟩,⟨-2,3,10,37⟩,⟨-2,3,11,38⟩,⟨-1,2,0,19⟩,⟨-1,2,1,20⟩,⟨-1,2,2,21⟩,⟨-1,2,3,30⟩,⟨-1,2,4,22⟩,⟨-1,2,5,29⟩,⟨-1,2,6,23⟩,⟨-1,2,7,28⟩,⟨-1,2,8,24⟩,⟨-1,2,9,27⟩,⟨-1,2,10,25⟩,⟨-1,2,11,26⟩,⟨-1,3,0,31⟩,⟨-1,3,1,32⟩,⟨-1,3,2,33⟩,⟨-1,3,3,42⟩,⟨-1,3,4,34⟩,⟨-1,3,5,41⟩,⟨-1,3,6,35⟩,⟨-1,3,7,40⟩,⟨-1,3,8,36⟩,⟨-1,3,9,39⟩,⟨-1,3,10,37⟩,⟨-1,3,11,38⟩,⟨-1,4,0,43⟩,⟨-1,4,1,44⟩,⟨-1,4,2,45⟩,⟨-1,4,3,54⟩,⟨-1,4,4,46⟩,⟨-1,4,5,53⟩,⟨-1,4,6,47⟩,⟨-1,4,7,52⟩,⟨-1,4,8,48⟩,⟨-1,4,9,51⟩,⟨-1,4,10,49⟩,⟨-1,4,11,50⟩,⟨0,3,0,31⟩,⟨0,3,1,32⟩,⟨0,3,2,33⟩,⟨0,3,3,42⟩,⟨0,3,4,34⟩,⟨0,3,5,41⟩,⟨0,3,6,35⟩,⟨0,3,7,40⟩,⟨0,3,8,36⟩,⟨0,3,9,39⟩,⟨0,3,10,37⟩,⟨0,3,11,38⟩,⟨1,3,0,31⟩,⟨1,3,1,32⟩,⟨1,3,2,33⟩,⟨1,3,3,42⟩,⟨1,3,4,34⟩,⟨1,3,5,41⟩,⟨1,3,6,35⟩,⟨1,3,7,40⟩,⟨1,3,8,36⟩,⟨1,3,9,39⟩,⟨1,3,10,37⟩,⟨1,3,11,38⟩,⟨2,3,0,31⟩,⟨2,3,1,32⟩,⟨2,3,2,33⟩,⟨2,3,3,42⟩,⟨2,3,4,34⟩,⟨2,3,5,41⟩,⟨2,3,6,35⟩,⟨2,3,7,40⟩,⟨2,3,8,36⟩,⟨2,3,9,39⟩,⟨2,3,10,37⟩,⟨2,3,11,38⟩]⟩,
⟨0,0,0,0,0,[(0,4,1),(-1,-4,1),(0,-4,-4),(1,4,-1)],0,0,0,0,0,0,0,0,0,0,0,0,119236377371500409043423733555107189460634406447085641356568064037598284727580092473160655473820161174659696598757628545409752432462135258172253847204993362945615972923579344383486551792872684132560847265435746185874576379268887237162343384967546254431923428254951324368301869137170219968143111928023326,12982714552088426990824947782088815855165722329991395905896456,[⟨-5,1,0,10⟩,⟨-5,1,1,10⟩,⟨-5,1,2,11⟩,⟨-5,1,3,18⟩,⟨-5,1,4,12⟩,⟨-5,1,5,17⟩,⟨-5,1,6,13⟩,⟨-5,1,7,16⟩,⟨-5,1,8,13⟩,⟨-5,1,9,15⟩,⟨-5,1,10,14⟩,⟨-5,1,11,14⟩]⟩,
⟨1,-4,1,0,0,[(0,4,5),(-1,-4,1),(1,4,-1)],0,4,5,4,0,0,0,0,12,0,0,0,327466865262937974890091232452015644333137202562989028240668044497480791868145222217732080193358994895577602938234025793062825832648078547090273147346926258801282275241989220677400911631666176442148688419096655173357799206623618808320357506574111437138536348799557534628413691472599964540867913016545026604367985774735527702929893965118651117222989608612537115011664673480338672519376608724433653676857097480120215778873340366530851520913163305017725220130533434406755820061805115715361967208979954183555379508412201002911513998216569760371871673045801851510959979078554549046118252392418754081931322181919,333803734574226547757666721101503493525937878173651759918318127214649632811495161071396220929300672723243413535907933978633,[⟨-9,2,0,22⟩,⟨-9,2,1,22⟩,⟨-9,2,2,23⟩,⟨-9,2,3,30⟩,⟨-9,2,4,24⟩,⟨-9,2,5,29⟩,⟨-9,2,6,25⟩,⟨-9,2,7,28⟩,⟨-9,2,8,25⟩,⟨-9,2,9,27⟩,⟨-9,2,10,26⟩,⟨-9,2,11,26⟩]⟩,
⟨1,-4,0,0,0,[(-1,-4,2),(0,4,1),(0,-4,-4)],-1,-4,2,4,0,0,0,0,4,0,0,0,143610962915670547649886878320042750697215509245430683823124275163779581267796632824601907934603121038456757672370379023773830554031790140955403953787776639538424282096923456922810021589417638585205608965711260954345074351778428782369343316014522005282443936719881606295800875466953880745243869157514138685702809369809783318911511118697948816315609879249047221956937049542292559867127961067609828804298602734918227760836255288108900483267020940408947250926238663271769817658203690527884811352487110035403536734139423423712115380966730935600352536108323144156396861078344274531123827969338000750743056503794073018647605507458964697990846484702542722350076474647950681866141991022273219171044880518784341492110303840399165924324162826389484059544955254468512351625166864581291679789911918758409123741953017484847750240373459811334853218571509425127042889041811419653252422654265268544259196222648645319229911305166677118571851086014581013096060454080906765497446842213647461959380271449480792723271759776811255323100881751756343551487116647954875437107195350341242587216069114048882267885029985180889553430439663818820025641227775192695585774685012120616814041414934067345186223695935291828817655218396783752824985905176757424066102318723816114659448614363578863246564533362671655440564257685841299139483878703445598721815760125354746403603619771193375904031071287629068058507467082871862106368452358334081277877877142617838320565094503059265905212055222291584108031040065344283697616233257671944610393824480187489811547542276079074104336459245894875133895005953071175161721169664278075772554654003456249084030299353321822709677794622234267172573247801799655348953461619525185144083358205559248845305696342362015165142478068638218239786882226059201590947497406282647474330870180683440146074998531585669019359146247144244098862962960009180023734662021212005007858589339082348674810432730072057079855691288764322122832426664317777264807138135690780566553376956434716716055117744962600417109424294955891835708806127638413281976149625112290896641504756381835954033822303548864658776354155169894456299568073757929582540994275370400748379139709003630514636313084318845914789270520129867050228299198862874469976919750794214824336823793545165435220980988188706475797628791564395166301645758547273034987796856390040375844262657924481673125887385634730140454335189346942919919992306550667870677645763850285032467914874872574113465122654494,96459201028670891862448251364218216251983008217981627057894741305216558467661677959847026484143326654463034059063120410183383613900133412088062789099770390625597834044717663031277850256970511553377457642902502268572294865749741572545107148059005413802477397844533738278622189600618489961309984182059309245066987392391785148415077183785544926141187360830299579842581309179595285379963960050428937340009034234039133889127281888446848471243065491062853217479393078191799742921890912674554577694,[⟨-9,1,0,14⟩,⟨-9,1,1,14⟩,⟨-9,1,2,15⟩,⟨-9,1,3,21⟩,⟨-9,1,4,16⟩,⟨-9,1,5,20⟩,⟨-9,1,6,17⟩,⟨-9,1,7,19⟩,⟨-9,1,8,17⟩,⟨-9,1,9,19⟩,⟨-9,1,10,18⟩,⟨-9,1,11,18⟩,⟨-8,1,0,13⟩,⟨-8,1,1,13⟩,⟨-8,1,2,14⟩,⟨-8,1,3,20⟩,⟨-8,1,4,15⟩,⟨-8,1,5,19⟩,⟨-8,1,6,16⟩,⟨-8,1,7,18⟩,⟨-8,1,8,16⟩,⟨-8,1,9,18⟩,⟨-8,1,10,17⟩,⟨-8,1,11,17⟩,⟨-7,1,0,12⟩,⟨-7,1,1,12⟩,⟨-7,1,2,13⟩,⟨-7,1,3,19⟩,⟨-7,1,4,14⟩,⟨-7,1,5,18⟩,⟨-7,1,6,15⟩,⟨-7,1,7,17⟩,⟨-7,1,8,15⟩,⟨-7,1,9,17⟩,⟨-7,1,10,16⟩,⟨-7,1,11,16⟩,⟨-6,1,0,11⟩,⟨-6,1,1,11⟩,⟨-6,1,2,12⟩,⟨-6,1,3,18⟩,⟨-6,1,4,13⟩,⟨-6,1,5,17⟩,⟨-6,1,6,14⟩,⟨-6,1,7,16⟩,⟨-6,1,8,14⟩,⟨-6,1,9,16⟩,⟨-6,1,10,15⟩,⟨-6,1,11,15⟩]⟩,
⟨2,-4,1,-4,0,[(0,4,5),(-1,-4,2)],0,4,5,4,-1,-4,2,4,12,4,1,3,460960780741776000976570784767947846957534390954982007075174773946826799812810333958427273756348944827724630659760978493097737614241469358436073397955984972218219698830118853064461891761936132025151128870300242314981299033221677772746612680355622109908615344178439876318876751824515160810464992775890848324632731463637196588326837340871965940538356531733075446041735094408425949233875148971231943748416299489217879440018493307613984282385321261342773233892124086229805627455368310567313386327070363678213687172975230518515749801896215851192734667170927078723851920885051159396046401087547462032625907627910072078898698926329193708785107724593747729848045571808847374575275699313841709189848279870774865216791173217052503197654660111215717489432698439140987809200652286287562546875717461667356155972791364347200604867990532636102881247579237613374349824367386181043071066956430810879063670964929428785217533718390191321874558738582963627533125324100431750499521365149436453674712145982049504937708323997108923366198968401167388545506385412879421042614622887420257789538505667943672060449132105683130301907405099023027091914328667507301211346246517989375518219032063985309116104610342943599720199000983788565908412322364517511507329050381805515537410145754897460099413145285688926955018800307981089900134612969887256894279662505156543277937162704747756330872389153696924032000950087625413714694310482625919502204404539226646469117608332320134010277260138796868056611244706359574099649523214788906205138984646025793209037723264651715495624146446817490790337491821665266526117504010372289397107251171426933598292081133992957993435283330095264424373392172595254337444147744116683732921154755183549495132603672609150320828859929753328907221042904225509225960145881160936890682571990623606316354736297790272794175357212693023663135165897844081733480978234766179865083175300607411769485725704806086569119081854615994521279603585713366276914274772952589742187359263940104036680754795950916514592442447856438329454962995530174789612609753956428452840839104891545648818374862938957633567930792362983317228852898933715511882689715466210682598874898707728527414018572775064188713652861527511099860466657679417965241822438549656243916434665746776927039990897099651118499057345826489223196479798007386951562961765512921558181710878588157361849660510270677965512819557722879959617812094570819604181959963073493070332810698934642098508251084744088669629413583850383553395800299834664047191538253036539274223084966229657472936617697301884304226303196822688447032065749203626633304226281938994768321576965605786799389896201269305322386596614012058105728167275726117990495370247311364299502237091657591735821745215842260265216431774083283639617440314192493956619579728447040774037372230207942427753739091040149470159049457056576330720123590036163191335948631997166718982477006520760129607823887164111646499657392848706697200207738425464488760584894347431799056599621187708275239048817164060145140488199412118014169558610700539637737164298950759369436072153404154210957970333990732932042538154143101434286941348478745666584176978528668600759215006052331666574267379554259527530094361255468704538182332515165106072976938217078517440085211014648749197063037989077272887318109778797744310290528748624547968200442850392625601611357409787464317174167127792813512251620058128054538695606039512606576751159344653201392052943249087606605530273264151304581458421317225730860018872576332941489722094002567768734903420890540072313015904602092390092316566060232710118240240795193467775968605085315764911412746861894118904870623011165270308776310420214588252959222657911533535921678286143285435551068709511640460099236032832695472380599654654179009384435474042607180175521699406718512919776477731020620279980803818070765334591682170769356746685415198291668497800334960574339845337875897051443827828055436730663180481763224805533184674766186355466628134664788682957162886873700772924473152345596759553397408959817944674425117919911368631124542588462645922771726745706696089351002898455699170968015992999663155713393201261499562776004516025682000097119397800423808002878285491362310879889076788041093011942716057393147138329998343440105885099630751264615346449023497468654965057940205903868137394356993280789201882113783204966039608421098813640686069707118260937716187264893819475773708233550405282991795763011380712233609614873247410983046076671399558739807463938161388563284490845912217508079601364095550924153442648587849534649768166102156868306809087711981216987766877575399099825475371479821429923600789452330162609003798475943682509926801935623728866238664273644352898717138475767779367829421299794717045348100465906851947957140136143727748519195662901810847317485859690384303188118388964469034493382611763933026400191699862892655355922414283010435900620389514256108055900905955379487,18420573351617743938918649711445405195409930881696170597483495790129503011330052735694522581823677817079045775021315959864168769170670789225556494415911767308360679670435493860574717337045156173784072017501900950159404756413745581223099270035376171428278385498280650772107759462350327477452769216446717010716399625186499697034242317998416881590509161920701672530508952744907748947365283842937189380033620338333513398803278263988045175579783166808008459035987234098147294405344351461084565414438713977788390661314912430618372259615600758339817630412864756696953763952112158923221255875698946585204694813620496393905199743513770484982635053500935927832390964398393946396629772987962576866455196847106886177034681212099619432098655088580891154686463778617567329487436628673314967861686223764506361874901974531014106094730143639326392525457426068980306880620349368430287026548370059597896818720949413045588496843729216400955396913987280309124858505729033800613012700178051991677844718367,[⟨-13,2,0,26⟩,⟨-13,2,1,26⟩,⟨-13,2,2,27⟩,⟨-13,2,3,33⟩,⟨-13,2,4,28⟩,⟨-13,2,5,32⟩,⟨-13,2,6,29⟩,⟨-13,2,7,31⟩,⟨-13,2,8,29⟩,⟨-13,2,9,31⟩,⟨-13,2,10,30⟩,⟨-13,2,11,30⟩,⟨-12,2,0,25⟩,⟨-12,2,1,25⟩,⟨-12,2,2,26⟩,⟨-12,2,3,32⟩,⟨-12,2,4,27⟩,⟨-12,2,5,31⟩,⟨-12,2,6,28⟩,⟨-12,2,7,30⟩,⟨-12,2,8,28⟩,⟨-12,2,9,30⟩,⟨-12,2,10,29⟩,⟨-12,2,11,29⟩,⟨-11,2,0,24⟩,⟨-11,2,1,24⟩,⟨-11,2,2,25⟩,⟨-11,2,3,31⟩,⟨-11,2,4,26⟩,⟨-11,2,5,30⟩,⟨-11,2,6,27⟩,⟨-11,2,7,29⟩,⟨-11,2,8,27⟩,⟨-11,2,9,29⟩,⟨-11,2,10,28⟩,⟨-11,2,11,28⟩,⟨-10,2,0,23⟩,⟨-10,2,1,23⟩,⟨-10,2,2,24⟩,⟨-10,2,3,30⟩,⟨-10,2,4,25⟩,⟨-10,2,5,29⟩,⟨-10,2,6,26⟩,⟨-10,2,7,28⟩,⟨-10,2,8,26⟩,⟨-10,2,9,28⟩,⟨-10,2,10,27⟩,⟨-10,2,11,27⟩]⟩,
⟨2,-4,0,-3,-1,[(-1,3,1),(0,-4,1)],-1,3,1,4,0,-4,1,4,4,12,3,1,461586751705312874747997140082427931146470409193558382534370457662467735035116815427359699016804066650661062327738901680012152484502038599214427937835984263025778443194057080119652432381420291926689743865613233893913277702990533965923057894388399854913700878690588043836092277827821415328151719714671055425116099433454509435902611030860384105755013221219368231494561528824192191390047997967189177002501787034780734174668564211151492764387534215629269949899830389070926845838762378324967237526789263349900142415729153654446976447676919057503677911772983914804655981137373789643809315231961718215649034951150141432651015024956152780779626143775200073793219124751388033472053390338947508064506474413620070268729055885326351380336692190303347451813439786382994148710953649045183308660387030842632375212145780328031755482188659478899026324095232623407180781567320156703311077474840933461591680937533282787103830463454337905649958812072301784272751292609706762884566601075562894501318191961687809351062748308651537677937420190079742941955791332577789991980487442915867821259260307764648966454676995445119682849811500534326174043818580801213579999152381894298962221577212687968004199016230569132931518726755207358303853017886151020524972794775319786336958407376054425996466343099459386247509087909339391713700355778358346839115188316967835438110303535320680792295926104329929850785957859043834417152077909422231165850172446270868370868379356080868639719182451960543109553067692954364573022003298946241158238059007387436739895312488680948249855447696512819415590714779880125611331928281803063559702914800364259152915110034085773007789761465478159928422030898534267593164353628946846195144462848230596538918619130447906904240840469273976984738473098479057602273847076183407734940538400789204551985990566038113890700002546701641499570845803170907330515273556178306601088675029032077923055429860517115745012833656511582006554116960314202745038230650751938040985948979111626531748731832215649262788586284080726344393164799992002282618110495005013366447864990069840777242143648406801091909272159729043647801050947490801626806460545606329342134887748842243563097764092753043781519365743147407598320319445785674368600521788885077953148016380266912932795532778242823398518665823949774452101525272121466438663655547895136984269429219848991483496675303104589701294567602713244236552684823009452454479329081024243081893650589943612290759870151908844458747389836988340814742557131457031620125495306560629839636259308302575258998682954496551827935891148603998605771066061196712709838114472243293077210616543029678277373455434053470165850835117706193981674070530698683045374994137801289286455340445795754490387450776137705209379188633916077741562410236331138868426448622380285633831477116333978946801075250921914686445054683762320461580508007289615154317286966975400165600729114878463260498407344394123886165769938239818620075812815411073521432784589972454519798705737104863054649710120994313556418132766229831512352459628677408222204846940150098358860564119647577358537018215419743985610346893437383453491246513840493908652508618405904355677379023012233975053611023859732107173208112373504254616762652310312101079022443490126197494645823858148352681794940423029334141667482250040423104884352183271282553021428755542467832385724660469740530193255330880191486013769881692369481174938726413893889213124626903050137625534899301355734446869084942743392770361283111495775024264134637795620717648971193565999756481020203629433296131091806108119312558111899835838461610965681753711211684126642851367447237951663490730412510080925521615322055675694693956340242159391095182519474156736023320579981781101353971630555284511651369855340966649688443610695548587295038507266848007793772020564307257778958556310049891679075135507921319743734411903506327622122865800089449470252234458017823677431182405228956987900410791049495536093530325459030626055083046471394337430442179148036003596549133773644540608706979144731667817644266719126457994925563019180313439533348465526388031112644018237287033377036638747872978995645305044639682707240827193260531655194016967820683043992323413353934565490748985403264771728328831853891971628235586916812809471116187229516552411744249551907767481215567238888693708805001396027784952852196234381433527692284120663650374126763334493388139299008920532774637822222396713656045349508386793930610251138293524865687550188160673967887237317634905336255915345035142601878264938899280172152776350005025792690346293998809262726862307924648977164599071583631961319456215827239024584278537911782975544747499329490407035946811063887715510582449136109308531900789292312837233875333800662347743858269413854546851622671442950975903090107179674145347665998392709378381868959852162840443947523517008587132010065104519701673968241351412382714184414615170625094432289232593094944,18403044986372543185442721505387000644435981352287747828348813615123991712315476941807312225586722386235532637350675099522239650577489600509486341697209685221766228710368419802613793315383163785432135004227376051855830818935903983541485619214181469038836375155382914254447632142230050954837268866025263040734671855489158804129937123761639735763236674116482226231673516301470267822810624972436584144862664456658090749117547301992255368151206563661892001597738945468072458022783570398123597530809013476001477835520666941124421916650920248753807673959691141323933289134863337183104006563669374672997418626960335569178120660348512003685815998511803031414943775876727591495883639378025611398565071560029435071572957372673496531513880726144061926078089242940207141822111977512529223231718331357484766492306981157813681609003898349118522316530650226657390369549585284192351583575855626405071193034302049860978222759008430665666707706044239038495984201603462971454386154358287827057552392992,[⟨-7,-1,0,21⟩,⟨-7,-1,1,19⟩,⟨-7,-1,2,18⟩,⟨-7,-1,3,13⟩,⟨-7,-1,4,17⟩,⟨-7,-1,5,14⟩,⟨-7,-1,6,17⟩,⟨-7,-1,7,14⟩,⟨-7,-1,8,16⟩,⟨-7,-1,9,15⟩,⟨-7,-1,10,16⟩,⟨-7,-1,11,15⟩,⟨-6,-1,0,20⟩,⟨-6,-1,1,18⟩,⟨-6,-1,2,17⟩,⟨-6,-1,3,12⟩,⟨-6,-1,4,16⟩,⟨-6,-1,5,13⟩,⟨-6,-1,6,16⟩,⟨-6,-1,7,13⟩,⟨-6,-1,8,15⟩,⟨-6,-1,9,14⟩,⟨-6,-1,10,15⟩,⟨-6,-1,11,14⟩,⟨-5,-1,0,19⟩,⟨-5,-1,1,17⟩,⟨-5,-1,2,16⟩,⟨-5,-1,3,11⟩,⟨-5,-1,4,15⟩,⟨-5,-1,5,12⟩,⟨-5,-1,6,15⟩,⟨-5,-1,7,12⟩,⟨-5,-1,8,14⟩,⟨-5,-1,9,13⟩,⟨-5,-1,10,14⟩,⟨-5,-1,11,13⟩,⟨-4,-1,0,18⟩,⟨-4,-1,1,16⟩,⟨-4,-1,2,15⟩,⟨-4,-1,3,10⟩,⟨-4,-1,4,14⟩,⟨-4,-1,5,11⟩,⟨-4,-1,6,14⟩,⟨-4,-1,7,11⟩,⟨-4,-1,8,13⟩,⟨-4,-1,9,12⟩,⟨-4,-1,10,13⟩,⟨-4,-1,11,12⟩]⟩]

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
theorem hV : cfg.vbound 66 = true := by decide +kernel

def aZ : ℕ → ℤ
  | 0 => 1
  | n + 1 => ((GalCert.ball adjL (0, 0, 8) (n + 1)).card : ℤ) - (GalCert.ball adjL (0, 0, 8) n).card

theorem ha (n : ℕ) (hn : 1 ≤ n) : aZ n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact GalCert.Cfg.card_step hc k

set_option maxRecDepth 100000 in
def Avals : List ℕ := [1,6,12,17,22,27,31,35,40,45,50,56,62,68,74,79,84,89,93,97,102,107,112,118,124,130,136,141,146,151,155,159,164,169,174,180,186,192,198,203,208,213,217,221,226,231,236,242,248,254,260,265,270,275,279,283,288,293,298,304,310,316,322,327,332,337,341,345,350,355,360,366,372,378,384,389,394,399,403,407,412,417,422,428,434,440,446,451,456,461,465,469,474,479,484,490,496,502,508,513,518,523,527,531,536,541,546,552,558,564,570,575,580,585,589,593,598,603,608,614,620,626,632,637,642,647]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA0 : (List.range' 0 4).map cfg.Af = [1,6,12,17] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA1 : (List.range' 4 4).map cfg.Af = [22,27,31,35] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA2 : (List.range' 8 4).map cfg.Af = [40,45,50,56] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA3 : (List.range' 12 4).map cfg.Af = [62,68,74,79] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA4 : (List.range' 16 4).map cfg.Af = [84,89,93,97] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA5 : (List.range' 20 4).map cfg.Af = [102,107,112,118] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA6 : (List.range' 24 4).map cfg.Af = [124,130,136,141] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA7 : (List.range' 28 4).map cfg.Af = [146,151,155,159] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA8 : (List.range' 32 4).map cfg.Af = [164,169,174,180] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA9 : (List.range' 36 4).map cfg.Af = [186,192,198,203] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA10 : (List.range' 40 4).map cfg.Af = [208,213,217,221] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA11 : (List.range' 44 4).map cfg.Af = [226,231,236,242] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA12 : (List.range' 48 4).map cfg.Af = [248,254,260,265] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA13 : (List.range' 52 4).map cfg.Af = [270,275,279,283] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA14 : (List.range' 56 4).map cfg.Af = [288,293,298,304] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA15 : (List.range' 60 4).map cfg.Af = [310,316,322,327] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA16 : (List.range' 64 4).map cfg.Af = [332,337,341,345] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA17 : (List.range' 68 4).map cfg.Af = [350,355,360,366] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA18 : (List.range' 72 4).map cfg.Af = [372,378,384,389] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA19 : (List.range' 76 4).map cfg.Af = [394,399,403,407] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA20 : (List.range' 80 4).map cfg.Af = [412,417,422,428] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA21 : (List.range' 84 4).map cfg.Af = [434,440,446,451] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA22 : (List.range' 88 4).map cfg.Af = [456,461,465,469] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA23 : (List.range' 92 4).map cfg.Af = [474,479,484,490] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA24 : (List.range' 96 4).map cfg.Af = [496,502,508,513] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA25 : (List.range' 100 4).map cfg.Af = [518,523,527,531] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA26 : (List.range' 104 4).map cfg.Af = [536,541,546,552] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA27 : (List.range' 108 4).map cfg.Af = [558,564,570,575] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA28 : (List.range' 112 4).map cfg.Af = [580,585,589,593] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA29 : (List.range' 116 4).map cfg.Af = [598,603,608,614] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA30 : (List.range' 120 4).map cfg.Af = [620,626,632,637] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA31 : (List.range' 124 2).map cfg.Af = [642,647] := by decide +kernel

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
theorem hsmall : ∀ n < 11, GalCert.conv aZ [1, -1, 0, -1, 1, 0, 1, -1, 0, -1, 1] n = ([1, 5, 6, 4, 0, -1, 0, 4, 6, 5, 1] : List ℤ).getD n 0 := by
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
theorem hgfZ : PowerSeries.mk aZ * ((X ^ 10 - X ^ 9 - X ^ 7 + X ^ 6 + X ^ 4 - X ^ 3 - X + 1) : PowerSeries ℤ) = (X ^ 10 + 5 * X ^ 9 + 6 * X ^ 8 + 4 * X ^ 7 - X ^ 5 + 4 * X ^ 3 + 6 * X ^ 2 + 5 * X + 1 : PowerSeries ℤ) := by
  have hD : ((X ^ 10 - X ^ 9 - X ^ 7 + X ^ 6 + X ^ 4 - X ^ 3 - X + 1) : PowerSeries ℤ) = GalCert.polyOf [1, -1, 0, -1, 1, 0, 1, -1, 0, -1, 1] := by
    simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
  have hP : (X ^ 10 + 5 * X ^ 9 + 6 * X ^ 8 + 4 * X ^ 7 - X ^ 5 + 4 * X ^ 3 + 6 * X ^ 2 + 5 * X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 5, 6, 4, 0, -1, 0, 4, 6, 5, 1] := by
    simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
  rw [hD, hP]
  exact GalCert.Cfg.gf_from hc hV aZ ha _ _ 11 (by decide) (by decide) hgfw hsmall

theorem hpx : SGBridge.pathOk adjL (0, 0, 8) [(1, 0, 8)] (1, 0, 8) = true := by decide +kernel

theorem hpy : SGBridge.pathOk adjL (0, 0, 8) [(0, 0, 10), (-1, 0, 11), (-1, 0, 9), (-1, 0, 7), (0, 0, 5), (0, 0, 3), (0, 1, 0), (-1, 1, 1), (-1, 1, 2), (-1, 1, 4), (0, 1, 6), (0, 1, 8)] (0, 1, 8) = true := by decide +kernel

def clsW : Fin 12 → (ℤ × ℤ) × List (ℤ × ℤ × Fin 12) := ![
  ((0, 0), [(0, 0, 6), (-1, 0, 4), (-1, 0, 2), (-1, 0, 1), (0, 0, 0)]),
  ((-1, 0), [(0, 0, 6), (-1, 0, 4), (-1, 0, 2), (-1, 0, 1)]),
  ((-1, 0), [(0, 0, 6), (-1, 0, 4), (-1, 0, 2)]),
  ((-2, 0), [(0, 0, 10), (-1, 0, 11), (-1, 0, 9), (-2, 0, 7), (-2, 0, 5), (-2, 0, 3)]),
  ((-1, 0), [(0, 0, 6), (-1, 0, 4)]),
  ((-2, 0), [(0, 0, 10), (-1, 0, 11), (-1, 0, 9), (-2, 0, 7), (-2, 0, 5)]),
  ((0, 0), [(0, 0, 6)]),
  ((-2, 0), [(0, 0, 10), (-1, 0, 11), (-1, 0, 9), (-2, 0, 7)]),
  ((0, 0), []),
  ((-1, 0), [(0, 0, 10), (-1, 0, 11), (-1, 0, 9)]),
  ((0, 0), [(0, 0, 10)]),
  ((-1, 0), [(0, 0, 10), (-1, 0, 11)])]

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

end P315681

open PowerSeries OMA.S_oeis_a315681 in
theorem OMA.solution : type_of% @OMA.S_oeis_a315681.main := by
  refine ⟨?_, ?_⟩
  · have hm : PowerSeries.mk (fun n => (a n : ℚ)) = PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk P315681.aZ) := by
      ext n
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_map, PowerSeries.coeff_mk, ← P315681.hbr n]
      simp
    have hD : ((X ^ 10 - X ^ 9 - X ^ 7 + X ^ 6 + X ^ 4 - X ^ 3 - X + 1) : PowerSeries ℚ) = PowerSeries.map (Int.castRingHom ℚ) ((X ^ 10 - X ^ 9 - X ^ 7 + X ^ 6 + X ^ 4 - X ^ 3 - X + 1) : PowerSeries ℤ) := by
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, PowerSeries.map_X, map_one, map_ofNat]
    have hN : (X ^ 10 + 5 * X ^ 9 + 6 * X ^ 8 + 4 * X ^ 7 - X ^ 5 + 4 * X ^ 3 + 6 * X ^ 2 + 5 * X + 1 : PowerSeries ℚ) = PowerSeries.map (Int.castRingHom ℚ) (X ^ 10 + 5 * X ^ 9 + 6 * X ^ 8 + 4 * X ^ 7 - X ^ 5 + 4 * X ^ 3 + 6 * X ^ 2 + 5 * X + 1 : PowerSeries ℤ) := by
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, PowerSeries.map_X, map_one, map_ofNat]
    rw [hm, hD, hN, ← map_mul, P315681.hgfZ]
  · intro n hn
    rw [P315681.hbr n, P315681.hbr (n - 1), P315681.hbr (n - 3), P315681.hbr (n - 4), P315681.hbr (n - 6), P315681.hbr (n - 7), P315681.hbr (n - 9), P315681.hbr (n - 10)]
    exact P315681.hrecZ n hn
