import OMAStatements.S_oeis_a312556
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


namespace P312556
open OMA.S_oeis_a312556

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 11) := [
⟨0,0,0,0,0,[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)],0,0,0,0,0,0,0,0,0,0,0,0,6817875915307256217283245585118976409363948545140650339916503148723048075940377677952378744439016724091370798595832478868671114928786489765294595266926865134357615296595094599397522530768855627028311148256014483818,36339520535335084507696615500887320720704019971964928,[⟨0,0,0,0⟩,⟨0,0,1,1⟩,⟨0,0,2,10⟩,⟨0,0,3,2⟩,⟨0,0,4,9⟩,⟨0,0,5,3⟩,⟨0,0,6,8⟩,⟨0,0,7,4⟩,⟨0,0,8,7⟩,⟨0,0,9,5⟩,⟨0,0,10,6⟩]⟩,
⟨1,-2,-1,0,0,[(1,-2,0),(-1,2,0),(-2,-1,5)],-2,-1,5,5,0,0,0,0,11,0,0,0,1207816468885128821699632447093771324248636547914001985702787735920249911252729796950436386572423420506818843281260966425284337337227988639341070506158649582264680934272364213134767195052553761685238181202020048450498567740954611728889816535182090522175165780327040778898953812422018045124219101759349135843551636204056592582042906241409556034226182848384143441288594606075654551963028078925157557610616141580223028091455269757311,2329510061683036988834790362193138894096418061833368378570419231850087864577512818232450067824458959233057,[⟨-2,-1,0,11⟩,⟨-2,-1,1,10⟩,⟨-2,-1,2,3⟩,⟨-2,-1,3,9⟩,⟨-2,-1,4,4⟩,⟨-2,-1,5,8⟩,⟨-2,-1,6,4⟩,⟨-2,-1,7,7⟩,⟨-2,-1,8,5⟩,⟨-2,-1,9,7⟩,⟨-2,-1,10,6⟩]⟩,
⟨0,0,0,0,0,[(1,2,0),(-1,-2,0),(2,-1,1),(-2,1,-5)],0,0,0,0,0,0,0,0,0,0,0,0,7070367576073728247653418140752461979595500304690185685100106516166373676711789646256342960442218587472079394275470903854781814038746088008293268666722230790247498026785074919932869187125369916151378167090635457230,49314741440882008413824216419376005271434213934112802,[⟨2,-1,0,11⟩,⟨2,-1,1,10⟩,⟨2,-1,2,3⟩,⟨2,-1,3,9⟩,⟨2,-1,4,4⟩,⟨2,-1,5,9⟩,⟨2,-1,6,5⟩,⟨2,-1,7,8⟩,⟨2,-1,8,6⟩,⟨2,-1,9,7⟩,⟨2,-1,10,6⟩]⟩,
⟨1,4,-2,0,0,[(1,2,0),(-1,-2,0),(2,-1,10)],2,-1,10,10,0,0,0,0,22,0,0,0,74245458665315075391699305203351655842001049393684357746416518978970565221448037142281919602493317057409935810695776820891967408373990740266569717320560790837738658822531017279044573934437058992619441811305329626447944769993047962422936353041944128169259023882555473426676780693764331979537815529823166609845171671395031933106082807664120236585656301583376617783482861682913679168682172977543511940752277693725615472022352901157106568546345862921297913092100108889014425710609600645989139693908133892291619002345127630683254125404025091818475386286229042944167495841205778747679435354279396289026249029260006102291795892779207676373298464520043114453950010467553033029722569942168018801283312574764587763393730532069508699540409140519495643556112564654711763519066975477289238716625530119467454940394616065658377257385886496864726743912114647967635600232531694,43332571747026025164071874849207770221587631152751273735941607750624885667343721466106950480531995804345860630295641814490428528342697586764192262211628904779809152417738228522878167487519548980837593369240870947,[⟨4,-2,0,22⟩,⟨4,-2,1,21⟩,⟨4,-2,2,14⟩,⟨4,-2,3,20⟩,⟨4,-2,4,15⟩,⟨4,-2,5,20⟩,⟨4,-2,6,16⟩,⟨4,-2,7,19⟩,⟨4,-2,8,17⟩,⟨4,-2,9,18⟩,⟨4,-2,10,17⟩,⟨6,-3,0,33⟩,⟨6,-3,1,32⟩,⟨6,-3,2,25⟩,⟨6,-3,3,31⟩,⟨6,-3,4,26⟩,⟨6,-3,5,31⟩,⟨6,-3,6,27⟩,⟨6,-3,7,30⟩,⟨6,-3,8,28⟩,⟨6,-3,9,29⟩,⟨6,-3,10,28⟩]⟩,
⟨0,0,0,0,0,[(0,1,0),(0,-1,0),(1,0,1),(-1,0,-2)],0,0,0,0,0,0,0,0,0,0,0,0,1178941529647303367578601749059614383054711843906639817044004382056186765821652949298384955951660888768659159540414347687731873821148326005371594926834692888029679270586057157270470276698788112292618990864265641588997726481520826942585044343395564418328901671782100981053560081685793980684423922475532465450806077439320373148881872523561913994719268607271002363629655435361828100538144007655344816351738279590289566676801716076544,4632422542846962348822110141671139174555032786231862206251390296600079044158665690190335200143702164004864,[⟨1,0,0,1⟩,⟨1,0,1,2⟩,⟨1,0,2,10⟩,⟨1,0,3,3⟩,⟨1,0,4,9⟩,⟨1,0,5,4⟩,⟨1,0,6,8⟩,⟨1,0,7,5⟩,⟨1,0,8,7⟩,⟨1,0,9,5⟩,⟨1,0,10,6⟩,⟨2,0,0,2⟩,⟨2,0,1,3⟩,⟨2,0,2,10⟩,⟨2,0,3,4⟩,⟨2,0,4,9⟩,⟨2,0,5,5⟩,⟨2,0,6,9⟩,⟨2,0,7,6⟩,⟨2,0,8,8⟩,⟨2,0,9,6⟩,⟨2,0,10,7⟩]⟩,
⟨1,2,0,0,0,[(0,1,0),(0,-1,0),(1,0,3)],1,0,3,2,0,0,0,0,2,0,0,0,35021443315330772618255927318772518138910185755738329554019695955441271602563319269407534961267876810141672275021802389750070499811755626492831561844822546468721269404655927366239872099131498538564599755347081812339320742205824668740979746530759434800118811600163622177837743980358610664316071265167012746309960066173708626792650760047128946877584344030803525053722660965773437111118128645930250106674136580875935802721692159834623728315920547156997551507441052200662213040051202231240135458919998938056783326404889659616626715370360355985299409687614312930662425539032889999832617746882242881927678166465261839263288637150509351069923225295555076873439993360464324745632731986998680834135235258645657582032927999379771590791044207559824632050346908093948794680031708756803362109403349809621613899117557009431459362919609606968801789272643210971043930793877860,42499104878876386974494473429019828892914413284325754526588752365790401162203440481540996386329403777356087193213661489755126151737017244946917478946711367713806075160051756335439851175326230125608944720677265764,[⟨3,0,0,3⟩,⟨3,0,1,4⟩,⟨3,0,2,11⟩,⟨3,0,3,5⟩,⟨3,0,4,10⟩,⟨3,0,5,6⟩,⟨3,0,6,10⟩,⟨3,0,7,7⟩,⟨3,0,8,9⟩,⟨3,0,9,7⟩,⟨3,0,10,8⟩,⟨4,0,0,4⟩,⟨4,0,1,5⟩,⟨4,0,2,12⟩,⟨4,0,3,6⟩,⟨4,0,4,11⟩,⟨4,0,5,7⟩,⟨4,0,6,11⟩,⟨4,0,7,8⟩,⟨4,0,8,10⟩,⟨4,0,9,8⟩,⟨4,0,10,9⟩]⟩,
⟨0,0,0,0,0,[(-1,2,0),(1,-2,0),(2,1,1),(-2,-1,-5)],0,0,0,0,0,0,0,0,0,0,0,0,7154540025428984687691071636162826694431103659144904693306488167409240277791889152691313461348969005363815408217314515857172509056234522988991826051966822198996194500147353048903640536106521235314359156878500724760,36348282007509234547210997929022993788408633244402084,[⟨2,1,0,11⟩,⟨2,1,1,12⟩,⟨2,1,2,21⟩,⟨2,1,3,13⟩,⟨2,1,4,20⟩,⟨2,1,5,14⟩,⟨2,1,6,19⟩,⟨2,1,7,15⟩,⟨2,1,8,18⟩,⟨2,1,9,16⟩,⟨2,1,10,17⟩]⟩,
⟨1,4,2,0,0,[(-1,2,0),(1,-2,0),(2,1,10)],2,1,10,10,0,0,0,0,22,0,0,0,74784250091424724529955487641496000217332726864510235036870774319336177166163998197265921720421500992600145470939886936360156769389513696760501588240711165177005913604960156941663856504381948268691350723777871971795401243481989135214108361821018165558180119382594767012141975078244657321475936405159748170726746106762603081410933553373131740543408750551129690255176958581553318735823529293194577690838964060857031410431357718257935257094376223466716805941680344809925379161836526394858550216131359014767920699868007738141352759229334502010760279491212833148095504469315647851903396160233773098434496166364175090941152831821921095971675870723953593379457864462372848532267781164240258377942692665861149887706381787777717918169324012887806360675362494220269589077621401497999133850500057970572902741953781646461649908186946309084685129945895446875485553420075384,32392195401980346228080535108348352995019837953325707546330505789149331302235416715167460585428968522144627372444928004195638967483164543838539856022270182692645507248871534257135200937305369154710333288200224853,[⟨4,2,0,22⟩,⟨4,2,1,23⟩,⟨4,2,2,32⟩,⟨4,2,3,24⟩,⟨4,2,4,31⟩,⟨4,2,5,25⟩,⟨4,2,6,30⟩,⟨4,2,7,26⟩,⟨4,2,8,29⟩,⟨4,2,9,27⟩,⟨4,2,10,28⟩,⟨6,3,0,33⟩,⟨6,3,1,34⟩,⟨6,3,2,43⟩,⟨6,3,3,35⟩,⟨6,3,4,42⟩,⟨6,3,5,36⟩,⟨6,3,6,41⟩,⟨6,3,7,37⟩,⟨6,3,8,40⟩,⟨6,3,9,38⟩,⟨6,3,10,39⟩]⟩,
⟨0,0,0,0,0,[(-1,-2,0),(1,2,0),(-2,1,1),(2,-1,-5)],0,0,0,0,0,0,0,0,0,0,0,0,14666019230318700307425858346485935436134199281687365077907749070450774444384436225554083513078574023260448805508022013235882148355930633806112338383342848754944756772121703254938699910190321486470031132938459496475,36351205077686812523757868776035098687368510931746890,[⟨-2,1,0,11⟩,⟨-2,1,1,12⟩,⟨-2,1,2,21⟩,⟨-2,1,3,13⟩,⟨-2,1,4,20⟩,⟨-2,1,5,14⟩,⟨-2,1,6,19⟩,⟨-2,1,7,15⟩,⟨-2,1,8,18⟩,⟨-2,1,9,16⟩,⟨-2,1,10,17⟩]⟩,
⟨1,-4,2,0,0,[(-1,-2,0),(1,2,0),(-2,1,10)],-2,1,10,10,0,0,0,0,22,0,0,0,37176609000500686177081577064677961856974582192056348758515236625043956403894340529853007757591730095059357784806287834961433434028078198546360525781209289465392795878808504547250735895610574296894261844815598065376846043568638120719939393605331098021408241149303509958636800510098728268102647222434803794275741228218572920184841997606792942620856329163402975019379997028958555019665418985925010141396990028891578873749470413967690424774566240203507305228734959345406407428892689705932325015879758578278383956797291736044523544807582405594063738603199421181957519295244089852696128585337976305107896101260763709444552773689439831631507918371657079759100686165255002213264541340210162905245252481325650268093635781057093262686682483919628236834308931642228079077759261961856021180229046246886037517273388639708093734945533211366178139298114812246010856248410140,32394763867011037716880526022948674398518477730624493212595693103751373267804526647528412517249656904505707861530276465328061446946900441500109929644757174933778226402705711796062850870025760098701332496649176190,[⟨-6,3,0,33⟩,⟨-6,3,1,34⟩,⟨-6,3,2,43⟩,⟨-6,3,3,35⟩,⟨-6,3,4,42⟩,⟨-6,3,5,36⟩,⟨-6,3,6,41⟩,⟨-6,3,7,37⟩,⟨-6,3,8,40⟩,⟨-6,3,9,38⟩,⟨-6,3,10,39⟩,⟨-4,2,0,22⟩,⟨-4,2,1,23⟩,⟨-4,2,2,32⟩,⟨-4,2,3,24⟩,⟨-4,2,4,31⟩,⟨-4,2,5,25⟩,⟨-4,2,6,30⟩,⟨-4,2,7,26⟩,⟨-4,2,8,29⟩,⟨-4,2,9,27⟩,⟨-4,2,10,28⟩]⟩,
⟨0,0,0,0,0,[(0,-1,0),(0,1,0),(-1,0,1),(1,0,-2)],0,0,0,0,0,0,0,0,0,0,0,0,1160811010892441298263765744169317654375440540466154726370254562926054886634164616131761944442249124251259783504490160839491055437343837738796531510623072343017911956713968918885188869716572252990934800244418507802638415284640372722175568941329659237372667872771809145285512409542243829076199953977062016300043340095845373855913953752408678192419155651002071844729518881532986521153418553240796192241541349570772417921316687454571,3531273802392313444681705944147143134222845092817888340724772623104568395971011479763159228165747255148906,[⟨-2,0,0,2⟩,⟨-2,0,1,3⟩,⟨-2,0,2,10⟩,⟨-2,0,3,4⟩,⟨-2,0,4,9⟩,⟨-2,0,5,4⟩,⟨-2,0,6,8⟩,⟨-2,0,7,5⟩,⟨-2,0,8,7⟩,⟨-2,0,9,6⟩,⟨-2,0,10,7⟩,⟨-1,0,0,1⟩,⟨-1,0,1,2⟩,⟨-1,0,2,10⟩,⟨-1,0,3,3⟩,⟨-1,0,4,9⟩,⟨-1,0,5,3⟩,⟨-1,0,6,8⟩,⟨-1,0,7,4⟩,⟨-1,0,8,7⟩,⟨-1,0,9,5⟩,⟨-1,0,10,6⟩]⟩,
⟨1,-2,0,0,0,[(0,-1,0),(0,1,0),(-1,0,3)],-1,0,3,2,0,0,0,0,2,0,0,0,35667979876107352759091859083905716881832548292272839941255959884125525895745678088258464147260009001664486283135545354028092201605761008170963705593735739344402829281916735970808491576081304362631737830046087302390928756594924605809605999548394747079246801422280072481135329267792723163753382082249950594765307510622006106211934607512979373750242957635479903508196152385686174698875632962123684863185309717511411871967700551024125857503686205696309823753911861790560696766082866815232871128014723698107548414312832169401315453528395983479192465786371360563338423687377148335834794298360388327373109297023260617740530982914593416512818089973155897078821269707687317427973767416517760221088436591366572749816243301289258737946770313464586194106446759716955623399406961435781550706458333048051501790781815753853441044374380035237395792037915883007440342091653483,32397332327031240908634106105748152111479222354170334835856455317240020980667010269833075542653613706545037561301853587027812186400665506315481366141069973971720927804559896086912185063436322732774305203028164971,[⟨-4,0,0,4⟩,⟨-4,0,1,5⟩,⟨-4,0,2,12⟩,⟨-4,0,3,6⟩,⟨-4,0,4,11⟩,⟨-4,0,5,6⟩,⟨-4,0,6,10⟩,⟨-4,0,7,7⟩,⟨-4,0,8,9⟩,⟨-4,0,9,8⟩,⟨-4,0,10,9⟩,⟨-3,0,0,3⟩,⟨-3,0,1,4⟩,⟨-3,0,2,11⟩,⟨-3,0,3,5⟩,⟨-3,0,4,10⟩,⟨-3,0,5,5⟩,⟨-3,0,6,9⟩,⟨-3,0,7,6⟩,⟨-3,0,8,8⟩,⟨-3,0,9,7⟩,⟨-3,0,10,8⟩]⟩,
⟨0,0,0,0,0,[(-2,-4,1),(1,-2,1),(2,4,-6),(-1,2,-1)],0,0,0,0,0,0,0,0,0,0,0,0,7028312176226513606757310289683807509812234537697437547961522000433144382850765667788262428545572117708931356140530742809659847321023941368193682106573039123517278623190389469305216815245052162797426571106070945793,24337480737440290926114581928430103704061856866639916,[⟨-1,-1,0,11⟩,⟨-1,-1,1,10⟩,⟨-1,-1,2,2⟩,⟨-1,-1,3,9⟩,⟨-1,-1,4,3⟩,⟨-1,-1,5,8⟩,⟨-1,-1,6,3⟩,⟨-1,-1,7,7⟩,⟨-1,-1,8,4⟩,⟨-1,-1,9,6⟩,⟨-1,-1,10,5⟩]⟩,
⟨1,-2,-1,0,0,[(-2,-4,7),(1,-2,1),(-1,2,-1)],-2,-4,7,8,0,0,0,0,11,0,0,0,1215071067769526433788909119324449060932554616557892088062118011248160545427869385421831458806213344333262158587137804835356611029963808002990880329141736787201995388945145645780755160713249003141916678855561227950702663685412552748595374127344343222422630567951612618173507016592615945091957279106939614568633902028549719765154022061638802772582175156161004275513066327436113088942670391115444462624914332186093850998478785748993,2331189895871905889919055554912605564722445957307491666761078123662215312722069269883227523670156533112877,[⟨-3,-2,0,22⟩,⟨-3,-2,1,21⟩,⟨-3,-2,2,13⟩,⟨-3,-2,3,20⟩,⟨-3,-2,4,14⟩,⟨-3,-2,5,19⟩,⟨-3,-2,6,14⟩,⟨-3,-2,7,18⟩,⟨-3,-2,8,15⟩,⟨-3,-2,9,17⟩,⟨-3,-2,10,16⟩]⟩,
⟨1,4,-2,0,0,[(1,-2,2),(-2,-4,1),(2,4,-6)],1,-2,2,8,0,0,0,0,22,0,0,0,27116175008790577186162319558501797227639857971741373862841109585448181659302931204328465393297937415506449095752493570946101832576942698072293503050938627535859832378600814128841082772074091142554684339912112044413671328333011443866385995539191193190247121450689107490148641869635194409900827564066381077434233745654487655446744227179602132285886953237358795207113140815618836418613537153854478828112846881298974203873098905067434238403836946757670661778105422487284694101301422178927208836559971017642336050590405940230205341618550710831641042225077158450615014560316529992897679261859569631658290591818023294155778534829857152382565074381476169076140995813410434027500808177899784315415146264657471644435222322363780914775056301748593127978862143283848510472787485589657554891544685277230229808835320340742311151408446223001652606715268786869459628135300953622905978225628222977519090917622637936179232679989743601833415820142651513546040217257887812698040000896903700477908361525168115391411691741057292775916572186149845741093232511113857739135163048177610885534941660658882035096330733578440484562162689046535342797363359702329433105954471420866052611367135712227034198874103875932057923085415066985447790964164191276748115991602680155597195922815524379742441727912777757515588798293040903087220437295912834138988321539260960503971242215484643584887974269819688491394392939706023377887026686446684360551855414742187348386827639581850743257808769246159063522233081626182578945114574398095759591682249329142887912397446765991077667092172660176762185608600622146466765700226864117280959514879077073194757281881657601515153802284900512803684099332951622042349103142892262622634650673668022165760683325404062024589024769460827397878502247745145526816467987603131861922437695354862238303944074955979851418342971037047705251828702404255788563916118227976916296997385870183962234682892075631472527960941328575276063730002686256881448630302158219992443505805219272961396162191776367009933333074173572955220395178690443359008217351779373411860209068595294084490556456290018204577392267164163964845198970627930187590128599029926963349189662606059575843778662553893717187136169957141615735553167668248716777249500488055878766863318261214906060468621525083077798511713434124687176357497636807427095667882498248723968724497017990516872746233626451179732539485255057219024541076798632130313356828618357459409554750275709587813170979310064074806278820080184962859338748537467562092079077754661505138103361788959375360624716897796988455561227948351992964809820062995394802373524384763008368652,310138366665667411813017593088919328627977052568635742438336753202999253317525618110681669799114734710239835830400240856588210249010945606703650582825732772885711578986985437770787227212446539637746645709404598633408655547716977456791814641377466150394368007131861564271060551824257730291918558711495583367733372600955070824470672842621312231899391438037333889453515419133264111427650123245781687442484154267695922219622501077100762322268162005179558441145958661162949454417078149387521069541206555190518065655755527152400882633113104697335873622631510284860568475714879764302624886747283755819591035891830183509856168035526231798456366,[⟨0,-1,0,11⟩,⟨0,-1,1,10⟩,⟨0,-1,2,1⟩,⟨0,-1,3,9⟩,⟨0,-1,4,2⟩,⟨0,-1,5,8⟩,⟨0,-1,6,3⟩,⟨0,-1,7,7⟩,⟨0,-1,8,4⟩,⟨0,-1,9,6⟩,⟨0,-1,10,5⟩,⟨1,-2,0,22⟩,⟨1,-2,1,21⟩,⟨1,-2,2,12⟩,⟨1,-2,3,20⟩,⟨1,-2,4,13⟩,⟨1,-2,5,19⟩,⟨1,-2,6,14⟩,⟨1,-2,7,18⟩,⟨1,-2,8,15⟩,⟨1,-2,9,17⟩,⟨1,-2,10,16⟩,⟨1,-1,0,11⟩,⟨1,-1,1,10⟩,⟨1,-1,2,2⟩,⟨1,-1,3,9⟩,⟨1,-1,4,3⟩,⟨1,-1,5,8⟩,⟨1,-1,6,4⟩,⟨1,-1,7,7⟩,⟨1,-1,8,5⟩,⟨1,-1,9,6⟩,⟨1,-1,10,5⟩,⟨2,-2,0,22⟩,⟨2,-2,1,21⟩,⟨2,-2,2,12⟩,⟨2,-2,3,20⟩,⟨2,-2,4,13⟩,⟨2,-2,5,19⟩,⟨2,-2,6,14⟩,⟨2,-2,7,18⟩,⟨2,-2,8,15⟩,⟨2,-2,9,17⟩,⟨2,-2,10,16⟩,⟨3,-3,0,33⟩,⟨3,-3,1,32⟩,⟨3,-3,2,23⟩,⟨3,-3,3,31⟩,⟨3,-3,4,24⟩,⟨3,-3,5,30⟩,⟨3,-3,6,25⟩,⟨3,-3,7,29⟩,⟨3,-3,8,26⟩,⟨3,-3,9,28⟩,⟨3,-3,10,27⟩,⟨3,-2,0,22⟩,⟨3,-2,1,21⟩,⟨3,-2,2,13⟩,⟨3,-2,3,20⟩,⟨3,-2,4,14⟩,⟨3,-2,5,19⟩,⟨3,-2,6,15⟩,⟨3,-2,7,18⟩,⟨3,-2,8,16⟩,⟨3,-2,9,17⟩,⟨3,-2,10,16⟩]⟩,
⟨2,-2,-1,4,-2,[(-2,-4,7),(1,-2,2)],-2,-4,7,8,1,-2,2,8,11,22,2,1,94219102182014546121087045543157957430140497539720493175464520457918717786675914314420093422031149324948363136659215708218051584428173707240194290171242928755444754151823359674792978561922038667692475653994723758256360885334506265961538996702127040148869431337913862319163030636988217360183148482922074938690241085112523624487655485879172474682413091173632972080690123159452705598451001289876878266487169560300303612948041448830319936489783286888695776318244636649041725534508377564887080938068633914733856811218064432273112780784290453919775812646528314786854498454442262381008536427481714124704866377326927153635592723509117021536314974443194440152940549660662737606532682095141497675434832478054757948105141381412090731742506742759600706426754042973730651407493968377543353855271827223254681657914623570088241213748925538451954260465244388260611096322190199264023191028023569428360696086154264426958059622279955228488015988520586157938046583912400700322459708962776648170273450126301449044618054373530460516885641390810816893475686467807656175539940990555041703795623070742469401256241245299778507480151755014250380771042659988044724340972402538584881921196432821349120213336758466676495897874853868763559651126283117528012652139547459866946863143789216372300853244466028460992003504391082987564906863676000785988485054953372323169791784668642513598290710750792160278975821840043314986766711388890550005228252861249550726830378874379463973263008680158774023597341048309623483480161301085952815950449213721794867404784838288877589421043707328090989441197945707335214361560291257500441004125964760592198979384367508814760429821259545065646971697960906464443743838030483822384002197822957803672552356269272603242567318942995024910147179686334680513887565612195530473469514488131141954005793919632355568190957182361522429163576216804645355672224264285192888344287639635560531611245026885291943122070080371700240609486152250608105931457684117994127409223282114146362075180537429726601250097025833878995313116603180642539794433280055646154746499173582935735136778309416686913744298361440098765962526781618629575301087353960400692029537917405709149677720114590903090753816908884830991911604111718091435628094895488865926668165148808842895387948092480451069066185299516210796568023196657120618234650643360885922142733318510846986258297374114582877097590255407378197705254523828774919787708770350817290769265068643615070421721460081624906245066383619360911552713839764913786379331906093636506334819894490653956702602484720921374174699170231553507814305668414893672314802305747684662004404152504760870112015715499576673489876923959835635745681420022383752738136669804959133083267791585329552175684510095957430349082795476040880299185348326217238197799775057038907806219079977046999603608224753600195685160932767772951995063057649410012951141749852591110042701245070315514441801645713001149709222887628207891512263285941676008639511757775662095977532629342015533574804661759065580340156086571249266880178193845828824966213676733329623433098487681191830088902852754506878936033919882184847200372715430935247265840844169600654519840028872849467459042074704079762767021002829010129352620509824394146701121935466470287379338631169378952288237561312912924377302786213427704918415001265714270001711234150843568248248192576793417013228907824170461443542168518599650563789100469117730813479517033430337449032725280890852883979527852318108732377818192883901824069264198976983146661104265215327537539473544030032099843960164670672144019657010109080857846080115673996236839135012662574038657934807848982378254343606928599586876185716089017461962274245762016897691715593994551277387104063713140131565617489421834778276089229589655033634228055145205483651314784561250759286004619767347992768621731206604730252255090414211554284890394961309276609109136806170527452447916332552117584697510372716011125024107597403109166429156096623703189702084641999039635881011029289598661754841051651695739026667051975928734565587862265045323008707822613749019242860118603379204534787262603044223940299403306101068023549280818262800541561092598351067893794759946509158441021126710316764257067794404425124620425434747503318532517017217819410985402604993493801073089164348017818898776678630155263423539720958969662888292890762521481488789924163776779690538914906441652587323073544756741861171070947448983102325839768897807037116953402897382765419698285202667186234048631610066884038235684808099825511746099273815251261232135097265885039617091339715877229309862438570734174005614415739608527222313728719028307837295205444766390031195256246089075112799799272569744393003870460878324530845781153684323485245148774597223192806184916059197939512324561889446952703828055849074496846930649419180294648592184267712935733814443829844371630715479686967365147346939003891019409754387042692811722179508659142850824673162944836658470675222200860069801094521926754881125817140866835797799624372258322134345826883567678361849892685057371970317281446763803478900468223010186743250203952898828301703277111399664744317051695800440555758801181453050842055939967007198079510649737050687175929924981899220443714189129199223332606204453237570229690750146000548181940112460843139707811959786196889679002001525627156038506803517635943900709533271705221862021820451117383201503494801559726640070663668878664085530861734854548617957151379123951366716969877961350638848410364113191962328918342939828005510379572235995736764512097230208561342388023192639643546900653235251198102648666194980219359556167227343055280693628344569761971595882920531438932056697870527474008372356579975326770297756892015384794693418457504837530729223465017125885178447463012875031861609684637969164726420499714476707844755932071670042378275262265119484357320006591178150900966359082382229126779231463073891975098306348225841503873557882227450120570053241202199249886367119494920942051986318568014073117447029917003501874425670603059980320500041953773149553533162173806919842120206868550330009399106190667375626078800483835065266413620360892839007126896713893287431510780155879514925855311974086610364045936979671369233066848563371968900117064354747131031350729235727585478723129761768234802232474337956350941562224125183970901185273867496661346293441431596323330611503521656742079510366506579799475819164586194237341973748967191156528145371981910947671121817078623631918606049842379886766501476475350005323926980086018017352438477801125309703580291866800217955994601272650128479276397805905176634604074533514605326388711144373024026663200122204083041654076091317699180845331812752879065596931219164636505541710044486110617589729771246798511638228857287047779152191565903230034198848572122778413099571357158361856086045764640438201545150369627935906333658598444965603182082041905317215985239882693579604986192822037510912134777629972096450869814427833052418150166766200446623757,1350205772605483852183751427933830907678035656202211010097368797526182838383283123463853557196602293390577606576804527794136026170653323015867360901434583174271161932889485309063318170818829513272351449760521488965702553448785458418749643917954398697349268067124148610366639961899976197062797925854324090217765976803759100719915621649672013574250290452888741961322926451850323381689717161360167448603596878297949046715563917373115026844465308170838661064182404383338935002558287765838032036891387335880590126891196951563704835901572638430707306574100116898460951559008273840559030049395724284362364699585019164859920353926753343775197264083823742656872743693960074854987678935815862203971590632825072908860155914599044575499209141377958730207670624026911488276396976101657506196221334352514988392753297910784053916214608763396911436405785026448231998249208132526357512537853977283204887317853206829381227956478489120821222658275412931306385610690117445350376511498937408109244761107080832525283122781030231740744193597478947530674879724703251118835571111020945802645632021742368327791151163047325775600484842894633595208351263262375200599641981761950762719593381814485217414781258423454366725424679571260059141548663096473099947256451761958315386514716051889710177002805887751728102002361788241896117177123432534531634612076184578128501863140297378002912527970412900514328093813499546190261644606257839487990571303132381939582881114586368148245031875049707002462332435335625504109303389983022279948030714215555709521965166281466400666041498698536943511373905205202191853879197705582592347260328623159942172224661380177114797928589802995642843879914749762222237552386248310490519127970940468535343,[⟨-2,-2,0,22⟩,⟨-2,-2,1,21⟩,⟨-2,-2,2,12⟩,⟨-2,-2,3,20⟩,⟨-2,-2,4,13⟩,⟨-2,-2,5,19⟩,⟨-2,-2,6,14⟩,⟨-2,-2,7,18⟩,⟨-2,-2,8,15⟩,⟨-2,-2,9,17⟩,⟨-2,-2,10,16⟩,⟨-1,-3,0,33⟩,⟨-1,-3,1,32⟩,⟨-1,-3,2,23⟩,⟨-1,-3,3,31⟩,⟨-1,-3,4,24⟩,⟨-1,-3,5,30⟩,⟨-1,-3,6,25⟩,⟨-1,-3,7,29⟩,⟨-1,-3,8,26⟩,⟨-1,-3,9,28⟩,⟨-1,-3,10,27⟩,⟨-1,-2,0,22⟩,⟨-1,-2,1,21⟩,⟨-1,-2,2,12⟩,⟨-1,-2,3,20⟩,⟨-1,-2,4,13⟩,⟨-1,-2,5,19⟩,⟨-1,-2,6,14⟩,⟨-1,-2,7,18⟩,⟨-1,-2,8,15⟩,⟨-1,-2,9,17⟩,⟨-1,-2,10,16⟩,⟨0,-3,0,33⟩,⟨0,-3,1,32⟩,⟨0,-3,2,23⟩,⟨0,-3,3,31⟩,⟨0,-3,4,24⟩,⟨0,-3,5,30⟩,⟨0,-3,6,25⟩,⟨0,-3,7,29⟩,⟨0,-3,8,26⟩,⟨0,-3,9,28⟩,⟨0,-3,10,27⟩,⟨0,-2,0,22⟩,⟨0,-2,1,21⟩,⟨0,-2,2,12⟩,⟨0,-2,3,20⟩,⟨0,-2,4,13⟩,⟨0,-2,5,19⟩,⟨0,-2,6,14⟩,⟨0,-2,7,18⟩,⟨0,-2,8,15⟩,⟨0,-2,9,17⟩,⟨0,-2,10,16⟩,⟨1,-4,0,44⟩,⟨1,-4,1,43⟩,⟨1,-4,2,34⟩,⟨1,-4,3,42⟩,⟨1,-4,4,35⟩,⟨1,-4,5,41⟩,⟨1,-4,6,36⟩,⟨1,-4,7,40⟩,⟨1,-4,8,37⟩,⟨1,-4,9,39⟩,⟨1,-4,10,38⟩,⟨1,-3,0,33⟩,⟨1,-3,1,32⟩,⟨1,-3,2,23⟩,⟨1,-3,3,31⟩,⟨1,-3,4,24⟩,⟨1,-3,5,30⟩,⟨1,-3,6,25⟩,⟨1,-3,7,29⟩,⟨1,-3,8,26⟩,⟨1,-3,9,28⟩,⟨1,-3,10,27⟩,⟨2,-3,0,33⟩,⟨2,-3,1,32⟩,⟨2,-3,2,23⟩,⟨2,-3,3,31⟩,⟨2,-3,4,24⟩,⟨2,-3,5,30⟩,⟨2,-3,6,25⟩,⟨2,-3,7,29⟩,⟨2,-3,8,26⟩,⟨2,-3,9,28⟩,⟨2,-3,10,27⟩]⟩,
⟨0,0,0,0,0,[(0,-2,1),(2,4,1),(0,2,-2),(-2,-4,-2)],0,0,0,0,0,0,0,0,0,0,0,0,7112484625608372699268537323471901775013349834691724894904022958944158330182944852949085014902960310754501620326966626219928606247897088346032677324658291554228584329410485822339582461365368740824393288261088690178,48268290300975873884007537858836199274118420308844546,[⟨3,-1,0,12⟩,⟨3,-1,1,11⟩,⟨3,-1,2,4⟩,⟨3,-1,3,10⟩,⟨3,-1,4,5⟩,⟨3,-1,5,10⟩,⟨3,-1,6,6⟩,⟨3,-1,7,9⟩,⟨3,-1,8,7⟩,⟨3,-1,9,8⟩,⟨3,-1,10,7⟩]⟩,
⟨1,4,-2,0,0,[(0,-2,3),(2,4,1),(-2,-4,-2)],0,-2,3,4,0,0,0,0,22,0,0,0,112391891201617445877029846634174374528601345472895437837445508377104153480656854646800210699667245625886612585914932603768926442051294267941226394935267742289397109050336592063414894644805527385081689828464090710477347618210722296031921175122985652129591131350077569830269344080827145887936867230901828666726059914666763893517477860669935639693247473681407178448191047112404526012178401293717011926540101576342148405222675319179181477771322706550657625932177878074094725988975429272023290367643399362603430326147993554224155180244599355325901460134411588448968122136936932510475513635308551963889778827474084383542696925219097789986077448942483883928270800300351757695823275538689313374564741628476017221129230207049015059528449972869165807759033618857396101014293979958992142806066526754050362297880678343259072534835073872484249698528441580004364217600729091,42866395363167126051688329121890034854386648874963877783000949850495217203470273922426029699598030743804373395873187437941977388912807161791820593909660509879509870802606625353696900098791285930492438677123457027,[⟨5,-2,0,23⟩,⟨5,-2,1,22⟩,⟨5,-2,2,15⟩,⟨5,-2,3,21⟩,⟨5,-2,4,16⟩,⟨5,-2,5,21⟩,⟨5,-2,6,17⟩,⟨5,-2,7,20⟩,⟨5,-2,8,18⟩,⟨5,-2,9,19⟩,⟨5,-2,10,18⟩,⟨7,-3,0,34⟩,⟨7,-3,1,33⟩,⟨7,-3,2,26⟩,⟨7,-3,3,32⟩,⟨7,-3,4,27⟩,⟨7,-3,5,32⟩,⟨7,-3,6,28⟩,⟨7,-3,7,31⟩,⟨7,-3,8,29⟩,⟨7,-3,9,30⟩,⟨7,-3,10,29⟩]⟩,
⟨1,2,0,0,0,[(2,4,3),(0,-2,1),(0,2,-2)],2,4,3,4,0,0,0,0,2,0,0,0,36422301027390741693132693723303094512447062889409627538257601912615899536333076978694779724513532073407003150989468898602271785626092063605408027567399723023979424014589525757970897256617406627070292646186664781593240188937454305348079149996600773933034307196323530836273189301991485269343629860929814329753752318168077024188381435558272403027508416663692503191665359137747165098740833870463782065003560026512581831610066923263911842594995948496471947149481191579823557005202194354054023792524701930949212176715149256771352161623243411776891426340369290531168564795502157028038283146530507270855299622437055333591125389887502699813776339869049909319964204453402370207986084289268317702246193425247389221421027473364189245801925286593706894377267407389296386009803806473075249148842024624197375609868605810496245027276149648739139827562445042454955474390237200,42433609023331178390880464355757591827536150176301749859747501607123788138452041530683649445327659843842278550223840311701647261797556024409674219477519259461437734209497348473244886694734640376704099088229097488,[⟨4,-1,0,13⟩,⟨4,-1,1,12⟩,⟨4,-1,2,5⟩,⟨4,-1,3,11⟩,⟨4,-1,4,6⟩,⟨4,-1,5,11⟩,⟨4,-1,6,7⟩,⟨4,-1,7,10⟩,⟨4,-1,8,8⟩,⟨4,-1,9,9⟩,⟨4,-1,10,8⟩,⟨5,-1,0,14⟩,⟨5,-1,1,13⟩,⟨5,-1,2,6⟩,⟨5,-1,3,12⟩,⟨5,-1,4,7⟩,⟨5,-1,5,12⟩,⟨5,-1,6,8⟩,⟨5,-1,7,11⟩,⟨5,-1,8,9⟩,⟨5,-1,9,10⟩,⟨5,-1,10,9⟩]⟩,
⟨2,4,-2,2,0,[(0,-2,3),(2,4,3)],0,-2,3,4,2,4,3,4,22,2,1,11,77285456844116562889607916849371078747389555547436465766093242447727314350011387586762006582243724365394893551452736551007489094566884913947892142885032289406882446529532036292874477295556945575735267794072209536748088182501085186334457795262311864670749919737668238605915700900682700797317553753375291159458589056174438586142446634518325573870330260242761610826853692393649302890089563386336906846196798603777843746790986378322443071106795141961473671452669148530730418523908484123712654095179514657171896562256726143277497370205997150261748837545003501115966924641987957664050977818215799078783246306283039480745096600519676025313087991459339353138577835297429068577146387932558081202830829048855465885400421511829304951264019497807995587184777518443603304505540621134202976335384175532865599378931657026610342513767180657265527872546193003433220185855921403139115273157377502432164750567389824526723360117909363386293667940132909457285007505975386541189088109459996481914298298918887764979880629627878252092225644566580369657823181016258511904676403149922461282141109265216997932081627617821277373293745275713381903906086605052281555312888235165919726660337562751180159583563679034982565460614882036437634175343049003439209402739282813393043964575022477526369540988143353921743345250061508096606733205527603551272560707803370224705770414837572717532547095581171696022024195903275651878693484491852291177883801962115504156726028681772057497026959423965116741101789101779491691276930605182439379955682203139220872048267507537251325156607775618439466821423445275684995657358443642994479997684520620338581721784165433514162901992057978613897822026522546656074552879388718160598479650292344982335346610449851629991574560238440715322102050558685769348244956915164670963963461081001620828829510116939852411461946209151895101466403764496611720235001984682596384094442846270356336793005285937129714310599642472907789067358147094745045079155728706737260885238438650863865007273407140810718418235928255244407668634890241574905822832804869363666745766429545246732234359593166692037081945057924555272951021122260955994673397522596445318856443535644805746326183282868148659525933985851740867345363021392720509132101174798225117780927554919822775790173517142692076270287711353988954381466339161116165462667155646759536482475016036685508388725649122935518635246166077146757672734566763638209604189478372071898773026514248898602598911649318257247588644864563010927614747703145877212408134693472080271356061982359065786147111077046653763944332607475594892063028633375778248122558407244375246894213220544481500467249820687181158341232925391386044368856930366346786933309034355686038772215864814724499140116485848955290682756058641543137857705498511103160010229326062922989197464552715354714136007973682091844648439663527415081067294221686622250165300322156803871050114406938474684976974513241179957372847705577974590624568624333968325607747255438524648401487503455080871480045828684399640521815620987866317611086260300542567743732142644765687153788738579901348584489151899343678936754929455877608325675775353042012320090429364507393959333201414905785797543552118660230636740214559463692522071652025255644437935217220488807776034594547491941190544227267792279814866732197443120467943159046877974592885844838080440551261828930953171018034388211220313072282199353845771593696529586681375508049974907985540334176194552086699973582864864948597978464025332943036433,25836260662796290886320732372590133394004386344914846285333254242604451900167936037417508029135094830519364197476273600543936223298247112694007181440608088117335032066606262155404397925507857785880343112410113913708573003597702945741066358650603702407035847965161262027335478670006739016181877940041575222716138109734622915006888701240635594527141085331517063260856603425519685416634048849486934139764266117716203454197979333466768241507301805678075553390045854123288716071444825611232426147079675469242924024958474900916291711369311136611160900907696012954176893077970895402934721204506479979786303349167584654976376854485573819322901170011731024824532226788090721524071261214648770942325842761729027651803386594918469638858730609016778467895952596307780401054619796899523152220373951674480739596172198856655588765936507339330886560416358231793681,[⟨6,-2,0,24⟩,⟨6,-2,1,23⟩,⟨6,-2,2,16⟩,⟨6,-2,3,22⟩,⟨6,-2,4,17⟩,⟨6,-2,5,22⟩,⟨6,-2,6,18⟩,⟨6,-2,7,21⟩,⟨6,-2,8,19⟩,⟨6,-2,9,20⟩,⟨6,-2,10,19⟩,⟨7,-2,0,25⟩,⟨7,-2,1,24⟩,⟨7,-2,2,17⟩,⟨7,-2,3,23⟩,⟨7,-2,4,18⟩,⟨7,-2,5,23⟩,⟨7,-2,6,19⟩,⟨7,-2,7,22⟩,⟨7,-2,8,20⟩,⟨7,-2,9,21⟩,⟨7,-2,10,20⟩,⟨8,-3,0,35⟩,⟨8,-3,1,34⟩,⟨8,-3,2,27⟩,⟨8,-3,3,33⟩,⟨8,-3,4,28⟩,⟨8,-3,5,33⟩,⟨8,-3,6,29⟩,⟨8,-3,7,32⟩,⟨8,-3,8,30⟩,⟨8,-3,9,31⟩,⟨8,-3,10,30⟩,⟨9,-3,0,36⟩,⟨9,-3,1,35⟩,⟨9,-3,2,28⟩,⟨9,-3,3,34⟩,⟨9,-3,4,29⟩,⟨9,-3,5,34⟩,⟨9,-3,6,30⟩,⟨9,-3,7,33⟩,⟨9,-3,8,31⟩,⟨9,-3,9,32⟩,⟨9,-3,10,31⟩]⟩,
⟨0,0,0,0,0,[(2,-4,1),(0,2,1),(-2,4,-2),(0,-2,-2)],0,0,0,0,0,0,0,0,0,0,0,0,7175616531384153129343641201450025540575956347033867117061299275104285494226199961134504248393900728887200848006456910313284912150703228744132479968640942677428421922990096728266668794772839547587799247150660493318,36368742629023260435255509346229920262706974811381766,[⟨3,1,0,12⟩,⟨3,1,1,13⟩,⟨3,1,2,21⟩,⟨3,1,3,14⟩,⟨3,1,4,20⟩,⟨3,1,5,15⟩,⟨3,1,6,19⟩,⟨3,1,7,16⟩,⟨3,1,8,18⟩,⟨3,1,9,16⟩,⟨3,1,10,17⟩]⟩,
⟨1,2,0,0,0,[(2,-4,3),(0,2,1),(0,-2,-2)],2,-4,3,4,0,0,0,0,2,0,0,0,36745575884019965325796562893579381367878649920256850150004810979656198290279944142376451592954837134160541045443545785260472082352477395246771827349532917613654382770728048463754979985268000801340837159457337774497990830490907298411255935411794929117553267718514278988219830530060610178196143383028922387471550530166777423587396965686269915493536513628937472149625751430505956682281787332453096810399672888093107956305456454050347786106307749370282644123066283961541087773494836551368451731312330409896657353709624178171626811084760675981034251553721452677749261852590672621366462189811312013435517453011310549496238302882663408181895260134108097673595041481820164900766587553326791556510390056499443878697956474544379374311398600493866864296055554970902277646823925076321132181483269943765655926805167749050442908981852168733666355901204403187057365466652692,42519652598275126329310277097441547256207018563787457929473189077641863669741398102513928386532151357176246003619977320857019575321674673623235672036024341131443826961410162375755803037762300746281623385858727956,[⟨4,1,0,13⟩,⟨4,1,1,14⟩,⟨4,1,2,21⟩,⟨4,1,3,15⟩,⟨4,1,4,20⟩,⟨4,1,5,16⟩,⟨4,1,6,20⟩,⟨4,1,7,17⟩,⟨4,1,8,19⟩,⟨4,1,9,17⟩,⟨4,1,10,18⟩,⟨5,1,0,14⟩,⟨5,1,1,15⟩,⟨5,1,2,22⟩,⟨5,1,3,16⟩,⟨5,1,4,21⟩,⟨5,1,5,17⟩,⟨5,1,6,21⟩,⟨5,1,7,18⟩,⟨5,1,8,20⟩,⟨5,1,9,18⟩,⟨5,1,10,19⟩]⟩,
⟨1,4,2,0,0,[(0,2,3),(2,-4,1),(-2,4,-2)],0,2,3,4,0,0,0,0,22,0,0,0,112822924345395467636765022483820148375847372246832923856734312427942924298639084269932887371175030858196238630383497496114132231926040256472473658661387425147704488493722994442261387076133458949891748382576287015278782903417189814757167770511811798648194952143828132169302548908185120846126872608376880282159040393407758108238693800220796908086298664775585599559075949834114226664205407783453708437760990616839144344812383538327446900876732571986978282459927719575943260746647770646705008549323248008165424575331453380159844454232440707825959547894834217346534724576153450947811977141553929326132658768961263291045458723812242726503848439654265606389195579169970336782028398746845356508492316852671821222409303798909498586651741640719573265284488180929225818502369008353979784729427214375192594124131919045634734377683353515825969482783526489043019192009285639,32411458889012347147862624906201402408602331442532672230255177434529019838627594885914997758572729041819151717608382262793756668291521400954451365623053906289258875335468133603404890288226458045390010977949802503,[⟨5,2,0,23⟩,⟨5,2,1,24⟩,⟨5,2,2,32⟩,⟨5,2,3,25⟩,⟨5,2,4,31⟩,⟨5,2,5,26⟩,⟨5,2,6,30⟩,⟨5,2,7,27⟩,⟨5,2,8,29⟩,⟨5,2,9,27⟩,⟨5,2,10,28⟩,⟨7,3,0,34⟩,⟨7,3,1,35⟩,⟨7,3,2,43⟩,⟨7,3,3,36⟩,⟨7,3,4,42⟩,⟨7,3,5,37⟩,⟨7,3,6,41⟩,⟨7,3,7,38⟩,⟨7,3,8,40⟩,⟨7,3,9,38⟩,⟨7,3,10,39⟩]⟩,
⟨2,2,0,4,2,[(2,-4,3),(0,2,3)],2,-4,3,4,0,2,3,4,2,22,11,1,77581853610536952372348256963578548330027829971082740376012036639373990286904387687551092836361403922504293314225606099480547638993930030698917839538156301718337705874099040049268759401189975032188743078170159336115359060042279065312868999743727108857662804166246855150050895321169929270432955295355803124145295940664537502589299084230329283741486825777284564162737935451158508372157529519156774018153893064464213748015523470191253925793906894397453898672790091591697468794462315615093755851620757799389522416837600521935558064481087309262627142546401578924844166360855377990670640161350522934279544593249726949372139836510412103471760100172027547515396346580940213070749384088070979893516958324017694746873091665844800425144495658243400067011064270459738820863683948800262553770830902657104234198638176316168631111516757638820934790117651752644632268820568247964610848407178957603015628624719212392576274013726629496580137629562559298226606754985008929631453597489545714729751206474462576489903955834621009833698451458561615052667205344993309013351791716659475977054422958642174564041033769057525270383046664790495234999935959460318151192098344554435912444485804067777315366563838662946243665792228025631482057832584303890536849918733829618002432982438687151825703259875116188022819200462860444366803143014371508624529693284979521444874672735644457951439322475628658192427791537810936126275087917311128039328228795058171205071973585615916877308822829876128817590818985764615636759882936402284393435588115314241709851453008030939786999576500556024547874646550076919131484650561115265995742462728546866334736885932634847252297318148522175031751344072851717940848457812632023686329875737271963518126942197015991246361358240280269968968771236972016991257391751869037950617479908307231998320722932269133232510235578317164943876622371945127912919082082692146940463454745681389548925253738207596444054586434704056995442706403515227350501299631571659657715917242877810090426799005523669503972720607610873417851115336393795764122632521064708192949187305243909270445173375614695166177993645896690308856491196144827654186382781532056378234778267050906948756798627349446350940489839722002857189431426359302560449939883021453253385696045412701199339685278258919309423718351689880074058782794010618550274945815141050756061564190096812557061927117560978155735123048711317327059643730654477570329701915328520403152774996813127843671405237005540872832256922511288217545048104290463216531750424628213625091290320293596113592630183730089345200759037026514117047466571130478592100141811479376652415082403415812439414151552759264768375336881709816232579788561174221924128470391937157668592497289899655572198545986051692313778243114472020646106876009589423444169299051307946471297021488299069116914029876714568503879809463506204164548697131046679518053769007581985195762578976389128462301663069037107386442531357819871059277442034536036749428259332318598216544158357377564015794805203598695833604855265649799581610423533250897191173662912070655128883159441911038702688166871946883726424420835534924777040145221565714912254991791608496585274975715186826517775350851872148407988969010757291771485410379718938306846685822612633729394534331424374127179714810894702845648986463191114349911995960897649214528667099720963671061749328242247175462103490962784315088780112713434001387626375289932930883146442509123472880824181514207730895128673107516230713824371132486049814,25888320571086513655162124034669080426663670951792790177303099954420297562289686253015709553176607178350550578056360524373544671915829628613748012575841456406943382870384733711451824596945069294652372572599908575256364786501618354950149434403658489503391526762823208898758293971938537485511462094103388638718201262063521861810603837502612912114888079430099792413244084710654384002176955419517862161329443193923941909758694014651983027252042892386423407437729405648649854616883503356075134415546591142882190980066906912644966720446217852512607921838768845659733752662573086816431122032126311488072073232465009069307889429888443630759939407239078416426530849309646104000310325690241149968473939992533483793205932759994866601138804237368343043666510141901253557953691021215465927178728784596569360510004130857533095501773239798745900253226028963946518,[⟨6,2,0,24⟩,⟨6,2,1,25⟩,⟨6,2,2,32⟩,⟨6,2,3,26⟩,⟨6,2,4,31⟩,⟨6,2,5,27⟩,⟨6,2,6,31⟩,⟨6,2,7,28⟩,⟨6,2,8,30⟩,⟨6,2,9,28⟩,⟨6,2,10,29⟩,⟨7,2,0,25⟩,⟨7,2,1,26⟩,⟨7,2,2,33⟩,⟨7,2,3,27⟩,⟨7,2,4,32⟩,⟨7,2,5,28⟩,⟨7,2,6,32⟩,⟨7,2,7,29⟩,⟨7,2,8,31⟩,⟨7,2,9,29⟩,⟨7,2,10,30⟩,⟨8,3,0,35⟩,⟨8,3,1,36⟩,⟨8,3,2,43⟩,⟨8,3,3,37⟩,⟨8,3,4,42⟩,⟨8,3,5,38⟩,⟨8,3,6,42⟩,⟨8,3,7,39⟩,⟨8,3,8,41⟩,⟨8,3,9,39⟩,⟨8,3,10,40⟩,⟨9,3,0,36⟩,⟨9,3,1,37⟩,⟨9,3,2,44⟩,⟨9,3,3,38⟩,⟨9,3,4,43⟩,⟨9,3,5,39⟩,⟨9,3,6,43⟩,⟨9,3,7,40⟩,⟨9,3,8,42⟩,⟨9,3,9,40⟩,⟨9,3,10,41⟩]⟩,
⟨1,4,2,0,0,[(2,4,3),(-2,4,1),(2,-4,-2)],2,4,3,16,0,0,0,0,22,0,0,0,35236959913714222615150433328350504452754916814210241340037144581675576209784047529771704580211703175081808694764106358833069941951510914077124234384065893537475112551450687190250729958760686666135855663670647641844370943791518473525702475697448225667863458252987202286007170459305263839253181033640123998213071148915406300876845675912764771541776728911117308276390496407462565988929437956491093480836545961410715615588941967333875326222830309395950646302343580745006739787051481602284741508895445354227009376495637892022987059311556485491720384497127667805570079701109378700557055891823093427842734236839829650076927538042839178706753654587367598973372293741708938842627783961154072152199467754017608666218906738353157946679917749722146696953090850642529760546675321434599129142069958011752042175296309656027240572920376618539479509562826202418471987474810970,32414027355205285339895486096535507116145630608817772415471575336609019659575378927115350283154465057657467169116362932758341275885662985078782736595888089030493793389261374701684177228450366465532906275083796548,[⟨1,1,0,11⟩,⟨1,1,1,12⟩,⟨1,1,2,21⟩,⟨1,1,3,13⟩,⟨1,1,4,20⟩,⟨1,1,5,14⟩,⟨1,1,6,19⟩,⟨1,1,7,15⟩,⟨1,1,8,18⟩,⟨1,1,9,16⟩,⟨1,1,10,17⟩,⟨3,2,0,22⟩,⟨3,2,1,23⟩,⟨3,2,2,32⟩,⟨3,2,3,24⟩,⟨3,2,4,31⟩,⟨3,2,5,25⟩,⟨3,2,6,30⟩,⟨3,2,7,26⟩,⟨3,2,8,29⟩,⟨3,2,9,27⟩,⟨3,2,10,28⟩]⟩,
⟨1,-4,2,0,0,[(-2,4,3),(2,4,1),(-2,-4,-2)],-2,4,3,16,0,0,0,0,22,0,0,0,264869862985814844880180320396905814551066421246579978293314996304211733931106742787672498925860456744777673810695741704473395630555268089147757865347292778746308239034133099689880535479875235575296976539132135968331648825206778703704799071483226692486139071434494190105228263070058165411353957320181040796627054462543068043058277337247374957060955431150640446571079205248915245643155758979655530287589022491237053764623183495858121869004550402189162714262361276116191869162280645373096632585563611424740494040773748680240023862533532960786918515401883847675899370480675879378697516633008799123802816997387062264476855557225310925136198205118413519683114222736891607395118064585149044860579731100895100014169935992386457723754950027739235593313960632410528588755601961297477706250184168122861069631762574473353289995799087127775928058984537086615783178463158633,32415311586294060711550889126035136081786595547265368141631836718477776294311572244503109187746141811274380161039943871687008029887193484708975913060375432954573461209673464623365736575999004993613170555511128155,[⟨-3,2,0,22⟩,⟨-3,2,1,23⟩,⟨-3,2,2,32⟩,⟨-3,2,3,24⟩,⟨-3,2,4,31⟩,⟨-3,2,5,25⟩,⟨-3,2,6,30⟩,⟨-3,2,7,26⟩,⟨-3,2,8,29⟩,⟨-3,2,9,27⟩,⟨-3,2,10,28⟩,⟨-1,1,0,11⟩,⟨-1,1,1,12⟩,⟨-1,1,2,21⟩,⟨-1,1,3,13⟩,⟨-1,1,4,20⟩,⟨-1,1,5,14⟩,⟨-1,1,6,19⟩,⟨-1,1,7,15⟩,⟨-1,1,8,18⟩,⟨-1,1,9,16⟩,⟨-1,1,10,17⟩]⟩,
⟨2,4,2,-4,2,[(2,4,3),(-2,4,3)],2,4,3,16,-2,4,3,16,22,22,1,1,40723635011628318309223902096868589036957780442295373957314270302927761421921792025239496298695926869850144057973745636201939333280054271043095489241375564191129159230197796398320350815399885141852125761829393418019293191189249852069905265078489761570390633895050836750419724644540086027179449602956567167838627765756124669719301863433357299404509234049010791036240342234256236361569663676928642153270793753399766857611465509644220702277325947271543575704389774140801769735719921426944247683137968346912861941911152123258793357122292316309091789486923014506537472125406095450330710119473024458035919886167286850810078731522387535398884492317464567098671117928265964189625922734069623876522546293240770987033530749941150361067805245733032120939499270280289287892957807356881833877255437649944897599317605709896733669833562142891028914194745464107596464467107491995717207393884653287946051247937989365622463519330153468959008563457229001773165787786481670905401898384160826409159963927948856443980627655649298072208461041885668203430073962658567964264681235696080456177187282176553735780338969233354330747878263346718938153723139636308873384307426390509666584756732185448844551066015227796840210003811534525815249843616641824740483101469495327072925446568855475387135462460172649414762006719398390426841262396733170174089995129805347826711099281477905737895702389523863734178266606628297763804782152032373154726613916667836975636163760494565992695812769894883456015317642866801742527644298004887363534905326363473592273207482704824701286434944654054547046484904015656065805436578712557687256401850590683029623951962545541423098496773655364037145121538349800351772867514737094745164943032176624558213707895736449969457072919205909663598556814887459460812211383280552535447742431432827824389531847406885029206500078873814902250986125561677181668804618297401064880754607519273398006318918065303149595265917502836124270078095848298872112507571977301326744122338517799898727710086272247026223963566910851787378271621623943239975719533880351607061655816608560351691935734897054221740344739567763216022217932082138546742461522593514388131538857446484545757503792811602900332735645573796920364468395848881108178699813020550164970350458586452692449364770009908437269176628097880659888133734744002213219648508133512566029351214135848045135146445115982330006570063577798011169942623692650253123644619936203361467343275902458164140465679529590271919927003558403370371101802101139039569189683184915275039644793333537954815894747024468498084152062377883050335174373118245543522839901155244623436901151650237769639246093704691104837935493798460839349482157092628389017658913212179949903946772554944985122091222860259109873597109500464584830934136250870104759937269694582859415720790834772350421953189638941550350503997286210231470902933182628496028552296704725701663717218038379031166367319711291753356975851351784502182668432814536435811514269935009470628004167246007248296924272770029626381057919992255295500102236722673927164146937790082991367016613969092018763731005431677569882967009722266115070118905489161524869015032814210381875399872921076270754032323055708104862365959122173587312260181095466998651414199283320979521009504177900491834681082502885096221499930851699074247274873470861531534038037229777108904724689644926627340435566442108352943545666877087960340724310644031082789657331959993052658165096490257772588124506637377746206785091517776940614476526467762386524466808584920364270692040907086601219305481871536259379286063641642370917689443927970741183908735232576559001834339904539194034221675240801607161226647211448921027734384236226484321180607156397264750831548430683551303010268854404354418463144108440494842561442683245474719488817507460149344199562104249859161270411585458352686249254564278183460933141965890380109308310893502906173341270512512626653270333299898942988090508831880740237057703711868193728104725041270379041522639076432603662453948817683154870737640715491293437196132118994428474706653608343879641662725382966471041800632782104112483444468545380070064400461889903220319355996381785503512742417874931807452823806988837803016327555218314889703113813653198923400765173814399607292789041138356897764726065848476426503174633365514909786481441293495896167934613163587941007340581926112562443128050115622502861550868122526219842159171155176640062570427548026791271474184985790784298139608329698839284711502591074596806227314273191292065364408736505400334972886765839071788465350128160371432554083678837072323524421593837628473124579758435065047553516527209728197699601149073370518487321282495159740898263134931574767088100264888233156866548257744742593728085223636325874431061812271020869116681399260057977847340399394895376695870472391639118552307431728564684130625823008374949076541652250134890237236354552887271668136331776827436530231679496152373669211010001124295121151607139042963578291672489169857092391034233460281678360941391736157522810514792272364448015587631574085364299410130020331547613171577610372326031644497812849300726518011767315578680538646102065399198586133484827308637723453011772400400872520886282671963534259885191425152597719405628258937973891877150633894607919801033884953559280765199677247697962055235095757818362538005599913592487992748512087063966462340956457534513338165998115596669572627302440791823661228739040021322430220587336546136992508824520302413054914652334916262668554291277899562122974120158365765218240462495318876161121225684018631612974773783758075416561091204770430782223087228771934899186263830366662464121418556012832052046187904111698663895798068838158707468823361151077503289544208813671225704274850702224900415146839862312635736260983483608603692926074691884413771238332257072966600522899302648770307822707704442009546137547897512380738360512914086142646729065757550587549748805777238716605030353362964915823120845271740759887712008388520706422100774764388665010162462009414290689463910561514747629660871895664918069292844263123507613581106065425819080462403758423317591947559634832762680577288998627546559665617718898927807992090713396747480364590713754926985868934148165191683418042790575488168931109305439741707936935137146512273021874637335939250919972460100525050360650274427580853286439600777433626358154252301344712483838413250338352231422625186963191011347774147682884529180687203899270044413982755828723117815548724590571708506921447372301167706378926231310472052633864710845337257250198283250672629729717983782717955847565544918974009806456344856269919800035314901725522321703502025457929726507123655953269556537621165157029057821194488662897629255024736797490624258992967462868125255999033873858509606820059638215723368100065667239193430621774274407437969930812885603364436183087637398958729955318143254435556443652307191327909847022578797194810435821191266885803087260050615749785245188375949333502900419628505340414719497856591625551043131307659796375197427468776166971358170601278282892737497853412777480426245039369224185215555005141254519942281317376599882897030319933004095430181438547493014837851398420377204378302058038972187136816420399473924189667769674911244156856993083082448572945590726389774171642086067409210837677249937369863206417029532089495412723334295734848881736664593041628105991325358257784970936106758210266593260238456389341532109778917287521417150754263960807028874595538269555169444685108226952376823879460743665461618271344933797808010408508184011769008008568634573962377139671556339719690535724810245925925915828795719381901717287095647848246189394036058341541746957685294993910764598573050505860925807468323377556193871399831615235642322273827726183118054951853574648528984432015051978054666668235723744888137766727395202478689012335025325039155238130690578370246361486241951945412831587875625249548736915067323291255253730343790697953655286316545129740282887186634879943714551176486980457070375053112858224182279490192565497885815600659769005345044900579169026509590992547560914831666636044767131590871159947571887100434371584033994505561858755862559164685604468501525226604153285332401632728561211888957540104351377464258030416020313635884778287087600740756101201993036315685152140957091467786689387650616758820628026595170637424675822175741507140170270085343064278332507261183687427773906472379978717739854334537605754049042844298823911884056585469912636319964530543589598040548309901770584082839232125793040868385465144498803000850320100176018349310998731561299640197253282896450254963462941172680707772470336219230469886732281026089508465829919963951624490284264923419890820862087104437716355301457614823559756351734018395609810369403913091131035378635678541503434801080497745288161219480883598432617750434138435649318741138709553370648110885099272208257780680692641640181008539642674219316842450499344041002134476064596755914611097810245592293941561782577400114897070185196666024269243528907912656486322326801199071421238248162171811710995606847722396626344351067511153605402925622572853740937340516173822524019473633575892807090986057419195000090950672051365339525639225171281156295095952673608296668437117275198785596776132007526088289138410444801505668112039667031032066667671688810507653321910710450613691478893249339892092916279351001035044959911814117226511826144278713301494405612537259388728686880399605144009693843154518930257423763415954605295719048423800036328454229088390779527364946772100731819426707311798642938912802955104450101411380092136407850973315901459354843489409352890700505213261434426729167074210901164777698965388706935097926750869836537882716661325951474631615983412359299504415199078904788017917521029265094398145607181123637844050122765020043615461609170808066952205039984047937532734800846833989236578424771204524255746186784910529478456226824130105033258215261968467076506806674379136393887383140584963244575489675457346795854663366208929134564724428287355060704252716715956328755009808690546895778661270600929807522578578303740549447891143049145564791628243288454246124861298346492048498736385700249017625336575570778581094141553521970565930956483429236772129623025746694383392815411335993410157686879210421654423565411859596971716301981280059054123802127790108139891596027553033368188986434561022173792480171458649372841455725772073966139010199274478799531527614189776726327834477331843287636554158145462602912179319600389430810884914993053957991703293327247971597517915697216421355338534006230102284046378351572002406390173831148820849938284620041603849056886693583701575520799058644935594580034827300348523435687667850583068101945104445084128879244382188439402219358407175484525590639045606395067348667456090805714533185325241670710845949469118545246799591450729318766057540647094247727874548458775839781415791306171149125689583010797064635614320052701304771096501220074298120097342710151504524766895497979241319744424570167980199675467471797030455156613083572477314387198946774984464210346074045202967843447266928717045488806799809936247630593677850113206035874436224385514199198354211575735907460492690644534112323742401113612619459340183251286909931015645096304610111397460091271433946551781916053925525940029884345573753574298546029201590284872888294720547673728622445910585872180559311828339436016151347453926176562043787824076289735366237584597306787751537918748616786430013062956642733188318700295332188397839099565286779094213688410724883020218818592055604801382545184057876712454561184020490624693834655174262029201502744106207883127110356579192680552015974106375512706281834688648971959718517261403125253413466430599861395375997116793681845040079244434371221220176818930013067369174450098623464684645994351488167418609341940055487788417175364659526115898167676795271594255843398262334635191166637802566715603950268057997320889177123798485496530828851881424327533881106479742742377304406571742259408126620793884710954748618951229841619668795297452999894157908823996121537074073088808668486891497340773640382077761688882048376127500760828143658320155120750026886988690496527261440107129667579777208706054779413718747004409830712224812257461238834861622675356293728943898312259123632206651169413427376648872202114877890777411521584843583283358863624791585862728123462161022626198314073844076066426765558669381310693170515632329857064595961068776648947980899349832558914374144315953705650941463896610131759476115391360782339014719170440498054851320977689482054064868300939044182104351656207174057342902644882917355637564467297644934817369606080735740249999848116993137935100323405643750086961505582704279041547362309219339578827402308183356313921036848980648626790878578298527004601475715293562674182333266100746627612883273752494206611362845878343151175635946379287562733755026126539115651490353228321117110470346525928413391588566528350656952888700880743294643308410544224909528762005438123415130603745092031879659024602945548975768169989501790484402906192397510607853774080362362266640710206908481838391802076959232087269749179835941315964420299826056901726836469873569710937875664807000672505982144632413320706549395649380335716822079030852030221043123806599367436385718538926322062581711851526552589927910566829246797515204946696825051064677946231406411283691585309739875491401013073282989526895271758444378254680081437885579691758893218530150393243814809396725769553158020862780945834781272571129452435289354010316027772823376047679999971253221888193063777095559863435653483041568966802391960361209111006264425734424444706757950465108787460250105762016585491118954542936968728945636478342762792421491513495633279927408589133177740551214790908623340054468881057925121867103323385336258222988913282359242372791793799072185373291566391928603267410785935697171880752230163871193619071778317142965431767090857933982615642,2917246755449416714423310841839662467903504361584929920693726007480483267233375869961156072188124441664397275310239884056796785095554303260551649253654835704788521493419746309711681063555327728509664609128127669731302924185235502126235168180768002556435670072410212457519195719623218502033799901740281480384636413485708432316089673964439842820670173274161454855703597202606673778687890040273746406700950032784716842516819490255842204557916557602810014525625414519089286253548940462699909071405894420898026215066674605510634457898814564898159408627721271883918406173047937906739669359492786636296864986760137985110680259066177786654073817451874522732472673669188171417183300603424048310992825961385082841895050787847313893416765033417846015168585064207478280511336022035005262136837845496901550077246053189367375486075776403916527049793558207907857271791290128734070800289675421918393559030568496696682406803962798510197121992528345472645709710834723770720830819373621574181662190284952267730337436913861077672938778167753915836908230162043392704044818292803964471446362624967837792443007816751001719642289470225442665369573591364891955306642954305092494910024141086841210165284118123543116930358468186216378087262127507998567274145249785142166169171443980786832445052210552587279224491344946159342253178314452329455043264171837473821663148641263436131795910912955009698510557784741900411586382923005275806019866155548198052462244368385852578321980768122319923282888632306600286386277327590285683378740512674367067285368032693707392135055039628754814433795497398643143094892586585628552095326826682903809438455429090206635469777313232102756705630600528776598774156769155691357844255740993895798179288997019817226597369703732675694723701851553663959121847993456737915793190607747603477823603160907565991870157933079390248984341226629819957817058859536511895020372100949649331315467295200097290597767671602794720549029540676479224336576042242327580149280908234757573252728881708209772729574033728307345240696071938811528635568703457923433101668725949078103839127149402330282027594669540083445290247337945079167539480248352538377970525833104849588482284632828268621441065767248935528721658128013057150511602713149666733887702153436124162403110308376045997487499622621351869181406081823350971018314115617922498255568231627811000193037399657633190438823989290937319071265221295105667040320311792825184128523790589925312161626597905603335225239693013585221302687657426385022465633551655609301604443632349489211513088260255879349500857905105604033424082718340310560556886022321344493722426706089521251590785898832219996736768336542412438929645570925054277389830051539046611195755151427999365619134163435177227751115022458105730605133481888585538431044297332998460528410021292374714486615038209035298521637358077910236400610020587648893082126160308923578847476071982933939067914388044325642391550090293708532381830306769934336899108442833003433243048895668787905442739884856609853507812738953140808140787108371314228353768518361867390253222419033442540182595177688488744754426384638861690421096295685106402167495697128323467712346473738877485048129244294934734972607402164796932083397571901759946739245636137699114726465532516748481762906286545117872040486030105527593753162709488870970176505436987681804595783175033522768284345747879712613546728782885756675732980461584992228254443462360966262046809,[⟨-3,3,0,33⟩,⟨-3,3,1,34⟩,⟨-3,3,2,43⟩,⟨-3,3,3,35⟩,⟨-3,3,4,42⟩,⟨-3,3,5,36⟩,⟨-3,3,6,41⟩,⟨-3,3,7,37⟩,⟨-3,3,8,40⟩,⟨-3,3,9,38⟩,⟨-3,3,10,39⟩,⟨-2,2,0,22⟩,⟨-2,2,1,23⟩,⟨-2,2,2,32⟩,⟨-2,2,3,24⟩,⟨-2,2,4,31⟩,⟨-2,2,5,25⟩,⟨-2,2,6,30⟩,⟨-2,2,7,26⟩,⟨-2,2,8,29⟩,⟨-2,2,9,27⟩,⟨-2,2,10,28⟩,⟨-2,3,0,33⟩,⟨-2,3,1,34⟩,⟨-2,3,2,43⟩,⟨-2,3,3,35⟩,⟨-2,3,4,42⟩,⟨-2,3,5,36⟩,⟨-2,3,6,41⟩,⟨-2,3,7,37⟩,⟨-2,3,8,40⟩,⟨-2,3,9,38⟩,⟨-2,3,10,39⟩,⟨-1,2,0,22⟩,⟨-1,2,1,23⟩,⟨-1,2,2,32⟩,⟨-1,2,3,24⟩,⟨-1,2,4,31⟩,⟨-1,2,5,25⟩,⟨-1,2,6,30⟩,⟨-1,2,7,26⟩,⟨-1,2,8,29⟩,⟨-1,2,9,27⟩,⟨-1,2,10,28⟩,⟨-1,3,0,33⟩,⟨-1,3,1,34⟩,⟨-1,3,2,43⟩,⟨-1,3,3,35⟩,⟨-1,3,4,42⟩,⟨-1,3,5,36⟩,⟨-1,3,6,41⟩,⟨-1,3,7,37⟩,⟨-1,3,8,40⟩,⟨-1,3,9,38⟩,⟨-1,3,10,39⟩,⟨-1,4,0,44⟩,⟨-1,4,1,45⟩,⟨-1,4,2,54⟩,⟨-1,4,3,46⟩,⟨-1,4,4,53⟩,⟨-1,4,5,47⟩,⟨-1,4,6,52⟩,⟨-1,4,7,48⟩,⟨-1,4,8,51⟩,⟨-1,4,9,49⟩,⟨-1,4,10,50⟩,⟨0,1,0,11⟩,⟨0,1,1,12⟩,⟨0,1,2,21⟩,⟨0,1,3,13⟩,⟨0,1,4,20⟩,⟨0,1,5,14⟩,⟨0,1,6,19⟩,⟨0,1,7,15⟩,⟨0,1,8,18⟩,⟨0,1,9,16⟩,⟨0,1,10,17⟩,⟨0,2,0,22⟩,⟨0,2,1,23⟩,⟨0,2,2,32⟩,⟨0,2,3,24⟩,⟨0,2,4,31⟩,⟨0,2,5,25⟩,⟨0,2,6,30⟩,⟨0,2,7,26⟩,⟨0,2,8,29⟩,⟨0,2,9,27⟩,⟨0,2,10,28⟩,⟨0,3,0,33⟩,⟨0,3,1,34⟩,⟨0,3,2,43⟩,⟨0,3,3,35⟩,⟨0,3,4,42⟩,⟨0,3,5,36⟩,⟨0,3,6,41⟩,⟨0,3,7,37⟩,⟨0,3,8,40⟩,⟨0,3,9,38⟩,⟨0,3,10,39⟩,⟨0,4,0,44⟩,⟨0,4,1,45⟩,⟨0,4,2,54⟩,⟨0,4,3,46⟩,⟨0,4,4,53⟩,⟨0,4,5,47⟩,⟨0,4,6,52⟩,⟨0,4,7,48⟩,⟨0,4,8,51⟩,⟨0,4,9,49⟩,⟨0,4,10,50⟩,⟨1,2,0,22⟩,⟨1,2,1,23⟩,⟨1,2,2,32⟩,⟨1,2,3,24⟩,⟨1,2,4,31⟩,⟨1,2,5,25⟩,⟨1,2,6,30⟩,⟨1,2,7,26⟩,⟨1,2,8,29⟩,⟨1,2,9,27⟩,⟨1,2,10,28⟩,⟨1,3,0,33⟩,⟨1,3,1,34⟩,⟨1,3,2,43⟩,⟨1,3,3,35⟩,⟨1,3,4,42⟩,⟨1,3,5,36⟩,⟨1,3,6,41⟩,⟨1,3,7,37⟩,⟨1,3,8,40⟩,⟨1,3,9,38⟩,⟨1,3,10,39⟩,⟨1,4,0,44⟩,⟨1,4,1,45⟩,⟨1,4,2,54⟩,⟨1,4,3,46⟩,⟨1,4,4,53⟩,⟨1,4,5,47⟩,⟨1,4,6,52⟩,⟨1,4,7,48⟩,⟨1,4,8,51⟩,⟨1,4,9,49⟩,⟨1,4,10,50⟩,⟨2,2,0,22⟩,⟨2,2,1,23⟩,⟨2,2,2,32⟩,⟨2,2,3,24⟩,⟨2,2,4,31⟩,⟨2,2,5,25⟩,⟨2,2,6,30⟩,⟨2,2,7,26⟩,⟨2,2,8,29⟩,⟨2,2,9,27⟩,⟨2,2,10,28⟩,⟨2,3,0,33⟩,⟨2,3,1,34⟩,⟨2,3,2,43⟩,⟨2,3,3,35⟩,⟨2,3,4,42⟩,⟨2,3,5,36⟩,⟨2,3,6,41⟩,⟨2,3,7,37⟩,⟨2,3,8,40⟩,⟨2,3,9,38⟩,⟨2,3,10,39⟩,⟨3,3,0,33⟩,⟨3,3,1,34⟩,⟨3,3,2,43⟩,⟨3,3,3,35⟩,⟨3,3,4,42⟩,⟨3,3,5,36⟩,⟨3,3,6,41⟩,⟨3,3,7,37⟩,⟨3,3,8,40⟩,⟨3,3,9,38⟩,⟨3,3,10,39⟩]⟩,
⟨0,0,0,0,0,[(0,2,1),(-2,-4,1),(0,-2,-2),(2,4,-2)],0,0,0,0,0,0,0,0,0,0,0,0,6902107445692823624727835338116217607809885828048262129022858462317870504212073663803017962898881450570231071401172509897708055359182127429781607026349384633648573529378512143429225934266525079310325239975270244733,36378608233393232417100811537669730662687771811594667,[⟨-3,1,0,12⟩,⟨-3,1,1,13⟩,⟨-3,1,2,21⟩,⟨-3,1,3,14⟩,⟨-3,1,4,20⟩,⟨-3,1,5,14⟩,⟨-3,1,6,19⟩,⟨-3,1,7,15⟩,⟨-3,1,8,18⟩,⟨-3,1,9,16⟩,⟨-3,1,10,17⟩]⟩,
⟨1,-4,2,0,0,[(0,2,3),(-2,-4,1),(2,4,-2)],0,2,3,4,0,0,0,0,22,0,0,0,73383392433959357271979681021991362897055904934377105834153779022421194950098724271275297393464101854914643064825435267457034123393586920625631941933531633424640601602750105712104053508540499669549360392635997062559986570832491351377909878609366041652140083908518556181703836623181107112781481814822781181017398800365875991192945995705468102757627316618251736370245452933822232935583116647932299218897840668994718744087101106320332673388303489021529308784219738264047208473672715277725646019969515799682600184489415145593374496678157420377445262153425351396251447870739396373341864015215678853677105340195065518037343507101726785097335209303632010060017479052179189368606524307709380020666207211862102428570195926494060742529338635603054433092940419125675009909111492508225790397817698681463170028223872151529916082878173813512950801092814031733583781651530110,32419164278892401474295486309852314693764286282016922708167740961302056844277011764081429101015247705844221155237234415419627926065323103917379668428421030263654398408676489050384221478462505016745193055014765342,[⟨-7,3,0,34⟩,⟨-7,3,1,35⟩,⟨-7,3,2,43⟩,⟨-7,3,3,36⟩,⟨-7,3,4,42⟩,⟨-7,3,5,36⟩,⟨-7,3,6,41⟩,⟨-7,3,7,37⟩,⟨-7,3,8,40⟩,⟨-7,3,9,38⟩,⟨-7,3,10,39⟩,⟨-5,2,0,23⟩,⟨-5,2,1,24⟩,⟨-5,2,2,32⟩,⟨-5,2,3,25⟩,⟨-5,2,4,31⟩,⟨-5,2,5,25⟩,⟨-5,2,6,30⟩,⟨-5,2,7,26⟩,⟨-5,2,8,29⟩,⟨-5,2,9,27⟩,⟨-5,2,10,28⟩]⟩,
⟨1,-2,0,0,0,[(-2,-4,3),(0,2,1),(0,-2,-2)],-2,-4,3,4,0,0,0,0,2,0,0,0,37607615863400827430583267530144063046481258952196240775481060080970975204715505561836080807017361436201451869065595864938915090305307716414551048471181710578784224183731635398513441967633486883781053957827784764061539337197836515130939394226806680096450633333159515392219479467503335298600746987729320674091847803065105183227279700330378986387145417025425161208468802500767821388921625260212070083555540536855495101820437009109621721678027012147138772428864593013300109967069795595115331821746245222015641968981535105237980532012923367477167725985409616012173137933934701720855718365428367262882404260557994239839182290336654670697503153485679831447818918739493615439443900266769279830559896125719889628150469699274036157019492128537368146334139989173867159349495699353356316831445993775641172684727166618821782101291013157159707796388611550358427925339939197,32420448511354822682801885299645972365096057728452865189699085853671706538153660891559379610005083788798230871168351093274690274795198106047650664016106278821296245524436848480751375432663001801946492093841752491,[⟨-5,1,0,14⟩,⟨-5,1,1,15⟩,⟨-5,1,2,22⟩,⟨-5,1,3,16⟩,⟨-5,1,4,21⟩,⟨-5,1,5,16⟩,⟨-5,1,6,20⟩,⟨-5,1,7,17⟩,⟨-5,1,8,19⟩,⟨-5,1,9,18⟩,⟨-5,1,10,19⟩,⟨-4,1,0,13⟩,⟨-4,1,1,14⟩,⟨-4,1,2,21⟩,⟨-4,1,3,15⟩,⟨-4,1,4,20⟩,⟨-4,1,5,15⟩,⟨-4,1,6,19⟩,⟨-4,1,7,16⟩,⟨-4,1,8,18⟩,⟨-4,1,9,17⟩,⟨-4,1,10,18⟩]⟩,
⟨2,-4,2,-2,0,[(0,2,3),(-2,-4,3)],0,2,3,4,-2,-4,3,4,22,2,1,11,78100547560898584343380085661910214670956342668120386044889937752832678573423481181117979626417964691559653584672438401154634416655263692951725035610513947010699811362499551497784367451378953937252024337729853298947531181961545686606987115493221557899375197907693876556364945275263534497209613197974853870196723708035527758397504479017246089696180671363832594214583773866932048718473631606463571297630684532641938690809599641491372310402867549891396533799741995976512134511327480675927221578093998455898689335228123658947114491731021480894784432905903331999790597152286292664827235991849955635366398881372777053472900048087692764653588152572377312685272114633553049791193389584075840651838245556771800277149729188737094882252116379781698532212574960544944867899117663407962033153526233429096712426813158668438863416410505637976611842765954059964023585328409239094061662421801014206032861735428054808919763925621374691060241091981559287513153294843927447400205962350406537756299101551334885705389278371762679824033301470151400522907522266343036766491611157067502970922267262898460109944964439389487690168535194379198253780749192932616709958900865096196595077802804444376870740650136702010549340308729101101509403805844395142929516643241082990597653922731762336678724652984873362428273598549475436205117868885930336607529468373026002921575748579444903014997162923758560211240047895574822819517962381908205455483707108837252460418023961431957318299512761287742964290131701374717675290699278852044588800604139867443826616928825975820600094215969248344043075479416198051722447421387288449643116787401405568241618895063214766966088200532732696091513562745932149820472369167969641737616532379927858524791093294444551822269439352617948624640790201305385703091981417973658874706406033415867505827614992524035267423886355728705565877590399262438311412477683296581708975573036940290281990066522182885708679779171232273358184201321152252182181625118605436375659623577725950633464051522663393586056401904487369752075652155308896760360029289414597162822308397162520809592909234786510401633302254268364210634193320657110662614659788259334090146530956763168921705075023933185494478983396703476735533439837040714066363495921097387888298558592507991208300013924038666961027565960609188184665782424125525547102109597344648857962689945738063569964839288923561916190202962491672899625730971695409914367909082215652409873295665244891201345217824270790258828878338039876336834609399102760996775196831976458577301444086483735028337110682566226590537060067055164961001344582795650983031091540449630738549677308513306670334608746174003314915362403678132939540791959736674117437928301079362439215520324526538922541196221956556343349167479236348287758493071758227110173455117179915803040545221454464183580104867682094396017911109979372546637035073125153731176393600459130574165659032032038764129543747175838531777748338063050075508844988217297086072916126058443374131309319280075641640751888609597505037440446126893972312974654635005751382157869066668932998173754519188737277054841517047871103758115818432941838124019107321276945949341462893435872092183950015383060799454889102590256623260274496136042109732574691930280150664155671988019558141161211777446269584070017559798633387521192564989279651612569530483501769488565228994152599676571228492872553011855501569740385667980579823409400785727866195931552589146258064465485661942410250836944203954802903716904143363752318,19866979707812953699245126951539105285240612360142820603403627825306957404318538812259924792771729645194036843418748724657178469484176116739708313440606263680204819217415087202438154811593444294317912474952614731506712149650776549573617014073325511498290903273233486683631127026171886332532276546832853569240208252546624322498529438416959106846439114517702244503249012048588015156506332454299284577006275891521802124567317247399640372244926676764102091885952634953697847508233831314147900051891738706891608120757090045833022251221991834632375232913573843420487186447709141322706192133185225757216752900057160885296901761247931961737530726477225622803139642834786769428868866325558880702089741403601002802688738199303536239381068793864948261954604150914087153600044840483564637754705652524471647959850824295138469938864881735858493553383725992919838,[⟨-9,3,0,36⟩,⟨-9,3,1,37⟩,⟨-9,3,2,44⟩,⟨-9,3,3,38⟩,⟨-9,3,4,43⟩,⟨-9,3,5,38⟩,⟨-9,3,6,42⟩,⟨-9,3,7,39⟩,⟨-9,3,8,41⟩,⟨-9,3,9,40⟩,⟨-9,3,10,41⟩,⟨-8,3,0,35⟩,⟨-8,3,1,36⟩,⟨-8,3,2,43⟩,⟨-8,3,3,37⟩,⟨-8,3,4,42⟩,⟨-8,3,5,37⟩,⟨-8,3,6,41⟩,⟨-8,3,7,38⟩,⟨-8,3,8,40⟩,⟨-8,3,9,39⟩,⟨-8,3,10,40⟩,⟨-7,2,0,25⟩,⟨-7,2,1,26⟩,⟨-7,2,2,33⟩,⟨-7,2,3,27⟩,⟨-7,2,4,32⟩,⟨-7,2,5,27⟩,⟨-7,2,6,31⟩,⟨-7,2,7,28⟩,⟨-7,2,8,30⟩,⟨-7,2,9,29⟩,⟨-7,2,10,30⟩,⟨-6,2,0,24⟩,⟨-6,2,1,25⟩,⟨-6,2,2,32⟩,⟨-6,2,3,26⟩,⟨-6,2,4,31⟩,⟨-6,2,5,26⟩,⟨-6,2,6,30⟩,⟨-6,2,7,27⟩,⟨-6,2,8,29⟩,⟨-6,2,9,28⟩,⟨-6,2,10,29⟩]⟩,
⟨2,-2,0,-2,-1,[(-1,2,1),(0,-2,1)],-1,2,1,2,0,-2,1,2,2,11,11,2,33384191112016993253796630840285422657622842674857782814987297059427729638927109340465749432190559832572903961285033885632018183353742121509820100603514904730743192226241186931299711335875446598890806566364672009989715288131577434416552292107371915711463596203279813244845919369375222587983686426165270342187004701207540376306113188504930503191203116999056510932901129721199894116013436948268213045259426270643878148293836064567342036797845189260300082515231722007529963226881010687604259612194643732997591504208970102503744598251240967651510556268202603672722586922238308315226729718915896242994017937379017706175240273005897558889689812140266293112900294481914366831561500089971138865056175906748333442466339784434295031209629639514936592688466569244884075082285928284678317704408210117897272396005638236097295410290939048673027813991302520204894128133431374131753509309253370319039149083664509099009832720980464493489727743378245673477067947042432221250152824355687026074011727302456306877419699853931577365814922121001116797711561500007809078005497511214139443518787481758056953246475997305648286645526092011099757845729889815634366725577884165568991966092882089167323450625837151615859547313275900681390982682446275096414543897558027237710469101267769285166713263183467509915666192308219758181771711692574969603713409643144690704328789037553403707652734034796253912694765731927828758465740285529837949290536676894898654415755448218560263612698456394049633053196570417668466883809267736533985360923382455768860384433565426004255638560075038001573454905864055880896272802410889050240846284360237298771468270936958408565359161025422995317976110798895714407231651870746122827893806829315527640337122908606051459854754175,1839910467891862038485170618412815790034626879926903547159705663741269075253919068352768219752995317543937733014945935038802070030488700529759493979256963725107994877609531623188889830975515098391813803252797471616118470081993069041318438725791135426049905534507819454542456518108922538107966569690680923068623630591210491201992739172995961713720705863048794716841321060831598476353305474602151868962524597155543497750552639,[⟨-4,-1,0,13⟩,⟨-4,-1,1,12⟩,⟨-4,-1,2,5⟩,⟨-4,-1,3,11⟩,⟨-4,-1,4,6⟩,⟨-4,-1,5,10⟩,⟨-4,-1,6,6⟩,⟨-4,-1,7,9⟩,⟨-4,-1,8,7⟩,⟨-4,-1,9,9⟩,⟨-4,-1,10,8⟩,⟨-3,-1,0,12⟩,⟨-3,-1,1,11⟩,⟨-3,-1,2,4⟩,⟨-3,-1,3,10⟩,⟨-3,-1,4,5⟩,⟨-3,-1,5,9⟩,⟨-3,-1,6,5⟩,⟨-3,-1,7,8⟩,⟨-3,-1,8,6⟩,⟨-3,-1,9,8⟩,⟨-3,-1,10,7⟩]⟩]

def cfg : GalCert.Cfg 11 := ⟨adj, (0, 0, 0), 22, regsData, 0, 0⟩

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
theorem hV : cfg.vbound 64 = true := by decide +kernel

theorem hball : ∀ n, ball n = GalCert.ball cfg.adj cfg.x0 n
  | 0 => rfl
  | n + 1 => by rw [ball, GalCert.ball, hball n]; rfl

theorem ha (n : ℕ) (hn : 1 ≤ n) : a n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a, hball, hball]
  exact GalCert.Cfg.card_step hc k

set_option maxRecDepth 100000 in
def Avals : List ℕ := [1,4,8,14,18,24,28,34,38,44,48,52,56,60,66,70,76,80,86,90,96,100,104,108,112,118,122,128,132,138,142,148,152,156,160,164,170,174,180,184,190,194,200,204,208,212,216,222,226,232,236,242,246,252,256,260,264,268,274,278,284,288,294,298,304,308,312,316,320,326,330,336,340,346,350,356,360,364,368,372,378,382,388,392,398,402,408,412,416,420,424,430,434,440,444,450,454,460,464,468,472,476,482,486,492,496,502,506,512,516,520,524,528,534,538,544,548,554,558,564,568,572]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA0 : (List.range' 0 4).map cfg.Af = [1,4,8,14] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA1 : (List.range' 4 4).map cfg.Af = [18,24,28,34] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA2 : (List.range' 8 4).map cfg.Af = [38,44,48,52] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA3 : (List.range' 12 4).map cfg.Af = [56,60,66,70] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA4 : (List.range' 16 4).map cfg.Af = [76,80,86,90] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA5 : (List.range' 20 4).map cfg.Af = [96,100,104,108] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA6 : (List.range' 24 4).map cfg.Af = [112,118,122,128] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA7 : (List.range' 28 4).map cfg.Af = [132,138,142,148] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA8 : (List.range' 32 4).map cfg.Af = [152,156,160,164] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA9 : (List.range' 36 4).map cfg.Af = [170,174,180,184] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA10 : (List.range' 40 4).map cfg.Af = [190,194,200,204] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA11 : (List.range' 44 4).map cfg.Af = [208,212,216,222] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA12 : (List.range' 48 4).map cfg.Af = [226,232,236,242] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA13 : (List.range' 52 4).map cfg.Af = [246,252,256,260] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA14 : (List.range' 56 4).map cfg.Af = [264,268,274,278] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA15 : (List.range' 60 4).map cfg.Af = [284,288,294,298] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA16 : (List.range' 64 4).map cfg.Af = [304,308,312,316] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA17 : (List.range' 68 4).map cfg.Af = [320,326,330,336] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA18 : (List.range' 72 4).map cfg.Af = [340,346,350,356] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA19 : (List.range' 76 4).map cfg.Af = [360,364,368,372] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA20 : (List.range' 80 4).map cfg.Af = [378,382,388,392] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA21 : (List.range' 84 4).map cfg.Af = [398,402,408,412] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA22 : (List.range' 88 4).map cfg.Af = [416,420,424,430] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA23 : (List.range' 92 4).map cfg.Af = [434,440,444,450] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA24 : (List.range' 96 4).map cfg.Af = [454,460,464,468] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA25 : (List.range' 100 4).map cfg.Af = [472,476,482,486] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA26 : (List.range' 104 4).map cfg.Af = [492,496,502,506] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA27 : (List.range' 108 4).map cfg.Af = [512,516,520,524] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA28 : (List.range' 112 4).map cfg.Af = [528,534,538,544] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA29 : (List.range' 116 4).map cfg.Af = [548,554,558,564] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA30 : (List.range' 120 2).map cfg.Af = [568,572] := by decide +kernel

set_option maxRecDepth 100000 in
theorem hAv : (List.range 122).map cfg.Af = Avals := by
  rw [List.range_eq_range']
  exact GalCert.Cfg.rmap_app cfg.Af 0 4 118 hA0 (GalCert.Cfg.rmap_app cfg.Af 4 4 114 hA1 (GalCert.Cfg.rmap_app cfg.Af 8 4 110 hA2 (GalCert.Cfg.rmap_app cfg.Af 12 4 106 hA3 (GalCert.Cfg.rmap_app cfg.Af 16 4 102 hA4 (GalCert.Cfg.rmap_app cfg.Af 20 4 98 hA5 (GalCert.Cfg.rmap_app cfg.Af 24 4 94 hA6 (GalCert.Cfg.rmap_app cfg.Af 28 4 90 hA7 (GalCert.Cfg.rmap_app cfg.Af 32 4 86 hA8 (GalCert.Cfg.rmap_app cfg.Af 36 4 82 hA9 (GalCert.Cfg.rmap_app cfg.Af 40 4 78 hA10 (GalCert.Cfg.rmap_app cfg.Af 44 4 74 hA11 (GalCert.Cfg.rmap_app cfg.Af 48 4 70 hA12 (GalCert.Cfg.rmap_app cfg.Af 52 4 66 hA13 (GalCert.Cfg.rmap_app cfg.Af 56 4 62 hA14 (GalCert.Cfg.rmap_app cfg.Af 60 4 58 hA15 (GalCert.Cfg.rmap_app cfg.Af 64 4 54 hA16 (GalCert.Cfg.rmap_app cfg.Af 68 4 50 hA17 (GalCert.Cfg.rmap_app cfg.Af 72 4 46 hA18 (GalCert.Cfg.rmap_app cfg.Af 76 4 42 hA19 (GalCert.Cfg.rmap_app cfg.Af 80 4 38 hA20 (GalCert.Cfg.rmap_app cfg.Af 84 4 34 hA21 (GalCert.Cfg.rmap_app cfg.Af 88 4 30 hA22 (GalCert.Cfg.rmap_app cfg.Af 92 4 26 hA23 (GalCert.Cfg.rmap_app cfg.Af 96 4 22 hA24 (GalCert.Cfg.rmap_app cfg.Af 100 4 18 hA25 (GalCert.Cfg.rmap_app cfg.Af 104 4 14 hA26 (GalCert.Cfg.rmap_app cfg.Af 108 4 10 hA27 (GalCert.Cfg.rmap_app cfg.Af 112 4 6 hA28 (GalCert.Cfg.rmap_app cfg.Af 116 4 2 hA29 (hA30))))))))))))))))))))))))))))))

set_option maxHeartbeats 0 in
theorem hrec : ∀ k, (([(1, 13), (-1, 12), (-1, 2), (1, 1)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide)
    (GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 0 in
theorem hgfw : ∀ n < 64 + 2 * cfg.L, ((GalCert.csOf [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1] 13).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem hsmall : ∀ n < 13, GalCert.conv a [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1] n = ([1, 3, 4, 6, 4, 6, 4, 6, 4, 6, 4, 3, 1] : List ℤ).getD n 0 := by
  have e : a = fun n => if n = 0 then 1 else if n < 122 then (Avals.getD n 0 : ℤ) else (cfg.A n : ℤ) := by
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

end P312556

open PowerSeries OMA.S_oeis_a312556 in
theorem OMA.solution : type_of% @OMA.S_oeis_a312556.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 13 := ⟨n - 13, by omega⟩
    have h := P312556.hrec k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    rw [show k + 13 - 1 = k + 12 by omega,
      show k + 13 - 11 = k + 2 by omega,
      show k + 13 - 12 = k + 1 by omega,
      P312556.ha (k + 13) (by omega),
      P312556.ha (k + 12) (by omega),
      P312556.ha (k + 2) (by omega),
      P312556.ha (k + 1) (by omega)]
    linarith
  · have hD : (X^12 - X^11 - X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : (X^12 + 3*X^11 + 4*X^10 + 6*X^9 + 4*X^8 + 6*X^7 + 4*X^6 + 6*X^5 + 4*X^4 + 6*X^3 + 4*X^2 + 3*X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 3, 4, 6, 4, 6, 4, 6, 4, 6, 4, 3, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from P312556.hc P312556.hV a P312556.ha _ _ 13 (by decide) (by decide) P312556.hgfw P312556.hsmall
