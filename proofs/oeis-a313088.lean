import OMAStatements.S_oeis_a313088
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


namespace P313088
open OMA.S_oeis_a313088

def adjL (i : Fin 12) : List (ℤ × ℤ × Fin 12) :=
  match i.val with
  | 0 => [(-1, 0, 0), (1, 0, 0), (0, -1, 1), (-1, 0, 3)]
  | 1 => [(0, 1, 0), (-1, 0, 1), (1, 0, 1), (0, 0, 2)]
  | 2 => [(0, 0, 1), (-1, 0, 2), (1, 0, 2), (0, 0, 4)]
  | 3 => [(1, 0, 0), (-1, 0, 3), (1, 0, 3), (0, 0, 5)]
  | 4 => [(0, 0, 2), (-1, 0, 4), (1, 0, 4), (0, 0, 6)]
  | 5 => [(0, 0, 3), (-1, 0, 5), (1, 0, 5), (0, 0, 7)]
  | 6 => [(0, 0, 4), (-1, 0, 6), (1, 0, 6), (0, 0, 8)]
  | 7 => [(0, 0, 5), (-1, 0, 7), (1, 0, 7), (0, 0, 9)]
  | 8 => [(0, 0, 6), (-1, 0, 8), (1, 0, 8), (-1, 0, 10), (0, 0, 10)]
  | 9 => [(0, 0, 7), (-1, 0, 9), (1, 0, 9), (0, 0, 11), (1, 0, 11)]
  | 10 => [(0, 0, 8), (1, 0, 8), (-1, 0, 10), (1, 0, 10), (0, 0, 11), (1, 0, 11)]
  | _ => [(-1, 0, 9), (0, 0, 9), (-1, 0, 10), (0, 0, 10), (-1, 0, 11), (1, 0, 11)]

theorem hadj : SGBridge.adjOk E adjL = true := by decide +kernel

set_option maxRecDepth 100000 in
noncomputable def regsData : List (GalCert.Region 12) := [
⟨0,0,0,0,0,[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)],0,0,0,0,0,0,0,0,0,0,0,0,25320074930224764355051382917800807608142565594847208856647821614338565466442159001866889157667569527484078532991757301233640256921106158783896785032456838821082035142513870590780981150484356207119303465592182403759807097661319796520474528140542819299489955561026802896261332640138,3991624462948432978530985307499962750979614332952139268586,[⟨0,0,0,8⟩,⟨0,0,1,3⟩,⟨0,0,2,2⟩,⟨0,0,3,7⟩,⟨0,0,4,1⟩,⟨0,0,5,6⟩,⟨0,0,6,0⟩,⟨0,0,7,5⟩,⟨0,0,8,1⟩,⟨0,0,9,4⟩,⟨0,0,10,2⟩,⟨0,0,11,3⟩]⟩,
⟨0,0,0,0,0,[(1,-1,0),(-1,1,0),(-1,-1,1),(1,1,-2)],0,0,0,0,0,0,0,0,0,0,0,0,53041345238220244451659864661284274013214331826353601509247739656989050529391133973647760939047891103850358973052936777793999709718044743384969399056305078978474399864449762990999388956314216430605700917349580390288196576080832908163789937592771166013882894884412683939498849042460,3956568628912649709312429084630279369960620589356186992764,[⟨-1,-1,0,20⟩,⟨-1,-1,1,9⟩,⟨-1,-1,2,10⟩,⟨-1,-1,3,19⟩,⟨-1,-1,4,11⟩,⟨-1,-1,5,18⟩,⟨-1,-1,6,12⟩,⟨-1,-1,7,17⟩,⟨-1,-1,8,13⟩,⟨-1,-1,9,16⟩,⟨-1,-1,10,14⟩,⟨-1,-1,11,15⟩]⟩,
⟨1,-2,-2,0,0,[(1,-1,0),(-1,1,0),(-1,-1,4)],-1,-1,4,4,0,0,0,0,24,0,0,0,5059041369645664870962857024608642187418004599130347087706771208109625338653340151377289820762971998962708801778181152582306101130163536000356191367755357410726131849912049368684666716763662428656945807798540273360333188594781503835573632015508038581762140945629016697599085378111699966602225641733671700636533504141382045989361136276304922420078486240567027824344959183805033820225641894696127524706912023925257532422371171148982533132053778035958147078862531818119888650034457522530285865572260956351897284802492119006393860113303217509837986218339965269772965913398884031688867168859200587367037224907680234328219108155433060948025116638163094299052345378657573507160613892197682947421156013839189800353118127601356315477750120024903878316304585880077965097318838687691474144747652711911530384082195794885729111704077049992401624942805140051085354347039393643026947442705336572683811495264909739535585419925487973671899018647482629482159533358132450814923358445206747697342697126518893051266925931186925085314394870775457954041424607209561659468236398936971695254497486073617372541390597998441714913095903588708996692033566,987727005987507583594981077638361960414005088344723243719011723409466378216176579879687685127578821841795786765835123168926459519368052929330124235625338442878102736759430059439860529395354632993943049978349418127653589334362030206,[⟨-3,-3,0,44⟩,⟨-3,-3,1,33⟩,⟨-3,-3,2,34⟩,⟨-3,-3,3,43⟩,⟨-3,-3,4,35⟩,⟨-3,-3,5,42⟩,⟨-3,-3,6,36⟩,⟨-3,-3,7,41⟩,⟨-3,-3,8,37⟩,⟨-3,-3,9,40⟩,⟨-3,-3,10,38⟩,⟨-3,-3,11,39⟩,⟨-2,-2,0,32⟩,⟨-2,-2,1,21⟩,⟨-2,-2,2,22⟩,⟨-2,-2,3,31⟩,⟨-2,-2,4,23⟩,⟨-2,-2,5,30⟩,⟨-2,-2,6,24⟩,⟨-2,-2,7,29⟩,⟨-2,-2,8,25⟩,⟨-2,-2,9,28⟩,⟨-2,-2,10,26⟩,⟨-2,-2,11,27⟩]⟩,
⟨0,0,0,0,0,[(1,2,0),(-1,-2,0),(2,-1,1),(-2,1,-5)],0,0,0,0,0,0,0,0,0,0,0,0,26025842075119047114173160529449681313809371906427950558120150121100856278991533785269548427577018015460345292071793023314292646594196571736034305557282932583421819127368561605026320789102220339357216376702890144788437379222039637071805531423344868039039543981138522973578039779341,3955131917266135815340496150540031431469157588871611220077,[⟨2,-1,0,20⟩,⟨2,-1,1,9⟩,⟨2,-1,2,10⟩,⟨2,-1,3,19⟩,⟨2,-1,4,11⟩,⟨2,-1,5,18⟩,⟨2,-1,6,12⟩,⟨2,-1,7,17⟩,⟨2,-1,8,13⟩,⟨2,-1,9,16⟩,⟨2,-1,10,14⟩,⟨2,-1,11,15⟩]⟩,
⟨1,4,-2,0,0,[(1,2,0),(-1,-2,0),(2,-1,10)],2,-1,10,10,0,0,0,0,24,0,0,0,10451645654371348482194354434418818204213052761117120258416724216375790948564488939120596450618956287113721884040449413490352574699670376346001797044977042397296536005185550843844579003163411000576351019706682890029705204469834059657994519152850337510157147215155246835163655140451265903899671868815487980798999223958465402430677847095139669378750688870595954191341497319295682088460974317033416280967875603025837834483862520069954202627841949696284285472717167612957614754293787104828256435612102713850915422787692267775896009581766400527867028370971042809091396904933712665383112417895971464904880848764798500543684304641233866827099749047353003904039222889936261860240293269081487009014621163128216029527337691669100948953796746844582535444498197758502439682605033587725724931558718832099782382865465061525136803197432454209183651630299581861089195376855965860246235963849687876810657136618847259615486436664026887216334498410835032508870306679907533444096842881217384539325453306612344388339357947814588490032528897562222302999874610182518622491081657493567428878756723323817581845133711320733968192117272690026011526537613,978227353055991441885226960242911579790800270016186139867973223490107595476791275342061528439989859493535350956026555414269390621141806162407977915185920822323193148425516788180620744565097530160687396133448380552746122312789328365,[⟨4,-2,0,32⟩,⟨4,-2,1,21⟩,⟨4,-2,2,22⟩,⟨4,-2,3,31⟩,⟨4,-2,4,23⟩,⟨4,-2,5,30⟩,⟨4,-2,6,24⟩,⟨4,-2,7,29⟩,⟨4,-2,8,25⟩,⟨4,-2,9,28⟩,⟨4,-2,10,26⟩,⟨4,-2,11,27⟩,⟨6,-3,0,44⟩,⟨6,-3,1,33⟩,⟨6,-3,2,34⟩,⟨6,-3,3,43⟩,⟨6,-3,4,35⟩,⟨6,-3,5,42⟩,⟨6,-3,6,36⟩,⟨6,-3,7,41⟩,⟨6,-3,8,37⟩,⟨6,-3,9,40⟩,⟨6,-3,10,38⟩,⟨6,-3,11,39⟩]⟩,
⟨0,0,0,0,0,[(0,1,0),(0,-1,0),(1,0,1),(-1,0,-2)],0,0,0,0,0,0,0,0,0,0,0,0,14746801755128322613512879471260756244444950905021002902660904399610935770153266944322940625684481469677048124750045194725903704291493721793110704590971467405373014164586937569367896755899709377204169575839824520547131015572058390191323942620370618111280908111837553463871533298289297555173855077024642293810366677498743474664474234426753500507988776111775046427144719743040480719941788920525438912360990942662867068975277864555632438209276813283948575561065926597185696455995376855915703171436738345642545679302064576185767666886310088444546754826699017636847616,24821959148644924414421008576268212072772474323786315716177795937610692467298811605716038603637990818244331193761888,[⟨1,0,0,8⟩,⟨1,0,1,4⟩,⟨1,0,2,3⟩,⟨1,0,3,7⟩,⟨1,0,4,2⟩,⟨1,0,5,6⟩,⟨1,0,6,1⟩,⟨1,0,7,5⟩,⟨1,0,8,2⟩,⟨1,0,9,4⟩,⟨1,0,10,3⟩,⟨1,0,11,3⟩,⟨2,0,0,8⟩,⟨2,0,1,5⟩,⟨2,0,2,4⟩,⟨2,0,3,8⟩,⟨2,0,4,3⟩,⟨2,0,5,7⟩,⟨2,0,6,2⟩,⟨2,0,7,6⟩,⟨2,0,8,3⟩,⟨2,0,9,5⟩,⟨2,0,10,4⟩,⟨2,0,11,4⟩]⟩,
⟨1,2,0,0,0,[(0,1,0),(0,-1,0),(1,0,3)],1,0,3,2,0,0,0,0,2,0,0,0,4975650495955149756998892729940053563445003114699307949012294762355843508565170191136078319586151066677883218161785961670860381764873417875552901928697833900654149536947001059726810521608351983271299065899807037216914004532042708604073224937044725865156805748905439674727506746265767464551149813592731250952595329439995007647365648559601461903886968532485149451622960351905187204205903366676859668456759746462475408424363121907011845129710751808470949657274207734079110013987720484878078783042642110088777307947130826860842907509927322907350260545827473375297692671539849267481632422553470433290254206157445354081362707927899990868002804303242296713561687610677095934379315559203941466283761062928355085497615899158959445425770409521567574057471639734451562653008396012369414222856118171683016683998673960850259926460511804384586935927959875002119172736605327049669002321534177708766060390282414674662213903797613756295727064432962918578796438216083843429742895237235717161528285374499790699238067313699347062929548049811430816213059208056754782086956432439854715468904707514306277391258834336062282117382328849382524048163205,978061523703083046404737769562068514515487755389752989815093931018699876500829271937231640457375052436907092020733680447296110978730430187926016960461149874395658090919877207288000765117904261254779802777936788290203301576570184069,[⟨3,0,0,9⟩,⟨3,0,1,6⟩,⟨3,0,2,5⟩,⟨3,0,3,9⟩,⟨3,0,4,4⟩,⟨3,0,5,8⟩,⟨3,0,6,3⟩,⟨3,0,7,7⟩,⟨3,0,8,4⟩,⟨3,0,9,6⟩,⟨3,0,10,5⟩,⟨3,0,11,5⟩,⟨4,0,0,10⟩,⟨4,0,1,7⟩,⟨4,0,2,6⟩,⟨4,0,3,10⟩,⟨4,0,4,5⟩,⟨4,0,5,9⟩,⟨4,0,6,4⟩,⟨4,0,7,8⟩,⟨4,0,8,5⟩,⟨4,0,9,7⟩,⟨4,0,10,6⟩,⟨4,0,11,6⟩]⟩,
⟨1,1,1,0,0,[(-1,1,0),(1,-1,0),(1,1,2)],1,1,2,2,0,0,0,0,12,0,0,0,15282305131172213656967055994650373458832103540669004389777247680572507309203981532887779340144950373268922707226310238696618643093728556671154813622769391100545360555700871581229757083805876510393166409584286379275362364348370718975661448606217552255481655769357914159092697671254206591949124758655476671437962915369241543278380875845144861227280893591304518465811070414062056333305385072674959865094938670520299863654628421823168249933026628379276965716771147258177309763380158226285847409505313244324771900331547693660559351540886386391716153998705852187582485,19887085662367901031180329849262659362957855919208778100005841839092692305026037734645842062526189487874224938098709,[⟨1,1,0,5⟩,⟨1,1,1,15⟩,⟨1,1,2,14⟩,⟨1,1,3,7⟩,⟨1,1,4,13⟩,⟨1,1,5,8⟩,⟨1,1,6,12⟩,⟨1,1,7,9⟩,⟨1,1,8,11⟩,⟨1,1,9,10⟩,⟨1,1,10,11⟩,⟨1,1,11,10⟩]⟩,
⟨0,0,0,0,0,[(-1,-2,0),(1,2,0),(-2,1,1),(2,-1,-5)],0,0,0,0,0,0,0,0,0,0,0,0,26380469750176261903803361243529185255618948960833795193364558521042718243621425148370369478016268811173657529603725597990794007075994654680963534332137683676726547125691157195012523007232500466766582072088213962775365450859781620183719780279512196143839441749275879381836666929176,2382288807750696345553590138024903706398843857851214462996,[⟨-2,1,0,6⟩,⟨-2,1,1,15⟩,⟨-2,1,2,14⟩,⟨-2,1,3,6⟩,⟨-2,1,4,13⟩,⟨-2,1,5,7⟩,⟨-2,1,6,12⟩,⟨-2,1,7,8⟩,⟨-2,1,8,11⟩,⟨-2,1,9,9⟩,⟨-2,1,10,10⟩,⟨-2,1,11,10⟩]⟩,
⟨1,-2,1,0,0,[(-1,-2,0),(1,2,0),(-2,1,10)],-2,1,10,5,0,0,0,0,12,0,0,0,15405881723133286051000419654090324466498794443105941563750410607681089730053997209173933614705284879980439760014322600962895017715179388456611820812232593180844093895125109393543526621165451476209272147764744787930999439724526090073756752719591575309960054796934176217467196227028419001683197812392099700509413738216584939941217716714423502335839022296440302364708350432977224376658056194322465491116086912325530432308956464338825767248450314034533146741550781002174257770073006712593084139338740695868527764311866610503876265430963977766197407261347424241917977,14954544900411580321800193404410004336020760436142461200834836648124666938911217185141341993987323019607099907112982,[⟨-4,2,0,18⟩,⟨-4,2,1,27⟩,⟨-4,2,2,26⟩,⟨-4,2,3,18⟩,⟨-4,2,4,25⟩,⟨-4,2,5,19⟩,⟨-4,2,6,24⟩,⟨-4,2,7,20⟩,⟨-4,2,8,23⟩,⟨-4,2,9,21⟩,⟨-4,2,10,22⟩,⟨-4,2,11,22⟩]⟩,
⟨0,0,0,0,0,[(0,-1,0),(0,1,0),(-1,0,1),(1,0,-2)],0,0,0,0,0,0,0,0,0,0,0,0,14499703884221920225227512980370184393563613709128497182696011839758924329048543903640675542572108984802008262511179749756626876748352243212141969899102992649998357779852582926691279452155072888258262341552836384344667503600418098807770101992104306741549356455162823228089478475782709096597578651923910737703289461379473223356583388090137395435612600820463672999563525790512636014122715590066912447851642722188801613320899096911028455572231278406946694239818900596623087232606201550435900854355206760335778772921506028847889138047348540918314434240266648352276875,20130506915528732153016282176291848724300448953086931731404884536164184939587986127075216166431536526586153028682122,[⟨-2,0,0,9⟩,⟨-2,0,1,5⟩,⟨-2,0,2,4⟩,⟨-2,0,3,7⟩,⟨-2,0,4,3⟩,⟨-2,0,5,6⟩,⟨-2,0,6,2⟩,⟨-2,0,7,5⟩,⟨-2,0,8,3⟩,⟨-2,0,9,4⟩,⟨-2,0,10,3⟩,⟨-2,0,11,4⟩,⟨-1,0,0,8⟩,⟨-1,0,1,4⟩,⟨-1,0,2,3⟩,⟨-1,0,3,7⟩,⟨-1,0,4,2⟩,⟨-1,0,5,6⟩,⟨-1,0,6,1⟩,⟨-1,0,7,5⟩,⟨-1,0,8,2⟩,⟨-1,0,9,4⟩,⟨-1,0,10,2⟩,⟨-1,0,11,3⟩]⟩,
⟨1,-2,0,0,0,[(0,-1,0),(0,1,0),(-1,0,3)],-1,0,3,2,0,0,0,0,2,0,0,0,5045141124934780431336844334182596534294296351458097528874289715027279695955343614032580502632912724003880304889103599763004498061738227364772246685165528546550682222805075988555446919098539872189608090596892439379986070542101937826655923654962190863086175946203743789979093977658955225466359001461797790815102762992839975551010722784236161011456911082524368079839072524844182276144402975288301112275479266882218864652010970302330231199216384606667865771885729536919965408871887931437135962902449826793612888108378934738759538315470634045011264448880870325856599099489048728402388283400811032046971622522821413357725500575905000671911141492775319859118827489073783768109359525342816913061830804940993449682910367341737572990974037188165383544115224648478844343128556008746425132865935057837879959621134142708056047489171207272482915145734545798351662411225978537643308965545712161840100258703300018691301441324262554568985358086394739281942623767979385726790951120591253371936753217458646092524016791487272361814129548766267764997762198644515648123640922238118240788342354915736954637222629913294218741859952932403236054327691,793209174965766441618782335238957068494473633136764098735012884795225357528749561874277314548418988759278369987352281155516487225675022687593712297052558454955288653209234319655121171322882063783877701893159591250287103638986490251,[⟨-4,0,0,11⟩,⟨-4,0,1,7⟩,⟨-4,0,2,6⟩,⟨-4,0,3,9⟩,⟨-4,0,4,5⟩,⟨-4,0,5,8⟩,⟨-4,0,6,4⟩,⟨-4,0,7,7⟩,⟨-4,0,8,5⟩,⟨-4,0,9,6⟩,⟨-4,0,10,5⟩,⟨-4,0,11,6⟩,⟨-3,0,0,10⟩,⟨-3,0,1,6⟩,⟨-3,0,2,5⟩,⟨-3,0,3,8⟩,⟨-3,0,4,4⟩,⟨-3,0,5,7⟩,⟨-3,0,6,3⟩,⟨-3,0,7,6⟩,⟨-3,0,8,4⟩,⟨-3,0,9,5⟩,⟨-3,0,10,4⟩,⟨-3,0,11,5⟩]⟩,
⟨1,-2,-2,0,0,[(-2,-4,3),(2,-2,1),(-2,2,-2)],-2,-4,3,12,0,0,0,0,24,0,0,0,5086836517667017209258186283245129792150418023056135125446220919497699889450868940325465370116883891427424105855559422878967616026965213197447331099963405370544919779351827623348586345821336540729837079158065991154312751841823556506482335037292341100967760759954575878253003944316602678755335349150134830077683324044545518547747790087589812278956305628618131415860811555626848441816969023688652788767203641787875798158712319093013973402866762936597325907731557918832264391854717421325078085149788067424252889716022329723270360439304856339701713167092446881191011393613647819431542668376260409244386158134123689133993807083887574652322112930952932165284803799830481418440437607341899410639650552357214226673218908239909266744589214472573166855270477105999730624404746152196047948653993481674170826609081165529560353939318825516634588584463455296747441138395536078387725448852064324414314053216784090619803005752440970836092443957070117615678010823003371101212050154421750016467165345532528739330960856960419715617098022253599423075945554578484319027201099201675267180622913717574500013373699291712960444100286929882766365442434,977966763711402681548250250115068933326159073245145040722514650664373560900049350928198590769496702661094637671825673877740967284738287672777254303737490079842303862342949424035802037726264803909832520058513420077341527794520293858,[⟨-1,-2,0,32⟩,⟨-1,-2,1,21⟩,⟨-1,-2,2,22⟩,⟨-1,-2,3,31⟩,⟨-1,-2,4,23⟩,⟨-1,-2,5,30⟩,⟨-1,-2,6,24⟩,⟨-1,-2,7,29⟩,⟨-1,-2,8,25⟩,⟨-1,-2,9,28⟩,⟨-1,-2,10,26⟩,⟨-1,-2,11,27⟩,⟨0,-1,0,20⟩,⟨0,-1,1,9⟩,⟨0,-1,2,10⟩,⟨0,-1,3,19⟩,⟨0,-1,4,11⟩,⟨0,-1,5,18⟩,⟨0,-1,6,12⟩,⟨0,-1,7,17⟩,⟨0,-1,8,13⟩,⟨0,-1,9,16⟩,⟨0,-1,10,14⟩,⟨0,-1,11,15⟩]⟩,
⟨1,4,-2,0,0,[(2,-2,3),(-2,-4,1),(2,4,-2)],2,-2,3,12,0,0,0,0,24,0,0,0,4947854204102412628261851812746850164084804830776277953075493011054900198670556189724946007956550830301207227766340359945845866738052080434490630110032939664761328767928059428988287088632175834969086593733950220733043309183753196606032141116808465947111857815775362629249915742815626075668003578663159326605132565262566426269745243924380255433157110864186394414340050178269669200086209219879328554385699869123937993145811404178350635144409064984222306630773524191953389386237861766588269584186802163747505032143929479436783081500748693344666310229380273377935152714413936516410408444406370807922653442713997031923279114773449064903949508928551443931185932904006305958441449191558442794609846361845403525532626302570853692784750236394413947901090988608304884909095337467046798428650521044757831174280467793017793560246993080479027130176607850368098685235017635207524929553665279421311048131148820158797896433844354633144633576049715428499343452586636519284023331263447605862924640357521600123552740076954287218389220122465745468664221192168689232186241676306322780248426144864213248247524359950624600383953690467083953386930572,1051026438987669520396238186785702538168193927140106403736645124310942596736215011559010795064775796672530732430737572767798397016494775877676484548866559327311105205152917578452740051395633898605680015208407478385572599265013662188,[⟨1,-1,0,20⟩,⟨1,-1,1,9⟩,⟨1,-1,2,10⟩,⟨1,-1,3,19⟩,⟨1,-1,4,11⟩,⟨1,-1,5,18⟩,⟨1,-1,6,12⟩,⟨1,-1,7,17⟩,⟨1,-1,8,13⟩,⟨1,-1,9,16⟩,⟨1,-1,10,14⟩,⟨1,-1,11,15⟩,⟨3,-2,0,32⟩,⟨3,-2,1,21⟩,⟨3,-2,2,22⟩,⟨3,-2,3,31⟩,⟨3,-2,4,23⟩,⟨3,-2,5,30⟩,⟨3,-2,6,24⟩,⟨3,-2,7,29⟩,⟨3,-2,8,25⟩,⟨3,-2,9,28⟩,⟨3,-2,10,26⟩,⟨3,-2,11,27⟩]⟩,
⟨2,-2,-2,4,-2,[(-2,-4,3),(2,-2,3)],-2,-4,3,12,2,-2,3,12,24,24,1,1,211733319330842530423618066191594888453384142797026071997068215136424075488070396978635796214053635543616439586853081012567274523474663487796593866768623806123988385251673609555659854101981903593335291843130431424478663728778104172757636983309731925852480859830316457287744997970103329466773275286440676791803070437241334630279694935970688569582943236438298827038836926034532477128444405214469517223935919308465959326912668769687275840135832942241143944336008814117172689256768644494694073132384851056316336335030127453068821101269279144259580381285218207059804328454673049775040041623011592657266436020700689456536611171552783471475997014304791430685959299156102510277137630902509002037905042368973776718678820995360259962198702591332715346963306279379716617603734895073906510242273554568802459206425577879148376714143810121298959999285540066405370112638494413040634721200951062720073935889383289495659046700482813462779179272127072543438747156024597389262743744627583418134272298180832958236554377108439419912163122103956554125182558611527427254359981843179779422272981465931024021165659092157592331865894853954863905836921017976356431453805789037255390068710247349805706458097883359558802000932270128522784309449340459092260695217332822764844569145303558938051485839004087594110569394920178997800718258526024333420288530706434592176851040918457226470582960418923145323243692210965930738587881882029036839029063313629178878598503209207693090981044765455889106755328876923368862169255408500457557543842557156014557610633121508498085210472675127947635296966859719628287709724889053638808096477382021872461013152984512412809738280396299532982009032519921620160834434250721500111580594302037555879302648737639181188248941362328951545550587922313233914295965668826461042023268853998306694500357373850225242357615992218902740869992104169994946301316514487638024471233113382507082555244566636880425882657740525219644541063559603401902533413844386887445123644010813408022207748703341922759659104342204906326574934296753984492830235895573073628697528061102932067642552806629284077412367500126546644105402447520183003361717558075548969975073082591804781196954462159602977631824498180032250030855445552377477304881107108598915308385256353923464000287980396607588496375699971015726864320894529578497063178505860310105228574985565827196621040152687384095262729271997537874571644990486728791712666255099957252695145105805961339005884162046933370407294397380578843637088445183136984408331564353880471103523337902150112034033707211452793721460634860139357281173752656428222731703190308742282889203099763037677385579155819463697806135755270677676194440860875028078718693866237272646817680713270748523687010429932791271973769835337662916487917204025321469194786545614300140212955250097795141456026150380256819237433534299489278297974134852724462382384064562009928061128935883905825049665091507103513225526824519664298258597887012667131124126839547154368999618103830074253292249985274598247015557715149685907046812209984045856352406225974768480590553624896083039452847671926403989612722711618944657540864224758397042980077080237760226160820733501977495164304361911845380792094948361920708718118407925891642007591841194431467161619271841599549432097072649183011681108052648941020888493345905150996766542063173224844418008070743228169209327689292585412007941616999472873010065412664289737178322893381926231630473283572470266718919463755897341021766690642095411147658487209255293975011666555970532104589656904398816628820029777627940977852160096490518932513999586071423195129681039638802151855086734857035072534473687220393593611850784891861067209027070458256011039843592515337227876962692578456522681462164598969939097917912581514321443293571226935555846116901589239127309799021736224735464202998933550655221026607646029369188523933845879808525080757290275687593077103677347256514425562153223885839787634430922307988371485580970187135021123353748816618097949863130380346332510482252063141223820444271272479498048154329853034951388247547323678068850933234164281709021486235737105806776563094182242344333475776257407192662909541927620728360468808396364271300386805020266825901847345579391116204649875199388387708839087667757434579931320386963076317746930258058924365590471114088719588004017247197100770295482499924209473739573880767432674273061985954385077037442011479135807886561228336664414050246767252096155554687484288532795793395530537250659635147891314800526214585873499049356232136170717501762624245777163879297578319611538288157319206116206445965992555194175709329462157550204255641288112769641325798171040111048741743757384867140501696331542243318926034948583754037542557857063063504371649333457784171802381205949927730877514377103764129210629383292489709673663752120198876514002000245077463957238440914041282170527753841115926969415784046966171746144065443301993929452151038322866235517322239720616078177948438198006691639294264493642693420543516008431064587478441384302865898750135810979240514260978621149102234654160391813222631968285419837693868034969952103967243767449875734131540985266738399994030163974361039886615073464943893904396061968224238992927752409490915813081351688920800893343572005353441474076216714819884541342157530212902039943324831808388768491672942609562393071595298039534345304657918406345249165829057835933870624185767228633430169919852578349263019579645515778001964828175840506445054466553560764913074868571372034001522355560905796686486958883593713586320877867741934915826852148562001496781561885861317200550019599702609053118563787124476071006398235532919245628335469474855496281933164924508621757343533151759433681077056439897264613572281500023419125156857630293846246421452547228916307667403519850149494586890898796229115219613859328283690184612062898802529400692818664624295197863214105857956582479464821141747138210383049017077622469191479121072325673297102199940703766252859224943533902513100137124310662304436427848486201083759953155217853533741398846652212914742301549743550406718916152856267042308694089864932507883760482790822017157416718122683154249955794164407362003434802181243960885046113943551022600131837603986015176191367077134187344357704798806582437074805795448392936831580253514124859334147951416943751948620645448062870512553970225129386388964257962041567249290600139390177938121232078205326150230297477956895718445131277900471218781754482105878084879150112418540811961884715444216159288903834128604248859121901705344477768327729081508559941630376615174694876669276761222539399209015963763774705079097822805611727259774691325544268423429440024344443743876529077980311523731757483906297407636773040237188590485199701376479583391109390462153530155432845674304705134007101310760247488394030127571702481553684352458486291016046414173345464498312341319261604333812942452228853093454026884487640941202322622853739057855439803617359317980595997160922327684074923937018474789659174972461900812595183767749953878167473024306154938735644728317753838690015306239014395141965502196074094212718627177743006927334179559553343282336038654161955086691102270335021656747234671561679014232306091518070147432362690036828118699046996942265631070446838088509293508637323096682519583717237856671200190557384366832642636137599762540593826474970265139261438213412243480107088434303265703906524391481426774949506882937631744024092097816699405154516018928306382514558965560735752483281752168348512209995775117906650113891732906374091140982129431825402386216638349909465238995899957996138087852653296540868444992725301077473925880084385838450881230305869752031736932630332836803737384330707828079691493250813238516026422840573417327015027707377706872740454589650638852240994847183651485341737005202309531533307173138278357818122830549051569407603325504987225933889423510629278407654534436012377705098306247544222651424491698258351706743561702984173971360382284189300477599794951758477921558467146063445650106021148695915155464321699296716054117364394647785746287656594789362460606228592801466776419558439798646013922538954003495332624638124073325530972689579182693559184826785960919550646771693912499669103261121055061330512684526853744758378182111246756334776745738604180916056274558854700156675913407596653263953594200026794655085921438169132367505086722531138363980702697815558159197782309789862352004248672044143650854111222725692952812846125234709475410827878298379184244531346555958874884117716586316543079108676776508204008585510578535427304103761711617703269628917592074221327638846830351535525175838658574405181344101881992457755433990778232328466812510820455672887346323578224175067090161757160676580462000094220908659006712459716471578646297439735836147778920218136280889316986445939860687542739488895871882064296735249873067594984970011614458857900349273499732239932150866196543284215051231050942411264259901227937998174494510804211058044599655625136196435425133251281142963848000535094439039002218347644417388200009770278740405017461386884779035172849135660996493254284625339896243455257862471449898250841780236149411909649355896915138193357806231110102430299031255597885255977344942582592198309822128133496165731886362002986406179346950036343642100413535729850419500893017677933713849285296810310379167477554653292786450055508621879462952105596587493917482719073533770668047651007237323193844307829250984722442378084885095516491589931542243403020435991709071226090423023449516544827489172101418862167517646753395177839917883033412416813629234058653831699991783603380494033390010445243099988140290597350082695634391045542899273694910125800746640925710234981421862643236775501722640307990707063013971288070201879945657112247004753767548831360703866559308541150008088141776670811374154273738570653991533502585544590319393619655093928509357153675048263535666556394909344518658132703010626770797910699728416651988009494473917641909751281345245061117493710567489812552112590725929091858673254516111907500848659855387334908036029901759914172112062958634716215907388354885554299698736119314580004330653300771537300313225785714084422705579379238660549588795047187962422442336319989915992078327305154103232378209366457939143656491505993262412433860458830455075698828411009501885501296093631289188239349304839395426728578662824820237264174526436354788486312016513081003093149495969395162890246939492561209951498635838105837455575851616654794809358646236576687994011495541189651514586457505271409017218599209339417821774361717438611721872314768920254773214503959051028963582391725965820475820192818343328143833469326686484953583955838791412075268239942231731483018142648793842525530800321908405879647261903076616498504422356061148684104231738353481203365245955657916606688792266976269734241045254691889552740437234202967800767573361455836590041243701276212736273784033571354746090855743725615093346582355234690054005925785232096124236865003249342113587871322182508555387897323985212056084317528836566917361240136230608876800691046219241882978351720135765972668568147592075161108254098057530607747069276092316082934893125432796886912351530216360645546903266947107105108318585650399743216871756693135379946845655385370789916296241316320142225737002716565110605379834545026064977173143863124676298986905553073327933733755748733149875191524515227383737299462075629908992388031410917174798229295299164624026055594300977605340612796069450755362301821990924841091263054330170846155703940601734163135271745905579374940742099299168378541174458600712169954601185156538969995546608678826290176595537685531541521836935518592335812377928209402363251900334132091934814870232174942748479101744717284393129547443082348201376993635390476141807713957983490683810833978675890241299803645828551390182606109282015036418597607840673886930023776430092548069341339282502936703704692688018789388405904528505607856769891803064274754081036214774941834925577978048481943202487204050901580991823020959668055019073705741506780961491175765436333714760295231871245489066103487761463065974253204457674381966396603107395307201240561025802754464788028045854548776287806166524751962664758533884326562105066858744266320789062402091323167104018610978610864195022410555306521862997474426460047647051155293355903986708835464155250721668443114198131759888262638978684325418340140397548848032031684528707387715205152900524103702475382764456497207462813018180325053720580330281357103587565773055614331887789198889672973438260135031243579760412404461662637318013054775655057991408554086382504564101461814099227208871938040800228001123200259525592109438338375167300223923015469574771395531469935660352111135040048887830352784489642272776654118900836875526812453595659682708023115272619956677644276650755886752632031691820625166019228189838967229175789564905273637432001495373947270314133809066359242060847551311031107761381500496910700270965408402016213085539269176167769253937612404248345326525592760375995206435981136632003052038576632535328845083959759663111672643656597625509504674257194295622705046874615272915057077091699443406827774753956182784870091632230344133596988140759704450040033825444166779094847504449570506080579225735344005254325081844536514510392185188039910267292987180188279147027279249469974174493507124168854424677693072702661066971084883534135811269901709810043977145144155478909157872532136041311233778315419141260413621841948479766237603307263455729266140633021556707944085513620168719814625055503283435300110694307309952247494802646848320316667396580772205711204807027365438429691296574643135519301870816908921863050522563397648780,135042528214444202846382029837543628963668876043000010229446400031717196083832255977610885411625578449384993091482689859664541538189134170985175543932461412624525524322926423484413091498357006229445595356154551003305424827242999068025955181962100350633863879949262966280174136399101135255625355406004540879547374692730822499429593677722502430759853826226201748305345593917215219201739529510799905864673575274149683148519719998623274143394398781158435197420828453592238834467519185826583601487759425360807364694627916095340150484589254684776148742881366594427997749619750596321285996983449250718240229512182209146155748007139517346707151710038963662930908731709539271401920315865678469290106503918675893485951505020318948622687028177839735284709060726330497939087193635230646154649409351239048214512450068604752856835612958334835062223793717309757059319120404204370975642802891733795581609175038246427119974633016102672926586587407785408470276989569897527132328428531675944450809751724984365475481725100917695862160629829753483483621479662363541124723427301524629722718646791693723212729417618476571293970819807767153551347655590268541278368453777379876104660325043036994751352129154440951971587896243627168291617093750818394214697267299063326619290783362388399076353710177304640814206570792888197709301663891748055816705735413763249379633657279353572569903156024567683163549203426414424884478751516887661253431651243629919980368226183009589741057293770269547710334641320220250486483283183408282125588948406769382180049498881485338289645624037295501531327578931300714554815789629695398607680393212373057951194463080891873338292009492237742542044467132084443853502197026100931194343806823925061388352020550173882686349453666267573899253244179501615800994103880861288802588859280639897487055651458634638166385867849599611711488918737151380906306432257603879355576840234716678747282885152093126783733477578927138052178111247635326614175188407224839366896261278727688205962293794415264195629898520242421354711086557493836459451877200375999808199475662902088187685960931978812817889725094969118327805246661757085017126430571799990744763053635299875998148379197311573761505126183095858932798609372917410675428137926540888350633568635721331469098444261398473142391736771910911734823476256387134439814643729380959772659350356515488838090839050491532288744601066650011046776168626322347945023846854537665619038046015710496043605397858577798141100195926851492000810599023101784560736652883988569063944615809710713651494654512665565462210909223539246501767076629414893857902716189117220298998667258963395814985228728055765796533086995495141504358317509523079795746224184078051075236124088102214726653422442675509161480892961198830737041763271725556911090531389525442729814915676587688428,[⟨-1,-3,0,44⟩,⟨-1,-3,1,33⟩,⟨-1,-3,2,34⟩,⟨-1,-3,3,43⟩,⟨-1,-3,4,35⟩,⟨-1,-3,5,42⟩,⟨-1,-3,6,36⟩,⟨-1,-3,7,41⟩,⟨-1,-3,8,37⟩,⟨-1,-3,9,40⟩,⟨-1,-3,10,38⟩,⟨-1,-3,11,39⟩,⟨0,-3,0,44⟩,⟨0,-3,1,33⟩,⟨0,-3,2,34⟩,⟨0,-3,3,43⟩,⟨0,-3,4,35⟩,⟨0,-3,5,42⟩,⟨0,-3,6,36⟩,⟨0,-3,7,41⟩,⟨0,-3,8,37⟩,⟨0,-3,9,40⟩,⟨0,-3,10,38⟩,⟨0,-3,11,39⟩,⟨0,-2,0,32⟩,⟨0,-2,1,21⟩,⟨0,-2,2,22⟩,⟨0,-2,3,31⟩,⟨0,-2,4,23⟩,⟨0,-2,5,30⟩,⟨0,-2,6,24⟩,⟨0,-2,7,29⟩,⟨0,-2,8,25⟩,⟨0,-2,9,28⟩,⟨0,-2,10,26⟩,⟨0,-2,11,27⟩,⟨1,-4,0,56⟩,⟨1,-4,1,45⟩,⟨1,-4,2,46⟩,⟨1,-4,3,55⟩,⟨1,-4,4,47⟩,⟨1,-4,5,54⟩,⟨1,-4,6,48⟩,⟨1,-4,7,53⟩,⟨1,-4,8,49⟩,⟨1,-4,9,52⟩,⟨1,-4,10,50⟩,⟨1,-4,11,51⟩,⟨1,-3,0,44⟩,⟨1,-3,1,33⟩,⟨1,-3,2,34⟩,⟨1,-3,3,43⟩,⟨1,-3,4,35⟩,⟨1,-3,5,42⟩,⟨1,-3,6,36⟩,⟨1,-3,7,41⟩,⟨1,-3,8,37⟩,⟨1,-3,9,40⟩,⟨1,-3,10,38⟩,⟨1,-3,11,39⟩,⟨1,-2,0,32⟩,⟨1,-2,1,21⟩,⟨1,-2,2,22⟩,⟨1,-2,3,31⟩,⟨1,-2,4,23⟩,⟨1,-2,5,30⟩,⟨1,-2,6,24⟩,⟨1,-2,7,29⟩,⟨1,-2,8,25⟩,⟨1,-2,9,28⟩,⟨1,-2,10,26⟩,⟨1,-2,11,27⟩,⟨2,-4,0,56⟩,⟨2,-4,1,45⟩,⟨2,-4,2,46⟩,⟨2,-4,3,55⟩,⟨2,-4,4,47⟩,⟨2,-4,5,54⟩,⟨2,-4,6,48⟩,⟨2,-4,7,53⟩,⟨2,-4,8,49⟩,⟨2,-4,9,52⟩,⟨2,-4,10,50⟩,⟨2,-4,11,51⟩,⟨2,-3,0,44⟩,⟨2,-3,1,33⟩,⟨2,-3,2,34⟩,⟨2,-3,3,43⟩,⟨2,-3,4,35⟩,⟨2,-3,5,42⟩,⟨2,-3,6,36⟩,⟨2,-3,7,41⟩,⟨2,-3,8,37⟩,⟨2,-3,9,40⟩,⟨2,-3,10,38⟩,⟨2,-3,11,39⟩,⟨2,-2,0,32⟩,⟨2,-2,1,21⟩,⟨2,-2,2,22⟩,⟨2,-2,3,31⟩,⟨2,-2,4,23⟩,⟨2,-2,5,30⟩,⟨2,-2,6,24⟩,⟨2,-2,7,29⟩,⟨2,-2,8,25⟩,⟨2,-2,9,28⟩,⟨2,-2,10,26⟩,⟨2,-2,11,27⟩,⟨3,-4,0,56⟩,⟨3,-4,1,45⟩,⟨3,-4,2,46⟩,⟨3,-4,3,55⟩,⟨3,-4,4,47⟩,⟨3,-4,5,54⟩,⟨3,-4,6,48⟩,⟨3,-4,7,53⟩,⟨3,-4,8,49⟩,⟨3,-4,9,52⟩,⟨3,-4,10,50⟩,⟨3,-4,11,51⟩,⟨3,-3,0,44⟩,⟨3,-3,1,33⟩,⟨3,-3,2,34⟩,⟨3,-3,3,43⟩,⟨3,-3,4,35⟩,⟨3,-3,5,42⟩,⟨3,-3,6,36⟩,⟨3,-3,7,41⟩,⟨3,-3,8,37⟩,⟨3,-3,9,40⟩,⟨3,-3,10,38⟩,⟨3,-3,11,39⟩,⟨4,-3,0,44⟩,⟨4,-3,1,33⟩,⟨4,-3,2,34⟩,⟨4,-3,3,43⟩,⟨4,-3,4,35⟩,⟨4,-3,5,42⟩,⟨4,-3,6,36⟩,⟨4,-3,7,41⟩,⟨4,-3,8,37⟩,⟨4,-3,9,40⟩,⟨4,-3,10,38⟩,⟨4,-3,11,39⟩]⟩,
⟨0,0,0,0,0,[(0,-2,1),(2,4,1),(0,2,-2),(-2,-4,-2)],0,0,0,0,0,0,0,0,0,0,0,0,26167568515388553499646579725875082057467293313921169667314200591288872802635366858838156238589361666771569551039017604888021792316602096868801129380039828239541383535921494341641333130569262768046722903228272079760472873911386871849232057397757414200364669751420697617838547017731,3954174125091381895800690281134295346438473281575051460707,[⟨3,-1,0,20⟩,⟨3,-1,1,10⟩,⟨3,-1,2,11⟩,⟨3,-1,3,19⟩,⟨3,-1,4,12⟩,⟨3,-1,5,18⟩,⟨3,-1,6,13⟩,⟨3,-1,7,17⟩,⟨3,-1,8,14⟩,⟨3,-1,9,16⟩,⟨3,-1,10,15⟩,⟨3,-1,11,15⟩]⟩,
⟨1,4,-2,0,0,[(0,-2,3),(2,4,1),(-2,-4,-2)],0,-2,3,4,0,0,0,0,24,0,0,0,15816453170078371708206273144626896862685854460612437401242798716774400213210548033224467430338414304772277716757071516929157702055710293024789287782086011841886636870136420878905580801122715603383577966481765603590496606072074849618775318472674374895828539120456001134368102102425820014239458182407886530294953179488955422191020876254493239702265953983514443501995409224411344540422761577189658770155445865982624316772465335061027292425914014459038235608026872363871212291023039216907992549910887567265108341471617595205875381160095417970111513674965517813470278606106061423401654925956278806911499817155360419235667585967386848661682561801262135152552789835810396544374285004916570597764703302589325772596073028042235754818142733185321456897909839940524957077169102758477860742224835360357593233073420228954752760535495043647660895593531308498559848783731890225011920812746836607394363255058517960398804679578036806148578831812615721668705624210441667336251259602338207801049001175711293558188401964408368696820725683582779216367705322911486854497265357565230481559850169410749729244251184683784322952569801807604180578238468,987111068391026932327028267794528197857133319949443237922705394332449542832277460224035689975217084239858933299428686428609591767651591273446509783470935028736399274786624799855440564341929553903129298868298667846871476808473378916,[⟨5,-2,0,32⟩,⟨5,-2,1,22⟩,⟨5,-2,2,23⟩,⟨5,-2,3,31⟩,⟨5,-2,4,24⟩,⟨5,-2,5,30⟩,⟨5,-2,6,25⟩,⟨5,-2,7,29⟩,⟨5,-2,8,26⟩,⟨5,-2,9,28⟩,⟨5,-2,10,27⟩,⟨5,-2,11,27⟩,⟨7,-3,0,44⟩,⟨7,-3,1,34⟩,⟨7,-3,2,35⟩,⟨7,-3,3,43⟩,⟨7,-3,4,36⟩,⟨7,-3,5,42⟩,⟨7,-3,6,37⟩,⟨7,-3,7,41⟩,⟨7,-3,8,38⟩,⟨7,-3,9,40⟩,⟨7,-3,10,39⟩,⟨7,-3,11,39⟩]⟩,
⟨1,2,0,0,0,[(2,4,3),(0,-2,1),(0,2,-2)],2,4,3,4,0,0,0,0,2,0,0,0,5128533611752654325092997215256569305014200950737463862841448025925293677280937935982899214665385148382988359560202838861050548472626207078212893503041608044182379670014026025721361102314604610731598768753001663974133079662193223390167675941328557492093486315938776275138465931385280791845290521249823732235373340994225845392348258681962450162284787957606205210225787119094262513039888935000414229371664886603309360179887011696010857622527594811277799669572771426101402346797126268860448752678585365052686223131936227080177274698991300828617602168181480983724831615558442145381968832754726359387922618195711820841076689369941741194507780800458033415477608623381028210121765430276186260448559776341597301426379271671355130443585735245670083177144215338098974213791020501034861744185480290842418853080254140130113831280727680149546290957144396895526528178932760446508229744195666605971149182820194582379426661524665603420253514309701645308555671302768867150196865679619551795065604292801181966025737283850172637355090034580909462941728469211805637260500804674703064342228747822953140544342284091737480882552808681065256148148239,978322112686302819019167292326592624198982464265885220774278137002212949166853036163106678314598950574394334095991503485814318180622590553184047394117683484223381968895382507178860553300584211304605717879023631710288564468082344047,[⟨4,-1,0,20⟩,⟨4,-1,1,11⟩,⟨4,-1,2,12⟩,⟨4,-1,3,20⟩,⟨4,-1,4,13⟩,⟨4,-1,5,19⟩,⟨4,-1,6,14⟩,⟨4,-1,7,18⟩,⟨4,-1,8,15⟩,⟨4,-1,9,17⟩,⟨4,-1,10,16⟩,⟨4,-1,11,16⟩,⟨5,-1,0,21⟩,⟨5,-1,1,12⟩,⟨5,-1,2,13⟩,⟨5,-1,3,21⟩,⟨5,-1,4,14⟩,⟨5,-1,5,20⟩,⟨5,-1,6,15⟩,⟨5,-1,7,19⟩,⟨5,-1,8,16⟩,⟨5,-1,9,18⟩,⟨5,-1,10,17⟩,⟨5,-1,11,17⟩]⟩,
⟨2,4,-2,2,0,[(0,-2,3),(2,4,3)],0,-2,3,4,2,4,3,4,24,2,1,12,23335676732746520240013377595787241993601094890980756762914608575782539179916681466433409041527381204364386864929663891051180651043956076266083717611360876144352990469027164246117751955205853456789172490072201491728907502522169711714494316571351763036298713678713568158797301755719062124891009475972525631274958069215160574792632799587643167954145807766684711302910926071406967807794625402818186661521239371656346148199730990064843026281267350262138818840199144503015346212565459387628044023401878407899081685250877809443092083235514260758897242203307704577548912990628552038768188007006957454463545441821416302378578844257901412567986563828326166473548335788999147997459099752084302882139901081252257201767359610894263586044990209585508777818566773277929946337061453792178848995594537619935200444675105943268467342823203001205544068959941644927904550112946579174952808329215444030043284073662027766579238421504348107530473034120585431237988187257601536358882086811472326319057267568463861204157975596808493405627765464646316664837130287296232395004344771358145718778795026342517550757180600738109985167474100719584184892037399531119076591872895873337874931350952876791409499498462537861359225109170754248123006479208816583412613580297112073933031844925661656055837526833515032911379895484035440941272750739523617905198204889262719842062161738985968803337623419552317294677231528276240423214556761542270969950532829667383751077933626587667271964991300952208431503971352328533882273788362650561138588780815690810136951620227920365209955459695992438641899520469419640671363154959499543792800336398206888121435261418898456632851904272278283873051331049421475639164805945377615347586086848525790106951923289255902972311715010897713973621146033554996757290150350214626234345018348760064076244963101486501055053824918084399472701933020864875243829288653256347571578358634942457256352790933923364861391647356185255544940333327346909092720729595527255652788527938652419421483350072645846255412260024030639489871729907847792769571022060055832008665146127180162051873364435619158404229329908841053482730761929695877967785555742009106066474015119817621159463377039918054754198679419159335143031175826040114725789080635717668244502818301673734720541972634891774512786191953624766852364319336177455258125469142204961713560934999852505416081918656987120130046162772611102902573378194038710602598149064738254954398897102914078146820619651565564477753312947166919378283595031767859756981867273532546411141220031627301424129887440808788023902484316471444687949486767679329559778805475229067570752227278134187429844456260099543743996781207627815014628204716116628999483864649006246146847605288419576277286815203195458342299336848191397598174709138258293628120601835364115282624752456875022810177326351382204495284292454841129125068367743048030475350367642199223429001666895186129653240982840021751854737180696457222914826433062470482184029997432033431960613388037763101532104488855658386236104587909031964102192006866066451648944618137582918420586367644659717862448276121711411527219510479539067103440085223986049868266504465412501790288188114214710313634153367061701553964213858437244123624496761432539272154059281902586800365983126060402844153780988108058116421049209056599752613837913388691008720483704038650200492374437334535529778864515489791118024022107342842261872125038130607360026329077688708671444122674628796307161872415490505763628147781673144357878645219637110601560735621714831643944174890917109806842310554341271858071997755398361684561836349636025266546321085095142748489586150775884714393993846630589943938286680609450921677298970046537716600481853577156848517829319442089480547749489634120235781881005179404152992378622982513949121196749091775346960569153321293913275418220257194938643684573182943439667843721783448015359793944300478857147617395114143503089134103259591767784955646283036220417438563805471418279167809030513929046431326575014852987060486026294503575693453586341893796905570928394914673925558146457273999993994672076541199234386474206433260228609341113519741216747500986028640846983158581745438841208604653078196240252812754453543154246857854402700564058789668770425508718085244619936929847417811761732571549604198078497764794530089903732062867667092119922268463655490483026266530092165768818128373738102426886007829731026598928588270708034410071945128848580740250605630528986295812495839949355185718900186603780266478659980138572958138183418586478541595758558989764249507030352412776312471568,3729104841706456944682515157229413793947210294113834679511741366497183209325654712300132287991354317889298347130047050940589598400801012681598982411713200310718469762796378067232328482414244298088644848765698583582041764783708707775443078875790004038311138504923307426754773522005184482626039417887912943718571279544473938427567247390928116136282561059566002839072020818691543794872335631632945505911498777958176485512411635963425497423083385395025528222830747174455585385039835597472594284192947581730299280088190513937214965869479920217016658407316970631310388914155990072429586137445961146586087439833625840877863971634005380590206266552060264537581350925854615612596654985482913927014635768217746673881768654587623305088762757931172988305789472311400842220923537358879196519110867948764582917909863634645172612249242930559968044277627027611688695664460605427973467229691756467196370793772180945604667583961635049295577200,[⟨6,-2,0,32⟩,⟨6,-2,1,23⟩,⟨6,-2,2,24⟩,⟨6,-2,3,32⟩,⟨6,-2,4,25⟩,⟨6,-2,5,31⟩,⟨6,-2,6,26⟩,⟨6,-2,7,30⟩,⟨6,-2,8,27⟩,⟨6,-2,9,29⟩,⟨6,-2,10,28⟩,⟨6,-2,11,28⟩,⟨7,-2,0,33⟩,⟨7,-2,1,24⟩,⟨7,-2,2,25⟩,⟨7,-2,3,33⟩,⟨7,-2,4,26⟩,⟨7,-2,5,32⟩,⟨7,-2,6,27⟩,⟨7,-2,7,31⟩,⟨7,-2,8,28⟩,⟨7,-2,9,30⟩,⟨7,-2,10,29⟩,⟨7,-2,11,29⟩,⟨8,-3,0,44⟩,⟨8,-3,1,35⟩,⟨8,-3,2,36⟩,⟨8,-3,3,44⟩,⟨8,-3,4,37⟩,⟨8,-3,5,43⟩,⟨8,-3,6,38⟩,⟨8,-3,7,42⟩,⟨8,-3,8,39⟩,⟨8,-3,9,41⟩,⟨8,-3,10,40⟩,⟨8,-3,11,40⟩,⟨9,-3,0,45⟩,⟨9,-3,1,36⟩,⟨9,-3,2,37⟩,⟨9,-3,3,45⟩,⟨9,-3,4,38⟩,⟨9,-3,5,44⟩,⟨9,-3,6,39⟩,⟨9,-3,7,43⟩,⟨9,-3,8,40⟩,⟨9,-3,9,42⟩,⟨9,-3,10,41⟩,⟨9,-3,11,41⟩]⟩,
⟨2,2,0,1,1,[(1,-1,1),(0,2,1)],1,-1,1,2,0,2,1,2,2,12,6,1,587008669778970325939009996739605855461679420133728989397161771586903263244911018793824361179264218012412722555686311511361784275848579026094056442350464106112855745554042290829936691245496635434601927371305450892788771555657771579144259028351764756423092372538001661133243011642903677225508744681036538503948326662435165940450124419092537238877581622585704554544272177885565183947529389530747851657427624910177169145698369264478987674757673503172705209783622863151188517578320245679901222476937409829674327377724369561864378980196181709340039677664429313203078734861435988476381118043433788573468497848217874305620724922803740658925197194541397848105702944292739669260667462426381887608428677871683789117545049611652185156033800098482076956345483294520578530566143980410116115326125038783082820094162433817483512023537986639018209929303167503692127897405436105036918243961842435199474888001515980099147553992749758599136591534526103541296332700722451788089993794243601308898947275386607820029818097934451463207614566749887623760695231615759639919357794553731110283906766883076247876868996649189685344735478205055008443269822847925905324538150142895232007809155847479560229018857769156519223853418404619330059489565923294514955828787589445263479576967084089292888243236236953542444077488134331601808274397614973224401131354028410159772005297113897073674000886855601013249017668310207080777667389889262089722793746155259298573389601415586867564966037089835910877810889151144208703764766951147788240790510109253885733131381049618932456538605710339831574727402656796918737520269778650375348074701541983831383693116431700422022825324172897232393926768219473604409441762823185166036809317880157610203532663103610607897202286402350401673882766121396439876691541203419677595345159605392246873110577530931117525746942253510476058683903767481285903856378272020938797717889538695819082637792690395465300840842187231739810067746616544053364507590967530964716564629125419132926228555953982828324820400981129023451485478920397254561358404980606358386863797169462601029625785325335753739957622110772748104308650393952254262628316747549290698340476293854484093345865981846799927113157874447102988095032529496738479960871481669685827852409778710582726581714551466778631,1216465759066348559795851746834130764887625508768503903790244880063734184875019545886374446697209661297982409818248757610206649805830850996432353404746266282547443223337599404695374121153892339623109446200209415086345415929506945486072316918349863658863163986983011632430611932185698211940447093908306246442525248235204318620533520066152404530785494579694515954249044096853265017043341050890597140489953631200553187477105840201618210830348506633078039318052937735,[⟨2,1,0,6⟩,⟨2,1,1,16⟩,⟨2,1,2,15⟩,⟨2,1,3,8⟩,⟨2,1,4,14⟩,⟨2,1,5,9⟩,⟨2,1,6,13⟩,⟨2,1,7,10⟩,⟨2,1,8,12⟩,⟨2,1,9,11⟩,⟨2,1,10,12⟩,⟨2,1,11,11⟩,⟨3,1,0,7⟩,⟨3,1,1,17⟩,⟨3,1,2,16⟩,⟨3,1,3,9⟩,⟨3,1,4,15⟩,⟨3,1,5,10⟩,⟨3,1,6,14⟩,⟨3,1,7,11⟩,⟨3,1,8,13⟩,⟨3,1,9,12⟩,⟨3,1,10,13⟩,⟨3,1,11,12⟩]⟩,
⟨0,0,0,0,0,[(1,2,1),(-1,1,1),(-1,-2,-1),(1,-1,-2)],0,0,0,0,0,0,0,0,0,0,0,0,26451237765295551410752806646031706183974703652036562966426880361215514431326068108784236926982921769456893962120440011130635822359515457979864531458652706655383654399575293016001608351259786487912164352385450339354916415358272032928809004600883120063957818132505957917728029450248,2383450152028029173489659315200062046095021798015110479893,[⟨-1,1,0,5⟩,⟨-1,1,1,15⟩,⟨-1,1,2,14⟩,⟨-1,1,3,5⟩,⟨-1,1,4,13⟩,⟨-1,1,5,6⟩,⟨-1,1,6,12⟩,⟨-1,1,7,7⟩,⟨-1,1,8,11⟩,⟨-1,1,9,8⟩,⟨-1,1,10,10⟩,⟨-1,1,11,9⟩]⟩,
⟨1,1,1,0,0,[(1,2,2),(-1,1,1),(1,-1,-2)],1,2,2,3,0,0,0,0,12,0,0,0,5184127631512170272077673387275999419734229168700566472813991883523379261343741258363868827633782174424437785639976584456388349327817070818359773827712352423104175849150116142807266313719989818513570621170861937592560512243336701075962243040746227126611901323502208271196203471089156531503418939950535606562513601585821746640464946729027607544047064193903803185489819100989569607601055541619301222045001773436054604343422362533711333530515380034832791419371475281659193207874584977452864870736240128127210452781128574202335888724670453352546612396192089780739997424450096515640263864448210125844331830220777367133409529690445634558648285758887035773054778596957660279904554911489641007211654025713411378451993159228472453434951696823198098742732147866889849657873679361178887488025635402759607193315086151242522145020198119068041137455259278521549301687500897252653270937625855237443939218471460660369851590752942070309354357269604208735625212164956945399430171470436595058814611458790511675160569090223694830239970536358810186465313237302431324719705263197653497513942460044150782317087055812047230918905623020241228292857876,801832301320279354663739837108677523856276697373278552755475793808309105780339868318188144386080567095452943010478037286683392679153824372613224504327283567326038819947578463912003862509877939077744520646190861638259339450357579808,[⟨0,1,0,4⟩,⟨0,1,1,15⟩,⟨0,1,2,14⟩,⟨0,1,3,6⟩,⟨0,1,4,13⟩,⟨0,1,5,7⟩,⟨0,1,6,12⟩,⟨0,1,7,8⟩,⟨0,1,8,11⟩,⟨0,1,9,9⟩,⟨0,1,10,10⟩,⟨0,1,11,9⟩,⟨0,2,0,16⟩,⟨0,2,1,27⟩,⟨0,2,2,26⟩,⟨0,2,3,17⟩,⟨0,2,4,25⟩,⟨0,2,5,18⟩,⟨0,2,6,24⟩,⟨0,2,7,19⟩,⟨0,2,8,23⟩,⟨0,2,9,20⟩,⟨0,2,10,22⟩,⟨0,2,11,21⟩]⟩,
⟨1,-2,1,0,0,[(-1,1,3),(1,2,1),(-1,-2,-1)],-1,1,3,3,0,0,0,0,12,0,0,0,15447073909814243255080943230763848292866489360069976935946436489416125283998955889933185632779295412245278936077320616548061170435364143766198493718108996364108348631132114262795959897906193674951695218765642057681561279722138095161234378911957946320589943205612245744383091495168514862118390333486392991659235461334930309325748657433544121780250945024115734798162141001216648672986463595258546883012086400735363109584899956062060608995424652460510030620094587178273450515814290683306015495701054409972301162726550229631232514198684626112842560613513259995176969,14962360970535746476267585929510057232578459556904993687173445839166013704853916306750530944901783817430936057217047,[⟨-3,2,0,17⟩,⟨-3,2,1,27⟩,⟨-3,2,2,26⟩,⟨-3,2,3,17⟩,⟨-3,2,4,25⟩,⟨-3,2,5,18⟩,⟨-3,2,6,24⟩,⟨-3,2,7,19⟩,⟨-3,2,8,23⟩,⟨-3,2,9,20⟩,⟨-3,2,10,22⟩,⟨-3,2,11,21⟩]⟩,
⟨2,1,1,-2,1,[(1,2,2),(-1,1,3)],1,2,2,3,-1,1,3,3,12,12,1,1,136714994014038818697246460791868494507550202606971206484727471848370283709428824593136028928533357517030522768142703164946506153132203222142763497247907351916072765924799290009863833285335162637245066231638805182094105935129898312893642091337719227674747550601350955924548481531615588921350540709058230504206788431755157443525953505570122976408871669713865306918850595296069713864789467497201679828143575087775019976084942645118635993353904079003849301360670021232216861937493980978329229694232858172867735838568650323219957573194229566598056192605440238573169189708439693559948009967696459030980085571931423533665805787535526646985749094164179074597971613614043372182044893739045539610164607934934859968634604073845756503694616719238304950820282037351440115312827764931731496630191650081960855973808585045869686485871880909499323834540126753809688253488844059313899057137732027222160341665925683478872233140402628703899228436544899519486765365174063733256526858909648552855531646754923683459768913880514159794744443138116969847814956786277502257813699823147543409999307774822478434048366167809079309676086531748428607651992495431362446719965478390509508600543365925180716194031054315792428577554270990003337432445315610355739781927791553878650595348519799400376048654498186570517972338149730531960021278218434610869025532041601956580408113910175041226653111972881763592281925649178834251585982406336214409593221627883502523157749704112767489683326115385850708910830978015567985245440976924547009802078141536855442790398836970860446190966443699237838725280692675292756771479150920972181286079776581647601390574510029021494702728146993082871078168308634623177483318944293004343467422888831069846544808749872724862143855719073004819443754754488072892674999574068984024186513333148776724695036459159859035052430697143720870499837232929286902776673567820790296698261957056756454462667498370727429520418303471387976357408950305908279445703019582812022523956903085358150845175734200014497179237979961559173872647626895113552251100790669657394028954736372215132410240952852762948885622590293856027979752755776453919596162491309350448294599987212152324198641329468345684102244000132736274492190466964618000794694386499545975993341103061159739496461798320052946690917757994251617481153381388098692980647859278288147102025659502509535018970801991377698701259307405487435078260836878956183494202722261719463849032104715749820908276303700714465911121766389318912493274825804934394344186060346571251863642689767823660158186471772641486571017097056119033774403994751098501971653829392864630999065179885914007462083706844680878371683521084753717126719861332763079931265819110926466996210148569863186097913929589010668281724863714177308938154270720504544081799722828902919426953948002604720972185475294876973938014762641515175391330974876898697321305885608858130957958064040680280481111626163168524964437465949431611260848449969984860916197394183197911460469864141364958535144859157982375953080800748722086110603913027211357671981828268559464877967297283043988326391387318297013739772892044873924902969594447188825792523629123408891437220877814901708370982359382005155337060993067609363879529282800481144494645522281169620228549087234282152635882116722834091160382362162439845962825320720027576806373388870550120139364756543747461080680129606242725383104702364926650760402332355909675552624271382,1888813499929211593923980102175382450797495997215372630739754512163007044885043676093877088742125040149086127934186385683945358319869030544663060731844283134057860546203106928727131984952474632937939288104171230887865982160326227752720088995570191689338654099789636115496886540302348346578159800785248113299817803438278713075743839913948789202679004926995865328349059430054191029045946607641259738528582750575208974362811949399663171988165219879238805937454660850598232808381759695437900312080732735305934615708547694539342773187775882872824082225698545696708794384714997979616834374167045638142267861707968390039695704523698855939057375460453667924377521958991400646202860316132207898192707624,[⟨-2,2,0,16⟩,⟨-2,2,1,27⟩,⟨-2,2,2,26⟩,⟨-2,2,3,17⟩,⟨-2,2,4,25⟩,⟨-2,2,5,18⟩,⟨-2,2,6,24⟩,⟨-2,2,7,19⟩,⟨-2,2,8,23⟩,⟨-2,2,9,20⟩,⟨-2,2,10,22⟩,⟨-2,2,11,21⟩,⟨-2,3,0,28⟩,⟨-2,3,1,39⟩,⟨-2,3,2,38⟩,⟨-2,3,3,29⟩,⟨-2,3,4,37⟩,⟨-2,3,5,30⟩,⟨-2,3,6,36⟩,⟨-2,3,7,31⟩,⟨-2,3,8,35⟩,⟨-2,3,9,32⟩,⟨-2,3,10,34⟩,⟨-2,3,11,33⟩,⟨-1,2,0,16⟩,⟨-1,2,1,27⟩,⟨-1,2,2,26⟩,⟨-1,2,3,17⟩,⟨-1,2,4,25⟩,⟨-1,2,5,18⟩,⟨-1,2,6,24⟩,⟨-1,2,7,19⟩,⟨-1,2,8,23⟩,⟨-1,2,9,20⟩,⟨-1,2,10,22⟩,⟨-1,2,11,21⟩]⟩,
⟨0,0,0,0,0,[(0,2,1),(-1,-2,1),(0,-2,-2),(1,2,-1)],0,0,0,0,0,0,0,0,0,0,0,0,25532932919878098653204263098011032514314604103398942540973676028095545510536727714421810105673347671778727039840903907851362309795988778103318315832237962196796720362628915590338920941011787891299451401018467450082014058375770037964711655576205171038509619036727314228405589836186,2383821238985849769590558628164277943798020081963319689224,[⟨-3,1,0,7⟩,⟨-3,1,1,16⟩,⟨-3,1,2,15⟩,⟨-3,1,3,7⟩,⟨-3,1,4,14⟩,⟨-3,1,5,8⟩,⟨-3,1,6,13⟩,⟨-3,1,7,9⟩,⟨-3,1,8,12⟩,⟨-3,1,9,10⟩,⟨-3,1,10,11⟩,⟨-3,1,11,11⟩]⟩,
⟨1,-2,1,0,0,[(0,2,3),(-1,-2,1),(1,2,-1)],0,2,3,2,0,0,0,0,12,0,0,0,14870383405539301770784365914402499876981133306483877813243447085282955509729240067892931135228140000148542135931292242034538114826756439752230941515849166989239055877328326811387963056714489295326090399851489694775535898156847631946049138770919370891705576365992992048812657847683037471241911605424935578876062964835712563116048509174282731336581234504711442100305674807774812013788176722325322396905209888454678315675006528024991952049211082099689226845774316235344989893974867572889213297237385884762055149451337949360658458030713962010392492717745647947833755,14964164677608233987859935258472638335109347401158704107301989864595146491067646568834193977639449643597099250024457,[⟨-5,2,0,19⟩,⟨-5,2,1,28⟩,⟨-5,2,2,27⟩,⟨-5,2,3,19⟩,⟨-5,2,4,26⟩,⟨-5,2,5,20⟩,⟨-5,2,6,25⟩,⟨-5,2,7,21⟩,⟨-5,2,8,24⟩,⟨-5,2,9,22⟩,⟨-5,2,10,23⟩,⟨-5,2,11,23⟩]⟩,
⟨1,-2,0,0,0,[(-1,-2,2),(0,2,1),(0,-2,-2)],-1,-2,2,2,0,0,0,0,2,0,0,0,5253616404639415258487618197803790179297405802797028848580969452761852400359851350426192590297159910152700247433163853482594220456560117947318856509218472413836515029633173613742765662685321058799098663342336593140530023034116180491142668740410411885503437568077808451058825922797155102103514287200948404571044752504076614131912715301926303990297598564491819215875936304318700356113798555102973975107748914702720458839225991233102264989464601952871009170405036514326541106310060636161984024249478684374729300354233490961347243174701553887243616430318012173628202402928697373937510799590881919184634537816777861304204193008960566342096282606578266024051642445699544783279484494781342956648987134786106708467378969671451971462123598736546646265093357557221766720858257964798349145414128640027717315262558567134682556789860359223589645120021599045302487233264499879337196798496806384961430733027803664033222897634912116230754001590248450080497571429789986959803556208639153276296378734046283205175354092514398808019488531677967135595328041973047114903256377823384272189593373350262568375438853425489102425955146512415610769719706,598738723761649280276918918298876160880922548369371536767038639385310251643794352961432594443438840768456805180885321025924640297115265659646989230622846470192148211789376353835779689987090899326797192769925170908549669883666366874,[⟨-5,1,0,9⟩,⟨-5,1,1,18⟩,⟨-5,1,2,17⟩,⟨-5,1,3,9⟩,⟨-5,1,4,16⟩,⟨-5,1,5,10⟩,⟨-5,1,6,15⟩,⟨-5,1,7,11⟩,⟨-5,1,8,14⟩,⟨-5,1,9,12⟩,⟨-5,1,10,13⟩,⟨-5,1,11,13⟩,⟨-4,1,0,8⟩,⟨-4,1,1,17⟩,⟨-4,1,2,16⟩,⟨-4,1,3,8⟩,⟨-4,1,4,15⟩,⟨-4,1,5,9⟩,⟨-4,1,6,14⟩,⟨-4,1,7,10⟩,⟨-4,1,8,13⟩,⟨-4,1,9,11⟩,⟨-4,1,10,12⟩,⟨-4,1,11,12⟩]⟩,
⟨2,-2,1,-2,0,[(0,2,3),(-1,-2,2)],0,2,3,2,-1,-2,2,2,12,2,1,6,599666538621928658141358363744860181249078796581767939791835153415394492683254675704920629380776420862590101403999007724495195818358541823397564639706280245342218203626364442745926930609014385540341279733011753609203631036655247798717993491053871158518079772679704262654614244432195435033024189006572393269465024138996505068123333749446314961576298763778167067615027812307841350100350980244948519482603079872470934554198723292790107083583742110555987139288238679562057434495397412240570069062506386038000387366683078824638206949111851913609575145138728767151502837889501460733367843319826406003348181310996821068675429268062039047816811440847192054713969951374481049254198836713227311704740995948219834303134887586384219075649253746060141390808906525370378436828592387779819677586506456152724129018712970979963714701001690839130867671574678448945794023945656377294431426126369256525578446162834168789282626199448789495933618328995835950722175707406600934387152185882434801442850111455039049949981780605114418785414402231157203030204910939615613166453563808091828712703102556763061369800503326019597281986084282992478917253952251089117747216991761968242375915777315123709675776438508867731115236293080032416570744124658022542652368589000621350308893533681001703667378382538694905606836193235156412147678136744996435088761056576432288272247975742509637042014791087266572528408568420882642901769148596919707819501246402187567069289361266701939090899991308373214963307209675596991916186272962019948498841440655024782991048004309314518001780006066005220792174533933917377498777980326102853437658908036127932978018114848605692319123561836740644042740187242716809337640993284536691165423082009072383516264145599195292192665938023051168395258748624916366164531561479628474649009689784362223570247172343267956895418185448984238154569541130865040841064606859268395383577949940513887968966725987956891535793634177638661604670130070164680234122066159384983891709549238210472605551876911802986326234357948440274722946241670042124090502710263658339845031507266616483097934214470827208155483497708027657814074372742191542355234522285863718867269493862465489838522388435690637239659404122196727841066253133113444968316013144110692318555972172527392735799405051261444507,929589480284261824601297932328325721853090534665808136054300776561598068332788599988989339037888288304567319020464536029156564311667256067933181583401398041891825386050558278402296509505055180002881885876454698445716127898871444354056605974164143911090572060947644165335494352950560383700377632162994358314478121183413330618878954575724664199110812706144661049666925775985563708999556904478879934115569582594786254480683438132148167423474321080726921098934550939,[⟨-7,2,0,21⟩,⟨-7,2,1,30⟩,⟨-7,2,2,29⟩,⟨-7,2,3,21⟩,⟨-7,2,4,28⟩,⟨-7,2,5,22⟩,⟨-7,2,6,27⟩,⟨-7,2,7,23⟩,⟨-7,2,8,26⟩,⟨-7,2,9,24⟩,⟨-7,2,10,25⟩,⟨-7,2,11,25⟩,⟨-6,2,0,20⟩,⟨-6,2,1,29⟩,⟨-6,2,2,28⟩,⟨-6,2,3,20⟩,⟨-6,2,4,27⟩,⟨-6,2,5,21⟩,⟨-6,2,6,26⟩,⟨-6,2,7,22⟩,⟨-6,2,8,25⟩,⟨-6,2,9,23⟩,⟨-6,2,10,24⟩,⟨-6,2,11,24⟩]⟩,
⟨0,0,0,0,0,[(-2,2,1),(0,-2,1),(2,-2,-2),(0,2,-2)],0,0,0,0,0,0,0,0,0,0,0,0,25036613449050656536024400935960925668398751321855223968019778832749451230512282399487495116360537551445113274267635691882419328365865987892517922645857690414697960350601992223909859427559472812805028666482381015325449402441349966719666710378174252578264216551135426226762689814941,3171918939368503728384373909987704903788111767161954501117,[⟨-2,-1,0,20⟩,⟨-2,-1,1,10⟩,⟨-2,-1,2,11⟩,⟨-2,-1,3,19⟩,⟨-2,-1,4,12⟩,⟨-2,-1,5,18⟩,⟨-2,-1,6,13⟩,⟨-2,-1,7,17⟩,⟨-2,-1,8,14⟩,⟨-2,-1,9,16⟩,⟨-2,-1,10,14⟩,⟨-2,-1,11,15⟩]⟩,
⟨1,-2,0,0,0,[(-2,2,3),(0,-2,1),(0,2,-2)],-2,2,3,4,0,0,0,0,2,0,0,0,5295313496239787906399924401064167747771165537702352660594722328140925426581145378327378330944386675884961445359240307892406589038060973332761323806818977145051422440551116842001075142072407808033734877083938192255435466209620962022083207116517551707164380510440112772469754462399977033765861977627949123823284963717944982770073175711735959979744251959995186593916425416608123690600015723454117666499869496203583512979231880866146797096553036793079074882919742851138261953469097396135559549579447880370918385782061869125066216804759609666870084892756448339140703567953933291991290179617603833952153001364279345154326873895497715540956483025441404972342282710483113063123149739452568556280097314744660636181592533311746992200141981780147020255403686185793575820244089944962210673265476031509972156017447333230840780641831953129519190464771637402254922956544418584882229376565968030282788923927993956722079292219847843632786303115920860597905386704678188283174776863002802316366724289990373020498458163944288702599549262341409327270250964716892012507376109102435185610496989347750781819763847069742998184172782390401909598167453,793635593301944251351485031399320506430493111205855709290826035152001174283585749954584196717239776074394893796114138517522396353877921980983493185053254138511255558143270348075600260070731442851166937166674356274542856823759503773,[⟨-4,-1,0,22⟩,⟨-4,-1,1,12⟩,⟨-4,-1,2,13⟩,⟨-4,-1,3,20⟩,⟨-4,-1,4,14⟩,⟨-4,-1,5,19⟩,⟨-4,-1,6,15⟩,⟨-4,-1,7,18⟩,⟨-4,-1,8,16⟩,⟨-4,-1,9,17⟩,⟨-4,-1,10,16⟩,⟨-4,-1,11,17⟩,⟨-3,-1,0,21⟩,⟨-3,-1,1,11⟩,⟨-3,-1,2,12⟩,⟨-3,-1,3,19⟩,⟨-3,-1,4,13⟩,⟨-3,-1,5,18⟩,⟨-3,-1,6,14⟩,⟨-3,-1,7,17⟩,⟨-3,-1,8,15⟩,⟨-3,-1,9,16⟩,⟨-3,-1,10,15⟩,⟨-3,-1,11,16⟩]⟩,
⟨1,-2,-2,0,0,[(0,-2,3),(-2,2,1),(2,-2,-2)],0,-2,3,4,0,0,0,0,24,0,0,0,10257067388566608914371911687855805041440235552401521277229994754080091169254374989281554919270660240197759590117053011666108663203342859482274605965425070273855159545787123498671149433733775640446703858718886398558166314367723802156780044165379511877869590785500196374456564800244744809192931722837495527901080945367677671002785628388552179879339917920541405003343035285599124233251711689198749826655652731946711675453145653106700546339961231829084817011531093700402240837642599591697518396295190714315549094819518124420503048169652193428599335916330605551583744772736738709962419969989057012556169968976126414446690989246643987285555196740061534508491238981718450796166354533441168849681875631816151533706485695076884593776707518867032172506295408417444212955076353182050403880220567482447739964325562676032901325160149012485035925650988091881403650081933228568883978052535706375440043333700608309818929508289885534589912322540312707743357223297360266685599959590712730506802800331372839001250767527004121126442149049264555859163465781887376348807970810375870017526449366940546200426744667344003371094780543397884299637416351,793659283211473287477660151481145528751655576437748587178873879438426390752903740199349602085065361581406965090340138967877178644085364306879981211583312999557016067868992135138919738484564642373913886957670876883282923654995706367,[⟨-4,-3,0,44⟩,⟨-4,-3,1,34⟩,⟨-4,-3,2,35⟩,⟨-4,-3,3,43⟩,⟨-4,-3,4,36⟩,⟨-4,-3,5,42⟩,⟨-4,-3,6,37⟩,⟨-4,-3,7,41⟩,⟨-4,-3,8,38⟩,⟨-4,-3,9,40⟩,⟨-4,-3,10,38⟩,⟨-4,-3,11,39⟩,⟨-3,-2,0,32⟩,⟨-3,-2,1,22⟩,⟨-3,-2,2,23⟩,⟨-3,-2,3,31⟩,⟨-3,-2,4,24⟩,⟨-3,-2,5,30⟩,⟨-3,-2,6,25⟩,⟨-3,-2,7,29⟩,⟨-3,-2,8,26⟩,⟨-3,-2,9,28⟩,⟨-3,-2,10,26⟩,⟨-3,-2,11,27⟩]⟩,
⟨2,-2,0,-2,-2,[(-2,2,3),(0,-2,3)],-2,2,3,4,0,-2,3,4,2,24,12,1,23601289406687388330282266391237165478545047669543592319518655224438745260040470549264276555572543724374710789079541400122654228008016201411697296439589339825029078976630368417760640781690845295223556816972366369191032710615382416433151828633797839473909018500617261641820073690764568397101924410609267074264182003082741182169314544213007413563972803648797318118748965386968025169764505234822661736005810973177680117415946072535350708034416499582316651461490798158466783786741914826461707485000358294472085798403502997375874164552396364141210823887549980869898859676163591092166754112943266844157841137819238684452291874341216531309167992687624590605148378847103270397004995302647655467928521411804567189872086406961453477185844803595763238237107130591053740227972275768106811133489148033601676842120254694840860196347850293888493446880175363963930528886109970233650696266929338534552545256597389253714583864815608097938572996953365036900158927749762851940646144803697171789892747882144119778741238017903245533327618559058164534049005079275233453893173247621414045726732534546122938109786898359110848698478993385695195630584822585845007127177719100879896128904714351731675230410988741693386503378668233682152488648358955726115621422005292574168318556807330745281178675550776660511749042729402182727529415322195172973339250118245810265550462000339013180041717366415752878396555737531969750561300697190396682586761981622839176756984114291007792106265343379165781296881699441647778263488458582424128034765184826156650824278289783308984592368526626777660576249732911314492616860285471757573442414215770472663657656975374501283843139280996602892933739039383933430530818185557603085368905869534264660442065812750910266362633957551554082881675872102476696410508029361533327511090026047905601543794012246451395786786683902931683772990424876723958100339549114237300515642923092245860418993160827186085081987992188186421192906137830639514793081596611771591931749059003338616999088711762205312985139167290971146314815266069641612151825907845956914613779927845758709411085875991138834542353798765332898765913155021507021551035942831094262378687241192793094101175024732884294458501630361653029345305567912546336443613217297889958959492322964150260946266775942782755850763810396624161364122124010044494843820668907058780696184451976692933586959467047880254808314239960867509367467662302554180984193618017558042328292698043707688543508892632757848170657497075382928539797958951685038742558147909687547466863785786610794530059296669055307582194884423949856215093115008513594849343197608668168343474571470496404323335133444039207292795530767811921095893741333193096067251477928941232338511904464151583291408831102292977000069022434854720316484919874066195599355760693290072363276687521227561187419066942772317540273176655474037783402962884500974540016883359310637533534871740067248728140195006388683682208066209051851277756198840381705165089865408662062644999642942292177808561651269971053014141330113897473804647692630836393641489416091190684908300484957679075343819753019888735449379581181814648727618246037120530810547842121502665528171940893702449527158766221064101303591121309855483445970289176947751604355992225885528361878976575172479026130904169385992242376279560902792673583738721447538985188081504930109221172387822912525055016686755400384812172402635853262998617258068353264974298629716547983147800891322675331876361928973818602862560291610410739283579171814668672727596847391311163622509360270377330082063190367560394522327690933449707656677023691790496983822078982240444085428965231251488374315727804613820133690458066433334906237438022257286462700697296219030778392934794781673099082854026477955653222180150608076625061071919573962289968429337341531991785996676159469781453740639435225549320370019878834523348625167457248906664517188712223450744277077136353610706504003302923218722679790451212527683590081248189532404112498619312913227617434609184207930236633465535453691657165283936743001137534391661532548351577150469022533387779878699561590843293867897773801418718391574713315940189399960866004597667294676647740797597159109639704985781748653884906170144288311221488811621799964029112468852880657302500363233517472260821500292792210767457524774006419624809910600389586616320633819970842030364095799144359618121553621365100244758520046525250280939833414183371296485247347932756756164895567861391919032728241069288170700109647738064608090524919540483988420264251245014411235849070560449970627160298193589363103,3038086626494603383986220085359624274420697264265383222120450730348062009951354725705581285255353397908209585384677321528542723294154023558000204166875319200189608172022064586562908825859243367347813006315658330702024217448655557308483171843461233650201748961627729672278288153854365598265343544204155337847389989933595564709208184935234993178138041419392486493200829567449972508582225252285148491961132127555034768160793765903407980764354821189082484075213088255691042356698372587916870487831691907708916954950983118120872245748597441070600031312536827043983911038357129198473685716656637020942884857352205293458017772362506600294041845456328050256762026196192403028309427254925278114453486936127374818976956439705735528322726202488574658173106141677733539350220212502562200145383174584709392798354753677978918386699182084432855626152825366150923339218679891629924387221142106367705175949201393562812458788286385297855283615,[⟨-6,-3,0,46⟩,⟨-6,-3,1,36⟩,⟨-6,-3,2,37⟩,⟨-6,-3,3,44⟩,⟨-6,-3,4,38⟩,⟨-6,-3,5,43⟩,⟨-6,-3,6,39⟩,⟨-6,-3,7,42⟩,⟨-6,-3,8,40⟩,⟨-6,-3,9,41⟩,⟨-6,-3,10,40⟩,⟨-6,-3,11,41⟩,⟨-5,-3,0,45⟩,⟨-5,-3,1,35⟩,⟨-5,-3,2,36⟩,⟨-5,-3,3,43⟩,⟨-5,-3,4,37⟩,⟨-5,-3,5,42⟩,⟨-5,-3,6,38⟩,⟨-5,-3,7,41⟩,⟨-5,-3,8,39⟩,⟨-5,-3,9,40⟩,⟨-5,-3,10,39⟩,⟨-5,-3,11,40⟩,⟨-5,-2,0,34⟩,⟨-5,-2,1,24⟩,⟨-5,-2,2,25⟩,⟨-5,-2,3,32⟩,⟨-5,-2,4,26⟩,⟨-5,-2,5,31⟩,⟨-5,-2,6,27⟩,⟨-5,-2,7,30⟩,⟨-5,-2,8,28⟩,⟨-5,-2,9,29⟩,⟨-5,-2,10,28⟩,⟨-5,-2,11,29⟩,⟨-4,-2,0,33⟩,⟨-4,-2,1,23⟩,⟨-4,-2,2,24⟩,⟨-4,-2,3,31⟩,⟨-4,-2,4,25⟩,⟨-4,-2,5,30⟩,⟨-4,-2,6,26⟩,⟨-4,-2,7,29⟩,⟨-4,-2,8,27⟩,⟨-4,-2,9,28⟩,⟨-4,-2,10,27⟩,⟨-4,-2,11,28⟩]⟩]

noncomputable def cfg : GalCert.Cfg 12 := ⟨adjL, (0, 0, 6), 24, regsData, 0, 6⟩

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
theorem hV : cfg.vbound 68 = true := by decide +kernel

def aZ : ℕ → ℤ
  | 0 => 1
  | n + 1 => ((GalCert.ball adjL (0, 0, 6) (n + 1)).card : ℤ) - (GalCert.ball adjL (0, 0, 6) n).card

theorem ha (n : ℕ) (hn : 1 ≤ n) : aZ n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact GalCert.Cfg.card_step hc k

set_option maxRecDepth 100000 in
def Avals : List ℕ := [1,4,9,14,19,23,27,31,35,40,45,50,54,58,63,68,73,77,81,85,89,94,99,104,108,112,117,122,127,131,135,139,143,148,153,158,162,166,171,176,181,185,189,193,197,202,207,212,216,220,225,230,235,239,243,247,251,256,261,266,270,274,279,284,289,293,297,301,305,310,315,320,324,328,333,338,343,347,351,355,359,364,369,374,378,382,387,392,397,401,405,409,413,418,423,428,432,436,441,446,451,455,459,463,467,472,477,482,486,490,495,500,505,509,513,517,521,526,531,536,540,544,549,554,559,563,567,571]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA0 : (List.range' 0 4).map cfg.Af = [1,4,9,14] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA1 : (List.range' 4 4).map cfg.Af = [19,23,27,31] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA2 : (List.range' 8 4).map cfg.Af = [35,40,45,50] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA3 : (List.range' 12 4).map cfg.Af = [54,58,63,68] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA4 : (List.range' 16 4).map cfg.Af = [73,77,81,85] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA5 : (List.range' 20 4).map cfg.Af = [89,94,99,104] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA6 : (List.range' 24 4).map cfg.Af = [108,112,117,122] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA7 : (List.range' 28 4).map cfg.Af = [127,131,135,139] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA8 : (List.range' 32 4).map cfg.Af = [143,148,153,158] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA9 : (List.range' 36 4).map cfg.Af = [162,166,171,176] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA10 : (List.range' 40 4).map cfg.Af = [181,185,189,193] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA11 : (List.range' 44 4).map cfg.Af = [197,202,207,212] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA12 : (List.range' 48 4).map cfg.Af = [216,220,225,230] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA13 : (List.range' 52 4).map cfg.Af = [235,239,243,247] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA14 : (List.range' 56 4).map cfg.Af = [251,256,261,266] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA15 : (List.range' 60 4).map cfg.Af = [270,274,279,284] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA16 : (List.range' 64 4).map cfg.Af = [289,293,297,301] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA17 : (List.range' 68 4).map cfg.Af = [305,310,315,320] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA18 : (List.range' 72 4).map cfg.Af = [324,328,333,338] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA19 : (List.range' 76 4).map cfg.Af = [343,347,351,355] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA20 : (List.range' 80 4).map cfg.Af = [359,364,369,374] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA21 : (List.range' 84 4).map cfg.Af = [378,382,387,392] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA22 : (List.range' 88 4).map cfg.Af = [397,401,405,409] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA23 : (List.range' 92 4).map cfg.Af = [413,418,423,428] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA24 : (List.range' 96 4).map cfg.Af = [432,436,441,446] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA25 : (List.range' 100 4).map cfg.Af = [451,455,459,463] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA26 : (List.range' 104 4).map cfg.Af = [467,472,477,482] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA27 : (List.range' 108 4).map cfg.Af = [486,490,495,500] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA28 : (List.range' 112 4).map cfg.Af = [505,509,513,517] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA29 : (List.range' 116 4).map cfg.Af = [521,526,531,536] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA30 : (List.range' 120 4).map cfg.Af = [540,544,549,554] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA31 : (List.range' 124 4).map cfg.Af = [559,563,567,571] := by decide +kernel

set_option maxRecDepth 100000 in
theorem hAv : (List.range 128).map cfg.Af = Avals := by
  rw [List.range_eq_range']
  exact GalCert.Cfg.rmap_app cfg.Af 0 4 124 hA0 (GalCert.Cfg.rmap_app cfg.Af 4 4 120 hA1 (GalCert.Cfg.rmap_app cfg.Af 8 4 116 hA2 (GalCert.Cfg.rmap_app cfg.Af 12 4 112 hA3 (GalCert.Cfg.rmap_app cfg.Af 16 4 108 hA4 (GalCert.Cfg.rmap_app cfg.Af 20 4 104 hA5 (GalCert.Cfg.rmap_app cfg.Af 24 4 100 hA6 (GalCert.Cfg.rmap_app cfg.Af 28 4 96 hA7 (GalCert.Cfg.rmap_app cfg.Af 32 4 92 hA8 (GalCert.Cfg.rmap_app cfg.Af 36 4 88 hA9 (GalCert.Cfg.rmap_app cfg.Af 40 4 84 hA10 (GalCert.Cfg.rmap_app cfg.Af 44 4 80 hA11 (GalCert.Cfg.rmap_app cfg.Af 48 4 76 hA12 (GalCert.Cfg.rmap_app cfg.Af 52 4 72 hA13 (GalCert.Cfg.rmap_app cfg.Af 56 4 68 hA14 (GalCert.Cfg.rmap_app cfg.Af 60 4 64 hA15 (GalCert.Cfg.rmap_app cfg.Af 64 4 60 hA16 (GalCert.Cfg.rmap_app cfg.Af 68 4 56 hA17 (GalCert.Cfg.rmap_app cfg.Af 72 4 52 hA18 (GalCert.Cfg.rmap_app cfg.Af 76 4 48 hA19 (GalCert.Cfg.rmap_app cfg.Af 80 4 44 hA20 (GalCert.Cfg.rmap_app cfg.Af 84 4 40 hA21 (GalCert.Cfg.rmap_app cfg.Af 88 4 36 hA22 (GalCert.Cfg.rmap_app cfg.Af 92 4 32 hA23 (GalCert.Cfg.rmap_app cfg.Af 96 4 28 hA24 (GalCert.Cfg.rmap_app cfg.Af 100 4 24 hA25 (GalCert.Cfg.rmap_app cfg.Af 104 4 20 hA26 (GalCert.Cfg.rmap_app cfg.Af 108 4 16 hA27 (GalCert.Cfg.rmap_app cfg.Af 112 4 12 hA28 (GalCert.Cfg.rmap_app cfg.Af 116 4 8 hA29 (GalCert.Cfg.rmap_app cfg.Af 120 4 4 hA30 (hA31)))))))))))))))))))))))))))))))

set_option maxHeartbeats 0 in
theorem hrec : ∀ k, (([(1, 11), (-3, 10), (4, 9), (-3, 8), (1, 7), (1, 5), (-3, 4), (4, 3), (-3, 2), (1, 1)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide)
    (GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 0 in
theorem hgfw : ∀ n < 68 + 2 * cfg.L, ((GalCert.csOf [1, -3, 4, -3, 1, 0, 1, -3, 4, -3, 1] 11).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem hsmall : ∀ n < 11, GalCert.conv aZ [1, -3, 4, -3, 1, 0, 1, -3, 4, -3, 1] n = ([1, 1, 1, 0, 2, -1, 2, 0, 1, 1, 1] : List ℤ).getD n 0 := by
  have e : aZ = fun n => if n = 0 then 1 else if n < 128 then (Avals.getD n 0 : ℤ) else (cfg.A n : ℤ) := by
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
theorem hgfZ : PowerSeries.mk aZ * (((X - 1) ^ 2 * (X ^ 2 + 1) * (X ^ 2 - X + 1) * (X ^ 4 - X ^ 2 + 1)) : PowerSeries ℤ) = (X ^ 10 + X ^ 9 + X ^ 8 + 2 * X ^ 6 - X ^ 5 + 2 * X ^ 4 + X ^ 2 + X + 1 : PowerSeries ℤ) := by
  have hD : (((X - 1) ^ 2 * (X ^ 2 + 1) * (X ^ 2 - X + 1) * (X ^ 4 - X ^ 2 + 1)) : PowerSeries ℤ) = GalCert.polyOf [1, -3, 4, -3, 1, 0, 1, -3, 4, -3, 1] := by
    simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
  have hP : (X ^ 10 + X ^ 9 + X ^ 8 + 2 * X ^ 6 - X ^ 5 + 2 * X ^ 4 + X ^ 2 + X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 1, 1, 0, 2, -1, 2, 0, 1, 1, 1] := by
    simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
  rw [hD, hP]
  exact GalCert.Cfg.gf_from hc hV aZ ha _ _ 11 (by decide) (by decide) hgfw hsmall

theorem hpx : SGBridge.pathOk adjL (0, 0, 6) [(1, 0, 6)] (1, 0, 6) = true := by decide +kernel

theorem hpy : SGBridge.pathOk adjL (0, 0, 6) [(0, 0, 4), (0, 0, 2), (0, 0, 1), (0, 1, 0), (-1, 1, 3), (-1, 1, 5), (-1, 1, 7), (-1, 1, 9), (-1, 1, 11), (-1, 1, 10), (0, 1, 8), (0, 1, 6)] (0, 1, 6) = true := by decide +kernel

def clsW : Fin 12 → (ℤ × ℤ) × List (ℤ × ℤ × Fin 12) := ![
  ((0, 1), [(0, 0, 4), (0, 0, 2), (0, 0, 1), (0, 1, 0)]),
  ((0, 0), [(0, 0, 4), (0, 0, 2), (0, 0, 1)]),
  ((0, 0), [(0, 0, 4), (0, 0, 2)]),
  ((-1, 1), [(0, 0, 4), (0, 0, 2), (0, 0, 1), (0, 1, 0), (-1, 1, 3)]),
  ((0, 0), [(0, 0, 4)]),
  ((-2, 0), [(0, 0, 8), (-1, 0, 10), (-1, 0, 11), (-2, 0, 9), (-2, 0, 7), (-2, 0, 5)]),
  ((0, 0), []),
  ((-2, 0), [(0, 0, 8), (-1, 0, 10), (-1, 0, 11), (-2, 0, 9), (-2, 0, 7)]),
  ((0, 0), [(0, 0, 8)]),
  ((-2, 0), [(0, 0, 8), (-1, 0, 10), (-1, 0, 11), (-2, 0, 9)]),
  ((-1, 0), [(0, 0, 8), (-1, 0, 10)]),
  ((-1, 0), [(0, 0, 8), (-1, 0, 10), (-1, 0, 11)])]

theorem hpc : ∀ i : Fin 12, SGBridge.pathOk adjL (0, 0, 6) (clsW i).2 ((clsW i).1.1, (clsW i).1.2, i) = true := by
  decide +kernel

theorem hconn : ∀ v, (SimpleGraph.fromRel (SGBridge.Rel E)).Reachable (0, 0, 6) v :=
  SGBridge.connected 6 (SGBridge.reach_of_path hadj _ _ _ hpx) (SGBridge.reach_of_path hadj _ _ _ hpy)
    (fun i => ⟨(clsW i).1, SGBridge.reach_of_path hadj _ _ _ (hpc i)⟩)

theorem hbr : ∀ n, (a n : ℤ) = aZ n
  | 0 => by
    have h := SGBridge.ncard_zero hadj hconn
    exact congrArg (fun k : ℕ => (k : ℤ)) h
  | k + 1 => SGBridge.ncard_succ hadj hconn k

end P313088

open PowerSeries OMA.S_oeis_a313088 in
theorem OMA.solution : type_of% @OMA.S_oeis_a313088.main := by
  refine ⟨?_, ?_⟩
  · have hm : PowerSeries.mk (fun n => (a n : ℚ)) = PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk P313088.aZ) := by
      ext n
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_map, PowerSeries.coeff_mk, ← P313088.hbr n]
      simp
    have hD : (((X - 1) ^ 2 * (X ^ 2 + 1) * (X ^ 2 - X + 1) * (X ^ 4 - X ^ 2 + 1)) : PowerSeries ℚ) = PowerSeries.map (Int.castRingHom ℚ) (((X - 1) ^ 2 * (X ^ 2 + 1) * (X ^ 2 - X + 1) * (X ^ 4 - X ^ 2 + 1)) : PowerSeries ℤ) := by
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, PowerSeries.map_X, map_one, map_ofNat]
    have hN : (X ^ 10 + X ^ 9 + X ^ 8 + 2 * X ^ 6 - X ^ 5 + 2 * X ^ 4 + X ^ 2 + X + 1 : PowerSeries ℚ) = PowerSeries.map (Int.castRingHom ℚ) (X ^ 10 + X ^ 9 + X ^ 8 + 2 * X ^ 6 - X ^ 5 + 2 * X ^ 4 + X ^ 2 + X + 1 : PowerSeries ℤ) := by
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, PowerSeries.map_X, map_one, map_ofNat]
    rw [hm, hD, hN, ← map_mul, P313088.hgfZ]
  · intro n hn
    rw [P313088.hbr n, P313088.hbr (n - 1), P313088.hbr (n - 2), P313088.hbr (n - 3), P313088.hbr (n - 4), P313088.hbr (n - 6), P313088.hbr (n - 7), P313088.hbr (n - 8), P313088.hbr (n - 9), P313088.hbr (n - 10)]
    exact P313088.hrecZ n hn
