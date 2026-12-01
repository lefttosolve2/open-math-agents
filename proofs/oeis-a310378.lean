import OMAStatements.S_oeis_a310378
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


namespace P310378
open OMA.S_oeis_a310378

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 11) := [
⟨0,0,0,0,0,[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)],0,0,0,0,0,0,0,0,0,0,0,0,6817875915307256217283245585118976409363948545140650339916503148723048075940375452097511019354780441812302863948858613844682415927734149087400573189910034328991908295512792853208704810576830808891652101146856243562,36339520535335084507696605597058099567283228991553536,[⟨0,0,0,0⟩,⟨0,0,1,1⟩,⟨0,0,2,10⟩,⟨0,0,3,2⟩,⟨0,0,4,9⟩,⟨0,0,5,3⟩,⟨0,0,6,8⟩,⟨0,0,7,4⟩,⟨0,0,8,7⟩,⟨0,0,9,5⟩,⟨0,0,10,6⟩]⟩,
⟨1,-2,-1,0,0,[(1,-2,0),(-1,2,0),(-2,-1,5)],-2,-1,5,5,0,0,0,0,11,0,0,0,1207816468885128821699632447093771324248636547914001985702787735920249911252729796950436386572423420506818843281260966425284337337227988639341070506158649582048053865970475146142263651235274507557851719318716659031840506888116559298024846589539723450850492158108926637313883170211967528447946849960896738005489510189023710228975252338722989718119950231069683580412135625060073488729294975180796947845782720455301723053423498092927,2329510061683036988834790362193138894099783170006059542125061740381696406025729484737754716389167687876641,[⟨-2,-1,0,11⟩,⟨-2,-1,1,10⟩,⟨-2,-1,2,3⟩,⟨-2,-1,3,9⟩,⟨-2,-1,4,3⟩,⟨-2,-1,5,8⟩,⟨-2,-1,6,4⟩,⟨-2,-1,7,7⟩,⟨-2,-1,8,5⟩,⟨-2,-1,9,7⟩,⟨-2,-1,10,6⟩]⟩,
⟨0,0,0,0,0,[(1,2,0),(-1,-2,0),(2,-1,1),(-2,1,-5)],0,0,0,0,0,0,0,0,0,0,0,0,7070367576073728247653418140752461979595500304690185685100106516166373676711787284119214429931690323500859399715664421371888161951602629100131179950091908126665911756880556020476751669583514045845533230326044541646,49314741440882008413175169408538839822689498360070178,[⟨2,-1,0,11⟩,⟨2,-1,1,10⟩,⟨2,-1,2,3⟩,⟨2,-1,3,10⟩,⟨2,-1,4,4⟩,⟨2,-1,5,9⟩,⟨2,-1,6,5⟩,⟨2,-1,7,8⟩,⟨2,-1,8,6⟩,⟨2,-1,9,7⟩,⟨2,-1,10,6⟩]⟩,
⟨1,4,-2,0,0,[(1,2,0),(-1,-2,0),(2,-1,10)],2,-1,10,10,0,0,0,0,22,0,0,0,74245458665315075391699305203351655842001049393684357746416518978970565221448037142281919602493317057409935810695776820891967408373990740266569717320560790820126370688480635496477558597160910727427718864691876523435076811296543692250288493449951860113137356760252564575791444838138549591853091022626503255823828459113596375372784803468603920817046327869029654599916325967029198802764791164340831153837383893777945629944111979667630760921085202751919129143097742700999596971670650524193385529237728966934361176007120394225373360349181643352516279475623224226996866031242827995705005096284214255914164189018286268891856119358879545200719234745175149750016138906672023049840527385343944936285919194371817823327942277451379202878506812862496571953821248959669000658356312715736058814760090354022793387979208640148292014393397967721763919869705393706752588350605038,43332571747026025164071874849207770221556714380814634194583344229001242019627065164947009393641542059919822440252131078661350086411574103299478227085239872905260006847938001528193494143175064180933330326863953955,[⟨4,-2,0,22⟩,⟨4,-2,1,21⟩,⟨4,-2,2,14⟩,⟨4,-2,3,21⟩,⟨4,-2,4,15⟩,⟨4,-2,5,20⟩,⟨4,-2,6,16⟩,⟨4,-2,7,19⟩,⟨4,-2,8,17⟩,⟨4,-2,9,18⟩,⟨4,-2,10,17⟩,⟨6,-3,0,33⟩,⟨6,-3,1,32⟩,⟨6,-3,2,25⟩,⟨6,-3,3,32⟩,⟨6,-3,4,26⟩,⟨6,-3,5,31⟩,⟨6,-3,6,27⟩,⟨6,-3,7,30⟩,⟨6,-3,8,28⟩,⟨6,-3,9,29⟩,⟨6,-3,10,28⟩]⟩,
⟨0,0,0,0,0,[(0,1,0),(0,-1,0),(1,0,1),(-1,0,-2)],0,0,0,0,0,0,0,0,0,0,0,0,1178941529647303367578601749059614383054711843906639817044004382056186765821652563683325522916946695690213283898467615073718682413376543019400319311349892261574857881070824079194348233297649250512718711419845407497539054138803473522480150990518326437831197165465790330652485624484381811623067649297884268837111995740873649029134540185694561309738258770863053769360292328835781699985429158947036366716081465867427594716053577515008,4632422542846962348759943788565481745137081043505220432283843142399941349571871651918440152044023979204608,[⟨1,0,0,1⟩,⟨1,0,1,2⟩,⟨1,0,2,10⟩,⟨1,0,3,3⟩,⟨1,0,4,9⟩,⟨1,0,5,4⟩,⟨1,0,6,8⟩,⟨1,0,7,5⟩,⟨1,0,8,7⟩,⟨1,0,9,5⟩,⟨1,0,10,6⟩,⟨2,0,0,2⟩,⟨2,0,1,3⟩,⟨2,0,2,10⟩,⟨2,0,3,4⟩,⟨2,0,4,10⟩,⟨2,0,5,5⟩,⟨2,0,6,9⟩,⟨2,0,7,6⟩,⟨2,0,8,8⟩,⟨2,0,9,6⟩,⟨2,0,10,7⟩]⟩,
⟨1,2,0,0,0,[(0,1,0),(0,-1,0),(1,0,3)],1,0,3,2,0,0,0,0,2,0,0,0,35021443315330772618255927318772518138910185755738329554019695955441271602563319269407534961267876810141672275021802389750070499811755626492831561844822546462536562182713441097729900791944780525588831827519727292183788316009673656978459953713771272443380245477093670980493865877732093962632505219512924613388448044803372480291247244697537941151765687619173538712124347384394618884197535350506789375332051652813012696515038180382115102062637959751356329727007597716545905581687873873256417269246671578557156925763902997117447428550181612108644087025525839020345584853842872143277280658653617943763319544771797596411741150370131164376878478180023623773520849956578023149039019858197731882547700049590485135600681232299967231110933585872085004719326137634346982408861078103162635563761254827932859678839857904892632818075902188115287050332445927450959833385967972,42499104878876386974494473429019828892883496512389114985230488844166370338592818198238602314620353097394062877779913422304420221570025473019958766093760991357385074913105111854570500488691232341927012237073277284,[⟨3,0,0,3⟩,⟨3,0,1,4⟩,⟨3,0,2,11⟩,⟨3,0,3,5⟩,⟨3,0,4,11⟩,⟨3,0,5,6⟩,⟨3,0,6,10⟩,⟨3,0,7,7⟩,⟨3,0,8,9⟩,⟨3,0,9,7⟩,⟨3,0,10,8⟩,⟨4,0,0,4⟩,⟨4,0,1,5⟩,⟨4,0,2,12⟩,⟨4,0,3,6⟩,⟨4,0,4,12⟩,⟨4,0,5,7⟩,⟨4,0,6,11⟩,⟨4,0,7,8⟩,⟨4,0,8,10⟩,⟨4,0,9,8⟩,⟨4,0,10,9⟩]⟩,
⟨0,0,0,0,0,[(-1,2,0),(1,-2,0),(2,1,1),(-2,-1,-5)],0,0,0,0,0,0,0,0,0,0,0,0,7154540025428984687691071636162826694431103659144904693306488167409240277791886745126764662363010080828544727019897160887973810892817981381868865183480615330587477235181351298175432900263686497321963626171376893976,36348282007509234547210988025200118314947720881004964,[⟨2,1,0,11⟩,⟨2,1,1,12⟩,⟨2,1,2,21⟩,⟨2,1,3,13⟩,⟨2,1,4,20⟩,⟨2,1,5,14⟩,⟨2,1,6,19⟩,⟨2,1,7,15⟩,⟨2,1,8,18⟩,⟨2,1,9,16⟩,⟨2,1,10,17⟩]⟩,
⟨1,4,2,0,0,[(-1,2,0),(1,-2,0),(2,1,10)],2,1,10,10,0,0,0,0,22,0,0,0,74784250091424724529955487641496000217332726864510235036870774319336177166163998197265921720421500992600145470939886936360156769389513696760501588240711165159236653205633567803134519133725450686848309713719554877259767686811578913689673028784313285676813816464775048326454835343493141838994089071776640375845644918888138292059701465911048476304782522348048936737390446481374803125654201861283317623516064523054003701143751733135357515531130882561501997587317657102152525586155043790842078780943923259442770378267169838271611162241919571807527268462316770308279759696666915986300240532039519927397048166561968002921657815612795290631687097099768517508607329411735242819342020246542926467814880191478923542651741935720541722836552917289604536710487349452458431971890742570167957901166947952947635105769225144433937197453687781802551575275941088995171855552676216,32392195401980346228080535108348352995019837953318509174419190647379893917609996401608773382283726552443968666152620987015134984029531335640921377266191012508442911781414609549763715513797195716308032704023584853,[⟨4,2,0,22⟩,⟨4,2,1,23⟩,⟨4,2,2,32⟩,⟨4,2,3,24⟩,⟨4,2,4,31⟩,⟨4,2,5,25⟩,⟨4,2,6,30⟩,⟨4,2,7,26⟩,⟨4,2,8,29⟩,⟨4,2,9,27⟩,⟨4,2,10,28⟩,⟨6,3,0,33⟩,⟨6,3,1,34⟩,⟨6,3,2,43⟩,⟨6,3,3,35⟩,⟨6,3,4,42⟩,⟨6,3,5,36⟩,⟨6,3,6,41⟩,⟨6,3,7,37⟩,⟨6,3,8,40⟩,⟨6,3,9,38⟩,⟨6,3,10,39⟩]⟩,
⟨0,0,0,0,0,[(-1,-2,0),(1,2,0),(-2,1,1),(2,-1,-5)],0,0,0,0,0,0,0,0,0,0,0,0,14666019230318700307425858346485935436134199281687365077907749070450774444384429763592275752660428643383654341903834288864319660825445400460863700059930924568271292876056321602950035731784535315397706842663870349339,36351205077686812523757858872212204767163529153765450,[⟨-2,1,0,11⟩,⟨-2,1,1,12⟩,⟨-2,1,2,21⟩,⟨-2,1,3,13⟩,⟨-2,1,4,20⟩,⟨-2,1,5,14⟩,⟨-2,1,6,19⟩,⟨-2,1,7,15⟩,⟨-2,1,8,18⟩,⟨-2,1,9,16⟩,⟨-2,1,10,17⟩]⟩,
⟨1,-4,2,0,0,[(-1,-2,0),(1,2,0),(-2,1,10)],-2,1,10,10,0,0,0,0,22,0,0,0,37176609000500686177081577064677961856974582192056348758515236625043956403894340529853007757591730095059357784806287834961433434028078198546360525781209289458580199595761188854891476454902459017313221663208787579130251225476863303550269707009495518452849101154007824139462422433066661800133857096920396610007420352753724586446128958168859678323770154892194765353496267358590693367719624482654305980392171697200671517847861210255916367398279738393941197499434023628349587523617509384009693221297876988627429285535111402386772584291188886390627547755950789520412998372391559789791518013475980282133309544864138278991702273048864040452255688386531731049167437221640459649320258312176128932867669839703170460449719648287159076909406622994971791591130808084944561764269132069351341210751888470017534994354821907412765780123826196370513475196773953696732749941145628,32394763867011037716880526022948674398518477730617294840684305537109637194228374968398791995315879921430679829407788251630204850970865646951305791742016536826504213792410101591987826317287335984837082307222201470,[⟨-6,3,0,33⟩,⟨-6,3,1,34⟩,⟨-6,3,2,43⟩,⟨-6,3,3,35⟩,⟨-6,3,4,42⟩,⟨-6,3,5,36⟩,⟨-6,3,6,41⟩,⟨-6,3,7,37⟩,⟨-6,3,8,40⟩,⟨-6,3,9,38⟩,⟨-6,3,10,39⟩,⟨-4,2,0,22⟩,⟨-4,2,1,23⟩,⟨-4,2,2,32⟩,⟨-4,2,3,24⟩,⟨-4,2,4,31⟩,⟨-4,2,5,25⟩,⟨-4,2,6,30⟩,⟨-4,2,7,26⟩,⟨-4,2,8,29⟩,⟨-4,2,9,27⟩,⟨-4,2,10,28⟩]⟩,
⟨0,0,0,0,0,[(0,-1,0),(0,1,0),(-1,0,1),(1,0,-2)],0,0,0,0,0,0,0,0,0,0,0,0,1160811010892441298263765744169317654375440540466154726370254562926054886634164240304274910263066046963289584390417891374188832715846980101667200788590680148402058913531651323681089661759996296528598898464856642623372090408514095670893033270601963194870079948857107355368075828041356142722098392427470789554426565945952973331650612097640986718174178222396400171757117196316704298813152737535373138167297082018599654817379130024299,3531273802392313444681706934604348147470895086597991439770202615562162628723328600009735626301144029593962,[⟨-2,0,0,2⟩,⟨-2,0,1,3⟩,⟨-2,0,2,10⟩,⟨-2,0,3,3⟩,⟨-2,0,4,9⟩,⟨-2,0,5,4⟩,⟨-2,0,6,8⟩,⟨-2,0,7,5⟩,⟨-2,0,8,7⟩,⟨-2,0,9,6⟩,⟨-2,0,10,7⟩,⟨-1,0,0,1⟩,⟨-1,0,1,2⟩,⟨-1,0,2,10⟩,⟨-1,0,3,2⟩,⟨-1,0,4,9⟩,⟨-1,0,5,3⟩,⟨-1,0,6,8⟩,⟨-1,0,7,4⟩,⟨-1,0,8,7⟩,⟨-1,0,9,5⟩,⟨-1,0,10,6⟩]⟩,
⟨1,-2,0,0,0,[(0,-1,0),(0,1,0),(-1,0,3)],-1,0,3,2,0,0,0,0,2,0,0,0,35667979876107352759091859083905716881832548292272839941255959884125525895745678088258464147260009001664486283135545354028092201605761008170963705593735739338029759173505739388688368573669935272916586476251219557988244163924874049299135106228007334795404221993915070601377378402565261973673904007843128332993033704808024452460529082450874804617204896850130526709327781891807178114869698066962552051957638753377660060278282815305423497380884620296308741091079423247317165741006976192808123789903627714674743822634006365364216569054920671752329566002717288412829205213422873403766095370164511427724438043784635461894448071885821535363143013469232114550239869741623183693233432451993076344356612970182657357706734618673485222414022828529839454256430512339995180193964788785877229766763131157789547813904774437889661594248149456610407846585740702823543390107165035,32397332327031240908634106105748152111479222354177842512820818037562921290677909933580865109460792828042777929468892192802844386666912812069892752519804880074824815774531727952428116282348707107235677580626166123,[⟨-4,0,0,4⟩,⟨-4,0,1,5⟩,⟨-4,0,2,12⟩,⟨-4,0,3,5⟩,⟨-4,0,4,11⟩,⟨-4,0,5,6⟩,⟨-4,0,6,10⟩,⟨-4,0,7,7⟩,⟨-4,0,8,9⟩,⟨-4,0,9,8⟩,⟨-4,0,10,9⟩,⟨-3,0,0,3⟩,⟨-3,0,1,4⟩,⟨-3,0,2,11⟩,⟨-3,0,3,4⟩,⟨-3,0,4,10⟩,⟨-3,0,5,5⟩,⟨-3,0,6,9⟩,⟨-3,0,7,6⟩,⟨-3,0,8,8⟩,⟨-3,0,9,7⟩,⟨-3,0,10,8⟩]⟩,
⟨0,0,0,0,0,[(-2,-4,1),(1,-2,1),(2,4,-6),(-1,2,-1)],0,0,0,0,0,0,0,0,0,0,0,0,7028312176226513606757310289683807509812234537697437547961522000433144382850763328364844032272759184019736704899529696569906496072489577268266622510774923726477355320025482367451865490848226393648423046019796819969,24337480737440290926763460579421960913851336091582508,[⟨-1,-1,0,11⟩,⟨-1,-1,1,10⟩,⟨-1,-1,2,2⟩,⟨-1,-1,3,9⟩,⟨-1,-1,4,2⟩,⟨-1,-1,5,8⟩,⟨-1,-1,6,3⟩,⟨-1,-1,7,7⟩,⟨-1,-1,8,4⟩,⟨-1,-1,9,6⟩,⟨-1,-1,10,5⟩]⟩,
⟨1,-2,-1,0,0,[(-2,-4,7),(1,-2,1),(-1,2,-1)],-2,-4,7,8,0,0,0,0,11,0,0,0,1215071067769526433788909119324449060932554616557892088062118011248160545427869385421831458806213344333262158587137804835356611029963808002990880329141736786983254755584242871173023152038687776936641859694365124588577570674239670239961776515686779245846582403322801810149013746857141571473209212760553964855814699593968580381965055424585024825481845829540156535461617827580064533937841724595404300634258804259493753686739579314177,2331189895871905889919055554912605564725815179298070048949305923480702816165606120563298929245431335305261,[⟨-3,-2,0,22⟩,⟨-3,-2,1,21⟩,⟨-3,-2,2,13⟩,⟨-3,-2,3,20⟩,⟨-3,-2,4,13⟩,⟨-3,-2,5,19⟩,⟨-3,-2,6,14⟩,⟨-3,-2,7,18⟩,⟨-3,-2,8,15⟩,⟨-3,-2,9,17⟩,⟨-3,-2,10,16⟩]⟩,
⟨1,4,-2,0,0,[(1,-2,2),(-2,-4,1),(2,4,-6)],1,-2,2,8,0,0,0,0,22,0,0,0,27116175008790577186162319558501797227639857971741373862841109585448181659302931204328465393297937415506449095752493570946101832576942698072293503050938627531090443567486497541737959168380150991164649561921829305675308830697073129089070354787143315320713563345399030079665598997872033013889046918689202412968374964012805469280640651963589801747576895940311978550517591172177451049256919633071990367034364999876737679830145345056014932227196865314890922415933666764344972045013843077202111743222225022014509345108948428488885651856901805753414843683709907748884591898114839935774990494414278981883643089066615905471135276156662962590232429527434850333634972971031514239482826588039575513135408028512537985298214475294277426272432204587080399294349061331622321468192137675250791574419065521759096519945002300192641377934039675275439013499067074667906446564935694470685770369228073224837303561204990832293377189083162706699318575139834782501792623778538573742056189410246161637017893584937528402440019357887618720629966975504501426442008624649677541031911330888001224227245630883177098195687161425201974216053276068043722008839926651361270742444150907455130058638166628678779930489891248652414759455259907866484260817921138826574821878113971381826355958270701379802534722453194311559624470813788343633304672186278578129958550783336671164300199827973881624893004617577228318187579973396639398173104738920608420266486112256963041265118294904190980820060208634498895507596746880614387511338960898859707899859504701192282821456867544887424292548726728213079177297837425717821556797898923741848223921155231234320955613065008117765783304399947247342120893634575790747359186710194470975535910386252593057169151463871504618359997342870506161876068021380563566352837696152153133505821652019475123752123019103162567951365908492797257235957669816724136345228311018162544277234952339636571022570505934355509122319798853353872335839536019522249733574162525154653075661489448438421987588534806387216947371766915297470809987355542880368694105412183734350100162823953616023831839990747700394102447296758614798585269571008758665059618335053084163650133311264019799106284245132957999624308733704988672914264817944161023839156700374067765436849795594320041941684138763228532397432966052025239323867573482081778589567378994652985893342486199942003120698336321550110791193860728473165639554362669242863535383861923257337405883687545572046633361060455309845704813548179991644130351400691535828557303229061400555099968959518017756034522884438331919316885928333241480518633159767398903557594119583675406467084,310138366665667411813017593088919328627758060675943491252815016026809473376184039508465834575063590160597406617439589475196558537260704844250641842394498015762050016080862524125872872300925062621212591985786596634550390379996911044199702047873673359302702438638744791335055322380249552323279798442490132863228734613385914863004245903208272123077407119070501752144919900172774660330553633216183641472778063929138846998929060568463790798016441878213555660283063990875635797278280973568230356805250841770495172057015524012409809369483556603801743748254423828562131180783359030592244573683854917052359073961126646946201986601350851673866286,[⟨0,-1,0,11⟩,⟨0,-1,1,10⟩,⟨0,-1,2,1⟩,⟨0,-1,3,9⟩,⟨0,-1,4,2⟩,⟨0,-1,5,8⟩,⟨0,-1,6,3⟩,⟨0,-1,7,7⟩,⟨0,-1,8,4⟩,⟨0,-1,9,6⟩,⟨0,-1,10,5⟩,⟨1,-2,0,22⟩,⟨1,-2,1,21⟩,⟨1,-2,2,12⟩,⟨1,-2,3,20⟩,⟨1,-2,4,13⟩,⟨1,-2,5,19⟩,⟨1,-2,6,14⟩,⟨1,-2,7,18⟩,⟨1,-2,8,15⟩,⟨1,-2,9,17⟩,⟨1,-2,10,16⟩,⟨1,-1,0,11⟩,⟨1,-1,1,10⟩,⟨1,-1,2,2⟩,⟨1,-1,3,9⟩,⟨1,-1,4,3⟩,⟨1,-1,5,8⟩,⟨1,-1,6,4⟩,⟨1,-1,7,7⟩,⟨1,-1,8,5⟩,⟨1,-1,9,6⟩,⟨1,-1,10,5⟩,⟨2,-2,0,22⟩,⟨2,-2,1,21⟩,⟨2,-2,2,12⟩,⟨2,-2,3,20⟩,⟨2,-2,4,13⟩,⟨2,-2,5,19⟩,⟨2,-2,6,14⟩,⟨2,-2,7,18⟩,⟨2,-2,8,15⟩,⟨2,-2,9,17⟩,⟨2,-2,10,16⟩,⟨3,-3,0,33⟩,⟨3,-3,1,32⟩,⟨3,-3,2,23⟩,⟨3,-3,3,31⟩,⟨3,-3,4,24⟩,⟨3,-3,5,30⟩,⟨3,-3,6,25⟩,⟨3,-3,7,29⟩,⟨3,-3,8,26⟩,⟨3,-3,9,28⟩,⟨3,-3,10,27⟩,⟨3,-2,0,22⟩,⟨3,-2,1,21⟩,⟨3,-2,2,13⟩,⟨3,-2,3,20⟩,⟨3,-2,4,14⟩,⟨3,-2,5,19⟩,⟨3,-2,6,15⟩,⟨3,-2,7,18⟩,⟨3,-2,8,16⟩,⟨3,-2,9,17⟩,⟨3,-2,10,16⟩]⟩,
⟨2,-2,-1,4,-2,[(-2,-4,7),(1,-2,2)],-2,-4,7,8,1,-2,2,8,11,22,2,1,94219102182014546121087045543157957430140497539720493175464520457918717786675914314420093422031149324948363136659215708218051584428173707240194290171242928755444754151823359674792978561922038667692475653994723758256360885334506265961538996702127040148869431337913862319163030636988217360183148482922074938690241077603850088741507733098218015962684283986162135025952450995619741941700671593586601879179381703979343088980341889756625025220134408639632882095207384303605107447625071272805604260428730134163418169781364821541748478152997831221768710527278886984999313868867963687027227179414679456554976982832877925705106670213583132241565749551079488930564355609682480378015528500155954398409590657359008861150111213175645456072304105575698129502094733216620096449960200085766203771413645006082193091778829679854057252737878449883262005040396041367243353795160183069479279549826631289651868771612979895629059342614809662872950983541762703342384005578502810290202393672049018825689244847106617448404817182177492593184815692611775141409369686032102711302739643537762447999197385557703839515578930440208019489400892715661252016046649059228447517323468822751129470138355815056289542627905882609302213518982374980675968529850816202220748135157317713199901121537815678831422283716847950652996394002693774507797532454378694444682049128845309677933976060549019719758079435922563291032691230791269246019116225184867836815469119249633183613497698895171748280304822789668874223770121615211321846684670603985474837253594885488082493660852192767041746710567112051924648549608856504521952633183629722276049123756722389086909193929277439111803335378723611558466793510134393789687110284964764728491946494219635375013782549267165238303894517989622010221292822282468676948161861942759034228054769041879247896154070211689874000904670939897316235786877780949147793628065713762260993204765527805559930105399843908630761412103325910927214278990851112203248805211068027762809132411410028485226173922743099692953472499366280042859961079017289341637315553901223976908908654326464607684653086738028809131789136768571765121997722445450270124881859678305319524480685904212387396422322944147964637135034911924582256878236684931621779973164871248977433665630336259601222517123238008270784282456499694295767393979084521787455088048645295238395196389243417673135647550023530111033589651277285374925901430337962350428183673866274898338564020860410307712813392660724340780405877207400007050199082433877025833033678606134895256925076497099753208770179941008914812035495225637430596150887569969858768414824613076400596499849796035056959195167928774146280790219737820234368295666650185355735480850601887638143871307680555529179576141916541494101238587147977089380857730253155037917259975075965064151184940590776972808086364814584551966960623936841090981472490976583754578026929190079872653493394989553904756211988687372918304100115966531921766616860098156414593073906213384709854310854047210754563991381412605291032507587392878218936324026000724152172618483454219082055223154213339319710801734887899165192368722097442313101200907297302581001175107344647705660211397306249212250340336011027556639257252980170043089895776908519178263977578722480219220666965635278093092486411899085342150764528487605406321718259624057158015273782544272387301721264456813424491495926820024493540755348886493209804473722813624339544284105659293003850632510155160337849554362039270576850104229279649372135864878910423094153676214074781855751999252846457224014831338240247852864242871372040211920671504697619086579432526264913272025270397911539209515287179421371292838489724522506965678134335720208357666293172745071547425072718599988782651606254552337850574915643644682016223169793566602170692134709096978022472325643790416155496944164509887207631769460004054407379146296656603381369748639721191491149641045707433166004791805768862824591943655334459314532628721084063975283738180562360539591149206740875363407818036954861352247807523343974244177472446794697425515292502192574055132343665494307715273608051202470094286342436974725853095457680593262286838283582340264674085925295281233700208311756957466175505280789569791808644839232906129417327499037880059067580699556781976714812216404447215442329590792746855211192656926134659518151673884048596956011905665209088469100815688356779213690187955253050996812201654177973683530982252451887400622982696676038223942307642794229958750897226532042002119199796130505230039908320898229547086824328239964580237323776357804601006136562303487812181555197720559131092397508403344377982188200369464513933700243958984748433054488123908545480856794536248615316196289900534774182594228991731012794889813228403747221641533201162074985100552196184669996000051688473137398962809306988216953624294867043590723265118461392113167236696559495616767657036986321581635599941564792825054374154041153637494791505968683325944639602407700465416057185068333947757017076813613174318222959474685717351026951269564493494632892044288408082405242196904464631214575932833611912776981118038055746279359663882628140680170599346728230687040950688512190859240004376995553911117106005094712052077828572103203794179910173359047866854393488659507022850012934500230414854244498482822571507374892880299731176290955531355019619558223041850737374300798031929114089227261072466381045419557998789454993477334698099687255444726861041252982076840908944176822470818648484844516350110082824192740634173196635331908207494509517249048352060356305695557958016365259353748916448697496102779931628184840541936179023595620308447250648948873149049015847293772679990000721552884198279156372787735281042915643126795570158523380039439640983390010940986775458675764035375570721025968988072018006090985773710937358851291023696319577775222566918214975226142506601108439298220688345007161067150829621679906566752806119654356398667014731800269373264236806743017360476886970633432659110726425844458011462070398727938383162805143145262489873866441462731652721936387318791905412861596789001598241631122845098968592829054947076909505919333672661643575864249618649659374351231386724729490798267012489251128337875993885481920298543641135880203906674055792392157012163287398378638569114214419138941028878657995102944748809239606999382342032204449257429864454630307857621569088114664572141783408921055160684956895544198029596752123626408455618817612568416730261603989843559813351669014616691815194090527128364101928648003135317344083106709357329835264277456723653966514356262318794516333554795433600423378270531389432342443823026827948238302919342893642040345788642500858483257414063924964227450434762880885571989776119526472083142886758614413458903128759593919749582720046316682264933574333878857270225649695439095487350365454982628181622747028091139132110010137094453451086984299957124594582134017282025944884657391346123797811454769755290093886388592998105791060935367041037,1350205772605483852183751427933830907678035656202211010097368797526182838383280405940221784954730025753746690352544820041991414989636838173011992707386880268273278021529645157384673732035751413025871959501448235655721730286732790704199320952350094978338698146286079452178907782529603006872434618982526049132821939159082885019268214259841178958076944229040235700420820233114819430386464993266155475171937194043334798108600009207351215661770869566897325165745412640762131610890875511407958834521825986782876281680092830563466579120482227014193355270899010439210842062728909624748967840032425610350896478083375030441199888919311783396054230872088970270129165329725968980843530450020495033661584505444961472809277615683101534529216372633379248801935010358152485384055450097798743679182509696823004388913487328589348367101298726709955219227336021339560423186144219659152212571679114674177937867599571320099411529258056462349184096961211487850502028663077424465508559587395751068092594416852911028995403275735908464934018691633460902881209234422218397336126655145437205690563286984881887480213742055087516534292877784555830011179686777312887143153018453382444655534346614743400395996899288586695602822788948812902818020498777868359767098681776518251466370377305022493657208432947428103999377093138693058868240739324375025974375639209831831382222352593896966601296421551082772623228506594588937265428984314561453264079213308757221291488448671409805675201513583612847197845024375157751981069887306095930763070111520915207152411237358652460341098667481915295229714992042159312347572075112924995755536298749181948024644127244631109604269341780065924277521439681597860618693890225842418861118734816796164143,[⟨-2,-2,0,22⟩,⟨-2,-2,1,21⟩,⟨-2,-2,2,12⟩,⟨-2,-2,3,20⟩,⟨-2,-2,4,13⟩,⟨-2,-2,5,19⟩,⟨-2,-2,6,14⟩,⟨-2,-2,7,18⟩,⟨-2,-2,8,15⟩,⟨-2,-2,9,17⟩,⟨-2,-2,10,16⟩,⟨-1,-3,0,33⟩,⟨-1,-3,1,32⟩,⟨-1,-3,2,23⟩,⟨-1,-3,3,31⟩,⟨-1,-3,4,24⟩,⟨-1,-3,5,30⟩,⟨-1,-3,6,25⟩,⟨-1,-3,7,29⟩,⟨-1,-3,8,26⟩,⟨-1,-3,9,28⟩,⟨-1,-3,10,27⟩,⟨-1,-2,0,22⟩,⟨-1,-2,1,21⟩,⟨-1,-2,2,12⟩,⟨-1,-2,3,20⟩,⟨-1,-2,4,13⟩,⟨-1,-2,5,19⟩,⟨-1,-2,6,14⟩,⟨-1,-2,7,18⟩,⟨-1,-2,8,15⟩,⟨-1,-2,9,17⟩,⟨-1,-2,10,16⟩,⟨0,-3,0,33⟩,⟨0,-3,1,32⟩,⟨0,-3,2,23⟩,⟨0,-3,3,31⟩,⟨0,-3,4,24⟩,⟨0,-3,5,30⟩,⟨0,-3,6,25⟩,⟨0,-3,7,29⟩,⟨0,-3,8,26⟩,⟨0,-3,9,28⟩,⟨0,-3,10,27⟩,⟨0,-2,0,22⟩,⟨0,-2,1,21⟩,⟨0,-2,2,12⟩,⟨0,-2,3,20⟩,⟨0,-2,4,13⟩,⟨0,-2,5,19⟩,⟨0,-2,6,14⟩,⟨0,-2,7,18⟩,⟨0,-2,8,15⟩,⟨0,-2,9,17⟩,⟨0,-2,10,16⟩,⟨1,-4,0,44⟩,⟨1,-4,1,43⟩,⟨1,-4,2,34⟩,⟨1,-4,3,42⟩,⟨1,-4,4,35⟩,⟨1,-4,5,41⟩,⟨1,-4,6,36⟩,⟨1,-4,7,40⟩,⟨1,-4,8,37⟩,⟨1,-4,9,39⟩,⟨1,-4,10,38⟩,⟨1,-3,0,33⟩,⟨1,-3,1,32⟩,⟨1,-3,2,23⟩,⟨1,-3,3,31⟩,⟨1,-3,4,24⟩,⟨1,-3,5,30⟩,⟨1,-3,6,25⟩,⟨1,-3,7,29⟩,⟨1,-3,8,26⟩,⟨1,-3,9,28⟩,⟨1,-3,10,27⟩,⟨2,-3,0,33⟩,⟨2,-3,1,32⟩,⟨2,-3,2,23⟩,⟨2,-3,3,31⟩,⟨2,-3,4,24⟩,⟨2,-3,5,30⟩,⟨2,-3,6,25⟩,⟨2,-3,7,29⟩,⟨2,-3,8,26⟩,⟨2,-3,9,28⟩,⟨2,-3,10,27⟩]⟩,
⟨0,0,0,0,0,[(0,-2,1),(2,4,1),(0,2,-2),(-2,-4,-2)],0,0,0,0,0,0,0,0,0,0,0,0,7112484625608372699268537323471901775013349834691724894904022958944158330182942468098246350154716716501256282448354707493870208912541556546387857261960369713317701214890471705599674554516421136878760527771229077506,48268290300975873883358490847999031537545093983657986,[⟨3,-1,0,12⟩,⟨3,-1,1,11⟩,⟨3,-1,2,4⟩,⟨3,-1,3,11⟩,⟨3,-1,4,5⟩,⟨3,-1,5,10⟩,⟨3,-1,6,6⟩,⟨3,-1,7,9⟩,⟨3,-1,8,7⟩,⟨3,-1,9,8⟩,⟨3,-1,10,7⟩]⟩,
⟨1,4,-2,0,0,[(0,-2,3),(2,4,1),(-2,-4,-2)],0,-2,3,4,0,0,0,0,22,0,0,0,112391891201617445877029846634174374528601345472895437837445508377104153480656854646800210699667245625886612585914932603768926442051294267941226394935267742260671184534730729478715479344200647500976647989954267007652675322961676670152720195645408441846259695984703665395621772806766513065077160462768078614267820213921704581809525362827219008518472759130273517273686213055609031523934235279707180496230504392811159874303121376362324476632353360037373407341238869625324309483345231339791970126269930945085490708220734697108440969980389617791140793967409603302016043626876084531843354030735156172065700245074064228236186079844600674149336439993924043732702384450004237837691501250698073767892222074193094154115795267614128667648139294051806842814880009290456932913250227707260243075235640160885182714747733381309192319696420552980975641147276492759280452167032835,42866395363167126051688329121890034854355732103027238241642686328871186379859651639123635627888980063842349080439439370491271458745815389864861881056710133523088870555659980872827549412156288146810506193519468547,[⟨5,-2,0,23⟩,⟨5,-2,1,22⟩,⟨5,-2,2,15⟩,⟨5,-2,3,22⟩,⟨5,-2,4,16⟩,⟨5,-2,5,21⟩,⟨5,-2,6,17⟩,⟨5,-2,7,20⟩,⟨5,-2,8,18⟩,⟨5,-2,9,19⟩,⟨5,-2,10,18⟩,⟨7,-3,0,34⟩,⟨7,-3,1,33⟩,⟨7,-3,2,26⟩,⟨7,-3,3,33⟩,⟨7,-3,4,27⟩,⟨7,-3,5,32⟩,⟨7,-3,6,28⟩,⟨7,-3,7,31⟩,⟨7,-3,8,29⟩,⟨7,-3,9,30⟩,⟨7,-3,10,29⟩]⟩,
⟨1,2,0,0,0,[(2,4,3),(0,-2,1),(0,2,-2)],2,4,3,4,0,0,0,0,2,0,0,0,36422301027390741693132693723303094512447062889409627538257601912615899536333076978694779724513532073407003150989468898602271785626092063605408027567399723017386588902928900363958888662641780390801097753402663883478517208009147820070911926223359164311342127847601225546355892205953391203520284627157439763882896333990734990306408098896178790716041398625375348586749301740222735967314044994822035813505399125890928658495904768251752387424597486973257542359648270891227576977493859367351800818191223180209295589271682913143761276633309675601547549889508349137580531058901187609084908273103851619467300544418628588977520750218976119205387474037165687708606543985154881674139310969717134728042408902760005845497323045463239853696739416808847817304712741604688142905236726653924876161852423636247073897302409389895210451283538938826609186037722949238339729257021456,42433609023331178390880464355757591827505233404365110318389238085499757314841419247381255373618609163880254234790092244250941331630564252482715506624568883105016733962550703992375536008099642593022166604625109008,[⟨4,-1,0,13⟩,⟨4,-1,1,12⟩,⟨4,-1,2,5⟩,⟨4,-1,3,12⟩,⟨4,-1,4,6⟩,⟨4,-1,5,11⟩,⟨4,-1,6,7⟩,⟨4,-1,7,10⟩,⟨4,-1,8,8⟩,⟨4,-1,9,9⟩,⟨4,-1,10,8⟩,⟨5,-1,0,14⟩,⟨5,-1,1,13⟩,⟨5,-1,2,6⟩,⟨5,-1,3,13⟩,⟨5,-1,4,7⟩,⟨5,-1,5,12⟩,⟨5,-1,6,8⟩,⟨5,-1,7,11⟩,⟨5,-1,8,9⟩,⟨5,-1,9,10⟩,⟨5,-1,10,9⟩]⟩,
⟨2,4,-2,2,0,[(0,-2,3),(2,4,3)],0,-2,3,4,2,4,3,4,22,2,1,11,77285456844116562889607916849371078747389555547436465766093242447727314350011387586762006582243724365394893551452736551007489094566884913947892142885032289406882446529532036292874477295556945575735267794072209536748088182501085186334457795262311864670749919737668238605915700900682700797317553753375291159458589050419521465324429475884017711755181204104150334886145531803437487701892385557737446642835201170577228016531395492520780608945561416346293802324722521181338025174970435847776414444550545500386113832392451039599017661997297395614973790587433779163877042541131910831705822939987227019087729412097104221838651928766697641502557821802269323291267968313594586204762428000221361543897592389606194823321008409095674130373692156087020533720348245798218867906859905932610721468188015418341170664000400147657103992910494292082208741114066572555838883404577178214346295386766600403930778255547605879461823507353552160241218107220285419866179260716848620092968670214546229629117401766393307843512487294691107575376376877505369460665369352452324348671476640780020684542270800273099702186357228812573157545552399798107853001988615344929334916943007262552774449754136956223557767120104783634314181907960659185900223760961920045444987396284876060070400798315389205042905380905308159000764464996341752652434135773887539360231882052660678915267654494502669260641450244156587936779546307879239286592873045739746347664658714114991833767318813114913469946930584587262731944622450294245187961223997103545320905474805793162694467368842056400764677453108336106077598945477958080036571007244287031660877087917304949479283000146219628155908162355350951311099250339578124374280599314200205067037471905247752224916338156591624692371227757944555444695089713975645643585108155010266023824187425027616355449302442861693714925053958375776758296620067600478179805976532247696465906374945000606247486679407894477690010645171909375197238801847047016346480451749869463151141732360136421194194468941309540339116661683381019202061072143070666137813781568400246446941131792944732982348731680019797485986747597376529905225708786060318919141078899578411269887758698628284242822219411814029713597056780162597789428371792433423098051129357627779589080231628815419603804709308603402253338329836670231901202180549732275506877929743710450011594702684353099949196675978078067632189809094730716752787160237767485146334074344033222300207802979223734048666364579126140085215098090619834514974965835478885590715529059425489528559577224623747031193793906138965791992939157333189794863480417579826485791810111907753248714923414422806543105666579505864641998742314006431749363714883016242523907072904973626981232447446839944215036246492150603843756482365529436697537279397972288298900696182355539303698686306942572795103111899906743444486172478007314265646326724891167724964356332994578815833232788615434901783294654287198540212012489785641552788082494411279957746831858189080089026732198513235331619415184292287704073255058591102360994672984271581606244662892065767513381245814616385422976523881861930174705927703056846490163390594291670750992527909225803775663359140547454759731059966170386542838779266062010001849268629649918431277836661704076111416945943259047009316509953987593448811544550343332963834284020424306689555464124997489838499433866835805877975862973301350685553327316523072763569767064606374864723497405250633158854444644429260780188410225956730613216712482902373441553,25836260662796290886320732372590133394004386344914846285333254242604451900167881874064756488734148226063077082052536715831327044857364003414764219846610848987943347733073393119882899591607065182573666335456574518581650669906896757899643457595550604526393907790206485599979468853413242168549392929964230839316535934327650592804766674224428907521407379641232447543019994074322555339864198066089629824653074491881977068406659257950329760929452301539271932101952577171855413067184123342828350134995450116711140707892633757448186359922126450984750834424240316172731408687725328836998330003408794952943700475536051968571067325292025625406706796449403820884831450796298289484169168341391703916413445486408949154453487267896501799306893189626968126977785658285840843962682365682035812588685999287956504234760052303348057095144268433686182585185126304538641,[⟨6,-2,0,24⟩,⟨6,-2,1,23⟩,⟨6,-2,2,16⟩,⟨6,-2,3,23⟩,⟨6,-2,4,17⟩,⟨6,-2,5,22⟩,⟨6,-2,6,18⟩,⟨6,-2,7,21⟩,⟨6,-2,8,19⟩,⟨6,-2,9,20⟩,⟨6,-2,10,19⟩,⟨7,-2,0,25⟩,⟨7,-2,1,24⟩,⟨7,-2,2,17⟩,⟨7,-2,3,24⟩,⟨7,-2,4,18⟩,⟨7,-2,5,23⟩,⟨7,-2,6,19⟩,⟨7,-2,7,22⟩,⟨7,-2,8,20⟩,⟨7,-2,9,21⟩,⟨7,-2,10,20⟩,⟨8,-3,0,35⟩,⟨8,-3,1,34⟩,⟨8,-3,2,27⟩,⟨8,-3,3,34⟩,⟨8,-3,4,28⟩,⟨8,-3,5,33⟩,⟨8,-3,6,29⟩,⟨8,-3,7,32⟩,⟨8,-3,8,30⟩,⟨8,-3,9,31⟩,⟨8,-3,10,30⟩,⟨9,-3,0,36⟩,⟨9,-3,1,35⟩,⟨9,-3,2,28⟩,⟨9,-3,3,35⟩,⟨9,-3,4,29⟩,⟨9,-3,5,34⟩,⟨9,-3,6,30⟩,⟨9,-3,7,33⟩,⟨9,-3,8,31⟩,⟨9,-3,9,32⟩,⟨9,-3,10,31⟩]⟩,
⟨0,0,0,0,0,[(2,-4,1),(0,2,1),(-2,4,-2),(0,-2,-2)],0,0,0,0,0,0,0,0,0,0,0,0,7175616531384153129343641201450025540575956347033867117061299275104285494226197542213100382289084139210917495149636837222496711732209505450035022332112892389634746041294890507594072871789313306912887152260143423494,36368742629023260435255499442407632779213275037851654,[⟨3,1,0,12⟩,⟨3,1,1,13⟩,⟨3,1,2,21⟩,⟨3,1,3,14⟩,⟨3,1,4,20⟩,⟨3,1,5,15⟩,⟨3,1,6,19⟩,⟨3,1,7,16⟩,⟨3,1,8,18⟩,⟨3,1,9,16⟩,⟨3,1,10,17⟩]⟩,
⟨1,2,0,0,0,[(2,-4,3),(0,2,1),(0,-2,-2)],2,-4,3,4,0,0,0,0,2,0,0,0,36745575884019965325796562893579381367878649920256850150004810979656198290279944142376451592954837134160541045443545785260472082352477395246771827349532917606967364299901698656165578171264164975080851428606418481469608490778257242323016227571725600896256408394641430446170205974004459797571310644306174029381615169957049466620499339825381074440913691968915558909712758323114719207369138022451109752960712802511039683978041384216310721864042303377140280709621218535516378078614413253486169877400010297292025838459183929052158390167244472316863189848034400069280371256322604234703421148248906739673273581344589065806889171256459076507137791010153446590761035182236866154803905326380625198109644938015513156599625039204688954843360993483149598796409604785130451519555268358787109538606939546849359829304519676919386554435802193913063932625941628281725915270914068,42519652598275126329310277097441547256176101791850818388114925556017832846130775819211534314823100677214221688186229253406313645154682901696276959183073964775022826714466283709964785738958333252962152240567902228,[⟨4,1,0,13⟩,⟨4,1,1,14⟩,⟨4,1,2,21⟩,⟨4,1,3,15⟩,⟨4,1,4,21⟩,⟨4,1,5,16⟩,⟨4,1,6,20⟩,⟨4,1,7,17⟩,⟨4,1,8,19⟩,⟨4,1,9,17⟩,⟨4,1,10,18⟩,⟨5,1,0,14⟩,⟨5,1,1,15⟩,⟨5,1,2,22⟩,⟨5,1,3,16⟩,⟨5,1,4,22⟩,⟨5,1,5,17⟩,⟨5,1,6,21⟩,⟨5,1,7,18⟩,⟨5,1,8,20⟩,⟨5,1,9,18⟩,⟨5,1,10,19⟩]⟩,
⟨1,4,2,0,0,[(0,2,3),(2,-4,1),(-2,4,-2)],0,2,3,4,0,0,0,0,22,0,0,0,112822924345395467636765022483820148375847372246832923856734312427942924298639084269932887371175030858196238630383497496114132231926040256472473658661387425118852986165896165972792114148824299612465652093310572119235898129789019427796536812278464044391294112687710878648751460697371431984332080702489224938373258651512446650947827105532424421838944120208477773096916500374728746189238944791851108047397105346748620323816112586657613516592716252785749513913817505323480832469289531521243172709617933306580407263829377456793902772219986063213781449381282033348055595369063341582745773100624022077185372118486592114011398137664817129639449591776252986066741216588966705438302098368713724935038256630445363738656436981875479812489069761939745663585959531115370787681332071179357729196940366029897634593344997520441295724042071723836194054684149795409941725538476039,32411458889012347147862624906201402408602331442525473858343796823948074770540608015133111876596939764417667752393999412589968079501654056645161718242694223663023596956360291924062344261157206394640846127450513415,[⟨5,2,0,23⟩,⟨5,2,1,24⟩,⟨5,2,2,32⟩,⟨5,2,3,25⟩,⟨5,2,4,31⟩,⟨5,2,5,26⟩,⟨5,2,6,30⟩,⟨5,2,7,27⟩,⟨5,2,8,29⟩,⟨5,2,9,27⟩,⟨5,2,10,28⟩,⟨7,3,0,34⟩,⟨7,3,1,35⟩,⟨7,3,2,43⟩,⟨7,3,3,36⟩,⟨7,3,4,42⟩,⟨7,3,5,37⟩,⟨7,3,6,41⟩,⟨7,3,7,38⟩,⟨7,3,8,40⟩,⟨7,3,9,38⟩,⟨7,3,10,39⟩]⟩,
⟨2,2,0,4,2,[(2,-4,3),(0,2,3)],2,-4,3,4,0,2,3,4,2,22,11,1,77581853610536952372348256963578548330027829971082740376012036639373990286904387687551092836361403922504293314225606099480547638993930030698917839538156301718337705874099040049268759401189975032188743078170159336115359060042279065312868999743727108857662804166246855150050895321169929270432955295355803124145295934884462274139290593364266838111469861470047288070084286648550549196862104434461644842897909599529292091624542873681471927108285111273766870002183115272151548224504658978737167139264316676201507766065350781401065588705700448275228954476874126303298233859447698811619808545365249156864435423067601932108764821210059436845528817088806130456414117740583870001437370926777854796218867925410910220703932761157243880272084434077758178478530412057398931577311374941603600746000607531203671404007951760366162785572781461019114463751850458280096407159449937930164423868233338708608364102978423877870195119869909582396782271570225509960450480225128617583110523393244706718662692726703018675755701173205610498093057596119466709206505495677931630466570686798970588707010374382424411103302266718488579429269407374869194532692769262342915948080110427977240891111780589843522010318174558620287612069970850299109566500887292523675243996936342785615071816965861141432297886556263699302844590323099243007220109216253350013684562627753910352485125345205610246214003173383801561617437467754556607950004175505992463563991977158673235610986458396694842834922277244956700546055180729069775633662163752308210922364009231640945971966253147397147557556245776519890491424195247725474417176972513897441658838987497897354423976875203576141472522106344106163802812372177729582218202334290482842690559682512301909670893052835303867500874507108936204647450997538065743904802641353544756010979171901589181545825859703124864902859502091284413759380390593477658983773324100017512838368470364060114348275247391915568178155039130237030135641691205375366310065917900653222608902942144096095401598281515555627234857976296182988877212501395351491631819157872280834325215832302079905744808057803416477251366700800632588299512634858126998981877861438030084125606394385918757577109351153987239406517300436913071971115624187266039619569601617793996059478453442834218564906942735797654408732349745479160270535671077585459016129427948089823358755650252137746921746020080614467732556078183484180107802142770157887368309626123033275413792145233959806452568019491710045434230857618142630010997665837839090953717849240344487176905218704020870304851525819896298840230749504611662009043331155133087802019028018702302812465193344960445406411268075626846793917197738917670365418222598387838022187962995220962941888786988130570913887111386385133093181955276871333070902352232200998590796140351182523700601347035629777904793728589642768471972238820177010432421617814579171892099281532379976031858520468274144896028587324903953384728426322807869496343654715121508602308894078351202942628177792961429268828865679408342483156918425923681500701500243285322283557021164011612867288745301395477150673233577875148086008238432539965526185246948422107455845597730711229163831139463990736560722254690363367018636934500470349110125411998827057063486667204699012593051519464829493311239552054133905086116257275146479322796138100563380805998752822357382417039852557392460838483353011156993012066837353003437772129292710875075413495524618294120980347374836716595907471170305514624984042611384689549334,25888320571086513655162124034669080426663670951792790177303099954420297562289632089662958012775660573894263462632623639660935493474946519334505050981844217277551698536851864675930326263044276691345695795646369180129442452810812167108726533348605391622749586587868432471402284155345040637878977084026044255318599086656549539608481810515038532054692029764980661481423362406192650014264568704106914053221807799013290778785912478762922816136765361194335287748690537402693416958005313131190729759092689918783622970808687558969374304726198343928981424320286139053221766956520707659781783478781337183658380358209547128586138110817009335477228635234002491002726256891949693999124323019183696502658219449494950688872733063784124366845940962525563664117341278361091407871879265388954784849164075554426355693840428211229835810206524753158078557623665848442902,[⟨6,2,0,24⟩,⟨6,2,1,25⟩,⟨6,2,2,32⟩,⟨6,2,3,26⟩,⟨6,2,4,32⟩,⟨6,2,5,27⟩,⟨6,2,6,31⟩,⟨6,2,7,28⟩,⟨6,2,8,30⟩,⟨6,2,9,28⟩,⟨6,2,10,29⟩,⟨7,2,0,25⟩,⟨7,2,1,26⟩,⟨7,2,2,33⟩,⟨7,2,3,27⟩,⟨7,2,4,33⟩,⟨7,2,5,28⟩,⟨7,2,6,32⟩,⟨7,2,7,29⟩,⟨7,2,8,31⟩,⟨7,2,9,29⟩,⟨7,2,10,30⟩,⟨8,3,0,35⟩,⟨8,3,1,36⟩,⟨8,3,2,43⟩,⟨8,3,3,37⟩,⟨8,3,4,43⟩,⟨8,3,5,38⟩,⟨8,3,6,42⟩,⟨8,3,7,39⟩,⟨8,3,8,41⟩,⟨8,3,9,39⟩,⟨8,3,10,40⟩,⟨9,3,0,36⟩,⟨9,3,1,37⟩,⟨9,3,2,44⟩,⟨9,3,3,38⟩,⟨9,3,4,44⟩,⟨9,3,5,39⟩,⟨9,3,6,43⟩,⟨9,3,7,40⟩,⟨9,3,8,42⟩,⟨9,3,9,40⟩,⟨9,3,10,41⟩]⟩,
⟨1,4,2,0,0,[(2,4,3),(-2,4,1),(2,-4,-2)],2,4,3,16,0,0,0,0,22,0,0,0,35236959913714222615150433328350504452754916814210241340037144581675576209784047529771704580211703175081808694764106358833069941951510914077124234384065893531227616423397717979355829838221828926499560510465347525079732278405805081222467693502570624951747981782960210249602140759161200454182846029133669475535414560973576458803204400825093024420608774415516985754194090484502326290677459667281690128522657288567102252127262089174462598341233702103060568715281304668594722727171596927207053585877838537011019649441283615112127390337364451553169408000314726709372508944319856397912211593941597185322719575801883349469832852120078029131781257923511416045688841658647357039270713630946046127184144540581249037837171001876643875454708249106056416724308998443022651165923153801257360890133276094818376750431887029019838440143727675092087456664118694915593062518048858,32414027355205285339895486096535507116145630608810574043559327059691123743016947996695005263640555867616417233695647900561890214141991258949645073184659327893950142447613399451910216204978740735948170549404262468,[⟨1,1,0,11⟩,⟨1,1,1,12⟩,⟨1,1,2,21⟩,⟨1,1,3,13⟩,⟨1,1,4,20⟩,⟨1,1,5,14⟩,⟨1,1,6,19⟩,⟨1,1,7,15⟩,⟨1,1,8,18⟩,⟨1,1,9,16⟩,⟨1,1,10,17⟩,⟨3,2,0,22⟩,⟨3,2,1,23⟩,⟨3,2,2,32⟩,⟨3,2,3,24⟩,⟨3,2,4,31⟩,⟨3,2,5,25⟩,⟨3,2,6,30⟩,⟨3,2,7,26⟩,⟨3,2,8,29⟩,⟨3,2,9,27⟩,⟨3,2,10,28⟩]⟩,
⟨1,-4,2,0,0,[(-2,4,3),(2,4,1),(-2,-4,-2)],-2,4,3,16,0,0,0,0,22,0,0,0,264869862985814844880180320396905814551066421246579978293314996304211733931106742787672498925860456744777673810695741704473395630555268089147757865347292778673159163445360555367843984732631499078868922745725802664564312303342348845269743107152264154009705503515322675365504708512099189395101903584041197289820293242802205973369683294396114403260071512503544384768517294841031071112038599976348071709774535395164168761757916130083130010967422696552077513302505768691154628132516366327640172595121438931395481350136585657688720669726048139729040331425271931089400931634177775989193703890441499209586063509613954859685711870386514500910687982993812540225682044801942383497270665559158987019104320660109192273831375826854358220582361235424636902867580537886444363967355915368941207900654199241748946012234670169122600674228267575718280187583827939895638511590383977,32415311586294060711550889126035136081786595547258169769720528328182607146189502203016992542237207154637443977691208090183801697368468974036540687888871034102350621235488551853546561101174485635762163409435254875,[⟨-3,2,0,22⟩,⟨-3,2,1,23⟩,⟨-3,2,2,32⟩,⟨-3,2,3,24⟩,⟨-3,2,4,31⟩,⟨-3,2,5,25⟩,⟨-3,2,6,30⟩,⟨-3,2,7,26⟩,⟨-3,2,8,29⟩,⟨-3,2,9,27⟩,⟨-3,2,10,28⟩,⟨-1,1,0,11⟩,⟨-1,1,1,12⟩,⟨-1,1,2,21⟩,⟨-1,1,3,13⟩,⟨-1,1,4,20⟩,⟨-1,1,5,14⟩,⟨-1,1,6,19⟩,⟨-1,1,7,15⟩,⟨-1,1,8,18⟩,⟨-1,1,9,16⟩,⟨-1,1,10,17⟩]⟩,
⟨2,4,2,-4,2,[(2,4,3),(-2,4,3)],2,4,3,16,-2,4,3,16,22,22,1,1,40723635011628318309223902096868589036957780442295373957314270302927761421921792025239496298695926869850144057973745636201939333280054271043095489241375564191129159230197796398320350815399885141852125761829393418019293191189249852069905265078489761570390633895050836750419724644540086027179449602956567167838627762479512134913259510399680335427525051578884149758681526569973319919763604534443467459648457821480865549921932384667509686929427573568256549724314331399418899967058448397102731635759722948013281991320708767425053527861313220983118842029895695022953630895309781884260314508969197195764568548527963344804870701964361262936849846805761054704633316566617587355163841772404880666599635801409906402562103112960195650095867708699400629064128473713982004083481632809056785291253314708567920857043283833173800481065185669106888645224644981574077206375826177578037481579345704290102852099188615370079585730960184521275693506310475038029094372620792948405387066149512202109179711539327304465982837488571323969296097953621192164595468467490857942239559043141784622520683637833817292116919867671222584984392917649834251133044885853115301936765686011855588980770765931965176803791684111723899839874959695176812788654138364046393063493154638454682638562347674845315859228691385814299347628843146928601023664538682143688052329634709442775113854328352047240172883706373994768064462512019254771639077251034336693551689019785312804079204343531906221150539628177382731488924137053690806379770250950174902191012284979939083859540144485376729907428272918148788551502136401517547538732430219650924814518430798273158861056249675854257854830477025479465054366019970150653106817442365632277702893476404040585603403813560561356277573090786759325512604369181623963412426587612222827494009809551963900063624897681341185835659718576363667912342623948391738804330090898660822022628744586209282105137918018277439275910438101356303141313524545544309534618637132158917603174516385876524766252545231997328835352193725577546128868110646741922292990288249191160115200779258105071602592924530351409992160897502535046583177524054957709814150462292068286068007510104038443893267173079070881638476188123739945043686168641561676616678591345916125910129835212761021068272900074017418153558113987007706691076968499134937610837804777227933650998584807822068585849596232924952386885133128721503602959887005605391555920411014494830082025585276181515273843032698369917888149577064050844067168622615252986801705206535797437152670733853848449955221159074040986702812060923525371781822430713480556739143092931552675290929690815628653991859186398360997165220790471874050189900082458573629954521057077272645329123901690812966944144210902497950993823182738013033048824792022615976042073187830611777850109940062325916567553785445998291020369035308211484693770397386585668482515514569241801458645013512348418052943389973141320956982607875107243504192038151790349995066645143627821592198949065978395499386696728178772406661284416328275305273964263706798390310019808122215060753848847954277575019782617473462906134951880921276453708118926970509426757018875320997596301769050110852020539069961083538567290838226020089340087767740509006568226556282338134585807581447697553972522441222931318791245296936315922140992478074697522982881627069024160796474301018229773469071494110367228483049816410692719731998254956692365963229759150931417076347900554425974377741067900637005161640932724306943657941778147080107172009062817061990938313921156982059392019537720577257740056540898945084600098824622232511728104051845930437127292872270886096952269587207328244859786593131269348683983217759925617740836388064992753553183555493063916482776404704212352589748398479425794922349888910166856480724733763333998003508394667771445063860256286430355336222974397017614115941064214006465001060915854464999678668448520527558573085001192922756781277824668759385357265429190650708814313279855768273782866127556512286027515858640497542293091221712918704834636156254186753232248672559166017850729077925632793621252164104146226470577084807754997119033295320361810571197246206325612159252104373785858418403121184645655273821640069874681555804202003316248733276256324894440195974513638542005362371827928872646659245940742424308556002844534684546158036524662872506196906263550732516414533007635558863346622488103427184797810351505053818582397157199713008270298556986751850864911551013040109581876606471027232573696996318340099772826155573580730933492771291921876087841536545275364256328635884956533435873469398082599074885926220903395480061115705768893489450634678993966801359733199497721231922182546102373750588276417889195508049791556267994938951435652770902952709530274055578394444222992575171727101161049248622430364066983397342608904448413861154889880082922705453291153079501786736260134044441994712943236987935825736971400597567783529648001299986264149349496331412197997702956622360971266961524138431748740417162136396148488633615859194268756553433781523412141463939204244751551733254739556525865980133795360132440399383762564386802415107311274522642136482933812942725362921106589226986138459046598634646602841521026027275226770804077275646774679302407628714913574778102693858650808390632472057968147155006858674625011608024695537431786873652390115418551668351424871264909106698538888782313918518122915451643450586866590965204668848995443613670540665610679261777294422846737535007505634058479924371461401935374370774664802885420415510481123214845745081553701177117163275074629113887823273624703420084428235616323541983353969863820681964949699214219525006879316304467558903304225367193514980897046447863205911287512870065186008758192021106402703017854229759414650216203606889323836932201101753212576221704170304408702970818768845476637860109239454632873484142901447216090705828789582240021632126933578159417224708916837695652168912371216241536075780989019310806479209636862211662773020976239037096809531100802417503431765966190585760582912496011734559342928635099568790842128291207177819077007795021591488674585644261605341608950011034737052694916430071555460192137783294390788701760942507964041097808304197104929704062948192039819044085710563464859683213910873468689768228628811178674675428201562337517473743908335317826957562508264810166596690900504248486454303139775986932275380446958663672076692961060170870878014044970737195295949354016894582436055473862238504151235348612949555512898072562365430029780196470298878647061399267058946578719157538227817757882485975203498567765149404495454408780651985905000637109084199541808283858881158282269091477544562308943409814021911807717929269061016083836261230363350308606451608896437289503544661807684145728046695256967796263363453785273037764463710959089935849451491923447822709971954157527817537149319833267466409923056746457893489682102678966678229984058098244523830284322415949431395235012177155530986466947687780991121870219970004475149788058031758936631671090293845725337700493209133795074730187739675428546919625997925634035791111303915831273831633256131750823949508035312105932462114699493246073194063142932420663190460827152554020372274930726057793736359585204861790278473209175456166123057540767116276822084626645967069569087765346995243056177249029426702188680818451160649793946311028063896103734861475104545073989491968399628384312018787114826943157569664132782093323369334145058096466660568312657335791151094574997447879999521897084545050545288134366566402229813856068786302147576652509496141544941332096131876053798998299917629053327083379403833048526846421750760844018890951409216736600062601914270022782190457798925691336090475068004107232252349681592542474714819463736941507774660718599414205074191765137806668561933481906097778436150111568514438166362607349159793065556540475295163156834988257463511921300359237698961562792715308334915730039903604134749573764070146676491761078320239591740005370668375427056397231289907971977971326064802155128763862802389436188979923566990794539879385693143083393921668106503773663667611699933412412882044803289485077508776781873366161099038745789528375678809891252661387027910757972785343286414920421064491232830123241213305533569227560224073552120960606942003021895785804061398874923979607531249470176814070518388485104640878746790858633931398447929567764938421613895004512155526192854018617991373122685292940287777575037279595997134938820131721911925930799367543994653815220267997765343154607279943772204607562168695590020393092416729312482878062327298549027943876773616487950148678922896112593233105060834708847837813531744748701833315233610430878593606346187328621748755674217151257908775398616734522185965084808791939636236797272274607592068565138507095249286317485727731268462702368935448184775224747655996074808526162803428600485917785034257062596971688410697835215207613085338495799896070962350174632256665014418610151603154301110529474329371397289592541644139447415721926201417458333945147793902892637403944184322384401896102590097335885301856782664842870715659458403906805852746376202123398649259163041115100360144425849228316949728245753489460163385380611446729361575528006066525841670330978464142228561502839945783662469623569236675632932175347011765754659945468351838617248885192210300657787705959954452659341820117829442592839878177287634650597133032222799977557447206824454693528904719220813913953572473622953914631224754035603181224287938798184748790824235192404259074500045031591991577412882745473660107056270047169590446729368566579689166668672890204145740717706848479161926801817101231372986115531128196905278978004067588845895921031828632546692869882892197234983868350567508561229497964910602518567071290691947234573467233942134483693389152688211046694531552297724198481251959894512636741074159106927861416159730738272280748988931061132642235504386990958038423526276901218072402886903670735505917846732426781897612943316770908185913997513038955544995864453287235426356871779542631768168958343515624423172396656373104900066547043851001518834060388888628531002842759663322583802218356482299844388040612480616477261626113947879782627440842664978604535489565838439451431964438159211530590187547622941065040016411082396430516791313592840568145877496659064574884296571332877529372825190957328892295522814017733051609904483591993714452089557515383865483322117106437694570103523215802290281032484936874660550561635255625019863833546734579970401192105790826749268676488774586956889336882072633549078513980466725918225819750313017408810637556397960006605880480413438524799999772318988992184389312486540629468253836968983750773481979093662843643036810887034221426118240291618728853131482820584313095405927180860981137365322301227504509609436554780895799775528323669270020450152913206157890248412390263426757365657850880101412712496377895943757647361794929419315949302451939832908790378964257984266766980829307294075571696392892396693292613841069508325793708370156875681003310993606589791344188327980084448339775139171810594451024739532415351956956647508095194045403123678413204488977233776180515899023534307740051162530737548602393918239217524507441053785239078250757567491659874824342174012987163227140732628242338394027256142250528456710121597649398696809550572294154419033862687201325764338685458690444246324987753199707987294663062635953336038341915607557575162395104975683798077351271205212197451018717155469637307902437626826699182731325513023820463934652779493703991306978199549171890157750595323142835552971262862277795986824163052367737119643774101259340081099039081176579738064714045865313701078545430860876535022690908263661759360155740319052300051437406882815718278736240261275742920744169859569194763932484840996244222340948791435765052930543546285063874697187545236473715323346493507244749981313388977569924498589601904623863912163353397692775465435754879198803989335258174472849476933657904208696248462754199410951593790809106084030575794313014300070705986559750756491978941230921488886255727132083118121895533548063659290264992621811758924082664271085177535988777269371262173201672313748806837663865923548841941496883911569303622843991726271066148076932484179699878184753093641147246315679774808831817996256529097756963560555191464271905217277221518086352699389762332560568093185524667868382965726334401148363180286056300721362081135477769720003049673283158669201794359384733140288855707577245713437545261819883757697601177897095999278348807761881663115147567955187893385654887049289263363640453727793441493015139429879054084433311822917193975324287689025903309175469741040740818159230034690159533474909196927062900443270815211427521600156351437776129293441998323509619311314765070760375626505181729815691617715609707230094412601141531695085958077540024500309119503540422147925804756850115337394821356027837647905817842798042738847035924244854705043526582447983446036065938520775533852535673923842980080340756121795723628434094517638097975276780143254680473362998323379253610906987537959705650837797697318331873712920229178922749730525688954281874822241365224024461935070529161849353674560518414572085479412147109859152129051778917582767347957104760630718771622708992977646090765618489866875087566905954891295577848305825873522945983265086789381812009533734297401775439597129349770669315330430746282068111920951530502943415296385076592294076954289730975340540063296667623921625849877875807302066716682160425362954443933525095866522281713920917981587123169433175389887995815789152326513982630143513463312234256006164643514748455508638897707144800180650699064559936802173348362426212075888522507979315312221096508057338958495400559605560201881028897511675252360111823514463274252069806774632741232182402415527419966180679004170867166545022027935892019610559276670944320234977211571857791022228190940935607278051695396184082522,2917246755449416714423310841839662467903504361584929920693726007480483267233375869961156072188124070822165136655156388191766903412686838850890072892041200587298493368134656514683851103598664659120608283765883623309339826799867245964373329650406001505535575975632823859667644826851022066897465828710838497905583251079278636983802153092729521125577738021430038600128735098269758731489298385530699049553747954117499484119603241869944582773385689331769947439441102834456233118393178960224274998587692147711236566982764801163914001320884846955639519358067169313507665040360583234312136014281780554446532036578955903224815044380631985640994017923577723603719649151238969745987139995591293384679528458023439205211242074541193094969730152566096789794529135422855394172057681279083535184055496037028428861459205635399329767103733313867507962351951099311336736388088047360490063183170299097778485322956569167192354280264174286139345005244192127589420546703630971588756363009887191531069841470735053407313631432897909199120794981451472747102511766405135556888471225615601919480082872999738428469817421468384089059921200363366385035268410213307311462661414908279763118384496424989123999663625090314049528175183671364427576746779995796347898918970010325402210056406838999251658523764247362530592109332699492121480306101261314295492369129202144556637598217847824633503500261044587298958021831050879800906357105855198285568726834131471397511684959446411219813046965908850026363412902731285962878407833842556548233310283657145462062028095758472128621185284688328471568348173055477327012132808826787423148420897301792737213707205292166899606572935145254869494074317052529042856313397333194618420151692980439940074850011683362480888355396185837862262329933033781780772637011810009117512110173443061288279631525402113646663941646676908888732254284996507466365136698375904830812611968018223156092494511208479898810263604640840790588663895799502224495418089492658623560654059863415711045407238532889783283000976238273249705117028494626368677106590098994951990761966330867134372874310463046341940089946760370184574283202501868043729239980721797198166527344125884402336795529272748216808322289238562386164012047914104845371575618635054710199137232164162147003101275529848664186530187527123181395577524273159002919637037758027416183177013230632088919228802616178139179735371606398998460745080773140765045001294746774922586811649030756543882850192965412859226881878061312516270575775174177801012853805075020277243278764710793119964987895655531089599872285121040076906799131513402865287529899276103561415634608056701172275100358506210847632283471625379762526490800725749546653452681404962999435103226193629218893972136154001029431310776095998656978843085964790560848688179928775379428192618269152096473877430793784344077801479970691898886416356412292148859098328802441950115254259599689648334266960384651791198516490924419975303491550992355333939855887344439617738074060717614421232902374189779732149436310049749876131389590636843412070209559531028544832867521945995624482868813121203001861744546783761697285970708476054883937218627476047980071141919860526461135323008207470857077401281801887524044482775358740907786635195366136140766329401216801991116178931614685047715770427469646785509226232840424287433121840631928800231081057882526972826297534531266187493366392230861492143890104231904789440925626796509589299289,[⟨-3,3,0,33⟩,⟨-3,3,1,34⟩,⟨-3,3,2,43⟩,⟨-3,3,3,35⟩,⟨-3,3,4,42⟩,⟨-3,3,5,36⟩,⟨-3,3,6,41⟩,⟨-3,3,7,37⟩,⟨-3,3,8,40⟩,⟨-3,3,9,38⟩,⟨-3,3,10,39⟩,⟨-2,2,0,22⟩,⟨-2,2,1,23⟩,⟨-2,2,2,32⟩,⟨-2,2,3,24⟩,⟨-2,2,4,31⟩,⟨-2,2,5,25⟩,⟨-2,2,6,30⟩,⟨-2,2,7,26⟩,⟨-2,2,8,29⟩,⟨-2,2,9,27⟩,⟨-2,2,10,28⟩,⟨-2,3,0,33⟩,⟨-2,3,1,34⟩,⟨-2,3,2,43⟩,⟨-2,3,3,35⟩,⟨-2,3,4,42⟩,⟨-2,3,5,36⟩,⟨-2,3,6,41⟩,⟨-2,3,7,37⟩,⟨-2,3,8,40⟩,⟨-2,3,9,38⟩,⟨-2,3,10,39⟩,⟨-1,2,0,22⟩,⟨-1,2,1,23⟩,⟨-1,2,2,32⟩,⟨-1,2,3,24⟩,⟨-1,2,4,31⟩,⟨-1,2,5,25⟩,⟨-1,2,6,30⟩,⟨-1,2,7,26⟩,⟨-1,2,8,29⟩,⟨-1,2,9,27⟩,⟨-1,2,10,28⟩,⟨-1,3,0,33⟩,⟨-1,3,1,34⟩,⟨-1,3,2,43⟩,⟨-1,3,3,35⟩,⟨-1,3,4,42⟩,⟨-1,3,5,36⟩,⟨-1,3,6,41⟩,⟨-1,3,7,37⟩,⟨-1,3,8,40⟩,⟨-1,3,9,38⟩,⟨-1,3,10,39⟩,⟨-1,4,0,44⟩,⟨-1,4,1,45⟩,⟨-1,4,2,54⟩,⟨-1,4,3,46⟩,⟨-1,4,4,53⟩,⟨-1,4,5,47⟩,⟨-1,4,6,52⟩,⟨-1,4,7,48⟩,⟨-1,4,8,51⟩,⟨-1,4,9,49⟩,⟨-1,4,10,50⟩,⟨0,1,0,11⟩,⟨0,1,1,12⟩,⟨0,1,2,21⟩,⟨0,1,3,13⟩,⟨0,1,4,20⟩,⟨0,1,5,14⟩,⟨0,1,6,19⟩,⟨0,1,7,15⟩,⟨0,1,8,18⟩,⟨0,1,9,16⟩,⟨0,1,10,17⟩,⟨0,2,0,22⟩,⟨0,2,1,23⟩,⟨0,2,2,32⟩,⟨0,2,3,24⟩,⟨0,2,4,31⟩,⟨0,2,5,25⟩,⟨0,2,6,30⟩,⟨0,2,7,26⟩,⟨0,2,8,29⟩,⟨0,2,9,27⟩,⟨0,2,10,28⟩,⟨0,3,0,33⟩,⟨0,3,1,34⟩,⟨0,3,2,43⟩,⟨0,3,3,35⟩,⟨0,3,4,42⟩,⟨0,3,5,36⟩,⟨0,3,6,41⟩,⟨0,3,7,37⟩,⟨0,3,8,40⟩,⟨0,3,9,38⟩,⟨0,3,10,39⟩,⟨0,4,0,44⟩,⟨0,4,1,45⟩,⟨0,4,2,54⟩,⟨0,4,3,46⟩,⟨0,4,4,53⟩,⟨0,4,5,47⟩,⟨0,4,6,52⟩,⟨0,4,7,48⟩,⟨0,4,8,51⟩,⟨0,4,9,49⟩,⟨0,4,10,50⟩,⟨1,2,0,22⟩,⟨1,2,1,23⟩,⟨1,2,2,32⟩,⟨1,2,3,24⟩,⟨1,2,4,31⟩,⟨1,2,5,25⟩,⟨1,2,6,30⟩,⟨1,2,7,26⟩,⟨1,2,8,29⟩,⟨1,2,9,27⟩,⟨1,2,10,28⟩,⟨1,3,0,33⟩,⟨1,3,1,34⟩,⟨1,3,2,43⟩,⟨1,3,3,35⟩,⟨1,3,4,42⟩,⟨1,3,5,36⟩,⟨1,3,6,41⟩,⟨1,3,7,37⟩,⟨1,3,8,40⟩,⟨1,3,9,38⟩,⟨1,3,10,39⟩,⟨1,4,0,44⟩,⟨1,4,1,45⟩,⟨1,4,2,54⟩,⟨1,4,3,46⟩,⟨1,4,4,53⟩,⟨1,4,5,47⟩,⟨1,4,6,52⟩,⟨1,4,7,48⟩,⟨1,4,8,51⟩,⟨1,4,9,49⟩,⟨1,4,10,50⟩,⟨2,2,0,22⟩,⟨2,2,1,23⟩,⟨2,2,2,32⟩,⟨2,2,3,24⟩,⟨2,2,4,31⟩,⟨2,2,5,25⟩,⟨2,2,6,30⟩,⟨2,2,7,26⟩,⟨2,2,8,29⟩,⟨2,2,9,27⟩,⟨2,2,10,28⟩,⟨2,3,0,33⟩,⟨2,3,1,34⟩,⟨2,3,2,43⟩,⟨2,3,3,35⟩,⟨2,3,4,42⟩,⟨2,3,5,36⟩,⟨2,3,6,41⟩,⟨2,3,7,37⟩,⟨2,3,8,40⟩,⟨2,3,9,38⟩,⟨2,3,10,39⟩,⟨3,3,0,33⟩,⟨3,3,1,34⟩,⟨3,3,2,43⟩,⟨3,3,3,35⟩,⟨3,3,4,42⟩,⟨3,3,5,36⟩,⟨3,3,6,41⟩,⟨3,3,7,37⟩,⟨3,3,8,40⟩,⟨3,3,9,38⟩,⟨3,3,10,39⟩]⟩,
⟨0,0,0,0,0,[(0,2,1),(-2,-4,1),(0,-2,-2),(2,4,-2)],0,0,0,0,0,0,0,0,0,0,0,0,6902107445692823624727835338116217607809885828048262129022858462317870504212071392520729969339214507727112450116587772387390884357656657965779669938186983165122002215018607537076878536989343685124285317590109479293,36378608233393232417100821463850871604947845868380587,[⟨-3,1,0,12⟩,⟨-3,1,1,13⟩,⟨-3,1,2,21⟩,⟨-3,1,3,13⟩,⟨-3,1,4,20⟩,⟨-3,1,5,14⟩,⟨-3,1,6,19⟩,⟨-3,1,7,15⟩,⟨-3,1,8,18⟩,⟨-3,1,9,16⟩,⟨-3,1,10,17⟩]⟩,
⟨1,-4,2,0,0,[(0,2,3),(-2,-4,1),(2,4,-2)],0,2,3,4,0,0,0,0,22,0,0,0,73383392433959357271979681021991362897055904934377105834153779022421194950098724271275297393464101854914643064825435267457034123393586920625631941933531633407279469093141655699076753424672910310999746347534326345983543568894236603368121976528906023783113147277628944163150449004431305454561915859513685221578688282067998211535571296086958887384103714847131840118996397211179024027635621736513168175876509352553765011898834247941274396534325397620011257382297926893288275553227366900835286303627489949991897917175796179492659337960693577063211535287775677391837092876086050250244266625411982930497293258583866427490485175954375343476669610684229725293607707813366972960403835162245055194462840533075552220177596897266630377138078018118691418452988993970443909519231757832759158259325027817213781943427071624386374296369296962267401318449291401703438726187696510,32419164278892401474295486309852314693764286282024137775514933982221912405454443237560150258849310415070396508081928566552218856224665930263453668704993406841751814543696773154601712154828762647547114526594720542,[⟨-7,3,0,34⟩,⟨-7,3,1,35⟩,⟨-7,3,2,43⟩,⟨-7,3,3,35⟩,⟨-7,3,4,42⟩,⟨-7,3,5,36⟩,⟨-7,3,6,41⟩,⟨-7,3,7,37⟩,⟨-7,3,8,40⟩,⟨-7,3,9,38⟩,⟨-7,3,10,39⟩,⟨-5,2,0,23⟩,⟨-5,2,1,24⟩,⟨-5,2,2,32⟩,⟨-5,2,3,24⟩,⟨-5,2,4,31⟩,⟨-5,2,5,25⟩,⟨-5,2,6,30⟩,⟨-5,2,7,26⟩,⟨-5,2,8,29⟩,⟨-5,2,9,27⟩,⟨-5,2,10,28⟩]⟩,
⟨1,-2,0,0,0,[(-2,-4,3),(0,2,1),(0,-2,-2)],-2,-4,3,4,0,0,0,0,2,0,0,0,37607615863400827430583267530144063046481258952196240775481060080970975204715505561836080807017361436201451869065595864938915090305307716414551048471181710571846057752189230848473594389884628357363355825797730215757065142916512130628227464135709143487085320698897289821518145999602704360919406864768269114592494708677934271155152879792100242574096112482051171575527958792024732597260975216092535446975694218194054567214284993359230877921379134462259857956889139191898880274027332621990069701398542346777155559048480067947353068393931958753414519518088560455720689745584791145191638351470882150002938474139774012979382899892563692398971432706205592078136218725933194193751247669055428574819151202981584676749633291648487398196613992077795221591951204488267161260486734407853908677264970915345698240312174652795704006101359710817624739651946629556435396775092605,32420448511354822682801885299645972365096057728460372866676856381924549445263407741581079416049197877634603540137423817305232818080221888423113935150794419828072816106133528786554194986901295131188462844874809771,[⟨-5,1,0,14⟩,⟨-5,1,1,15⟩,⟨-5,1,2,22⟩,⟨-5,1,3,15⟩,⟨-5,1,4,21⟩,⟨-5,1,5,16⟩,⟨-5,1,6,20⟩,⟨-5,1,7,17⟩,⟨-5,1,8,19⟩,⟨-5,1,9,18⟩,⟨-5,1,10,19⟩,⟨-4,1,0,13⟩,⟨-4,1,1,14⟩,⟨-4,1,2,21⟩,⟨-4,1,3,14⟩,⟨-4,1,4,20⟩,⟨-4,1,5,15⟩,⟨-4,1,6,19⟩,⟨-4,1,7,16⟩,⟨-4,1,8,18⟩,⟨-4,1,9,17⟩,⟨-4,1,10,18⟩]⟩,
⟨2,-4,2,-2,0,[(0,2,3),(-2,-4,3)],0,2,3,4,-2,-4,3,4,22,2,1,11,78100547560898584343380085661910214670956342668120386044889937752832678573423481181117979626417964691559653584672438401154634416655263692951725035610513947010699811362499551497784367451378953937252024337729853298947531181961545686606987115493221557899375197907693876556364945275263534497209613197974853870196723702211425874768834680712720933638521594007873868786569696148074865669327133771759616630504036981009426738733160871921502989464708185185596079289499274075987757598470960462661366667257567529417589224864201589050644378436183492938585010253877354684761840403846262418513636464183675660281817677519692263075410782329555878242347935765940252275942231501394472443223171018846709601770539858386881225925432767495728697989895121891351295812570116044759152441932505763634138374432999890044322531794784748945498684265606673478530264342346077634851668633385165025985549763366766959792045609053141771672414856544155562252297402753507302799776905583544678252241367589798975042366462450443405980799619244428571100692288046978320748066094449067100012657864378901931235367182164137926164592491555506516970271254657394879665507530300958749109523262074722448089031452442618588766459444828490523908906588884911638148063858045134105503273110148638696779941270203801884531333427595410598213040882689265741218136413200096568942924665966562272025362703172738194994624753231163404638710128047742260868565865454579829961591446241560901710424843017811357210579990218554714817013311319729858749272373870363752868682892634678324782798014789317405507562314360570649850308627526386810038240670222414895769869410724689440535032359387805024070986988480336027347100431039587693034000716800057000084313258135909241999457269036310555940764874630438875683701512115668006524649598886982790017377104019364967712835649853917469642094885051334606756259266291967475588668793953457765024451894518813644300065825760936850686049665033386945979106895318222111734521213334084725502347505083859204007554383695805364879733137225316341210135319622138265417299477732595192844088381241662152427462730199204661925090512991256817024381683296008847648764434160628336641562982314765087643665470580666408791165894087879349283296413025969123753885946585317478753653758109669395964971095906314168650753794541738931970553392594219752924934425225269030280502681122968473331819776738500574872377132712246790565853637522992749533319715239176791270018693460901447322126813059463130865030194134279780753010297784010213631773313612086873297780523551364696984135263124340356841574939104171715842833374949995993034550978615149484013993607101088315357332310984641233047093343478421799381414295986293841203881041277884131138215684640095893289520586022468484295189551923553715535651280094827183928583896930279683414940499341644697859608723960641540704292933027970237847945317045733330949063957345943698162601464102564769406411453816658186420071331415998880596449000380124487273668637596226764603407617325893008617180296919117469332208159405575624260969054285952901045745444801433284989951622560576050739531586204276783741245973430653272273158960638311854988056816435907903245415112623332441400597026210732791173529176865615282075045751134505899947626303307175920765750657341518872476547760009078789057117901559861117326173360458618381774726792818423034224403604031422463608862681424525453195874664848772136772362444568819491082764143754335383925971082277180261166850412234840698028849492336545392214398,19866979707812953699245126951539105285240612360142820603403627825306957404318538812259924792771732707560169853258909920230283059947861288676748551856502112312865999219111357159167017645571214209724772667254191042387057852193211946435866393883690917804520894967579630824578235376547968897484484893511220155853735547354313485281319122135676399391299136302986979542725745346733126898719030436314762274688918118335527613542144604696450810064469442841201938301867761159613489036168680489352364431069160157812196117545903662564344423284617541625035833577541622345735694814428014676801387570477949701213934738316345625158746998694386265839558292394103908705945659158093368142225375981408604310569613266195689550708584095081261331990673275412481940988686692902987297227565210386509897497592417787694247707495002371032389099291065832108494930023836859392798,[⟨-9,3,0,36⟩,⟨-9,3,1,37⟩,⟨-9,3,2,44⟩,⟨-9,3,3,37⟩,⟨-9,3,4,43⟩,⟨-9,3,5,38⟩,⟨-9,3,6,42⟩,⟨-9,3,7,39⟩,⟨-9,3,8,41⟩,⟨-9,3,9,40⟩,⟨-9,3,10,41⟩,⟨-8,3,0,35⟩,⟨-8,3,1,36⟩,⟨-8,3,2,43⟩,⟨-8,3,3,36⟩,⟨-8,3,4,42⟩,⟨-8,3,5,37⟩,⟨-8,3,6,41⟩,⟨-8,3,7,38⟩,⟨-8,3,8,40⟩,⟨-8,3,9,39⟩,⟨-8,3,10,40⟩,⟨-7,2,0,25⟩,⟨-7,2,1,26⟩,⟨-7,2,2,33⟩,⟨-7,2,3,26⟩,⟨-7,2,4,32⟩,⟨-7,2,5,27⟩,⟨-7,2,6,31⟩,⟨-7,2,7,28⟩,⟨-7,2,8,30⟩,⟨-7,2,9,29⟩,⟨-7,2,10,30⟩,⟨-6,2,0,24⟩,⟨-6,2,1,25⟩,⟨-6,2,2,32⟩,⟨-6,2,3,25⟩,⟨-6,2,4,31⟩,⟨-6,2,5,26⟩,⟨-6,2,6,30⟩,⟨-6,2,7,27⟩,⟨-6,2,8,29⟩,⟨-6,2,9,28⟩,⟨-6,2,10,29⟩]⟩,
⟨2,-2,0,-2,-1,[(-1,2,1),(0,-2,1)],-1,2,1,2,0,-2,1,2,2,11,11,2,33384191112016993253796630840285422657622842674857782814987297059427729638927109340465749432190559832572903961285033885632018183353742121509820100603514904730743192226241186931299711335875446598890806566364672009989715288131577434416552292107371915711463596203279813244845919369375222587983686426165270342187004699407258483561702463719842128150395988892243730431865124759127826358367699317815708520854539359563441235796678770571387682749983747925215474739904561960729428116378981088402863653677304394405081920032176845179551761157954294425016457311529945832070615205286549601394264523789748888011946784495109845021582814703617638569656948730428649532137518725596639608798149729693544642930082705834667616944428791949372077818735451551958571401571410533480580590805421910305488734216248975636183664734470460193778652418559506095195784775469894253867035542218129257339883849770400658697981896147756244294190259147390252539778671802034797741015500486081155462926773085948532066351833194110435055956451763653651029957386132289757538478399577564483445186446834730884453436989381702055751381315940666976634599136534258384124285931361631827559115140180064314894481630354436669228545861778330915938590438018318994712631166938769536650328187364133158721829456342614184869173564506759330792011945014370263969769575610076061145742857691520363136640220844308581940035064500927528120814353554124317376232346142639322244335488840574406387627791461964797490152973057620909296451782403978769594367032333784207133687708481219741649572149694244207661883272344666545373032519956099878292981229863099467961671418370698755903555428719639975303925694724280235674749928980507482490966999401112859005705056627932989737520981650051628155502846335,1839910467891862038485170618412815790034626879926903547159705663741269075253927043578130254197712714558371926793500256788060110699084174997899173803281187337189345677684145211931432705310989717398098663995352779858438394329575373776037088367882362706182163298012123565880072474745375198001797333885825898720645076639792815726447311496381183166254694278815123362777236718245918079878773196523873037965310830182344774777782335,[⟨-4,-1,0,13⟩,⟨-4,-1,1,12⟩,⟨-4,-1,2,5⟩,⟨-4,-1,3,11⟩,⟨-4,-1,4,5⟩,⟨-4,-1,5,10⟩,⟨-4,-1,6,6⟩,⟨-4,-1,7,9⟩,⟨-4,-1,8,7⟩,⟨-4,-1,9,9⟩,⟨-4,-1,10,8⟩,⟨-3,-1,0,12⟩,⟨-3,-1,1,11⟩,⟨-3,-1,2,4⟩,⟨-3,-1,3,10⟩,⟨-3,-1,4,4⟩,⟨-3,-1,5,9⟩,⟨-3,-1,6,5⟩,⟨-3,-1,7,8⟩,⟨-3,-1,8,6⟩,⟨-3,-1,9,8⟩,⟨-3,-1,10,7⟩]⟩]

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
def Avals : List ℕ := [1,4,10,14,18,24,28,34,38,42,48,52,56,62,66,70,76,80,86,90,94,100,104,108,114,118,122,128,132,138,142,146,152,156,160,166,170,174,180,184,190,194,198,204,208,212,218,222,226,232,236,242,246,250,256,260,264,270,274,278,284,288,294,298,302,308,312,316,322,326,330,336,340,346,350,354,360,364,368,374,378,382,388,392,398,402,406,412,416,420,426,430,434,440,444,450,454,458,464,468,472,478,482,486,492,496,502,506,510,516,520,524,530,534,538,544,548,554,558,562,568,572]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA0 : (List.range' 0 4).map cfg.Af = [1,4,10,14] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA1 : (List.range' 4 4).map cfg.Af = [18,24,28,34] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA2 : (List.range' 8 4).map cfg.Af = [38,42,48,52] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA3 : (List.range' 12 4).map cfg.Af = [56,62,66,70] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA4 : (List.range' 16 4).map cfg.Af = [76,80,86,90] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA5 : (List.range' 20 4).map cfg.Af = [94,100,104,108] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA6 : (List.range' 24 4).map cfg.Af = [114,118,122,128] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA7 : (List.range' 28 4).map cfg.Af = [132,138,142,146] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA8 : (List.range' 32 4).map cfg.Af = [152,156,160,166] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA9 : (List.range' 36 4).map cfg.Af = [170,174,180,184] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA10 : (List.range' 40 4).map cfg.Af = [190,194,198,204] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA11 : (List.range' 44 4).map cfg.Af = [208,212,218,222] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA12 : (List.range' 48 4).map cfg.Af = [226,232,236,242] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA13 : (List.range' 52 4).map cfg.Af = [246,250,256,260] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA14 : (List.range' 56 4).map cfg.Af = [264,270,274,278] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA15 : (List.range' 60 4).map cfg.Af = [284,288,294,298] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA16 : (List.range' 64 4).map cfg.Af = [302,308,312,316] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA17 : (List.range' 68 4).map cfg.Af = [322,326,330,336] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA18 : (List.range' 72 4).map cfg.Af = [340,346,350,354] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA19 : (List.range' 76 4).map cfg.Af = [360,364,368,374] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA20 : (List.range' 80 4).map cfg.Af = [378,382,388,392] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA21 : (List.range' 84 4).map cfg.Af = [398,402,406,412] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA22 : (List.range' 88 4).map cfg.Af = [416,420,426,430] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA23 : (List.range' 92 4).map cfg.Af = [434,440,444,450] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA24 : (List.range' 96 4).map cfg.Af = [454,458,464,468] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA25 : (List.range' 100 4).map cfg.Af = [472,478,482,486] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA26 : (List.range' 104 4).map cfg.Af = [492,496,502,506] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA27 : (List.range' 108 4).map cfg.Af = [510,516,520,524] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA28 : (List.range' 112 4).map cfg.Af = [530,534,538,544] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA29 : (List.range' 116 4).map cfg.Af = [548,554,558,562] := by decide +kernel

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
theorem hsmall : ∀ n < 13, GalCert.conv a [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1] n = ([1, 3, 6, 4, 4, 6, 4, 6, 4, 4, 6, 3, 1] : List ℤ).getD n 0 := by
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

end P310378

open PowerSeries OMA.S_oeis_a310378 in
theorem OMA.solution : type_of% @OMA.S_oeis_a310378.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 13 := ⟨n - 13, by omega⟩
    have h := P310378.hrec k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    rw [show k + 13 - 1 = k + 12 by omega,
      show k + 13 - 11 = k + 2 by omega,
      show k + 13 - 12 = k + 1 by omega,
      P310378.ha (k + 13) (by omega),
      P310378.ha (k + 12) (by omega),
      P310378.ha (k + 2) (by omega),
      P310378.ha (k + 1) (by omega)]
    linarith
  · have hD : (X^12 - X^11 - X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : (X^12 + 3*X^11 + 6*X^10 + 4*X^9 + 4*X^8 + 6*X^7 + 4*X^6 + 6*X^5 + 4*X^4 + 4*X^3 + 6*X^2 + 3*X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 3, 6, 4, 4, 6, 4, 6, 4, 4, 6, 3, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from P310378.hc P310378.hV a P310378.ha _ _ 13 (by decide) (by decide) P310378.hgfw P310378.hsmall
