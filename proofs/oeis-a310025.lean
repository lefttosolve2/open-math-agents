import OMAStatements.S_oeis_a310025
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
def Region.dflt : Region m := ⟨0, 0, 0, 0, 0, [], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, []⟩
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

def val (r b k j : ℕ) : ℕ := (C.bas r b).v + C.L * (k + j)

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
  decide (C.L * (t.ka + t.ja) ≤ C.L * kk) && decide (C.L * (t.kb + t.jb) ≤ C.L * jj) &&
  decide (B'.v + C.L * (t.kc + t.jc) ≤ B.v + C.L * (kk + jj) + 1)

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
  decide (C.L * (t.ka + t.ja) = C.L * kk) && decide (C.L * (t.kb + t.jb) = C.L * jj) &&
  decide (B'.v + C.L * (t.kc + t.jc) + 1 = B.v + C.L * (kk + jj))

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

def offs (R : Region m) (dx dy : ℤ) : ℕ × ℕ :=
  (if R.kind = 0 then 0 else ((R.px * dx + R.py * dy) / R.pM).toNat,
   if R.kind ≤ 1 then 0 else ((R.qx * dx + R.qy * dy) / R.qM).toNat)

def tgetN (T B k : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight T (Nat.mul B k)) 2047

def ci (k j : ℕ) : ℕ := (if k = 0 then 0 else 1) + (if j = 0 then 0 else 2)
def kkOf (c : ℕ) : ℕ := c % 2
def jjOf (c : ℕ) : ℕ := c / 2

def findOut (R : Region m) (B : Base m) (b e c : ℕ) : Tgt :=
  let kk := kkOf c; let jj := jjOf c
  let d := (C.adj B.i).getD e edflt
  let vx := B.x + d.1 + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux
  let vy := B.y + d.2.1 + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy
  let pk := Nat.land (Nat.shiftRight R.outN (Nat.mul 9
    (Nat.add (Nat.mul (Nat.add (Nat.mul b 4) e) (ncases R.kind)) c))) 511
  let r2 := Nat.land pk 15
  let b2 := Nat.shiftRight pk 4
  let R2 := C.reg r2
  let kc := if R2.kind = 0 then 0 else ((R2.px * vx + R2.py * vy - R2.pc) / R2.pM).toNat
  let jc := if R2.kind ≤ 1 then 0 else ((R2.qx * vx + R2.qy * vy - R2.qc) / R2.qM).toNat
  let oT := offs R2 ((kk : ℤ) * R.Tx) ((kk : ℤ) * R.Ty)
  let oU := offs R2 ((jj : ℤ) * R.Ux) ((jj : ℤ) * R.Uy)
  ⟨r2, b2, oT.1, oU.1, kc, oT.2, oU.2, jc, 0⟩

def findPred (R : Region m) (B : Base m) (b c : ℕ) : Tgt :=
  let kk := kkOf c; let jj := jjOf c
  let pk := Nat.land (Nat.shiftRight R.predN (Nat.mul 11
    (Nat.add (Nat.mul b (ncases R.kind)) c))) 2047
  let r2 := Nat.land pk 15
  let b2 := Nat.land (Nat.shiftRight pk 4) 31
  let e2 := Nat.shiftRight pk 9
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
      C.okPred R B (kkOf c) (jjOf c) (C.findPred R B b c)) &&
  (List.range R.bases.length).all (fun b2 =>
    decide (b2 = b) || !(decide ((C.bas r b2).x = B.x ∧ (C.bas r b2).y = B.y ∧ (C.bas r b2).i = B.i)))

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
  (List.range C.regs.length).all (fun r => okRegCoord (C.reg r) &&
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

theorem aff_le {vB vB' L ka kb kc ja jb jc kk jj K1 J1 : ℕ} (h1 : L * (ka + ja) ≤ L * kk)
    (h2 : L * (kb + jb) ≤ L * jj) (h3 : vB' + L * (kc + jc) ≤ vB + L * (kk + jj) + 1) :
    vB' + L * ((ka * K1 + kb * J1 + kc) + (ja * K1 + jb * J1 + jc)) ≤
      vB + L * ((kk * K1 + kk) + (jj * J1 + jj)) + 1 := by
  have e1 : vB' + L * ((ka * K1 + kb * J1 + kc) + (ja * K1 + jb * J1 + jc)) =
      (vB' + L * (kc + jc)) + K1 * (L * (ka + ja)) + J1 * (L * (kb + jb)) := by ring
  have e2 : vB + L * ((kk * K1 + kk) + (jj * J1 + jj)) + 1 =
      (vB + L * (kk + jj) + 1) + K1 * (L * kk) + J1 * (L * jj) := by ring
  rw [e1, e2]
  exact Nat.add_le_add (Nat.add_le_add h3 (Nat.mul_le_mul_left _ h1)) (Nat.mul_le_mul_left _ h2)

theorem aff_eq {vB vB' L ka kb kc ja jb jc kk jj K1 J1 : ℕ} (h1 : L * (ka + ja) = L * kk)
    (h2 : L * (kb + jb) = L * jj) (h3 : vB' + L * (kc + jc) + 1 = vB + L * (kk + jj)) :
    vB' + L * ((ka * K1 + kb * J1 + kc) + (ja * K1 + jb * J1 + jc)) + 1 =
      vB + L * ((kk * K1 + kk) + (jj * J1 + jj)) := by
  have e1 : vB' + L * ((ka * K1 + kb * J1 + kc) + (ja * K1 + jb * J1 + jc)) + 1 =
      (vB' + L * (kc + jc) + 1) + K1 * (L * (ka + ja)) + J1 * (L * (kb + jb)) := by ring
  have e2 : vB + L * ((kk * K1 + kk) + (jj * J1 + jj)) =
      (vB + L * (kk + jj)) + K1 * (L * kk) + J1 * (L * jj) := by ring
  rw [e1, e2, h1, h2, h3]

structure Facts (C : Cfg m) : Prop where
  Lpos : 0 < C.L
  r0 : C.r0 < C.regs.length
  b0 : C.b0 < (C.reg C.r0).bases.length
  v0 : (C.bas C.r0 C.b0).v = 0
  d0 : C.dec C.r0 C.b0 0 0 = C.x0
  reg : ∀ r < C.regs.length, okRegCoord (C.reg r) = true
  base : ∀ r < C.regs.length, ∀ b < (C.reg r).bases.length, C.okBase r b = true
  cert : ∀ r1 < C.regs.length, ∀ r2 < C.regs.length, r1 ≠ r2 → C.hasCert r1 r2 = true

theorem facts (hc : C.check = true) : Facts C := by
  unfold check at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hc
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ?_⟩
  · intro r hr
    have := all_range h6 hr
    simp only [Bool.and_eq_true] at this
    exact this.1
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
    (∀ b2 < (C.reg r).bases.length, (C.bas r b2).x = (C.bas r b).x → (C.bas r b2).y = (C.bas r b).y →
      (C.bas r b2).i = (C.bas r b).i → b2 = b) := by
  unfold okBase at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨hz, hco⟩, hk⟩, h0⟩, ho⟩, hp⟩, hd⟩ := h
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
  · intro b2 hb2 hx hy hi
    have := all_range hd hb2
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at this
    rcases this with h | h
    · exact h
    · exact absurd ⟨hx, hy, hi⟩ h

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

theorem dec_inj (hc : C.check = true) {r b k j r' b' k' j' : ℕ} (hv : C.Valid r b k j)
    (hv' : C.Valid r' b' k' j') (h : C.dec r b k j = C.dec r' b' k' j') :
    r = r' ∧ b = b' ∧ k = k' ∧ j = j' := by
  have F := facts C hc
  by_cases hr : r = r'
  · subst hr
    refine ⟨rfl, ?_⟩
    obtain ⟨hr, hb, hk1, hj1⟩ := hv
    obtain ⟨-, hb', hk1', hj1'⟩ := hv'
    obtain ⟨-, hco, hK, -, -, -, hd⟩ := okBase_parts (F.base r hr b hb)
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
    exact (hd b' hb' (by linarith) (by linarith) hi.symm).symm
  · exfalso
    have z1 := zone_sound hc hv
    have z2 := zone_sound hc hv'
    rw [← h] at z2
    exact no_two_zones hc hv.1 hv'.1 hr _ _ z1 z2

theorem val_zero (hc : C.check = true) {r b k j : ℕ} (hv : C.Valid r b k j)
    (h0 : C.val r b k j = 0) : C.dec r b k j = C.x0 := by
  have F := facts C hc
  obtain ⟨hr, hb, -, -⟩ := hv
  obtain ⟨-, -, -, hz, -, -, -⟩ := okBase_parts (F.base r hr b hb)
  unfold val at h0
  have hv0 : (C.bas r b).v = 0 := by omega
  have hkj : C.L * (k + j) = 0 := by omega
  rcases Nat.mul_eq_zero.mp hkj with h | h
  · exact absurd h (Nat.pos_iff_ne_zero.mp F.Lpos)
  · have hk : k = 0 := by omega
    have hj : j = 0 := by omega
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

def pcard (C : Cfg m) (r b n : ℕ) : ℕ :=
  if (C.reg r).kind = 0 then (if (C.bas r b).v = n then 1 else 0)
  else if (C.bas r b).v ≤ n ∧ C.L ∣ (n - (C.bas r b).v) then
    (if (C.reg r).kind = 1 then 1 else (n - (C.bas r b).v) / C.L + 1) else 0

def A (C : Cfg m) (n : ℕ) : ℕ :=
  ((List.range C.regs.length).map (fun r =>
    ((List.range (C.reg r).bases.length).map (fun b => C.pcard r b n)).sum)).sum

theorem emb_inj (r b : ℕ) : Function.Injective (fun p : ℕ × ℕ => (r, b, p.1, p.2)) := by
  intro p q h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.2.2.1 h.2.2.2

def piece (C : Cfg m) (r b n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  if (C.reg r).kind = 0 then (if (C.bas r b).v = n then {(r, b, 0, 0)} else ∅)
  else if (C.bas r b).v ≤ n ∧ C.L ∣ (n - (C.bas r b).v) then
    (if (C.reg r).kind = 1 then {(r, b, (n - (C.bas r b).v) / C.L, 0)}
     else (Finset.HasAntidiagonal.antidiagonal ((n - (C.bas r b).v) / C.L) : Finset (ℕ × ℕ)).map ⟨_, emb_inj r b⟩)
  else ∅

def Sph (C : Cfg m) (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range C.regs.length).biUnion fun r =>
    (Finset.range (C.reg r).bases.length).biUnion fun b => C.piece r b n

variable {C : Cfg m}

theorem val_iff {v L s n : ℕ} (hL : 0 < L) :
    v + L * s = n ↔ v ≤ n ∧ L ∣ (n - v) ∧ s = (n - v) / L := by
  constructor
  · rintro rfl
    refine ⟨by omega, ⟨s, by omega⟩, ?_⟩
    rw [show v + L * s - v = L * s by omega, Nat.mul_div_cancel_left _ hL]
  · rintro ⟨h1, h2, rfl⟩
    rw [Nat.mul_div_cancel' h2]; omega

theorem mem_piece (hL : 0 < C.L) {r b n r' b' k j : ℕ} :
    (r', b', k, j) ∈ C.piece r b n ↔ r' = r ∧ b' = b ∧ (1 ≤ (C.reg r).kind ∨ k = 0) ∧
      (2 ≤ (C.reg r).kind ∨ j = 0) ∧ C.val r b k j = n := by
  unfold piece val
  by_cases h0 : (C.reg r).kind = 0
  · simp only [h0, if_true]
    by_cases h1 : (C.bas r b).v = n
    · simp only [h1, if_true, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨rfl, rfl, Or.inr rfl, Or.inr rfl, by simp⟩
      · rintro ⟨rfl, rfl, hk, hj, hv⟩
        have hk' : k = 0 := by omega
        have hj' : j = 0 := by omega
        exact ⟨rfl, rfl, hk', hj'⟩
    · simp only [h1, if_false, Finset.notMem_empty, false_iff]
      rintro ⟨rfl, rfl, hk, hj, hv⟩
      have hk' : k = 0 := by omega
      have hj' : j = 0 := by omega
      subst hk' hj'
      simp at hv
      exact h1 hv
  · simp only [h0, if_false]
    by_cases h1 : (C.bas r b).v ≤ n ∧ C.L ∣ (n - (C.bas r b).v)
    · simp only [h1, and_self, if_true]
      by_cases h2 : (C.reg r).kind = 1
      · simp only [h2, if_true, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl, rfl, rfl⟩
          refine ⟨rfl, rfl, Or.inl (by omega), Or.inr rfl, ?_⟩
          rw [add_zero]
          exact (val_iff hL).mpr ⟨h1.1, h1.2, rfl⟩
        · rintro ⟨rfl, rfl, hk, hj, hv⟩
          have hj' : j = 0 := by omega
          subst hj'
          rw [add_zero] at hv
          exact ⟨rfl, rfl, ((val_iff hL).mp hv).2.2, rfl⟩
      · simp only [h2, if_false]
        rw [Finset.mem_map]
        constructor
        · rintro ⟨⟨p1, p2⟩, hp, he⟩
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          simp only [Function.Embedding.coeFn_mk, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl, rfl, rfl⟩ := he
          refine ⟨rfl, rfl, Or.inl (by omega), Or.inl (by omega), ?_⟩
          exact (val_iff hL).mpr ⟨h1.1, h1.2, hp⟩
        · rintro ⟨rfl, rfl, -, -, hv⟩
          exact ⟨(k, j), Finset.HasAntidiagonal.mem_antidiagonal.mpr ((val_iff hL).mp hv).2.2, rfl⟩
    · simp only [h1, if_false, Finset.notMem_empty, false_iff]
      rintro ⟨rfl, rfl, -, -, hv⟩
      have := (val_iff hL).mp hv
      exact h1 ⟨this.1, this.2.1⟩

theorem mem_Sph (hL : 0 < C.L) {n r b k j : ℕ} :
    (r, b, k, j) ∈ C.Sph n ↔ C.Valid r b k j ∧ C.val r b k j = n := by
  unfold Sph Valid
  simp only [Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨r', hr', b', hb', h⟩
    obtain ⟨rfl, rfl, hk, hj, hv⟩ := (mem_piece hL).mp h
    exact ⟨⟨hr', hb', hk, hj⟩, hv⟩
  · rintro ⟨⟨hr, hb, hk, hj⟩, hv⟩
    exact ⟨r, hr, b, hb, (mem_piece hL).mpr ⟨rfl, rfl, hk, hj, hv⟩⟩

theorem piece_fst (hL : 0 < C.L) {r b n : ℕ} {c : ℕ × ℕ × ℕ × ℕ} (h : c ∈ C.piece r b n) :
    c.1 = r ∧ c.2.1 = b := by
  obtain ⟨r', b', k, j⟩ := c
  have := (mem_piece hL).mp h
  exact ⟨this.1, this.2.1⟩

theorem card_piece (r b n : ℕ) : (C.piece r b n).card = C.pcard r b n := by
  unfold piece pcard
  split_ifs <;> simp

theorem lsum_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp

theorem card_Sph (hL : 0 < C.L) (n : ℕ) : (C.Sph n).card = C.A n := by
  unfold Sph A
  rw [Finset.card_biUnion, lsum_range]
  · apply Finset.sum_congr rfl
    intro r _
    rw [Finset.card_biUnion, lsum_range]
    · apply Finset.sum_congr rfl
      intro b _
      exact card_piece r b n
    · intro b1 _ b2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro c h1 h2
      exact hne ((piece_fst hL h1).2.symm.trans (piece_fst hL h2).2)
  · intro r1 _ r2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro c h1 h2
    simp only [Finset.mem_biUnion] at h1 h2
    obtain ⟨b1, -, h1⟩ := h1
    obtain ⟨b2, -, h2⟩ := h2
    exact hne ((piece_fst hL h1).1.symm.trans (piece_fst hL h2).1)

theorem ball_mono (n : ℕ) : ball C.adj C.x0 n ⊆ ball C.adj C.x0 (n + 1) := by
  intro x hx
  simp only [ball, Finset.mem_union]
  exact Or.inl hx

theorem sphere_eq (hc : C.check = true) (n : ℕ) :
    ball C.adj C.x0 (n + 1) \ ball C.adj C.x0 n =
      (C.Sph (n + 1)).image (fun c => C.dec c.1 c.2.1 c.2.2.1 c.2.2.2) := by
  have F := facts C hc
  ext x
  rw [Finset.mem_sdiff, Finset.mem_image, ball_iff hc, ball_iff hc]
  constructor
  · rintro ⟨⟨r, b, k, j, hv, hle, rfl⟩, hn⟩
    refine ⟨(r, b, k, j), (mem_Sph F.Lpos).mpr ⟨hv, ?_⟩, rfl⟩
    by_contra hne
    exact hn ⟨r, b, k, j, hv, by omega, rfl⟩
  · rintro ⟨⟨r, b, k, j⟩, hc', rfl⟩
    obtain ⟨hv, hval⟩ := (mem_Sph F.Lpos).mp hc'
    refine ⟨⟨r, b, k, j, hv, hval.le, rfl⟩, ?_⟩
    rintro ⟨r', b', k', j', hv', hle, hd⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := dec_inj hc hv' hv hd
    omega

theorem card_step (hc : C.check = true) (n : ℕ) :
    ((ball C.adj C.x0 (n + 1)).card : ℤ) - (ball C.adj C.x0 n).card = C.A (n + 1) := by
  have F := facts C hc
  have h1 := Finset.card_sdiff_add_card_eq_card (ball_mono (C := C) n)
  have h2 : (ball C.adj C.x0 (n + 1) \ ball C.adj C.x0 n).card = C.A (n + 1) := by
    rw [sphere_eq hc, Finset.card_image_of_injOn, card_Sph F.Lpos]
    rintro ⟨r, b, k, j⟩ h1 ⟨r', b', k', j'⟩ h2 hd
    obtain ⟨hv, -⟩ := (mem_Sph F.Lpos).mp h1
    obtain ⟨hv', -⟩ := (mem_Sph F.Lpos).mp h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := dec_inj hc hv hv' hd
    rfl
  omega

theorem pcard_rec (hL : 0 < C.L) {r b n : ℕ} (hv : (C.bas r b).v < n) :
    C.pcard r b (n + 2 * C.L) + C.pcard r b n = 2 * C.pcard r b (n + C.L) := by
  unfold pcard
  set v := (C.bas r b).v
  have e2 : n + 2 * C.L - v = (n - v) + C.L * 2 := by omega
  have e1 : n + C.L - v = (n - v) + C.L * 1 := by omega
  rw [e2, e1]
  have d2 : C.L ∣ (n - v) + C.L * 2 ↔ C.L ∣ (n - v) :=
    (Nat.dvd_add_left (Dvd.intro 2 rfl))
  have d1 : C.L ∣ (n - v) + C.L * 1 ↔ C.L ∣ (n - v) :=
    (Nat.dvd_add_left (Dvd.intro 1 rfl))
  have q2 : ((n - v) + C.L * 2) / C.L = (n - v) / C.L + 2 := by
    rw [Nat.add_mul_div_left _ _ hL]
  have q1 : ((n - v) + C.L * 1) / C.L = (n - v) / C.L + 1 := by
    rw [Nat.add_mul_div_left _ _ hL]
  simp only [d2, d1, q2, q1]
  split_ifs <;> omega

theorem A_rec (hc : C.check = true) {V : ℕ}
    (hV : ∀ r < C.regs.length, ∀ b < (C.reg r).bases.length, (C.bas r b).v ≤ V) {n : ℕ}
    (hn : V < n) : C.A (n + 2 * C.L) + C.A n = 2 * C.A (n + C.L) := by
  have F := facts C hc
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
  exact pcard_rec F.Lpos (lt_of_le_of_lt (hV r hr b hb) hn)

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
    (List.range (C.reg r).bases.length).all (fun b => decide ((C.bas r b).v ≤ V)))

theorem vbound_spec {V : ℕ} (h : C.vbound V = true) :
    ∀ r < C.regs.length, ∀ b < (C.reg r).bases.length, (C.bas r b).v ≤ V := by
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

def csOf (l : List ℤ) : List (ℤ × ℕ) := (List.range l.length).map fun i => (l.getD i 0, l.length - i)

theorem csOf_pos (l : List ℤ) : ∀ p ∈ csOf l, 1 ≤ p.2 := by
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
    (hw : ∀ n < V + 2 * C.L, ((csOf dl).map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = 0)
    (hsmall : ∀ n < M, conv a dl n = pl.getD n 0) :
    PowerSeries.mk a * polyOf dl = polyOf pl := by
  apply gf_of_conv
  intro n
  rcases Nat.lt_or_ge n M with h | h
  · exact hsmall n h
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + dl.length := ⟨n - dl.length, by omega⟩
    rw [List.getD_eq_default _ _ (by omega), conv_cs]
    have hz := lin_zero hc hV (csOf dl) (csOf_pos dl) hw k
    unfold csOf at hz
    rw [List.map_map] at hz
    refine Eq.trans ?_ hz
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    simp only [Function.comp_apply]
    rw [ha _ (by omega), show k + dl.length - i = k + (dl.length - i) by omega]

theorem gf_from_s (hc : C.check = true) {V : ℕ} (hV : C.vbound V = true) (a : ℕ → ℤ)
    (ha : ∀ n, 1 ≤ n → a n = C.A n) (dl pl : List ℤ) (M s : ℕ) (hM : dl.length + s = M)
    (hP : pl.length ≤ M)
    (hw : ∀ n < V + 2 * C.L,
      (((csOf dl).map fun p => (p.1, p.2 + s)).map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = 0)
    (hsmall : ∀ n < M, conv a dl n = pl.getD n 0) :
    PowerSeries.mk a * polyOf dl = polyOf pl := by
  apply gf_of_conv
  intro n
  rcases Nat.lt_or_ge n M with h | h
  · exact hsmall n h
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + s + dl.length := ⟨n - s - dl.length, by omega⟩
    rw [List.getD_eq_default _ _ (by omega), conv_cs]
    have hpos : ∀ p ∈ (csOf dl).map (fun p => (p.1, p.2 + s)), 1 ≤ p.2 := by
      intro p hp
      rw [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      have := csOf_pos dl q hq
      simp only
      omega
    have hz := lin_zero hc hV _ hpos hw k
    unfold csOf at hz
    rw [List.map_map, List.map_map] at hz
    refine Eq.trans ?_ hz
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    simp only [Function.comp_apply]
    rw [ha _ (by omega), show k + s + dl.length - i = k + (dl.length - i + s) by omega]

end Cfg
end GalCert


namespace P310025
open OMA.S_oeis_a310025

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 30) := [
⟨0,0,0,0,0,[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)],0,0,0,0,0,0,0,0,11355908878123453469978162440641165390454213121805424079987908512983333612561496223165426189349370327928715792797679256405534499704452414100675548695134845883751579298910138506692876609006542195360592587413546313212609193182749979863790404477885505845727155423300742369465077306895021587055256900517150148451908479615132265056,2102829667853563506640051393858084677509601220306619157432445363090831189118192212951148310284009568,[⟨0,0,0,1⟩,⟨0,0,1,5⟩,⟨0,0,2,4⟩,⟨0,0,3,6⟩,⟨0,0,4,5⟩,⟨0,0,5,6⟩,⟨0,0,6,0⟩,⟨0,0,7,6⟩,⟨0,0,8,3⟩,⟨0,0,9,5⟩,⟨0,0,10,6⟩,⟨0,0,11,5⟩,⟨0,0,12,1⟩,⟨0,0,13,2⟩,⟨0,0,14,1⟩,⟨0,0,15,3⟩,⟨0,0,16,2⟩,⟨0,0,17,4⟩,⟨0,0,18,3⟩,⟨0,0,19,5⟩,⟨0,0,20,4⟩,⟨0,0,21,6⟩,⟨0,0,22,5⟩,⟨0,0,23,6⟩,⟨0,0,24,2⟩,⟨0,0,25,3⟩,⟨0,0,26,3⟩,⟨0,0,27,4⟩,⟨0,0,28,4⟩,⟨0,0,29,5⟩]⟩,
⟨1,-1,-1,0,0,[(1,-1,0),(-1,1,0),(-1,-1,2)],-1,-1,2,2,0,0,0,0,147440235547295424414213155681714946416886689989936679317224024462378002180470450124120471613136219383106578095520921547294053221545887783569014788636360933650966291106207378458907062845724723718507146550774021613680948017913581464410467808354530311635782741994611944560675056248569997861230800636347376158014874173660560895752853671402687853893019778675232753602355737577359174310186265282368872006253697651221716617914479327184362989644562519574263549508853159822093451092840662018081036767561199314620091551319582386980983266456075267430505340577850284616655824658917016406518453919407758991444230984865273454983853606057552194165954423423317361249,4601771084588606245921923511062086740599477618270066727607372029801253280449887930000449774966492738142123880816396914551383190940331151135714700381980479079594710745014598511021461316843236130719824,[⟨-1,-1,0,7⟩,⟨-1,-1,1,12⟩,⟨-1,-1,2,12⟩,⟨-1,-1,3,14⟩,⟨-1,-1,4,13⟩,⟨-1,-1,5,14⟩,⟨-1,-1,6,8⟩,⟨-1,-1,7,11⟩,⟨-1,-1,8,11⟩,⟨-1,-1,9,13⟩,⟨-1,-1,10,14⟩,⟨-1,-1,11,13⟩,⟨-1,-1,12,9⟩,⟨-1,-1,13,10⟩,⟨-1,-1,14,9⟩,⟨-1,-1,15,11⟩,⟨-1,-1,16,10⟩,⟨-1,-1,17,12⟩,⟨-1,-1,18,11⟩,⟨-1,-1,19,13⟩,⟨-1,-1,20,12⟩,⟨-1,-1,21,14⟩,⟨-1,-1,22,13⟩,⟨-1,-1,23,14⟩,⟨-1,-1,24,10⟩,⟨-1,-1,25,11⟩,⟨-1,-1,26,11⟩,⟨-1,-1,27,12⟩,⟨-1,-1,28,12⟩,⟨-1,-1,29,13⟩]⟩,
⟨1,0,-1,0,0,[(1,0,0),(-1,0,0),(0,-1,1)],0,-1,1,1,0,0,0,0,147768610281348886439392493907471471859793796463675146275460234667450871360512716124616778643998434484812914284894488072071271777291811152073730017231096363645829132094283193098085632233423662319741149942256600232517958674227869258481145114983107889473516041559934310385348915491832307067145690746002342397036010376342039062466824909449089896387518970525055550403339145188210513837867714901478068711679376402290017285177961411834753184461997201698196490301400476952682988084367175446567439756644505974833782431492647061662243337954555437830130684012456917615274660101569824790947135885051656299069169583878710771493380033468358045578249167785913533538,4604108195352193842880195071959799876249839729640470570293139986505527218051785877638923826928135726918761057137896561528125881403913240399351134075202160571888305380601643331123672404817266021077040,[⟨0,-1,0,7⟩,⟨0,-1,1,8⟩,⟨0,-1,2,9⟩,⟨0,-1,3,14⟩,⟨0,-1,4,9⟩,⟨0,-1,5,14⟩,⟨0,-1,6,8⟩,⟨0,-1,7,7⟩,⟨0,-1,8,10⟩,⟨0,-1,9,13⟩,⟨0,-1,10,10⟩,⟨0,-1,11,13⟩,⟨0,-1,12,9⟩,⟨0,-1,13,10⟩,⟨0,-1,14,9⟩,⟨0,-1,15,11⟩,⟨0,-1,16,10⟩,⟨0,-1,17,12⟩,⟨0,-1,18,11⟩,⟨0,-1,19,13⟩,⟨0,-1,20,12⟩,⟨0,-1,21,14⟩,⟨0,-1,22,13⟩,⟨0,-1,23,14⟩,⟨0,-1,24,10⟩,⟨0,-1,25,11⟩,⟨0,-1,26,11⟩,⟨0,-1,27,12⟩,⟨0,-1,28,12⟩,⟨0,-1,29,13⟩]⟩,
⟨1,1,0,0,0,[(0,1,0),(0,-1,0),(1,0,1)],1,0,1,1,0,0,0,0,148096985015402348464571832133227997302700902937413613233696444872523740540554982125113085674860649586519250474268054596848490333037734520578445245843911146031349032730599115388115753344862574172300705597750432329264370463870421138956979560726181771055993030653754897121533622427789636056361397914787052627769970940778886796216253532635389343501020250556166418823403772434625463245130200886653472232060486606647148315027603885195311123909802362382830608871789588007031742057491660174961478599661796106571713326007719524141155094023239955594993441485425526925785906979788657699683469651956071400514706877678925821236307029573450218437986368127155357283,4643839015925605469467419721780895686713434380056272825821643505831556433145286776141636404281640613728247928597961200769351030444585100805507977563291987185945217717245528116734295054779452408141923,[⟨1,0,0,10⟩,⟨1,0,1,5⟩,⟨1,0,2,5⟩,⟨1,0,3,14⟩,⟨1,0,4,4⟩,⟨1,0,5,7⟩,⟨1,0,6,9⟩,⟨1,0,7,6⟩,⟨1,0,8,6⟩,⟨1,0,9,13⟩,⟨1,0,10,3⟩,⟨1,0,11,8⟩,⟨1,0,12,9⟩,⟨1,0,13,10⟩,⟨1,0,14,8⟩,⟨1,0,15,11⟩,⟨1,0,16,7⟩,⟨1,0,17,12⟩,⟨1,0,18,7⟩,⟨1,0,19,12⟩,⟨1,0,20,8⟩,⟨1,0,21,11⟩,⟨1,0,22,9⟩,⟨1,0,23,10⟩,⟨1,0,24,9⟩,⟨1,0,25,10⟩,⟨1,0,26,8⟩,⟨1,0,27,11⟩,⟨1,0,28,9⟩,⟨1,0,29,10⟩]⟩,
⟨1,1,1,0,0,[(-1,1,0),(1,-1,0),(1,1,2)],1,1,2,2,0,0,0,0,148425359749455810489751170358984522745608009411152080191932655077596609720597248125609392705722864688225586663641621121625708888783657889083160474448488817838031559566520687727704736855426867696106407829396500348090337399040712348486923699068339473845676111227680228503563732621248489790771788645680114480493558850463705230647386399450958076147388840872279150433914020765768402879046114374527667681950196999091576868255684587327785524955320689569389384214382810154843864362361578123509583548808544642323507252558984399200421780832321771036725090605144977951613592053888392887536071228457072044608435475832904709973271700947380870611488967735237986404,4459207310178975989864985170180243146642115190518293445424585999576579310872791398620052626658331890857698970604000769603574616733954256748860166430512848674047814877278980168195035636228977278001252,[⟨1,1,0,9⟩,⟨1,1,1,8⟩,⟨1,1,2,7⟩,⟨1,1,3,9⟩,⟨1,1,4,7⟩,⟨1,1,5,2⟩,⟨1,1,6,8⟩,⟨1,1,7,9⟩,⟨1,1,8,6⟩,⟨1,1,9,8⟩,⟨1,1,10,6⟩,⟨1,1,11,3⟩,⟨1,1,12,8⟩,⟨1,1,13,9⟩,⟨1,1,14,7⟩,⟨1,1,15,9⟩,⟨1,1,16,6⟩,⟨1,1,17,8⟩,⟨1,1,18,5⟩,⟨1,1,19,7⟩,⟨1,1,20,4⟩,⟨1,1,21,6⟩,⟨1,1,22,4⟩,⟨1,1,23,5⟩,⟨1,1,24,7⟩,⟨1,1,25,8⟩,⟨1,1,26,6⟩,⟨1,1,27,7⟩,⟨1,1,28,5⟩,⟨1,1,29,6⟩]⟩,
⟨1,0,1,0,0,[(-1,0,0),(1,0,0),(0,1,1)],0,1,1,1,0,0,0,0,148753734483509272514930508584741048188515115884890547150168865282669478900639514126105699736585079789931922853015187646402927444529581257587875703044871029177710584970544653232121246626964605916546743644005391972003625245241714255691085104492743934569249966599780564476831704165422590626780001450425048540194421053331792141948500964368658440458017814824785409121975273053851465786191580776483620171591820820321370149061604217567899497828177415421548909048220200586002930121538675123153381397188082442285684747286467825324091836025361136192204238685469385362945378447558691205352485737685513919177095180221747404488865230191731133670639645191220546149,4386756974576854298163879443087486083776459881801990136615869088439893591391268908981798089946258310418643445529673449954609142350410712040194692034125464163229874924153064881736647167275458281810021,[⟨0,1,0,9⟩,⟨0,1,1,12⟩,⟨0,1,2,11⟩,⟨0,1,3,2⟩,⟨0,1,4,12⟩,⟨0,1,5,9⟩,⟨0,1,6,8⟩,⟨0,1,7,13⟩,⟨0,1,8,10⟩,⟨0,1,9,3⟩,⟨0,1,10,13⟩,⟨0,1,11,8⟩,⟨0,1,12,7⟩,⟨0,1,13,6⟩,⟨0,1,14,8⟩,⟨0,1,15,5⟩,⟨0,1,16,9⟩,⟨0,1,17,4⟩,⟨0,1,18,9⟩,⟨0,1,19,4⟩,⟨0,1,20,8⟩,⟨0,1,21,5⟩,⟨0,1,22,7⟩,⟨0,1,23,6⟩,⟨0,1,24,7⟩,⟨0,1,25,6⟩,⟨0,1,26,8⟩,⟨0,1,27,5⟩,⟨0,1,28,7⟩,⟨0,1,29,6⟩]⟩,
⟨1,-1,0,0,0,[(0,-1,0),(0,1,0),(-1,0,1)],-1,0,1,1,0,0,0,0,149082109217562734540109846810497573631422222358629014108405075487742348080681780126602006767447294891638259042388754171180146000275504626092590931659310165924751507978233557017629258350477975759257292565112143706052901889500149512351114955079172348492429605098341289083322276736715091515718110577207061660320314930336904543703812660746247201684973032566750137125156300578060466568895311054132728480264154492334334241553750381050284002180405847036511641270128925445224943059411089921867246957584266069046305127599410301834067944762203588235951560564933211593012294511813456016965171034033256072100028153990684001223977165889743499962099472545077840998,4613456638406527226002534281182455564526175657923543519089974555583244468108036522669505463204756021384968536755034887965794679320676221785265454416251784082608608789662038653342216930063269922812006,[⟨-1,0,0,10⟩,⟨-1,0,1,13⟩,⟨-1,0,2,12⟩,⟨-1,0,3,7⟩,⟨-1,0,4,13⟩,⟨-1,0,5,14⟩,⟨-1,0,6,9⟩,⟨-1,0,7,14⟩,⟨-1,0,8,11⟩,⟨-1,0,9,8⟩,⟨-1,0,10,14⟩,⟨-1,0,11,13⟩,⟨-1,0,12,8⟩,⟨-1,0,13,7⟩,⟨-1,0,14,9⟩,⟨-1,0,15,7⟩,⟨-1,0,16,10⟩,⟨-1,0,17,8⟩,⟨-1,0,18,11⟩,⟨-1,0,19,9⟩,⟨-1,0,20,12⟩,⟨-1,0,21,10⟩,⟨-1,0,22,12⟩,⟨-1,0,23,11⟩,⟨-1,0,24,9⟩,⟨-1,0,25,8⟩,⟨-1,0,26,10⟩,⟨-1,0,27,9⟩,⟨-1,0,28,11⟩,⟨-1,0,29,10⟩]⟩,
⟨2,-1,-1,0,-1,[(-1,0,1),(1,-1,1)],-1,0,1,1,1,-1,1,1,25071006236605538860987634879769568358463302804644797033844050031044293377097252929616470992350736907966918570698261964555871214470145466554955142154989228833755202918871595862757925458851580786056449578921315176897434506958339903453926489468736926653846213273385681623803190753961037668222721455683867953551075133930852782908352097915929135578703628856625695231401570811049159627621183014367094705068841907374443589052969412381115280666437404572966099873561139407699108790159886860252671030404234716825668054111921176958355364311830065807754076800642972657244496726610484334402187497730006394702369507092861021815947301113014390874385605449514811789691731601390015545843950884454136059816061206317186611313880844282269053703819490128111046417330135863071177793484350865006683194507632270004906801238190862662968532827186638753195728411910377236868445897116112270480658356616759330229103705710704119690657816416724452473531541072528277573850607759585094422799777036032697964943950019658359417103547258593652727593634430769516544604500886712512404393160472580802178833158584320217137254886541607147636484855857401312935302250535161679883599724998587189743672673858446372888361778612385645230335068432330250163843051314635196000943972899484506421849709088279342143594986649916790891357581847945860140647,22082260748946679459561988036406900945113039461384087054275841219095592177375153819581809170581512418173809003779471376602974741233914134177426877210486440332147552758949488229408933397148457578712678279210234535423258906438269263542074752573819840533479703530291080679638946905310883397740710747282421524517905824300358812657273672302222597174478893977093790527567432691546552476236682114992539697,[⟨-1,-2,0,15⟩,⟨-1,-2,1,16⟩,⟨-1,-2,2,17⟩,⟨-1,-2,3,22⟩,⟨-1,-2,4,17⟩,⟨-1,-2,5,22⟩,⟨-1,-2,6,16⟩,⟨-1,-2,7,15⟩,⟨-1,-2,8,18⟩,⟨-1,-2,9,21⟩,⟨-1,-2,10,18⟩,⟨-1,-2,11,21⟩,⟨-1,-2,12,17⟩,⟨-1,-2,13,18⟩,⟨-1,-2,14,17⟩,⟨-1,-2,15,19⟩,⟨-1,-2,16,18⟩,⟨-1,-2,17,20⟩,⟨-1,-2,18,19⟩,⟨-1,-2,19,21⟩,⟨-1,-2,20,20⟩,⟨-1,-2,21,22⟩,⟨-1,-2,22,21⟩,⟨-1,-2,23,22⟩,⟨-1,-2,24,18⟩,⟨-1,-2,25,19⟩,⟨-1,-2,26,19⟩,⟨-1,-2,27,20⟩,⟨-1,-2,28,20⟩,⟨-1,-2,29,21⟩]⟩,
⟨2,0,-1,1,0,[(0,-1,1),(1,0,1)],0,-1,1,1,1,0,1,1,25126107349213491318325003968913970766709771464817960055210261333969483950477034646483941712934961931062595281425159668195638444294495482631842474517144074136502743340867921277833562581067165639770742002392901570940597738546339818398510866902351706156241730134233825436005679046723336063574200037888026793377306197902191346808582484701520421793354742006319822525823104548886984626658362805623465761592834831868320912238328261198957454457119280208634294658899827921883420676578134999006723007588520175930239477162548587042055603840223785802267016948727812464357711950144387529713543732908900857394779725651814886664596428024832110816758695851028056129667039972107974523837121354852905354980075736350476144138991264767402134561406318494347348047987391802234379521150311485709838669759966770828669923865188128415570823445340268463518946160462675803472776139230418184336633268590070997335301868838949026216294248869342814921441871082122229148254116077562379342363962296077805768659976938020752832426709522303306552660047583817296906902141997506152065507442601080507563629702983205262344854299723731209184199135604078598054250605376231618870767575910615888701097996486933877920711462965773109106188921167456102338201859273990333957754085681829365909043691199734948171219807502312956493577337084468481020008,22272335904760326617937087078209463388020992239103759499522220770661208207183573292899173508743339065755088447386558600335378058261878376365716080427654852598496903544739542101811527129377580675771939404114575427664201229142721725249674961851341083483154779116101885901034872330392749076078795511244813317595248700107519342010763126360543447542162594288153776154379853387871349470639342180859232307,[⟨1,-1,0,15⟩,⟨1,-1,1,12⟩,⟨1,-1,2,13⟩,⟨1,-1,3,22⟩,⟨1,-1,4,12⟩,⟨1,-1,5,15⟩,⟨1,-1,6,16⟩,⟨1,-1,7,11⟩,⟨1,-1,8,14⟩,⟨1,-1,9,21⟩,⟨1,-1,10,11⟩,⟨1,-1,11,16⟩,⟨1,-1,12,17⟩,⟨1,-1,13,18⟩,⟨1,-1,14,16⟩,⟨1,-1,15,19⟩,⟨1,-1,16,15⟩,⟨1,-1,17,20⟩,⟨1,-1,18,15⟩,⟨1,-1,19,20⟩,⟨1,-1,20,16⟩,⟨1,-1,21,19⟩,⟨1,-1,22,17⟩,⟨1,-1,23,18⟩,⟨1,-1,24,17⟩,⟨1,-1,25,18⟩,⟨1,-1,26,16⟩,⟨1,-1,27,19⟩,⟨1,-1,28,17⟩,⟨1,-1,29,18⟩]⟩,
⟨2,1,0,1,1,[(1,-1,1),(0,1,1)],1,-1,1,1,0,1,1,1,25181208461821443775662373058058373174956240124991123076576472636894674523856816363351412433519186954158271992152057371835405674118845498708729806879298919439250283762864246692909199703282750493485034425864487964983760970134339733343095244335966485658637246995081969248208167339485634458925678620092154038502182512742222192722588531823645971921050038863035983444363310642721368530233635539877567093625070067427684022022331034312294641136138144834994246451343593773599605418901416423417875282116590326399907402139022422766639893101101933732073256463573084874921007165843403045034839336735815445469674833035753305114085065688630269594844835997171254280196844300225928887948096653226584333662553833106640749770253739583248642661891606445813399757315564915918865581911985306676395085104020173452998585451483807232875993542077874669142090358111052599778002635944359566427908639059848403815784401457727741884631660320442005308242898812707799310973796809533158308019859931391251509061943041427101513238076198184223975180664832999021420641180812083593880842987523597192461429614176075790768088231997289300511675174409053959868660635649857523358011794348176304819572907158369740847616026571474075319911095321718748228848115501176651156444678425008373473454959359864597825149285179571988263547300208925395440233,21389045474802509877604129314281622008908067530911458861304749732769686043792273230331192912853726332602221458969390977529279187981142446131104401078932506690018366086761411401177700874291219210735949668703575442095662952996140081046811761268553344218181414723683592852945156778688639873875340815411757644289705192890484176689796228977515816729483795556362097757911019114282046179403658183338838121,[⟨2,1,0,17⟩,⟨2,1,1,12⟩,⟨2,1,2,12⟩,⟨2,1,3,17⟩,⟨2,1,4,11⟩,⟨2,1,5,10⟩,⟨2,1,6,16⟩,⟨2,1,7,13⟩,⟨2,1,8,13⟩,⟨2,1,9,16⟩,⟨2,1,10,10⟩,⟨2,1,11,11⟩,⟨2,1,12,16⟩,⟨2,1,13,17⟩,⟨2,1,14,15⟩,⟨2,1,15,17⟩,⟨2,1,16,14⟩,⟨2,1,17,16⟩,⟨2,1,18,13⟩,⟨2,1,19,15⟩,⟨2,1,20,12⟩,⟨2,1,21,14⟩,⟨2,1,22,12⟩,⟨2,1,23,13⟩,⟨2,1,24,15⟩,⟨2,1,25,16⟩,⟨2,1,26,14⟩,⟨2,1,27,15⟩,⟨2,1,28,13⟩,⟨2,1,29,14⟩]⟩,
⟨2,1,1,0,1,[(1,0,1),(-1,1,1)],1,0,1,1,-1,1,1,1,25236309574429396232999742147202775583202708785164286097942683939819865097236598080218883154103411977253948702878955075475172903943195514785617139241453764741997824184860572107984836825498335347199326849336074359026924201722339648287679621769581265161032763855930113060410655632247932854277157202296312878328413576713560756622818918609237258135701152012730110738784844380559193529270815331133938150149062991921561345207689883130136814926820020470662441236682282287783917305319664562171927259300875785504478825189649832850340132629495653726586196611657924682034222389377306240346195571914709908162085051594707169891192301622580145781618826627419781318666957371882294035297053163471427065268839313608515760712353240648946864916875926027044814681711880965082309096105333440335349788651175180478985752509274860272506492468260370988307509776157151931404015293930872837803752408448575196618663529751780092136239327705454544469486118474744806591142538644212114789665193614003198868746383409156280374864969000646510425231589017485371545471959777639014755236435645374527092539981483111618581356061936785840262592359901348808571461714145232158402643336305198500395970891438592920487851878405180633127330685565621075167183809990901631861070687555445199059234160815966504796390495502024106259726469210868239881322,21042437837730475931433185630146882444959726813776617454772113031528265447760948177439880149444993365102916209141211467842355334657025267031902526911445339656881414844863623822622024818193941647854666082237922903051889276521764424178573700558022124468117595627887124348772986129827198718931360450559717623740960372160304358433000638944620154883762635858290660056664973627503920130213045394089398378,[⟨1,2,0,17⟩,⟨1,2,1,16⟩,⟨1,2,2,15⟩,⟨1,2,3,10⟩,⟨1,2,4,15⟩,⟨1,2,5,10⟩,⟨1,2,6,16⟩,⟨1,2,7,17⟩,⟨1,2,8,14⟩,⟨1,2,9,11⟩,⟨1,2,10,14⟩,⟨1,2,11,11⟩,⟨1,2,12,15⟩,⟨1,2,13,14⟩,⟨1,2,14,15⟩,⟨1,2,15,13⟩,⟨1,2,16,14⟩,⟨1,2,17,12⟩,⟨1,2,18,13⟩,⟨1,2,19,11⟩,⟨1,2,20,12⟩,⟨1,2,21,10⟩,⟨1,2,22,11⟩,⟨1,2,23,10⟩,⟨1,2,24,14⟩,⟨1,2,25,13⟩,⟨1,2,26,13⟩,⟨1,2,27,12⟩,⟨1,2,28,12⟩,⟨1,2,29,11⟩]⟩,
⟨2,0,1,-1,0,[(0,1,1),(-1,0,1)],0,1,1,1,-1,0,1,1,25291410687037348690337111236347177991449177445337449119308895242745055670616379797086353874687637000349625413605852779114940133767545530862504471603608610044745364606856897523060473947713920200913619272807660753070087433310339563232263999203196044663428280716778256872613143925010231249628635784487049133215582380351194479219508341160917109360257298280111438318427154694690800803331914106195702831600454661655624629522656163147188578839398791074200673406664591721897061032429615394119687007995239317869071513291382164969487084482146922877199538659086303346745472542973792256982173507703602062872109765710703482949607072989189587697368351164289200128245163308184833198765553901878412792192470805777466274286774141785690062820851138880773535959663378222094414159314192104355319780414295315377935270327673321677156362471380549921999821402800006947617370390587584103818671900173660825986521705540022664920475186199953004608708229946360116490159826854906956829204529794618994855524363439783793309186598368191177429277709689452516934462066335842339009540645827345124928756467031515574255088892488125838132097094916475793182788568206590408068424987999113710452324314092507218723293781507334055734311627358650527573908631164967326648525012106856278310614849985700933207011126507990014602895832507043902445163,21053618729249001134229440780553576649692007897799189652586512983201332152593166259447152139624110658768821205104440159493953414079889699984979876165556944182700943086694301514795117936796915186580610057857493952211182927779588221479193277504488528154296593527541175032805278801134062585766524500276187329368511063211530370025751492854325119998565386753017690179273287613724386423204693091440351339,[⟨-1,1,0,17⟩,⟨-1,1,1,20⟩,⟨-1,1,2,19⟩,⟨-1,1,3,10⟩,⟨-1,1,4,20⟩,⟨-1,1,5,17⟩,⟨-1,1,6,16⟩,⟨-1,1,7,21⟩,⟨-1,1,8,18⟩,⟨-1,1,9,11⟩,⟨-1,1,10,21⟩,⟨-1,1,11,16⟩,⟨-1,1,12,15⟩,⟨-1,1,13,14⟩,⟨-1,1,14,16⟩,⟨-1,1,15,13⟩,⟨-1,1,16,17⟩,⟨-1,1,17,12⟩,⟨-1,1,18,17⟩,⟨-1,1,19,12⟩,⟨-1,1,20,16⟩,⟨-1,1,21,13⟩,⟨-1,1,22,15⟩,⟨-1,1,23,14⟩,⟨-1,1,24,15⟩,⟨-1,1,25,14⟩,⟨-1,1,26,16⟩,⟨-1,1,27,13⟩,⟨-1,1,28,15⟩,⟨-1,1,29,14⟩]⟩,
⟨2,-1,0,-1,-1,[(-1,1,1),(0,-1,1)],-1,1,1,1,0,-1,1,1,25346511799645301147674480325491580399695646105510612140675106545670246243996161513953824595271862023445302124332750482754707363591895546939391803965763455347492905028853222938136111069929505054627911696279247147113250664898339478176848376636810824165823797577626400684815632217772529644980114366675062957473313032964517971972020363269655790282447471619456646304056027151277035217843508209615822568647216853716308049981916638558676276242361327460143021462101718145034218554763946707494708667804160094523784256714351192264784238478631015381384920326495908907116425673180929621895003025992117906444639245528089749914050570571651746602653430211677125743319146444947435654126901959358846779478586444518777135930178577082785028230946509383227631766319180800614649165061001026325571900915255180104842368811076520308001471510585069077845052288300269805161357292459216313751529780972132301211299839134935611922716543297068511789244633562249086386220725407098607444648640062456996176744191733585162764291973999769558058642168705205565584892328052738858127061100654904760350568172867932468935390725774761741075061184149514058349901583033630124448161801176502725567808537044586443833445940544794861736979487586700346967659532275308056561826601438594584030279786660821276243826117405292517054268261896983181056108,22138165206538949559887364196766862674766955295301765197893423800216625655270777080410136994434807015092738833900776896017226151976417552956131666295181451287596544838548489684998177462589933686027399446002799768104131190752829724934721669891853834173993540293492770988686694622482429742927749681285017748876387694667636777232574076809007069392959327305407944997336792590112082217896196065479274582,[⟨-2,-1,0,15⟩,⟨-2,-1,1,20⟩,⟨-2,-1,2,20⟩,⟨-2,-1,3,15⟩,⟨-2,-1,4,21⟩,⟨-2,-1,5,22⟩,⟨-2,-1,6,16⟩,⟨-2,-1,7,19⟩,⟨-2,-1,8,19⟩,⟨-2,-1,9,16⟩,⟨-2,-1,10,22⟩,⟨-2,-1,11,21⟩,⟨-2,-1,12,16⟩,⟨-2,-1,13,15⟩,⟨-2,-1,14,17⟩,⟨-2,-1,15,15⟩,⟨-2,-1,16,18⟩,⟨-2,-1,17,16⟩,⟨-2,-1,18,19⟩,⟨-2,-1,19,17⟩,⟨-2,-1,20,20⟩,⟨-2,-1,21,18⟩,⟨-2,-1,22,20⟩,⟨-2,-1,23,19⟩,⟨-2,-1,24,17⟩,⟨-2,-1,25,16⟩,⟨-2,-1,26,18⟩,⟨-2,-1,27,17⟩,⟨-2,-1,28,19⟩,⟨-2,-1,29,18⟩]⟩]

def cfg : GalCert.Cfg 30 := ⟨adj, (0, 0, 6), 8, regsData, 0, 6⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hc : cfg.check = true := by decide +kernel

theorem hV : cfg.vbound 22 = true := by decide +kernel

theorem hball : ∀ n, ball n = GalCert.ball cfg.adj cfg.x0 n
  | 0 => rfl
  | n + 1 => by rw [ball, GalCert.ball, hball n]; rfl

theorem ha (n : ℕ) (hn : 1 ≤ n) : a n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a, hball, hball]
  exact GalCert.Cfg.card_step hc k

set_option maxHeartbeats 4000000 in
theorem hrec : ∀ k, (([(1, 17), (-2, 16), (3, 15), (-4, 14), (5, 13), (-6, 12), (7, 11), (-8, 10), (7, 9), (-6, 8), (5, 7), (-4, 6), (3, 5), (-2, 4), (1, 3)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem hgfw : ∀ n < 22 + 2 * cfg.L, (((GalCert.csOf [1, -2, 3, -4, 5, -6, 7, -8, 7, -6, 5, -4, 3, -2, 1]).map fun p => (p.1, p.2 + 2)).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem hsmall : ∀ n < 17, GalCert.conv a [1, -2, 3, -4, 5, -6, 7, -8, 7, -6, 5, -4, 3, -2, 1] n = ([1, 1, 2, 3, 2, 8, 0, 11, -2, 12, -4, 11, -4, 5, -3, 4, -2] : List ℤ).getD n 0 := by
  have e : a = fun n => if n = 0 then 1 else (cfg.A n : ℤ) := by
    funext n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rfl
    · rw [if_neg (by omega)]; exact ha n h
  rw [e]
  decide +kernel

end P310025

open PowerSeries OMA.S_oeis_a310025 in
theorem OMA.solution : type_of% @OMA.S_oeis_a310025.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 17 := ⟨n - 17, by omega⟩
    have h := P310025.hrec k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    rw [show k + 17 - 1 = k + 16 by omega,
      show k + 17 - 2 = k + 15 by omega,
      show k + 17 - 3 = k + 14 by omega,
      show k + 17 - 4 = k + 13 by omega,
      show k + 17 - 5 = k + 12 by omega,
      show k + 17 - 6 = k + 11 by omega,
      show k + 17 - 7 = k + 10 by omega,
      show k + 17 - 8 = k + 9 by omega,
      show k + 17 - 9 = k + 8 by omega,
      show k + 17 - 10 = k + 7 by omega,
      show k + 17 - 11 = k + 6 by omega,
      show k + 17 - 12 = k + 5 by omega,
      show k + 17 - 13 = k + 4 by omega,
      show k + 17 - 14 = k + 3 by omega,
      P310025.ha (k + 17) (by omega),
      P310025.ha (k + 16) (by omega),
      P310025.ha (k + 15) (by omega),
      P310025.ha (k + 14) (by omega),
      P310025.ha (k + 13) (by omega),
      P310025.ha (k + 12) (by omega),
      P310025.ha (k + 11) (by omega),
      P310025.ha (k + 10) (by omega),
      P310025.ha (k + 9) (by omega),
      P310025.ha (k + 8) (by omega),
      P310025.ha (k + 7) (by omega),
      P310025.ha (k + 6) (by omega),
      P310025.ha (k + 5) (by omega),
      P310025.ha (k + 4) (by omega),
      P310025.ha (k + 3) (by omega)]
    linarith
  · have hD : ((X - 1)^2*(X^2 + 1)^2*(X^4 + 1)^2 : PowerSeries ℤ) = GalCert.polyOf [1, -2, 3, -4, 5, -6, 7, -8, 7, -6, 5, -4, 3, -2, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : (-2*X^16 + 4*X^15 - 3*X^14 + 5*X^13 - 4*X^12 + 11*X^11 - 4*X^10 + 12*X^9 - 2*X^8 + 11*X^7 + 8*X^5 + 2*X^4 + 3*X^3 + 2*X^2 + X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 1, 2, 3, 2, 8, 0, 11, -2, 12, -4, 11, -4, 5, -3, 4, -2] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from_s P310025.hc P310025.hV a P310025.ha _ _ 17 2 (by decide) (by decide) P310025.hgfw P310025.hsmall
