import OMAStatements.S_oeis_a315306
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
  Nat.land (Nat.shiftRight T (Nat.mul B k)) 8191

def ci (k j : ℕ) : ℕ := (if k = 0 then 0 else 1) + (if j = 0 then 0 else 2)
def kkOf (c : ℕ) : ℕ := c % 2
def jjOf (c : ℕ) : ℕ := c / 2

def findOut (R : Region m) (B : Base m) (b e c : ℕ) : Tgt :=
  let kk := kkOf c; let jj := jjOf c
  let d := (C.adj B.i).getD e edflt
  let vx := B.x + d.1 + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux
  let vy := B.y + d.2.1 + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy
  let pk := Nat.land (Nat.shiftRight R.outN (Nat.mul 10
    (Nat.add (Nat.mul (Nat.add (Nat.mul b 6) e) (ncases R.kind)) c))) 1023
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
  let pk := Nat.land (Nat.shiftRight R.predN (Nat.mul 13
    (Nat.add (Nat.mul b (ncases R.kind)) c))) 8191
  let r2 := Nat.land pk 15
  let b2 := Nat.land (Nat.shiftRight pk 4) 63
  let e2 := Nat.shiftRight pk 10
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


namespace P315306
open OMA.S_oeis_a315306

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 8) := [
⟨0,0,0,0,0,[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)],0,0,0,0,0,0,0,0,350873032936330199401052363905974110562393529047402297140724000477096422076336611258294017289964940377380295545287035291922806888882525121584134,1271907436145489998170736656,[⟨0,0,0,4⟩,⟨0,0,1,3⟩,⟨0,0,2,3⟩,⟨0,0,3,2⟩,⟨0,0,4,2⟩,⟨0,0,5,1⟩,⟨0,0,6,1⟩,⟨0,0,7,0⟩]⟩,
⟨1,-2,-1,0,0,[(1,-2,0),(-1,2,0),(-2,-1,5)],-2,-1,5,5,0,0,0,0,1133618927557803685064135452325748392933616686053396592477672801105861710632796604248771801474189051568769270181597165224305122255043178554842439492789124672336266298337591802434117987608777640734225844989669838421987633652756857026698267950374013446283103151117349465064309605201430328204,107728216172303431668340283619860424295491763722008360392992785,[⟨-2,-1,0,12⟩,⟨-2,-1,1,11⟩,⟨-2,-1,2,6⟩,⟨-2,-1,3,10⟩,⟨-2,-1,4,6⟩,⟨-2,-1,5,9⟩,⟨-2,-1,6,7⟩,⟨-2,-1,7,8⟩]⟩,
⟨1,2,-1,0,0,[(1,2,0),(-1,-2,0),(2,-1,5)],2,-1,5,5,0,0,0,0,1143145138712642389562520895468936692379462539307964862269776647395332655532959360202402820458994781068366091804390160540112080531554558327092800493632949434067115843190444205120868011463789863941155701775020698341909863678042149254492919189146325683538960264347836412054158559678452604295,230171754397957520857174962122362855899994870616623540621953042,[⟨2,-1,0,12⟩,⟨2,-1,1,11⟩,⟨2,-1,2,6⟩,⟨2,-1,3,10⟩,⟨2,-1,4,7⟩,⟨2,-1,5,9⟩,⟨2,-1,6,8⟩,⟨2,-1,7,8⟩]⟩,
⟨1,8,0,0,0,[(0,1,0),(0,-1,0),(1,0,1)],1,0,1,8,0,0,0,0,9145176155962431667553964253798454470275960688113269652373935215539227731201604512461773934716417326633692248071773064310368787448584657426961258893077375104822687868524020904574636803050759884522007058353045281719313699072493640087211241982622458853410752798744657673938588374523036834703271857126439558559119559121353645769787979599145396934499408559260736736166069862574419468356525863876677929556309134154481527820324287447324732253947869405063471377941444867577336499388703791214333317797144701740254303862140427517730615702185794867255668112929351960779357684507338770723297562536788662429200598982968395128977309595368823080268512370682820448085322187315487100497176004791703502547876134391195632281035808102891014993028606373554126710037664802405739856624663661978689838091262507454917947260384516662187414331910302006224440668637429089731277104543059748578234747422267639023325779646478667991919381606938154188966459190379547003992618734394256397788247248629006853625978293350554838411511524085085218082658179609733426898420324674719183400123360482734477979067346737369768416494766667470079799467574448196272435909072852661736521806819736265890194268475908616146737824871268500386400961664659640556937364648182645006079083411967174419546994135793525954571405825193746759761578017218631700612586055512706662064445609695437281741515235394347448823224152719438651952073149245509693249433472956170080865039969087839567232453853966042291748237029378175323838555099542150330224265509341201240017204534699939544381818710731027352900316804226373956456430991160609856356855221102224683430666717455702270370216847468034386665810793385167572513595775700712054255839675529874029692870216251186544629153988837537617869051006855567231774747794870540612758784409198577523413534302551068893834420269142203263030041980079315526640513876770179242923635480485973883450971892355212281052662692788737969776674764277378193965546265660677232275392517683721662426314115387085219813055779213627650383293953645474248312062765380403471222156617528999966890524258347475684806681487262153489236548001249552556114486576484754853021587221316186095728008946954454582154304250573459003591427711858601971001001316255223413944827954778603532597217629582021663283812737403657017765384691171584893376751764159825989777794742971273540668416,601096501176551676477786598337052792376309747545114267866309670084183213013219131212847862836813186891869653948863845209862851560477431852838291286623385383225082472279143577858710218262252832374327295327272023331153053001167039871059742663419903946343478695269743996103836836737912839971346469872330335478674404582581822413847826147662977973424588693100739017802268790851072456655786886881916777386089655877445633737137713617648483289858921400402440401896365462329211749620445756398734380648553801747,[⟨1,0,0,4⟩,⟨1,0,1,3⟩,⟨1,0,2,3⟩,⟨1,0,3,3⟩,⟨1,0,4,3⟩,⟨1,0,5,2⟩,⟨1,0,6,2⟩,⟨1,0,7,1⟩,⟨2,0,0,5⟩,⟨2,0,1,4⟩,⟨2,0,2,4⟩,⟨2,0,3,4⟩,⟨2,0,4,4⟩,⟨2,0,5,3⟩,⟨2,0,6,3⟩,⟨2,0,7,2⟩,⟨3,0,0,6⟩,⟨3,0,1,5⟩,⟨3,0,2,5⟩,⟨3,0,3,5⟩,⟨3,0,4,5⟩,⟨3,0,5,4⟩,⟨3,0,6,4⟩,⟨3,0,7,3⟩,⟨4,0,0,7⟩,⟨4,0,1,6⟩,⟨4,0,2,6⟩,⟨4,0,3,6⟩,⟨4,0,4,6⟩,⟨4,0,5,5⟩,⟨4,0,6,5⟩,⟨4,0,7,4⟩,⟨5,0,0,8⟩,⟨5,0,1,7⟩,⟨5,0,2,7⟩,⟨5,0,3,7⟩,⟨5,0,4,7⟩,⟨5,0,5,6⟩,⟨5,0,6,6⟩,⟨5,0,7,5⟩,⟨6,0,0,9⟩,⟨6,0,1,8⟩,⟨6,0,2,8⟩,⟨6,0,3,8⟩,⟨6,0,4,8⟩,⟨6,0,5,7⟩,⟨6,0,6,7⟩,⟨6,0,7,6⟩,⟨7,0,0,10⟩,⟨7,0,1,9⟩,⟨7,0,2,9⟩,⟨7,0,3,9⟩,⟨7,0,4,9⟩,⟨7,0,5,8⟩,⟨7,0,6,8⟩,⟨7,0,7,7⟩,⟨8,0,0,11⟩,⟨8,0,1,10⟩,⟨8,0,2,10⟩,⟨8,0,3,10⟩,⟨8,0,4,10⟩,⟨8,0,5,9⟩,⟨8,0,6,9⟩,⟨8,0,7,8⟩]⟩,
⟨1,2,1,0,0,[(-1,2,0),(1,-2,0),(2,1,5)],2,1,5,5,0,0,0,0,1152671358952384009381631586939060295182392640010962580134074199804840863234145017874994096607986652028115986914618782648257672243241832862918917351760996646401986776430975741321359504121186685181004510767838356647477414265695737437677343975615769844256285034681028356546897272494483712394,229518856616401444000377303790536509941325845202848621815483786,[⟨2,1,0,5⟩,⟨2,1,1,6⟩,⟨2,1,2,11⟩,⟨2,1,3,7⟩,⟨2,1,4,10⟩,⟨2,1,5,8⟩,⟨2,1,6,9⟩,⟨2,1,7,8⟩]⟩,
⟨1,-2,1,0,0,[(-1,-2,0),(1,2,0),(-2,1,5)],-2,1,5,5,0,0,0,0,1162197570107222722390568225698830463968466714380600160824964933142071684731785712404720585423891407122750248667289535453104922483615433018367710512313916605868140254845557944509170038427139508815427547900876704229199571408462033316924139922647279986858634316180843142696931884186343452555,107125542417518719211953993651398759524190127378033529189657766,[⟨-2,1,0,5⟩,⟨-2,1,1,6⟩,⟨-2,1,2,11⟩,⟨-2,1,3,6⟩,⟨-2,1,4,10⟩,⟨-2,1,5,7⟩,⟨-2,1,6,9⟩,⟨-2,1,7,8⟩]⟩,
⟨1,-8,0,0,0,[(0,-1,0),(0,1,0),(-1,0,1)],-1,0,1,8,0,0,0,0,70457112356799623439031420819602020944850028701795614214151154443249970893647604142305530111331868238470339487442797070204596455588559703539012053614241816033379059836926135434252320314528216207402366683082416844281840057312829955430360844994300499291788062343535994473885980248643405486825611112517825165692599154804339425995073085215017098596517718339350789410025223969382157211710907586195412331279729641850285051483678252015642087481723364665428018982335282026451400880370155994191392245189077621658756202903618175917624352101190057919885677614354780813198638958053299177984645665708716109063632291728386486326810889301886727177186669301132810464853049470183205389483068488011487888639811549858524257821949251120988603905770786452237278693275699553620832704513092410864525619608639550312347463895766848001310636271931053561960770363398900761187884166246246475921458760572906931476957588215062035052326079376752116141044942563012778745991873919141020590477714286815525137879513187527331303463518776199571349717481607347606418887270280647895372044929244699834505012078937948282873055758881188998445573432531735066556408201241721360976547751867073129604935981516750928984699654203159901075638107187447225774256217383660040819561177870540965479804084263792525123423364075135807027734216107628666024489115517747799896125925658511390787842878815874263444515276382801255999596493260259141329932618362513563262997895828859234161094732569706668256945769548209099452278178197559802933090327667151713883915920483171430694645218414021559893122194220239577605660712806689209960855210768097886105336495261069124322847812942621889331060423874656779170676908976547100046461650360689320309150509415041857414440283976854687458446579951886200800128841563852314826787127997494749891723722821344516542847667799464027167976315889086753363923079906680172450810627958352895482759804180737882803382921317202842693998266706614618947545036339483206539346104753680976330456662989407179026100666711283081993867457759974645121562477555940939982171672245289892958209355850570498969887882453895429317412018413921275930374746473223983780981722925124432654471967285792643078944210568903702340164359899243679544629043163806206711259449969571666432665470379661191121878246987138091682950141271764924098028739451310288908413965218149606618175622,293789292853650363379684767342463913997444539850943537271772938349549458219166665820232013398872219189174954678517690777751805704851062565987702860726681096938054452764286035261513793057277241400194966487294759703130314500918661553477999882212162435583832185455729010639819115191628056818685693960403435685632430612475843644785606210106845706868661184731757360532641010747076065686402972315749018732293155052668078197591705458490957259935355088036553446781788099781407316884263280828013987735330277398,[⟨-1,0,0,4⟩,⟨-1,0,1,3⟩,⟨-1,0,2,3⟩,⟨-1,0,3,2⟩,⟨-1,0,4,2⟩,⟨-1,0,5,1⟩,⟨-1,0,6,1⟩,⟨-1,0,7,1⟩,⟨-2,0,0,5⟩,⟨-2,0,1,4⟩,⟨-2,0,2,4⟩,⟨-2,0,3,3⟩,⟨-2,0,4,3⟩,⟨-2,0,5,2⟩,⟨-2,0,6,2⟩,⟨-2,0,7,2⟩,⟨-3,0,0,6⟩,⟨-3,0,1,5⟩,⟨-3,0,2,5⟩,⟨-3,0,3,4⟩,⟨-3,0,4,4⟩,⟨-3,0,5,3⟩,⟨-3,0,6,3⟩,⟨-3,0,7,3⟩,⟨-4,0,0,7⟩,⟨-4,0,1,6⟩,⟨-4,0,2,6⟩,⟨-4,0,3,5⟩,⟨-4,0,4,5⟩,⟨-4,0,5,4⟩,⟨-4,0,6,4⟩,⟨-4,0,7,4⟩,⟨-5,0,0,8⟩,⟨-5,0,1,7⟩,⟨-5,0,2,7⟩,⟨-5,0,3,6⟩,⟨-5,0,4,6⟩,⟨-5,0,5,5⟩,⟨-5,0,6,5⟩,⟨-5,0,7,5⟩,⟨-6,0,0,9⟩,⟨-6,0,1,8⟩,⟨-6,0,2,8⟩,⟨-6,0,3,7⟩,⟨-6,0,4,7⟩,⟨-6,0,5,6⟩,⟨-6,0,6,6⟩,⟨-6,0,7,6⟩,⟨-7,0,0,10⟩,⟨-7,0,1,9⟩,⟨-7,0,2,9⟩,⟨-7,0,3,8⟩,⟨-7,0,4,8⟩,⟨-7,0,5,7⟩,⟨-7,0,6,7⟩,⟨-7,0,7,7⟩,⟨-8,0,0,11⟩,⟨-8,0,1,10⟩,⟨-8,0,2,10⟩,⟨-8,0,3,9⟩,⟨-8,0,4,9⟩,⟨-8,0,5,8⟩,⟨-8,0,6,8⟩,⟨-8,0,7,8⟩]⟩,
⟨2,-2,-1,2,-1,[(-1,-2,1),(1,-2,1)],-1,-2,1,4,1,-2,1,4,19631786021782589153748232533184924431649047260287315592866904032454674261731502042765331753683166934172852282562558495212931918707928337100004814945753587826158039651331793008814477853476041233338120058250536403737575374339164587172528473584632042429983934501758235490666222415063608001572374830046080369512281067822969454743181665268213631422662399394583279394363172448726267342969757959074642399642906790410664292228037879124214021509405009726467198131556996569109606497884630725480966091244911138021162398008169275457145074663281561339860280955535733956228863898467348773942000275027347500974801466086514767230765490130131780727595696349502293860843518706452846304734853374843789346780201757501744300812678794739387817507143314381831761220291391270069868460092948298736478629723839186391633861037844373730668527260237478067473584071629243762184802310799547562694336131926645474532869444654748531172174702135959732674320913601244039449167163953259089122160853683217875437007548391360356340866736251270722928223428617594061187358188156693350642110639724687565965985441580358325567362070840267661909098045509861061517184080210712023050073464265168150908527439313553081451627451015893497486945735738011231303388898758547676062874362261511194594224621335081969485327148739919522904764620204173882843419683979409012763942060378075496780925354825522349040760016471153130633726639424535528246012226072129194482677072571683131833491203383243771863082628461384474301648829772963183937893502254536960497813677404177571729993440461369383268195017101067936282408523188115711960125572386318156477521745704039022423707767397532545227141291989963631053796413572234033797100890705399272705047188326175139658746732202037312915537418405902170552890970092352366233245321766983285718249430313351168352204443564515306294979257290519187707155483397666462203814724263428003456772232291898459870152741157898140590549351373421172566986325649976678321351283353569332899410396426907373038496984120636305867434038378371318074509336055890182008694353085467147042431937502266987458615941099380257143089206832094045808412952961366054809480168759034816057913357335546565739757893861498528765235934577851076525708606259151398008935888409501537999590751787588782926899042353820993371531945222883320113945993531115791959607345904896912674259969,446091108855824443354692778006531802036432810177484633265802840750811512194978303521628274739437931463283226779292387776652764912351324709845627900190353180043779172265377580021566559193227370929109633372723752213362251373449684764501377092767168998226191900589645662547946134832898334312879821741178713181639294596151533799333599293912247671132865419783994487643865868466899304221467591882299098842038102653273072362974356830605845570231717575856569585354241151812440372400493235231365077728051259415,[⟨-1,-1,0,12⟩,⟨-1,-1,1,11⟩,⟨-1,-1,2,5⟩,⟨-1,-1,3,10⟩,⟨-1,-1,4,6⟩,⟨-1,-1,5,9⟩,⟨-1,-1,6,7⟩,⟨-1,-1,7,8⟩,⟨0,-2,0,20⟩,⟨0,-2,1,19⟩,⟨0,-2,2,13⟩,⟨0,-2,3,18⟩,⟨0,-2,4,14⟩,⟨0,-2,5,17⟩,⟨0,-2,6,15⟩,⟨0,-2,7,16⟩,⟨0,-1,0,12⟩,⟨0,-1,1,11⟩,⟨0,-1,2,5⟩,⟨0,-1,3,10⟩,⟨0,-1,4,6⟩,⟨0,-1,5,9⟩,⟨0,-1,6,7⟩,⟨0,-1,7,8⟩,⟨1,-1,0,12⟩,⟨1,-1,1,11⟩,⟨1,-1,2,5⟩,⟨1,-1,3,10⟩,⟨1,-1,4,6⟩,⟨1,-1,5,9⟩,⟨1,-1,6,7⟩,⟨1,-1,7,8⟩]⟩,
⟨2,2,-1,8,0,[(0,-8,1),(1,2,1)],0,-8,1,8,1,2,1,8,776316847208127372497600733647802366617167781415603060707793538004238172008359068772656483678325559826792631086273037705184694305268626143231729154027054985186771514255748037014778521087925873334008415579279718568450940759497232324320851709649657832912936740971370905286383489560587577962446714933331956374973927860404381736824441629475158034701957807295482166219316839428427395828323457214508065271048944401743051287373957676225741897228296481898118400038536133490838994667941123886651460051360821151430988728975731649320024939724781953536417676052178745992748261625629216184665763781027998305270881249785762244462516961385152240415969645310987653927746368395942591829048662667809138986484300428890402596400519395714296712325344465973371415550705541944127381244246396451781453435373649739818928165703419501985475877492091196871485277957611333345290968933474084001006723885824467595958770256993152517304133648949009248358568687665251155235803671071435989181643336569148510994907771729360643506400294907941560275789125729789750069261091484748889477380848545663048324473149251242052037232439433949324599609730785822396473549439946410357442397860016742470918676641019956797612166198810146113768901655744372905665351986182045447308761813817780566124571001802628317791798284791600708786489602371426226988741800505719784209571086628481907981169037122148893677649483653098036867646953384538011833358606549610586657033019060682099567302631949562826473058863328848512384411584884894472725816984615346758968246369645151213699599804692920164051095995816358935392846128595152874298712484611168837840758659074288500611056289546470320247678614280770574907792799575677107832580606303744545344847554687201177284706249619052744988689061349388063571917198113821173525247177649722894453141348895241512878337560812689771585169231053722060924159754307931939828979105062215533854986163418881253710292150473032838120111323418826010672333144830704247059751189756292313523377141597148285488760839702614468944188230453062935703976277233248260910424864835088492462354263090173464024803703343844974250221303639018228601585822598900329913151562761701706394885969075071077265949122835931627825286926455343427299328095126688161088934117783956456891145454235289434250849514681537550522770019811280576700813376674567135770832079443943305261875553656412475081892702550641769498011707855584009325390489760239346492719285719454690659460623652601861807391610804730049836224122872056575036818256477868799674185607356230464739155565092493973498635301843045592649567634049249130973634118241869604478688410911896488341886368077543409428878669019432845259567913289670624515741989356894032174191682786035973520246507272216765732856420283922413550019734851310326812998855135186983651208451060120717397105718564870269303261287189115351549302759321162281174420738112755373673542969681362749699868386851128994288877662805955343105353086086574351021806776048023486110691756432602063560470236158272856041196835030223889469582141769795413069339974924081958332540378883610538343091168705342438529193284860290663632716412995622184180318884087446824317021553312534301059102592112512666635155299926758460878138937473249991742004211695313663006935774219498153233242710810696552400386936773079651314237724092448644849704037038041316326164724141692039600503121840093960672092024410152915048648355386026880580792437755684768100213096507442654858022216232945336711926841506415918612323238359373621554740543329864265550723706926355189966250719841149421404084875439690293541779942973865364540019079999646035420444730770070636318137482694862815657469756643538339226165437555996760161223851256370785172464692874006465059294643019377392405104377654458825049054279083385768655525280785271871629381170081811102215843554511652287616363049173643548086240612109403035843865172965937396942787392117842278450040149917978753634603523916682151601295510061413537346625591922362445251242552018353930940451340048583683719267799543643322876849546218939199583822811012698287976584914966167254700987626816960135746712146273338730983247141469899039753571099869114075654158935606259212123217797931502038682976461232146975107584821659214321695371759438357110463965198699803387298862039787512615577529992825132361946813714552382637764747314672940699215604523747258200651859012743659567156269668409385278186775624748842160838993404043667184651817483404320643738174357380578433007147229486983203426870726057863921991113600042847174848029283940499334673523886026790823323154067873178653226576949884400055228628688660716899265294702873834826946270466822343068879327081828616919383115758593685552275894325741570,408009458422712959805527079998163769893998591655676739936539567249573827029719242575136149464387402829081396355242569318355256542252860581429659013093357490221947769759732228126063282561786723927217102252801486619835869707459704909886603953634927344659672074318805937765110638514396992629135122545793186147844890148107353905081075072707140319158159492460127284229717369497400253848637194282807083291109709199721768839415861000593177960175360338840050562057411986714419577529310967211584335621445868220744440542374707163256842225998329842527384215661469089855874726280498743284204864056316115753162702856148752015756899416682245582609831639056993195622102642316103077589031161418065042797236741925164889607444444916849833807546836270007897543123876639085164174277431275134906543780168479766855445717964274173836532557654378866550925903185199672524928149288070085114471412576049432722392886283048095870781593770140409110056678958769237890723432632876187019938142138452829045171991249075827097477652351000,[⟨3,-1,0,12⟩,⟨3,-1,1,11⟩,⟨3,-1,2,7⟩,⟨3,-1,3,11⟩,⟨3,-1,4,8⟩,⟨3,-1,5,10⟩,⟨3,-1,6,9⟩,⟨3,-1,7,9⟩,⟨4,-1,0,13⟩,⟨4,-1,1,12⟩,⟨4,-1,2,8⟩,⟨4,-1,3,12⟩,⟨4,-1,4,9⟩,⟨4,-1,5,11⟩,⟨4,-1,6,10⟩,⟨4,-1,7,10⟩,⟨5,-1,0,14⟩,⟨5,-1,1,13⟩,⟨5,-1,2,9⟩,⟨5,-1,3,13⟩,⟨5,-1,4,10⟩,⟨5,-1,5,12⟩,⟨5,-1,6,11⟩,⟨5,-1,7,11⟩,⟨6,-1,0,15⟩,⟨6,-1,1,14⟩,⟨6,-1,2,10⟩,⟨6,-1,3,14⟩,⟨6,-1,4,11⟩,⟨6,-1,5,13⟩,⟨6,-1,6,12⟩,⟨6,-1,7,12⟩,⟨7,-1,0,16⟩,⟨7,-1,1,15⟩,⟨7,-1,2,11⟩,⟨7,-1,3,15⟩,⟨7,-1,4,12⟩,⟨7,-1,5,14⟩,⟨7,-1,6,13⟩,⟨7,-1,7,13⟩,⟨8,-1,0,17⟩,⟨8,-1,1,16⟩,⟨8,-1,2,12⟩,⟨8,-1,3,16⟩,⟨8,-1,4,13⟩,⟨8,-1,5,15⟩,⟨8,-1,6,14⟩,⟨8,-1,7,14⟩,⟨9,-1,0,18⟩,⟨9,-1,1,17⟩,⟨9,-1,2,13⟩,⟨9,-1,3,17⟩,⟨9,-1,4,14⟩,⟨9,-1,5,16⟩,⟨9,-1,6,15⟩,⟨9,-1,7,15⟩,⟨10,-1,0,19⟩,⟨10,-1,1,18⟩,⟨10,-1,2,14⟩,⟨10,-1,3,18⟩,⟨10,-1,4,15⟩,⟨10,-1,5,17⟩,⟨10,-1,6,16⟩,⟨10,-1,7,16⟩]⟩,
⟨2,8,0,2,1,[(1,-2,1),(0,8,1)],1,-2,1,8,0,8,1,8,782786154268151952731449020406807053062717500935007515340140182436046406760872701149769974297652554775290036869122843562031863279456412087621244137814854389332039233783714514931943047077546965674066084687943080801519786484031431415196394650235662605500683415550484097498072893401257946678291370046350568597866344901406807370217324370607651811307288778521735972074235736253995468562209345033863803485896962036469222596337939228834386798077856367506990897230158696015469988489816576921440440585151881217942089700900847087245885649565803242853614151889595344122910926316056663717730790423236714120891244658081167288979928248065330354369955978157183057373302371969009598870506940757317938126331377315559872304671028068080238538371177185619787497678568626656878776917700255701215943005457875202386512107987376841353892968129058604533306899791174275241934495374343564929011392370187002193889082283925617891720619357775347518438600182034170177699603497057306244867092048606387330384162940238116612906596037717986078672245325316378056931174203999757167632821869416557007341399039163677177726846021285521727408063920106942488999023974929694407700343392462101063142453923701462184721602829951604271900484470852445681374760810844491904388847578024202324436809123927907910453410293447408596098435412752110502790255565652582813753934423889943520323256892889967872451521614670226907347904022053485568929255776453061120385247493228058457461279304609454370628668200705824700621967509894667258141450995463466007522011953106077811770995660016600832285571810920700743659120007555771517951419123980932047328348368848163628299799281672738771947310335187056056633036487357206626561521460396310351303348852814061265839703836437133641617614067174014712783283721571846312148749224746278361318185744523920049996734706051038680082528660665488841789757242015632400963025885079146764085473768751269397220128723240166569680067275809984055194137319207406338920820102370452492881049623360753760073168624405001143615685825279737153299110594438542662916955639854847083233911124169866766254051478433512721015886415572097806177516336475107377093270144559686421651362788805369035171400464057096593127585666673352338151073907784222944247725656729875235714549509962600119201197705629298210492780962739850684003620882676530261502344216646110928886853906983784295791191830976764961197874822204837388470529984366899375324921589083805901211459746357812191857875076442738567222754650695276113917187950554861002952711635591921977917191043555139780069528463766463348862460744828303822709132617864979574535506057965415227448313764123314443353998732078315233123888098300834093170442166836256856696648630850479792569832757211693670554674352089527758670256972328561654932631922374578833921947643941950579899554307220630478767744044750224158908852989925429439256885972235770591119399653969445202130555579639495602075501903485906344598804996256886509234485916153361631636688160321565454366697634946968453257804040801562783264622446576446357019969273583631986895818308838697773781940394248379155480504922339531931012540452820347576781900572465117624863578863270278081778594789404096249199584978489561025758221171509300184902611695670188149849720566274273521554138939427245262843324899895230981770815180518976289549019993595302150069686656973367066957039551163799360415185589076122363630498879958071216732605552786743933103686497896427821492392690990456060981569918506126091069661219053932828181355974165116604415586188830203706025563404590277084399579546644599375312934011420563283727900538054677349059232002674609171918370933663767673582461201172263505522491977150023598576826852573565326330814697335113178767022367465379473484301932526464481974675515059469010656644923220485608182150322448718760137991747470460178486481392012785272150139944624228866861726682201441434673757051176191779577953773904890976047106230960738384963978306048949020137987523839288886936439630208714912203829065935896616180099583320717970161648998462014758953203650012244242146530553202206555657360121283447769146052650885256087565403316826732463892570524070081025916800003820602372105345539639959974618587747896446207320468810767766086375492552065764966990452741307781650221118680133932872151811268947028772956781531271744854627495170401032771661755861007531911706912558890475225346325972804128757160732846184081148322585842283166707565307759299869206899640953395032347156986545067223142501410746076186695681611289378281805645059645776928929127737546421456344331082795453874920773880737461901522659204725582477642728570643433275746674959404608917223129295790589289582364855553345426502755170946786308,406777545806702353278223009646143947091592402982345357885073503087094100060085069213683390193614900674404032903333481267622273587658812277685158985660132151661660395643066384084981378368337361607196661300870898286218073646665754058257343385535404730229882561399283862640334163805012009390601990422728708331246916878674771555453165503229285813929224085326703568707243897945981334997312156672580701644220663041453753636546912197554973479928998628071868767589465573139726963907104986691191075620123996527514240155274601050942225376065145960024019430091711559273969526185073127415272303295095972637167357287686961874254249938593190198987736672004877220266031254050771314482610067040227197137131824531805176687998090755976103122230809115703424799694914581989036432982136089137378736069353825274807979655421199524035813495494636211039363873207848017704201956427948570926635983693428499685252506843700570305929991278557188601847739007971345204083513705856520751212101631148808909485918308417826561596117298180,[⟨3,1,0,6⟩,⟨3,1,1,7⟩,⟨3,1,2,11⟩,⟨3,1,3,8⟩,⟨3,1,4,11⟩,⟨3,1,5,9⟩,⟨3,1,6,10⟩,⟨3,1,7,9⟩,⟨4,1,0,7⟩,⟨4,1,1,8⟩,⟨4,1,2,12⟩,⟨4,1,3,9⟩,⟨4,1,4,12⟩,⟨4,1,5,10⟩,⟨4,1,6,11⟩,⟨4,1,7,10⟩,⟨5,1,0,8⟩,⟨5,1,1,9⟩,⟨5,1,2,13⟩,⟨5,1,3,10⟩,⟨5,1,4,13⟩,⟨5,1,5,11⟩,⟨5,1,6,12⟩,⟨5,1,7,11⟩,⟨6,1,0,9⟩,⟨6,1,1,10⟩,⟨6,1,2,14⟩,⟨6,1,3,11⟩,⟨6,1,4,14⟩,⟨6,1,5,12⟩,⟨6,1,6,13⟩,⟨6,1,7,12⟩,⟨7,1,0,10⟩,⟨7,1,1,11⟩,⟨7,1,2,15⟩,⟨7,1,3,12⟩,⟨7,1,4,15⟩,⟨7,1,5,13⟩,⟨7,1,6,14⟩,⟨7,1,7,13⟩,⟨8,1,0,11⟩,⟨8,1,1,12⟩,⟨8,1,2,16⟩,⟨8,1,3,13⟩,⟨8,1,4,16⟩,⟨8,1,5,14⟩,⟨8,1,6,15⟩,⟨8,1,7,14⟩,⟨9,1,0,12⟩,⟨9,1,1,13⟩,⟨9,1,2,17⟩,⟨9,1,3,14⟩,⟨9,1,4,17⟩,⟨9,1,5,15⟩,⟨9,1,6,16⟩,⟨9,1,7,15⟩,⟨10,1,0,13⟩,⟨10,1,1,14⟩,⟨10,1,2,18⟩,⟨10,1,3,15⟩,⟨10,1,4,18⟩,⟨10,1,5,16⟩,⟨10,1,6,17⟩,⟨10,1,7,16⟩]⟩,
⟨2,2,1,-2,1,[(1,2,1),(-1,2,1)],1,2,1,4,-1,2,1,4,30059557173346826593758664664385184903958713863157961268079318847155250085965230846644867889746322770547620768765038165754645118369801100917824289608214537017313967310203675061111318165611369279255507826124778908490572168784077214337192837709005594222973525135710982276110768311183933676748924433625548188167866330057975234678201341118720763022362265074008302117898114154792115567452543063389676104794521864784457053454137256689053348473754420712692693522894010558129675129845503942403185203529337056102145538423946868219671238964620726203921818208495071879373826805219716444155190739337618536419008043846473346725094213494496579251733919040405602356137102668647957585032110508016529177851997419864005024628794158610202772360645607813578973482855904581005548874829192672683296065591539008840183476811174768615126703229965390426657510278140614303061907908510584940481445995354338159412591657211850364350565910791278317568609176687035717118922438357012851604653165202056264330566513665690256023780056220739098687919801183808225039433935877323866753628306551927564252904366998529618117593445063289706277858869179757087033071902193551852537765451699997821473956491161204641509454431308231372216456109400664299859341541349227046240427622234673683959433972181496044999354042882577938103508060795208953274870963182412121322851386080101589609317433846762878977935494676200663741243599210177613232624180055273902161354659287114985845541298757977067665188800133518639798338351782069244712451645715886593950758106977899856923682792002869350328708840143188501888604268148943688710664734929280023688616527649348666293409679903504260064758707056110779783494305435135200437118920437238537506343956173533825459842316982395528697695330329457927983519455118759125555545124413594218220113905527888225104163303784797629395146619058596762717040602069817666306539226924545408414605976596916452795330667941457684392947945088313166154588118350705578191276569228161728454108945157723811623645462832476803228719771384331647916344403629163723021737718350337189802396378830310772266510131108857849621215024631090136809374749147873063733070662861989438318826270500816132848296975985397195533620522798511204266877423128455386677230150220926991863278483712211666010604186973200955480772164986120057066916621586819364969083241565338967580354565,431972400360050923544201021324440729987309702954118632219295744011739365606424425364857100813523447462079599871095172291759244838475408232319245970913140208906682939279448777379148707873002344841912684660012868982642980260304142362396375567410184251720770846616346410100563787575775438333737232011838147013282619689369429825255967302258568529030695698996773269318385003705384890921532376324359144866258350818890505275225104247773153204300567668858813687619188179748341924774227389026197945525854358566,[⟨-1,1,0,4⟩,⟨-1,1,1,5⟩,⟨-1,1,2,11⟩,⟨-1,1,3,6⟩,⟨-1,1,4,10⟩,⟨-1,1,5,7⟩,⟨-1,1,6,9⟩,⟨-1,1,7,8⟩,⟨0,1,0,4⟩,⟨0,1,1,5⟩,⟨0,1,2,11⟩,⟨0,1,3,6⟩,⟨0,1,4,10⟩,⟨0,1,5,7⟩,⟨0,1,6,9⟩,⟨0,1,7,8⟩,⟨0,2,0,12⟩,⟨0,2,1,13⟩,⟨0,2,2,19⟩,⟨0,2,3,14⟩,⟨0,2,4,18⟩,⟨0,2,5,15⟩,⟨0,2,6,17⟩,⟨0,2,7,16⟩,⟨1,1,0,4⟩,⟨1,1,1,5⟩,⟨1,1,2,11⟩,⟨1,1,3,6⟩,⟨1,1,4,10⟩,⟨1,1,5,7⟩,⟨1,1,6,9⟩,⟨1,1,7,8⟩]⟩,
⟨2,-2,1,-8,0,[(0,8,1),(-1,-2,1)],0,8,1,8,-1,-2,1,8,795724731370564487455706056229145792824446561296237004607163481440515894849558382133784421698004275313881709386774960649261291531119686874663587709844978585696689850571398205309082186679178185909391586790736754514865372650439781389789943295707566089522437661388341793954891415604029916143181493051119258173238691179880297017922464143544108942769602616949542516973403274306949356895575612281850811259225875894595052729144246504049331570234604369188236999917905279689313511331045809166993249700916799269383561560289857592427906863981502116754929916119460642555547304783894495318052295038359534972998437566000115003164502198376334200283879365775657822434508101266076107642719718737170070294839532151542625636820051938460061170651884771994223422234398536468170030147704725814190116966951504130308033281128339137963793209697314296097427052878391647259944788804553270321259405687168230710023118043483369708979198550330711769009200637352022792711811442961777647719431242332024967197667156866590415301581401148073961186046520462362059957921681464706935962215858047286718814790195581069284558232681263480650398494048630875415095765841276909827387278554402016913368975492836060319727647671309553735296704413688151057320380652203511408963306032314688800163059725582024322431141762613626525486098245076112819781105353952351924515507832472502256127727439010201747496483903907538892124784514693200838191781034502114109851090430268867787403579671237119825965422876710000229333013094924979739135167215159473151556973436935585964150758993160900288670062744992650992887022646710118953342859994515713907840464679571090504828399202468409522083889944583793951595455133731103775027735466975699452860093922570595529892655139284871897487900397277246340135722841502283741460120085609095778577508465916157069329246629653498224283528972316370563440664923085587715653779094396983883910646837485600951623424963201930665717195714046160086820116883754471400982720755854709605411905732294958765333739772590300970982920374010134850826302403458068131537053201158492761505492110587169844891284002458972095965849877072712369350149639886976196624978994367200481072620439252053369945775943802867909189826489581525333576891617046748242745022598737988398352397432168412859342339599952810638631790364210697347612864006907707883176233216061391861802302098997566445512976131898385687675070701663417725109791347449214232289393863567342818860727443751659085861094280828663244746706035440777954114830411176398705864399548735956390856186812898719447856749519842013746849917516973262620916536926338011018988091700633336598384449353506655909871904944605421437016186959295523387785651295374312243713286048989405882981635712878290762706504536299806916609724564865793270669801202876468333343597747856870239613961690566548841636584011762310307497427431727813862754270404455808888116587250187675639358392061550756230803377877196752935680737261416312562431708214850691969808215394870958503418814049103130220777861535572759308702832258124361794582776827714324946027743376664859298020453895777418199498642715375120005082296496589626745805712197349499077805687259779768100462539049487209482872395297025511424026291470612081419775946594698968839368282063270088347238360592634991610321959543951007794705899230001457719898766203949429857928645379236434903955587517307993134408694642413469318410091548882021211140569215789270087946663100257525206858867292209692636949305040637376558097775753844502207281737669940640542889685072474889268264592549671414903959660631424972317588279694709775615508210994254202056676453341124130092903090177639463373610716576522670248609679684467337888005718538769878558561042582456383637559755564411782067136394166600697306762927565342625804732339114927412040488375217929359840707157337540553083843069049328259230164375828180923863055839033971412343565355195402539091872322020381800238283734871460656957901215916480122253847035552344812181470075503291642153934500306622022761689001247355040072115801759359803378021725393399944005548134023953973615210212031065650046192005651283125846392946980110792620330422971040409442628760496881010911683314753240851097669749291563091111337008574754678047661536400121422299039021588827006450176755713238975032464870541431352857544147631721570944027812456471904384815740330247564111839222235228774525629484750061103940714316923044823609678999284484285118900185142922753216037697788068627000081492105470711684965269291702810498114057129976140445717464402932020469335681942599562487754800889875390451203902245452708297205614628228296175297476979890398980179217433477879817189151649952202136409169445710996787273063093645195,249256985972812726332183904763585486551150355194993722350733774877618205551513931035857147212611105686855255370319582072530871598635825065378811888634168790475617535051966663400166336456573156350742385906694783740571687642134624289430758480082384691034334744522844262963993952935293357775112261802739376089504209513748773280889415742677254360360525680609687863492167355593882167652520926765927260041788852671141866744796147618483924804852447769153586524482556062429140300140458970271223659973904670991983718902058739366823802917971530145459602752502166353957372669816121037997456513148684450792771234846696155687890144935288714642254339956882068166849148898497862896810244073630466278694106183913963777336403714407944046942773522729846219664105668302312847191272494036209775248948226338572796925772927588848510073490272543715824047055378709108184498577758300128785904749245638979287797916598601439454222299075783193442865606795984845347892418373148507679361002624111056174449159544953253086333732482214,[⟨-10,1,0,13⟩,⟨-10,1,1,14⟩,⟨-10,1,2,18⟩,⟨-10,1,3,14⟩,⟨-10,1,4,17⟩,⟨-10,1,5,15⟩,⟨-10,1,6,16⟩,⟨-10,1,7,16⟩,⟨-9,1,0,12⟩,⟨-9,1,1,13⟩,⟨-9,1,2,17⟩,⟨-9,1,3,13⟩,⟨-9,1,4,16⟩,⟨-9,1,5,14⟩,⟨-9,1,6,15⟩,⟨-9,1,7,15⟩,⟨-8,1,0,11⟩,⟨-8,1,1,12⟩,⟨-8,1,2,16⟩,⟨-8,1,3,12⟩,⟨-8,1,4,15⟩,⟨-8,1,5,13⟩,⟨-8,1,6,14⟩,⟨-8,1,7,14⟩,⟨-7,1,0,10⟩,⟨-7,1,1,11⟩,⟨-7,1,2,15⟩,⟨-7,1,3,11⟩,⟨-7,1,4,14⟩,⟨-7,1,5,12⟩,⟨-7,1,6,13⟩,⟨-7,1,7,13⟩,⟨-6,1,0,9⟩,⟨-6,1,1,10⟩,⟨-6,1,2,14⟩,⟨-6,1,3,10⟩,⟨-6,1,4,13⟩,⟨-6,1,5,11⟩,⟨-6,1,6,12⟩,⟨-6,1,7,12⟩,⟨-5,1,0,8⟩,⟨-5,1,1,9⟩,⟨-5,1,2,13⟩,⟨-5,1,3,9⟩,⟨-5,1,4,12⟩,⟨-5,1,5,10⟩,⟨-5,1,6,11⟩,⟨-5,1,7,11⟩,⟨-4,1,0,7⟩,⟨-4,1,1,8⟩,⟨-4,1,2,12⟩,⟨-4,1,3,8⟩,⟨-4,1,4,11⟩,⟨-4,1,5,9⟩,⟨-4,1,6,10⟩,⟨-4,1,7,10⟩,⟨-3,1,0,6⟩,⟨-3,1,1,7⟩,⟨-3,1,2,11⟩,⟨-3,1,3,7⟩,⟨-3,1,4,10⟩,⟨-3,1,5,8⟩,⟨-3,1,6,9⟩,⟨-3,1,7,9⟩]⟩,
⟨2,-8,0,-2,-1,[(-1,2,1),(0,-8,1)],-1,2,1,8,0,-8,1,8,802124648738313297666392043050409693886547279232708633405496453636770678719991202313691090022257008354250275448651854257508042471224007558961575040274439001199741241910035041635941622939110257187196519956055061595789544676482962332876984124707295435386335607420406610550908726244694566395531883665559026902695228675056312407345906168573119400994223381143802127126141914840175616608863878940914347901407823515920100045047530453060481672792732747877251711636998500366701339884464705931762836646555718481076044825346408707708709382501211613163190582638435313923247260194671027043901361460587185793820009581390869980216081766667971982582578006594613439595813956702044701672351149645564459702300155449365330486953593289610744799736140907974705575729999406670103745374648336392210404224397781946128143145859780377855867295705067976749095122771949026737496341784486710805076414559466183383186136926050814940177339145910574709882584448884118298660396773410708805423476025147903353571463224755837556733040090280922260945536546002744550716770994383801966371305127786874836790647494767247442089471308147549008774792296477468387475379267620699177178043028067033981642965016668056828312973090291381242440017554859719928543152662869148042009152635348115801513889093427449420193017888207844142301053329255130466049913446691665666649118305863211935090123080126278573130784264540046912648392514835334967104997207793314757329339383019990657843855133154330406865438681908734735174943486412285554246092318577311355435117195712906321315682909176953162626863342786337503835940705030402612565551630235613982611726136059724338185101841078387075237113553490702129066523588225980952561353031791438119918781812157677659207836818196977785981114335220132926583474936031985555219923021967736275666437150554822699764622088912420211518368141533576771458611884091071904469979475130591537464451220663102670779203021287249795714356089330556274676665830641854769532617283091470842048181706631839822241839469970558908857371966374928848593786908155443504384523211348068970793963705779279892209893398590078708254106484877786214647049256021772503445870324150390475931258059301449922488530110261980526239649936882368722128646690385312572672548588302024194531036192983574848973365884300909120857364047050963891647437056668299940658264110970627540703544680077089933982066890609936296227305279937203984503125105060338159272938628848308084824034142915997239016555868507331924286751154302659503794007125305880580686048178150908127627897603023644573325606811918388685157468581822449605605884788513775359630461668997145215202843366556723198506862159278865195206606683780212811895436534475775136405313220180959339583257596000252161493756889890601110721472064242204080488849169302879124664253458869375100244458993890218972387093207613424039137798674809462229385406708771084526546979247734235360154243913126017487131132437061936790251086786230307325249142701171560513819183838873559906478523786679801668880199191353136928613818999601265041923063136671698213273292804699627954075388057745865351747696341115710137515297880424343292979910095511020619096848197318273563916284462934737656343927694735167573980861311871370263604724546299565878080496872134834873875475032276603100233694338538444650100549526868104830557864688460110635956026389005002617691274789039335917390589076899498893083637097944203781888917520391285105366440507012816866741791117683674593921032847511250733793842122949190106578804494045206220567944860716947402931159313297709749055001855644967232004613306386366506469009867910120194619134037010679707654076496013481000002262122950337044653236773897329685491032629180797903450113395042306531503752485496650245982172609379756333025964824681211650959576019470547116136908493583514807801991546816792955796725790333037587406467375874743564845090828922725689401723379753840937509728257535269385514021284726127769211196893629470413290123026081537353543490879364230201489019888465169427248872840441483857024919040716367871009562851722418478892028625440932131659944494863437656069059244843897515408978360859374980166439510569180770935776601137942789826238648978526957959939668177738077740295790927830494626441699069739004311196353069252435961047935222740915784135571276793867116736250380339789409635481948941438017431545472028307773975051038903358508504113700768199630190767301396175857381627677076679340024596308292017836907233007942133727442282192693739153750485648589511057595003423896062049076450329809068228439518414225788323414793217067556846443821511002443078495119122628017788265325019344535990477127178217303454299415548882904555111932307803227174786248356748,250653153604291466871842970322541067964114522255839924386769597454942625563288424217490281403668642272224273547763824686635613676284782376636761634955176469726105485901118417912428998955055614778622475684996512224817323719649042522860675942476446072355689184487201470707920926313513925173860638178889223176284068245099430848115522482863440372453624146587965034479840460857254413399090863359285208087992328967984934477899716307227003659649904048512120637172241666301043249423097693970460334240215822332035873252680379910492221735338157119722729713955451488960958130637552486880763798439679413897099974750697059620758281721123473460690752601209408986352099044372461422386164921698219758312180983702537848645968151794708758977682335345304819721106785373372071856954849862106954126027630248815845837948927505182334182143446314865630671839024927257161793801221845892043827161126446819691320103991937038449068544626064380789088559768438937210115264635502195029334799716178637582078645926271218250181062658076,[⟨-10,-1,0,19⟩,⟨-10,-1,1,18⟩,⟨-10,-1,2,14⟩,⟨-10,-1,3,17⟩,⟨-10,-1,4,14⟩,⟨-10,-1,5,16⟩,⟨-10,-1,6,15⟩,⟨-10,-1,7,16⟩,⟨-9,-1,0,18⟩,⟨-9,-1,1,17⟩,⟨-9,-1,2,13⟩,⟨-9,-1,3,16⟩,⟨-9,-1,4,13⟩,⟨-9,-1,5,15⟩,⟨-9,-1,6,14⟩,⟨-9,-1,7,15⟩,⟨-8,-1,0,17⟩,⟨-8,-1,1,16⟩,⟨-8,-1,2,12⟩,⟨-8,-1,3,15⟩,⟨-8,-1,4,12⟩,⟨-8,-1,5,14⟩,⟨-8,-1,6,13⟩,⟨-8,-1,7,14⟩,⟨-7,-1,0,16⟩,⟨-7,-1,1,15⟩,⟨-7,-1,2,11⟩,⟨-7,-1,3,14⟩,⟨-7,-1,4,11⟩,⟨-7,-1,5,13⟩,⟨-7,-1,6,12⟩,⟨-7,-1,7,13⟩,⟨-6,-1,0,15⟩,⟨-6,-1,1,14⟩,⟨-6,-1,2,10⟩,⟨-6,-1,3,13⟩,⟨-6,-1,4,10⟩,⟨-6,-1,5,12⟩,⟨-6,-1,6,11⟩,⟨-6,-1,7,12⟩,⟨-5,-1,0,14⟩,⟨-5,-1,1,13⟩,⟨-5,-1,2,9⟩,⟨-5,-1,3,12⟩,⟨-5,-1,4,9⟩,⟨-5,-1,5,11⟩,⟨-5,-1,6,10⟩,⟨-5,-1,7,11⟩,⟨-4,-1,0,13⟩,⟨-4,-1,1,12⟩,⟨-4,-1,2,8⟩,⟨-4,-1,3,11⟩,⟨-4,-1,4,8⟩,⟨-4,-1,5,10⟩,⟨-4,-1,6,9⟩,⟨-4,-1,7,10⟩,⟨-3,-1,0,12⟩,⟨-3,-1,1,11⟩,⟨-3,-1,2,7⟩,⟨-3,-1,3,10⟩,⟨-3,-1,4,7⟩,⟨-3,-1,5,9⟩,⟨-3,-1,6,8⟩,⟨-3,-1,7,9⟩]⟩]

def cfg : GalCert.Cfg 8 := ⟨adj, (0, 0, 7), 8, regsData, 0, 7⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hc : cfg.check = true := by decide +kernel

theorem hV : cfg.vbound 20 = true := by decide +kernel

theorem hball : ∀ n, ball n = GalCert.ball cfg.adj cfg.x0 n
  | 0 => rfl
  | n + 1 => by rw [ball, GalCert.ball, hball n]; rfl

theorem ha (n : ℕ) (hn : 1 ≤ n) : a n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a, hball, hball]
  exact GalCert.Cfg.card_step hc k

theorem hrec : ∀ k, (([(1, 7), (-2, 6), (1, 5), (1, 3), (-2, 2), (1, 1)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide) (by decide +kernel)

theorem hgfw : ∀ n < 20 + 2 * cfg.L, ((GalCert.csOf [1, -2, 1, 0, 1, -2, 1] 7).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 := by
  decide +kernel

theorem hsmall : ∀ n < 7, GalCert.conv a [1, -2, 1, 0, 1, -2, 1] n = ([1, 4, -1, 2, -1, 4, 1] : List ℤ).getD n 0 := by
  have e : a = fun n => if n = 0 then 1 else (cfg.A n : ℤ) := by
    funext n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rfl
    · rw [if_neg (by omega)]; exact ha n h
  rw [e]
  decide +kernel

end P315306

open PowerSeries OMA.S_oeis_a315306 in
theorem OMA.solution : type_of% @OMA.S_oeis_a315306.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
    have h := P315306.hrec k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    rw [show k + 7 - 1 = k + 6 by omega,
      show k + 7 - 2 = k + 5 by omega,
      show k + 7 - 4 = k + 3 by omega,
      show k + 7 - 5 = k + 2 by omega,
      show k + 7 - 6 = k + 1 by omega,
      P315306.ha (k + 7) (by omega),
      P315306.ha (k + 6) (by omega),
      P315306.ha (k + 5) (by omega),
      P315306.ha (k + 3) (by omega),
      P315306.ha (k + 2) (by omega),
      P315306.ha (k + 1) (by omega)]
    linarith
  · have hD : ((X - 1)^2*(X^4 + 1) : PowerSeries ℤ) = GalCert.polyOf [1, -2, 1, 0, 1, -2, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : (X^6 + 4*X^5 - X^4 + 2*X^3 - X^2 + 4*X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 4, -1, 2, -1, 4, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from P315306.hc P315306.hV a P315306.ha _ _ 7 (by decide) (by decide) P315306.hgfw P315306.hsmall
