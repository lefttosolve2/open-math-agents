import OMAStatements.S_oeis_a315405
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
  rw [kk_ci, jj_ci] at h
  rcases h with ⟨h1, h2, h3⟩ | h
  · exfalso
    unfold val at hpos
    split_ifs at h1 h2 with hk0 hj0 <;> simp_all
  generalize C.findPred (C.reg r) (C.bas r b) b (ci k j) = t at h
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

end Cfg
end GalCert


namespace P315405
open OMA.S_oeis_a315405

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 6) := [
⟨0,0,0,0,0,[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)],0,0,0,0,0,0,0,0,190510524715447310963565706550870762981366243885161505751675859451393082802737072010929017651546701880645638,153476912417509640374294,[⟨0,0,0,3⟩,⟨0,0,1,2⟩,⟨0,0,2,2⟩,⟨0,0,3,1⟩,⟨0,0,4,0⟩,⟨0,0,5,1⟩]⟩,
⟨1,-1,-1,0,0,[(1,-1,0),(-1,1,0),(-1,-1,2)],-1,-1,2,2,0,0,0,0,469072984093389974322077401229307937176437283700321367773423138736527993936427065771975420966623429731345689958109112454533104649170537358991636139972125925079135057983667661257067059673324087672547259010375655862764,11854293307427163426163791882821137320485292540,[⟨-1,-1,0,9⟩,⟨-1,-1,1,8⟩,⟨-1,-1,2,5⟩,⟨-1,-1,3,7⟩,⟨-1,-1,4,6⟩,⟨-1,-1,5,5⟩]⟩,
⟨1,2,-1,0,0,[(1,2,0),(-1,-2,0),(2,-1,5)],2,-1,5,5,0,0,0,0,474464628534349883704998934177647816725843083577928698917612558955788096651494167169838039801782401146828781843933187521243318616063533728583565238193718969099528947046016041245902348258324461009173742241043075767495,60208211128439745264784719085555765501268519127,[⟨2,-1,0,9⟩,⟨2,-1,1,8⟩,⟨2,-1,2,5⟩,⟨2,-1,3,7⟩,⟨2,-1,4,6⟩,⟨2,-1,5,6⟩]⟩,
⟨1,6,0,0,0,[(0,1,0),(0,-1,0),(1,0,1)],1,0,1,6,0,0,0,0,2284460468625222017020183621018563493354928068001505180126776257708829335336284432203229708201194494010631395606619930276956284704473590090711513791861730622512810738058780019062437067702381630910483026066722788609137014125575632421269585349700726344408407349041265672394351239384082192767787871988415926721436964741191876660169668937354936819964292909636322833844401775342816996529881443321064669576531917365943359206610600016686050236915393200293091184168833338723618100911413724393312032124486403417207932950302255102878036340893296269688590822549305902593916783906890142171077150238948443410382437242171447941046730353675330622108826344833760930758656497678772115986875456076161925145214292902125633969627438185851426870094577631092235417797618331744278283487642463739037206889894117180864145349736151038289339948223239387352465868842024119207747204200646736379032557537347967646219486672856487825676153021970338716655036201795809857489296025258851425209301350192457004981085643968808932583464494268488521070722356024638686182897145487602266400831708325994302279987691046384316245325668432118170306651342638481121539170028408951144530656367364042403158868732207667398518914885991010893357938369499330971225103738426918442799021193739335187527136593755155278495276244693056346242949703586718125056,396202933636710682453186220297651026874562686440537378311736919243746499003298751805838537095108126741932467958497949675539330872000795784491310506594709615694326037452202568089215332108809515498304598067180568201273295344863185882648433049461460225765295316417799686836446190921744,[⟨1,0,0,3⟩,⟨1,0,1,3⟩,⟨1,0,2,2⟩,⟨1,0,3,2⟩,⟨1,0,4,1⟩,⟨1,0,5,2⟩,⟨2,0,0,4⟩,⟨2,0,1,4⟩,⟨2,0,2,3⟩,⟨2,0,3,3⟩,⟨2,0,4,2⟩,⟨2,0,5,3⟩,⟨3,0,0,5⟩,⟨3,0,1,5⟩,⟨3,0,2,4⟩,⟨3,0,3,4⟩,⟨3,0,4,3⟩,⟨3,0,5,4⟩,⟨4,0,0,6⟩,⟨4,0,1,6⟩,⟨4,0,2,5⟩,⟨4,0,3,5⟩,⟨4,0,4,4⟩,⟨4,0,5,5⟩,⟨5,0,0,7⟩,⟨5,0,1,7⟩,⟨5,0,2,6⟩,⟨5,0,3,6⟩,⟨5,0,4,5⟩,⟨5,0,5,6⟩,⟨6,0,0,8⟩,⟨6,0,1,8⟩,⟨6,0,2,7⟩,⟨6,0,3,7⟩,⟨6,0,4,6⟩,⟨6,0,5,7⟩]⟩,
⟨1,1,1,0,0,[(-1,1,0),(1,-1,0),(1,1,2)],1,1,2,2,0,0,0,0,479856272975309793092596973220168907481784555760040921588212216307421058529524449935469706992317641911360798724523257497326373508470749850213969490597544355699653984804441577063052892445389783065521042684364869281994,46435819968635456819895587186893556908856519715,[⟨1,1,0,3⟩,⟨1,1,1,5⟩,⟨1,1,2,8⟩,⟨1,1,3,6⟩,⟨1,1,4,6⟩,⟨1,1,5,7⟩]⟩,
⟨1,-2,1,0,0,[(-1,-2,0),(1,2,0),(-2,1,5)],-2,1,5,5,0,0,0,0,485247917416269702475518506170984180543806311987048831691086073529804668321785799445971631420251754610644598242276351103071162148162382781088787792928765311630381246909668613210605331848713866618366432711475417558507,46446971329304043850250884800876667893980687494,[⟨-2,1,0,4⟩,⟨-2,1,1,4⟩,⟨-2,1,2,8⟩,⟨-2,1,3,5⟩,⟨-2,1,4,6⟩,⟨-2,1,5,7⟩]⟩,
⟨1,-6,0,0,0,[(0,-1,0),(0,1,0),(-1,0,1)],-1,0,1,6,0,0,0,0,12936103407052254369207910354234427048767714828731516164819198262824085872849959193142279835958560196750052672187744860277716356938168695063151467552217786694195546627038462711883327113489445697464062750812364910401336128509446570544288622634624970279835436225515572714509314419247934366064900126927690912135347243493488474655239743789608713115488048186626865578165419557686825716319422282012759875608963190307345403121276118137525913645726875284840183968178368617371065979184367969256605738702355615481020432178204567121619326400363697926067661605480797825679636332478464132745866815502073614614363954461876381964508843817335958356502591012391647544811795615220478747374372653524195909943747457304913438435908527005935340236995986804286073483743034919804543138845536487985006483791686683617320374559672648794067673861281180641234440589486508380445696147350516598302071834381058418007640890612358719348516591921960804772343155736333306946314716029004282788661283344258537026208884133235025687819719772303184791191055640114235569081484291371482695506461780448925500596814553280679823729290726113605863290526250274275010344520986986495740956906691159476754185583924394938227409533014997922508854354861143211689498012379121034184914466879095838098973757283182196102173142957347338220802670436996901607526,177429700009983115085152200075884915393251016500661402199805609715665968638744726822698258512925808809488581819220153685047153577737954603734620742802834841508588469069366834913845985487020082009193693566006343600843626798047525755669053262351239311680132317283002688929197332547702,[⟨-1,0,0,4⟩,⟨-1,0,1,2⟩,⟨-1,0,2,2⟩,⟨-1,0,3,1⟩,⟨-1,0,4,1⟩,⟨-1,0,5,1⟩,⟨-2,0,0,5⟩,⟨-2,0,1,3⟩,⟨-2,0,2,3⟩,⟨-2,0,3,2⟩,⟨-2,0,4,2⟩,⟨-2,0,5,2⟩,⟨-3,0,0,6⟩,⟨-3,0,1,4⟩,⟨-3,0,2,4⟩,⟨-3,0,3,3⟩,⟨-3,0,4,3⟩,⟨-3,0,5,3⟩,⟨-4,0,0,7⟩,⟨-4,0,1,5⟩,⟨-4,0,2,5⟩,⟨-4,0,3,4⟩,⟨-4,0,4,4⟩,⟨-4,0,5,4⟩,⟨-5,0,0,8⟩,⟨-5,0,1,6⟩,⟨-5,0,2,6⟩,⟨-5,0,3,5⟩,⟨-5,0,4,5⟩,⟨-5,0,5,5⟩,⟨-6,0,0,9⟩,⟨-6,0,1,7⟩,⟨-6,0,2,7⟩,⟨-6,0,3,6⟩,⟨-6,0,4,6⟩,⟨-6,0,5,6⟩]⟩,
⟨2,-1,-1,2,-1,[(-1,-2,1),(1,-1,1)],-1,-2,1,3,1,-1,1,3,5034111320951687371431133763896902135098461879504335956682166703457332358764397712877876084703817801132238017613081575024205601150750955730249753495747317911373021649455289513576397168279322345719497970865953730011858629242101902551862624357269186927078699239928652174064579481962846925455778721180228245769216629846302331714167966934836811122047495410175488617584590772695895330423910097235236890175553876975868053181062894393314351120140719667095946888013740103504656423592174997673322772458659623675937387646323822187811131566033068775958200856186712556382282867106495300715515142645533304364061523887265141626485606195206935604415493452612830998767634124257350710733747661835909358889264720138265285627987113993661179937922488368989572399885694343252093890357338302016083626244472501585500669994838769887641872357878954422442748992404763426987947238729075893493968957431831422450016935224332796305054830867274106332450892161934834299917932293156594183242004873973226526277599559674386232677646951431819672814169613587441899300038276271645555732995810811673644900607826592471134947009587434461608203925410973278198455718786482246312256072113619478026170110949949735199347059415110470392303634601659364500504385566888521164043265769207863126247670962642080871743020176784304734854460810800896410625,161615623017110444618487349144888652761021410279379842293131706372252953855357895847584527120659493119926010409423347276431256004208782635956164990024238689428137449227787213670971897201705457403512748604537250190430413313227007146283464080295787866247822861451378101862563921930257,[⟨0,-1,0,9⟩,⟨0,-1,1,8⟩,⟨0,-1,2,4⟩,⟨0,-1,3,7⟩,⟨0,-1,4,6⟩,⟨0,-1,5,5⟩,⟨1,-2,0,15⟩,⟨1,-2,1,14⟩,⟨1,-2,2,10⟩,⟨1,-2,3,13⟩,⟨1,-2,4,12⟩,⟨1,-2,5,11⟩,⟨1,-1,0,9⟩,⟨1,-1,1,8⟩,⟨1,-1,2,4⟩,⟨1,-1,3,7⟩,⟨1,-1,4,6⟩,⟨1,-1,5,5⟩]⟩,
⟨2,2,-1,6,0,[(0,-6,1),(1,2,1)],0,-6,1,6,1,2,1,6,68197675993229831341535484109299332925374609095243113706109227932516136037308713952135689165323676307186603528943484878024814614125917342119547801387358607591178042568594000159620471691848336123681574705577457472052724286553347288392906472409756970326539712046842063490816912437202589495873012955347020880383585008150725590297820089832666788360219122173215416256396417428722952987642361517419524293027276288729885205891328701134222180484084203987987526472869321401570969538115639136997951244498914592585541711826654211522860086010162912580980565891280834954730705230668171787952460580355300169985776973235413320401106737953387784537004557931931045851671670454645631284517999428637689524716411267976902227105338392775219441066527749872202642066646030848222442382304705527677373157676076837945283545087627433433555597170903687740008389052646789843167854511100011443932896831326874223423523507018644969470856855517517049164264210091303653058801484385991791341796427534748776218329407623149679329598112898119107713824845572069196382834617761682482206606712714157998587939436538453575869102544988602830994530397032016589282788177901419106919398277701578542344156991367619704739338992100608528798073120102100009761225622549625547474095850563086826106208414763710317617604459287456685666433713376531597535178434014186679123052566260088966669343074070668448521370396805154035162019211186081286121855463629960285428815096491173616965415123369086295268081017970772572559598870548005817069604041020263587625242275363398369152418785717919272386851857218522715790840305351251462278690389063293582411228692552376430653115474587744112291046393780387426088158833054328632664009307413400517797785587711450217294019831397811610700338789897638723177170308093787793247469972609289607385730965811652691520581172594915690765404236982130549312746342147127377821885895903135991132728671892932025638025318531859593331101472957747000080597214995033283193249786377920039749557103047682790720713743775591881223112449907446504766762297900262370505787934802933957379177724064794149538435031155180425288349467931645775125252259718931940522567616867765087500001712719537400664776346463755162423220034368806885267049932497627774072768787265809761044964557671820477515986551680767925644629906192433619846362751288045529648782687903426409386137470700574243477468938248378675753393671676561632358892059292462991095754749460081262493836114760839828523664386607909399793541570821730708720761522564888526788147289406097334936176160042342172026820123351367676051974076122222780586632652870787291549815521781331742158976234830945183009343490,230346766271294211533314581564907010981352814897845090660394975059148326449349485938699685151476865581305019520376851382646337754484825076218244493121118832811785450947344762722735692619197440494886222529439077491573271247160155185922934402613894676021393173065572470590563732969121597687039298840695852608321981610974310562760570650141662104014285239782457370074077982121984698252850547428787317186702941468898412592381479932096454156331901055137009377354071943623706153664556016321631959599671294025432189580769868673335281972535196239195910326539723551430297618,[⟨3,-1,0,9⟩,⟨3,-1,1,9⟩,⟨3,-1,2,6⟩,⟨3,-1,3,8⟩,⟨3,-1,4,7⟩,⟨3,-1,5,7⟩,⟨4,-1,0,10⟩,⟨4,-1,1,10⟩,⟨4,-1,2,7⟩,⟨4,-1,3,9⟩,⟨4,-1,4,8⟩,⟨4,-1,5,8⟩,⟨5,-1,0,11⟩,⟨5,-1,1,11⟩,⟨5,-1,2,8⟩,⟨5,-1,3,10⟩,⟨5,-1,4,9⟩,⟨5,-1,5,9⟩,⟨6,-1,0,12⟩,⟨6,-1,1,12⟩,⟨6,-1,2,9⟩,⟨6,-1,3,11⟩,⟨6,-1,4,10⟩,⟨6,-1,5,10⟩,⟨7,-1,0,13⟩,⟨7,-1,1,13⟩,⟨7,-1,2,10⟩,⟨7,-1,3,12⟩,⟨7,-1,4,11⟩,⟨7,-1,5,11⟩,⟨8,-1,0,14⟩,⟨8,-1,1,14⟩,⟨8,-1,2,11⟩,⟨8,-1,3,13⟩,⟨8,-1,4,12⟩,⟨8,-1,5,12⟩]⟩,
⟨2,6,0,1,1,[(1,-1,1),(0,6,1)],1,-1,1,6,0,6,1,6,68972649584062116667575637735403553599760325751122528466946515845464169280249819644515919635241471126896469629601969227775833014109430214836454155682328010127433581673034952308988406274566212796409376185756155384957117641199624412344880555821906397250673449712309819336960997993030970501310783539534304736431842620969658564623272566792450086991697654932265818645593471301707129124588397216414306169032158219879931049258765042695353096553777709848225249454326146755740178643827268933418200336576873831036182096173969015560162581259142495167997830900254285312609842014595193101787332515617406671479885449253421312791373724244046054833987821690205485071811430318474792859506669028436137863542169899791361139774720267926317648510559629833853922863028493494415684888194290444594068209282303853154713580042337376681052273732380556786257509508636450205064055171843832313533721779081923932681631835155837422408424764723677565207999610070925965400101344965853621088044471450194019415573754688050055138389609289200228428454226281375619775800383568545207331561286777334987533259839157788376087087500564416709197077084699258359806304105188446178330957780731266830805028167492021571395990311096832773328460013117982872473541923871436709446041060520621557221290402039327965026540325036134584363116471043367835415694896202478591766728458385582126363525881692084205045727495661399250158214019131050792778035925381614680089158376880618924871850459710187551086589446710468011919611995494937583140515456470737809599607572643935672610097407429513531192122884282957327574492797431339788645321742218986229648511710360809654428394738224444712839086739760463481293751688466494518126541468078842457601756642341297314647763621210205074627197221699039479270583598871772860977225606529826292907164152101259809292418366307127664882109286355488494415879427299701848686725557055066707135453262409982897987562983524263955040069619151588641450685518683796218597965778005788762652324587539239794307445232565745863161994491343797073925329523609731842528606861817616628281737844452587942219639455208865020417011072311483963276111638806443674862553892519793171624975810940403218671267123012285566434916230858751350000437553351801433496049479916621455067871735105739921134014076995956591059515523209743709407422606410800610857405701374249631852909453091094780007949882051204821499284177531456293008917150731755179816257023383639373783602750295758352314861247950512155508656226982447668811400988044454919488906533532079361908599726446053975503791968227687330689483949195233086249665130865026688353487586671876448014070364628921130250904580,230387958468409955635341169135893666428489093835394006771974324931007038215826731725819635307491161419005382737925720458508450501325178625910763054243171687442303262924639825389233031584324655197111594434603654429589830290684646246764454014108020788687549213735118759567457110701123723130260805213166610884690668549603948153873854858046643154439090495836434984968434127285904637574969802014347696121350717075968025930391231519550867763467934050406147658683871589875699763889828235980509338752145419048254280515579935680227142081843507953068510405605580774750104580,[⟨2,1,0,4⟩,⟨2,1,1,6⟩,⟨2,1,2,8⟩,⟨2,1,3,7⟩,⟨2,1,4,7⟩,⟨2,1,5,8⟩,⟨3,1,0,5⟩,⟨3,1,1,7⟩,⟨3,1,2,9⟩,⟨3,1,3,8⟩,⟨3,1,4,8⟩,⟨3,1,5,9⟩,⟨4,1,0,6⟩,⟨4,1,1,8⟩,⟨4,1,2,10⟩,⟨4,1,3,9⟩,⟨4,1,4,9⟩,⟨4,1,5,10⟩,⟨5,1,0,7⟩,⟨5,1,1,9⟩,⟨5,1,2,11⟩,⟨5,1,3,10⟩,⟨5,1,4,10⟩,⟨5,1,5,11⟩,⟨6,1,0,8⟩,⟨6,1,1,10⟩,⟨6,1,2,12⟩,⟨6,1,3,11⟩,⟨6,1,4,11⟩,⟨6,1,5,12⟩,⟨7,1,0,9⟩,⟨7,1,1,11⟩,⟨7,1,2,13⟩,⟨7,1,3,12⟩,⟨7,1,4,12⟩,⟨7,1,5,13⟩]⟩,
⟨2,1,1,-2,1,[(1,2,1),(-1,1,1)],1,2,1,3,-1,1,1,3,5119391603131872781318458380177022101856823079555377010719313764548021142668711199896874411415125063429802358147254515293900302335489901082057982375226481932386849648179492413589489909342467810904960267957098922181792960560235679339030560215959859201256979804274383490096525476306368940363174784393315987115715137739625239164550378644507668614685958713238654700562429630333899164555544346054960086847589527020587617495699454653434164624513030507873557966622436029070561677675933546240759930048354439485869517295929090104665118815281724008876242485685565668672185091944783131925041419364487145518582767981723742141969619901598621556890738712422485903671293732922737485982588301443357693988561487723125115606793209471502565486272720534910059181351744569895016316553351025451057971803177943073039381441389601979464545167874764224393058309613564643086281972696256970866808767526497648175844982109950530197197539406205882387500865524546277696352876483928283054301646629364751107524439220783591984453110419641069612081765515725221009159461871462939947841776280051462677385955447159582591718047551202506100250328092976468819269822877733008902872774473263910015139102363458156268854497487995652460571268478286242988366799006482525544796696465282543894514217582942541085104500882157941345339132749670534719493,309331876963859421318313334056298963919935267502994249395691666668873595565470374299684409322397260780594633551403328279801905798533633038881499279048902185022913024749099814641425115768350937197968593966286010321890436352830601428252226295057436490096742351414581401524514139753510,[⟨-1,1,0,3⟩,⟨-1,1,1,4⟩,⟨-1,1,2,8⟩,⟨-1,1,3,5⟩,⟨-1,1,4,6⟩,⟨-1,1,5,7⟩,⟨-1,2,0,9⟩,⟨-1,2,1,10⟩,⟨-1,2,2,14⟩,⟨-1,2,3,11⟩,⟨-1,2,4,12⟩,⟨-1,2,5,13⟩,⟨0,1,0,3⟩,⟨0,1,1,4⟩,⟨0,1,2,8⟩,⟨0,1,3,5⟩,⟨0,1,4,6⟩,⟨0,1,5,7⟩]⟩,
⟨2,-2,1,-6,0,[(0,6,1),(-1,-2,1)],0,6,1,6,-1,-2,1,6,70522592331296459502612507795186682715549304921556538231176813551328665007737971267152134341961980056997984980952489470319240463979350303148578499412169418050177332548200438716705022611659991567987946905946338486168941500452254204220536837951765621729845508088965126550353234002687785441572509282605839094287556196511611250532696582989641600071375274198765163175762562071053038421618584455458477451649791659222550338119973041279615516394859890477577016797676878548367345930617773382030081249479328385974584058231467527336077364291669062795082357458893182478016948291204675827987931851209157077176986414140756982183231547838652475470223332095602808029464684616663798407241596080008226943118736609376489054521652052970605158167996757073244132183178375397374821605100136063872160545697606355502553970725861760509618730260784252846233174367592781160591788194285492585355659558821301027819513361509403166987360543143093875204139536384667618246215185402800351315869040328679481189940904883088237321605873142225457846830246073017085491911522612747731387338722687664242115620198573783898146057936609489991094470135366447223455250864450547938724942889425129326949706253800562095564688271366781584434274717312242112812305702712794749850204806827989872262729671145944249406728919178360451887777959885723097920397847557878864267497156502619688204637492384051726186055532776573553546272758896974623032186493022098323359996960493104076012448252882209877907250349851085873906986065469906817903051711078131331840956739834103848774643449370585102186371276715965227225011535106866013487417211698762174922745614056340800045887806277592743539809847429381902287975817125204772129845197409580720308996606244638441310057986837449437943558666892896861219955683716560988581458259128975891141201157055137777200522914991407242081269323746773272583606057607196037001554894354555630557120822762804755453004737945412870017549518275610300710329545331391929865143437875609296398722053797690989367930575755618807236255245351705145507093678928450636808337893172642460151978581470714069107448592425556624480208942853745013607795655506953546367878835261582676153431547293646976125109502284154678798157186030407058593253319081164130992104421474005317256576693172395415180005002076693227199510446064776364058998001586980229022120014567689478840255878193012725688191134512044764996494426139766765070452012541340021395782810374172198988967588542608519348370842407524173660098522689077790837602842124752446752804197303427746129845188107840603675138711749886538380712247633577540013481598824809485240455265090775002508368050305771104649063915,87451034473062058238015980860994703775000014215904177626311406315333459081417079555225393126831075064009413145534326945495994391108629577123880306964192623801660061847278082697454488483271837893330917336884901562943608575192893979358366708820211040675132190198776713128462065910251389724272359574949001921835457724493710109164055570952405414154003030127674076748195183926886445255018724014028049232690200173802576669720547164175959202946880387426995414127689597146745473547054159378812965966899816231226174248830618785427890154277260944580929848981050483233090694,[⟨-8,1,0,10⟩,⟨-8,1,1,10⟩,⟨-8,1,2,13⟩,⟨-8,1,3,11⟩,⟨-8,1,4,12⟩,⟨-8,1,5,12⟩,⟨-7,1,0,9⟩,⟨-7,1,1,9⟩,⟨-7,1,2,12⟩,⟨-7,1,3,10⟩,⟨-7,1,4,11⟩,⟨-7,1,5,11⟩,⟨-6,1,0,8⟩,⟨-6,1,1,8⟩,⟨-6,1,2,11⟩,⟨-6,1,3,9⟩,⟨-6,1,4,10⟩,⟨-6,1,5,10⟩,⟨-5,1,0,7⟩,⟨-5,1,1,7⟩,⟨-5,1,2,10⟩,⟨-5,1,3,8⟩,⟨-5,1,4,9⟩,⟨-5,1,5,9⟩,⟨-4,1,0,6⟩,⟨-4,1,1,6⟩,⟨-4,1,2,9⟩,⟨-4,1,3,7⟩,⟨-4,1,4,8⟩,⟨-4,1,5,8⟩,⟨-3,1,0,5⟩,⟨-3,1,1,5⟩,⟨-3,1,2,8⟩,⟨-3,1,3,6⟩,⟨-3,1,4,7⟩,⟨-3,1,5,7⟩]⟩,
⟨2,-6,0,-1,-1,[(-1,1,1),(0,-6,1)],-1,1,1,6,0,-6,1,6,71289253566803699339758106721143389840076666348433814242444233088082564558626301749540649062518134564490040490934355581842616928775359905414030753694092718187042031560347475094613217693001241143889497979793129072157345108479507879069028140688623988607058912958219923523944868264934531861980046063529033268227096787372630713108117383467853163462772973414849340454470469235799092586452038620702335722059512730685077091634277325003795684417679204119398770458907719711223749385747473575872510152253243174326394258156512913347999245837174224383080704119020592669495328024894819100487100986428287921264417702473179135585158470293734624306203804062202950416014228525821998806063095898868278418326967379009210667155805261014906895896032710087937693765199649480408821537182354736261067844249381150782407162578513340372296572071821622096161896661475225399625688734190574299619765735933040619902951290562035503460850144378862320349088884762116497497037366601980722747420517778073347436424276818120860616657868428930883203332687672425109844594231300954944339214668593040653020353874172711744260316896095468716083839782574444461780504062448008489809819873712685871009595046223702965386145720270689674003130158055776172070892806753052907090810448888808218780312535145271084698718459749233896269249415924567211019410615629081786180634077918946868402313575138157644302409358270102120785128736270960708456939941917069231951170349888428784310072565302281658279209200551484309855577435365649187628864570027145104147610326821781377560771920367002567670896079203959160237861740857075423772802287553392782846484958836547844072871979083644225082996906076492821469651771985195176092222125454420817790261779509834540427481868447352422562929194503088294985386337391951417394981642219465625626821498357421620255889171053609489278509772754165508534133424559358970634928221539277392733138265396788599825455557407595668080002714441921694553634067473024508602979070587426531640560977231688676350216300369593853984368762240864675732414064188532478597104287532372739779839633135658116971890723125332881235140407356639468847222145094895216567901769575908709918493844915071843623060628316884212829974793923309423867101423112513355586911203721987204061853435827613576150927398045951452779470470847612257802399333298314681854408238947850935775184480600338984215294765954027876578843613053006654281302706293343549083749873716138456295051438092718283887209998163093334068828797688995275000690681904724668598282276229538615485681455250034652578535566442533277510239783877395029270997247624863560102816866756247924439554165641158749122441708,43993211214587858219285727824227988841942082086656593099509847864071124169319745405712484356950925399682898290363918851634427482458568890623175610967729155034625678524875140941993331442869887743203000084815878180982709221551343716801327214241826108415312592518717807489376360561417167075426630023755131375018366948655824518144216606201599615950619188209203869487303491527492461834228432356650806894118854368814274405958548255048857893388269461115229557933851040408061829081443312094357259700326458019199816801882698879089925122799355355196965028953688965606509052,[⟨-7,-1,0,15⟩,⟨-7,-1,1,13⟩,⟨-7,-1,2,11⟩,⟨-7,-1,3,12⟩,⟨-7,-1,4,12⟩,⟨-7,-1,5,11⟩,⟨-6,-1,0,14⟩,⟨-6,-1,1,12⟩,⟨-6,-1,2,10⟩,⟨-6,-1,3,11⟩,⟨-6,-1,4,11⟩,⟨-6,-1,5,10⟩,⟨-5,-1,0,13⟩,⟨-5,-1,1,11⟩,⟨-5,-1,2,9⟩,⟨-5,-1,3,10⟩,⟨-5,-1,4,10⟩,⟨-5,-1,5,9⟩,⟨-4,-1,0,12⟩,⟨-4,-1,1,10⟩,⟨-4,-1,2,8⟩,⟨-4,-1,3,9⟩,⟨-4,-1,4,9⟩,⟨-4,-1,5,8⟩,⟨-3,-1,0,11⟩,⟨-3,-1,1,9⟩,⟨-3,-1,2,7⟩,⟨-3,-1,3,8⟩,⟨-3,-1,4,8⟩,⟨-3,-1,5,7⟩,⟨-2,-1,0,10⟩,⟨-2,-1,1,8⟩,⟨-2,-1,2,6⟩,⟨-2,-1,3,7⟩,⟨-2,-1,4,7⟩,⟨-2,-1,5,6⟩]⟩]

def cfg : GalCert.Cfg 6 := ⟨adj, (0, 0, 4), 6, regsData, 0, 4⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hc : cfg.check = true := by decide +kernel

theorem hV : cfg.vbound 15 = true := by decide +kernel

theorem hball : ∀ n, ball n = GalCert.ball cfg.adj cfg.x0 n
  | 0 => rfl
  | n + 1 => by rw [ball, GalCert.ball, hball n]; rfl

theorem ha (n : ℕ) (hn : 1 ≤ n) : a n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a, hball, hball]
  exact GalCert.Cfg.card_step hc k

theorem hrec : ∀ k, (([(1, 5), (-3, 4), (4, 3), (-3, 2), (1, 1)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide) (by decide +kernel)

theorem hgfw : ∀ n < 15 + 2 * cfg.L, ((GalCert.csOf [1, -3, 4, -3, 1]).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 := by
  decide +kernel

theorem hsmall : ∀ n < 5, GalCert.conv a [1, -3, 4, -3, 1] n = ([1, 3, -3, 3, 1] : List ℤ).getD n 0 := by
  have e : a = fun n => if n = 0 then 1 else (cfg.A n : ℤ) := by
    funext n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rfl
    · rw [if_neg (by omega)]; exact ha n h
  rw [e]
  decide +kernel

end P315405

open PowerSeries OMA.S_oeis_a315405 in
theorem OMA.solution : type_of% @OMA.S_oeis_a315405.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
    have h := P315405.hrec k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    rw [show k + 5 - 1 = k + 4 by omega,
      show k + 5 - 2 = k + 3 by omega,
      show k + 5 - 3 = k + 2 by omega,
      show k + 5 - 4 = k + 1 by omega,
      P315405.ha (k + 5) (by omega),
      P315405.ha (k + 4) (by omega),
      P315405.ha (k + 3) (by omega),
      P315405.ha (k + 2) (by omega),
      P315405.ha (k + 1) (by omega)]
    linarith
  · have hD : ((X - 1)^2*(X^2 - X + 1) : PowerSeries ℤ) = GalCert.polyOf [1, -3, 4, -3, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : (X^4 + 3*X^3 - 3*X^2 + 3*X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 3, -3, 3, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from P315405.hc P315405.hV a P315405.ha _ _ 5 (by decide) (by decide) P315405.hgfw P315405.hsmall
