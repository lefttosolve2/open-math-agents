import OMAStatements.S_oeis_a310369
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
  let pk := Nat.land (Nat.shiftRight R.predN (Nat.mul 14
    (Nat.add (Nat.mul b (ncases R.kind)) c))) 16383
  let r2 := Nat.land pk 15
  let b2 := Nat.land (Nat.shiftRight pk 4) 127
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

end Cfg
end GalCert


namespace P310369
open OMA.S_oeis_a310369

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 9) := [
⟨0,0,0,0,0,[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)],0,0,0,0,0,0,0,0,3196248845430569920822391570930989852944080967002777034806818157757651781433821629875371306600247458441900751171171937474996949334491453156898822,1338681126352578361508449843939344,[⟨0,0,0,5⟩,⟨0,0,1,4⟩,⟨0,0,2,3⟩,⟨0,0,3,3⟩,⟨0,0,4,2⟩,⟨0,0,5,2⟩,⟨0,0,6,1⟩,⟨0,0,7,1⟩,⟨0,0,8,0⟩]⟩,
⟨1,-1,-1,0,0,[(1,-1,0),(-1,1,0),(-1,-1,2)],-1,-1,2,2,0,0,0,0,340033810069520538555463941373045031342077546485258350412255812423992129504847973964831717246554135587680126060264751531819670484086941255584632481070553771228434523606566373887871688056881501527805399812164653349766541116311363460407258190065749124307751930024443362240991685745007017616524,1859278302078910735565413988772386447505846863999553107784119422173434890257,[⟨-1,-1,0,14⟩,⟨-1,-1,1,13⟩,⟨-1,-1,2,12⟩,⟨-1,-1,3,7⟩,⟨-1,-1,4,11⟩,⟨-1,-1,5,8⟩,⟨-1,-1,6,10⟩,⟨-1,-1,7,8⟩,⟨-1,-1,8,9⟩]⟩,
⟨1,1,-1,0,0,[(1,1,0),(-1,-1,0),(1,-1,2)],1,-1,2,2,0,0,0,0,165751265039155497985089539728527276404444602372687391218247240739793409739348538951116557807884125827845167556071704035225409529177518740738223190330879118291872581568057411645910890390818556073907875507266671831375739753237411173359075753365108351917465027047611009489837846794229634087063,1859720047300254898080173352194568815738180589526518277533414193482046933010,[⟨1,-1,0,14⟩,⟨1,-1,1,13⟩,⟨1,-1,2,12⟩,⟨1,-1,3,6⟩,⟨1,-1,4,11⟩,⟨1,-1,5,7⟩,⟨1,-1,6,10⟩,⟨1,-1,7,8⟩,⟨1,-1,8,9⟩]⟩,
⟨1,9,0,0,0,[(0,1,0),(0,-1,0),(1,0,1)],1,0,1,9,0,0,0,0,22948579720055676509783591892726833311725123721400241430257789262968992486252770608882069750166622129332302599785987342378003220403327365890141390549659733824393635717583418533676968899154273447831530798817960770204717463487772951034945106779489000813922598864535144868593390634288005066715019454122077908353205738935073011480786670903132913305911829278497443636079013930446632615903024057749082998520849669056221982438596385563766242459308211783696785537264162147705469113161531378013063973527362180080530920168000030741561732288964858756168668552044589564541432371647346068916725231772753726564059751588954333560093894900835119668926700890138965182805956204090877625777858452094251511559556436663102492583963146761365060103534105037566221759554277838767395268156535079996552281472086970751695872542753334503837336040453010351557469094816226639718377555093504004674821046519394481894374557456200591901179175937452291839513923736086356879685286980813730898310808252178594569083603042399459876473383932902419241706523667269767010833754427990129443802591896323047498323260073613599865389629044381516655061688242499945245745287777978524788832363273703118154004918942108368388573246674608644504718681642227775367559434247313058711621213548072577294044398114198475759199525012179549687151635704363391734756073273529092926941048413943676940885130771244000892811189855522875108764613527196548729058689061584574760804616957925171670576031933279805382308152117383165635465795842939329849659945485604868035417625049596862381826329690414194671935879963539673049750723342747712567634234366926046513792628390268375775708373771538477464333001414039817828725309187067686891424726455030071012377817179597496161363112967206829055225169200467270113846731221404252838592982453530586372576916785141594647523031236751549552334244857197194099085042733355181262594237735680785322706209692179763494426858516929467352456650572657699666606852455259437950136227559868684902123891888917196422952144600207144848231285939400802748540998255248500601992013889135141754600478478948364979390251758113106967467319737766029189405864113117886093811474592418748960132331897500665321817078621844139973444791249785363475620779815804141826768747225999250115701429523910594519163819708014797709793610405743172821785586727099108835252409995157353082276230719146425925745973337255669015704727758423849450103664753429308461721941103801483579465921559083092077794604025495542063209256528749130476978798378340458056535834512310950120657679804471811895555457945400750668755704487605880873850369500598192577224108724257553027834250315868503143454590813344191531580527823147559318355335332741105915236700236549684058321590272,24207338607787912487227622054411099386107075168515382814681873053852859005423816929392674305871199482449019397115597134821554574135872395879149204993475392349308423097417715162904055119875485330641022548027913302585960514692101015196864539490152651063656125274230122235837216653820517784031102119137227218136611287057127828206059169836423285962102299565010416464105624239543109000022386250200569060984025988421385952421931851421999562996221607842686218779367819590057248441023953271599254541952399829412193100491004533265716798149070000392965500729732801167380438780288631909419416648678849586183322740316746775348659048595315060009355718024128547675780507824758876547697637897324563,[⟨1,0,0,5⟩,⟨1,0,1,4⟩,⟨1,0,2,3⟩,⟨1,0,3,3⟩,⟨1,0,4,2⟩,⟨1,0,5,2⟩,⟨1,0,6,2⟩,⟨1,0,7,2⟩,⟨1,0,8,1⟩,⟨2,0,0,6⟩,⟨2,0,1,5⟩,⟨2,0,2,4⟩,⟨2,0,3,4⟩,⟨2,0,4,3⟩,⟨2,0,5,3⟩,⟨2,0,6,3⟩,⟨2,0,7,3⟩,⟨2,0,8,2⟩,⟨3,0,0,7⟩,⟨3,0,1,6⟩,⟨3,0,2,5⟩,⟨3,0,3,5⟩,⟨3,0,4,4⟩,⟨3,0,5,4⟩,⟨3,0,6,4⟩,⟨3,0,7,4⟩,⟨3,0,8,3⟩,⟨4,0,0,8⟩,⟨4,0,1,7⟩,⟨4,0,2,6⟩,⟨4,0,3,6⟩,⟨4,0,4,5⟩,⟨4,0,5,5⟩,⟨4,0,6,5⟩,⟨4,0,7,5⟩,⟨4,0,8,4⟩,⟨5,0,0,9⟩,⟨5,0,1,8⟩,⟨5,0,2,7⟩,⟨5,0,3,7⟩,⟨5,0,4,6⟩,⟨5,0,5,6⟩,⟨5,0,6,6⟩,⟨5,0,7,6⟩,⟨5,0,8,5⟩,⟨6,0,0,10⟩,⟨6,0,1,9⟩,⟨6,0,2,8⟩,⟨6,0,3,8⟩,⟨6,0,4,7⟩,⟨6,0,5,7⟩,⟨6,0,6,7⟩,⟨6,0,7,7⟩,⟨6,0,8,6⟩,⟨7,0,0,11⟩,⟨7,0,1,10⟩,⟨7,0,2,9⟩,⟨7,0,3,9⟩,⟨7,0,4,8⟩,⟨7,0,5,8⟩,⟨7,0,6,8⟩,⟨7,0,7,8⟩,⟨7,0,8,7⟩,⟨8,0,0,12⟩,⟨8,0,1,11⟩,⟨8,0,2,10⟩,⟨8,0,3,10⟩,⟨8,0,4,9⟩,⟨8,0,5,9⟩,⟨8,0,6,9⟩,⟨8,0,7,9⟩,⟨8,0,8,8⟩,⟨9,0,0,13⟩,⟨9,0,1,12⟩,⟨9,0,2,11⟩,⟨9,0,3,11⟩,⟨9,0,4,10⟩,⟨9,0,5,10⟩,⟨9,0,6,10⟩,⟨9,0,7,10⟩,⟨9,0,8,9⟩]⟩,
⟨1,1,1,0,0,[(-1,1,0),(1,-1,0),(1,1,2)],1,1,2,2,0,0,0,0,166970024678493633378762593273348274277368359493695247367081820351433018031694324001483460109670173340387173528684946509806252736453138065954078623115035157982678072307631487135633825490899869907751710577293336070031288119036350589778716790260125395208657489983856477523691873860183216115722,1853535701846358465631485613152434727742690132874376783891679090212250472499,[⟨1,1,0,4⟩,⟨1,1,1,5⟩,⟨1,1,2,6⟩,⟨1,1,3,12⟩,⟨1,1,4,7⟩,⟨1,1,5,11⟩,⟨1,1,6,8⟩,⟨1,1,7,10⟩,⟨1,1,8,9⟩]⟩,
⟨1,-1,1,0,0,[(-1,-1,0),(1,1,0),(-1,1,2)],-1,1,2,2,0,0,0,0,168188784027256896594942640071804097614707862767093638457806822646938363005874955574512693304975984724293828871579542478733292480565965151361922612511293709083020069262623034613530059751125876630288750296951672262828944034098494566261165129319385699299255678257618880107964394942686579416203,1853977440574145308782312811527389499349546297446648103256106075076776874038,[⟨-1,1,0,5⟩,⟨-1,1,1,6⟩,⟨-1,1,2,7⟩,⟨-1,1,3,12⟩,⟨-1,1,4,8⟩,⟨-1,1,5,11⟩,⟨-1,1,6,8⟩,⟨-1,1,7,10⟩,⟨-1,1,8,9⟩]⟩,
⟨1,-9,0,0,0,[(0,-1,0),(0,1,0),(-1,0,1)],-1,0,1,9,0,0,0,0,200055149290082589080767278444237144034697603735108842995182635243098064319445760910321389568800527071862725424938150037015990337783980560877451358654924457119677278476535053905398227826058637705012297095954160832575904844418003073996551726071165056743991840146079670671196628556068322684133147097470490421747115735274875138005084480134541530544069115553925247146994000080000794833879282473883365532617534558546864399838459539212630887285798476730453802233745644112049249465799754900681314942592127304864709674814501317848367337211278898369134672521343432143707167690477839551582359116935766542004699688675633255708529734330687134254841100014197510088138591967034612373831615320383354164678210238282789299062895755964940797358660515473146230622867067818062526477335115694383075356129136636676069005080484100205822705563044886933721660732788576863918361025212311858834030386409321424175343302997206195861750991005107999357943168289824216871880489306458806246364800152519397718388040456841747186721136408443708474392875662399827498022380067927800271628884347619980692806384656999889643181491863876255370659956694840707553523850576531341727106001176030598854479456365707307615943197986791184076226475729878561922193679768860740797722976580191901101544791020094082005253939034776563108913934273857141752031466219123514672110974737903226501629890793403892034423484910117764413821425475455415013721493075059403910532422394754576173030408377742014702224512070798382838898258073934180475723073594911197172731655980444111006205405271276245677548334744103511571627661898394838799928317023621271386596239371654489262470315624867811078864573071574788369969333999945703623592276944127844925113435094442747068199948790783385226891311704544906869357983729564463617541067997714149033095711150083725456407320880591957431746491927552527912285355375116641506519249880600838436843987125178748077223756366466664268888193871196469864031511831734282727481965343088339749484406417264540696768934364417178290884369092382720089653364140742858324918174953664589313158100324768784158928952228107118827089037301160994669449956412984702798348587659050257434572013919576310839251783244332122286071105849799152948328708582516453125849713809104978996032282946541538441004668152962858295185178739517567985794974566166151070187311270713737201564146388033745567925205557072959301802156275321457603719529645798362232172943462780654089955945173714760115262649564386177571483455758216739859657611668870768393157448187261278702154387195854399724144482085999305886330332980846520384934968003912335648586171074873013126659124537179288953270568419897821359390472072188434377981167095681012352671396620038988327039578262,3795795831899069122975716175960737601898753661982748083838646650992575459291633667500241219967887632975131552868319868791169567163482660465764151498488558076492740053785566053658659538120175241104815779642189975902515288362400577581296386977127236564228434440764265173289914963504102570094149132968866489937943938050995111806977538893765470912091206841458339583103999212564416415310878775900028511844193661815869997569399126091303960303277479498597567444418453974611546158487853141674202452277639629171412986205585886536277315975200755390466546993615899625930141617149452387240096119893191136722179494401862026526914898897673254612950564061029481815370107323046251563764217601689622,[⟨-1,0,0,6⟩,⟨-1,0,1,5⟩,⟨-1,0,2,4⟩,⟨-1,0,3,4⟩,⟨-1,0,4,3⟩,⟨-1,0,5,3⟩,⟨-1,0,6,2⟩,⟨-1,0,7,2⟩,⟨-1,0,8,1⟩,⟨-2,0,0,7⟩,⟨-2,0,1,6⟩,⟨-2,0,2,5⟩,⟨-2,0,3,5⟩,⟨-2,0,4,4⟩,⟨-2,0,5,4⟩,⟨-2,0,6,3⟩,⟨-2,0,7,3⟩,⟨-2,0,8,2⟩,⟨-3,0,0,8⟩,⟨-3,0,1,7⟩,⟨-3,0,2,6⟩,⟨-3,0,3,6⟩,⟨-3,0,4,5⟩,⟨-3,0,5,5⟩,⟨-3,0,6,4⟩,⟨-3,0,7,4⟩,⟨-3,0,8,3⟩,⟨-4,0,0,9⟩,⟨-4,0,1,8⟩,⟨-4,0,2,7⟩,⟨-4,0,3,7⟩,⟨-4,0,4,6⟩,⟨-4,0,5,6⟩,⟨-4,0,6,5⟩,⟨-4,0,7,5⟩,⟨-4,0,8,4⟩,⟨-5,0,0,10⟩,⟨-5,0,1,9⟩,⟨-5,0,2,8⟩,⟨-5,0,3,8⟩,⟨-5,0,4,7⟩,⟨-5,0,5,7⟩,⟨-5,0,6,6⟩,⟨-5,0,7,6⟩,⟨-5,0,8,5⟩,⟨-6,0,0,11⟩,⟨-6,0,1,10⟩,⟨-6,0,2,9⟩,⟨-6,0,3,9⟩,⟨-6,0,4,8⟩,⟨-6,0,5,8⟩,⟨-6,0,6,7⟩,⟨-6,0,7,7⟩,⟨-6,0,8,6⟩,⟨-7,0,0,12⟩,⟨-7,0,1,11⟩,⟨-7,0,2,10⟩,⟨-7,0,3,10⟩,⟨-7,0,4,9⟩,⟨-7,0,5,9⟩,⟨-7,0,6,8⟩,⟨-7,0,7,8⟩,⟨-7,0,8,7⟩,⟨-8,0,0,13⟩,⟨-8,0,1,12⟩,⟨-8,0,2,11⟩,⟨-8,0,3,11⟩,⟨-8,0,4,10⟩,⟨-8,0,5,10⟩,⟨-8,0,6,9⟩,⟨-8,0,7,9⟩,⟨-8,0,8,8⟩,⟨-9,0,0,14⟩,⟨-9,0,1,13⟩,⟨-9,0,2,12⟩,⟨-9,0,3,12⟩,⟨-9,0,4,11⟩,⟨-9,0,5,11⟩,⟨-9,0,6,10⟩,⟨-9,0,7,10⟩,⟨-9,0,8,9⟩]⟩,
⟨2,-1,-1,1,-1,[(-1,-1,1),(1,-1,1)],-1,-1,1,2,1,-1,1,2,44943935205869052268041864183704389428309790497799221291845800083374418311492614614745418259644647463584946347235189738557805607037550798657863729187363021903808306362834727140931022716307841719787219356277056498960052445000484771665751105778326946179101928382350469728540103693406681590423773928430740711308951636650921523733393982176847678050974873082222567140406067442260869862586108004077125398953016636327164572584169693978602138757244703613347082458951217067455279155871055145176424404752798448096285150096122599549472065592768722140823133425373313731724693054389642482994226698827981577600522843248577406088094762229571559406895797353324694983944419926419314128911108709752817453806693290152549172276909881622641591397340246351786540927981689070383135055210870514781182935774491332314486283324217729963968128050628468708611230185389814253723953324127100318409325818897208402342458461734348425795557632830088661575195120542399300254234779744510447801735283305736903093763021816448763494117838625363811132507387327679929209595383179275918672204732780475154666698608426816361251773583511948530431949721722788079040684185602071814039570598386238839011971341676040561226987671,729842361468341852035687047502747556819493561457529626696160242017636867249104900559031818151429364524769989802423418563477581090634012650168272542661940394351518290422001301003681483880430547473400521020113726093886317927256804656541989558001602544935363775372382675740179245908236451003105658595035159,[⟨0,-2,0,23⟩,⟨0,-2,1,22⟩,⟨0,-2,2,21⟩,⟨0,-2,3,15⟩,⟨0,-2,4,20⟩,⟨0,-2,5,16⟩,⟨0,-2,6,19⟩,⟨0,-2,7,17⟩,⟨0,-2,8,18⟩,⟨0,-1,0,14⟩,⟨0,-1,1,13⟩,⟨0,-1,2,12⟩,⟨0,-1,3,6⟩,⟨0,-1,4,11⟩,⟨0,-1,5,7⟩,⟨0,-1,6,10⟩,⟨0,-1,7,8⟩,⟨0,-1,8,9⟩]⟩,
⟨2,1,-1,9,0,[(0,-9,1),(1,1,1)],0,-9,1,9,1,1,1,9,8543267180891992488512219720448740505770456609089204645652471434385289031274822620405296736410388774262629623786983704433742371961192185674573159871120648612564588297631525192598238548229930845632445073375333646022878082620178282624298169729984502734335749700651921858124728431269420551125617220429953243992127635368727405537042553106374938115758586704969614686816787588377072079025322149503696073360521911955458482602968204703212124458419780079216606648512448703706625762199214550900341898459987696689220265887592112641728459607275612870141951984928895387584319587952424335249706152914294793232560096702010857980952317431420400069383088252286156705770318128872344703631586834459790063055817190065513569142397203319827966501090376875864940429263796364412940316004378630027038381705283197939869614791385296020050791944408521620506342315191039716551599112555604660328344607430916176824409687548308628822568127132522756553763483176025600316787942555127989876255569456912735085610034027958357998969605591398648733270254513474614631699364831914694430305719612556015622091321913228304648826178312778985772136292419537048942810460920053393352430632393659607046630350021215180014594031801848855720877448556422165324306987946719099317326081910700326701590062188962817916353223635561086157735699138754095431302372847317028883012430898978539905657245125962536500616622457157970406127973341666916904127129454116043029056131243787762797540526499978064082444359061124309709764265326310015636186535235895100380703039089271041543123461027762551321718455815073954104893957188041410143962961870090356301659571337466324611133892370365089973388417145277286898791717005758196543567854256714511431087006569287045383051384789353378518322583015187369891842756046065774090127867048482306551086243135926452128552158198678375552705179669956585574671846312748803802495659147373344969295838361009543409637701982247049194440520166055104701369235002844094716261349998106668252420134285653853595655662959476124505608830757186295719984645885541957337319107501665254873712970395235788419541115633554266404650944656279748540759354223893895978583098938526732785925173326280136878099767531443615148892860679231556466182579470601509175101190958668228429249458321329746762167203508181277547558492894421211436303267609525397510488114419385723674922552650104398568160173976294751677511372801588937997493617331531428169390986525900396343615999368380941981763630874581339429394446218882456062372599167699170702477343542520423203223241333406938153846870438923957164040333787667067652192877288753230252612273736594555543206403847400001887392128919344161512789627260042301932838748352815579475832890161273095551502212782819988970012421833033483276831876340720599397492586775139408771837044549698211628599168526291529926936600370636111229135311595858334481330039766453942902245406811541837839120015133064122622041107267879204206669570264570012766757146298563794109244534787391444821148357238757961214715554973506365111740383880219024240776973231838366073656830479831276042247720905197358169180361406090823054185956232269097983463784295924497147198061362250055208693965878763077813189540410353483890223230372847521873955598235824683385111763326955808312179645335111258189407261540238147101815284836844945825355226856623973643483348444565392351149133754364429746802813351248910073073314379976307219986287154773653874011540244797033336589566427177100250007285881425553177151020327612075934488038667676972757674312172577371851255307048218287161668339248327879821965814255358963896568394007450936328268744247935479324786937299695601168414961103388127932351007871125002267254256829722662033955907948585529043275045292693660319620586894653239513304605168570011332357878578712074713740553474615019874482689198226374167382581580124580779758613528897402398653517238121739925608229559394086014717297815207153085298830169159460054771130565707112810166781442048570632251827975511621067556455491346211363382840485274455787435204680944532182693719376051895877094705951911712192545010255022398079196722148700962405026074341065302951215039981446251235810579327186077899300571278722443485011920064399874925446380878606804798805072276275587035501774782879663564505697303401605269981080614899691847290959503569217302665083001167761975707686518418761198808095756801033395227170378703486044114406936106418876320043860232329587941878386906879428501387758323361026123487743264091414169799492437566129390278046888010690034452043788601118963431647945465113132820334280182767316524031281719548730400040509839452423620733142976046005868729171237329078533312197666245512830111075136505488000096562767096994286000309961496934870620432168238911899931548313841989058449251471395414184006244386282284706013158372870621482905276589725173777587086014765194049183375269683475875735432145202470563028461475310661977935463359876291150631241351620028251396770073540453223830774070634689664425482413133455743968291789220048333545336188286602075691685964401705026440742068627080979134367830890499893506645011582968223639812321804114875363957710045266642860346413032941245832022179539209687288230174084923462987609741806885582800562725449618222900495050056479541859918287357690539934677580935073640950347757349074465203785057539280009024530601097315113320663531572906229912765644809541537598333695025027548880319172439736527306938319376386,1319092540888325249003924773699731931239145338458606380109315262892767388023975412970670135425040994789146957557838443727312672054609131357123209565662658081348580104899348140804101081968667481402612589180025964824413337726949230777854072829421125935276321745859582176352267407067755628180541058918465669708566160304640562127017571842130958450978461410334277701867180140483107089653546475188505630647411295934561302925596234810558050902659944903282151831254533202843973911465476563349088782155705555554138884790730295555572920395624324013505148255598577256965612112146013010127439022031210832094754676277491369538534824083246810804060726030828486983820160893068494539629565683717479339865868644324464404786192593853867331344141828607477299126083047287832515597061104936619740748321986715100372714844082042415584551891205045531569062916109306431340859499144616941559526970710745676850650960681872422251498773777825949696164084879143450218951106210603853625767894752321877780897209014895060111700836200302056756598713284531370254142977134863380591371683409832333017762658386090520765307742365224400086645874790875455823582039107265615202532531515158954279272386362471572240680589574731207314354757214989094100888469382709292873583706164857696233054461827876926071936306144664258460158362288555284135564170968970173750229570343217785378821472156944585389643749342447640,[⟨2,-1,0,14⟩,⟨2,-1,1,13⟩,⟨2,-1,2,12⟩,⟨2,-1,3,7⟩,⟨2,-1,4,11⟩,⟨2,-1,5,8⟩,⟨2,-1,6,11⟩,⟨2,-1,7,9⟩,⟨2,-1,8,10⟩,⟨3,-1,0,15⟩,⟨3,-1,1,14⟩,⟨3,-1,2,13⟩,⟨3,-1,3,8⟩,⟨3,-1,4,12⟩,⟨3,-1,5,9⟩,⟨3,-1,6,12⟩,⟨3,-1,7,10⟩,⟨3,-1,8,11⟩,⟨4,-1,0,16⟩,⟨4,-1,1,15⟩,⟨4,-1,2,14⟩,⟨4,-1,3,9⟩,⟨4,-1,4,13⟩,⟨4,-1,5,10⟩,⟨4,-1,6,13⟩,⟨4,-1,7,11⟩,⟨4,-1,8,12⟩,⟨5,-1,0,17⟩,⟨5,-1,1,16⟩,⟨5,-1,2,15⟩,⟨5,-1,3,10⟩,⟨5,-1,4,14⟩,⟨5,-1,5,11⟩,⟨5,-1,6,14⟩,⟨5,-1,7,12⟩,⟨5,-1,8,13⟩,⟨6,-1,0,18⟩,⟨6,-1,1,17⟩,⟨6,-1,2,16⟩,⟨6,-1,3,11⟩,⟨6,-1,4,15⟩,⟨6,-1,5,12⟩,⟨6,-1,6,15⟩,⟨6,-1,7,13⟩,⟨6,-1,8,14⟩,⟨7,-1,0,19⟩,⟨7,-1,1,18⟩,⟨7,-1,2,17⟩,⟨7,-1,3,12⟩,⟨7,-1,4,16⟩,⟨7,-1,5,13⟩,⟨7,-1,6,16⟩,⟨7,-1,7,14⟩,⟨7,-1,8,15⟩,⟨8,-1,0,20⟩,⟨8,-1,1,19⟩,⟨8,-1,2,18⟩,⟨8,-1,3,13⟩,⟨8,-1,4,17⟩,⟨8,-1,5,14⟩,⟨8,-1,6,17⟩,⟨8,-1,7,15⟩,⟨8,-1,8,16⟩,⟨9,-1,0,21⟩,⟨9,-1,1,20⟩,⟨9,-1,2,19⟩,⟨9,-1,3,14⟩,⟨9,-1,4,18⟩,⟨9,-1,5,15⟩,⟨9,-1,6,18⟩,⟨9,-1,7,16⟩,⟨9,-1,8,17⟩,⟨10,-1,0,22⟩,⟨10,-1,1,21⟩,⟨10,-1,2,20⟩,⟨10,-1,3,15⟩,⟨10,-1,4,19⟩,⟨10,-1,5,16⟩,⟨10,-1,6,19⟩,⟨10,-1,7,17⟩,⟨10,-1,8,18⟩]⟩,
⟨2,9,0,1,1,[(1,-1,1),(0,9,1)],1,-1,1,9,0,9,1,9,8606085321927933194851149525054597524080140237046480448546435867978430067258092507833020778451188219730799404104333092881289111002142928740180848281845530364296783572131130667476823958582381718339655110762494873479273149304522572706366791132841620233978684846870627683613916833883421166830264830014320658414722260855194561128534022749498483875662070189241487050490659123185051079122414428398848938783083323318655057779080760883364983924018551452673157953461684336046468073625964711250275218285743038862002173145730387161792441977686460165411461209627365736308231640264461299618703136400594876286415774480384268785467646366372088844916956066289657153535398293726112005051914362347102673016676251474870049390631720475842559540869658059472033576350518955902714989269036813714425558198623584946873592737087754158677404693018347782300860150812023833791505392070528910118898618203703771896577646622775261134676867492608856590117117178593502681805420269594300443489964532298015619363532432781984946985380620900580073864263103791084944150493559648858075222607189946980712975016331469186554044522260195271614645654200629245110416525534695138614570622342449875203047193828201304058613748643616617975511970533592472455973618466593930874014610635828684186080932937397299578984826131773392119715120829451876834183566042521511731980787877250797309610582424174379674808256496139620487218431360431453099265117327546263124917167106408008527132922332054671313768389739301024066973468702578435043343029752730540170941767884022640043489017083964399711211157731788905755533720310323912476096601219976302879625569290150263237343278423365810568467941767344537397983272549501364645279105899457104195694555855807078344014182047959250596230960883012738830802114839442726561684604963780898166835534184325714828346248781110386718293178982294010981195108971731134723934029104110658017525664776710709054441843827602289597131241152194351047644799262235193718239457903684040339614913208347830321835167259704052336711341175394317815261536873425104990577554616704441414505365201574657355461992729953072910738080940565245150010765956970102726728779638117918632153115593888516821736009060871773915747563311825224501082713183990302532869833456953567383552059782393910213807679951142599618006930267463859094852369511132758765329001033649111458531902946511121957390211660420959047963831360523724536859413912111653961041363402439073606040073895742761978133965195427798023721114090168472304894327443052752439546447420159968428802813724765574922255352351752392681378138003269052131596703437575260773433975805241997842604639892673964363328734433528974688390069209099816217014345417654664472146331612462231335032019077542188639766521287370297418619908815323417024378925108850494677883425135511952397377263413035565394965018285652491244762640025953092515020327165614116055974976586121535573322745720678229182009628727089370414855016920072896094118600754566790394238339088496707856301769436568290048274726053226301142613496267852559257319795293114789990466487378067081765271100641550904306380457502700412187120289924043114976347016395634100515707647973374354124494347320541519988617797967619195592861102026432784447334154461143082930197580372721515542666377780793317701713316746124380499724687270330308636604194161328781626083634221576723588558506300808849893471833863232121767581146704335443925832865299108382505109880823940397322538829261181794842847373512105061319380845651635323605110374830427104815492607212658764975286938063854862034085190690464611221177669808643115487803310244322862574723651953660366073190300244751893558225951236770851124323736099916161675701006336243530237315919143367191173801917921801365811065611281209538176216083355861432340764744400143487732517232019833239404733077593291497742230477873392599839602698918236043431666496606734836753536660481895932872869357768389184837044763348276797461907734888252658832889874284196986296189886567018952520758895764379605919909308195259783087133166608661907547291813153709570805025057308789691024517041810909232782176767343946343909465914872949870048348555251594164174009312613549936131315599539170654657586628513358862910932378302162328242023541257904480570271546999549734759230027453752663447089999531738717167226700549286121393574595838574021935955121040784593933380583041858421514655214456453374547405450213063666100966669429476672270412388571535780790008649839135023435393339359711484207362372617063384805803275036091194945675263327787301311579919164837668078065546837705895355494392019823878358957470303266976706593700303747796107165000458743687739118580258101103194685627957666750470591876197676638841939089895250797032024507105895941096888244276467282029376691338706440892777807976120795330137691736436723417012007689371914449928593388441824407335734499725494643160609460132846421470525321326759758522379391603367816690327731252671496650492897021473915273472778950169840889716922652893866498028503490294808015280457870615355055558245474987376128370401874315188798125446627273693536208991845203784472161537989410598829068600076014855202272299728063168331142677800098001825995497175106829528884661220671139900269299454770525742949353852200514385568952290513513380712889464528666443667677372527636168301965567371284265162309198454153240125999543244218678399939901985208357568399972037729903189313959117237277058452240826910724,1319273536022914755760771634655170074087404736891961142123603650189197146095959152396353644906847280920836662414041358161396528496108363796450196421788565376724967123115306434320479562476521868594280094696911013988844098754803314560443551991574910103224664346990967870701672695541473697508004698986384859964007298314374959462393989993286322873261736595470993003570904470773460407164026272166838169569326159881861986065899583488449453874410068488171371237648957674931128646213849983994016022469462021333951866375371897226020937532893023633971141074141674738113810129445817863074298918537088724878222934939220188489672719244965342716390429275860875720511050015367918067284665252824553283252999234086155977053816489789975162358603741343417636225360005377116677396145656970302717548523301947638564402945125372697197671065224011531068196034787785338281577661579408397326712837519968570300512520631488264148468364616385321513751373454128653882513523275202628283410674786511861377301078266190387478145559634289855608216182292318019514451602895273838267856445507688117196442934963521296445473779571476334469083955533768103891479292022487874299776501514672839797828266734087323865050445188916396015039026869674947868549963817870573933925069330591139635410049718929722619548539511206429942982951371378244370978659311377607661076131703317786248644097675039968250157372262209540,[⟨2,1,0,5⟩,⟨2,1,1,6⟩,⟨2,1,2,7⟩,⟨2,1,3,12⟩,⟨2,1,4,8⟩,⟨2,1,5,11⟩,⟨2,1,6,9⟩,⟨2,1,7,11⟩,⟨2,1,8,10⟩,⟨3,1,0,6⟩,⟨3,1,1,7⟩,⟨3,1,2,8⟩,⟨3,1,3,13⟩,⟨3,1,4,9⟩,⟨3,1,5,12⟩,⟨3,1,6,10⟩,⟨3,1,7,12⟩,⟨3,1,8,11⟩,⟨4,1,0,7⟩,⟨4,1,1,8⟩,⟨4,1,2,9⟩,⟨4,1,3,14⟩,⟨4,1,4,10⟩,⟨4,1,5,13⟩,⟨4,1,6,11⟩,⟨4,1,7,13⟩,⟨4,1,8,12⟩,⟨5,1,0,8⟩,⟨5,1,1,9⟩,⟨5,1,2,10⟩,⟨5,1,3,15⟩,⟨5,1,4,11⟩,⟨5,1,5,14⟩,⟨5,1,6,12⟩,⟨5,1,7,14⟩,⟨5,1,8,13⟩,⟨6,1,0,9⟩,⟨6,1,1,10⟩,⟨6,1,2,11⟩,⟨6,1,3,16⟩,⟨6,1,4,12⟩,⟨6,1,5,15⟩,⟨6,1,6,13⟩,⟨6,1,7,15⟩,⟨6,1,8,14⟩,⟨7,1,0,10⟩,⟨7,1,1,11⟩,⟨7,1,2,12⟩,⟨7,1,3,17⟩,⟨7,1,4,13⟩,⟨7,1,5,16⟩,⟨7,1,6,14⟩,⟨7,1,7,16⟩,⟨7,1,8,15⟩,⟨8,1,0,11⟩,⟨8,1,1,12⟩,⟨8,1,2,13⟩,⟨8,1,3,18⟩,⟨8,1,4,14⟩,⟨8,1,5,17⟩,⟨8,1,6,15⟩,⟨8,1,7,17⟩,⟨8,1,8,16⟩,⟨9,1,0,12⟩,⟨9,1,1,13⟩,⟨9,1,2,14⟩,⟨9,1,3,19⟩,⟨9,1,4,15⟩,⟨9,1,5,18⟩,⟨9,1,6,16⟩,⟨9,1,7,18⟩,⟨9,1,8,17⟩,⟨10,1,0,13⟩,⟨10,1,1,14⟩,⟨10,1,2,15⟩,⟨10,1,3,20⟩,⟨10,1,4,16⟩,⟨10,1,5,19⟩,⟨10,1,6,17⟩,⟨10,1,7,19⟩,⟨10,1,8,18⟩]⟩,
⟨2,1,1,-1,1,[(1,1,1),(-1,1,1)],1,1,1,2,-1,1,1,2,45943519781215176754688191994984078571623160562502265765335386619620077719578154722235989002486584258501136998484127362450223761544977500492551557853250069672725525809708854991541599437962482148942830141981535451337441824753533092356795074545063558344781393845569068352633001981466269569308839811857397515387724649243768797603585239060388504856116124672022152183287916186505995241436258540329457453880327755212318387030199521881031734670819369305421368005169618252437879594850571732284891978398519722983634339255117073159512820133686701685277760283627477888605303884866960136120715102161384506572986849596078881277178708762546110361060380155247820425513018643805357146518683091109167276330079254586630015254656625562554884126361133793970107126857129142295283819415516208505541795950671346765754411626538446491421096465782439600994466402137680306192006962177320271869285722616176926342540917317060448460949242582578490790617856374314975834641956283711007527016419360682305409149128452880391502772399000834579694250682077543083040898962015647001933430589360344925840424242452578887863161314331663304839256615889775251814551793698221361193837442325771646293271901018522878579363845,727665726758755143132107289584008220536664699354526288617795229936079580131913302618598965232662989753144425035015692508798458029019758452172031346340907631656160396966827264614266579246100801448595893876170718467900792441981477156050275768952406404384863326728712445871638984082387243864863206626103344,[⟨0,1,0,4⟩,⟨0,1,1,5⟩,⟨0,1,2,6⟩,⟨0,1,3,12⟩,⟨0,1,4,7⟩,⟨0,1,5,11⟩,⟨0,1,6,8⟩,⟨0,1,7,10⟩,⟨0,1,8,9⟩,⟨0,2,0,13⟩,⟨0,2,1,14⟩,⟨0,2,2,15⟩,⟨0,2,3,21⟩,⟨0,2,4,16⟩,⟨0,2,5,20⟩,⟨0,2,6,17⟩,⟨0,2,7,19⟩,⟨0,2,8,18⟩]⟩,
⟨2,-1,1,-9,0,[(0,9,1),(-1,-1,1)],0,9,1,9,-1,-1,1,9,8731721514137764466773195418725584814341633739356193058634676299319570801263445951605565759434353042156162700807126356427059455540338881975788054859871129609826770634340710378189019724964806803362993474218675904753373888885988957972059714125619652715398508039808624518167958329516042203231530818268125214949332654380429157671079280052486178081316925761594226234900898286065953366165836702459669239102197542992635730491839739140906614737917044324199494077829555908918179639491162491724103415218986984695719296312809833265684763898253606150654017899239387168970681602267897982819907198127575275730538619122756821156897990395070249032278937200098878541184803476960379530406161197400656219699913933828583110377664299206520439979171068239559553944415613701613109408852540383405521880167044942984534857720598974321907494769407940433144972564104889468688791681711631113474271360506569812592392913360364632219160135127991689439118501230465281071992971645140484462540262070727661650106817747134864248618669710076591346197719945832645587893631020835563681916231865808138222215385400560985171657797737696900075053989646034210228760972214409948839278748986678994053552431062385264741784023374904753371062390467572316746302701600657700294062452067871156610340752207813429972168066836257303063220272889508172318790640631620463368331118531861713966526075514303234625960281449536770334484516609797266700894689981421726154386885506062013020831402759543627446864839567593091547400104045548071655736762168850049483633816161559975114286994099366891730092302285046273886710146606271770828689328574753018326209729395333174130794604017613619430092409933030094339665845889648385188770350642848181539519670673242837973039526838325081578426137694395214894438465145350458167052891032222932007812924576163898653811202265978484329246962905384175742529954291205122924526866348021344814905419160219692380255344746516875096280824866416522373936356338383734332925175405656657755741265942379227238775887842278121557398923471617984179131729899403470881489517101057365144135613735501186630452118562669343586895059910730637638437971391570398683214723825105544283536291332665495353344451776312100858391384391324446617266657541601104621022002276219766097811766231718061437981076978498868715418805080955806781769796680038778204532730254349236454595190309397559140499787648334395670341023825645081768274260466541865728792975674914716513587205994375602222503975808338968956186584845471916453236347326068250615822348225524038624146163300293505242496047477487544577071751522410388647274888788901666159460133054950106405609216573540651604067726926622042921359987851388763326652632762809358415880823269524261505923726740964840145583969948405192817505364153539247613066286648884275985778388071598780774283950191024950556377457836703793961776640270279124435416417163799635602957349281614225864678777533855532424199430854063730636327673939795813762677168492563670377842327571273993899627925094849687558108594843017780401776929553818496033321561654053358023870187324477992214237421280636807353656287784360244577194744851493906423225960074439083575676936778994535872254534180764086446488293027977336827236648989643389192957176194649162884621598196217770515810465672597050369749158923917046209607970298583748702059858050043316974992445996055044231592966658206948596413863389083728212049469897817631089329973329417340917819165373301684264682063515734759911722158662962063515855451733176963626918278890621073407368970539746332331067665206388281782995568559991814486434658763604831000698883604937139431043771277681854198516001044186354244663068412495070823027931165636362216348285824683305833517355722453715344061595197586946830771055238154252219323399552449783526841238757771082763527107035627744265569689140017867615970245675198103709385173742767864736951069963786402090956334641010290646181774946548145650778690092063339610268522050362134769657037469044553659868561906299923297086778878712048385597857683676739797868205259033752595098550113586259349828847823080057457942548662079140364722437194259599449867313242125161675961318944675646532671938810928084591788789289726071538840222542908977056398700896313450481360358897226219136583884013206350321945339913785798635445469262700153746859563588121896357317377956216150440206449833900718622948494741260377397461753806345940198651243952903267281569144759384376896253919951220261422954429808088940895433852064618617187151723119457943313438594098440302096664037246406437600527648672867460950020137316241045413950043728994284785960681109555762628146547517785940520859060218350263010491280883191366497901696774892844834171277126595333310106189051399425105140583453849442562357412961820694380736439266954260163628405393559608895530636695934393686604582852051992588576384555015011483854525643882561920985927209882871487290308752448859803658736449972187644518250703676445451073401399724967151905081934713759333154797400581772076862911004359899481855771945054056105157174048678238873670210342913880515314722780194656191316858792324823074235148543500260791102246018188505036263758596011859157097424672364320844971048942843145899951494818749979036912702818147953292706090508475034441629361442323241050165536972884136077103653648865701043683087544177909839969296839702731135102366805550293467391791463843000998746370829537934093773992567173743803292374811728886914187,969228945726808682995318402677814631622653618908032079029018968482348017905601014853893080358327118621201916409863239236095074971678688268981071324337435194704230344438960120568775640001414441230989827142179094208850887340009841810341454319667736581608025377693381712891125293064326823612688285342118456035492484128699532562482362507676513930955471748375085301013320096697318788535442363272646833817239173312162150198688422797925173334861888468065406908015110836340032709389123220807778481379611217241998605119061764495703875510172201509935675988265287728342166511923032386607430019480298988861617429623843014575316821932113530549869330667385884646222612907465155469903436471120118314260309634636415747721374141762170034399002074313118866535973414103846018078340579992494917126033721602913102168940256318866336867641384479866770377202703454204072093864015549010582462455434656024933592580539853668274737448084718238151897392888426460135135860118975775901282252715924318084346503078607466719258949161512929354079044759240203200109666081615141438697059734954802971555515159442796624009493326788004128751082232524866817518191189663498363830262392979104539760946519107963687661420528611365381224753783490773389777707991310570626118513277880213674337968174984488778749592892118782956477335427820510425223934046799868786489255370723175056634856227563477207381069471338550,[⟨-10,1,0,14⟩,⟨-10,1,1,15⟩,⟨-10,1,2,16⟩,⟨-10,1,3,21⟩,⟨-10,1,4,17⟩,⟨-10,1,5,20⟩,⟨-10,1,6,17⟩,⟨-10,1,7,19⟩,⟨-10,1,8,18⟩,⟨-9,1,0,13⟩,⟨-9,1,1,14⟩,⟨-9,1,2,15⟩,⟨-9,1,3,20⟩,⟨-9,1,4,16⟩,⟨-9,1,5,19⟩,⟨-9,1,6,16⟩,⟨-9,1,7,18⟩,⟨-9,1,8,17⟩,⟨-8,1,0,12⟩,⟨-8,1,1,13⟩,⟨-8,1,2,14⟩,⟨-8,1,3,19⟩,⟨-8,1,4,15⟩,⟨-8,1,5,18⟩,⟨-8,1,6,15⟩,⟨-8,1,7,17⟩,⟨-8,1,8,16⟩,⟨-7,1,0,11⟩,⟨-7,1,1,12⟩,⟨-7,1,2,13⟩,⟨-7,1,3,18⟩,⟨-7,1,4,14⟩,⟨-7,1,5,17⟩,⟨-7,1,6,14⟩,⟨-7,1,7,16⟩,⟨-7,1,8,15⟩,⟨-6,1,0,10⟩,⟨-6,1,1,11⟩,⟨-6,1,2,12⟩,⟨-6,1,3,17⟩,⟨-6,1,4,13⟩,⟨-6,1,5,16⟩,⟨-6,1,6,13⟩,⟨-6,1,7,15⟩,⟨-6,1,8,14⟩,⟨-5,1,0,9⟩,⟨-5,1,1,10⟩,⟨-5,1,2,11⟩,⟨-5,1,3,16⟩,⟨-5,1,4,12⟩,⟨-5,1,5,15⟩,⟨-5,1,6,12⟩,⟨-5,1,7,14⟩,⟨-5,1,8,13⟩,⟨-4,1,0,8⟩,⟨-4,1,1,9⟩,⟨-4,1,2,10⟩,⟨-4,1,3,15⟩,⟨-4,1,4,11⟩,⟨-4,1,5,14⟩,⟨-4,1,6,11⟩,⟨-4,1,7,13⟩,⟨-4,1,8,12⟩,⟨-3,1,0,7⟩,⟨-3,1,1,8⟩,⟨-3,1,2,9⟩,⟨-3,1,3,14⟩,⟨-3,1,4,10⟩,⟨-3,1,5,13⟩,⟨-3,1,6,10⟩,⟨-3,1,7,12⟩,⟨-3,1,8,11⟩,⟨-2,1,0,6⟩,⟨-2,1,1,7⟩,⟨-2,1,2,8⟩,⟨-2,1,3,13⟩,⟨-2,1,4,9⟩,⟨-2,1,5,12⟩,⟨-2,1,6,9⟩,⟨-2,1,7,11⟩,⟨-2,1,8,10⟩]⟩,
⟨2,-9,0,-1,-1,[(-1,1,1),(0,-9,1)],-1,1,1,9,0,-9,1,9,8794202507577778101329651337479061802681029802471385582948293868447869875205463718885112844865390445411924525110025649393571265789694469076414079343117137826168138937599461090170572102736353851852878756956124104603599402239866333735513037400045808369831398181669279922616961313161699485827038543824135620094170236963557491660069677917451280549036362739291044599235736790111073276585881271286180640789944437629467544502156580200330317200424487942025185838204789932488267320671934859058832887498069184066016790827012484108498027008959106032768492756227374450856949994696826253519975548647440948722437992072897015272093674827964019950442231907709689510606368689811417465207510434568317949309153281675742213495181711441000285032040030653370984660903459771200448626159413581356204967282298913265895790863923701575319313702880370774274726174754933735339527074559921480199578259271161843481780916678694856192662612786511240120208288433003873837818542823113872849694510710689032246662682136374263786582734130907158116133590746907953681895183130864285358743947906489014923855834253601300619199799456926697874557172911371500373865154474726189604523057760620516085746864036014995810843989342223655356882961976852263320517039112164768860929711699895529829052781316674755882354923047272395740230241477181823970483924321544365907353788664678490406161038032338337652277496360998926099393264409689206537339967435046096740525919156529079707323433814385093734661917099513471739938967907641381489780134851835036377289169256625242132986429791689074906620978391275921810167104868817665482395318963794600790883454203648450873848132641074083456514754522467684904549812656558249655211586502643661878576945591978459673140466441220750103984660603540423708436173069540746537933997213545745806358976040434966003447106688031799245069262947214973812949006938405430894941951321547275697170004095340717246957922930364359091588710011685009023599206092016389176307269935873952145740073472258382230338464217278518881824150994100280230142348612036599214575549248026162219021012919915161510292439600646846657277000977892136299523770062413653137738389573094399249865952439799308440096847518914283466652754222952670920631766949045734226085728360889877124370233808406946346782584302879072935718228329932444903083592001175212225027986869947660316132610534855366382705941905562155559444503313803621601331142072344572300214496168382429971969818960031873480018748989873311155700879947070536174081005440317731458864468785188342441267061858661437796559002487129411252281561321831120174418792036407565296552570775197201504294604017501783844483722618175013707786523849710545545231367997756257217320188774796706519720378563379839772035729479474135419087747913608581474292175655796309176254537634464819426482857485731605199138267820436801055646729511345433875027521358732022696651034632730784912546142244097153582732192864625684266300204108216635958772615722148086033855384776260295779782594235522814443498808871967696072664756400458788393744700792835469837974738043561173455897470967551424553189858715550173538746990256809410859016465034386374728559328579301762411606911050027611554053586357847143853058983407522740993384947476980193431810842168435587185062946869552774212431132728575629063366930879578323246072034730367015359407621215303268478114226542345106306177751532209006235206111775963109997013667081996906170677399458056593813023991944093501970873298071221561511629443816932300326603734548246167806270117689642697923725258094173546134605295821905395736942473769026376236971397532697349534742014926902461869112916094398533379257698924946230083304735394522363144211813738446849098347140957993157977010006689103759099981095015110230951231560924011549070629303808512126076484519471293819065009294927526825219536844650567095168810770766889319630324472999533330692529905129818459437632567734511033762460896245372738915542277839746112538248194086338698345623264002238320805256025381070346127864032836726969987350483308190035454815292699095673167810635322802016386413989517337443787459303596189289448123574897552623737759501813233468785038225873266145769850565148609183461568630658078455091782401035732881885624244616138832401330425745024368890963131389829592788942596154086254446465402105192564583052102073216347914559281146299943979066830635395467132620950511925865289522710777720849884586926992071275472203940217488986851477323093680537720100024794530027339023777639410479644768343690680858250923211327742248376234170321822609248094411121646645147271393565570405750702463582608317373653110483283190693698456538517635214414755444028347289344113207343709137470502429269800356985285789658722479432262458985609585883749127770997275205486032717574984719196557446461414640438400219992102487057681208037686655459353700414077163074506650955671565517181130190368048403483361628247260557111220326829257130179957722425788612934605686521754547349971710632986061929117575842096857426357415159281159051303921997198061211940140747708627081309750131739528923914821312322257476460185448234771870062243348300088348426662363403257870635389434596388199540007146190445771676871028427517426324910762500922982789137817196314535494400040581665902308265172971092014810002511629692489967378207239827949286872105171826271430680494260180853061114696472674766777406622125875825185558492897744159775895279797325498723976111244,972305863014830289663158749356822380789771205243155145744175968657831635530343294840942255840627621087922854104642519130079407049875230540508468293623187750304401507229455332883066963136785851743852400423505915488004263587096784265156103790992764913303515832805524792138777370625217425131961831927382783594800993554252843706493745600770665547574200751625723772973492765674759909911648968242448624885112142117417184049509718884834882180826774154662131263954609834027722310205984427631486976209600747087031582519190564205683155580804185784842920912321150104713470230587992550360028071450536056740557738584651646040441504490348699425065000672570530912394780746135721705593828555399675869042980804659745309304383777163491956695104482093052595969592402777017927381697486749358872062061424332456997583763706782610899520886458057081093354910239325400588154022664779219129633343270118712060860757882667847160509142182945209277397835940283039571540427545966120193921817007952928322788288929207933701263534131410831603897608803272469203374008146979480699367612140590261858125354275602751820994700701976887540175256390134230568369548619785025434799592507737332266577880584699410549769157608221248489673622662833976588108638774751437807575137272483715695786063413087886282258837690818432866729721879195251943770388429119698815030709483585114732520667271241643169032002056161308,[⟨-10,-1,0,23⟩,⟨-10,-1,1,22⟩,⟨-10,-1,2,21⟩,⟨-10,-1,3,16⟩,⟨-10,-1,4,20⟩,⟨-10,-1,5,17⟩,⟨-10,-1,6,19⟩,⟨-10,-1,7,17⟩,⟨-10,-1,8,18⟩,⟨-9,-1,0,22⟩,⟨-9,-1,1,21⟩,⟨-9,-1,2,20⟩,⟨-9,-1,3,15⟩,⟨-9,-1,4,19⟩,⟨-9,-1,5,16⟩,⟨-9,-1,6,18⟩,⟨-9,-1,7,16⟩,⟨-9,-1,8,17⟩,⟨-8,-1,0,21⟩,⟨-8,-1,1,20⟩,⟨-8,-1,2,19⟩,⟨-8,-1,3,14⟩,⟨-8,-1,4,18⟩,⟨-8,-1,5,15⟩,⟨-8,-1,6,17⟩,⟨-8,-1,7,15⟩,⟨-8,-1,8,16⟩,⟨-7,-1,0,20⟩,⟨-7,-1,1,19⟩,⟨-7,-1,2,18⟩,⟨-7,-1,3,13⟩,⟨-7,-1,4,17⟩,⟨-7,-1,5,14⟩,⟨-7,-1,6,16⟩,⟨-7,-1,7,14⟩,⟨-7,-1,8,15⟩,⟨-6,-1,0,19⟩,⟨-6,-1,1,18⟩,⟨-6,-1,2,17⟩,⟨-6,-1,3,12⟩,⟨-6,-1,4,16⟩,⟨-6,-1,5,13⟩,⟨-6,-1,6,15⟩,⟨-6,-1,7,13⟩,⟨-6,-1,8,14⟩,⟨-5,-1,0,18⟩,⟨-5,-1,1,17⟩,⟨-5,-1,2,16⟩,⟨-5,-1,3,11⟩,⟨-5,-1,4,15⟩,⟨-5,-1,5,12⟩,⟨-5,-1,6,14⟩,⟨-5,-1,7,12⟩,⟨-5,-1,8,13⟩,⟨-4,-1,0,17⟩,⟨-4,-1,1,16⟩,⟨-4,-1,2,15⟩,⟨-4,-1,3,10⟩,⟨-4,-1,4,14⟩,⟨-4,-1,5,11⟩,⟨-4,-1,6,13⟩,⟨-4,-1,7,11⟩,⟨-4,-1,8,12⟩,⟨-3,-1,0,16⟩,⟨-3,-1,1,15⟩,⟨-3,-1,2,14⟩,⟨-3,-1,3,9⟩,⟨-3,-1,4,13⟩,⟨-3,-1,5,10⟩,⟨-3,-1,6,12⟩,⟨-3,-1,7,10⟩,⟨-3,-1,8,11⟩,⟨-2,-1,0,15⟩,⟨-2,-1,1,14⟩,⟨-2,-1,2,13⟩,⟨-2,-1,3,8⟩,⟨-2,-1,4,12⟩,⟨-2,-1,5,9⟩,⟨-2,-1,6,11⟩,⟨-2,-1,7,9⟩,⟨-2,-1,8,10⟩]⟩]

def cfg : GalCert.Cfg 9 := ⟨adj, (0, 0, 8), 9, regsData, 0, 8⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hc : cfg.check = true := by decide +kernel

theorem hV : cfg.vbound 23 = true := by decide +kernel

theorem hball : ∀ n, ball n = GalCert.ball cfg.adj cfg.x0 n
  | 0 => rfl
  | n + 1 => by rw [ball, GalCert.ball, hball n]; rfl

theorem ha (n : ℕ) (hn : 1 ≤ n) : a n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a, hball, hball]
  exact GalCert.Cfg.card_step hc k

theorem hrec : ∀ k, (([(1, 11), (-1, 10), (-1, 2), (1, 1)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide) (by decide +kernel)

theorem hgfw : ∀ n < 23 + 2 * cfg.L, ((GalCert.csOf [1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1]).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 := by
  decide +kernel

theorem hsmall : ∀ n < 11, GalCert.conv a [1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1] n = ([1, 3, 6, 4, 4, 4, 4, 4, 6, 3, 1] : List ℤ).getD n 0 := by
  have e : a = fun n => if n = 0 then 1 else (cfg.A n : ℤ) := by
    funext n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rfl
    · rw [if_neg (by omega)]; exact ha n h
  rw [e]
  decide +kernel

end P310369

open PowerSeries OMA.S_oeis_a310369 in
theorem OMA.solution : type_of% @OMA.S_oeis_a310369.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 11 := ⟨n - 11, by omega⟩
    have h := P310369.hrec k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    rw [show k + 11 - 1 = k + 10 by omega,
      show k + 11 - 9 = k + 2 by omega,
      show k + 11 - 10 = k + 1 by omega,
      P310369.ha (k + 11) (by omega),
      P310369.ha (k + 10) (by omega),
      P310369.ha (k + 2) (by omega),
      P310369.ha (k + 1) (by omega)]
    linarith
  · have hD : (X^10 - X^9 - X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : (X^10 + 3*X^9 + 6*X^8 + 4*X^7 + 4*X^6 + 4*X^5 + 4*X^4 + 4*X^3 + 6*X^2 + 3*X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 3, 6, 4, 4, 4, 4, 4, 6, 3, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from P310369.hc P310369.hV a P310369.ha _ _ 11 (by decide) (by decide) P310369.hgfw P310369.hsmall
