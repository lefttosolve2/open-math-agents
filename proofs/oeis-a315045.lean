import OMAStatements.S_oeis_a315045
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
  let pk := Nat.land (Nat.shiftRight R.predN (Nat.mul 14
    (Nat.add (Nat.mul b (ncases R.kind)) c))) 16383
  let r2 := Nat.land pk 31
  let b2 := Nat.land (Nat.shiftRight pk 5) 63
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


namespace P315045
open OMA.S_oeis_a315045

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 11) := [
⟨0,0,0,0,0,[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)],0,0,0,0,0,0,0,0,9121546897771291680244924986830681446718940055484447012702492074288229147336407929269610042563299200228049403521925556288896623979813116284825799588782098985885544653270127175723,11686140413234134107558776619202717371236094016,[⟨0,0,0,2⟩,⟨0,0,1,2⟩,⟨0,0,2,1⟩,⟨0,0,3,3⟩,⟨0,0,4,1⟩,⟨0,0,5,3⟩,⟨0,0,6,0⟩,⟨0,0,7,2⟩,⟨0,0,8,1⟩,⟨0,0,9,2⟩,⟨0,0,10,1⟩]⟩,
⟨0,0,0,0,0,[(1,-1,0),(-1,1,0),(-1,-1,1),(1,1,-2)],0,0,0,0,0,0,0,0,9153220654861565893015745183544287215872198883499025523070550833812246260277905680234969386653795207881290732787731734882197179197923129653856881718224987103978417132376655360059,6111981501173736311194959172797083802455265345,[⟨-1,-1,0,8⟩,⟨-1,-1,1,8⟩,⟨-1,-1,2,7⟩,⟨-1,-1,3,5⟩,⟨-1,-1,4,7⟩,⟨-1,-1,5,4⟩,⟨-1,-1,6,6⟩,⟨-1,-1,7,5⟩,⟨-1,-1,8,6⟩,⟨-1,-1,9,4⟩,⟨-1,-1,10,5⟩]⟩,
⟨1,-1,-1,0,0,[(1,-1,0),(-1,1,0),(-1,-1,4)],-1,-1,4,2,0,0,0,0,595545561982052546172094120154006557709823322648138413332116486380096690097536748787081274659699681228357371286359673659943842901763199191544698495345637559347058590469703241184453025720939698255378703745080323727163268269391222712909100118127199474966054956605481893041476322943804469536892962352935735883826367446596521800184552098094799418535711229466683,139609142554826103516834480211918048816972780125416483971670088361689031714149419978834612290,[⟨-2,-2,0,14⟩,⟨-2,-2,1,14⟩,⟨-2,-2,2,13⟩,⟨-2,-2,3,11⟩,⟨-2,-2,4,13⟩,⟨-2,-2,5,10⟩,⟨-2,-2,6,12⟩,⟨-2,-2,7,11⟩,⟨-2,-2,8,12⟩,⟨-2,-2,9,10⟩,⟨-2,-2,10,11⟩]⟩,
⟨0,0,0,0,0,[(1,1,0),(-1,-1,0),(1,-1,1),(-1,1,-2)],0,0,0,0,0,0,0,0,9216568169042092713226842563667645072996092756793543028841783676615709530637601066720645460464727705091072017125851594950812705657232276648637459895315015742547789421390441183277,11734735702749462854182631050840870494656319555,[⟨1,-1,0,8⟩,⟨1,-1,1,9⟩,⟨1,-1,2,7⟩,⟨1,-1,3,4⟩,⟨1,-1,4,8⟩,⟨1,-1,5,5⟩,⟨1,-1,6,7⟩,⟨1,-1,7,5⟩,⟨1,-1,8,7⟩,⟨1,-1,9,6⟩,⟨1,-1,10,6⟩]⟩,
⟨1,1,-1,0,0,[(1,1,0),(-1,-1,0),(1,-1,4)],1,-1,4,2,0,0,0,0,599652772862396148904863153754023014089994229594432934422986214517518688386541715099729373041085272530664646952042625781095711873399431079262659095466656940666608359292978914443124510520882450390915649599005281321514674573420688673420355354540859157475906402657740102852994969107392502626286311183884208622114466431293735653125036425508539513781523186808879,268013903413722081314304343331705193145609336051784237392668980448779533825834680565854441540,[⟨2,-2,0,14⟩,⟨2,-2,1,15⟩,⟨2,-2,2,13⟩,⟨2,-2,3,10⟩,⟨2,-2,4,14⟩,⟨2,-2,5,11⟩,⟨2,-2,6,13⟩,⟨2,-2,7,11⟩,⟨2,-2,8,13⟩,⟨2,-2,9,12⟩,⟨2,-2,10,12⟩]⟩,
⟨0,0,0,0,0,[(0,1,0),(0,-1,0),(1,0,1),(-1,0,-1)],0,0,0,0,0,0,0,0,9279915683222592526774761177161185828641706901669761140906915284148184084747367099710155717819031320227952749115019720149662960883037559643012563398501237986166859553464771614752,11693101654712726093758225723688754429368031264,[⟨1,0,0,3⟩,⟨1,0,1,4⟩,⟨1,0,2,2⟩,⟨1,0,3,3⟩,⟨1,0,4,3⟩,⟨1,0,5,4⟩,⟨1,0,6,2⟩,⟨1,0,7,3⟩,⟨1,0,8,3⟩,⟨1,0,9,4⟩,⟨1,0,10,3⟩]⟩,
⟨1,3,0,0,0,[(0,1,0),(0,-1,0),(1,0,2)],1,0,2,3,0,0,0,0,637143197872862827120732743523587570590689610134415016590689290480949015633631420810884514333789295357777994871090018097624786468639856633307668757790287088846442222876329146256340779571458474451499071844737046397349665628635057025172845167269141388298716884368791691317844933684025327849212459594946803424167153966037042615133842603717411224652062309744716443511864064838108298077073176512046392563743674239293534116907342494331824040123189302706242162206430003465681399359312770101393279095678028553249423047839150369607082764202415815947685882094487151729400179343988840823414933092844382761953662198321504985712877212110066202101213464173551289279228479084143300447704713730934168197139473804536321044927859958412725538220547249859919678258795386196055919111307329470837071783386810897653401842452252851031278891572726307230131614652496315173986950264651089479303012307936890277245486955607095396840310607715208363116178568041035626250315785841359468383349511756983102268976176814705726234615344829255774293956702211338836752404687971305859173881177253279490391372784723560100212773,78718627216071495355929431296024530461757005181597154257915877642248613661906990061388250104089692914978247546780492103452859964886874013152846235081745024558700240999744623694542437836737675132060377998337677298114087326179657425997447777387325513160735678454467747894911408165,[⟨2,0,0,5⟩,⟨2,0,1,6⟩,⟨2,0,2,4⟩,⟨2,0,3,5⟩,⟨2,0,4,5⟩,⟨2,0,5,6⟩,⟨2,0,6,4⟩,⟨2,0,7,5⟩,⟨2,0,8,5⟩,⟨2,0,9,6⟩,⟨2,0,10,5⟩,⟨3,0,0,7⟩,⟨3,0,1,8⟩,⟨3,0,2,6⟩,⟨3,0,3,7⟩,⟨3,0,4,7⟩,⟨3,0,5,8⟩,⟨3,0,6,6⟩,⟨3,0,7,7⟩,⟨3,0,8,7⟩,⟨3,0,9,8⟩,⟨3,0,10,7⟩,⟨4,0,0,9⟩,⟨4,0,1,10⟩,⟨4,0,2,8⟩,⟨4,0,3,9⟩,⟨4,0,4,9⟩,⟨4,0,5,10⟩,⟨4,0,6,8⟩,⟨4,0,7,9⟩,⟨4,0,8,9⟩,⟨4,0,9,10⟩,⟨4,0,10,9⟩]⟩,
⟨0,0,0,0,0,[(-1,1,0),(1,-1,0),(1,1,1),(-1,-1,-2)],0,0,0,0,0,0,0,0,9343263197403135550983765817262433946652568612015258282901811673537081768144017878700442902170245743140781639405747439777273424212525579773845862648387588790349922769769234376757,11695897584456674824107247794173594709499928677,[⟨1,1,0,4⟩,⟨1,1,1,5⟩,⟨1,1,2,5⟩,⟨1,1,3,9⟩,⟨1,1,4,6⟩,⟨1,1,5,9⟩,⟨1,1,6,6⟩,⟨1,1,7,8⟩,⟨1,1,8,7⟩,⟨1,1,9,8⟩,⟨1,1,10,7⟩]⟩,
⟨1,1,1,0,0,[(-1,1,0),(1,-1,0),(1,1,4)],1,1,4,2,0,0,0,0,607867194623083354370401220927513698632469729096301377587306957635460571956348848626306997473619000860197600848441401546363252292074091022528359647306948436413485569960176438022510303452565269441548519470250489417411218597826970035324846830374841178185108275743307886927451489327881561217972143258154823405344286898454071899568953214108138394736664701415478,267122646041642042235493062279245070357342193853829328084032995555220730210054808142085939315,[⟨2,2,0,10⟩,⟨2,2,1,11⟩,⟨2,2,2,11⟩,⟨2,2,3,15⟩,⟨2,2,4,12⟩,⟨2,2,5,15⟩,⟨2,2,6,12⟩,⟨2,2,7,14⟩,⟨2,2,8,13⟩,⟨2,2,9,14⟩,⟨2,2,10,13⟩]⟩,
⟨0,0,0,0,0,[(-1,-1,0),(1,1,0),(-1,1,1),(1,-1,-2)],0,0,0,0,0,0,0,0,9406610711583658770306439361835149523579358521520669202845565759602767960833152282373706690577463475029286634002015146307718060375643529040534841166503518985394982317010014394425,6078897536190695439180763239701531445452005483,[⟨-1,1,0,5⟩,⟨-1,1,1,5⟩,⟨-1,1,2,6⟩,⟨-1,1,3,9⟩,⟨-1,1,4,6⟩,⟨-1,1,5,9⟩,⟨-1,1,6,7⟩,⟨-1,1,7,8⟩,⟨-1,1,8,6⟩,⟨-1,1,9,8⟩,⟨-1,1,10,7⟩]⟩,
⟨1,-1,1,0,0,[(-1,-1,0),(1,1,0),(-1,1,4)],-1,1,4,2,0,0,0,0,611974405503426957103170254534165712067107214640276048432531364062108098497404514713634738937563955731275275872866135787063651615832071755627818975967634621414762760739747162240219438183306157405832837438838374317254540515759510679014178962185500235749840462272141082161206532676455391173167806781555557821609762574671629673522359201695178993781606459754553,138845207951431356644383225786239550882627420659037514200916701304955026587865974249105547385,[⟨-2,2,0,11⟩,⟨-2,2,1,11⟩,⟨-2,2,2,12⟩,⟨-2,2,3,15⟩,⟨-2,2,4,12⟩,⟨-2,2,5,15⟩,⟨-2,2,6,13⟩,⟨-2,2,7,14⟩,⟨-2,2,8,12⟩,⟨-2,2,9,14⟩,⟨-2,2,10,13⟩]⟩,
⟨0,0,0,0,0,[(0,-1,0),(0,1,0),(-1,0,1),(1,0,-1)],0,0,0,0,0,0,0,0,9469958225764140579412238797575478878239452847451354385773296491085241775583658338482111482282491773663955820670725686237212424172976133001436285897756923276405139152805847828524,6081685289403447543862150678317586387250104363,[⟨-1,0,0,4⟩,⟨-1,0,1,3⟩,⟨-1,0,2,3⟩,⟨-1,0,3,4⟩,⟨-1,0,4,2⟩,⟨-1,0,5,4⟩,⟨-1,0,6,2⟩,⟨-1,0,7,3⟩,⟨-1,0,8,1⟩,⟨-1,0,9,3⟩,⟨-1,0,10,2⟩]⟩,
⟨1,-3,0,0,0,[(0,-1,0),(0,1,0),(-1,0,2)],-1,0,2,3,0,0,0,0,640973718129838512722751236830466167496915659093525909749604071145311808157282770372616431298974594502410338869745006556637090385111389656426599124000590675231314395383930479821830246724932002731180758070461439754777631504326153500488634352735107601748812739809695089448223894593662665024180204694046719173132120740169390569952014446466826120197303965181189559029135170647909515470138439569522788722975195498680870264136562864887496847278292508891956223464395156181378946549565854298337652423912850885316036415403004686258507173820338825946993384646744245242239046976691471012235284679247635650309737980726551306632646441615605886973191185440847853933646862663465539818325811664670607131489738090416664120081770079093060370818120383282749570036751268542013822806174538707223638593938236425942366243239460838597586122272244254394114645893174151235061924299903518729220084942354907215534478804946399061449486776766576998074600499395171621478932079256585504630427097266774668302894275941239428814728989446896965643132659494051494755568070721251954496390260650549664143178168073824542417292,43869144682951057173361138644350122689788093522241137056105075570384961577065406497413062405085736613034375670563926177583099550314322674199994970066679064503238126111240454251143358860522862156289749920555157026037397534623055986352566178933724783505567229217717175394555856940,[⟨-2,0,0,6⟩,⟨-2,0,1,5⟩,⟨-2,0,2,5⟩,⟨-2,0,3,6⟩,⟨-2,0,4,4⟩,⟨-2,0,5,5⟩,⟨-2,0,6,4⟩,⟨-2,0,7,5⟩,⟨-2,0,8,3⟩,⟨-2,0,9,4⟩,⟨-2,0,10,4⟩,⟨-3,0,0,8⟩,⟨-3,0,1,7⟩,⟨-3,0,2,7⟩,⟨-3,0,3,8⟩,⟨-3,0,4,6⟩,⟨-3,0,5,7⟩,⟨-3,0,6,6⟩,⟨-3,0,7,7⟩,⟨-3,0,8,5⟩,⟨-3,0,9,6⟩,⟨-3,0,10,6⟩,⟨-4,0,0,10⟩,⟨-4,0,1,9⟩,⟨-4,0,2,9⟩,⟨-4,0,3,10⟩,⟨-4,0,4,8⟩,⟨-4,0,5,9⟩,⟨-4,0,6,8⟩,⟨-4,0,7,9⟩,⟨-4,0,8,7⟩,⟨-4,0,9,8⟩,⟨-4,0,10,8⟩]⟩,
⟨0,0,0,0,0,[(-1,-1,1),(1,-1,1),(1,1,-1),(-1,1,-1)],0,0,0,0,0,0,0,0,9533305739944665599179124259923515595264794738851318598630789482695742150374309562705361885732034407395314315198848781990834782967776607895232215259665387404142434084828721610785,11748674519255674723018170071200132538531270733,[⟨0,-1,0,8⟩,⟨0,-1,1,8⟩,⟨0,-1,2,7⟩,⟨0,-1,3,3⟩,⟨0,-1,4,7⟩,⟨0,-1,5,3⟩,⟨0,-1,6,6⟩,⟨0,-1,7,4⟩,⟨0,-1,8,6⟩,⟨0,-1,9,4⟩,⟨0,-1,10,5⟩]⟩,
⟨1,-1,-1,0,0,[(-1,-1,2),(1,-1,1),(-1,1,-1)],-1,-1,2,2,0,0,0,0,620188827264114162568708323983652466291619173146435857340506760384406172520601670955329940687959388149055209817696178491628134689996626676658222699418466922362199632407154951437475001946315664672444188249914005431756961318627567974683667429578241985570817528688251549866442833022891501434600679547993748295876920329619883193101227016729248303210802473668642,268332209712899050390837775606766365742996679903554981821864907414612368721774623025427353678,[⟨-1,-2,0,14⟩,⟨-1,-2,1,14⟩,⟨-1,-2,2,13⟩,⟨-1,-2,3,9⟩,⟨-1,-2,4,13⟩,⟨-1,-2,5,9⟩,⟨-1,-2,6,12⟩,⟨-1,-2,7,10⟩,⟨-1,-2,8,12⟩,⟨-1,-2,9,10⟩,⟨-1,-2,10,11⟩]⟩,
⟨1,1,-1,0,0,[(1,-1,2),(-1,-1,1),(1,1,-1)],1,-1,2,2,0,0,0,0,622242432704285963935092838358364591074170149167488382669306709741186595540573386466244443203204799414627882030416289931711449411900945410539642321240516291506394693452496236840099878979305045136531012008599091028305020015061093049977185651458815775123286566671933491206114731456458144686209327270869529708436395408381001285472152581562015304812827278868880,268364040342816747298491118834272487992232518079671213350220190064628037851951601191337840719,[⟨1,-2,0,14⟩,⟨1,-2,1,14⟩,⟨1,-2,2,13⟩,⟨1,-2,3,9⟩,⟨1,-2,4,13⟩,⟨1,-2,5,10⟩,⟨1,-2,6,12⟩,⟨1,-2,7,10⟩,⟨1,-2,8,12⟩,⟨1,-2,9,11⟩,⟨1,-2,10,11⟩]⟩,
⟨2,-1,-1,1,-1,[(-1,-1,2),(1,-1,2)],-1,-1,2,2,1,-1,2,2,1760537179968886824185147013503733050457145373559476720795532885667318885405459763868753030189253572876250995727674113591901377733286181892036888309808452256001431483351362907970200011847157680125035559903103808195172328819487915611032234926269305402365290037352244722989823034734234117202169718027420712125564371781382808344723976619359339693348962443729818692903505296342686256555525617998456550166374968769137247292363295611993643478631450220664953409239167519140162301392809318163421450502730119301476703126984309991064841830316147202300536864344044063560639573582641423699501740017415334793456126370570314091786308692842446468776384911879079971377388982577495960804871571943058963374794236079861605369809855448459423926667017210742408794845661092066808790633127069694090041236437086788639957538791045327644325521784266213228609085237079888566335539974823828011320484082684961783894520051881807317773570442665629544461348291534227885514296105663044388353186560551070141970446629158479921765003843455940164713698346998286045934621252807065567588185532933474470712904298937496674285781704430610599603318693095845429109745008344471634748885936467193203273936109074515561679351740734905339947021818036829509364668726152143722505928352792069040721612849641825690332725937304791160913541078861189532220606910439661436887682584508554862331517116854852550395335069096019243047042761340862488553484883941787290438624207813217334509757899687695516048,39650946056240284755322256562314053062844904604722272890213560590859135927351831808666947205343015786368522046991681780022690348564899615594462192235419152867965824241828540410277811932529118319532859194933669365696665380322409931365098717281810848048252701402646872239837281271165756525870640287342313967830961067568554476400247884950400079821953473581295203992806363216,[⟨0,-3,0,20⟩,⟨0,-3,1,20⟩,⟨0,-3,2,19⟩,⟨0,-3,3,15⟩,⟨0,-3,4,19⟩,⟨0,-3,5,15⟩,⟨0,-3,6,18⟩,⟨0,-3,7,16⟩,⟨0,-3,8,18⟩,⟨0,-3,9,16⟩,⟨0,-3,10,17⟩,⟨0,-2,0,14⟩,⟨0,-2,1,14⟩,⟨0,-2,2,13⟩,⟨0,-2,3,9⟩,⟨0,-2,4,13⟩,⟨0,-2,5,9⟩,⟨0,-2,6,12⟩,⟨0,-2,7,10⟩,⟨0,-2,8,12⟩,⟨0,-2,9,10⟩,⟨0,-2,10,11⟩]⟩,
⟨1,1,-1,0,0,[(0,-3,2),(1,1,1),(-1,-1,-1)],0,-3,2,3,0,0,0,0,626349643584629566667861872031372175053473420688264551058077899060089404602136050300368615492743389973409550642258845361318611453719297801025652785574118717919464466096636421451781014925773138562437211322260269612366153084303981400130215513550774167824225217550990817481064442712612850364470718577449339999846862680071838291582968651069226141439492817494051,268427701602652141961936163145272404076667017127554253400379283789262953167742709146259312721,[⟨2,-1,0,9⟩,⟨2,-1,1,10⟩,⟨2,-1,2,8⟩,⟨2,-1,3,6⟩,⟨2,-1,4,9⟩,⟨2,-1,5,7⟩,⟨2,-1,6,8⟩,⟨2,-1,7,7⟩,⟨2,-1,8,9⟩,⟨2,-1,9,8⟩,⟨2,-1,10,8⟩]⟩,
⟨2,1,-1,3,0,[(0,-3,2),(1,1,2)],0,-3,2,3,1,1,2,3,842659734966062212412682719237356757068792314955115075819977079197298609449271869557010436861814547711004473768430069921310423827829859645377242153778928926152907624068369578668764479396587707179434879096216912031794554220217271892010066906291376559605622616842367329471131971226982330051735500384368738114113015435969417935980038696234922521087154501161381643193419120534640390488728393471862221041233662001150044520702461035626656016267570337565966742085820186221388564928443692142946485580714083496245083927815735174952068084809978005919337056840298215009248326178431792224769706007018050126587635826035445092845114937792402014519345597271969497239267496856819859656875369279163926081336008289709949578265588587742653684584997299248116427061539515112732968592328170693319733623281827075265850960125092410976053137058914465321648752799285554455956803127921375441146387133724996033464245550369286780801079743187362806307237705985362525118866113360465648888662244566781653149657209859586844931678533911273986510063542455045056150176357942087818652504304779782550867571686773062476693685704326520087873347770656884761464730021148604884603049358221148527128397214441596351900933147964982460145684346048148870130787380711484861822666160963338185155211393139749203203097389240230489279202814323843040082492299969056528738738688230500041080724516163860858916268055818643158529987696643565325712643424352395893022601154280331495978445375378969978793462327247459432131931231670223617778650350267459357359658397857899216201320555816755150251561694651094717059471629679800041484017376138614546274463957557425956045151808099798445288288577815038075498050222480675657283329806690795311841099969001907133458902738102148219106443107905331242134414990726647431239705827200639995594661372343244852027529939083937968021526280518389740460978957670555746485410676431604382189407783555096775683698708972665401154742032553792048806904407105736968878722808772435778714119325413781603303780339959750841317964254060309936668201310215477064919779199814788254022901212735940667252607945592035999424387586983454072123190997405722165492159960267210550332357733386717841196683043174375842486958524465,11217335502385240723507082394805035909199228680182061298313971164810483181025598877711034118079446739541394469937562164344060940248445258897045791985767704185640725414401896410551438523873987025439944540031652820208367751539974887423685821954082685595540855269281230407698828551985252579174306080969343287213879193399584655541391835845601418818006569747413280868067334686975651653165431871507281761929357872398373659000459115667395357212239251359802470715242478263732878809595670553934248390257387015820360450754291880166390143496943054251315580735446603825,[⟨3,-1,0,11⟩,⟨3,-1,1,12⟩,⟨3,-1,2,10⟩,⟨3,-1,3,8⟩,⟨3,-1,4,11⟩,⟨3,-1,5,9⟩,⟨3,-1,6,10⟩,⟨3,-1,7,9⟩,⟨3,-1,8,11⟩,⟨3,-1,9,10⟩,⟨3,-1,10,10⟩,⟨4,-1,0,13⟩,⟨4,-1,1,14⟩,⟨4,-1,2,12⟩,⟨4,-1,3,10⟩,⟨4,-1,4,13⟩,⟨4,-1,5,11⟩,⟨4,-1,6,12⟩,⟨4,-1,7,11⟩,⟨4,-1,8,13⟩,⟨4,-1,9,12⟩,⟨4,-1,10,12⟩,⟨5,-1,0,15⟩,⟨5,-1,1,16⟩,⟨5,-1,2,14⟩,⟨5,-1,3,12⟩,⟨5,-1,4,15⟩,⟨5,-1,5,13⟩,⟨5,-1,6,14⟩,⟨5,-1,7,13⟩,⟨5,-1,8,15⟩,⟨5,-1,9,14⟩,⟨5,-1,10,14⟩]⟩,
⟨1,1,1,0,0,[(0,3,2),(1,-1,1),(-1,1,-1)],0,3,2,3,0,0,0,0,630456854464973169400630905624753074379177749036878922394592948908285874639090316838337070791569617706946426949200015363316407660053175766769026769666070398665806683134900661623461550595647644734103639267966547337019689113988661680501931369030143667136529364205794868374348625648913758776168717982931819106128460054452871681060245972066324786131067843199015,267472782959353187926759292649557102018377175407243056599499226589522326034117365505110710311,[⟨2,1,0,6⟩,⟨2,1,1,7⟩,⟨2,1,2,7⟩,⟨2,1,3,9⟩,⟨2,1,4,8⟩,⟨2,1,5,10⟩,⟨2,1,6,8⟩,⟨2,1,7,9⟩,⟨2,1,8,9⟩,⟨2,1,9,10⟩,⟨2,1,10,9⟩]⟩,
⟨2,3,0,1,1,[(1,-1,2),(0,3,2)],1,-1,2,3,0,3,2,3,844328368104608873264218722069523450708549211020852863486547494735796454836037978255624133193858274157994614376499046607971617268543668165979188136938612605570093080299312810123882618997032543481462940656515525972151745124771463181639129985076004073660625701880772374365666503846184599329343657712487159447146273764844627581639775690183838885552773519016325715234827006571040619431866897293868587899626460984530694907967164068542207934001954105449358983073119107404320474231848223671975491950937234798226958070064452624038444170712407782644508966834170607400703861162814127599625331237105575231092650821374413676716637737547976877870316200897680509802711382610610571622049651169696552271151860385470658969245574563878661068914992240235511558841914149971174812799285261779565427688453153970899128226588811519043733335567008052824503406953432995690992864052674596456109897148620407405897437153780243565097721610216380237019999048887301063833517717001758506178412791601278502481146520443245420116316376114338425488320448526897621361719295822028903091174068206478350211338926265692466000670062053645817511560458621793997471043853137964326202625916973645769463760435613532954869843760299020753770467831963620761087074479507554261629574119315235171278404089389909970638265893618395755167298246712669381732687844965086394358348906962494056493584263513108396512397214347393317677578445863714020496309928911983898847870842347213573316166308565103878137458838753682026353573610970443007180307621947421945039378083255936715272032871677924045118681333124703584968206036838096015698825088785802541739798222173695411446683619331814758943341094248067576982507742356567934870513236768185357152205395816469367577678537139928193165847620671752497801091120914265127113971077694762556882014576831277209327054066077197891631166899279147284316749352977991312984103491157448490483240481454319667751829069827729403381734066222258353770045230522745901703973983016107095073472294822733896539052462534871570814351729137318291999030766353447884007936773812649682021995412296421452974858292475871972458364948607305882094266309359119435574132644264765594726724107471591597731146601671451526265906372659,11180509056218513114613350854048440821199274638341078081533496061350922247527034984684251368574279431449959226025416851494092748685673563911372421438623792743563664478671720163616200754767813165735647929817048158504936535235233462127146790195746123518891056519595225247862607191462502195529212747244366669712876583445391022493904352399498594906062096768543459888061022508875327525906004832834952646588331315045728052760191371885244050169310675861420386385533356202360227211798430143655943529157694303660374163186838314554043123683923969819065033560820619315,[⟨3,1,0,8⟩,⟨3,1,1,9⟩,⟨3,1,2,9⟩,⟨3,1,3,11⟩,⟨3,1,4,10⟩,⟨3,1,5,12⟩,⟨3,1,6,10⟩,⟨3,1,7,11⟩,⟨3,1,8,11⟩,⟨3,1,9,12⟩,⟨3,1,10,11⟩,⟨4,1,0,10⟩,⟨4,1,1,11⟩,⟨4,1,2,11⟩,⟨4,1,3,13⟩,⟨4,1,4,12⟩,⟨4,1,5,14⟩,⟨4,1,6,12⟩,⟨4,1,7,13⟩,⟨4,1,8,13⟩,⟨4,1,9,14⟩,⟨4,1,10,13⟩,⟨5,1,0,12⟩,⟨5,1,1,13⟩,⟨5,1,2,13⟩,⟨5,1,3,15⟩,⟨5,1,4,14⟩,⟨5,1,5,16⟩,⟨5,1,6,14⟩,⟨5,1,7,15⟩,⟨5,1,8,15⟩,⟨5,1,9,16⟩,⟨5,1,10,15⟩]⟩,
⟨0,0,0,0,0,[(1,1,1),(-1,1,1),(-1,-1,-1),(1,-1,-1)],0,0,0,0,0,0,0,0,9786695796666751274692970767113093342577746449294749106750844846106387483075458292189302090650438337820241070378234723500535474707413040276725047944501562473393831506176471400489,11715411927566369935708117967960740746700005472,[⟨0,1,0,4⟩,⟨0,1,1,4⟩,⟨0,1,2,5⟩,⟨0,1,3,9⟩,⟨0,1,4,5⟩,⟨0,1,5,9⟩,⟨0,1,6,6⟩,⟨0,1,7,8⟩,⟨0,1,8,6⟩,⟨0,1,9,8⟩,⟨0,1,10,7⟩]⟩,
⟨1,1,1,0,0,[(1,1,2),(-1,1,1),(1,-1,-1)],1,1,2,2,0,0,0,0,636617670785488573499784455915291067550735562594598233084045349342197655913761220025095107501418505775695751028485038576075395894656832689130390847175039689751903111082937516362815172508054190141486238170202371091152193766780937961956109843778379783966526091283318031629829343226055633566423110191901365164413438165183058998721276103643942971754560658456632,267568274860489798942639867464330781846642594435096416866446464703906809211103201046533120103,[⟨1,2,0,10⟩,⟨1,2,1,10⟩,⟨1,2,2,11⟩,⟨1,2,3,15⟩,⟨1,2,4,11⟩,⟨1,2,5,15⟩,⟨1,2,6,12⟩,⟨1,2,7,14⟩,⟨1,2,8,12⟩,⟨1,2,9,14⟩,⟨1,2,10,13⟩]⟩,
⟨1,-1,1,0,0,[(-1,1,2),(1,1,1),(-1,-1,-1)],-1,1,2,2,0,0,0,0,638671276225660374866168972811514873030586405734107665067623048604678814712998849914273981389222073174020179563082355367235659653086321238496629118443295525700879461444391689144016816312784041971508036294835793586192875312052771380785258352470528069994248255556635702468890184642551572847950448539747155145240474547478423610852803673440102565339775438508074,267600105490407495850293210691836904095878337333758351779475993732203344261614204269870358633,[⟨-1,2,0,10⟩,⟨-1,2,1,10⟩,⟨-1,2,2,11⟩,⟨-1,2,3,15⟩,⟨-1,2,4,11⟩,⟨-1,2,5,15⟩,⟨-1,2,6,12⟩,⟨-1,2,7,14⟩,⟨-1,2,8,12⟩,⟨-1,2,9,14⟩,⟨-1,2,10,13⟩]⟩,
⟨2,1,1,-1,1,[(1,1,2),(-1,1,2)],1,1,2,2,-1,1,2,2,1782007145578263552305758467864213929646760148124948759715944659680777558530584912945452966407380387464542252447293585212975004357989522955794055038100013446091453523546840598250950234246742013442377793674883815977478416904081374312107229280667758582067357622539141504277960426434406968055311648114578253451406463748645682337188687175756083694996871259537170384958935100044586267688856403870141673247642702237942925472674122767981812891461872830754864601892133541036876110392226465663259316982752872867802706238989924069394206346743470579260666288661671530987441965279491600906398172978847271535462043135756603369720758721618978818295288908599424836500937299439183170743205742978768299488852463895639175283446105563240161236247186688491615601589014386612044124516251240784813408853429533737103260135678683358098926373552199244753500452579769243587385771651052125504014659933731703413696230186353490103108658615852034316065881389567966749752921065480853590382419215054909568075385358316113257818047481180157863774245678326840683850652588642958543471565512042240666722059636120395023302360446602314390982081170634231626489222778758161231132741514428129735736677683144938812088086446411063659597238004546781661256520691071136657131221510015587334042930140805206519342099662935835843705705397586808228752573038529690050576508305680710603437219893257488348923042123690153160420326779684155578555004003533050406466495953084122430325555537078257500215,39542610138053836029481736470940492049613892115657970213457452564365391607683869840401392308187933880054362669585882052102858033700550813941861093160161585495657770910071997347680635627103295765434948788522793335478386627381191790229514822746478100786991039230781562100349822458647321616441903202926503014041860422424080685670723470867813390629037042452845505267285991541,[⟨0,2,0,10⟩,⟨0,2,1,10⟩,⟨0,2,2,11⟩,⟨0,2,3,15⟩,⟨0,2,4,11⟩,⟨0,2,5,15⟩,⟨0,2,6,12⟩,⟨0,2,7,14⟩,⟨0,2,8,12⟩,⟨0,2,9,14⟩,⟨0,2,10,13⟩,⟨0,3,0,16⟩,⟨0,3,1,16⟩,⟨0,3,2,17⟩,⟨0,3,3,21⟩,⟨0,3,4,17⟩,⟨0,3,5,21⟩,⟨0,3,6,18⟩,⟨0,3,7,20⟩,⟨0,3,8,18⟩,⟨0,3,9,20⟩,⟨0,3,10,19⟩]⟩,
⟨1,-1,1,0,0,[(0,3,2),(-1,-1,1),(1,1,-1)],0,3,2,3,0,0,0,0,642778487106003977598938006298723621048000456227698263980263951204335048662358098339566937194779030725937952416461140418294857938102097651934943884506584721146503546332812975784777158343777059987758348397384992102143299166978413021896045164367050418395679413112025007415243707432513593119268291293299111250710820473563884264272914707985185712189546891301626,139322667400196810246814662906929322227929802907233217767910433548746262744948036173244047468,[⟨-2,1,0,7⟩,⟨-2,1,1,6⟩,⟨-2,1,2,8⟩,⟨-2,1,3,10⟩,⟨-2,1,4,7⟩,⟨-2,1,5,10⟩,⟨-2,1,6,8⟩,⟨-2,1,7,9⟩,⟨-2,1,8,7⟩,⟨-2,1,9,9⟩,⟨-2,1,10,8⟩]⟩,
⟨2,-1,1,-3,0,[(0,3,2),(-1,-1,2)],0,3,2,3,-1,-1,2,3,849334267520248855818826730566023531627819899218066226486258739274504583276310782624777210447866362080993100231305570781244437925237059257499243896901858263892004250838268591848450221506728161907513714064794226849479581749400627194019945437540434146913993083744304353718031872528095614369667229376281776567199057824802144834673446491353984434141145930257272882979752815802507811722496705174683862675213024576181620048097942417656817421023680593418551912974029004219923274522486708045990258288017525955093059142819540221934040134760724193352595686284080650486888895661169105233484852490089461825431512314880709344253704736107612359415881807948487004529361527684863684963833169815282849768190156670762690241420912597999049370895100845341003787407816183059708906117313576691650966991647348345618275841713289905266012031333050422126366718249289144546671942157940387643808225902158809492923464228774564913995671541399086133129425419412756903939977622220396075446296510539139895104914983993375255592773641679247758283148594870333917899315609808622948221633815776691971846316099938474609352508740643990114143935693900941524189819147852482255637214780125733376008596362768830184501711129930619253325088518387937164319411753227097929559866935870872904319686155762810855839754608315676624959071621194409665923113869283503325884077000019215414706578612390808401848744638052769524260045897787220137413542350989209712855947654810791907018783738247607359430816365361857810061953872859217085249500914319709815616003707244410693753438925943210406594912011362405209546572430590830821250769741454291531537981088822555831253095357005024240869601762946474991456757520173362864959893237172616729556491932137433464674381766001556035711698349232522324169285261432731530830750630980033195577058003670029326186759432722983929192118565887050420521845081902120967639887264353508662411993473079293214267578710129073064548056596003634692229842520344672558757612551414206833892853841909158455803337152389978429953537958735760270382318859868716927152412275587490352126934525356120109172804822669593414560142709892256373480178156796918594680358127837320448620209245472238395362747680815166858766002410234,6238399980643663051522175688946615988052429982368592000862298062808850494046797716358118181686034373181723936261949506314223189529506234628004621808379077877937971556059354354904053248898883083807783084929132691430391839445668275566353102975602874042627969184050159077980329693681496944829777943359928999412224072800772528000195745607045354594679421738683485731285268065914946196282642522182483538250610679923788792523853011202773972732044941976059775049507960462177842249426612552059236751855177887046524933933546131279522340462755555409656354399050440812,[⟨-5,1,0,13⟩,⟨-5,1,1,12⟩,⟨-5,1,2,14⟩,⟨-5,1,3,16⟩,⟨-5,1,4,13⟩,⟨-5,1,5,15⟩,⟨-5,1,6,14⟩,⟨-5,1,7,15⟩,⟨-5,1,8,13⟩,⟨-5,1,9,14⟩,⟨-5,1,10,14⟩,⟨-4,1,0,11⟩,⟨-4,1,1,10⟩,⟨-4,1,2,12⟩,⟨-4,1,3,14⟩,⟨-4,1,4,11⟩,⟨-4,1,5,13⟩,⟨-4,1,6,12⟩,⟨-4,1,7,13⟩,⟨-4,1,8,11⟩,⟨-4,1,9,12⟩,⟨-4,1,10,12⟩,⟨-3,1,0,9⟩,⟨-3,1,1,8⟩,⟨-3,1,2,10⟩,⟨-3,1,3,12⟩,⟨-3,1,4,9⟩,⟨-3,1,5,11⟩,⟨-3,1,6,10⟩,⟨-3,1,7,11⟩,⟨-3,1,8,9⟩,⟨-3,1,9,10⟩,⟨-3,1,10,10⟩]⟩,
⟨1,-1,-1,0,0,[(0,-3,2),(-1,1,1),(1,-1,-1)],0,-3,2,3,0,0,0,0,646885697986347580331707039825748949829038998599511137773232218160276236178805367130738961668011622771770835135984489226690567489323985507870523894542793115400118021194594164343046233449475409804327663886566520790776216360613853879001579183460244062844159328852250201512895197985341378295710430881826844282499301804341533721023881889125514531899315769041660,140404908298381118647984811927224584430409614894853681833970648934854584820383645849764153403,[⟨-2,-1,0,10⟩,⟨-2,-1,1,9⟩,⟨-2,-1,2,9⟩,⟨-2,-1,3,7⟩,⟨-2,-1,4,8⟩,⟨-2,-1,5,6⟩,⟨-2,-1,6,8⟩,⟨-2,-1,7,7⟩,⟨-2,-1,8,7⟩,⟨-2,-1,9,6⟩,⟨-2,-1,10,7⟩]⟩,
⟨2,-3,0,-1,-1,[(-1,1,2),(0,-3,2)],-1,1,2,3,0,-3,2,3,851002900658795516670362733398190225267576795283804014152824905708031112546281570758150616889240134627858106952274507937157719197812655839403240299401610834312283981463143735546430577055982930731284768257184190592013404344122377586633618690429283471782020575513691323299997497784808128098883793599326873075429000258142354143195978452176542790154037623608467638994157708220746117978430120861057923702465390204571150523083286032152826097044019875445901336452118801093602062719242358944274721951063619276024533191394160773979492715068620583423628892419167039134641841865355751452162846277512925176314494126664691338470457641934313631809239842418181708663820016517761044095956097462685018167888590851623255470008006595521925162848775207625196846018070047837543869435920562667164721687996561549488932143235765443230870528430766968941994584222093189802293667785119973661102582418342093935612608701078362813977916865459226675917395056442539428054858690450284159402578707488396622524116591009429135868811551295047650299781374063398128668179557320636868019921196364777098311207088818067982407828519308024840565065009434649577871601873791606737470274796242066010797478675798920921500773682873090916520247090700786938917382098095662525943666548954920334704392422049439641182991860148256098931058493542503407265586654019372333397073328363106997034602324947863344289152076495806549429159665906509672035158127589817313478187201429645545866781719160084477887745082561918248217020423406701407799638454727408310502594939046933726729993509278191192132229988497374870492397319745600744570657709505376169813815521802235875204751106957930962424000662916049256712634665329945510061372984811789898859387850033778790769965279542904977865184415833498104779802601448867815075758046677090906276575168852007931726140076064639058648661158362335693706484724175734108757006052181069247077205828184912341420917458832893938874146904173741532907726667980149238542115770101474670403151334792877745704431351319540403301459984588632250517424485116835904379464226587170721959850472411288166038927765911999837071890069527456744618035229645281935962535888246277571929707836240288771128448402241885888699340153596,6280136619632621081826084210269070396362435483582297448252772137569945112594769835178755556176934837135410544683861576234738478067050245689701109942432703272737538483932651688559769718666693701167006204918647524242597205347952679464257721843405903415778707758360180678286343064058761059534868121870224640465299838944788391620705838307044083730265557037027236454964866606406413564515072959206094884411431630614535609929254809619152437802881897006506917573102458999975543890652965305044420089808032075741908388163966638289197812872684197263780842960352905276,[⟨-5,-1,0,16⟩,⟨-5,-1,1,15⟩,⟨-5,-1,2,15⟩,⟨-5,-1,3,13⟩,⟨-5,-1,4,14⟩,⟨-5,-1,5,12⟩,⟨-5,-1,6,14⟩,⟨-5,-1,7,13⟩,⟨-5,-1,8,13⟩,⟨-5,-1,9,12⟩,⟨-5,-1,10,13⟩,⟨-4,-1,0,14⟩,⟨-4,-1,1,13⟩,⟨-4,-1,2,13⟩,⟨-4,-1,3,11⟩,⟨-4,-1,4,12⟩,⟨-4,-1,5,10⟩,⟨-4,-1,6,12⟩,⟨-4,-1,7,11⟩,⟨-4,-1,8,11⟩,⟨-4,-1,9,10⟩,⟨-4,-1,10,11⟩,⟨-3,-1,0,12⟩,⟨-3,-1,1,11⟩,⟨-3,-1,2,11⟩,⟨-3,-1,3,9⟩,⟨-3,-1,4,10⟩,⟨-3,-1,5,8⟩,⟨-3,-1,6,10⟩,⟨-3,-1,7,9⟩,⟨-3,-1,8,9⟩,⟨-3,-1,9,8⟩,⟨-3,-1,10,9⟩]⟩]

def cfg : GalCert.Cfg 11 := ⟨adj, (0, 0, 6), 6, regsData, 0, 6⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hc : cfg.check = true := by decide +kernel

theorem hV : cfg.vbound 21 = true := by decide +kernel

theorem hball : ∀ n, ball n = GalCert.ball cfg.adj cfg.x0 n
  | 0 => rfl
  | n + 1 => by rw [ball, GalCert.ball, hball n]; rfl

theorem ha (n : ℕ) (hn : 1 ≤ n) : a n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a, hball, hball]
  exact GalCert.Cfg.card_step hc k

theorem hrec : ∀ k, (([(1, 18), (-2, 12), (1, 6)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide) (by decide +kernel)

theorem hgfw : ∀ n < 21 + 2 * cfg.L, ((GalCert.csOf [1, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 1] 18).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 := by
  decide +kernel

theorem hsmall : ∀ n < 18, GalCert.conv a [1, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 1] n = ([1, 5, 9, 15, 20, 23, 27, 24, 21, 15, 10, 6, 2, -1, 0, 0, 0, -1] : List ℤ).getD n 0 := by
  have e : a = fun n => if n = 0 then 1 else (cfg.A n : ℤ) := by
    funext n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rfl
    · rw [if_neg (by omega)]; exact ha n h
  rw [e]
  decide +kernel

end P315045

open PowerSeries OMA.S_oeis_a315045 in
theorem OMA.solution : type_of% @OMA.S_oeis_a315045.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 18 := ⟨n - 18, by omega⟩
    have h := P315045.hrec k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    rw [show k + 18 - 6 = k + 12 by omega,
      show k + 18 - 12 = k + 6 by omega,
      P315045.ha (k + 18) (by omega),
      P315045.ha (k + 12) (by omega),
      P315045.ha (k + 6) (by omega)]
    linarith
  · have hD : (X^12 - 2*X^6 + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : (-X^17 - X^13 + 2*X^12 + 6*X^11 + 10*X^10 + 15*X^9 + 21*X^8 + 24*X^7 + 27*X^6 + 23*X^5 + 20*X^4 + 15*X^3 + 9*X^2 + 5*X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 5, 9, 15, 20, 23, 27, 24, 21, 15, 10, 6, 2, -1, 0, 0, 0, -1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from P315045.hc P315045.hV a P315045.ha _ _ 18 (by decide) (by decide) P315045.hgfw P315045.hsmall
