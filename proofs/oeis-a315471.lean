import OMAStatements.S_oeis_a315471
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


namespace P315471
open OMA.S_oeis_a315471

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 6) := [
⟨0,0,0,0,0,[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)],0,0,0,0,0,0,0,0,190510524715447310963565706550870762981366243885161505751675685215670846683356227195749525231854408063522839,153476912417509640374304,[⟨0,0,0,3⟩,⟨0,0,1,2⟩,⟨0,0,2,2⟩,⟨0,0,3,1⟩,⟨0,0,4,0⟩,⟨0,0,5,1⟩]⟩,
⟨1,-2,-1,0,0,[(1,-2,0),(-1,2,0),(-2,-1,5)],-2,-1,5,5,0,0,0,0,469072984093389974322077401229307937176437283700321367773423138736527993936427065771975420966623429731345689958109112453675942158425876130727039331796965336423729260638251971491266786789113115570231962861438207286295,46402364393724416731516796203999089825560143905,[⟨-2,-1,0,9⟩,⟨-2,-1,1,4⟩,⟨-2,-1,2,8⟩,⟨-2,-1,3,5⟩,⟨-2,-1,4,6⟩,⟨-2,-1,5,7⟩]⟩,
⟨1,2,-1,0,0,[(1,2,0),(-1,-2,0),(2,-1,5)],2,-1,5,5,0,0,0,0,474464628534349883704998934178056129057820973285046320189148136193416716375567445209036275775848403832816527432704984393481999712317815879540331228353863933921158143226441180159949780320765625991521827454457809493015,46413516516632152774624088653380288131727902754,[⟨2,-1,0,9⟩,⟨2,-1,1,5⟩,⟨2,-1,2,8⟩,⟨2,-1,3,6⟩,⟨2,-1,4,6⟩,⟨2,-1,5,7⟩]⟩,
⟨1,6,0,0,0,[(0,1,0),(0,-1,0),(1,0,1)],1,0,1,6,0,0,0,0,2284460468625222017020183621018563493354928068001505180126776257708829335336284432203229708201194494010631395606619930278768274223933614142538358461310668837936397398501449188262728631408997038091674962385449851725109546100925977454990993532023736445743825391327784796839760585516352299412390958494777649925244425200815058387491449213520638015620244148647504292951190407886611219460243853485162379562150704680951827072762314633363451256034169027077574234172799834048306489078443034945830789893582135693742837799454378507068881625256487699700880867254275226970822931959561189154649722550034576510051112286349967727816902091836487121535125441480219080542502598619307959969962612982563667318154769107242190005900725986034413271526719831126512456796539416010603207235203932978957396179639725394019636552831248218007041481533182729562447418576771880295614701374381970671486610064765022671519588286883473802554889451016414831531478551131944527613558859060656865228983219676278135912018232102422447341928264264176772994937100340398556532502308871333686248168354533034198557420834598453587745675918314819519320008815591339510901076730253755931189485911529619590206853700350600459144157241025376039455834422669569595931495741045970972257485931488284412880429052592601015283616544357730956010153725968590889175,396202933636710682453186220297651026874616037067733261755162247589177533441904227396595697560707549982731885918451941764749460459462031517995822236195210022271645142997661058921682784150394733218218856306482778619104500724613571279944717215738986772377391779856445459187831527991331,[⟨1,0,0,3⟩,⟨1,0,1,3⟩,⟨1,0,2,2⟩,⟨1,0,3,2⟩,⟨1,0,4,1⟩,⟨1,0,5,2⟩,⟨2,0,0,4⟩,⟨2,0,1,4⟩,⟨2,0,2,3⟩,⟨2,0,3,3⟩,⟨2,0,4,2⟩,⟨2,0,5,3⟩,⟨3,0,0,5⟩,⟨3,0,1,5⟩,⟨3,0,2,4⟩,⟨3,0,3,4⟩,⟨3,0,4,3⟩,⟨3,0,5,4⟩,⟨4,0,0,6⟩,⟨4,0,1,6⟩,⟨4,0,2,5⟩,⟨4,0,3,5⟩,⟨4,0,4,4⟩,⟨4,0,5,5⟩,⟨5,0,0,7⟩,⟨5,0,1,7⟩,⟨5,0,2,6⟩,⟨5,0,3,6⟩,⟨5,0,4,5⟩,⟨5,0,5,6⟩,⟨6,0,0,8⟩,⟨6,0,1,8⟩,⟨6,0,2,7⟩,⟨6,0,3,7⟩,⟨6,0,4,6⟩,⟨6,0,5,7⟩]⟩,
⟨1,2,1,0,0,[(-1,2,0),(1,-2,0),(2,1,5)],2,1,5,5,0,0,0,0,479856272975309793092596973220577219813762445467158542859747793545049678253597727974667942966383644597348544313295054369364600079473836897851489082789925887544249472079646513486067060828146040994316681370865022034963,61312232784035516213263732351905497996318683155,[⟨2,1,0,4⟩,⟨2,1,1,8⟩,⟨2,1,2,5⟩,⟨2,1,3,7⟩,⟨2,1,4,6⟩,⟨2,1,5,6⟩]⟩,
⟨1,-2,1,0,0,[(-1,-2,0),(1,2,0),(-2,1,5)],-2,1,5,5,0,0,0,0,485247917416269702475518506170984180543806311987048831691086073529804668321785799445971631420251754610644598242276351102826870449401620374683260628350885115363352607513345811759578205170812428362355114167667006958806,11887748509278057549573278620371974973625165942,[⟨-2,1,0,4⟩,⟨-2,1,1,8⟩,⟨-2,1,2,5⟩,⟨-2,1,3,7⟩,⟨-2,1,4,6⟩,⟨-2,1,5,5⟩]⟩,
⟨1,-6,0,0,0,[(0,-1,0),(0,1,0),(-1,0,1)],-1,0,1,6,0,0,0,0,12936103407052254369207910354234427048767714828731516164819198262824085872849959193142279835958560196750052672187744860281585488423530256106408806369294810764236140322168064802416561238411096070174651977808379780899506880609285626553500421005289842682658742876421780807411496374023622640143755443976053494009774738955921063437043651038897733111366703016788425038799955929508660462827846627639662530646463309595105495323848521636833423087407720270120304759130828976129478141537683076625841275193510528875940148492869460205755440240571750029759058454837456586255207338880983078939219615995064503524694136228499916038695813636258380523937497902984433866171075791086816806474134329776987791425203249036866787924671773247749355343200075284902812823825911389251506465174571267315686675834674564802192337893736398391813812172028393158747150746183123835661641997370912393206202767649298262786527437785712042174649523508441265922359228811552180324102228906535147549609240221779623382835968950135247118081917826188702935286417060436876798259820536956742636577393575333192961184663069694910164886596045182342875638900567143063265571866548944142291299358474967070695987523325738307574149208535417101650904614582455880521500077310252675892437384058302007776258291775756231605421403390864728638292864141722371780625,177429700009983115085152200075884915393276858210709408242714753132984125944944254061970929577626484902874982565378835866557701061517573992153244791199367279645294404583855539220326235375447916465591317350682478583550746495159817389104245886897111985673469747549517142860865625966630,[⟨-1,0,0,3⟩,⟨-1,0,1,2⟩,⟨-1,0,2,2⟩,⟨-1,0,3,1⟩,⟨-1,0,4,1⟩,⟨-1,0,5,1⟩,⟨-2,0,0,4⟩,⟨-2,0,1,3⟩,⟨-2,0,2,3⟩,⟨-2,0,3,2⟩,⟨-2,0,4,2⟩,⟨-2,0,5,2⟩,⟨-3,0,0,5⟩,⟨-3,0,1,4⟩,⟨-3,0,2,4⟩,⟨-3,0,3,3⟩,⟨-3,0,4,3⟩,⟨-3,0,5,3⟩,⟨-4,0,0,6⟩,⟨-4,0,1,5⟩,⟨-4,0,2,5⟩,⟨-4,0,3,4⟩,⟨-4,0,4,4⟩,⟨-4,0,5,4⟩,⟨-5,0,0,7⟩,⟨-5,0,1,6⟩,⟨-5,0,2,6⟩,⟨-5,0,3,5⟩,⟨-5,0,4,5⟩,⟨-5,0,5,5⟩,⟨-6,0,0,8⟩,⟨-6,0,1,7⟩,⟨-6,0,2,7⟩,⟨-6,0,3,6⟩,⟨-6,0,4,6⟩,⟨-6,0,5,6⟩]⟩,
⟨2,-2,-1,2,-1,[(-1,-2,1),(1,-2,1)],-1,-2,1,4,1,-2,1,4,153149848366218586208768057809670880076923944549225878486470376383632680674256662061275236782942097168808911731154653257918830749370506344452648465344442155763915189968219895906300202886507045955025172115013205126003861586930251787475121561206174375247803058996205073181764441366810297890565951888505356368472662649702411586569017307892763057095131905413063305494934057649888386407081657342152346507764366596795587710959352700095868002382482018450034101650285758254902922662200855348745383863493972046968557113140594436424443048187254633951551382141093906979943225010020115951297968079708466866628017137374878923557963727608885413762657507377172881661616771276545793273819763121830320801003140417807786097047958209693205643912017248916939020483889727084358033500016998804488658669429969486438933456459054077484514576101275022569144032874825403553290947134842935373368727588466266256599045792123455551566829630376796824512644696635023243315818098842088832183076722145820695902491026195833642697910428525815789260661827882154864697421482162123680477186191928170197522266925740734534945182145286581515692319463773390747838162219326263866581393130146377069867523732569731184158988554068774602766478662655449245701029242031876704293629370822930027526472017418747779810108045904932196194208527983051900348774634510165514440897339831399788049463123353975408403085046486521094283041283175628352974273851642740426000076058234429802417458263268519458696998057064470198447877052475105259118215834392690504564806341821499968405630896164134088031067751417305206128146288641366094682743947812271393588352236129971397839520810651255105872184832445959096648444438114669952859626325980738437180052496788109486665757535727395639858082664496919416626391,2635999788576100188692007004980874567789111842663634893858696773046962247908537130554506671469452698841213501067662656879574759364943605206341987417484800407545936413972696464684094614987402059594509684353760645883057176729354544437358722072562214576768426345771992109359034252583752812095615786765467450193266548669869159309519057871905275484480141860093332810567793185712167,[⟨-1,-1,0,9⟩,⟨-1,-1,1,4⟩,⟨-1,-1,2,8⟩,⟨-1,-1,3,5⟩,⟨-1,-1,4,6⟩,⟨-1,-1,5,7⟩,⟨0,-2,0,15⟩,⟨0,-2,1,10⟩,⟨0,-2,2,14⟩,⟨0,-2,3,11⟩,⟨0,-2,4,12⟩,⟨0,-2,5,13⟩,⟨0,-1,0,9⟩,⟨0,-1,1,4⟩,⟨0,-1,2,8⟩,⟨0,-1,3,5⟩,⟨0,-1,4,6⟩,⟨0,-1,5,7⟩,⟨1,-1,0,9⟩,⟨1,-1,1,4⟩,⟨1,-1,2,8⟩,⟨1,-1,3,5⟩,⟨1,-1,4,6⟩,⟨1,-1,5,7⟩]⟩,
⟨2,2,-1,6,0,[(0,-6,1),(1,2,1)],0,-6,1,6,1,2,1,6,68197675993229831341535484109299332925374609095243113706109227932516136037308713952135689165323676307186603528943484878024814614125917342119547801387358607591178042568594000159620471691848336123681574705577457472052724286553347288392906472463684796986847696042832654126080739059865976500501381329995072318869768814857623292621067718506997990261430366942182989962213410965157802358880231512087740995505471876252104417193860255548216844456545467664097998223477286021595738100891722206072895866308836306934424963415840371884418336332162407121473240355766101475649859087378467416376471247007764794199956631685069702526319419663860035095857845727632483732478822227969544722961837134314097394727063766204835005097659355906134838371958696372721212845647503500451737405067639638630855918167247665173897664427379371559234430423361997720635053764349674247847832707815436305962843804000035644751731844899439367657361622514406911030378239248215133928932720901990741408877019546246425922531543447945615708131398177742795537154815685115711240145751453177511744523648124581457339148278909052900793768506029312296732061366916109248341606356315145779279209393857651321964902317924434086545000797707688379812867349565038597268676252209328293475398727110734065160128510579552268393143165388696717638794743889942027618071878599914704790274056594770676956126835204242549729931728287389612258779789269488264478410283578830812799263395601140993991132311274057656560258514838564743792331575693009458722386459880844256443078700087702643393428932275296805684620228131378380491147764150965508361773551401890560259896673883269053563761443994717896190455806723168484627897395347612228171930406974968574193041875388990429813500818542841000443741790602772437725520536615436440145665572269965342792019973825508030285674332649776188206080098591657733022342775776622820154871395625524857105356600781205121672670363946828711653830994614802705054632349286609576120134056636422946632368457028270455354709124920523985701791061725096558580353462180296212762289644428510820728894729239930141666787045503208622864734566442698518650290744701304190326673112521040760080713108448870713696909046248894609384469177072210122832349588210221922071417187386745784259151790662130454588201822305637470142257210552644365414660222433198780510392255790115718067266317410419715624618776656604629012202450808551179978698836587200781543970150253069778342854994902736105877476267674408503054781637606203876353001238774468131048040390749237940996718381889060952743269571025036473920325679186682987551091683569639587238704936364955935710650074938150478760074455,230346766271294202020949241620922655053305484075147989121949665071829509627001890164334407838168613166852069186001119758235557032922623013121466813377867183216434066868959071025905995242676537959900254612099894982218917139784033132029753517960692870738236983425413142154556213295814892029947602345254745807854406499757944198571690875649996795280377436073074207205717079880500316071331389186794105470361254497452766698856955827203626744592688995897350995402474044943918534027187883125311300705553675104607926619193321085825749259078492176072808369628380966584387624,[⟨3,-1,0,9⟩,⟨3,-1,1,6⟩,⟨3,-1,2,8⟩,⟨3,-1,3,7⟩,⟨3,-1,4,7⟩,⟨3,-1,5,8⟩,⟨4,-1,0,10⟩,⟨4,-1,1,7⟩,⟨4,-1,2,9⟩,⟨4,-1,3,8⟩,⟨4,-1,4,8⟩,⟨4,-1,5,9⟩,⟨5,-1,0,11⟩,⟨5,-1,1,8⟩,⟨5,-1,2,10⟩,⟨5,-1,3,9⟩,⟨5,-1,4,9⟩,⟨5,-1,5,10⟩,⟨6,-1,0,12⟩,⟨6,-1,1,9⟩,⟨6,-1,2,11⟩,⟨6,-1,3,10⟩,⟨6,-1,4,10⟩,⟨6,-1,5,11⟩,⟨7,-1,0,13⟩,⟨7,-1,1,10⟩,⟨7,-1,2,12⟩,⟨7,-1,3,11⟩,⟨7,-1,4,11⟩,⟨7,-1,5,12⟩,⟨8,-1,0,14⟩,⟨8,-1,1,11⟩,⟨8,-1,2,13⟩,⟨8,-1,3,12⟩,⟨8,-1,4,12⟩,⟨8,-1,5,13⟩]⟩,
⟨2,6,0,2,1,[(1,-2,1),(0,6,1)],1,-2,1,6,0,6,1,6,68972649584062116667575637735403553599760325751122528466946515845464169280249819644515919635241471126896469629601969227775833014109430214836454155682328010127433581673034952308988406274566212796409376185756155384957117641199624412344880555842361564731076439525221954063402385063958061539238511355459608524582081230155784184763375697962370976639825230773243051092428390633428413070193939565969071345189265210653667616582998722858871964007532487546673833507882297835937483124137973166971908789073883530577223573345455229459327744991470940019125157433008336062434093358598271365531997007943605881842382022379192628292015914104148804030412878504039523432096474129948478388550599674041669315881686499444033589852143558479428406782240987330125488461597413194645152251516662368940921974446082375444056821481824870827946108008789480166043200972409178092693787293017312585021693245163090720288177291948574219549634441154571718724611446447336647459862089366895303049017803995747268767842548051092216130101269767740077444593799840843514165566796617958306268368546321317292100754984502578395560838497365109441062022608451486453968961949945036404490110838788189877385083272822498318623236078640226242499862010636558564232011357783828891032409145998790385691318282749495118532945596094642117390448831940696966478194276375964739976046084376602599590093301865078888875275673738089173030857253439180637650542101328382974585336000584712161644623200044023781377076455480013262244854520286030352905616199167958739805784456299966116409117458930103620867994316598504677189889525428914261145944693127982746839229410916696177538275824332476549922208978530694055478524310245689095230892009004392543982208708921090228220681516499084431223268151033290927538621220339002288383302870093422637851010376892640792997223731795169394743280659306435347204327134446294309813073715271002107954932321143689444183789779773457474043508847977480315310168387254172996988215088239424977220369356722264006173755046179095986467584427094441801330489982742520936610940905418565304233622484672271740955047569404300550368127328251208173618913785705953101723296342813169553045069944524158977391968628805413526302378118599251970442632033800140159602980070245442979033679319717530800122167242403043328601608173328183215106017405459314211665727391040795256761474928181241651213849811998896492877023169661813444538131223509788952390560341212174058306058325888275983618682274864823581175872655993131292727417149076364656611667524756368911253682565195311437457593069274529701734205830975072377931369111381910207678598204737789506053476308085797060414131315,230387958468409965147706509079878022356536424658091108310419634918325855038174364853174442496884928113658406806183382998734599554374475849702721473461448809153174454310844292732009771456356801545970990856322670790590389046322647615521652824371062997454110892869687697228100548620729657585114186586701600969250223927762897525398758783581864275409678120331330189977815642666667197301003993495651715100560679496136360465021790850303580635679088120302908259775116650022444043867341193362360777655902012558965559392672725459841933757366509876925273184300231241977720947,[⟨3,1,0,5⟩,⟨3,1,1,9⟩,⟨3,1,2,6⟩,⟨3,1,3,8⟩,⟨3,1,4,7⟩,⟨3,1,5,7⟩,⟨4,1,0,6⟩,⟨4,1,1,10⟩,⟨4,1,2,7⟩,⟨4,1,3,9⟩,⟨4,1,4,8⟩,⟨4,1,5,8⟩,⟨5,1,0,7⟩,⟨5,1,1,11⟩,⟨5,1,2,8⟩,⟨5,1,3,10⟩,⟨5,1,4,9⟩,⟨5,1,5,9⟩,⟨6,1,0,8⟩,⟨6,1,1,12⟩,⟨6,1,2,9⟩,⟨6,1,3,11⟩,⟨6,1,4,10⟩,⟨6,1,5,10⟩,⟨7,1,0,9⟩,⟨7,1,1,13⟩,⟨7,1,2,10⟩,⟨7,1,3,12⟩,⟨7,1,4,11⟩,⟨7,1,5,11⟩,⟨8,1,0,10⟩,⟨8,1,1,14⟩,⟨8,1,2,11⟩,⟨8,1,3,13⟩,⟨8,1,4,12⟩,⟨8,1,5,12⟩]⟩,
⟨2,2,1,-2,1,[(1,2,1),(-1,2,1)],1,2,1,4,-1,2,1,4,236128391288429979761791890351462088717793197020445086611497103060376035939647645659730488176184937809192237270292945679944071976062937070297402317362696530333042574397334522310427081878038430846279012738835024053082946968570286791978264049716352589682064019607400099385884572298588477843512644435123779089286546719923862996627289605556431286201762079986328252835630870445009542487240425720056572913723621485088672082259140518563188512112349803153651168581141998848509435473800165384942179673376442011051059147506477150907488174404478519902928520823884690912198739263781620555526087499501278808217568642712810538832253752364862956606313735591959719309157317101834353727574834289356696794699134955474053849258831731755218256775476343608763977770806823022664818338179545698319073669974766338472142746923521421282424805178076846165825279696182917934284477076257574790618172171248729426224972190184673123804343978630635504084901352170752330356067322462281691145145810563699140167768887050416705016963618100485979797141083582694124690131803138109758249633437271076356940810921091206138964843944823195675417505469448834772477426512494333783352892930395552275261935892990704067287627103075313420576066548372101267706771677277082133273470184997042999874683031422332786135516989088222642523948863379011160469151712020235313695357045201517754811189405913867320399500136534834547214053715298365001379062165741501131682527329104158330505293564208035425798181080447573915423448925146713240649339995355300441007774769101807470849823884219847093338118585173124827456982767273809371925757616366288445652053529724471408801508483722645863504340182401108949899069445602903991506845104175574469544407839911813502006264793348827547693478237741484749219958,2012945293094476634581935715723145748961221350449299890364860293956257802184424416975922181518203042150968897598750679900761165527204304278699495773720179387760741369188391609001558061754378205529370565633821835174301171269070373777855281166126726274694874140094078655738503588413550347781459679470793498714589203086568168305225478043394202580238553715972174647887714373814294,[⟨-1,1,0,3⟩,⟨-1,1,1,8⟩,⟨-1,1,2,4⟩,⟨-1,1,3,7⟩,⟨-1,1,4,6⟩,⟨-1,1,5,5⟩,⟨0,1,0,3⟩,⟨0,1,1,8⟩,⟨0,1,2,4⟩,⟨0,1,3,7⟩,⟨0,1,4,6⟩,⟨0,1,5,5⟩,⟨0,2,0,9⟩,⟨0,2,1,14⟩,⟨0,2,2,10⟩,⟨0,2,3,13⟩,⟨0,2,4,12⟩,⟨0,2,5,11⟩,⟨1,1,0,3⟩,⟨1,1,1,8⟩,⟨1,1,2,4⟩,⟨1,1,3,7⟩,⟨1,1,4,6⟩,⟨1,1,5,5⟩]⟩,
⟨2,-2,1,-6,0,[(0,6,1),(-1,-2,1)],0,6,1,6,-1,-2,1,6,70522592331296459502612507795186682715549304921556538231176813551328665007737971267152134341961980056997984980952489470319240463979350303148578499412169418050177332548200438716705022611659991567987946905946338486168941500452254204220536838005692892202241535982230531393628791303676820196192887725443805513814589342543743131135227871377653170315800227679279026260030457670182194292777807789397367281128922200907613949885843316256771192216527673522721153176737719085525537415388173873545767902262837314109704682907001659020049808347608894072307311284869487208920108002266906568625341379824432319922732519480566982502367629684411058421543687299477853729980202252165866798527905071814676218259551622706287721779626916200449673573354715358255074911968772484129925135665522066002886790017263255773632972797662572000031193393922268174093486342477854469543602701848791609300005429912743228824167157611727553690079487256035848186771343346924223649875224278944272414965829491492625988561485785358705396331792747010388698088959932142728108059449504207350909208074216520178385075880105607016134053932707540162135397959360287197169966933974312725697127557411178027628919357813591713462281240401797139106418937079240700602598721561589991043646438499267989739542615448901416486005302701338992811576148956877646909564006928707276209303209051800909059361527735225960550513492844344053463385203010769994686745787936394673713206871586776566839823891584741494680294356859932872287011287387442264767738640391560958846827721339537030320515978959853852050215855259188623194528995586474228165086731212083604857202574509163437299897491242399703712135300380579258213161208211898207855490701162392497735142088174972699756735849632728331110534332007872329696058610544703415261493084199291514581368445643410595216070684392893938817543148355432560744240297822979178200564086106696663207751115578765678604925014447231781451061310730887994407759991559826708377588598555971696707252796800161291501523041637242698059018186565954903571233598857977878750060127453736243860193820708247992197218349110220134708584477843443130040632514764889244436032632533259814011728166493607971425112524637175189525437341083205908010402008223577967078518372573722276048187938577448633123490508920075734350497816831331820509577139118911002631835691239210841756240846862275610992420047584537661829618437433688527309260029310065533075389683722317906541917484764823871735988238969708329075275235772220983395008647188732308629870670519259162768997910134044895535444498828755388021079762796793440181569231620726804228757956221710245119950453714382185568726230,43952074318826251391538111454543326761150247336733121610997834301505883196742150367851181680422963091691911000201043539529227164484298345596902181348888856208163334713547822169612547160468866312897576191754164646550238088419566395734464727220120458127608010849572969525217753084763556896330471265458435122705903636460901493867688465721489242065977004868254385679235852219286471613627353198920375120303857785462149707569767650520059077750129261099117260776093705556932836553588278105955857085864063890657676245341389423795017717400414247517955256732564360074061942,[⟨-8,1,0,10⟩,⟨-8,1,1,13⟩,⟨-8,1,2,11⟩,⟨-8,1,3,12⟩,⟨-8,1,4,12⟩,⟨-8,1,5,11⟩,⟨-7,1,0,9⟩,⟨-7,1,1,12⟩,⟨-7,1,2,10⟩,⟨-7,1,3,11⟩,⟨-7,1,4,11⟩,⟨-7,1,5,10⟩,⟨-6,1,0,8⟩,⟨-6,1,1,11⟩,⟨-6,1,2,9⟩,⟨-6,1,3,10⟩,⟨-6,1,4,10⟩,⟨-6,1,5,9⟩,⟨-5,1,0,7⟩,⟨-5,1,1,10⟩,⟨-5,1,2,8⟩,⟨-5,1,3,9⟩,⟨-5,1,4,9⟩,⟨-5,1,5,8⟩,⟨-4,1,0,6⟩,⟨-4,1,1,9⟩,⟨-4,1,2,7⟩,⟨-4,1,3,8⟩,⟨-4,1,4,8⟩,⟨-4,1,5,7⟩,⟨-3,1,0,5⟩,⟨-3,1,1,8⟩,⟨-3,1,2,6⟩,⟨-3,1,3,7⟩,⟨-3,1,4,7⟩,⟨-3,1,5,6⟩]⟩,
⟨2,-6,0,-2,-1,[(-1,2,1),(0,-6,1)],-1,2,1,6,0,-6,1,6,71289253566803699339758106721143389840076666348433814242444233088082564558626301749540649062518134564490040490934355581842616928775359905414030753694092718187042031560347475094613217693001241143889497979793129072157345108479507879069028140709079188673936234830009979870932670581646865917359043601771798512645800158561948176609914544300393561718539824504627867049001331674496167633196165571397171118827766963679838466466292925652157378831191901693067737281654923947454509118027902608444332083439985727903080482715740557970464433623302804721737712386409702211788929361841834306834967555477328118866247883673005945578233511843427670712122020276450682857598065869038764956365524317808002232871064394265584704620159601162263398968795930190907301949722139486680352368585396337482880476830095925231118623230725022564203632371970199024646746580770319949594736205576500929537972262454426391847195311720278499641166995268495369798321512385049553633484919149632557171572675848341571741615546853367264589068512071723452786036539767309547662894701108623471382929283318871150234544064229813469731461878289814270370753058098692508902013482301374284729685478289043263613398932604160373811290371143723241982537923857099041055346552022046343549564591330563424347163074947816582997625795978556459632494367491748891748826481303579987256986051557961645786425241646537676000253908773572404371407861779754925584311435747446585092934580575291999373315111771838268276162119919841177098405730500045469795007642691275519133787291086989489584453381494219484468752209948166238705122308930445365179241634328780626305082581576109954692763165715235768167623791668058478367098151743680688442416078509707007093527644648910763895325800545552254126895760682798206719977667951887701969154628718863941535896020926098570401875956537621047946101157181214679135828920625355689386734069994015078242686170110850145416495899044578371887370149936899118101576641157152701993939516624195963636628236043663347653426987661942185200390602104450358574992139768145801607212993837942456120226903347406894630396310871711922091551302062371106068228005518178697844773964408804450775875644619930113969816050420475979479674903843624729475198513950154583006942251429904876092199409751052146469152407385973158178290782795680551800155399064976815621388659918521389168380281839296785641320302426559174501600617963892493282229542969937873991060780179313798105115739823031648335398509585817312609717722629839218460368323758895500045562007983382510851123293082654470765833286313308239191736229879958335923310984435784364004806971241818471621979412220860216541048956,87492171368823665065763597230679365854552720304369763923288185281730420303896165002171793757359383358516901433090175876220499072563298893339707351881325084233976271780566795021982504217037481780155472682793993019719973333808503898821787225861149873372754662189887725212080249969876645412027284174732751870476860407214286118196730295752647324293489027370152262382506861934154558959369427055627465599184791685339214851464518141417978643013180228714503230784619555563533181975149619712682449465509391741455983226759303964168942900570574769977518554701719728847947820,[⟨-8,-1,0,14⟩,⟨-8,-1,1,10⟩,⟨-8,-1,2,13⟩,⟨-8,-1,3,11⟩,⟨-8,-1,4,12⟩,⟨-8,-1,5,12⟩,⟨-7,-1,0,13⟩,⟨-7,-1,1,9⟩,⟨-7,-1,2,12⟩,⟨-7,-1,3,10⟩,⟨-7,-1,4,11⟩,⟨-7,-1,5,11⟩,⟨-6,-1,0,12⟩,⟨-6,-1,1,8⟩,⟨-6,-1,2,11⟩,⟨-6,-1,3,9⟩,⟨-6,-1,4,10⟩,⟨-6,-1,5,10⟩,⟨-5,-1,0,11⟩,⟨-5,-1,1,7⟩,⟨-5,-1,2,10⟩,⟨-5,-1,3,8⟩,⟨-5,-1,4,9⟩,⟨-5,-1,5,9⟩,⟨-4,-1,0,10⟩,⟨-4,-1,1,6⟩,⟨-4,-1,2,9⟩,⟨-4,-1,3,7⟩,⟨-4,-1,4,8⟩,⟨-4,-1,5,8⟩,⟨-3,-1,0,9⟩,⟨-3,-1,1,5⟩,⟨-3,-1,2,8⟩,⟨-3,-1,3,6⟩,⟨-3,-1,4,7⟩,⟨-3,-1,5,7⟩]⟩]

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

theorem hrec : ∀ k, (([(1, 7), (-2, 6), (2, 5), (-2, 4), (2, 3), (-2, 2), (1, 1)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide) (by decide +kernel)

theorem hgfw : ∀ n < 15 + 2 * cfg.L, ((GalCert.csOf [1, -2, 2, -2, 2, -2, 1]).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 := by
  decide +kernel

theorem hsmall : ∀ n < 7, GalCert.conv a [1, -2, 2, -2, 2, -2, 1] n = ([1, 4, 1, 4, 1, 4, 1] : List ℤ).getD n 0 := by
  have e : a = fun n => if n = 0 then 1 else (cfg.A n : ℤ) := by
    funext n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rfl
    · rw [if_neg (by omega)]; exact ha n h
  rw [e]
  decide +kernel

end P315471

open PowerSeries OMA.S_oeis_a315471 in
theorem OMA.solution : type_of% @OMA.S_oeis_a315471.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
    have h := P315471.hrec k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    rw [show k + 7 - 1 = k + 6 by omega,
      show k + 7 - 2 = k + 5 by omega,
      show k + 7 - 3 = k + 4 by omega,
      show k + 7 - 4 = k + 3 by omega,
      show k + 7 - 5 = k + 2 by omega,
      show k + 7 - 6 = k + 1 by omega,
      P315471.ha (k + 7) (by omega),
      P315471.ha (k + 6) (by omega),
      P315471.ha (k + 5) (by omega),
      P315471.ha (k + 4) (by omega),
      P315471.ha (k + 3) (by omega),
      P315471.ha (k + 2) (by omega),
      P315471.ha (k + 1) (by omega)]
    linarith
  · have hD : ((X - 1)^2*(X^2 - X + 1)*(X^2 + X + 1) : PowerSeries ℤ) = GalCert.polyOf [1, -2, 2, -2, 2, -2, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : (X^6 + 4*X^5 + X^4 + 4*X^3 + X^2 + 4*X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 4, 1, 4, 1, 4, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from P315471.hc P315471.hV a P315471.ha _ _ 7 (by decide) (by decide) P315471.hgfw P315471.hsmall
