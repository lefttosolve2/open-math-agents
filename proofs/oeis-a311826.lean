import OMAStatements.S_oeis_a311826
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
    (Nat.add (Nat.mul (Nat.add (Nat.mul b 5) e) (ncases R.kind)) c))) 1023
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
  let pk := Nat.land (Nat.shiftRight R.predN (Nat.mul 13
    (Nat.add (Nat.mul b (ncases R.kind)) c))) 8191
  let r2 := Nat.land pk 31
  let b2 := Nat.land (Nat.shiftRight pk 5) 31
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

namespace GalCert

def csOfS (l : List ℤ) (s : ℕ) : List (ℤ × ℕ) :=
  (List.range l.length).map fun i => (l.getD i 0, l.length - i + s)

theorem csOfS_pos (l : List ℤ) (s : ℕ) : ∀ p ∈ csOfS l s, 1 ≤ p.2 := by
  intro p hp
  unfold csOfS at hp
  rw [List.mem_map] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  rw [List.mem_range] at hi
  simp only
  omega

namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

theorem gf_from2 (hc : C.check = true) {V : ℕ} (hV : C.vbound V = true) (a : ℕ → ℤ)
    (ha : ∀ n, 1 ≤ n → a n = C.A n) (dl pl : List ℤ) (s M : ℕ) (hM : dl.length + s ≤ M)
    (hP : pl.length ≤ M)
    (hw : ∀ n < V + 2 * C.L, ((csOfS dl s).map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = 0)
    (hsmall : ∀ n < M, conv a dl n = pl.getD n 0) :
    PowerSeries.mk a * polyOf dl = polyOf pl := by
  apply gf_of_conv
  intro n
  rcases Nat.lt_or_ge n M with h | h
  · exact hsmall n h
  · obtain ⟨k, rfl⟩ : ∃ k, n = (k + s) + dl.length := ⟨n - s - dl.length, by omega⟩
    rw [List.getD_eq_default _ _ (by omega), conv_cs]
    have hz := lin_zero hc hV (csOfS dl s) (csOfS_pos dl s) hw k
    unfold csOfS at hz
    rw [List.map_map] at hz
    refine Eq.trans ?_ hz
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    simp only [Function.comp_apply]
    rw [ha _ (by omega), show k + s + dl.length - i = k + (dl.length - i + s) by omega]

end Cfg
end GalCert


namespace P311826
open OMA.S_oeis_a311826

def tg (n : ℕ) : GalCert.Tgt := ⟨n % 29, n / 29 % 32, n / 928 % 2, n / 1856 % 2, n / 3712 % 3, n / 11136 % 2, n / 22272 % 2, n / 44544 % 3, n / 133632⟩

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 16) := [
⟨0,0,0,0,0,[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)],0,0,0,0,0,0,0,0,2482838750014757928113006522213918863688838750802780327476138465443894656588788285586920758822861976285516225054783192278899320279858455191472150373813292068209671012667085804434431069559015950020206756359591498589246432108067094484103276,115720923150519700205997881755865753930430793197335107110176876,[⟨0,0,0,5⟩,⟨0,0,1,4⟩,⟨0,0,2,3⟩,⟨0,0,3,4⟩,⟨0,0,4,4⟩,⟨0,0,5,3⟩,⟨0,0,6,2⟩,⟨0,0,7,1⟩,⟨0,0,8,2⟩,⟨0,0,9,3⟩,⟨0,0,10,2⟩,⟨0,0,11,3⟩,⟨0,0,12,0⟩,⟨0,0,13,1⟩,⟨0,0,14,2⟩,⟨0,0,15,3⟩]⟩,
⟨1,0,-1,0,0,[(1,0,0),(-1,0,0),(0,-1,2)],0,-1,2,1,0,0,0,0,16496916251930483707162871882039949784943804486016951078325899262568439894045473272366216941263238237058300334011373167829064895522495895223901395427100678974072974272591336115802181047114375173599907876029212800538446702789237095622776959181037357798065700628414290121343890939999162076521616143743826841080895769252000280070174820527056388177633347763112528274427454956262421250981068370733901645781787837338482643824101205279819844434184827831137383479950572124194830676092,28449537855599958714768718352944673511669042239078244184464309115007943156969974334946758665734709034700907824668659556518012,[⟨0,-2,0,17⟩,⟨0,-2,1,17⟩,⟨0,-2,2,16⟩,⟨0,-2,3,15⟩,⟨0,-2,4,16⟩,⟨0,-2,5,15⟩,⟨0,-2,6,15⟩,⟨0,-2,7,12⟩,⟨0,-2,8,12⟩,⟨0,-2,9,14⟩,⟨0,-2,10,14⟩,⟨0,-2,11,11⟩,⟨0,-2,12,13⟩,⟨0,-2,13,14⟩,⟨0,-2,14,13⟩,⟨0,-2,15,12⟩]⟩,
⟨0,0,0,0,0,[(1,0,0),(-1,0,0),(0,-1,1),(0,1,-1)],0,0,0,0,0,0,0,0,2470132954088261306637199464049749810683158840216946555857569006852335552592204192014234793890696977231845918797326797267826687381824589788577114578816467199875443334876543841747607557929214466642917350443333627885029200792828382098387068,115815484257278708926600915221618627021571505863356642797045884,[⟨0,-1,0,11⟩,⟨0,-1,1,11⟩,⟨0,-1,2,10⟩,⟨0,-1,3,9⟩,⟨0,-1,4,10⟩,⟨0,-1,5,9⟩,⟨0,-1,6,9⟩,⟨0,-1,7,6⟩,⟨0,-1,8,5⟩,⟨0,-1,9,8⟩,⟨0,-1,10,8⟩,⟨0,-1,11,5⟩,⟨0,-1,12,7⟩,⟨0,-1,13,8⟩,⟨0,-1,14,7⟩,⟨0,-1,15,6⟩]⟩,
⟨1,1,-1,0,0,[(1,1,0),(-1,-1,0),(1,-1,4)],1,-1,4,2,0,0,0,0,16662632616401526181902275399162927050821358740948691589383189619352717564371424388181072986373495927949281159499349988027915328566028508272914103511116840417753102045973450666034797394826118893044416378245765801009927298450565578505153700935281152949173727336680565697779386574317593698133374127102752987118040412003760296908649990194380623514051483424806557878734457168613817091111030112258691815530100724634136868128164882543317995055792980008886827826757961582745019858032,47663822452142219617597897959603997168815848554469846726439135144040640967484395405788675731646465880207410558467801174894704,[⟨2,-2,0,16⟩,⟨2,-2,1,16⟩,⟨2,-2,2,15⟩,⟨2,-2,3,16⟩,⟨2,-2,4,16⟩,⟨2,-2,5,15⟩,⟨2,-2,6,14⟩,⟨2,-2,7,12⟩,⟨2,-2,8,13⟩,⟨2,-2,9,15⟩,⟨2,-2,10,14⟩,⟨2,-2,11,14⟩,⟨2,-2,12,12⟩,⟨2,-2,13,13⟩,⟨2,-2,14,14⟩,⟨2,-2,15,14⟩]⟩,
⟨0,0,0,0,0,[(1,1,0),(-1,-1,0),(1,-1,2),(-1,1,-2)],0,0,0,0,0,0,0,0,2559172983858783945935315925641459325138794211648872434710028121849554927823695054846892207219376873811475286767954354583043425325157018821501198983913606772779628427283675390894933115796166211251265953228180870750982024564538018751449186,115921814929380363385405642881196949897561736730666333798697058,[⟨1,-1,0,10⟩,⟨1,-1,1,10⟩,⟨1,-1,2,9⟩,⟨1,-1,3,10⟩,⟨1,-1,4,10⟩,⟨1,-1,5,9⟩,⟨1,-1,6,8⟩,⟨1,-1,7,6⟩,⟨1,-1,8,7⟩,⟨1,-1,9,9⟩,⟨1,-1,10,8⟩,⟨1,-1,11,8⟩,⟨1,-1,12,6⟩,⟨1,-1,13,7⟩,⟨1,-1,14,8⟩,⟨1,-1,15,8⟩]⟩,
⟨1,2,0,0,0,[(0,1,0),(0,-1,0),(1,0,3)],1,0,3,2,0,0,0,0,716903651351413478606245793432918635883353956433054328350121096226984849539563183583293637695878726404968292620294488587766794085514548418060519618183293186326524910313270099900152890130496347766977091452168907129339240840839891656553510977987554714901237466467725106205344927282225708739073945879184120425859398555545963830540477106639367564458263490621626570670452402251359676102812932580511223512144949383955012046107790619803906805201870113397957462313080679862438088742415134233860764348613786518961355499568763328441899655572695811967895752803312662428783059178375648548607617675982267393324477107991149810849842972473841535042914066281366969707522670749263147267412080847472377187202531030770825606179114937909896618921365521016702773897584977372511249123352088122311618277855975686149223790312672055926927859790920003696804347160928429490125468568776450849789568192021031063528577700391285344816329495488895507657004318085008392430804003067848660582,9863307148738863764555017151487178578780555528607887551709895902705972273034390767428860654713379680469443037859753607910618938172193851968314085858113780865880423308310816417364852685785469212790789545893502556660909126104415369677818399888365103718,[⟨3,0,0,11⟩,⟨3,0,1,12⟩,⟨3,0,2,11⟩,⟨3,0,3,13⟩,⟨3,0,4,13⟩,⟨3,0,5,12⟩,⟨3,0,6,10⟩,⟨3,0,7,10⟩,⟨3,0,8,11⟩,⟨3,0,9,12⟩,⟨3,0,10,11⟩,⟨3,0,11,12⟩,⟨3,0,12,10⟩,⟨3,0,13,11⟩,⟨3,0,14,12⟩,⟨3,0,15,12⟩,⟨4,0,0,14⟩,⟨4,0,1,15⟩,⟨4,0,2,14⟩,⟨4,0,3,16⟩,⟨4,0,4,16⟩,⟨4,0,5,15⟩,⟨4,0,6,13⟩,⟨4,0,7,13⟩,⟨4,0,8,14⟩,⟨4,0,9,15⟩,⟨4,0,10,14⟩,⟨4,0,11,15⟩,⟨4,0,12,13⟩,⟨4,0,13,14⟩,⟨4,0,14,15⟩,⟨4,0,15,15⟩]⟩,
⟨0,0,0,0,0,[(0,1,0),(0,-1,0),(1,0,1),(-1,0,-2)],0,0,0,0,0,0,0,0,16534672707917339283813340206469446858023649511456336844336565116622571679497767567873157236597022964945575936129409013215209004099130699345196203527203955169051402610785722587492087771180022443841270199665438919548535695785727011231229498762559101400459677777549117393581035427173283371075572349869922901436560575247376418669684163151072842180236749927189224886377070532681695726921817389243810543429066732179844628114589627117465451919640653116146800778082626168817813316304992,58309316619972247604817214657208198055767503318004361213471742367753681961598555410880387188114188315903290151273840399927392,[⟨1,0,0,5⟩,⟨1,0,1,6⟩,⟨1,0,2,5⟩,⟨1,0,3,7⟩,⟨1,0,4,7⟩,⟨1,0,5,6⟩,⟨1,0,6,4⟩,⟨1,0,7,4⟩,⟨1,0,8,5⟩,⟨1,0,9,6⟩,⟨1,0,10,5⟩,⟨1,0,11,6⟩,⟨1,0,12,4⟩,⟨1,0,13,5⟩,⟨1,0,14,6⟩,⟨1,0,15,6⟩,⟨2,0,0,8⟩,⟨2,0,1,9⟩,⟨2,0,2,8⟩,⟨2,0,3,10⟩,⟨2,0,4,10⟩,⟨2,0,5,9⟩,⟨2,0,6,7⟩,⟨2,0,7,7⟩,⟨2,0,8,8⟩,⟨2,0,9,9⟩,⟨2,0,10,8⟩,⟨2,0,11,9⟩,⟨2,0,12,7⟩,⟨2,0,13,8⟩,⟨2,0,14,9⟩,⟨2,0,15,9⟩]⟩,
⟨1,0,1,0,0,[(-1,0,0),(1,0,0),(0,1,2)],0,1,2,1,0,0,0,0,16745531355556745856003675364339477521161146297909407081211478646774285222739600512193526551503241532388306296464288910071895370900027816386986628871578544151427081525218425535992377754570872707164063387627923716766296357102362547586443983707638825463816441376354361002345136483538155039650951667819980726339104976924383686082714252674340221596114314816626825040915298154355281013429713405174200662256201144788996974779233990317255726645548907443342756584880712778797170153592,72869658057845140155607380604188045117480139094643567475028380403497927524546970514764469152603536766663017923410272957156504,[⟨0,2,0,9⟩,⟨0,2,1,10⟩,⟨0,2,2,11⟩,⟨0,2,3,12⟩,⟨0,2,4,10⟩,⟨0,2,5,11⟩,⟨0,2,6,12⟩,⟨0,2,7,14⟩,⟨0,2,8,15⟩,⟨0,2,9,13⟩,⟨0,2,10,12⟩,⟨0,2,11,15⟩,⟨0,2,12,13⟩,⟨0,2,13,13⟩,⟨0,2,14,13⟩,⟨0,2,15,14⟩]⟩,
⟨0,0,0,0,0,[(-1,0,0),(1,0,0),(0,1,1),(0,-1,-1)],0,0,0,0,0,0,0,0,2571916076642172925773923129221575681925427621233864725310183890457740260015958764565312945672316111462027445203215269640499887183400704871846014489741852564426900752458939690827240629220244942385630747997430874253021493889104632063600746,177192040869371303275040985624425664544481782965156653752650976,[⟨0,1,0,2⟩,⟨0,1,1,3⟩,⟨0,1,2,4⟩,⟨0,1,3,6⟩,⟨0,1,4,4⟩,⟨0,1,5,5⟩,⟨0,1,6,5⟩,⟨0,1,7,8⟩,⟨0,1,8,9⟩,⟨0,1,9,7⟩,⟨0,1,10,6⟩,⟨0,1,11,9⟩,⟨0,1,12,7⟩,⟨0,1,13,6⟩,⟨0,1,14,7⟩,⟨0,1,15,8⟩]⟩,
⟨1,-1,1,0,0,[(-1,-1,0),(1,1,0),(-1,1,4)],-1,1,4,2,0,0,0,0,16869919744505143307730434881366631332634786134704696832107267196978312093961424052026469447794305160076688358230294379627052732448457847951826438468153433669880002106749027685229232399615741997833410848309695873724106449576448249834728329954526549491431716350423676464193340080119052981464040054226463193722013771853485467772942940189105022098450827589510031117445116229315791720701745637346930669270537015976241707712796087328021537685237023209731144137471996103315719055482,72910978459606295739533883210894838783588285539743254322246590066535320998830373986577428083182882036605474717513422108314874,[⟨-2,2,0,10⟩,⟨-2,2,1,9⟩,⟨-2,2,2,10⟩,⟨-2,2,3,9⟩,⟨-2,2,4,8⟩,⟨-2,2,5,9⟩,⟨-2,2,6,11⟩,⟨-2,2,7,13⟩,⟨-2,2,8,13⟩,⟨-2,2,9,10⟩,⟨-2,2,10,10⟩,⟨-2,2,11,13⟩,⟨-2,2,12,12⟩,⟨-2,2,13,11⟩,⟨-2,2,14,11⟩,⟨-2,2,15,12⟩]⟩,
⟨0,0,0,0,0,[(-1,-1,0),(1,1,0),(-1,1,2),(1,-1,-2)],0,0,0,0,0,0,0,0,2495619139655039266314413871209982524256425659386931060499318298299405957929186209932450776217446189234565893000245735218635504545680892526712559814081930417531727996183014528847196145276122872566982181417486717407214443995937699212191866,177279736491379979790781548286140933432516133117088048733064428,[⟨-1,1,0,4⟩,⟨-1,1,1,3⟩,⟨-1,1,2,4⟩,⟨-1,1,3,3⟩,⟨-1,1,4,2⟩,⟨-1,1,5,3⟩,⟨-1,1,6,5⟩,⟨-1,1,7,7⟩,⟨-1,1,8,7⟩,⟨-1,1,9,4⟩,⟨-1,1,10,4⟩,⟨-1,1,11,7⟩,⟨-1,1,12,6⟩,⟨-1,1,13,5⟩,⟨-1,1,14,5⟩,⟨-1,1,15,6⟩]⟩,
⟨1,-2,0,0,0,[(0,-1,0),(0,1,0),(-1,0,3)],-1,0,3,2,0,0,0,0,727961275603277310569067422778612870735311501566344070143263241856818905365984873907042904555730694491724153428201930928760645384211107495385157460833384164026369917733050223330319550274747906403094794127829048766368592293350972541877906403667003191368321145698140907698545550148066958537295650228504657346195478225683800858079814011065467818347376130142209646962342394785301719232408444171141397022305688155050516813051081986518915560306983450035988181678604206193295048502820883573656148390497553892634875048689801523285193759802583114906631378656017823653039338404763353551822862729159692351325380457984365211219506424434056917146504050950940037601438717722830299034043209257004999319111378808341455365651753505661379532112810723138539077451489958557821804333830689703286267342798669238663105461347972486104895780188994433672384908090326921546899328546747516969228324672075741048288607978906544839835227110124954996100819953690925925985615657655240076907,6639638499678520913020865237897172846799978059285055545984377451747260863727460333143484437538290217543866945789680419436068491489652270679598899417212712557372279548367258864336177779355096813155840632498004121026152759313898493928006270147571313259,[⟨-3,0,0,13⟩,⟨-3,0,1,12⟩,⟨-3,0,2,11⟩,⟨-3,0,3,9⟩,⟨-3,0,4,11⟩,⟨-3,0,5,10⟩,⟨-3,0,6,10⟩,⟨-3,0,7,9⟩,⟨-3,0,8,8⟩,⟨-3,0,9,8⟩,⟨-3,0,10,9⟩,⟨-3,0,11,7⟩,⟨-3,0,12,10⟩,⟨-3,0,13,10⟩,⟨-3,0,14,9⟩,⟨-3,0,15,8⟩,⟨-4,0,0,16⟩,⟨-4,0,1,15⟩,⟨-4,0,2,14⟩,⟨-4,0,3,12⟩,⟨-4,0,4,14⟩,⟨-4,0,5,13⟩,⟨-4,0,6,13⟩,⟨-4,0,7,12⟩,⟨-4,0,8,11⟩,⟨-4,0,9,11⟩,⟨-4,0,10,12⟩,⟨-4,0,11,10⟩,⟨-4,0,12,13⟩,⟨-4,0,13,13⟩,⟨-4,0,14,12⟩,⟨-4,0,15,11⟩]⟩,
⟨0,0,0,0,0,[(0,-1,0),(0,1,0),(-1,0,1),(1,0,-2)],0,0,0,0,0,0,0,0,16831740056374337129397366248944135578638909039151271483914809073050125900833587854627079066924798397208848720355063073861605654023077702186119199414482961377839560623989621306702691285092102506924542799083335236203462708284671355054394266780538654936968393781925746189262825929005166263697822226480942821289048040939677614638434311390831150143344136668092558677377419199809911963917552410090351301333047943444063724997458922003582212621881299456637992115470100424580758887871084,39257411495695391163730959108897069064115409846236517588236912362780529965917645720361389621884530348826401933708654457490028,[⟨-1,0,0,7⟩,⟨-1,0,1,6⟩,⟨-1,0,2,5⟩,⟨-1,0,3,4⟩,⟨-1,0,4,5⟩,⟨-1,0,5,4⟩,⟨-1,0,6,4⟩,⟨-1,0,7,3⟩,⟨-1,0,8,2⟩,⟨-1,0,9,3⟩,⟨-1,0,10,3⟩,⟨-1,0,11,1⟩,⟨-1,0,12,4⟩,⟨-1,0,13,3⟩,⟨-1,0,14,2⟩,⟨-1,0,15,1⟩,⟨-2,0,0,10⟩,⟨-2,0,1,9⟩,⟨-2,0,2,8⟩,⟨-2,0,3,6⟩,⟨-2,0,4,8⟩,⟨-2,0,5,7⟩,⟨-2,0,6,7⟩,⟨-2,0,7,6⟩,⟨-2,0,8,5⟩,⟨-2,0,9,5⟩,⟨-2,0,10,6⟩,⟨-2,0,11,4⟩,⟨-2,0,12,7⟩,⟨-2,0,13,7⟩,⟨-2,0,14,6⟩,⟨-2,0,15,5⟩]⟩,
⟨2,0,-1,1,-1,[(-1,-1,2),(1,0,2)],-1,-1,2,1,1,0,2,1,697755559896275785248524377939634415054062347049253236936138111974972062371079585798570021852385352202310324684998789589562646949172400390706406491481667989354652302516269984311005001851590169350163442054679698219578684116284014911415694516427934848068488755846877251530771015817894355053711857765525386787422020316783529346153272575741475848572590863966059977928767721946135107708807308135737027779839421407433825223342562641805854414337618852191463908571643092771454556604699133809569647212213453035066841076939806148446884307104783467225099396776110883427270239871032366288089445645107967283362182231541744176189573426575443974624009912012270248301518976620616791201285082886611103842289094388229263671243789156877605552955401956045616744229756465599967896384146703548146863551162326636853713872084931850253192335437877666702528510045697897717879009458232346742623354913617140558537498403200910942736761723497721285246881269566487814223293699962990,8101128113674336043838344784836474418313806233359657069865004901872043670922585504069253591673317668377342246277253099033484381279571928047892152699278059850837741654017443182530733024534520335027010633404830039506474631406777907315266017671322126446,[⟨2,-4,0,28⟩,⟨2,-4,1,28⟩,⟨2,-4,2,27⟩,⟨2,-4,3,27⟩,⟨2,-4,4,28⟩,⟨2,-4,5,27⟩,⟨2,-4,6,26⟩,⟨2,-4,7,23⟩,⟨2,-4,8,23⟩,⟨2,-4,9,26⟩,⟨2,-4,10,26⟩,⟨2,-4,11,23⟩,⟨2,-4,12,24⟩,⟨2,-4,13,25⟩,⟨2,-4,14,25⟩,⟨2,-4,15,24⟩]⟩,
⟨1,0,-1,0,0,[(-1,-1,2),(1,0,1),(-1,0,-1)],-1,-1,2,1,0,0,0,0,16455467475290296361877254693778961117139021982123654882010945120195699149580616379554482288651590159045467527547084212667561350552153830524664849187005308041138318091040347387125806346689951397529425493529082149169061181414778426864629660985062558469455317321361107526358121296030482123313382844721294162109897177076502528184617664297836267669598985604192251134022122859618867524660892024549441582743900419091794987261277599910226881317987830045070018889073120655584678478945,47891087888261633049631330765438700462434581921091591789299063582023923875874388069278807699948695030337156788970749556435041,[⟨1,-3,0,22⟩,⟨1,-3,1,22⟩,⟨1,-3,2,21⟩,⟨1,-3,3,21⟩,⟨1,-3,4,22⟩,⟨1,-3,5,21⟩,⟨1,-3,6,20⟩,⟨1,-3,7,17⟩,⟨1,-3,8,17⟩,⟨1,-3,9,20⟩,⟨1,-3,10,20⟩,⟨1,-3,11,17⟩,⟨1,-3,12,18⟩,⟨1,-3,13,19⟩,⟨1,-3,14,19⟩,⟨1,-3,15,18⟩]⟩,
⟨1,1,-1,0,0,[(1,0,2),(-1,-1,1),(1,1,-1)],1,0,2,1,0,0,0,0,16040893732962161603084007484455200911895263632587097739548754953437480763823950731832249211769433122437448355722600618338524089453377664217128264681370832357377448753977155048216199456761813728575854837358451718225568232998832636160523855893938036413776741677024598079965177103243239260559816188295033912674038549800320089253370502738670007297398003107361651045562277049783322043798561400046640037547546827172021568064027927910124868951064937020209024870020035106582200169582,47911748409322590642273461943344033353349880031714774780792033278510443423218279170406414055834997989847565390692766121306222,[⟨2,-3,0,22⟩,⟨2,-3,1,22⟩,⟨2,-3,2,21⟩,⟨2,-3,3,21⟩,⟨2,-3,4,22⟩,⟨2,-3,5,21⟩,⟨2,-3,6,20⟩,⟨2,-3,7,17⟩,⟨2,-3,8,17⟩,⟨2,-3,9,20⟩,⟨2,-3,10,20⟩,⟨2,-3,11,17⟩,⟨2,-3,12,18⟩,⟨2,-3,13,19⟩,⟨2,-3,14,19⟩,⟨2,-3,15,18⟩]⟩,
⟨0,0,0,0,0,[(-1,-1,1),(1,1,-1),(1,0,1),(-1,0,-1)],0,0,0,0,0,0,0,0,2463860865981613105685362916702217775705718132755539424475337094386227538957146553869797164657990274588536102312813009299984790313672767867310284937432074496902286144755605976867220803235755579891252950427167026685374544379886009034343521,116518605481865883158878500316338452668585740851121090898561121,[⟨1,-2,0,16⟩,⟨1,-2,1,16⟩,⟨1,-2,2,15⟩,⟨1,-2,3,15⟩,⟨1,-2,4,16⟩,⟨1,-2,5,15⟩,⟨1,-2,6,14⟩,⟨1,-2,7,11⟩,⟨1,-2,8,11⟩,⟨1,-2,9,14⟩,⟨1,-2,10,14⟩,⟨1,-2,11,11⟩,⟨1,-2,12,12⟩,⟨1,-2,13,13⟩,⟨1,-2,14,13⟩,⟨1,-2,15,12⟩]⟩,
⟨2,1,-1,2,0,[(0,-2,2),(1,1,2)],0,-2,2,2,1,1,2,2,1393288850673492848726341373428732513102425412586025832027347909762951735400883829840956080226673659434982321746774193536577377355006141357976726115355517172480103081453648411743187980109453266630262986399500251343010171966486369161649133983611909009687906992919042290687067771718879409474709832926721874337911125768632194888567736436080594962620352251556866546945848505871282108029804518388758977340611632462764004509150182221098380935353785204310490388265485913654318466881806453469212687499230243347425819927573418463703089384645656537107670154402181918533631628090894356819756055542916859758326445973198235479989772316559303963850973335016126093983411863982105061030074722879163776002150985471542360424145196527626170365820351827095217274598964953909146813644615745707204658828539369965214119796824967634059598425233689806050312786155949043500141991287742844315993310460750565183317366217355171347325014609837622166281651385149675617758351306949512994488203689929009904532094480788657665474999433221522100529560375865122855499817680127984741140376539578479314976447602518990189037778403786136748528972611816821338112903161245557956865175925439785637837540650063900372330688220236020582720923190981481870394164445963532358252560643354615278714207395641197496908236419631160114319249512960871484516322225960642456902034668964099021016241491486804950133633427149562327074824401345813248198625628394520282096402667934015440774967903338246681642187674647472490062110292370231376546632488509747426595320101676264319072745917264412448132491854911433515341732248463733113189261887030199877592863306175183677069993394896972750542444110151204364286814117961017498202076252169920489511259511883281137434182877744033858793622962224277309798763899730100804452366348625704488161773122095243492219442329801652349408760650354206662929484070679170443314681444732011038438584681769343617279840683086486068454554352472420967893106,283675894812244868295287491035897543837022849385893228510956918148330643179868914483797346739932132574041332034763532836154082614445705695835383391823956369942551758821452320725383133789981127217178509797121666022571191800052612354837495752684240224144917202284273034462950261032640275881208602637125461194958550063735985478198149136374277543976231895999962194722226462005461679606892300265641301028593304289758996235640131775938130258419260853073064108714789416425085158057433014829200764363877533810,[⟨3,-1,0,14⟩,⟨3,-1,1,15⟩,⟨3,-1,2,14⟩,⟨3,-1,3,16⟩,⟨3,-1,4,16⟩,⟨3,-1,5,15⟩,⟨3,-1,6,13⟩,⟨3,-1,7,12⟩,⟨3,-1,8,13⟩,⟨3,-1,9,15⟩,⟨3,-1,10,14⟩,⟨3,-1,11,14⟩,⟨3,-1,12,12⟩,⟨3,-1,13,13⟩,⟨3,-1,14,14⟩,⟨3,-1,15,14⟩,⟨4,-1,0,17⟩,⟨4,-1,1,18⟩,⟨4,-1,2,17⟩,⟨4,-1,3,19⟩,⟨4,-1,4,19⟩,⟨4,-1,5,18⟩,⟨4,-1,6,16⟩,⟨4,-1,7,15⟩,⟨4,-1,8,16⟩,⟨4,-1,9,18⟩,⟨4,-1,10,17⟩,⟨4,-1,11,17⟩,⟨4,-1,12,15⟩,⟨4,-1,13,16⟩,⟨4,-1,14,17⟩,⟨4,-1,15,17⟩]⟩,
⟨1,1,-1,0,0,[(0,-2,2),(1,1,1),(-1,-1,-1)],0,-2,2,2,0,0,0,0,16621183918819661835518669250145576591998591073667003599681460859825049231202464984595270617755611146497674567203650550253354200929845253794912632539318067185351770366509800381550853647979559816701886604779651131331002754925887648942756754393536234845557626931853411835826290035457546178402044838095104950536720322329856834124785676482463773847701959467178991750512788682202164876562920113377902676488558609785312427840611046418749057639273913501583984325351597380997725916260,47973730268056583507229852502952679426506583769844345228599210319208107311847029035279421317160056807742398804648290977343588,[⟨2,-1,0,11⟩,⟨2,-1,1,12⟩,⟨2,-1,2,11⟩,⟨2,-1,3,13⟩,⟨2,-1,4,13⟩,⟨2,-1,5,12⟩,⟨2,-1,6,10⟩,⟨2,-1,7,9⟩,⟨2,-1,8,10⟩,⟨2,-1,9,12⟩,⟨2,-1,10,11⟩,⟨2,-1,11,11⟩,⟨2,-1,12,9⟩,⟨2,-1,13,10⟩,⟨2,-1,14,11⟩,⟨2,-1,15,11⟩]⟩,
⟨2,2,0,0,1,[(1,0,2),(0,2,2)],1,0,2,2,0,2,2,2,1400237922247915156194261265697584374990396434672287222573179205657409611721293422229769599114664433516505357041715661043279662018962785232016735690090042857679149554793471492788254731328348059908430001552931015956765880188849265073744685529082860014458433521524648055346170245807119617639839491567500135585540559980661820078357522895766608052615146352300148460499392760301430732795914868076350223513165918479837073250879649661275088034534403071064540110562072140165833214945262693291000109782638183398378413196653786677634202356632980085230241042786165013133045613076134592944683603938338519689927462737215996293932111985488724308009916199810217297249272553331023359471613397465996725775468785789759110303061793661725512757916476976180244983850887272061127309740804817831369715889935680570801229840126255737686329746536345449817255664109300015686396420241538513825746627726120977372264957534919336742773067169414792383217186497280579700845759883888331523569762735264234640596957612667703587889359695232554935208037974159409387670455076190458102276569763176007363259502431122508976434060232624673414354093356131646621112360548613826592239754378880205128209242847557855242527771628568714413109556696887207554486651455333195384915164951722708462627372719627595063022088620136504691928392569549635203172416889501334719463457825838062591033506264407702593283532817401396827768417493401901312048689467406187593774872270097051291728028367058682827930924517686042832672188284212013785854225909485218544725181341367761250118259602627474628625196163971323108380230500658135033001283361474823236013420451223511768184895578805254835108807188811090757105193645624233250366145553598208634996360367506499605793817400674143005367962946614473453686851657223380030011095124158227332017490190417547714025651287423021146910167160336165066998389842186421216314361536340002777407519740085588152500666652217199532127431648535016595115124,405637504371480378136130334915836036649275222734080770176779170311011298662806157625244596354296239898061553251846534826215454456851092801259476623119594701319216584802296905109584691340827831183242774538169149293672807527628545819276564835827639420648092403769574371923387643232382054374389978106079660351437131096810429792067632654921791282791216363019846897728673223874228319323771818281696501714900285982687377420992610035515761337622687033872751413142700374104532897571965907012070519991908330644,[⟨2,1,0,8⟩,⟨2,1,1,9⟩,⟨2,1,2,10⟩,⟨2,1,3,12⟩,⟨2,1,4,10⟩,⟨2,1,5,11⟩,⟨2,1,6,11⟩,⟨2,1,7,13⟩,⟨2,1,8,14⟩,⟨2,1,9,13⟩,⟨2,1,10,12⟩,⟨2,1,11,15⟩,⟨2,1,12,12⟩,⟨2,1,13,12⟩,⟨2,1,14,13⟩,⟨2,1,15,14⟩,⟨3,1,0,11⟩,⟨3,1,1,12⟩,⟨3,1,2,13⟩,⟨3,1,3,15⟩,⟨3,1,4,13⟩,⟨3,1,5,14⟩,⟨3,1,6,14⟩,⟨3,1,7,16⟩,⟨3,1,8,17⟩,⟨3,1,9,16⟩,⟨3,1,10,15⟩,⟨3,1,11,18⟩,⟨3,1,12,15⟩,⟨3,1,13,15⟩,⟨3,1,14,16⟩,⟨3,1,15,17⟩]⟩,
⟨1,0,1,0,0,[(0,2,2),(1,0,1),(-1,0,-1)],0,2,2,2,0,0,0,0,16704082578916558510718058176078488853356363794016110884896524504401544478274743619381791898891593454375695547233953566766868447299873558191295745976148745717982993970561555688502466437145055229968646334456882872429528045560648165154972549490412448010449267435320339989257409979982084734529352674302987186889695827283083753716625604516030002777534840889356490667889959006931094347516578163785801505101154095725012917054993768073360278957405531991356474431801219687743607643240,73138244831637588859955074227292658494286734135625699930539599269001565677672282313964367026342170558187472998687654303296648,[⟨1,1,0,5⟩,⟨1,1,1,6⟩,⟨1,1,2,7⟩,⟨1,1,3,9⟩,⟨1,1,4,7⟩,⟨1,1,5,8⟩,⟨1,1,6,8⟩,⟨1,1,7,10⟩,⟨1,1,8,11⟩,⟨1,1,9,10⟩,⟨1,1,10,9⟩,⟨1,1,11,12⟩,⟨1,1,12,9⟩,⟨1,1,13,9⟩,⟨1,1,14,10⟩,⟨1,1,15,11⟩]⟩,
⟨2,0,1,-1,1,[(1,1,2),(-1,0,2)],1,1,2,1,-1,0,2,1,711812628515697761536989846798391694873311835214488841807533342852384382500538560380566599247565195778002062486891744148145636170946380112808435247612796781481798815198542030904366295052005553750838033951969412215653976587346128094815574098784109584346602504088669360710386728591517086184737269180401063593339263270031486100646642396349911952219461448186716938251549575052943596156860117248702574343624127325317213916313231521371156944618426139231587894429136504268622735263203197181300311498384092031507357460625943847353875565830961372110201092416320895494514662405535531740911892062977154721229988614468638301237761998586025458670637234807630896529822480110298668829906376445890754322314519507859273736660097431459704315064998500544458101579506122900069780957444396727558554163861104975125611373294579215632056833551370415496381685692986308632988928030627654747566724700372568209644240490046374991121943597293751259513817034231327553483358195537015,12380705503030134305415188906082116489779276899805890615360570263628416863979759163656515799059025987378453339566449575889952730975802802037878324435658300513964529614164033683119254211191949990673205726019087402355388863236334150098218241829619281143,[⟨-2,4,0,20⟩,⟨-2,4,1,20⟩,⟨-2,4,2,21⟩,⟨-2,4,3,21⟩,⟨-2,4,4,20⟩,⟨-2,4,5,21⟩,⟨-2,4,6,22⟩,⟨-2,4,7,25⟩,⟨-2,4,8,25⟩,⟨-2,4,9,22⟩,⟨-2,4,10,22⟩,⟨-2,4,11,25⟩,⟨-2,4,12,24⟩,⟨-2,4,13,23⟩,⟨-2,4,14,23⟩,⟨-2,4,15,24⟩]⟩,
⟨1,0,1,0,0,[(1,1,2),(-1,0,1),(1,0,-1)],1,1,2,1,0,0,0,0,16206691171743439451835801895186482748083831328202724619898720316858079874912354235244190200032042683034913263924389063893796471038696327749294690567733364167804776307587549088157209905012419052648187294376465198000034611571092489372484590900063280149552167746514855521989542111195841096438018059372244996205485254715524376405097825899799901554714912559099234001802548083668863867875923130880954666909805323996099069155532678588603404411755371523539593355666329699500575282295,73179565873759504045239261592236598637309566821830239384417678295992232195025539520747330993379277400483712166853425485499640,[⟨-1,3,0,14⟩,⟨-1,3,1,14⟩,⟨-1,3,2,15⟩,⟨-1,3,3,16⟩,⟨-1,3,4,14⟩,⟨-1,3,5,15⟩,⟨-1,3,6,16⟩,⟨-1,3,7,19⟩,⟨-1,3,8,19⟩,⟨-1,3,9,17⟩,⟨-1,3,10,16⟩,⟨-1,3,11,19⟩,⟨-1,3,12,18⟩,⟨-1,3,13,17⟩,⟨-1,3,14,17⟩,⟨-1,3,15,18⟩]⟩,
⟨1,-1,1,0,0,[(-1,0,2),(1,1,1),(-1,-1,-1)],-1,0,2,1,0,0,0,0,16787021716874830623747134269382824743133132107248455199798006615162396137256325331047406438608429224686015757097229647396965019820831198974967003873377082831185112618480174387641169562788383559029938797226094397239603073451530236548633856329714788416577484081751440951426813618048688461883812552740663691204181452881098398898884808703499073747361258355167484799772134621797962361195679596159039656507207180438087428659363419347289829022258589189452670928652972808051157476457,73200225754459701449316391648815819174117339134827460159718842662150055055239133230274727966203823456721198245741361211714793,[⟨-2,3,0,14⟩,⟨-2,3,1,14⟩,⟨-2,3,2,15⟩,⟨-2,3,3,15⟩,⟨-2,3,4,14⟩,⟨-2,3,5,15⟩,⟨-2,3,6,16⟩,⟨-2,3,7,19⟩,⟨-2,3,8,19⟩,⟨-2,3,9,16⟩,⟨-2,3,10,16⟩,⟨-2,3,11,19⟩,⟨-2,3,12,18⟩,⟨-2,3,13,17⟩,⟨-2,3,14,17⟩,⟨-2,3,15,18⟩]⟩,
⟨0,0,0,0,0,[(1,1,1),(-1,-1,-1),(-1,0,1),(1,0,-1)],0,0,0,0,0,0,0,0,2489347051548391065362577323862450489278984951925523971649620966840288543908205624554242833516721443010440720856962801863137579728342638546658694810120728431316898911108898391061127757797015005098881130055426101443705596704405494276695145,177995607983089932123735563755275270538396941656057957109026026,[⟨-1,2,0,8⟩,⟨-1,2,1,8⟩,⟨-1,2,2,9⟩,⟨-1,2,3,10⟩,⟨-1,2,4,8⟩,⟨-1,2,5,9⟩,⟨-1,2,6,10⟩,⟨-1,2,7,13⟩,⟨-1,2,8,13⟩,⟨-1,2,9,11⟩,⟨-1,2,10,10⟩,⟨-1,2,11,13⟩,⟨-1,2,12,12⟩,⟨-1,2,13,11⟩,⟨-1,2,14,11⟩,⟨-1,2,15,12⟩]⟩,
⟨2,-1,1,-2,0,[(0,2,2),(-1,-1,2)],0,2,2,2,-1,-1,2,2,1421085140284754460223780101889056051426104179870555288541716987422900109706245700033298344583124415042755337210872701480596824220383919405699378919728666473540397407737856438678058743742082422084665451172598556675879498730386695831849359900762611096576169096820386784288877042576250355026875369560795960950710412911998775844696914398977782107845277184018035684942181190307599828632948816010141395570252135398883582039343522170377813341459078389107678764068842116792583731668711762465714762634599814631416748692681811607255856203478785092767285898544927229277796442411329203687114487853066948684297356996296399716954359737181683017723232120414134116146757900453550562720817452877584164855823809026353916955613741868111052839977042680986493274708529718016415042058375812474214775241905326640218787076186868168203760457892009998525273643165725225918807637710592283740970368117684974974594285480272494774100770639406252086006755514408886225181599512094265323762197304354457027738997130517881321699464742259067768036879451096929151054977528150872290095682527692511829957652588386593706514880936667067553510445661977441044882372946531184270784437837092741849948421142763979562266095590029946530094593494194817492771524035457771453099467682125336054693707600691027733434688545309667395111538412083117594886376194775207157756018670524956544526553750700929147357004511970543433033242378078717738296364431461702194198576957172420015722648676157253593852294023772818400469643717721657935993018331345223041970369668224975887300146071198246437635818460978366762303074295106146244402258466974155458407068436055969300961272236383111283708909959474697249322638888212740429023114430292597976375707459953088039260600126469879306130157972063990342272818089871720388115163412621840039800723048869801025270422401794431406990512446129320015841335821094028101750340703126620438496578436615655778696152165464231897593237066532373195777657,143490136699673155460508960866843823038919564846645666378170936495662105072653380280353916796089685392396122497555329958429016196165356924099023214321392551605908314642968314181088149860977502356908046647209718417290691160980022101319082113211657113007989845342071199443631874515194525456063443938399535983595816591517639447152872073445054601046729826774148207730061901684111016244922081848876769100048023298005601823044471782988268221662517077081285260217910729662558485060996041642568355415540575979,[⟨-4,1,0,13⟩,⟨-4,1,1,12⟩,⟨-4,1,2,13⟩,⟨-4,1,3,11⟩,⟨-4,1,4,11⟩,⟨-4,1,5,12⟩,⟨-4,1,6,14⟩,⟨-4,1,7,15⟩,⟨-4,1,8,14⟩,⟨-4,1,9,12⟩,⟨-4,1,10,13⟩,⟨-4,1,11,13⟩,⟨-4,1,12,15⟩,⟨-4,1,13,14⟩,⟨-4,1,14,13⟩,⟨-4,1,15,13⟩,⟨-3,1,0,10⟩,⟨-3,1,1,9⟩,⟨-3,1,2,10⟩,⟨-3,1,3,8⟩,⟨-3,1,4,8⟩,⟨-3,1,5,9⟩,⟨-3,1,6,11⟩,⟨-3,1,7,12⟩,⟨-3,1,8,11⟩,⟨-3,1,9,9⟩,⟨-3,1,10,10⟩,⟨-3,1,11,10⟩,⟨-3,1,12,12⟩,⟨-3,1,13,11⟩,⟨-3,1,14,10⟩,⟨-3,1,15,10⟩]⟩,
⟨1,-1,1,0,0,[(0,2,2),(-1,-1,1),(1,1,-1)],0,2,2,2,0,0,0,0,16289630349230873064315883508112637742351607059740873038106815119041467739541884691522770881745760101635219990634152606837673827324113406090229838362191594289005652603393511224867470404478314441492714273597490423532356724909862981850906367113487019555969553766396477525357228274372732216764583066390603700946836107442690668578776724621607240891043187728118953664228333423914326570188719031939509319378059668628074176056521286988591378893352290931876936123394782872188478940793,29275961156038448358517606407251392917606028051544539042738174870123051439447400286962737726947034553236002038911223904284396,[⟨-2,1,0,7⟩,⟨-2,1,1,6⟩,⟨-2,1,2,7⟩,⟨-2,1,3,5⟩,⟨-2,1,4,5⟩,⟨-2,1,5,6⟩,⟨-2,1,6,8⟩,⟨-2,1,7,9⟩,⟨-2,1,8,8⟩,⟨-2,1,9,6⟩,⟨-2,1,10,7⟩,⟨-2,1,11,7⟩,⟨-2,1,12,9⟩,⟨-2,1,13,8⟩,⟨-2,1,14,7⟩,⟨-2,1,15,7⟩]⟩,
⟨2,-2,0,0,-1,[(-1,0,2),(0,-2,2)],-1,0,2,2,0,-2,2,2,1428037598336616296303659927804367152509255214068262995452127145278031527040899721088459530318584902142193707433837110889243289890956500152441779126164552449263655712649673911909151537366072924678499340435159679710952622724973640516149994098242932567190913772247623928861384173202865285956340455916126736650003636328982551211968185469665820040256638177122396541465857890023965845188875359753218967365924074057464716617784950491049718671460227419253212471044103724525141774906143862707901494757968450935180009540173185363134932787515712996139104444493860195914366388592136073967811259119859532453752794568897193021560010160913097444885604173257867461291469260919882941736164566981053106463355777904698101353468930741715302978466028315503759213840902222945323537957641334776404328707438379796900823230816502908812623206156980221987572981772140082209538057781706778152311892761602081297533479164911444877180979856239180369260900184921126312940321089315210639099494710374260488588922756194090014526923069176628681228388439132398858348731714525452202095014566208477151198660292203157099645294569446483060080343428270034381793314359535700901654174498036959985781511740899161533936404133962668007141902979655161092195326151022073828768719927504675660361395753470019586727369219994570047048382384532890381683276353923241958742277379145068741680105610703440081576761485646042099276631598268003368505278545981209168345615588436780267814303013195456292927393235634152867865910331420741282839406066582505577377138206375772098508600108904202784608241467045025114524971534938458903279695199196579854299567181645107706893458635048606678049315094307400491732591884958520626046355449372041360098202912364181562670972718887113600047135104529788345107386384417651439988411082823278685348472642037459412613270805527266345619272609778034363982466068135534371077465085903306344626859288439612073394098899040704903074026371800564097478267,191754090563165882434223113479180745297889230656076094433025839067090487123752339917838997802995739104405539933165155517415790841024522379113202920838391766760986871257984039940726207583184120537796412018587580532542077236994894819391969828201074354351413088457045332736711060383321645465671131416393052172893365267929371052237978452509263903407592189919421038374202407934283265518464096846579344283751008821613236341794666831059303021773931929693807016036968468664457661795386956410104516697702492795,[⟨-3,-1,0,19⟩,⟨-3,-1,1,18⟩,⟨-3,-1,2,17⟩,⟨-3,-1,3,15⟩,⟨-3,-1,4,17⟩,⟨-3,-1,5,16⟩,⟨-3,-1,6,16⟩,⟨-3,-1,7,14⟩,⟨-3,-1,8,13⟩,⟨-3,-1,9,14⟩,⟨-3,-1,10,15⟩,⟨-3,-1,11,12⟩,⟨-3,-1,12,15⟩,⟨-3,-1,13,15⟩,⟨-3,-1,14,14⟩,⟨-3,-1,15,13⟩,⟨-2,-1,0,16⟩,⟨-2,-1,1,15⟩,⟨-2,-1,2,14⟩,⟨-2,-1,3,12⟩,⟨-2,-1,4,14⟩,⟨-2,-1,5,13⟩,⟨-2,-1,6,13⟩,⟨-2,-1,7,11⟩,⟨-2,-1,8,10⟩,⟨-2,-1,9,11⟩,⟨-2,-1,10,12⟩,⟨-2,-1,11,9⟩,⟨-2,-1,12,12⟩,⟨-2,-1,13,12⟩,⟨-2,-1,14,11⟩,⟨-2,-1,15,10⟩]⟩,
⟨1,0,-1,0,0,[(0,-2,2),(-1,0,1),(1,0,-1)],0,-2,2,2,0,0,0,0,15958036104134901358028383000599179741830590361402484930312687454960848807732257598506347177170647352928212283733826189941709155739061932425150154660066371463499069698400221546784690432911385001744835563641422822617807150986442575011781498996790977224679287086823019106117623572512692690737813715537060596945123328110890303222398495417849101716136449196645813797669110958528513194390209737895815979206364326073774174494520978372775211683802887426006516658581207135738616475259,29007371924245809312051207817281614354617261760912074583383549743578050812213838291915304147484081523975968281533565581093499,[⟨-1,-1,0,13⟩,⟨-1,-1,1,12⟩,⟨-1,-1,2,11⟩,⟨-1,-1,3,10⟩,⟨-1,-1,4,11⟩,⟨-1,-1,5,10⟩,⟨-1,-1,6,10⟩,⟨-1,-1,7,8⟩,⟨-1,-1,8,7⟩,⟨-1,-1,9,9⟩,⟨-1,-1,10,9⟩,⟨-1,-1,11,6⟩,⟨-1,-1,12,9⟩,⟨-1,-1,13,9⟩,⟨-1,-1,14,8⟩,⟨-1,-1,15,7⟩]⟩]

def cfg : GalCert.Cfg 16 := ⟨adj, (0, 0, 12), 6, regsData, 0, 12⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hc : cfg.check = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem hV : cfg.vbound 28 = true := by decide +kernel

theorem hball : ∀ n, ball n = GalCert.ball cfg.adj cfg.x0 n
  | 0 => rfl
  | n + 1 => by rw [ball, GalCert.ball, hball n]; rfl

theorem ha (n : ℕ) (hn : 1 ≤ n) : a n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a, hball, hball]
  exact GalCert.Cfg.card_step hc k

set_option maxHeartbeats 4000000 in
theorem hrec : ∀ k, (([(1, 19), (-1, 18), (1, 17), (-1, 16), (1, 15), (-1, 14), (-1, 13), (1, 12), (-1, 11), (1, 10), (-1, 9), (1, 8)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem hgfw : ∀ n < 28 + 2 * cfg.L, ((GalCert.csOfS [1, -1, 1, -1, 1, -1, -1, 1, -1, 1, -1, 1] 7).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem hsmall : ∀ n < 19, GalCert.conv a [1, -1, 1, -1, 1, -1, -1, 1, -1, 1, -1, 1] n = ([1, 3, 5, 8, 9, 12, 11, 12, 6, 10, 1, 5, -2, 2, -1, 0, -1, 0, -1] : List ℤ).getD n 0 := by
  have e : a = fun n => if n = 0 then 1 else (cfg.A n : ℤ) := by
    funext n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rfl
    · rw [if_neg (by omega)]; exact ha n h
  rw [e]
  decide +kernel

end P311826

open PowerSeries OMA.S_oeis_a311826 in
theorem OMA.solution : type_of% @OMA.S_oeis_a311826.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 19 := ⟨n - 19, by omega⟩
    have h := P311826.hrec k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    rw [show k + 19 - 1 = k + 18 by omega,
      show k + 19 - 2 = k + 17 by omega,
      show k + 19 - 3 = k + 16 by omega,
      show k + 19 - 4 = k + 15 by omega,
      show k + 19 - 5 = k + 14 by omega,
      show k + 19 - 6 = k + 13 by omega,
      show k + 19 - 7 = k + 12 by omega,
      show k + 19 - 8 = k + 11 by omega,
      show k + 19 - 9 = k + 10 by omega,
      show k + 19 - 10 = k + 9 by omega,
      show k + 19 - 11 = k + 8 by omega,
      P311826.ha (k + 19) (by omega),
      P311826.ha (k + 18) (by omega),
      P311826.ha (k + 17) (by omega),
      P311826.ha (k + 16) (by omega),
      P311826.ha (k + 15) (by omega),
      P311826.ha (k + 14) (by omega),
      P311826.ha (k + 13) (by omega),
      P311826.ha (k + 12) (by omega),
      P311826.ha (k + 11) (by omega),
      P311826.ha (k + 10) (by omega),
      P311826.ha (k + 9) (by omega),
      P311826.ha (k + 8) (by omega)]
    linarith
  · have hD : ((X - 1)^2*(X + 1)*(X^2 - X + 1)^2*(X^2 + X + 1)^2 : PowerSeries ℤ) = GalCert.polyOf [1, -1, 1, -1, 1, -1, -1, 1, -1, 1, -1, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : (-X^18 - X^16 - X^14 + 2*X^13 - 2*X^12 + 5*X^11 + X^10 + 10*X^9 + 6*X^8 + 12*X^7 + 11*X^6 + 12*X^5 + 9*X^4 + 8*X^3 + 5*X^2 + 3*X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 3, 5, 8, 9, 12, 11, 12, 6, 10, 1, 5, -2, 2, -1, 0, -1, 0, -1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from2 P311826.hc P311826.hV a P311826.ha _ _ 7 19 (by decide) (by decide) P311826.hgfw P311826.hsmall
