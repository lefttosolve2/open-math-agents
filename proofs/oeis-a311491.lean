import OMAStatements.S_oeis_a311491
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


namespace P311491
open OMA.S_oeis_a311491

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 16) := [
⟨0,0,0,0,0,[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)],0,0,0,0,0,0,0,0,2476479635908694224314636302229176453222506545676670333903655393970673472973990974991029226964572140214593022606366663486740062514271294147798483687988597983806351242513427195404388091360875373791367612896924822968894265500221404643208299,176790257312362641650778911836879843252281998547935155223791723,[⟨0,0,0,3⟩,⟨0,0,1,2⟩,⟨0,0,2,1⟩,⟨0,0,3,3⟩,⟨0,0,4,3⟩,⟨0,0,5,2⟩,⟨0,0,6,0⟩,⟨0,0,7,3⟩,⟨0,0,8,4⟩,⟨0,0,9,2⟩,⟨0,0,10,1⟩,⟨0,0,11,4⟩,⟨0,0,12,2⟩,⟨0,0,13,1⟩,⟨0,0,14,2⟩,⟨0,0,15,3⟩]⟩,
⟨0,0,0,0,0,[(1,0,0),(-1,0,0),(0,-1,1),(0,1,-1)],0,0,0,0,0,0,0,0,2463767623839382209778362553162349516253334385257643492801168716121103704591829643470365626948152322364717209284408545346367558673259536546870673701676758712406884717304561451078023850427455636874732243101300152548388347253949955546705019,115765261312463945528309620140457455991441492067230022741010555,[⟨0,-1,0,10⟩,⟨0,-1,1,9⟩,⟨0,-1,2,8⟩,⟨0,-1,3,7⟩,⟨0,-1,4,8⟩,⟨0,-1,5,7⟩,⟨0,-1,6,7⟩,⟨0,-1,7,4⟩,⟨0,-1,8,3⟩,⟨0,-1,9,6⟩,⟨0,-1,10,6⟩,⟨0,-1,11,4⟩,⟨0,-1,12,5⟩,⟨0,-1,13,6⟩,⟨0,-1,14,5⟩,⟨0,-1,15,4⟩]⟩,
⟨1,0,-1,0,0,[(1,0,0),(-1,0,0),(0,-1,2)],0,-1,2,1,0,0,0,0,16496794976463003391477832458412955317650847380590456402493094629705515480909359020180801733508204442883170286544291714985909045671943754875075383769688325503083598742275497784580515250745136819031980806679550519578254437812243501048996991826184956563532480222755760354502352837826616707573880886219084675196583521029705005499936354077845977143386811557056290010332247029441776188156866224061347102899537024636281460624924487056339008730255502312003954534069792182397897403515,28470198376660911903355967203102624588856743892043944240894200423645243998683107453519841172654698154612631437480267709638779,[⟨0,-2,0,16⟩,⟨0,-2,1,15⟩,⟨0,-2,2,14⟩,⟨0,-2,3,13⟩,⟨0,-2,4,14⟩,⟨0,-2,5,13⟩,⟨0,-2,6,13⟩,⟨0,-2,7,11⟩,⟨0,-2,8,10⟩,⟨0,-2,9,12⟩,⟨0,-2,10,12⟩,⟨0,-2,11,9⟩,⟨0,-2,12,12⟩,⟨0,-2,13,12⟩,⟨0,-2,14,11⟩,⟨0,-2,15,10⟩]⟩,
⟨0,0,0,0,0,[(1,1,0),(-1,-1,0),(1,-1,1),(-1,1,-2)],0,0,0,0,0,0,0,0,2552807653609904849076479014754059030708969756689569371653627831114458542300303247958327688385900231600047647152659973542109739161338987639470726805794370167049754577565244679149364904976617944134745330058248347298644009666205597188621409,115871591984766726282422033761963726805986146723151214131832929,[⟨1,-1,0,8⟩,⟨1,-1,1,9⟩,⟨1,-1,2,8⟩,⟨1,-1,3,9⟩,⟨1,-1,4,9⟩,⟨1,-1,5,8⟩,⟨1,-1,6,7⟩,⟨1,-1,7,5⟩,⟨1,-1,8,6⟩,⟨1,-1,9,8⟩,⟨1,-1,10,7⟩,⟨1,-1,11,7⟩,⟨1,-1,12,5⟩,⟨1,-1,13,6⟩,⟨1,-1,14,7⟩,⟨1,-1,15,7⟩]⟩,
⟨1,1,-1,0,0,[(1,1,0),(-1,-1,0),(1,-1,4)],1,-1,4,2,0,0,0,0,16621183365411400843204591975440109129124487217385746153388883179909542352131182560013744629799268070571256247925156991480962610923161446503240987095558259636449282756437957450619646920541001036216341488291097007551157597932802645186195283046694211272074527348620790924534846411768312490451664292344604870866432707128943152128209937683803615700680646863604771125860985384625663288894512032030522715300167378558785822494092844531108227580195950956139245386331149413668579556461,47684482973203177210240028317156821300313107479605776550446909830527916982837101180333387611056409265698107341488944657066093,[⟨2,-2,0,15⟩,⟨2,-2,1,15⟩,⟨2,-2,2,14⟩,⟨2,-2,3,15⟩,⟨2,-2,4,15⟩,⟨2,-2,5,14⟩,⟨2,-2,6,13⟩,⟨2,-2,7,11⟩,⟨2,-2,8,12⟩,⟨2,-2,9,14⟩,⟨2,-2,10,13⟩,⟨2,-2,11,13⟩,⟨2,-2,12,11⟩,⟨2,-2,13,12⟩,⟨2,-2,14,13⟩,⟨2,-2,15,13⟩]⟩,
⟨0,0,0,0,0,[(0,1,0),(0,-1,0),(1,0,1),(-1,0,-1)],0,0,0,0,0,0,0,0,2482869830728834893415339976727208283506299999968745623856683064559567189182333885440652407045959211193352772068724718641962013899997840527031939214100382664125445566591263865519803519148703653614142296360212876479012949395586898619138144,177041372035529750060090330688894527928722767631019672030193760,[⟨1,0,0,4⟩,⟨1,0,1,5⟩,⟨1,0,2,4⟩,⟨1,0,3,6⟩,⟨1,0,4,6⟩,⟨1,0,5,5⟩,⟨1,0,6,3⟩,⟨1,0,7,5⟩,⟨1,0,8,6⟩,⟨1,0,9,5⟩,⟨1,0,10,4⟩,⟨1,0,11,7⟩,⟨1,0,12,4⟩,⟨1,0,13,4⟩,⟨1,0,14,5⟩,⟨1,0,15,6⟩]⟩,
⟨1,2,0,0,0,[(0,1,0),(0,-1,0),(1,0,2)],1,0,2,2,0,0,0,0,718746588726724117266716064990534341692013547288602618648978120498623858843966798637251848839187387752760936088279062311265769650447254856780519742349018349590232710703202124654857445221659884942190821520301330871779653479281000495006784904157493865190091028874602620494928064841273610410997356647650949723597109304074855308825858985341109985521164739437764901051716923722095042282266700371814029042689468207427314849398468053946546862945519066394249560373919359857424544350606248242357643502774615410934716849125162020394657315520229369488386181241178228384038719634269665721205463012387000905876341369499139960083017898362942877101079872901328186352196227126361194360073285570472488040163428576679715859629901873709664025792047238546971405618582177007610093225574281520549766612444566614915643762683942609770434234432227209596398795967461272366286280181226021267397665769461984278259679368358823533937194099968252785821529465009745429847458324819354425445,14118409767448724900110602076155715405218206619947268623626612381202238576171570379909209968817662989329132941040893921940595208054437101450664351824606929896759731562203869441883781958480248420639115948075709229991054927194088962191566300125495871589,[⟨2,0,0,7⟩,⟨2,0,1,8⟩,⟨2,0,2,7⟩,⟨2,0,3,9⟩,⟨2,0,4,9⟩,⟨2,0,5,8⟩,⟨2,0,6,6⟩,⟨2,0,7,8⟩,⟨2,0,8,9⟩,⟨2,0,9,8⟩,⟨2,0,10,7⟩,⟨2,0,11,10⟩,⟨2,0,12,7⟩,⟨2,0,13,7⟩,⟨2,0,14,8⟩,⟨2,0,15,9⟩,⟨3,0,0,10⟩,⟨3,0,1,11⟩,⟨3,0,2,10⟩,⟨3,0,3,12⟩,⟨3,0,4,12⟩,⟨3,0,5,11⟩,⟨3,0,6,9⟩,⟨3,0,7,11⟩,⟨3,0,8,12⟩,⟨3,0,9,11⟩,⟨3,0,10,10⟩,⟨3,0,11,13⟩,⟨3,0,12,10⟩,⟨3,0,13,10⟩,⟨3,0,14,11⟩,⟨3,0,15,12⟩]⟩,
⟨0,0,0,0,0,[(-1,0,0),(1,0,0),(0,1,1),(0,-1,-1)],0,0,0,0,0,0,0,0,2565550746393293828915086218334175387495603166274561662253783599730372949538601474366139130620703443939197665792673146838515315930088629570463604913581672195219657367033405621225606734814980598588071346021590634019466786735136736807101545,177141817924757666172057376489615549988139130933235190673181920,[⟨0,1,0,4⟩,⟨0,1,1,5⟩,⟨0,1,2,6⟩,⟨0,1,3,7⟩,⟨0,1,4,5⟩,⟨0,1,5,6⟩,⟨0,1,6,7⟩,⟨0,1,7,10⟩,⟨0,1,8,10⟩,⟨0,1,9,8⟩,⟨0,1,10,7⟩,⟨0,1,11,10⟩,⟨0,1,12,9⟩,⟨0,1,13,8⟩,⟨0,1,14,8⟩,⟨0,1,15,9⟩]⟩,
⟨1,0,1,0,0,[(-1,0,0),(1,0,0),(0,1,2)],0,1,2,1,0,0,0,0,16704082104566620517305991940616659599464274774346461645217172207331110010499358684026198194929013675010281384890095913524942653287776787664270663925176801046971831561544362538852041258044681857266013029408732110741028397147916034312379994440853701925131429700534884561206338012298544040883985485649839838137346002706055162075091373285242251612799015140371910257115268361791995235173743855324271376378236276398252817842521386068892811935323701197805691493041662256802736232565,72890318578906097748249510961740869248977398019779497296447684273063736269188502861552020456052844170436706703918899867602069,[⟨0,2,0,11⟩,⟨0,2,1,11⟩,⟨0,2,2,12⟩,⟨0,2,3,13⟩,⟨0,2,4,11⟩,⟨0,2,5,12⟩,⟨0,2,6,13⟩,⟨0,2,7,16⟩,⟨0,2,8,16⟩,⟨0,2,9,14⟩,⟨0,2,10,13⟩,⟨0,2,11,16⟩,⟨0,2,12,15⟩,⟨0,2,13,14⟩,⟨0,2,14,14⟩,⟨0,2,15,15⟩]⟩,
⟨0,0,0,0,0,[(-1,-1,0),(1,1,0),(-1,1,1),(1,-1,-2)],0,0,0,0,0,0,0,0,2489253809406160169455576960322582229826601204427627997442918007556580497359759886354495553602105572334540393180199095938752703471356905464034025034003637575279223682171687174965728308263585633509210147515167723748704136327784215058998393,177229513546766342687797939166907709451775602783013040191270123,[⟨-1,1,0,6⟩,⟨-1,1,1,5⟩,⟨-1,1,2,6⟩,⟨-1,1,3,5⟩,⟨-1,1,4,4⟩,⟨-1,1,5,5⟩,⟨-1,1,6,7⟩,⟨-1,1,7,9⟩,⟨-1,1,8,9⟩,⟨-1,1,9,6⟩,⟨-1,1,10,6⟩,⟨-1,1,11,9⟩,⟨-1,1,12,8⟩,⟨-1,1,13,7⟩,⟨-1,1,14,7⟩,⟨-1,1,15,8⟩]⟩,
⟨1,-1,1,0,0,[(-1,-1,0),(1,1,0),(-1,1,4)],-1,1,4,2,0,0,0,0,16869798469037662992045395457739636865341829029278202156274462564115387680825309799841054240039271365901558310763212926783896882582627560380055467809303302177712047834795997591424574067028268361270647146781793025571488681869565534428788850170355484863924000996754500261379034294917340478994459549580974006230386766820659530251196196616346779015352186875429326631711883841113380378025271034763578443079456392696947018533939897375502822842043378681175879233011008522520007664761,72931638980667253332176013636832622861990931321557300957838931672150050321569538399290313654616608324042472396069190177336569,[⟨-2,2,0,12⟩,⟨-2,2,1,11⟩,⟨-2,2,2,12⟩,⟨-2,2,3,11⟩,⟨-2,2,4,10⟩,⟨-2,2,5,11⟩,⟨-2,2,6,13⟩,⟨-2,2,7,15⟩,⟨-2,2,8,15⟩,⟨-2,2,9,12⟩,⟨-2,2,10,12⟩,⟨-2,2,11,15⟩,⟨-2,2,12,14⟩,⟨-2,2,13,13⟩,⟨-2,2,14,13⟩,⟨-2,2,15,14⟩]⟩,
⟨0,0,0,0,0,[(0,-1,0),(0,1,0),(-1,0,1),(1,0,-1)],0,0,0,0,0,0,0,0,2444752442949345028987918802234701124489260268211244155883850197130353233406973051344482966363246067106605264889865875696299178443044767383517521246942007780006785590738072519747768226422916377150938774278584904685513406463633349441368172,177329959435993604280080223037616421734914790893623806825949292,[⟨-1,0,0,6⟩,⟨-1,0,1,5⟩,⟨-1,0,2,4⟩,⟨-1,0,3,2⟩,⟨-1,0,4,4⟩,⟨-1,0,5,3⟩,⟨-1,0,6,3⟩,⟨-1,0,7,5⟩,⟨-1,0,8,4⟩,⟨-1,0,9,1⟩,⟨-1,0,10,2⟩,⟨-1,0,11,3⟩,⟨-1,0,12,4⟩,⟨-1,0,13,3⟩,⟨-1,0,14,2⟩,⟨-1,0,15,3⟩]⟩,
⟨1,-2,0,0,0,[(0,-1,0),(0,1,0),(-1,0,2)],-1,0,2,2,0,0,0,0,729804212978587949229537694336228576543971092421892360442120266128457914670388488961001115699039355839516796896186504652259620949143813934105157584999109327290077718122982248085024105365911443578308524195961472508809004931792081380331180329836942341657174708105018421988128687707114860209219060996971486643933188974212692336365195889767210239410277378958347977343606916256037085411862211962444202552850206978522819616341759420661555618050632403032280279739442886188281504111011997582132242241900418457965869454949474916252029686949592513206953579518297371272168214071319446562908234008531196753255587709950682141720935110375611153520028850449269132844948958541737001842523876204453843038340818163563057009538825537360479922001867115353313676711658499757600128483233505473344925540084960266042572505522003478707300956959769019560824797984987994349945977116716983158519658194257888163416992397515040322247718504159017162506237919050731711380164363981429518956,4964869268558010225821810664471940569604778969191160588768556679231593872534694723053747785726257400282837354974428128423875973170051678092203214555221664162999408433035060946731394901054061752974221239643684691347110688072759644128742626404982426220,[⟨-2,0,0,9⟩,⟨-2,0,1,8⟩,⟨-2,0,2,7⟩,⟨-2,0,3,5⟩,⟨-2,0,4,7⟩,⟨-2,0,5,6⟩,⟨-2,0,6,6⟩,⟨-2,0,7,7⟩,⟨-2,0,8,6⟩,⟨-2,0,9,4⟩,⟨-2,0,10,5⟩,⟨-2,0,11,5⟩,⟨-2,0,12,7⟩,⟨-2,0,13,6⟩,⟨-2,0,14,5⟩,⟨-2,0,15,5⟩,⟨-3,0,0,12⟩,⟨-3,0,1,11⟩,⟨-3,0,2,10⟩,⟨-3,0,3,8⟩,⟨-3,0,4,10⟩,⟨-3,0,5,9⟩,⟨-3,0,6,9⟩,⟨-3,0,7,10⟩,⟨-3,0,8,9⟩,⟨-3,0,9,7⟩,⟨-3,0,10,8⟩,⟨-3,0,11,8⟩,⟨-3,0,12,10⟩,⟨-3,0,13,9⟩,⟨-3,0,14,8⟩,⟨-3,0,15,8⟩]⟩,
⟨0,0,0,0,0,[(-1,-1,1),(1,0,1),(1,1,-1),(-1,0,-1)],0,0,0,0,0,0,0,0,2470201331659230630302333063978986534281573588382070209596068508066094041800125858898279031808855717549348133055843723106871647974061362615265472544414084780803313211922051635619609271509461082342422130312673176411163482331176519348652130,116373821430902262260854165975109004301227048486843898462316642,[⟨1,-2,0,14⟩,⟨1,-2,1,14⟩,⟨1,-2,2,13⟩,⟨1,-2,3,14⟩,⟨1,-2,4,14⟩,⟨1,-2,5,13⟩,⟨1,-2,6,12⟩,⟨1,-2,7,9⟩,⟨1,-2,8,10⟩,⟨1,-2,9,13⟩,⟨1,-2,10,12⟩,⟨1,-2,11,10⟩,⟨1,-2,12,10⟩,⟨1,-2,13,11⟩,⟨1,-2,14,12⟩,⟨1,-2,15,11⟩]⟩,
⟨1,0,-1,0,0,[(-1,-1,2),(1,0,1),(-1,0,-1)],-1,-1,2,1,0,0,0,0,16579694031851515061187276580564058623918694283997604720774285188507372784461125101096984434613003233565397684914131063543460704059769872436585578938097013727459133272366625245518288611828953220326021567117898986242126653943307856876148949348181398854387248640493871485991734141339346973512240282829396309736062375524318315389181182089946869816093668341510726058137882130252185576955131908351251318805889111026833741658761173381681868343218127254759548545079892970219388373090,47891087888261633049631330833798629310889778185434301958647918142019583394901368262475546775282729277689512744040299787733090,[⟨1,-3,0,20⟩,⟨1,-3,1,20⟩,⟨1,-3,2,19⟩,⟨1,-3,3,19⟩,⟨1,-3,4,20⟩,⟨1,-3,5,19⟩,⟨1,-3,6,18⟩,⟨1,-3,7,15⟩,⟨1,-3,8,15⟩,⟨1,-3,9,18⟩,⟨1,-3,10,18⟩,⟨1,-3,11,15⟩,⟨1,-3,12,16⟩,⟨1,-3,13,17⟩,⟨1,-3,14,17⟩,⟨1,-3,15,16⟩]⟩,
⟨1,1,-1,0,0,[(1,0,2),(-1,-1,1),(1,1,-1)],1,0,2,1,0,0,0,0,16082343023481448441232696427799837938083142574455847278849674084303192181712141304612543710340542628096002987818358496649186468115036578502011901494442551833424957787442409374587098542591283884801814793221730716489246428509161727835107509623868199924488885818630013900810501301966355378326782865178367587156375875912989896844475041202414100748393986497457206129403579843089212639532610353119586898834613842142538931356792213640216124500320438109194934567148238215845865701486,47911748704873710729303462318871972993443354673255156720328057408759596448242870429607585165674358727338422328981490651498606,[⟨2,-3,0,20⟩,⟨2,-3,1,20⟩,⟨2,-3,2,19⟩,⟨2,-3,3,20⟩,⟨2,-3,4,20⟩,⟨2,-3,5,19⟩,⟨2,-3,6,18⟩,⟨2,-3,7,16⟩,⟨2,-3,8,16⟩,⟨2,-3,9,19⟩,⟨2,-3,10,18⟩,⟨2,-3,11,16⟩,⟨2,-3,12,16⟩,⟨2,-3,13,17⟩,⟨2,-3,14,18⟩,⟨2,-3,15,17⟩]⟩,
⟨2,0,-1,1,-1,[(-1,-1,2),(1,0,2)],-1,-1,2,1,1,0,2,1,703023101936988362317867400115003955086212120936399447185709080765216597802557711836008930503894384674789976898249528909748211977891215961153094412550086501021844269847432461701157175606629759239228184859538843221719694213493944524655012990175926686683723515474299767850995695287543218577320560895271604749076884651322900509314375397411343793419053567567040359290355908040612167209007082995631904983975600406242658686477018275081150372249835657912848955661644478628327779856588538714737230870021328564581051666355790344132474925989117777424554636942434275198125601689024561301565492244570436403998683125455875142491338994894937089672645853982067469730421982126212807862986329393032367578344943478293010208402691052717399579430814801397854851656361379197942879676090482709909174849047324507697551045275048939137067527277936165934337530992735705663708973505361376819164880099084640741976643430825125425059524203764925643283698135527114562357879195678830,8111617273942364963825312963544937916723300216697041022688141091804704429532759175599157740173905139340869208270991100726861028511391711804789634608859791354189128152417980021216930328871548904127927714073959134645289411697789891600255000385894074478,[⟨2,-4,0,26⟩,⟨2,-4,1,26⟩,⟨2,-4,2,25⟩,⟨2,-4,3,25⟩,⟨2,-4,4,26⟩,⟨2,-4,5,25⟩,⟨2,-4,6,24⟩,⟨2,-4,7,21⟩,⟨2,-4,8,21⟩,⟨2,-4,9,24⟩,⟨2,-4,10,24⟩,⟨2,-4,11,21⟩,⟨2,-4,12,22⟩,⟨2,-4,13,23⟩,⟨2,-4,14,23⟩,⟨2,-4,15,22⟩]⟩,
⟨1,1,-1,0,0,[(0,-2,2),(1,1,1),(-1,-1,-1)],0,-2,2,2,0,0,0,0,16662633169809787174216352673868394513695462597229949035675767299268224443442706812762598974329839003875717894777407144173557276626487281637757672006787082861082723341963010866019933214473916841696384842198087146318664771144434567790569538771484115248857452110683154930879182921929282174093419454696172397828468250259640830838714444055080219767037239472070533730606994388231835359630983741440087985451764988146481941922814581233688843671289238545146690518240870400398965444707,47953069746995625914587722213718065647042183261311687787858204048266901049196406468025415533012722659100305656601552595224675,[⟨2,-1,0,10⟩,⟨2,-1,1,11⟩,⟨2,-1,2,10⟩,⟨2,-1,3,12⟩,⟨2,-1,4,12⟩,⟨2,-1,5,11⟩,⟨2,-1,6,9⟩,⟨2,-1,7,8⟩,⟨2,-1,8,9⟩,⟨2,-1,9,11⟩,⟨2,-1,10,10⟩,⟨2,-1,11,10⟩,⟨2,-1,12,8⟩,⟨2,-1,13,9⟩,⟨2,-1,14,10⟩,⟨2,-1,15,10⟩]⟩,
⟨2,1,-1,2,0,[(0,-2,2),(1,1,2)],0,-2,2,2,1,1,2,2,1396763386460704002460301319563158444046410923629156527300263557710180673561088626035362839670669046475743839394244927289928519686984463294996730902722780015079626318123559952265721355718900663269346493976215633649888026077667817117696909756347384512073048813851095111454980654399527882533477298076929650587583153966532260074721259381502159801091708274924448787225343919110900331642303725708542871671317162275905250299172521868014669730360379011917704460198373540969382321886833800499711770879955180224700312667647714171106291501207986448902648214682462797549222901679672243933537986280730117907458727019037054894559414434642311995986377054967575059715827778284946846266046138710628646025435002597809794348386448740348323096698165468753073136198612198241136037496001664910236889256099983392658798473572090555643336282952353011940958794098651162261530587820657093709061305564426529194315379437130517648608562246351622993481296439913928809035719030964067597200511250051071580005069404764318114990639110468089211411061183591794125080152284670616979620596062074811215454758094969858975718309353956048596898126582171000499858707933385186340037790386979752009752018393894311190166565603322968999711905962833703880086123203086378951488794503463086550089027663712909755422553035342758504870015210934016148921836526666907767125943424988831332937842097983470591630921280961613376888807182206256228689781393809325113890184964453935523818983627873073938218461800357948978595280081367510129820952325170074867505093539650695106409470126753396343499567249595446036674862160103780015719519923921385119738843581684225051671241869013950368542827816831318441635186237008165121943021365312783476471513689776255571195579261734759871710443362325363937285033756023011304715614603116743069836764614845203872999465533154014283847994622353680397224959693172032821521168427928845440652478187207376714744043664257622897702402356215929955796081,283776027496612056732269603086729864006750450355262356334938907506915276804196250096038933085951220904165276017033606559740314683532580208224467414516898542287624733048882211603528808830203924928187066303096369737656885014852677355230204556633856349215526279931246012808565969289505043026800213462344892981416166256506279811031210287561220462579086390295576989785473029960638408447498810565017537677847910117600573083013970827778042448180296700660381826438092837171193795986123063947111465134953736305,[⟨3,-1,0,13⟩,⟨3,-1,1,14⟩,⟨3,-1,2,13⟩,⟨3,-1,3,15⟩,⟨3,-1,4,15⟩,⟨3,-1,5,14⟩,⟨3,-1,6,12⟩,⟨3,-1,7,11⟩,⟨3,-1,8,12⟩,⟨3,-1,9,14⟩,⟨3,-1,10,13⟩,⟨3,-1,11,13⟩,⟨3,-1,12,11⟩,⟨3,-1,13,12⟩,⟨3,-1,14,13⟩,⟨3,-1,15,13⟩,⟨4,-1,0,16⟩,⟨4,-1,1,17⟩,⟨4,-1,2,16⟩,⟨4,-1,3,18⟩,⟨4,-1,4,18⟩,⟨4,-1,5,17⟩,⟨4,-1,6,15⟩,⟨4,-1,7,14⟩,⟨4,-1,8,15⟩,⟨4,-1,9,17⟩,⟨4,-1,10,16⟩,⟨4,-1,11,16⟩,⟨4,-1,12,14⟩,⟨4,-1,13,15⟩,⟨4,-1,14,16⟩,⟨4,-1,15,16⟩]⟩,
⟨1,0,1,0,0,[(0,2,2),(1,0,1),(-1,0,-1)],0,2,2,2,0,0,0,0,16745531829906683849415741599801306775053235317579056320890830943844719690514985447549120255465821311753738874807710160687071522973561028574056326025035293340388946431942074345904039133485524055133170081496085503473145098244650041266686437872404526228996601181997235017751022388627985066268551196256363361248459609349929696709666569606835092040872384211830937940146952575890058339291025806751520494082426355427993814613358643329760814299497153974824663103829021233219609141351,73117584310576631267312943938058044714822333627093042489798592998060359415021659746710361242194836409545379850640915921177735,[⟨1,1,0,6⟩,⟨1,1,1,7⟩,⟨1,1,2,8⟩,⟨1,1,3,10⟩,⟨1,1,4,8⟩,⟨1,1,5,9⟩,⟨1,1,6,9⟩,⟨1,1,7,11⟩,⟨1,1,8,12⟩,⟨1,1,9,11⟩,⟨1,1,10,10⟩,⟨1,1,11,13⟩,⟨1,1,12,10⟩,⟨1,1,13,10⟩,⟨1,1,14,11⟩,⟨1,1,15,12⟩]⟩,
⟨2,2,0,0,1,[(1,0,2),(0,2,2)],1,0,2,2,0,2,2,2,1403712458035126309928221211832010305934381945715417917846094853604638549881498218424176358558659820557266874689186394796630804350941107169036740477457305700278672791463383033310788106937795456547513509129646398263643734300030713029792461301818335516843575579183010064468392312295985866680988055812571778147962666441580345303166335078251866071499890429538584033437767667634429169448178200604090708462700409718521573823677538515025498617825358004926766872279086468750215186319394329467682356504134230162015909810885617677011789521040635327348906387030486354271675115445926738772119299224702643806615515582539016206587162659780043521418786818927789057590657650036916473374693936565343966380298850460447940190928769486563874651597132966709183811954407042442031967012642283984804562981062722982212573771959062256770930000699409290313208476040560886975987996229705769188423003792923602948107563871663132544350846929743021957232261935889392944508865512094094946487249904016551619461199269333026706247356083184933103895220492465807106953625046337956936532407050745327119831684065688669818351278572100546989804471192606910873259500103481766332473163884959491034220529131094770858586514432752971428243063552568945730596018390629567098318843701267341568703840851771752646114401233728231892240310059009629756743819537804001908146690135755728131440530183037518981023586765267676960882885066347314689971462427497707885314363421504130304271371029494420790625092646086960743972016278468166982551314437087572871046883390378648977969805313787954757108806011248894716740691725858121833966577790954562598084383593005898521546935066536795272860044367342635503941888054181304471547500979066593410299673976770016793690638603401429042175861334467302505258528585748786270116545672158283499468085945294159796156739778482694433481872562894836160779720336378879267174806036305923870366481387836979713551307733272525855863986972044000631574643,405737637055847566573112446966668356819002823703449898000761159669595932287133493237486182700315328228185497234116608549801686525937967313648560645812536873664289559029726795987730415801695309954443205607670235100086902815145309936216780598757653196880552146151831589770046815043438872308649863859768439351736035080881686227645051788580459940459136804773631002290536161045120633757742595065087826480739966580817930253740952608830163587672210906650159871356680299895634007382972576818347015985654041747,[⟨2,1,0,9⟩,⟨2,1,1,10⟩,⟨2,1,2,11⟩,⟨2,1,3,13⟩,⟨2,1,4,11⟩,⟨2,1,5,12⟩,⟨2,1,6,12⟩,⟨2,1,7,14⟩,⟨2,1,8,15⟩,⟨2,1,9,14⟩,⟨2,1,10,13⟩,⟨2,1,11,16⟩,⟨2,1,12,13⟩,⟨2,1,13,13⟩,⟨2,1,14,14⟩,⟨2,1,15,15⟩,⟨3,1,0,12⟩,⟨3,1,1,13⟩,⟨3,1,2,14⟩,⟨3,1,3,16⟩,⟨3,1,4,14⟩,⟨3,1,5,15⟩,⟨3,1,6,15⟩,⟨3,1,7,17⟩,⟨3,1,8,18⟩,⟨3,1,9,17⟩,⟨3,1,10,16⟩,⟨3,1,11,19⟩,⟨3,1,12,16⟩,⟨3,1,13,16⟩,⟨3,1,14,17⟩,⟨3,1,15,18⟩]⟩,
⟨0,0,0,0,0,[(1,1,1),(-1,0,1),(-1,-1,-1),(1,0,-1)],0,0,0,0,0,0,0,0,2495687517226008589979547471139219247854840407552054756770352380524019584274202187927420052558518873315551681702369644789498994843984211234937913718082266833479241210421792370881466039167214993520676015307125486272580681040606535886186602,177844939149249020814784736397575598596175350662840130738400489,[⟨-1,2,0,10⟩,⟨-1,2,1,10⟩,⟨-1,2,2,11⟩,⟨-1,2,3,12⟩,⟨-1,2,4,10⟩,⟨-1,2,5,11⟩,⟨-1,2,6,12⟩,⟨-1,2,7,15⟩,⟨-1,2,8,15⟩,⟨-1,2,9,13⟩,⟨-1,2,10,12⟩,⟨-1,2,11,15⟩,⟨-1,2,12,14⟩,⟨-1,2,13,13⟩,⟨-1,2,14,13⟩,⟨-1,2,15,14⟩]⟩,
⟨1,0,1,0,0,[(1,1,2),(-1,0,1),(1,0,-1)],1,1,2,1,0,0,0,0,16248140462262726289984490838531119774271710270071474159199639447723791292800544808024484698603152188693467896020146942204458849685047225510699751646226664805428000678122088305390702001962425705409134984372005602546961936799763371024621030319092534591057217732000122176781995464264122109747612909961575056662898215499949873609793777802804476090683127500094008788997078985910403896683967843297591703724685954444425749538045125530548307561340158762021234512504399353981426589815,73179565873759504045239261592236598637309566821830239384417678295992232195025539520747330993318430171672757155581583530314997,[⟨-1,3,0,16⟩,⟨-1,3,1,16⟩,⟨-1,3,2,17⟩,⟨-1,3,3,18⟩,⟨-1,3,4,16⟩,⟨-1,3,5,17⟩,⟨-1,3,6,18⟩,⟨-1,3,7,21⟩,⟨-1,3,8,21⟩,⟨-1,3,9,19⟩,⟨-1,3,10,18⟩,⟨-1,3,11,21⟩,⟨-1,3,12,20⟩,⟨-1,3,13,19⟩,⟨-1,3,14,19⟩,⟨-1,3,15,20⟩]⟩,
⟨1,-1,1,0,0,[(-1,0,2),(1,1,1),(-1,-1,-1)],-1,0,2,1,0,0,0,0,16911248273436049323057156156167922249912804409122405038561346683474069772136834052589908584569842299205945914464276498272864373374416094408123885927915006258647340670538882593277494473557618224426835118952374055249409208152687930412926340447909724523479596681408906504339193744260560581858075338490661569531534160090217588415024550333615762938202742326223253165115885052413340698677161092459085891853031413245584611555606097485628094303438768016793657921138299588758718228586,73200225754459701449316391648815819174117339134827460159718842662150055055239133230274728132377612767079569741423390215720170,[⟨-2,3,0,16⟩,⟨-2,3,1,16⟩,⟨-2,3,2,17⟩,⟨-2,3,3,17⟩,⟨-2,3,4,16⟩,⟨-2,3,5,17⟩,⟨-2,3,6,18⟩,⟨-2,3,7,21⟩,⟨-2,3,8,21⟩,⟨-2,3,9,18⟩,⟨-2,3,10,18⟩,⟨-2,3,11,21⟩,⟨-2,3,12,20⟩,⟨-2,3,13,19⟩,⟨-2,3,14,19⟩,⟨-2,3,15,20⟩]⟩,
⟨2,0,1,-1,1,[(1,1,2),(-1,0,2)],1,1,2,1,-1,0,2,1,717085309612013927146388392962124662397576386613163382643699232014020888020510922819255030837267280793191943083798071027041445724608625285878334417572077855992459114346117798737365137997228730914589242479497898974680372548655514969640539135769633027387200297939150335674482229301195082071269714412550139943472187298960538098268611185039790559718367187092037483205953544640190483495109832452377276900941318587995596466510776356479222404309166761369783795785871764302815332975713681072587899689415442907345350702374812546694553846794104497645427922039931053943165309192524780272745804967081310695656814354498107688666878500582704683848527867226710613336721387298034619295026634861025683652927911698509190208282232646829024227369353871827874514669439259464139532337299630607943710413823477026814382703441060696674680215823608382810926628836019154173263896352620472100601386637030356146342393939834314721729852648344452648878664228585196544192093912948855,12391194663298163225402157084790579988188770883143274568185417577644646041371537788058668875947986295659040334869545290596365036015757779467996910087974830087748138285013006657884987579196150876079280526902593131670076846132295865330948240084477873399,[⟨-2,4,0,22⟩,⟨-2,4,1,22⟩,⟨-2,4,2,23⟩,⟨-2,4,3,23⟩,⟨-2,4,4,22⟩,⟨-2,4,5,23⟩,⟨-2,4,6,24⟩,⟨-2,4,7,27⟩,⟨-2,4,8,27⟩,⟨-2,4,9,24⟩,⟨-2,4,10,24⟩,⟨-2,4,11,27⟩,⟨-2,4,12,26⟩,⟨-2,4,13,25⟩,⟨-2,4,14,25⟩,⟨-2,4,15,26⟩]⟩,
⟨1,-1,1,0,0,[(0,2,2),(-1,-1,1),(1,1,-1)],0,2,2,2,0,0,0,0,16330998723556570526256203636336246616192502234148952621341510008961002539259417855157845005152044330709539453503198610652781410136515287684968267394868776006164848401683108343180896050881392894493719893032524395920259469111135833765067381330992236914926409699133102491818857592465890362896500275171089539138745965891047254072869139306734657131568862012388850178080794102222632491888366250063959816238153443447376133778774009532918538062374842166805267870424173063271497722490,29296616633026881303309970688065659066228633896901846251796812223591133530128922194906332871531641386643404686232950004468972,[⟨-2,1,0,8⟩,⟨-2,1,1,7⟩,⟨-2,1,2,8⟩,⟨-2,1,3,7⟩,⟨-2,1,4,6⟩,⟨-2,1,5,7⟩,⟨-2,1,6,9⟩,⟨-2,1,7,11⟩,⟨-2,1,8,10⟩,⟨-2,1,9,8⟩,⟨-2,1,10,8⟩,⟨-2,1,11,9⟩,⟨-2,1,12,10⟩,⟨-2,1,13,9⟩,⟨-2,1,14,9⟩,⟨-2,1,15,9⟩]⟩,
⟨2,-1,1,-2,0,[(0,2,2),(-1,-1,2)],0,2,2,2,-1,-1,2,2,1424559669444820850706221729253649800826500333034718195152544847205895309819003494953528726418144483520155106289678159399527350133259836239594154696225836195611703778557936573691384601837429854040280150430563445227064365092670657744261096202964290463347059406853779318658523506546809353906481804289209722394197651853422612991189753784292768395441178089432591733552515234194804581921847566692174587200657165300016767218912458240978034327451833070454335301916750833033909769421732144737669815729349893048469591662692216192431833564169766061676913535920632879562109313469007514968699434217068470723170066524723830660337982772544993762004775037183004414402969537129882869388753651187063722388507137208242879580899753736895147916092161910586141121807921011377885440369342993810155590229833229994290947217137995344098025627475929280901117844970983058552119191555790091168848977310843498479281288029674679807355615458411602974087376998174824448073796721805099852677123675360349521189660078366855157575441792297932429134632699922555216238186802979844205340545942697614801452614747556827992016224164997255589114574179105022742701931075998715306958395886654855408381959903709553825930076544116493766123332013394335996462617185164315563755308960596926616946619665476578853727636766978258242527280477659857136774125425653045552179446385748727962733617842165192586049195259355053752206119566648726382505870051983754933439912635352353554196244583817624653194774848621979966844964205017979601683843944313069931985373568992642316585639696160608510423453602029405509070562901042790396223656788722953412955502276254157946429006582595950683623763103471564393689899077891018137379246662412704512366789547377326275134457290719366079685243224733804602686184918517679129387264355996909475676796780202881541856914654901914222868508532677722134138223322638336694137978236527715397670330224814045675259010089482423883614267063306301611829882,143590269381056157400902629207647975978070249206257552953524637812926344503255043672470274738819350035309834016897682868139590592805210988621719545247061996513209485725274307567391762611082887697840744268541375954323744441403769805168453501387138226145795003823797526237387371345516490000974646031301308002222259076003147409807342556600893312602488372485701000811678431245228848772553219057032440539239266874572017134041437495713738086795733533828513162387437783327418502171272811721656122128329559276,[⟨-4,1,0,14⟩,⟨-4,1,1,13⟩,⟨-4,1,2,14⟩,⟨-4,1,3,12⟩,⟨-4,1,4,12⟩,⟨-4,1,5,13⟩,⟨-4,1,6,15⟩,⟨-4,1,7,16⟩,⟨-4,1,8,15⟩,⟨-4,1,9,13⟩,⟨-4,1,10,14⟩,⟨-4,1,11,14⟩,⟨-4,1,12,16⟩,⟨-4,1,13,15⟩,⟨-4,1,14,14⟩,⟨-4,1,15,14⟩,⟨-3,1,0,11⟩,⟨-3,1,1,10⟩,⟨-3,1,2,11⟩,⟨-3,1,3,9⟩,⟨-3,1,4,9⟩,⟨-3,1,5,10⟩,⟨-3,1,6,12⟩,⟨-3,1,7,13⟩,⟨-3,1,8,12⟩,⟨-3,1,9,10⟩,⟨-3,1,10,11⟩,⟨-3,1,11,11⟩,⟨-3,1,12,13⟩,⟨-3,1,13,12⟩,⟨-3,1,14,11⟩,⟨-3,1,15,11⟩]⟩,
⟨1,0,-1,0,0,[(0,-2,2),(-1,0,1),(1,0,-1)],0,-2,2,2,0,0,0,0,15999404478460598819968703128822788615671485535810564513547382344880383607449790762141421300576931582002531746602872193756816738520847780972931432223586715503809696170828388446823302101555536447815816651340979607572208154624399006881048084592494376445221954707319345740473511199296180627954987271729539207087184455902758267943673736981497480126606586594641561905111458630328808637719760322236557884200268737613510334257521389436599144047815903616161077181658692351292993041020,28986711403184851719409077391343830276214615979098027947791208137963321489474673879202418243702788994013694645801859320613500,[⟨-1,-1,0,12⟩,⟨-1,-1,1,11⟩,⟨-1,-1,2,10⟩,⟨-1,-1,3,9⟩,⟨-1,-1,4,10⟩,⟨-1,-1,5,9⟩,⟨-1,-1,6,9⟩,⟨-1,-1,7,7⟩,⟨-1,-1,8,6⟩,⟨-1,-1,9,8⟩,⟨-1,-1,10,8⟩,⟨-1,-1,11,5⟩,⟨-1,-1,12,8⟩,⟨-1,-1,13,8⟩,⟨-1,-1,14,7⟩,⟨-1,-1,15,6⟩]⟩,
⟨2,-2,0,0,-1,[(-1,0,2),(0,-2,2)],-1,0,2,2,0,-2,2,2,1431505354541803629562181687876042423519291343009533269333797281139679645125168658675994578458665544583762806656596685004285453790600543240931773639259001590286538420325765262550425310651228938002780291474863851419502657542809504884151565096425871002273368250747960478946588962914209095819701673327105334021025324048430010678626231335077896460408203179890722517071660096493241890705197505724909276665392496850752195989313360951005443190889372369255215469909259684070309528593345677900495006039471034284690347544098755288115558064396967663910057496276782591777483448775131513056430926420907539096172198709608021942866210843000973497110545371390018312726686977825179077127708307709875086110049862616848465849861112176866008249319118124075352116216801776037686345669485308320947234490289508927435647401331631329760307158339484015025581295023091277662807008037503666278329907958276308185790438722014646555321899905630421847961471462595884099320445514439238595556624981764714188111826202299897425761799163278282600547332156795938879760794136657002360867787796099305405075568999203693099099398336114805631869657075260457026916017311653219398467805242163667916580290545237616941372809845592098834148515661679380929953246470381801025305857650369149379920941785330421132240103367890218928171992494908285676325400578102706863507024059803739294150772510885089333600175713276705684252049214514333756163506626863895651972657541178283025002995685864808324547990278624015592851074477124277356977917923216858590075083264658184952112559783552838939662734718866241689424658673816540594221915010579572835606447233001230981598389706474088729793507222600884280887012428136289078759766303760308624506454770807698777197666476735306699146429658645301716356357508261254578617612853375412039134867391626951677827874345732075265549425238470538965248118226401690972443188436825348976250550568609792081088357148848098077523410228232023846810236,191854223247533070871205225530013065467616831625445222257007828425675118891015416799925235692264596255280858266077129302857400101488492253470574071041418276623333099956742322577774153517923087862799011494969228743722278499336903160098728882337814720920334312255661673732919437953976728796932746219741387462410823466228136911402919942011092647971982663943541514466612008325709563033515962623031368441339147825944016364095181327599189178420245785700276725573930085627855995397110994334499829599754488444,[⟨-3,-1,0,18⟩,⟨-3,-1,1,17⟩,⟨-3,-1,2,16⟩,⟨-3,-1,3,14⟩,⟨-3,-1,4,16⟩,⟨-3,-1,5,15⟩,⟨-3,-1,6,15⟩,⟨-3,-1,7,13⟩,⟨-3,-1,8,12⟩,⟨-3,-1,9,13⟩,⟨-3,-1,10,14⟩,⟨-3,-1,11,11⟩,⟨-3,-1,12,14⟩,⟨-3,-1,13,14⟩,⟨-3,-1,14,13⟩,⟨-3,-1,15,12⟩,⟨-2,-1,0,15⟩,⟨-2,-1,1,14⟩,⟨-2,-1,2,13⟩,⟨-2,-1,3,11⟩,⟨-2,-1,4,13⟩,⟨-2,-1,5,12⟩,⟨-2,-1,6,12⟩,⟨-2,-1,7,10⟩,⟨-2,-1,8,9⟩,⟨-2,-1,9,10⟩,⟨-2,-1,10,11⟩,⟨-2,-1,11,8⟩,⟨-2,-1,12,11⟩,⟨-2,-1,13,11⟩,⟨-2,-1,14,10⟩,⟨-2,-1,15,9⟩]⟩]

def cfg : GalCert.Cfg 16 := ⟨adj, (0, 0, 6), 6, regsData, 0, 6⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hc : cfg.check = true := by decide +kernel

theorem hV : cfg.vbound 27 = true := by decide +kernel

theorem hball : ∀ n, ball n = GalCert.ball cfg.adj cfg.x0 n
  | 0 => rfl
  | n + 1 => by rw [ball, GalCert.ball, hball n]; rfl

theorem ha (n : ℕ) (hn : 1 ≤ n) : a n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a, hball, hball]
  exact GalCert.Cfg.card_step hc k

set_option maxHeartbeats 4000000 in
theorem hrec : ∀ k, (([(1, 19), (-1, 18), (1, 17), (-2, 16), (2, 15), (-2, 14), (1, 13), (-1, 12), (1, 11)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem hgfw : ∀ n < 27 + 2 * cfg.L, (((GalCert.csOf [1, -1, 1, -2, 2, -2, 1, -1, 1]).map fun p => (p.1, p.2 + 10)).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem hsmall : ∀ n < 19, GalCert.conv a [1, -1, 1, -2, 2, -2, 1, -1, 1] n = ([1, 3, 5, 6, 7, 7, 5, 5, 0, 3, -2, 2, -2, 2, -2, 1, -1, 1, -1] : List ℤ).getD n 0 := by
  have e : a = fun n => if n = 0 then 1 else (cfg.A n : ℤ) := by
    funext n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rfl
    · rw [if_neg (by omega)]; exact ha n h
  rw [e]
  decide +kernel

end P311491

open PowerSeries OMA.S_oeis_a311491 in
theorem OMA.solution : type_of% @OMA.S_oeis_a311491.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 19 := ⟨n - 19, by omega⟩
    have h := P311491.hrec k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    rw [show k + 19 - 1 = k + 18 by omega,
      show k + 19 - 2 = k + 17 by omega,
      show k + 19 - 3 = k + 16 by omega,
      show k + 19 - 4 = k + 15 by omega,
      show k + 19 - 5 = k + 14 by omega,
      show k + 19 - 6 = k + 13 by omega,
      show k + 19 - 7 = k + 12 by omega,
      show k + 19 - 8 = k + 11 by omega,
      P311491.ha (k + 19) (by omega),
      P311491.ha (k + 18) (by omega),
      P311491.ha (k + 17) (by omega),
      P311491.ha (k + 16) (by omega),
      P311491.ha (k + 15) (by omega),
      P311491.ha (k + 14) (by omega),
      P311491.ha (k + 13) (by omega),
      P311491.ha (k + 12) (by omega),
      P311491.ha (k + 11) (by omega)]
    linarith
  · have hD : ((X - 1)^2*(X^2 - X + 1)*(X^2 + X + 1)^2 : PowerSeries ℤ) = GalCert.polyOf [1, -1, 1, -2, 2, -2, 1, -1, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : (-X^18 + X^17 - X^16 + X^15 - 2*X^14 + 2*X^13 - 2*X^12 + 2*X^11 - 2*X^10 + 3*X^9 + 5*X^7 + 5*X^6 + 7*X^5 + 7*X^4 + 6*X^3 + 5*X^2 + 3*X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 3, 5, 6, 7, 7, 5, 5, 0, 3, -2, 2, -2, 2, -2, 1, -1, 1, -1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from_s P311491.hc P311491.hV a P311491.ha _ _ 19 10 (by decide) (by decide) P311491.hgfw P311491.hsmall
