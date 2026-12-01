import OMAStatements.S_oeis_a311344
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


namespace P311344
open OMA.S_oeis_a311344

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 9) := [
⟨0,0,0,0,0,[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)],0,0,0,0,0,0,0,0,6545990991738960787898173087977376640158014075448569375749533622355134249084695087821289976680490939829467028519219554641342473102977151335944761350,43233053342598212127513371637130723328,[⟨0,0,0,0⟩,⟨0,0,1,8⟩,⟨0,0,2,2⟩,⟨0,0,3,7⟩,⟨0,0,4,3⟩,⟨0,0,5,6⟩,⟨0,0,6,4⟩,⟨0,0,7,5⟩,⟨0,0,8,5⟩]⟩,
⟨1,0,-1,0,0,[(1,0,0),(-1,0,0),(0,-1,1)],0,-1,1,1,0,0,0,0,690086880054885284438859836443020818278264742302082258872238820826327448403122221802322046650316061243110370785275572159303593197306382496770620949660132082889717981484634944794551623329116061745183506619327209308264000799320170958744071487950742654857743942810310509226305778845887589163330725004,2763959216339576109643511124702133507534498395724036203097717761837196055724,[⟨0,-1,0,9⟩,⟨0,-1,1,1⟩,⟨0,-1,2,8⟩,⟨0,-1,3,2⟩,⟨0,-1,4,7⟩,⟨0,-1,5,3⟩,⟨0,-1,6,6⟩,⟨0,-1,7,4⟩,⟨0,-1,8,5⟩]⟩,
⟨1,1,-1,0,0,[(1,1,0),(-1,-1,0),(1,-1,2)],1,-1,2,2,0,0,0,0,695211201271349060135506317534454770174540823582506945774795611571406072952114639644932519121002484672423796915043913675418735697522386688678463602308919183491204412101321706950752508990781191526080515280668223452381425894189526470113073923671619235819071730251073845861744522598237131645422417921,3678358224495241454055236347670307797968721849315843688172605630295086583841,[⟨1,-1,0,9⟩,⟨1,-1,1,2⟩,⟨1,-1,2,9⟩,⟨1,-1,3,3⟩,⟨1,-1,4,8⟩,⟨1,-1,5,4⟩,⟨1,-1,6,7⟩,⟨1,-1,7,5⟩,⟨1,-1,8,6⟩]⟩,
⟨1,9,0,0,0,[(0,1,0),(0,-1,0),(1,0,1)],1,0,1,9,0,0,0,0,96253117907256886187555179992572972008958163120041055431295099262758411647269406846627187493012804320094691832303054812575435503200211550234224678306715578836744644789330693799904098590676778031748644474016301585929254276858632863436142548362675692322021114037019792905923898462915497260807169331052404944095069200164993888814002955033998204192501185866293534957933764217280089563659460360455992245914686151819912639820418195164585615946801933908337982747320318950086412721643460450252124007765423848223696232825199159281701893526445260494614343585661286197463832247993430006571347062775109107189119003597716980958043671477896512181425122498931695354980858403456662947635321892565421367771952560240642337032584213249755407738690346324388820840023270645425462342078649572779362915620462646574534457720624964898623045851813487289417022689808131816173833328305462355796554279478581750228174373132289488314109586440450924857951136384020274551649492423488389612549190251127253861091202508817802540266367581235824322058974153558651882977222973359125092747617174810562297411197654449495246061303731504847631448678806423318416714564361162876320414727826893019153499995147864333431202161783031892435923060324670445388245772419120261303791431964676312349718182166292450437911729931117347845500670472306047606712528617922731653136362112334595146922688201385130284971566951137514491703101079579425182986523490984369751204842644138275624681661227175702065045837764932048493875403059128633990261158150693228223021826977173695045527046395882145609238591593682999396119567306986411514627628702893813428938293726529511979075949032933219018883368900830303887269662872409370423685062470212359875647914651058285004527524041749443824700643953073344568922683592010964084743131821425492902142873937972370515582261197610598646425444987510755382889855780049357008779958080532023884307938595628042214275798867364449621665674519046136126642482715985067857090857993411791870768194411075869382675574467746478558576721117942569212765039523619222585666737029999606427974466061625191689962049263505009819964823876709874389719881274391544549208970073240517963399968484668874433459272760239983751457734605695455107174479807744381656660122870867134322460628333428832454460408937844337824369029118418418692509368492339157966932278836947853155341684029071092266163505358745553927317699395541567041069884560431905661725548332490149750021677921953690268323003021871996931847568497567459934233216491604428670987170365230212298623456773109452343067847827762147759525714090901960644209832896470805803820468228815592996485211642871673848855256668770153233864546153211598188246600592907595729895092267692761047869994412808192,31014509997673049127940764450080789390699535994337259930193382092964493675375760221797325584970206124235359043033970552076330883398577409924830379394473917714216105716732617860128644305534322016735961255446269538991219110541582976897200366820347659633195429038268498647385914452415813949717921382477855337449972734168312390587071267132958542820069321765598786331532034349142076029204556681826843014694499622721991326699530531268422646369954501010020430977186221877897373125447765779400556762073098071288358498439863392139225115040144197915050341959262981793360520492275785903963514493223007120207540027875511225130944043333537088155809513763749561586575297003764494323518393647421440,[⟨1,0,0,1⟩,⟨1,0,1,9⟩,⟨1,0,2,3⟩,⟨1,0,3,8⟩,⟨1,0,4,4⟩,⟨1,0,5,7⟩,⟨1,0,6,5⟩,⟨1,0,7,6⟩,⟨1,0,8,6⟩,⟨2,0,0,2⟩,⟨2,0,1,10⟩,⟨2,0,2,4⟩,⟨2,0,3,9⟩,⟨2,0,4,5⟩,⟨2,0,5,8⟩,⟨2,0,6,6⟩,⟨2,0,7,7⟩,⟨2,0,8,7⟩,⟨3,0,0,3⟩,⟨3,0,1,11⟩,⟨3,0,2,5⟩,⟨3,0,3,10⟩,⟨3,0,4,6⟩,⟨3,0,5,9⟩,⟨3,0,6,7⟩,⟨3,0,7,8⟩,⟨3,0,8,8⟩,⟨4,0,0,4⟩,⟨4,0,1,12⟩,⟨4,0,2,6⟩,⟨4,0,3,11⟩,⟨4,0,4,7⟩,⟨4,0,5,10⟩,⟨4,0,6,8⟩,⟨4,0,7,9⟩,⟨4,0,8,9⟩,⟨5,0,0,5⟩,⟨5,0,1,13⟩,⟨5,0,2,7⟩,⟨5,0,3,12⟩,⟨5,0,4,8⟩,⟨5,0,5,11⟩,⟨5,0,6,9⟩,⟨5,0,7,10⟩,⟨5,0,8,10⟩,⟨6,0,0,6⟩,⟨6,0,1,14⟩,⟨6,0,2,8⟩,⟨6,0,3,13⟩,⟨6,0,4,9⟩,⟨6,0,5,12⟩,⟨6,0,6,10⟩,⟨6,0,7,11⟩,⟨6,0,8,11⟩,⟨7,0,0,7⟩,⟨7,0,1,15⟩,⟨7,0,2,9⟩,⟨7,0,3,14⟩,⟨7,0,4,10⟩,⟨7,0,5,13⟩,⟨7,0,6,11⟩,⟨7,0,7,12⟩,⟨7,0,8,12⟩,⟨8,0,0,8⟩,⟨8,0,1,16⟩,⟨8,0,2,10⟩,⟨8,0,3,15⟩,⟨8,0,4,11⟩,⟨8,0,5,14⟩,⟨8,0,6,12⟩,⟨8,0,7,13⟩,⟨8,0,8,13⟩,⟨9,0,0,9⟩,⟨9,0,1,17⟩,⟨9,0,2,11⟩,⟨9,0,3,16⟩,⟨9,0,4,12⟩,⟨9,0,5,15⟩,⟨9,0,6,13⟩,⟨9,0,7,14⟩,⟨9,0,8,14⟩]⟩,
⟨1,0,1,0,0,[(-1,0,0),(1,0,0),(0,1,1)],0,1,1,1,0,0,0,0,700323048482904500591246598197268172431326864442291333169724379362335820048889731245281599472172987913143770595076235071005921683112364159260436265248790047557367146339702428723228838934721269881505096612941047024659493861148347594127055194006778194432675265535294086502459847263085528240934113285,3679683464294679484721537509873520035551548268401284368321625952198762762256,[⟨0,1,0,9⟩,⟨0,1,1,17⟩,⟨0,1,2,11⟩,⟨0,1,3,16⟩,⟨0,1,4,12⟩,⟨0,1,5,15⟩,⟨0,1,6,13⟩,⟨0,1,7,14⟩,⟨0,1,8,14⟩]⟩,
⟨1,-1,1,0,0,[(-1,-1,0),(1,1,0),(-1,1,2)],-1,1,2,2,0,0,0,0,705419926888569299493180596842557753042221005517596185961723506972667668351235552746646039724603151684663697345297861308826590707636670968847026465879667233215140375570540959011755274276068169633699394692012372521079182049296993505945650960930698364280179075243196230515098781937638363065649224843,1853977445849954922289035761627970046399619621263630370715508297676762828822,[⟨-1,1,0,9⟩,⟨-1,1,1,17⟩,⟨-1,1,2,10⟩,⟨-1,1,3,16⟩,⟨-1,1,4,11⟩,⟨-1,1,5,15⟩,⟨-1,1,6,12⟩,⟨-1,1,7,14⟩,⟨-1,1,8,13⟩]⟩,
⟨1,-9,0,0,0,[(0,-1,0),(0,1,0),(-1,0,1)],-1,0,1,9,0,0,0,0,839092087662129708695292980866930312538357095798718145050289404425924295624051875040986798077047094173792840471255080512616326025086090884241616595982103215067643842237248637051835644093693391403408884766750619887845523405858794272058334419234750991322705575535219376988600355556724023659635644480446249651992294899553853891248596051119636780923217501937030037023050330697416561464709733868496660823012624862132516263809656512215792698728851852878407191732269564018667067266345749807350520069430339124702727261196631751020278314079915160931363354700520009866909800676593244248059053218087619511885626203434524824385663241684097085266641430518294001792335850057693417744946219893559012154639601867422198524360585617340201853312840651601525338588028975262845892347747639482053055027284602440518492977776535071097157602349662974215504186824903893653080899230494402969510300616322836603047915638884925722366118849399502839441370075996346052247802611392776142845052664296114719797655786327227357020310489929833984049352292975639365975095578771845996746427164563694942767850660942173998140127424684021305799370711789913112931211169265694896262615337862170647645247699052807080703437002957712201545323915050274191343616818957210539517410834419277092616263627476032533136869723659759040406494169369274560344630835481826404080195325160412334795472420751007983008109659319045115056656490301715260245522864093085778447377880087016346738645865088625362070422995454745105099397909786075928984836166208062542948574720534549168460906934361433518247610189866030543854469025408479876874625171779016954809283447445852061475787265005718042765682365876011432331266284229892325379858042699856993669197332275508338037229050152221873220424223478744420028063167920496884697573849289111021753874559475273077605654948602688214575043918227429105401199571279367090473434214454222208482125584831096374474763088048223369024956132398993461283562365576172142257606951634479033743082765887338315256484774672226002050982707742578446217791363002914099958785918654759192509507889269544692996698621808034960194443705004654169088620077825822463615906378782729477731937498972639246843395493905336479391302665914157127547702008792214669942562592925831814415882999726319264775410133370455332091936691509324480772849408688651615681951005198492800695157842536817776935138863421764061682710360394351697492153737925893382251233223544749165219642727847339015355225141150877690176179660174198617821953628136117353493420422322423561023055886768812178255444635101731878611676979719205661259141388689674960013646781178173539774363606188198642843667653606144975662114221678689251119486677515838165902487001992947126244481704929833110,17782405797053686100060547380649018448105151505298584633219867917153219340967462529876251473704302020936950883767353491392484057824076242309667496779518649477326287514847523294460941864520857378717123010663501096945213527049263741457842268275859469192910002215020231972995619471172325610501642582041324550472464325985679290591214984569987249423773761222968116853562661774975968561897573980290591387301398125075085060079096190677459127021156688614959074372726131230978302369092455755506966697825781322320538937547401097227338500588718487350305081415833813987009340789226687499094071650795746149388040326390979400434466812904883248662701835410173130670261123646547275994860338188222464,[⟨-1,0,0,1⟩,⟨-1,0,1,8⟩,⟨-1,0,2,1⟩,⟨-1,0,3,7⟩,⟨-1,0,4,2⟩,⟨-1,0,5,6⟩,⟨-1,0,6,3⟩,⟨-1,0,7,5⟩,⟨-1,0,8,4⟩,⟨-2,0,0,2⟩,⟨-2,0,1,9⟩,⟨-2,0,2,2⟩,⟨-2,0,3,8⟩,⟨-2,0,4,3⟩,⟨-2,0,5,7⟩,⟨-2,0,6,4⟩,⟨-2,0,7,6⟩,⟨-2,0,8,5⟩,⟨-3,0,0,3⟩,⟨-3,0,1,10⟩,⟨-3,0,2,3⟩,⟨-3,0,3,9⟩,⟨-3,0,4,4⟩,⟨-3,0,5,8⟩,⟨-3,0,6,5⟩,⟨-3,0,7,7⟩,⟨-3,0,8,6⟩,⟨-4,0,0,4⟩,⟨-4,0,1,11⟩,⟨-4,0,2,4⟩,⟨-4,0,3,10⟩,⟨-4,0,4,5⟩,⟨-4,0,5,9⟩,⟨-4,0,6,6⟩,⟨-4,0,7,8⟩,⟨-4,0,8,7⟩,⟨-5,0,0,5⟩,⟨-5,0,1,12⟩,⟨-5,0,2,5⟩,⟨-5,0,3,11⟩,⟨-5,0,4,6⟩,⟨-5,0,5,10⟩,⟨-5,0,6,7⟩,⟨-5,0,7,9⟩,⟨-5,0,8,8⟩,⟨-6,0,0,6⟩,⟨-6,0,1,13⟩,⟨-6,0,2,6⟩,⟨-6,0,3,12⟩,⟨-6,0,4,7⟩,⟨-6,0,5,11⟩,⟨-6,0,6,8⟩,⟨-6,0,7,10⟩,⟨-6,0,8,9⟩,⟨-7,0,0,7⟩,⟨-7,0,1,14⟩,⟨-7,0,2,7⟩,⟨-7,0,3,13⟩,⟨-7,0,4,8⟩,⟨-7,0,5,12⟩,⟨-7,0,6,9⟩,⟨-7,0,7,11⟩,⟨-7,0,8,10⟩,⟨-8,0,0,8⟩,⟨-8,0,1,15⟩,⟨-8,0,2,8⟩,⟨-8,0,3,14⟩,⟨-8,0,4,9⟩,⟨-8,0,5,13⟩,⟨-8,0,6,10⟩,⟨-8,0,7,12⟩,⟨-8,0,8,11⟩,⟨-9,0,0,9⟩,⟨-9,0,1,16⟩,⟨-9,0,2,9⟩,⟨-9,0,3,15⟩,⟨-9,0,4,10⟩,⟨-9,0,5,14⟩,⟨-9,0,6,11⟩,⟨-9,0,7,13⟩,⟨-9,0,8,12⟩]⟩,
⟨2,0,-1,1,-1,[(-1,-1,1),(1,0,1)],-1,-1,1,1,1,0,1,1,7221035669723650892256604304641642289695307421073987890821592499764084950726396767558563800472309241013542107618918799974787852899677413824108392895160375936857877591296366155129334545870804341138883945905066914407062024017935005549637463959356460786188122265522781130178302953239982282738133717461943114446224635210406961310598012411408909034423093547725345920210162808921752003337200481392764535734711639037834785722462998399301969414705785942332122832148912011298980254204223091482923062585352286001830242603204854076438368348064549941467172281269606919975046086530405485923030953989056235521,20021969482759969663581588634855502858383969553125857521253884378986727407154340809510256326023893124604957200009056035369922372419800991677085945188385,[⟨1,-2,0,18⟩,⟨1,-2,1,10⟩,⟨1,-2,2,17⟩,⟨1,-2,3,11⟩,⟨1,-2,4,16⟩,⟨1,-2,5,12⟩,⟨1,-2,6,15⟩,⟨1,-2,7,13⟩,⟨1,-2,8,14⟩]⟩,
⟨2,1,-1,9,0,[(0,-9,1),(1,1,1)],0,-9,1,9,1,1,1,9,150294745673332966376535171441750501072935318580590666127559517084762007981530888624333572990972034057593767936849537148056082922545103352599207798404718161470741653148737607889372133519197774111404407921659398839794930727285214048844760016228426036804235674710581277063532333017036135977458471610467510148598400041048792569007734709947188148660807860243922453015014782367875269369522534197070887151796922829633729347498927505910888408544973492045034203622574217287037781709696974330921846385316815843908495460737053701336515750087927954719244106944595044431498958212534660165426890643006049785390079307562636774197249862638263314918103305865564969432366982828856963963490358092740905125477742917122550105987980782998244477207271408953032297673253080300120540918299987440287926703626986939434670092420413100061899670648929196821702495541304720694824176074410952636225140704617503403244042225005038452603286865261108300703189941782580045729761008465143142827082091547736453201833256909083303796660298318378919990934251033868505160429518049665119052787592392064468202637455745836620306130670017065429184804553077531340442160902583255427854533664820252045190184911272427862968025595933017615057878617585927294242873484780550795927489138313279396653849138565096130684186188594397603321180566880887193318115472788965406553449920496355313487293549959983847806054117900853579458092415313547508069342930145320466468326426640126726537677740621008277890843110836130997426382790631764559083804066811594232149362771041351302501154704354987137221659120045511229161968868287619028647683288136235869475733918878354839174596029187686206221359132556439023410538711584466334440700606739861244945235207967504842787017713105735925289798986671289019461110695864451995720105992943225590923318268765278811644985826608639660720181916360917837515380057303403110219864073500657250151705436159447046136077927440383357860634013430528029477999663345493982187271730354574659145462839735644657114615339965652648712185778686541258166911799365961266704241176298083457205918699364976061314630434164751981772619929879594881229643958512746304531857100870038075898387208263126814710864588311012313227230218949568152073368229448087604141847473838871085532944206454542475330935512745462882830589195974787828796095727827589565721854909732649580440000918608064067343446334012250964920057394899804518255285665486438334817572392118247220050328716766561148171226639108749298725360409857539599497953653639362599448559068782800558126410405852180633720913112415800377462607701246302026274950801007722892498981794200182226461692712072756256359242192328721702504163423616339066905568910768958671268644732347870081424999157341049760531744201286810750331354576777646375751386760011079288391822137848804662121397092939376827902609103386794493605218423244052419200817698898965709801157561569910427500953952201649305808770408156158096974118723729673697275996543245254396189272839151901499041993324195040640878343523589434762660047490105278533870167575546785228278096311978925404513044859108109085139002343576904530632974386670417642140687576755011729807634693810304628522845619802593523842540489662067150621163407771640192246033910424610041721053200798972584267748296149430594997949076326497550489887916744323902163610408808884002735107402210154639218550718378017947686789773320965984400669134414088063029123768553049885402471123639394819053941284246698403637553061633693556117449479415967746941797274370458747313997382317443569445977923084894302606823013638422249224394112949405937321744113255433106475618786626956462678806398120557285603204039926597999845470069947401408836181733452755447888330402838102338711445322754948621476929127911012289475061255733132328701523284554000397591560279435100217624143874635232921459363111784490588242587485688630712207400322358742387625784024312976026523526005179320860845903855921283587518610121290066008995269485500238424794612119932165878997858638763897398567279491349790444408563347736736199596588520810960337626401094553303147697741111624724598457161205607054284842209351473735785822989729233949309643313055998917545798180023505200177058492797677642452192714796267640748640429255110481286830543721627530090081825547034877865393453857976813826995169140861023269909517450894601113416048851302631899983921724913104500778462632001718966366098979602947239916982739975087044968840176559804358330623194164896462455197013100978290724585921816709873383432507842197352497496532331125462181639063778661501135422776031295494689028721466514133429934923391990384655574536673500270442394353909919531381267734852896632302493826011311950390416137956960034164561938111850566408042357128774065361729340431669236962643058078774829730423726571804077576857735668298313026204040408425978448014466837306899956210570900514507378580707700199271132982643585943276288557095886783929216204334734922310838265257981432498436695687522028448003499745187520379958021364291908045559133454818853203963020544041143463665812829013010268691245947522497099241706208716764453332230968728913473143154069840953721019652631372552363315619595060745955328462185175006101457924381142974634531315073567377919980321479389951441629201406549097468898181019987148258765666120996513500043361940533562245822159963873790373092481737279506517732107808738235642102651891852739640567553739719626679534926318934982737152983398621384706,1689770576527635081882104886817221662916328536159840267071861362147588111800213485461502894965529786402221768618945028989692495282787271554652637371113056430703143809068493737833910880778904160020688359206798321542549915998942044882277830032086157705006353220401830281707320559344454316006015393569215714801570349826698018756962703194953725989826205613088874258330912805231458579952443371702119293852717713264272370954326135225616402010922305912591404982566915847850751557088368769761236543799906529622916311686956066669921323232673337302553346412330198474360163337690067737239472433009891739773914829134567956563760970556619171213096448465277541445647041597539173835322509168302595136933673351538380094834712899356030899651602920711474378239186035635429512375876282712726805360221727514971120180016501017248374799039961434789812353595098231104595039265510520732042146799818624840522049188982768737839409493491558139657129327181169186493684230711710850961058786675269258389785285932457194988016191518748416577544800331066378911563592478400885566487243691108648196447465152449963097945514020249337867782904123110188428405841496163863780755706310828869242542221267011527699964366989180164326172366760304336858169921301270711269287266901120832100088760195961878132094084435161048531445180391493519033419625380249274548216898034627816861167590980436919568712350811854850,[⟨2,-1,0,10⟩,⟨2,-1,1,3⟩,⟨2,-1,2,10⟩,⟨2,-1,3,4⟩,⟨2,-1,4,9⟩,⟨2,-1,5,5⟩,⟨2,-1,6,8⟩,⟨2,-1,7,6⟩,⟨2,-1,8,7⟩,⟨3,-1,0,11⟩,⟨3,-1,1,4⟩,⟨3,-1,2,11⟩,⟨3,-1,3,5⟩,⟨3,-1,4,10⟩,⟨3,-1,5,6⟩,⟨3,-1,6,9⟩,⟨3,-1,7,7⟩,⟨3,-1,8,8⟩,⟨4,-1,0,12⟩,⟨4,-1,1,5⟩,⟨4,-1,2,12⟩,⟨4,-1,3,6⟩,⟨4,-1,4,11⟩,⟨4,-1,5,7⟩,⟨4,-1,6,10⟩,⟨4,-1,7,8⟩,⟨4,-1,8,9⟩,⟨5,-1,0,13⟩,⟨5,-1,1,6⟩,⟨5,-1,2,13⟩,⟨5,-1,3,7⟩,⟨5,-1,4,12⟩,⟨5,-1,5,8⟩,⟨5,-1,6,11⟩,⟨5,-1,7,9⟩,⟨5,-1,8,10⟩,⟨6,-1,0,14⟩,⟨6,-1,1,7⟩,⟨6,-1,2,14⟩,⟨6,-1,3,8⟩,⟨6,-1,4,13⟩,⟨6,-1,5,9⟩,⟨6,-1,6,12⟩,⟨6,-1,7,10⟩,⟨6,-1,8,11⟩,⟨7,-1,0,15⟩,⟨7,-1,1,8⟩,⟨7,-1,2,15⟩,⟨7,-1,3,9⟩,⟨7,-1,4,14⟩,⟨7,-1,5,10⟩,⟨7,-1,6,13⟩,⟨7,-1,7,11⟩,⟨7,-1,8,12⟩,⟨8,-1,0,16⟩,⟨8,-1,1,9⟩,⟨8,-1,2,16⟩,⟨8,-1,3,10⟩,⟨8,-1,4,15⟩,⟨8,-1,5,11⟩,⟨8,-1,6,14⟩,⟨8,-1,7,12⟩,⟨8,-1,8,13⟩,⟨9,-1,0,17⟩,⟨9,-1,1,10⟩,⟨9,-1,2,17⟩,⟨9,-1,3,11⟩,⟨9,-1,4,16⟩,⟨9,-1,5,12⟩,⟨9,-1,6,15⟩,⟨9,-1,7,13⟩,⟨9,-1,8,14⟩,⟨10,-1,0,18⟩,⟨10,-1,1,11⟩,⟨10,-1,2,18⟩,⟨10,-1,3,12⟩,⟨10,-1,4,17⟩,⟨10,-1,5,13⟩,⟨10,-1,6,16⟩,⟨10,-1,7,14⟩,⟨10,-1,8,15⟩]⟩,
⟨2,9,0,0,1,[(1,0,1),(0,9,1)],1,0,1,9,0,9,1,9,151399854097401598519673346018070300629818423890012770124719839739255517693254217626394071215215388542250815961685715579186966836733206013460016529343338476871348619993962788623630319210692589456096698522587340397803607855228662690028200491968412929165261555116810823439086334669785049502111631305305379757973597071132141290183351929063646456546654085937716281306581965459831175204589729967973997020957709116339648317810221107358979209108586894427648300092273242745023936151188782314637040375450629725178185327793020765375234329162051978745108351081727329624497155528102248991293424831429786789302270918062429435958197757190440618232004102487624447550674978105039960265612713353089609056847459837979146330441751927661132433832329614895710436001891369503099670495773640939581022054515617899624594473194524748558725617640877918378686267811085464765300433249273434606323967169687682753320648770952773948731665333150040044040741938320764312907387448772409755431447186566682838040726081275856930664317450747272400451272537859671540352573402786325602325036627070305013083607786688141156161117550409509607529207806984970755310254874123573132114311979144640275735826684915554506448865745768996466952245050234005476014901923371920942161502275712975264386358306477791228649404244301235215716682362776628869529907018200527087881897377690360752359146734532813551918728538131963609793646754957358257314532816359608198998940332646829456734881608441190331526985360207217794394643705165724403349093119603080936422518795594395933970955132506740895945028937776221007464173734797057658145838301371532826262075334539271425742604193320431025777290287536536689589861895459401051077185421571541883965406864396628907850996266985809849267126458918136946337309662881027448935430608535647279189108496244237384258095654761787067971370667768191310774400784850736255082381270416082660192706435911958286734271041471594750951897297767559134582614745933493387602947016794181542854262392566074788367230995683516036859615087036621643509321033224382132104795194592880728296878643577085297019892981877217758208506927686924435798855956316868101734753225965402103856489193924349711154000119349100060279455009147192410304184148092929889289666790144020372335261433587303494981227904122715219252758726406171494072722035380285946704074129521651368296303012593958841558802882890272649387291922835813808414793154711299126335357990997460078189167087790601319737153505799924572836153882329472582763139560362997442578862039003379120921412814461143940517914881914668603639220599439151066793502110533674047920129597582709257746198606180196756404476359842110060873505775225139246268775001299327897900270906337661941038706802898737371460724977711651843363653197021207688785288784231434776390298391804199500623386402433288144706545323102813095130633183028044724892083381010897644038085637770478630046048566242488244620350013248706579744696711486551316222745408090829820608243419452369583307762271300358800022697015180825194319246804432088252114651345864574267340000610035707857833227066293156695053154931486619303294774027530648816476827690478178237981570302661944914028984067370184137886787946179420782706789384691934950393967169032648273569683890716727712790830328303193887641088187830076771854962883585734245247661397914595213932098729672320964743647831142494213663336324756857016967008589565391247370048810727069113551899064589636684838932043780720347782922841460838142803956057100639852252754337542488602542252594090579390979060397219698787220406984074219779651617940922118554132373077864059824347135992185413872379393265636520419319488247129360405897636815206032623800473794925175607516943502329667504195740844106602846016380258637283056617487356790156941853211334960068530047264343960025821185704133070484655938349425107922487462065279109604268799633286178442846996792135298761538280907778304333279433699094904415104894696295632122148620647105243234969320063407123198782565798452180688680716114482001176373806582019868833153843282639333574741498202199985975939547826941124325574969913883480776630639819151522018637326967853831441601192170369587357779840438856475123647008080476272652453103831534838184218258413487459885393548185440616246778369026906022218940853574834694367443586489441453057358253318204274282023555949395749125302152551021144455961706024546785998317511592301090831725138506173119032070128777248952819050276893337590858681664745880157346539076616322746681313340284831959709841668744505992387707090003803064187349959054572145590340774455444647033692009802662784519530474099107373339149740225534892621056451638107237146352233749030717591845149229882403400803845481756337976184258407419532546083236778850001721791752908602864860249887592255351622713798778250037599605602869519060048800634264476083016565868219214873235372275189991542668514687387790031685413508955728603746149740124356665925093291060261262395168005453294253773983156119425013187762544242689806243331816984812558558739512695738296867499761755505492743955524779466996382771802733016531648005212471524907371490958954012523417839107438911114687830277961618546198675437056289105671066606445711028289560070408320765771400116923045127482084280276529668980873339766523348777082384949288568369101131481120678638569713774911555368402653406239969351313845512073282563138698900237347082976365643236426693904491511652903946707072295795167610884,1689951571662224588638951747772659805764587934593195029086149749444017869872197224887186404447336072533911473475147943423776351724286503993979624227238963726079530827284452031350289361286758547212355864723683370706980677026796128664867309194239941872954695821533215976056725847818172385333479033637134905057011487836432416092339121346109090412109480798225589560034637135521811897462923168680451832774632577211573054094629483903507804982672429497480624388961340319937906291836742190406163784113662995402729293271597668340369340369942036923019339230873295955508361354989872590186332329515769632557383087796296775514898865718337703125426151710309930182337930719838597362977608737409669080320803941300071667102336795292138730666064833447414715338462993724713674174960834746409782160423042747509311868117544347529987918213980400789311486713776710011535757427945312187809332666627847733971910748932384579736379084330117511474716615756154390157246647776309625618701566709459241986189155183752522354460914952736215429162269338853028171872218238811343242972005788964432375127741729880738778111551226501272250220984866002836496303094411386122877999676310342754761098101638627279324334222603365353026856636414990190625831415736431992329628630066854275502444348087014674679706317802754526137428512892221458276541174773513167589169156952257162950430988826523349993774184011028484,[⟨1,1,0,10⟩,⟨1,1,1,18⟩,⟨1,1,2,12⟩,⟨1,1,3,17⟩,⟨1,1,4,13⟩,⟨1,1,5,16⟩,⟨1,1,6,14⟩,⟨1,1,7,15⟩,⟨1,1,8,15⟩,⟨2,1,0,11⟩,⟨2,1,1,19⟩,⟨2,1,2,13⟩,⟨2,1,3,18⟩,⟨2,1,4,14⟩,⟨2,1,5,17⟩,⟨2,1,6,15⟩,⟨2,1,7,16⟩,⟨2,1,8,16⟩,⟨3,1,0,12⟩,⟨3,1,1,20⟩,⟨3,1,2,14⟩,⟨3,1,3,19⟩,⟨3,1,4,15⟩,⟨3,1,5,18⟩,⟨3,1,6,16⟩,⟨3,1,7,17⟩,⟨3,1,8,17⟩,⟨4,1,0,13⟩,⟨4,1,1,21⟩,⟨4,1,2,15⟩,⟨4,1,3,20⟩,⟨4,1,4,16⟩,⟨4,1,5,19⟩,⟨4,1,6,17⟩,⟨4,1,7,18⟩,⟨4,1,8,18⟩,⟨5,1,0,14⟩,⟨5,1,1,22⟩,⟨5,1,2,16⟩,⟨5,1,3,21⟩,⟨5,1,4,17⟩,⟨5,1,5,20⟩,⟨5,1,6,18⟩,⟨5,1,7,19⟩,⟨5,1,8,19⟩,⟨6,1,0,15⟩,⟨6,1,1,23⟩,⟨6,1,2,17⟩,⟨6,1,3,22⟩,⟨6,1,4,18⟩,⟨6,1,5,21⟩,⟨6,1,6,19⟩,⟨6,1,7,20⟩,⟨6,1,8,20⟩,⟨7,1,0,16⟩,⟨7,1,1,24⟩,⟨7,1,2,18⟩,⟨7,1,3,23⟩,⟨7,1,4,19⟩,⟨7,1,5,22⟩,⟨7,1,6,20⟩,⟨7,1,7,21⟩,⟨7,1,8,21⟩,⟨8,1,0,17⟩,⟨8,1,1,25⟩,⟨8,1,2,19⟩,⟨8,1,3,24⟩,⟨8,1,4,20⟩,⟨8,1,5,23⟩,⟨8,1,6,21⟩,⟨8,1,7,22⟩,⟨8,1,8,22⟩,⟨9,1,0,18⟩,⟨9,1,1,26⟩,⟨9,1,2,20⟩,⟨9,1,3,25⟩,⟨9,1,4,21⟩,⟨9,1,5,24⟩,⟨9,1,6,22⟩,⟨9,1,7,23⟩,⟨9,1,8,23⟩]⟩,
⟨2,0,1,-1,1,[(1,1,1),(-1,0,1)],1,1,1,1,-1,0,1,1,7381636480520214765025821426486687924002829006932852546308471022009943936691912994703552159591146777564847224994345245904779760556253800304870582342665988711516728601873665033129814277250129243760436785802133506561052703637216981964219638038775477396890418499915693650787390602420716028144058255736531870925787270569817231905440094391294278782461363842371119304141572877953812181113662690541337475607010269402200329011271996257162710750883414787258046272214651659857563780100648776244895017463978866608375160547700574892981457608574666056329063247911306549518801656434177863861087585811663179781,13433229405485772551825129367755449401634035853241631142001632139603558886935293604936445655808881190426887087665939777235717220559964616426964820332565,[⟨-1,2,0,18⟩,⟨-1,2,1,26⟩,⟨-1,2,2,19⟩,⟨-1,2,3,25⟩,⟨-1,2,4,20⟩,⟨-1,2,5,24⟩,⟨-1,2,6,21⟩,⟨-1,2,7,23⟩,⟨-1,2,8,22⟩]⟩,
⟨2,-1,1,-9,0,[(0,9,1),(-1,-1,1)],0,9,1,9,-1,-1,1,9,153610069364668958397044558603615366443309636977944801492772248775864603150191670602756127921478673661022380726972300443134943059143488757832138723497696566696853415271034320244730278210316377444814606719841334354731252062268458629279622829447843016723773941216760286931094799877460021881984538131826877129212481183943655991626055495945342030803559325511936626564920729817981053508053577929712197141287298689613444163135190470196317602636906759161519564422268977920532392452899000713426237065215514640818726904680360991475992839954845315424996246888045249233126019307132149981563637925030763525692433735955598816935423357159868905428712321676694065420818875778760496329959933402717455730316577715613735002872179356165474092353710257005989104111756665044639676667417738006616346707823762764319545230276761729036113850023635294353965262457450861764112034820519239582398878451514490222771072184163517247846225768933342283151112317349662030289557472618690366078726885234662150670040729414347591985739215281529149875911598274061715569956912275216764440866943238744003482796688331546629881448840189242438832442618081753432100814496195084341389444178792804397336538065130940102654428641890917371604888824525459506323491215640087205574449616953110814127119807185324590620091851844899735560888516430710070922711774669723578985523403374202993901988659126145406110387542881330109946018198706224968249776645808010253739781509366055577358905371574616016847966461698755771449396362144037546487801419446300808684988199043442164006253668882866630783063354001346010673495051183728030536900625838481757294393915020668488204323258246989749415753874136418668756486884731112648150255579625682399864979122800175891543211569182585751471408679239967025659160465082709361885168146067760306940074567490258082445543930643148246476828565618547522606283707186506160833769956796288884542307573879667026295799118973998987749760081027856240752894644238847896997742084353372698361644554707560864865928894857663591933658535773223286883862120346750795764199423742496690246424870097944174456099832144157811542287033235147072640057618349519310881416216201058870011488563858077801610963463568606299372513733709505445900472229489008902378312525619245137902642560956707285949555613325665006495625380059125827276461050206973251896584732040111734703978033789935490156794059019857969903727527517427634119153383745620055166690286123056106908457673100974840691885424189221668279523603385187926535732807723523165942763902781765860925076588404021344532893726228263232314297750529879184912180348231614104546800371325723038888508650268034151949743803709936653918396669703719875417912791998727431377404232582296259686675715025898514147808888064895478851349590117295395756219496341221350276185157560924890344846267117299138650408862942151473895821908023822852435496810278723642706602342102883076735183442787364808657317186216377414624831967514482670069684112232237672091563597745052435469686578202343914384263821950187911006765069032303363004763423493010555268094119929370907710372857791855004008041775858534517030172120342266513666437669915081999885392392918675879803887699786791530694899565061236673306082449916805963310222899176099259890262397838790103261542857057579038199677526524209685636866968226427536113599570815192664043369278284321961329140111542827385152125834000626962794582233558421626038931943693150122491522562846722458264256591036553827020698696823030315395159516227192510323236667150651810613278350850526221046191256254147649332860108689290469851347104342273898047236684337108058961916916624865598084294638053635721120069862434215337127048848723889689394168135595321104065764896021239410056950863022390933274347712942328798340468553460535464344057385334605252348849603407511868023530733036473196683535190899070919577377371899950856467433653044434880565961522459489343914171335517804642057846166822937400572602838189839007004063830295736248036687947443837017545014784224014467468080962293183857746349438732711914074361285646923409375327334773697841092105092374264048707898016587910336418466541607874570498435362096818620940609120223098966133144005738639695241999117255640347186448183410334211278664670527715865491266124910532047224589891425666203398404336227134922075674233222931005503018284970365790714608863282266608227389056626856262790242583344713699117040408567288999018499989118491846476814070472767558920544866709155220093851234340237275523731078914801863351190983796099071489391537678244607361483845032964578367403472027968756694243000073580176372490806848207122459660453170905227953576287370709076238278859288071442212453414466617777712709876529247367311677676700876342315977840494018201525644033059618478400334194770158217765007256101560965158912805423205550463128210088879130648565802563061329293264864522188127080837234771968037566668456614335118842199057190840784047531897322517533237123812883060470262264826065875739218730168552163046152482931646862696975591568910763065543421763938453467134538729578799756922584130237047520688848760031958104444465830282149196152912654991066315843196697018373185019103698658222317023172025592494081157715187109812659012701898193835691843889730848443092771075428142374498887864058560276961888564160524716136368963626633006631679052863800815351590314891636025676046535887687507961709912148137987039308076751144787213136798457640563994111755729504590987,969228945726808682995318402677814743169517457872462655891029222179280208000413968991969996555226193840943253339726853965180989739607681011333676327468049134071964330393104973209294801015949241708907270618947548700382446339884675474782643192559057390859261428880886279047539515880558629768189775110334280579079920937742674484881986836980196867478136740260916372091146182956098078276821763982642682668343907425255100007643370654013037627357721518993867791062008874631955308026887685310990230686949440172355564780742721264745866457560111978474140546505138110480542062710403837296168903062421159695383905537714327027241219781136864112837797531268814100455800109972810704142226829731060713626945711199304128010876853153587994052977567234065076965401971728137347479942832576806941127836931214655095050596034037380215118992313653226031116221662438650511676210286637998797052382890903320311601507920402366075328580738488849304259915086018339338677138438884184312591950011467476387535206676401400274018499579722140715746381801256132686397858475864964885264848826700581552554071020903425627034078682465547954825886239944550624218965899246976741096118041328738753687639129225479189915380770297693211537448453962148120664557270873058116224359677675278227637321604930859234014228213921002866690464598394079606447392581625756792617777861884341016188693658411664632262874192334870,[⟨-10,1,0,18⟩,⟨-10,1,1,25⟩,⟨-10,1,2,18⟩,⟨-10,1,3,24⟩,⟨-10,1,4,19⟩,⟨-10,1,5,23⟩,⟨-10,1,6,20⟩,⟨-10,1,7,22⟩,⟨-10,1,8,21⟩,⟨-9,1,0,17⟩,⟨-9,1,1,24⟩,⟨-9,1,2,17⟩,⟨-9,1,3,23⟩,⟨-9,1,4,18⟩,⟨-9,1,5,22⟩,⟨-9,1,6,19⟩,⟨-9,1,7,21⟩,⟨-9,1,8,20⟩,⟨-8,1,0,16⟩,⟨-8,1,1,23⟩,⟨-8,1,2,16⟩,⟨-8,1,3,22⟩,⟨-8,1,4,17⟩,⟨-8,1,5,21⟩,⟨-8,1,6,18⟩,⟨-8,1,7,20⟩,⟨-8,1,8,19⟩,⟨-7,1,0,15⟩,⟨-7,1,1,22⟩,⟨-7,1,2,15⟩,⟨-7,1,3,21⟩,⟨-7,1,4,16⟩,⟨-7,1,5,20⟩,⟨-7,1,6,17⟩,⟨-7,1,7,19⟩,⟨-7,1,8,18⟩,⟨-6,1,0,14⟩,⟨-6,1,1,21⟩,⟨-6,1,2,14⟩,⟨-6,1,3,20⟩,⟨-6,1,4,15⟩,⟨-6,1,5,19⟩,⟨-6,1,6,16⟩,⟨-6,1,7,18⟩,⟨-6,1,8,17⟩,⟨-5,1,0,13⟩,⟨-5,1,1,20⟩,⟨-5,1,2,13⟩,⟨-5,1,3,19⟩,⟨-5,1,4,14⟩,⟨-5,1,5,18⟩,⟨-5,1,6,15⟩,⟨-5,1,7,17⟩,⟨-5,1,8,16⟩,⟨-4,1,0,12⟩,⟨-4,1,1,19⟩,⟨-4,1,2,12⟩,⟨-4,1,3,18⟩,⟨-4,1,4,13⟩,⟨-4,1,5,17⟩,⟨-4,1,6,14⟩,⟨-4,1,7,16⟩,⟨-4,1,8,15⟩,⟨-3,1,0,11⟩,⟨-3,1,1,18⟩,⟨-3,1,2,11⟩,⟨-3,1,3,17⟩,⟨-3,1,4,12⟩,⟨-3,1,5,16⟩,⟨-3,1,6,13⟩,⟨-3,1,7,15⟩,⟨-3,1,8,14⟩,⟨-2,1,0,10⟩,⟨-2,1,1,17⟩,⟨-2,1,2,10⟩,⟨-2,1,3,16⟩,⟨-2,1,4,11⟩,⟨-2,1,5,15⟩,⟨-2,1,6,12⟩,⟨-2,1,7,14⟩,⟨-2,1,8,13⟩]⟩,
⟨2,-9,0,0,-1,[(-1,0,1),(0,-9,1)],-1,0,1,9,0,-9,1,9,154709246625505613566181808292515185382364705181987653058128404694973432594382954144609296929868706596213137333061044815738499295916364354866077198271659460624910555002078370289000373458921987920869106177494655915051587284767859411144809380465846434724897876254182881675690624053135662122841544121137040115755847738624971968928087107592875305901659747440653973468172739249570275138289999843791732170939919014858482527424357229088158205116402521257795212760604161654476851250749965129008957717674701333670491368806991928257155160788824960765489436472727955995893751931395685792934070849161867533134918599260860099071778190214950917385113882168033103057583619050375153204177539793655748427851837602260993600237530788437741733820513075443206435384249885870105246158381958184028939349376498677568559907909234187308540334186291574949948868013286680857376916732898770224831687575841342967464903023639699443866492235534651281190804377694228440214396388275724435759251580846140853741967510088862099754924230984262835119192907100209109127109380912655484899243604381439359336432067929577273543425794249157714382401628549926152252885073891703547951693315960076036496821422698062874465512361671284666890548743542876877266865990388174235287610377114822217182719810105050553925572148077451376190048643748329694651226019651910841527452571026157390723450985365619081858014352480791683874679621175276196153592244255655175786575856419904336244988842212886243754688709254702207161950514069384430895034755316410273689053504247301100652745791797243884966818331080391615290224085878841047304834880473185572104754247819451166772448015725605139331400326430810326029903193676625545722061480674695796190674957540278698703699094215433024150214591399155904101074911290040689197411956770355396593098022799751997647603894874037393568060609715046890834182897744991055209601131757657731659115777896441196547978039508283011885865071957429902494547326788860906289353607488933595379203792144852385348518442003546953627196055684947901216531034204615875157570539776983797740429929170904509717347809659602122745562661827299034395105383836869311890685395837431064657192639500150504296216030555613452942154117343857693053119994026640610852900482602568537718829267311771013289943475954947717338953155056133781591520162227670629489836429354971025451399551971580203483973355206793790555313708631525705036956448688239714549443979380854760184742984646622624905923703776530974425669546709213295162201227828466314538639789854622755427789885136083509764112633994535253529828497438834554968488662922889130667740620878349726367131716160452894127834382343619742651223874034325605093270737136363711198777837343080298816936928246081033632181507608442135115503613823260090672033372311418859251872440806415478904191684615634771755216727786866768743819842514580060608050500288677809718194334341583166316132647521765637973540101359080815592069984152969321498376844296143180909184024822871974985596743718985364481311331167783645701118274819678519851194198331090861399987001993284303935276971255988540673598090998954856005677896365537799602245919936674765006107448717797819317823816838396108834000586674062081536030553698684222031075070618882852532475862033647405871187182311850098923697891005283471057245871304480661216600636212551046820862535349724252267306524727988728971948100088454376518563161630909146304015780269020161163492813953486623431418768387583940557834979653138232342799352853452946819449468762092725770451124584788807876561174705702641965656124120082413177015413950632568712931805769992402803300432607939288677562710170767422824993239846474155839884612673959012535483132450810904416764183934960311350773322066633713669081178804397926675574974694990954148501950492557794782429980844242398291550253407544339976284061649763882374731048260037031094153376687435259403561324599921377160580945316981778898059805811382431028000430980006121709337355361737276838336814919599532457255301827691073531972940713870099879707842340403925423359427922098943596232655115651435864098442357994485338956813577734584637648153795055059173782933220786232284643725572908207690253465007754451673029287382274384764704585531213990651584740776732702937978461764719563936326325130069287810792432626166480483306745476511865297720564765754390109127981629960626090101143337993452156781918200340905596947972103222918151189460251252524724653236005113013487687180629829419203373372134764565180924543161011660321433376250877227924461702226033347437922625650128789737574730904402890575576180542795031964585958744862494138283331545422091606666160456246744025703350060332425581484758912095499156051296598643789832997500248812556463225956722376902268920732744164549924185603060832037187418814860440595138055711352656576499562048833079081563915366741612931097522782453318386790952006890313364012216788732075853291611998049023627378951964807291741160286592814325224348794951002451437114142328595857988825279199159760743068278325494914902868926195059855676649799071277827804674213749429221587561403256611502783866244905423951857608427715899313200336449701064870115864912257376352565833432838238091711838306752571106037773359815236314211536166592059226320125617736607219633697259651659992688367728390214559979882819246097583592489121715694390448778488839039772892924203383854601642126572681914094303873171930581558778051048208651557875890449626589062284,393121310818095563012550110690896830582469972238654824511688268702123535323741647417661630981399166088508044904955916938195169041921600556209093198949765434643035310337728464031172766221889081753201492483734288064657576254859322919580350173047703051205424781863137057971702283214096962690205688700622012906832096304180282463207273226883023311593568823922369425090663669712513774714380332261218490696324014126973324980589435756244330323894337294085765959155234046001959641567810308772095214357994434187119172525259063475657892549951201657574078585783614341355944310676335716783321658114674470691780660282193892126383051764320282901513785353689555743489850180015210246457095456625420292842506784764256669885919892389310609363599644039413629926946160745579478544002974871313619153108875375857413488079447922007533909976886895595686915259285095776471043294624286048261619989082047588224094218674939995887798680466768300626382502667995825351448389585712084045487795607686153667675977873175299380776431019178497146531713409421350967430350642750183803251241616886375629879843348618715449279416040251650210770283666971530551516236604462499365433494562180815332343794148170681597405321008444965419345328702328033840664010318430715483343939287825712547609110795478211598214628169785560330143309524531400826536471481357146360316780351168622292698310657254821901353495120516268,[⟨-9,-1,0,18⟩,⟨-9,-1,1,10⟩,⟨-9,-1,2,16⟩,⟨-9,-1,3,11⟩,⟨-9,-1,4,15⟩,⟨-9,-1,5,12⟩,⟨-9,-1,6,14⟩,⟨-9,-1,7,13⟩,⟨-9,-1,8,13⟩,⟨-8,-1,0,17⟩,⟨-8,-1,1,9⟩,⟨-8,-1,2,15⟩,⟨-8,-1,3,10⟩,⟨-8,-1,4,14⟩,⟨-8,-1,5,11⟩,⟨-8,-1,6,13⟩,⟨-8,-1,7,12⟩,⟨-8,-1,8,12⟩,⟨-7,-1,0,16⟩,⟨-7,-1,1,8⟩,⟨-7,-1,2,14⟩,⟨-7,-1,3,9⟩,⟨-7,-1,4,13⟩,⟨-7,-1,5,10⟩,⟨-7,-1,6,12⟩,⟨-7,-1,7,11⟩,⟨-7,-1,8,11⟩,⟨-6,-1,0,15⟩,⟨-6,-1,1,7⟩,⟨-6,-1,2,13⟩,⟨-6,-1,3,8⟩,⟨-6,-1,4,12⟩,⟨-6,-1,5,9⟩,⟨-6,-1,6,11⟩,⟨-6,-1,7,10⟩,⟨-6,-1,8,10⟩,⟨-5,-1,0,14⟩,⟨-5,-1,1,6⟩,⟨-5,-1,2,12⟩,⟨-5,-1,3,7⟩,⟨-5,-1,4,11⟩,⟨-5,-1,5,8⟩,⟨-5,-1,6,10⟩,⟨-5,-1,7,9⟩,⟨-5,-1,8,9⟩,⟨-4,-1,0,13⟩,⟨-4,-1,1,5⟩,⟨-4,-1,2,11⟩,⟨-4,-1,3,6⟩,⟨-4,-1,4,10⟩,⟨-4,-1,5,7⟩,⟨-4,-1,6,9⟩,⟨-4,-1,7,8⟩,⟨-4,-1,8,8⟩,⟨-3,-1,0,12⟩,⟨-3,-1,1,4⟩,⟨-3,-1,2,10⟩,⟨-3,-1,3,5⟩,⟨-3,-1,4,9⟩,⟨-3,-1,5,6⟩,⟨-3,-1,6,8⟩,⟨-3,-1,7,7⟩,⟨-3,-1,8,7⟩,⟨-2,-1,0,11⟩,⟨-2,-1,1,3⟩,⟨-2,-1,2,9⟩,⟨-2,-1,3,4⟩,⟨-2,-1,4,8⟩,⟨-2,-1,5,5⟩,⟨-2,-1,6,7⟩,⟨-2,-1,7,6⟩,⟨-2,-1,8,6⟩,⟨-1,-1,0,10⟩,⟨-1,-1,1,2⟩,⟨-1,-1,2,8⟩,⟨-1,-1,3,3⟩,⟨-1,-1,4,7⟩,⟨-1,-1,5,4⟩,⟨-1,-1,6,6⟩,⟨-1,-1,7,5⟩,⟨-1,-1,8,5⟩]⟩]

def cfg : GalCert.Cfg 9 := ⟨adj, (0, 0, 0), 9, regsData, 0, 0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hc : cfg.check = true := by decide +kernel

theorem hV : cfg.vbound 26 = true := by decide +kernel

theorem hball : ∀ n, ball n = GalCert.ball cfg.adj cfg.x0 n
  | 0 => rfl
  | n + 1 => by rw [ball, GalCert.ball, hball n]; rfl

theorem ha (n : ℕ) (hn : 1 ≤ n) : a n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a, hball, hball]
  exact GalCert.Cfg.card_step hc k

theorem hrec : ∀ k, (([(1, 11), (-1, 10), (-1, 2), (1, 1)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide) (by decide +kernel)

theorem hgfw : ∀ n < 26 + 2 * cfg.L, ((GalCert.csOf [1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1]).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 := by
  decide +kernel

theorem hsmall : ∀ n < 11, GalCert.conv a [1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1] n = ([1, 3, 4, 4, 4, 6, 4, 4, 4, 3, 1] : List ℤ).getD n 0 := by
  have e : a = fun n => if n = 0 then 1 else (cfg.A n : ℤ) := by
    funext n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rfl
    · rw [if_neg (by omega)]; exact ha n h
  rw [e]
  decide +kernel

end P311344

open PowerSeries OMA.S_oeis_a311344 in
theorem OMA.solution : type_of% @OMA.S_oeis_a311344.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 11 := ⟨n - 11, by omega⟩
    have h := P311344.hrec k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    rw [show k + 11 - 1 = k + 10 by omega,
      show k + 11 - 9 = k + 2 by omega,
      show k + 11 - 10 = k + 1 by omega,
      P311344.ha (k + 11) (by omega),
      P311344.ha (k + 10) (by omega),
      P311344.ha (k + 2) (by omega),
      P311344.ha (k + 1) (by omega)]
    linarith
  · have hD : (X^10 - X^9 - X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : (X^10 + 3*X^9 + 4*X^8 + 4*X^7 + 4*X^6 + 6*X^5 + 4*X^4 + 4*X^3 + 4*X^2 + 3*X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 3, 4, 4, 4, 6, 4, 4, 4, 3, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from P311344.hc P311344.hV a P311344.ha _ _ 11 (by decide) (by decide) P311344.hgfw P311344.hsmall
