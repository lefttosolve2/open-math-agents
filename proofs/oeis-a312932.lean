import OMAStatements.S_oeis_a312932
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


namespace P312932
open OMA.S_oeis_a312932

def tg (n : ℕ) : GalCert.Tgt := ⟨n % 13, n / 13 % 81, n / 1053 % 2, n / 2106 % 2, n / 4212 % 3, n / 12636 % 2, n / 25272 % 2, n / 50544 % 3, n / 151632⟩

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 9) := [
⟨0,0,0,0,0,[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)],0,0,0,0,0,0,0,0,3196248845430410513976461609391621412165814261531977034653277839163741478699619540033998878607019144140985190731161791490295279351564375303796742,21767447070014388661449411966387357712,[⟨0,0,0,4⟩,⟨0,0,1,3⟩,⟨0,0,2,2⟩,⟨0,0,3,4⟩,⟨0,0,4,1⟩,⟨0,0,5,3⟩,⟨0,0,6,0⟩,⟨0,0,7,2⟩,⟨0,0,8,1⟩]⟩,
⟨1,-1,-1,0,0,[(1,-1,0),(-1,1,0),(-1,-1,2)],-1,-1,2,2,0,0,0,0,340033810069520538555463940337345036727843886346230832626214655531930001667006789423866590031071915109483726454773459371920553783658289440863639170962060735388633872362379681980644791894942965845732230303436987632356247814208992448904326884995472675683863893686825110887066740356405143037068,1859278305202269008386563282929557653233442032002345783125181718217877637137,[⟨-1,-1,0,13⟩,⟨-1,-1,1,12⟩,⟨-1,-1,2,11⟩,⟨-1,-1,3,6⟩,⟨-1,-1,4,10⟩,⟨-1,-1,5,6⟩,⟨-1,-1,6,9⟩,⟨-1,-1,7,7⟩,⟨-1,-1,8,8⟩]⟩,
⟨1,1,-1,0,0,[(1,1,0),(-1,-1,0),(1,-1,2)],1,-1,2,2,0,0,0,0,165751265039155497985089539255964557555351115106148578171555208914476094862025620798040577428586513367768727712219886734996722713936817924944746330824949728349772188552710978625387410112143300898028528663639528025068325184960248003248854326748378215607869466490490861745361061704821142501527,1859720043930055876616678273876829087540509193778361501721290219245202081810,[⟨1,-1,0,13⟩,⟨1,-1,1,12⟩,⟨1,-1,2,11⟩,⟨1,-1,3,5⟩,⟨1,-1,4,10⟩,⟨1,-1,5,6⟩,⟨1,-1,6,9⟩,⟨1,-1,7,7⟩,⟨1,-1,8,8⟩]⟩,
⟨1,9,0,0,0,[(0,1,0),(0,-1,0),(1,0,1)],1,0,1,9,0,0,0,0,22948579720055676509783591827632721080051462659937686541996671098963793723121990723964032407164143752253808433096048904718373560017063144466741676908569655114225647576787528990076879608580173704411237320216947293794179038787474700708724728403555657639344481677800286884565971698964710492912078235247444304363836928088611812047539268370785180554594720751417480614337896092603584284153530640648262664990175765055729721254406969860620014681798210583629024348551715979361394088683674238577478212165680430554919926064137522994135105402793358185627103926565621698258932736242636228290598825293901889327584818334406028950992707995516741488314175614013742530964781331087724594121350907529252714794698447578290415876972119760070229874947340537247945107808402709920490880412001344763913249711564721900202817867561759879503556131623707281282928839555732883982885771589463098008017264173555332173581765928643506385097023255528729626247469575599481873223398916181901108175162564676120303929934266632525403125857474734126832285459735924163491849193677336303602216490271778555738515508542245194958782871778248316318706070391445143478030736254707670042375710986683354408209974592351333696115619492118658752813236178987820456628427247322653688291465544009460278010643844768091665806584474201444787889473513220136814715285654571369409069936671888604369806639115720236548973838840422877543582353723677483264130104111196643657452198884678891062165094992017929044875796811491749991303173700398596078889658390825661304904942764069533457800092203362499106539897956411684358417612303286242374559121766781582670271707975317450827800939975481282026784499463824750140176144911001537995233199551850957573071168017128341435700989465368319854472194702589748491807125012246385838772457941990020688119500917909924316417938634938972576191397826276813082447990753362780993549119615942676900338248244038941356851232826620795859861168469749678287269991646606845422911227584308736390859575861807965467230276365724906151804829675557076463053551983508542187783429984057099616903954613983695327400786989696639445869472407277059644966437687331038449250059950083696392011332333644300340255562929734045435086211781968790044004012656704278446112578440674269726085951410413813526230061199637296136872587274063096455917950118078491148650710171050252614066290349219844276556628433589106809887214214488843420515758338768707842814537750722587280536011369287839049586315161144297831456602327130611095745212995791015185128363273344629330475238828929135120846559408925615753153657219958484336308786936238417456214140639230556906517680942742361160377325152146908023565160827486676780748771987767301851534637952937786963436771328,24207338582429222854052538529348649093942046122680241150059069847536769302004683243743088971439699384951515315852322114696477112014174595474816658272040532110144136548764863304602233274805418768615532471794560122314155806747131491528136294250181624727027687224671321859754313782403028240749941114456472933110399291082196199026611348851032192193251254294082092859852305686334605582025254172770610353044671548576826859638872639093674164332518050639301217509958668361659388831569363308233112748285987957102044811797698868312221252334471096806300082759530421216197790894244892415801685088222227057115744210307599320962434187990084270452132170502355498384894454036998886989996702331619347,[⟨1,0,0,4⟩,⟨1,0,1,3⟩,⟨1,0,2,2⟩,⟨1,0,3,4⟩,⟨1,0,4,2⟩,⟨1,0,5,4⟩,⟨1,0,6,1⟩,⟨1,0,7,3⟩,⟨1,0,8,2⟩,⟨2,0,0,5⟩,⟨2,0,1,4⟩,⟨2,0,2,3⟩,⟨2,0,3,5⟩,⟨2,0,4,3⟩,⟨2,0,5,5⟩,⟨2,0,6,2⟩,⟨2,0,7,4⟩,⟨2,0,8,3⟩,⟨3,0,0,6⟩,⟨3,0,1,5⟩,⟨3,0,2,4⟩,⟨3,0,3,6⟩,⟨3,0,4,4⟩,⟨3,0,5,6⟩,⟨3,0,6,3⟩,⟨3,0,7,5⟩,⟨3,0,8,4⟩,⟨4,0,0,7⟩,⟨4,0,1,6⟩,⟨4,0,2,5⟩,⟨4,0,3,7⟩,⟨4,0,4,5⟩,⟨4,0,5,7⟩,⟨4,0,6,4⟩,⟨4,0,7,6⟩,⟨4,0,8,5⟩,⟨5,0,0,8⟩,⟨5,0,1,7⟩,⟨5,0,2,6⟩,⟨5,0,3,8⟩,⟨5,0,4,6⟩,⟨5,0,5,8⟩,⟨5,0,6,5⟩,⟨5,0,7,7⟩,⟨5,0,8,6⟩,⟨6,0,0,9⟩,⟨6,0,1,8⟩,⟨6,0,2,7⟩,⟨6,0,3,9⟩,⟨6,0,4,7⟩,⟨6,0,5,9⟩,⟨6,0,6,6⟩,⟨6,0,7,8⟩,⟨6,0,8,7⟩,⟨7,0,0,10⟩,⟨7,0,1,9⟩,⟨7,0,2,8⟩,⟨7,0,3,10⟩,⟨7,0,4,8⟩,⟨7,0,5,10⟩,⟨7,0,6,7⟩,⟨7,0,7,9⟩,⟨7,0,8,8⟩,⟨8,0,0,11⟩,⟨8,0,1,10⟩,⟨8,0,2,9⟩,⟨8,0,3,11⟩,⟨8,0,4,9⟩,⟨8,0,5,11⟩,⟨8,0,6,8⟩,⟨8,0,7,10⟩,⟨8,0,8,9⟩,⟨9,0,0,12⟩,⟨9,0,1,11⟩,⟨9,0,2,10⟩,⟨9,0,3,12⟩,⟨9,0,4,10⟩,⟨9,0,5,12⟩,⟨9,0,6,9⟩,⟨9,0,7,11⟩,⟨9,0,8,10⟩]⟩,
⟨1,1,1,0,0,[(-1,1,0),(1,-1,0),(1,1,2)],1,1,2,2,0,0,0,0,166970024678493633378762592796847532520826339549726443378156577861313291874927222167373289892357283900044724092431027150305185535045206309527837764303414761637457909002618100930709423995528197210745383598969861648551506758914473056439179069294759847967295173514221802923681025618702244007946,1853535701846358453076515800929802508649306249285218805976386120271807797299,[⟨1,1,0,5⟩,⟨1,1,1,6⟩,⟨1,1,2,7⟩,⟨1,1,3,13⟩,⟨1,1,4,8⟩,⟨1,1,5,12⟩,⟨1,1,6,9⟩,⟨1,1,7,11⟩,⟨1,1,8,10⟩]⟩,
⟨1,-1,1,0,0,[(-1,-1,0),(1,1,0),(-1,1,2)],-1,1,2,2,0,0,0,0,168188784027256896594942639591365332950717310145694843526648369492016225569663670059368333249647818304242580337490660116337356568462424671063204918639055245630897569392542187491788261565649085076113141743420041144433733839271196645020148470342103282855848092504101144206545927533498460298379,1853977440574145321306630748531770236917574659687935764663732106643620419638,[⟨-1,1,0,6⟩,⟨-1,1,1,7⟩,⟨-1,1,2,8⟩,⟨-1,1,3,13⟩,⟨-1,1,4,8⟩,⟨-1,1,5,12⟩,⟨-1,1,6,9⟩,⟨-1,1,7,11⟩,⟨-1,1,8,10⟩]⟩,
⟨1,-9,0,0,0,[(0,-1,0),(0,1,0),(-1,0,1)],-1,0,1,9,0,0,0,0,200055149290082589080767277806880841957492699353785479171346319498537372389941008603106914492333186705378533141004471517070104864737538857311753099401112679549512561666014712269588245941238304003838693250091067484705310005171489645740632381259072226586939155660908130966947184431820111993137015302140530160821159425029774024764922634035498916461528496099381084745351364357063762847418494395145122313039888028249904688879009714683129705541223354205100374280637210340268417347496212908725573903068769275893443078203092088753801919946396352862862120035582566396023015671292011716955875332343566118667362801325540123021063423823119708628467246904516517396744885998204649693915173721381910498883666224602610406107562013160712293195156038523185062360597184913028940388770380827503129296841636625885357349186827167441462779042208152843811417553709023724199190341249216723858261476037813194327422214021444306121664333910697981779881340237721822855144412426812911131893948435218750865438179368289445666783937129986262333791230006513291506005865809245346150304765496754145944948613666953132597896813142632019400812925928769575742278592904537263498512823411742137604238852246385297695162892431760879097592012628591250838599448180592610362877383708939966290523902246359634168439718702698442801066126849352174394810912548551217211236397508107565717070622093532859143081673676087590786259260805528639736176340389149354309236806253672739092289562524361297995317407355430378947034712751528029383805236480034906581166803517441842716254170991374737528490272242264017560593447674699663852694305728170730939841774292609077546488245285719398241343428961330110702277674657134499718645577928818985043665501291685261866606449330826202113242676598321093999873096402214198084535756016569180614344625693014815221641042293024735646854787130880313331720657325162592679920319294298728520016565753331758581367308330837353380926727648156862105045509158762930969238270420497545223127417212447438526486075743532707337455959103111781756629855691690979292842534762239302972086047887626103620166847412355266070025636135977509062221894745079596987616739182597850650964103181946920791968925841068093738989347184679965635441346445911871589789519641756809525018776150743657964100625755900550711937251860835040625267498808965675296486343458945183401053559729150637210163311179512811336025309679780430518654611102511474766506336176306411581451904667639982476312567979562172599481215310513565174377757969924528771699791128224676736977687397492306551584370379076283542564664648960398505014659983216013459641707594149192032781304759858201513886041133151552010470600527460474294165378471024770525601168322515163984722964630,17782405797053685905957341781647579932559018874226154621973155022553004688074050062257718523425275072199547158711424881380645710093918992619525718403569528953806909502230239522422515584999660648860038686572872362516895010568409606016860172206164534144396073220779799158526737528787355239393724652117785622668171951922805363088292070235066178360326533150070567879478711371970596303613002957744899699518254568125782928391235647565793016780847973003545665994754500456053999978622526381098282472220671823329111205608014254485311274820250485758364146205173450199945964823419196916836294546412030576948313117895740938368957500611439260219013045456444448707457480313190393361237759622481942,[⟨-1,0,0,5⟩,⟨-1,0,1,4⟩,⟨-1,0,2,3⟩,⟨-1,0,3,5⟩,⟨-1,0,4,2⟩,⟨-1,0,5,4⟩,⟨-1,0,6,1⟩,⟨-1,0,7,3⟩,⟨-1,0,8,2⟩,⟨-2,0,0,6⟩,⟨-2,0,1,5⟩,⟨-2,0,2,4⟩,⟨-2,0,3,6⟩,⟨-2,0,4,3⟩,⟨-2,0,5,5⟩,⟨-2,0,6,2⟩,⟨-2,0,7,4⟩,⟨-2,0,8,3⟩,⟨-3,0,0,7⟩,⟨-3,0,1,6⟩,⟨-3,0,2,5⟩,⟨-3,0,3,7⟩,⟨-3,0,4,4⟩,⟨-3,0,5,6⟩,⟨-3,0,6,3⟩,⟨-3,0,7,5⟩,⟨-3,0,8,4⟩,⟨-4,0,0,8⟩,⟨-4,0,1,7⟩,⟨-4,0,2,6⟩,⟨-4,0,3,8⟩,⟨-4,0,4,5⟩,⟨-4,0,5,7⟩,⟨-4,0,6,4⟩,⟨-4,0,7,6⟩,⟨-4,0,8,5⟩,⟨-5,0,0,9⟩,⟨-5,0,1,8⟩,⟨-5,0,2,7⟩,⟨-5,0,3,9⟩,⟨-5,0,4,6⟩,⟨-5,0,5,8⟩,⟨-5,0,6,5⟩,⟨-5,0,7,7⟩,⟨-5,0,8,6⟩,⟨-6,0,0,10⟩,⟨-6,0,1,9⟩,⟨-6,0,2,8⟩,⟨-6,0,3,10⟩,⟨-6,0,4,7⟩,⟨-6,0,5,9⟩,⟨-6,0,6,6⟩,⟨-6,0,7,8⟩,⟨-6,0,8,7⟩,⟨-7,0,0,11⟩,⟨-7,0,1,10⟩,⟨-7,0,2,9⟩,⟨-7,0,3,11⟩,⟨-7,0,4,8⟩,⟨-7,0,5,10⟩,⟨-7,0,6,7⟩,⟨-7,0,7,9⟩,⟨-7,0,8,8⟩,⟨-8,0,0,12⟩,⟨-8,0,1,11⟩,⟨-8,0,2,10⟩,⟨-8,0,3,12⟩,⟨-8,0,4,9⟩,⟨-8,0,5,11⟩,⟨-8,0,6,8⟩,⟨-8,0,7,10⟩,⟨-8,0,8,9⟩,⟨-9,0,0,13⟩,⟨-9,0,1,12⟩,⟨-9,0,2,11⟩,⟨-9,0,3,13⟩,⟨-9,0,4,10⟩,⟨-9,0,5,12⟩,⟨-9,0,6,9⟩,⟨-9,0,7,11⟩,⟨-9,0,8,10⟩]⟩,
⟨2,-1,-1,1,-1,[(-1,-1,1),(1,-1,1)],-1,-1,1,2,1,-1,1,2,44943935205869052268041864183704389428309790497799220878223451465670866322388956507244228412948064855173436439370584113957527608231114098464794703020124274691441698532236591770010366696958484419651542798000417928812275417072078116632878791642320103932103785906508988133560483790496760037683091055580444650012406524572252993604340394709285488931840390203527550716799611252707405038234909910347836070174096542857470982302039299196691967918135670799959698806178286449517252863443885497859000037299317915673187229527139124406121348979397307542747877843337776061473584072353692285341615697225092230680835415624410856839424834977318820395750724564380428402294725027939803014425000025803850606957572798439750217284757286712550463604091079547609885926041539505095277642202106701194298946550441967898147683040009531653093008978170647960682254650586879157893390425567068923911780741706562476314592677850973671565141629921271945094609700755299856305685590696063812306026137051707572464902138148583519111275071035339252820118602183246085344524970040772610626933126962445820170255539274933904831083521821266285317231107261338718342107946412954748671096510975242705651239044185621926880000151,729842361468341847276942489656199820697912694878815902568449948278138570418077814031800109825110047537786556533564270647185916918408570537955113677291715034314763080390374133498506554149345646419222326993233161547687539180489905967106914347608267530893688475524891760712081033103724108446005592961959959,[⟨0,-2,0,22⟩,⟨0,-2,1,21⟩,⟨0,-2,2,20⟩,⟨0,-2,3,14⟩,⟨0,-2,4,19⟩,⟨0,-2,5,15⟩,⟨0,-2,6,18⟩,⟨0,-2,7,16⟩,⟨0,-2,8,17⟩,⟨0,-1,0,13⟩,⟨0,-1,1,12⟩,⟨0,-1,2,11⟩,⟨0,-1,3,5⟩,⟨0,-1,4,10⟩,⟨0,-1,5,6⟩,⟨0,-1,6,9⟩,⟨0,-1,7,7⟩,⟨0,-1,8,8⟩]⟩,
⟨2,1,-1,9,0,[(0,-9,1),(1,1,1)],0,-9,1,9,1,1,1,9,8543267180891992488512219720448740505770456609089204566950232130739367915337465393108777204548645691052738577463691849473793788386619208786974587288140933724913266791622274832708270005803827839941555485888653652729132551534692797592397503323229058554950783781535992246624322553283518861105311498345370228248669982729832430365334134657735219392908806937098357155984019025056370152808035719874624117478734816003246301204947580791926795357035598710971809217719980109164944671184843993107884374869521939743634786851326447630898776660990815873060608777611992766584614987871899479734038820060109078460978743389487741232845957173411928014020256885807102309795757216443327547954049031674254400088359835078627879902896596775191443149623885040025991368255314930207288079564297970544240756483438920813175325463242016474564444632187751412644068429218817259998185510406409320289310681679803447241420433036300726683954377466736820178990628828723374247872039428116805330957939855167798523555608813344202120613314512421044496028594567942312271780065660493412368155005322986803514960640275258321678863450614465074949777676982650209077508897554593783814128067518006912482250222072568201150011156232879766758286160982740760762298393923523258063565061869080701521710479911979500288712282669809126491838117764301641791193405108001535370900400836519404221251217669236070528654352956828063474157845701160448372892758686048256644172417053255128766968831192664173871421951834977623463104548135308772111484383876789886707340771253326476226935817204349072859634811558502270509640069363966074757687900069666674996081478214045477959607521373207381896439742115418879973978284100880014412968210470842477852454830929617647825344475039978630052875769019442887782481013353260600967193310856421804140663188670108765185749672595933079137552711435079248828753569678418555232089851851628213507500507648161081674672997179935148393368098002690018160374851961165169666332954679243244004388607748644351477557944893615223259814381414012849046744627555774028734889623998608444309954179292536088557513150697862617787264611747944067948168493758623023223906472097987242065706302781480214476473482917183974927334202596085947256366396688549346701949045056863485103281696565746581240551934959642989323897824401884753535864722593057640648895783730353861123265205445052420993615701137390185508202809937647078165593893735761279483686444372095596909278018199791929601117537941752451884400122034056623659464840750551045318097137401324948507733737479024586464726319118586154775469884215011110490208789667171701811043365070366857293404095822208660296802756765605875723294251561236744540500049747865423266579759534712484359561012086588440937505155260626399794314127712053055160287248118437527016295415477601304060915622835568808276747693107088705648532713530725102931692222054639099478214280002002923760666952522558250763653898818742175137498391229643401844065226983801918907008134132202942590918827964874922236016078246358759532021454507137521794950181251233322235986111960690000965665233265525198505080841362240677612046225026981662234636283932369408709791655747224266186324358609490344340821740882023018345958465321466514938193357487627047358199612824723573440957798679860604051322821670320518081637908338036033238162677499417154465397759733105366294402225093521323472492848480286005677171055216527692271814863687886259939724826884954365839248325328218889451750005009194304532521755581759379941579949505237734853065196543626658546758692692616405045815673163295213463754941368710701932071991343979630608230680380778612462898604897631317334459285000287889689519525342940959731882435274544125515761811972695157010621023394930125460439346622252732531623117375280238793963296183342549201660385901451892562313261773650120733533815662915129283059435946602398574867420609197137668465318507191926066687525964148389904853936649749574753026669485991447082283192635441296224271402531812575329145216972431396591852104604516135515923506283170576979010295978464082726230180931681758518648155602559181491264598044975006867270551282517782313021220875655663020843144151865544165613561146714622271288701769278618598917617101383460062331963947468457771856662033585976610370631603498590192932091205656234772439430808085811275399118960848887421417909338546022324756298626785796052055708736141402878141774172907357848981207681350098930769525217756815285887452529102696243427992940369601277610147987614287265524667553145650273479047269100521073300621404046036673147983840781120109185810904651762605909676957444964611978837130424793127600142534456818969476745138757519423773353714493103408514107410281938718440952222341787192616191548557571071819401166124532804879986431860983335068848466893228706739861235488334465804383608594324967576287353201288087950411909206975542657535139847325539356577133101518432861538927253718939236168492663203986811458141823479596216489574519118461384152269214343728716440402926106663344578864997007890856796307457760228548127730729878565028429276713633258337545370296752734391707625033791402792978425778207626032216794541340632223766957070027017486151703742030891940760048683930974204882465448601692049990380629326722937948700052697809209339298481313227718955750464942549205172176212042207888970466573824821448601769769502131748912643826370207270474353960136193961654812471175781617342272247166930946,1319092540888325243859733650079905181071073401087871240642101239214618356617719121429179654549127323296977457844562421185663589701634574221599307663019199440993456406334113830473615872503977322900561900178522974018679211450721899519537434901871693190221229771620481014763563221991341720799139119854246467163978179431113613905740936692413769569802407286257616578679904835275882387828892501676825841737249486850219903596905253314221817725296686676932726980407889560836977076848137333098097271032796806987975200124123941646842047465316318074289671549429274510960555216567806543477684486869262978274316467263295357390417743244161730837822533705550654134738854165440683749634749369926133020688980941955530536089634712690508736561003480980265757504974090524800685815442698201711562755176459920242375846724135948324348266277262935835248376466684051690664393812644305131791324804931903508845959319222282380746764056784694951358863104158294634725823614517432876423786478077603911093744363699387183559343693388359962229854466034936139965666267372046565950117033421831462253258386579793432660889692864828855691258842430955184536103866376358056870069996992522399471394893076783125706123112555952950732054154554373036304118053009288217193041884052730281727045838483084225889882831314895990861092489378516516283955550592751175931550619502604161017642674837444360485091878457706520,[⟨2,-1,0,13⟩,⟨2,-1,1,12⟩,⟨2,-1,2,11⟩,⟨2,-1,3,6⟩,⟨2,-1,4,11⟩,⟨2,-1,5,7⟩,⟨2,-1,6,10⟩,⟨2,-1,7,8⟩,⟨2,-1,8,9⟩,⟨3,-1,0,14⟩,⟨3,-1,1,13⟩,⟨3,-1,2,12⟩,⟨3,-1,3,7⟩,⟨3,-1,4,12⟩,⟨3,-1,5,8⟩,⟨3,-1,6,11⟩,⟨3,-1,7,9⟩,⟨3,-1,8,10⟩,⟨4,-1,0,15⟩,⟨4,-1,1,14⟩,⟨4,-1,2,13⟩,⟨4,-1,3,8⟩,⟨4,-1,4,13⟩,⟨4,-1,5,9⟩,⟨4,-1,6,12⟩,⟨4,-1,7,10⟩,⟨4,-1,8,11⟩,⟨5,-1,0,16⟩,⟨5,-1,1,15⟩,⟨5,-1,2,14⟩,⟨5,-1,3,9⟩,⟨5,-1,4,14⟩,⟨5,-1,5,10⟩,⟨5,-1,6,13⟩,⟨5,-1,7,11⟩,⟨5,-1,8,12⟩,⟨6,-1,0,17⟩,⟨6,-1,1,16⟩,⟨6,-1,2,15⟩,⟨6,-1,3,10⟩,⟨6,-1,4,15⟩,⟨6,-1,5,11⟩,⟨6,-1,6,14⟩,⟨6,-1,7,12⟩,⟨6,-1,8,13⟩,⟨7,-1,0,18⟩,⟨7,-1,1,17⟩,⟨7,-1,2,16⟩,⟨7,-1,3,11⟩,⟨7,-1,4,16⟩,⟨7,-1,5,12⟩,⟨7,-1,6,15⟩,⟨7,-1,7,13⟩,⟨7,-1,8,14⟩,⟨8,-1,0,19⟩,⟨8,-1,1,18⟩,⟨8,-1,2,17⟩,⟨8,-1,3,12⟩,⟨8,-1,4,17⟩,⟨8,-1,5,13⟩,⟨8,-1,6,16⟩,⟨8,-1,7,14⟩,⟨8,-1,8,15⟩,⟨9,-1,0,20⟩,⟨9,-1,1,19⟩,⟨9,-1,2,18⟩,⟨9,-1,3,13⟩,⟨9,-1,4,18⟩,⟨9,-1,5,14⟩,⟨9,-1,6,17⟩,⟨9,-1,7,15⟩,⟨9,-1,8,16⟩,⟨10,-1,0,21⟩,⟨10,-1,1,20⟩,⟨10,-1,2,19⟩,⟨10,-1,3,14⟩,⟨10,-1,4,19⟩,⟨10,-1,5,15⟩,⟨10,-1,6,18⟩,⟨10,-1,7,16⟩,⟨10,-1,8,17⟩]⟩,
⟨2,9,0,1,1,[(1,-1,1),(0,9,1)],1,-1,1,9,0,9,1,9,8606085321927933194851149525054597524080140237046480369188344570135449667122692813064114104322001150686482318506451204245224702347746287771380553603565487549530075747572732753141332594080875057374891061604775028120547104561696921132412540731230518469142912276726401337033902379342053094105237491236477134799680859722269315345225544338345860253449913498575612033191402964160159429569556105312384093115578611197299465155484322447414280829878151700135116666906602684386619804774310420596143073678571245751705660840097300561189290715454987668914315910258207807840452809785095180549653974547893109627044745280384485514059009552035080920842340464702796169075422300397809416169165580225160409125572044545850505144286872813006961427109896869867261459233841769541373035972140483905966946457611573585957120667966892367924342312880501210658796171636182740646728449162271740088321156538035027938297010219870663343597723639440008601331367931492847479638311783931737133624938171185330296305565115380178293981986012965848826023702244760115039279575243993754127058388396288120570612207539297919013298536001565630887648045447742398923068970792333128397973937195887527231127243317609831607446371184570591800464502929395168704863495362979182869128984940605296885956446637891818006938605477770757898766932140594460068533140770540367536934333489870172926668313974776254555310329445892471295222155068491900093667653269120704926305571858912551976382465520128850148325241097801402100463953468136206314548082425802366047166668738664393186219019797276233571478509948054001377390532977706410508884835163790830154976289412020563518444103571315443944917964947714856584209548026828642835204578221531227675699064375247871567908028869045286784897639429658793351958393457216937221375624009284523510475260049176444072232618539378292694195190686661045764021230864127842097904727702640681978723694456948112586492784710969453873510369146013482908774680397814497167834905866702451329431467907686098886808165785973449197097853430607257638870926600253682647584591373121621529960237915386998864987976914067760414836158834917613832216400864226971827206740694187070990876125949670962313489094507576379732929762006506131138661905180882994447294397326649249602306070771289285283300342679183315767199646122692892467097850909942350296194524618295270924136249969239835692665374053492414448792520207207293414691718349776163312598526540612247311758750394271611901430251302077475425467817352276838516263339467726768035689832325629335871527766401440899604003162452256824805300631650263760337936542712797717592726499244566477576631020362554880794484022953432742659052673543199552479057885273609913275886653996333540218779774490944553084821166483831281653058898879621861847202000605184426628864565482281876398554936787123128284959524252288255865538996998589077044607861289318989370698244544454818307079029580734109667501682493917715592578237752814223108232764795287718795742850205593664854107367052108588675849738690069720475730107237520177546885282706497888763686642042195082358183528827963561784734921781383328902564873322001405154200735832915175218282751750339107221741753725551175049461802148051715269616486330975867020693381744517076417592468459162418122823445927410049298732934817722978198912847238471464315045936432945354976235683328509510232028030695949965007886330193902928076561096911101294925459838755986203816720704517249350902432391666037143778487556232982477513742972801179226342681437141948265996238155126916747001864432513378332364349953482607829997812090652864538580041159682413961076994886176218217050905578313869309634940606196644997051280725640343189561532528294555207572073051412231588555316040919438014530722151195705360743099406227611975958108325622536422523449335319095768495408275189012531904340753617645526420735637895317272919758893942625943023665656505510530382343560842242999402271162447423133610042773325787390486911894012667146361746307517712564860712528453669477988887111773676166501016732964627900216343978581275228112125516148817376024729971054053328547443656409990868870083825117627474748723703212046143498931156254318659610069231739576889159702785202900523047527776967619624807419333785900750487874037045184426127495481754153371371763391285168931896598061653653849775009378295154883849537496505600856710401990262264231560455632620213451249059965989432178585561504537950127188147119477952216387745118286282066615857018395460010303970577279650873111313616946705676116355741195092559646136121421210101614051763568974766581361760859783835112503707347706440432171774867837340534962143836190944478689018248162041643742658059190783377708015444036445328644516142332560918242280385037106166464022099025566157550141265067787926009656692957708542720598894728964651039327335950592099504482024315938672547931718287774966772350751167176795398576523442629565621751284816291446808034284456047215523704581050690903281071396938068020346148848121214048638069071479714083031370182533601043947015469589668093792474984785971789141909530024028239658519970684271502318252837739874560663180054420862448805654253467576969891495805975949088428387994150575311039931882789759269879956684176565670949069766220760021792603861914384297097883448915603648161663918160060333121683438968055666720817918129039058608938079216858786867968786254872991665165223778595083943594960827022842387690469578668001284,1319273536022914750616580511035343323919332799521226002656389626511048114689702860854863164030933609428667162700765335619747446143133806660926294519145106736369843424550072123989994353011831710092229405695408023183109972478575983302126914064025477358169572372751866709112968510465059790126602759922165657419419317440848011241117354843569133992085682471394331880383629165566235705339372298655158380659164350797520586737208601992113220697046810261821946386802314032924131811596510753743024511346553272767788181708765543317290064602585017694755664367972371992108753233867611396424544383375140871057784725925024176341555638405880262750152236950583042871429743287740107277289848939033206964076111531717222108357258608626616567575465393716206094604251048614084847614527250235394539555377775152780567534825179278605961385451281901834747509585362530597605111975079096587558510671741126402295820879171898222643733647623254323176450392733279838389386031582031651081429258111793894690148232950682510925788416822347761081471935042722789225974893132457023626601795519687246431938663157224208341055730071080790073696923173847832604001119291580315967313966992036284989950773448398877330492968170138139432738424209058890071779547444449498253383247218463725129401426374137022437495064682489468467075821879244455527077099783540874641594954682188123779269277134380476913058859804940292,[⟨2,1,0,6⟩,⟨2,1,1,7⟩,⟨2,1,2,8⟩,⟨2,1,3,13⟩,⟨2,1,4,9⟩,⟨2,1,5,13⟩,⟨2,1,6,10⟩,⟨2,1,7,12⟩,⟨2,1,8,11⟩,⟨3,1,0,7⟩,⟨3,1,1,8⟩,⟨3,1,2,9⟩,⟨3,1,3,14⟩,⟨3,1,4,10⟩,⟨3,1,5,14⟩,⟨3,1,6,11⟩,⟨3,1,7,13⟩,⟨3,1,8,12⟩,⟨4,1,0,8⟩,⟨4,1,1,9⟩,⟨4,1,2,10⟩,⟨4,1,3,15⟩,⟨4,1,4,11⟩,⟨4,1,5,15⟩,⟨4,1,6,12⟩,⟨4,1,7,14⟩,⟨4,1,8,13⟩,⟨5,1,0,9⟩,⟨5,1,1,10⟩,⟨5,1,2,11⟩,⟨5,1,3,16⟩,⟨5,1,4,12⟩,⟨5,1,5,16⟩,⟨5,1,6,13⟩,⟨5,1,7,15⟩,⟨5,1,8,14⟩,⟨6,1,0,10⟩,⟨6,1,1,11⟩,⟨6,1,2,12⟩,⟨6,1,3,17⟩,⟨6,1,4,13⟩,⟨6,1,5,17⟩,⟨6,1,6,14⟩,⟨6,1,7,16⟩,⟨6,1,8,15⟩,⟨7,1,0,11⟩,⟨7,1,1,12⟩,⟨7,1,2,13⟩,⟨7,1,3,18⟩,⟨7,1,4,14⟩,⟨7,1,5,18⟩,⟨7,1,6,15⟩,⟨7,1,7,17⟩,⟨7,1,8,16⟩,⟨8,1,0,12⟩,⟨8,1,1,13⟩,⟨8,1,2,14⟩,⟨8,1,3,19⟩,⟨8,1,4,15⟩,⟨8,1,5,19⟩,⟨8,1,6,16⟩,⟨8,1,7,18⟩,⟨8,1,8,17⟩,⟨9,1,0,13⟩,⟨9,1,1,14⟩,⟨9,1,2,15⟩,⟨9,1,3,20⟩,⟨9,1,4,16⟩,⟨9,1,5,20⟩,⟨9,1,6,17⟩,⟨9,1,7,19⟩,⟨9,1,8,18⟩,⟨10,1,0,14⟩,⟨10,1,1,15⟩,⟨10,1,2,16⟩,⟨10,1,3,21⟩,⟨10,1,4,17⟩,⟨10,1,5,21⟩,⟨10,1,6,18⟩,⟨10,1,7,20⟩,⟨10,1,8,19⟩]⟩,
⟨2,1,1,-1,1,[(1,1,1),(-1,1,1)],1,1,1,2,-1,1,1,2,45943519781215176754688191994984078571623160562502265341276888088879560236604949720378692849428309012306129878982634953232948658914343697161046661362483984983769388192388983079924848866124546573819246150484163969528258367367089537147571062190987356620061359760376334574651236993361569504888886251810307426510482510525491021086352789306410135740648508701667473649373066971881290607138374360783788730599041865686793092662438815195215877472357472973331089172045414511342650219114574654432916887739083327485457207399196343409221538133142555965635858972206627488771177179074997835117326628751612565648810805714910331427995696910121678654841097426810925613736079905722397802158608050782279144370063975107730438103627400311617297865103919116866762438018369570723063621681755744715704420315884087360916981132110649878059780323369077719990453116610296083235990214779060195281041919639647018925331657921879964440548203445383128384153677374939035607858211038829017575222828095569410828039797377889387285205806822115188993658893782668719756455889039025508415352932427979570694945229223777172170463211493718030144732696220171348925422326783494202639264391482656893731640401186707615229726725,727665726758755143132107289584008154495817493968306518802683036335097478058637242438112265147024336086013051899436714476331127521272611138595099082318507586788272026580757211819948571551971161958956882430267276501249639487839300740524547125507293603861007718694493570378210277601703381033219486221408304,[⟨0,1,0,5⟩,⟨0,1,1,6⟩,⟨0,1,2,7⟩,⟨0,1,3,13⟩,⟨0,1,4,8⟩,⟨0,1,5,12⟩,⟨0,1,6,9⟩,⟨0,1,7,11⟩,⟨0,1,8,10⟩,⟨0,2,0,14⟩,⟨0,2,1,15⟩,⟨0,2,2,16⟩,⟨0,2,3,22⟩,⟨0,2,4,17⟩,⟨0,2,5,21⟩,⟨0,2,6,18⟩,⟨0,2,7,20⟩,⟨0,2,8,19⟩]⟩,
⟨2,-1,1,-9,0,[(0,9,1),(-1,-1,1)],0,9,1,9,-1,-1,1,9,8731721514137764466773195418725584814341633739356192977964881951286051491902123050296186546666881516128719778923379931269306730292869227049675382856736382129874331649714874980930390790030768553912164533577954615435962140494072388924652142519305864202177781739113307949817313236890366478170931810667340896697196854336929274629217849647774544324669169061063324383993460703280221943800701454259905846941319049906498093192809611111064305708346976584665671138933404419907948028796532695814297384037703076505680386124836036653486261351678374845660383532258082222013495409928569606436655593108250663049651436750505925557079689394480199556464139543279638531052143005697681228005369126692634609616995820505694833708335970874807497334941935581944287488275879321822491576420682414267926805204255260011245544034682677592657952931435512162788485562840543098332353170203813076824421238609456314448269288607536600464302805047588578537745494833902850139045952463145271656271474545453672087265106166221788093501410667690836470491311600373716384416210034710171386776993545645472677317812893815260224561951428614367419672668587669685600923797773864876409145930127517888965700554060357302241178392854439957328651247434862690011133606783854339706028435502080564687194772470304379288837208451432180039462036040470285447210004223678557065203776268233938668691332620050167525739501538559759433010272681870052540815488674469984868812974055432748800717028699532532588342323271969596909887702076615127108304320747593047089920744124223714109059313906890356525675097999202745277116453024213463566848072426492807138413892959848560110385912550446214766913067217212526277757309759981396065189077260230713652241740622904936159430286822327089281253490138451015657050502818038515828834844453649964000678881596139067219023161787604874545071204759896130334824037501587727964649673804967151003899304845110983245641248194977562407235219243438173554755996241004193203498346327301487798780638371690129412410057488008563307534395973351688001182352756976232674114400064064740775612461503625112303741857461819986511008257957556816931480852151797696904309283587852455815905295459367272823720007603231368044596857769742448843570646230753178667001490525060350916293143642201772868956703375885215172149972146283400498255796285301583889329915722421519021293977354709940177559244290717941189343312798548022072056560309516018231819071956370325080625579633475919613059309340115171887145296448406067422711437346534005026792128593158114791587623931453341525433271257356900243353890107238456825579220398446054907514475003663406309434312260095119319170851937322943121585378491366908202806111467828493080934419577079128736145315925659836362010385154308329760732156455133745639061662573760560838039419243825559867347517187756890773326820092716688806690749523458288633006726252016228928497513646768477389316573511090623919674770254125380362191192910815399514328789719994719747371938516576856361816931990770818408546685022782200908956663593690733294153150393216148359813528347785629698367679530761804312243132380976903629636110536072454577389971787522284561840935345751760713998106593158238985464692093623821587138726269970289240099295452437033503631287887396974107037850640058797063341467491234487456990434971750725856231245125480870076054454244968594801280428612068963954656635561788691171245451314221579455488072872828952440794382506262223204128124408226747827801026420562247602343533757759304479805423334350813941619589610581425959544838687680722726993062364680999085407390332080172630495380246223857469473677392203011967452244331127145776754628006450137684836603665696427772492829161229615350548820752789253805187895950620865537403073201918842617057276752400582387611735948098952733640603589651506577083290131579110428023317761740056811500206200828577236894735569343657642324537121515785243321699189372648129828562043938690808662006155699080436231517500905388240127381912011265692146946425243874619333904070100431904977141087540638948213974736539547601570837803692902028814017660492938465671994949215635988377947638839782887013955133183583060340055086193566165359980866716667738529072127291209263509233981350812348884418831396304834470473506943736047797483818562239865975474429107867994346270631917111662231531758362183543158907522383786009970077663637174698100206934935586136906202907636685526189320715481486881078896364089715145358325527451736773142109256244259225166888245130256561269501043159766816627283365352629633208916999521999673672907984696520544006992543414470139606615852963637811275136381787675843380805741391490418790262745318595058233204240333645898316041276535110899084990296065247121081196149491233590813130158549837901843479522531064028407763423067005817534586677434128624971317959068038567663723152863017065621867312253388790370389076764258258474829183897581715001108027682793533694553107948100420590311251674334605935663278131865642783086360894201662748978406929738674852092701567125575253149160438566588525784641876265621822331906464235588405643508907355832601307393664863568200346743374845105896382400978846280416483108472293371346374491983853881124257425176185712256958861836219936375754224707555123272940302701309652154065561511546363866563280115506163235513936651002904814696955133292594190277299035054472476499542311433386916878943280134374576013397935659189187735938138428955787,969228945726808682995318402677814743169517457872461665155856759134761395399874174860431582244806296155614854032493072182116872668340591585750124179719311126055665037078896042346530057356199671198506103148465372937462018877735999731574426150701321368891078406891136771838738291410830131904054173135003204992413190232091037022924927759550722347240367826684634227028978168601501627990985092811984927285941910947805529389096542150863967792584204163175561935372208609966342514179270001905471460278363854121591841363609881766742605397344531177174705274452779604084718124304583983158595514899519472426200566992228734450722953130825321057051960083641738849761105800091981566918061649839933737156243663744891590396294090233136457767022578791146616614486099630165000527971470621841312335420188048279224833358431623600588156847178365375416598096787221241526680649167523354106416483232895803016064317767714940826184214942003160742984568933255318192742273493849297093646517208750460627334025907318498602363960167137317938102288505098274322952219554198904134634670863630494333888491053108677622793855770088448256674959722670751051608569210479456056880873688489475394496241166067389171494592862505178462082158759117994298909964846857158386359433380452397684932720792002559035724685491485222826379690961151808663661828908940232501161220085799370182791774943397926025070859829303350,[⟨-10,1,0,15⟩,⟨-10,1,1,16⟩,⟨-10,1,2,17⟩,⟨-10,1,3,22⟩,⟨-10,1,4,17⟩,⟨-10,1,5,21⟩,⟨-10,1,6,18⟩,⟨-10,1,7,20⟩,⟨-10,1,8,19⟩,⟨-9,1,0,14⟩,⟨-9,1,1,15⟩,⟨-9,1,2,16⟩,⟨-9,1,3,21⟩,⟨-9,1,4,16⟩,⟨-9,1,5,20⟩,⟨-9,1,6,17⟩,⟨-9,1,7,19⟩,⟨-9,1,8,18⟩,⟨-8,1,0,13⟩,⟨-8,1,1,14⟩,⟨-8,1,2,15⟩,⟨-8,1,3,20⟩,⟨-8,1,4,15⟩,⟨-8,1,5,19⟩,⟨-8,1,6,16⟩,⟨-8,1,7,18⟩,⟨-8,1,8,17⟩,⟨-7,1,0,12⟩,⟨-7,1,1,13⟩,⟨-7,1,2,14⟩,⟨-7,1,3,19⟩,⟨-7,1,4,14⟩,⟨-7,1,5,18⟩,⟨-7,1,6,15⟩,⟨-7,1,7,17⟩,⟨-7,1,8,16⟩,⟨-6,1,0,11⟩,⟨-6,1,1,12⟩,⟨-6,1,2,13⟩,⟨-6,1,3,18⟩,⟨-6,1,4,13⟩,⟨-6,1,5,17⟩,⟨-6,1,6,14⟩,⟨-6,1,7,16⟩,⟨-6,1,8,15⟩,⟨-5,1,0,10⟩,⟨-5,1,1,11⟩,⟨-5,1,2,12⟩,⟨-5,1,3,17⟩,⟨-5,1,4,12⟩,⟨-5,1,5,16⟩,⟨-5,1,6,13⟩,⟨-5,1,7,15⟩,⟨-5,1,8,14⟩,⟨-4,1,0,9⟩,⟨-4,1,1,10⟩,⟨-4,1,2,11⟩,⟨-4,1,3,16⟩,⟨-4,1,4,11⟩,⟨-4,1,5,15⟩,⟨-4,1,6,12⟩,⟨-4,1,7,14⟩,⟨-4,1,8,13⟩,⟨-3,1,0,8⟩,⟨-3,1,1,9⟩,⟨-3,1,2,10⟩,⟨-3,1,3,15⟩,⟨-3,1,4,10⟩,⟨-3,1,5,14⟩,⟨-3,1,6,11⟩,⟨-3,1,7,13⟩,⟨-3,1,8,12⟩,⟨-2,1,0,7⟩,⟨-2,1,1,8⟩,⟨-2,1,2,9⟩,⟨-2,1,3,14⟩,⟨-2,1,4,9⟩,⟨-2,1,5,13⟩,⟨-2,1,6,10⟩,⟨-2,1,7,12⟩,⟨-2,1,8,11⟩]⟩,
⟨2,-9,0,-1,-1,[(-1,1,1),(0,-9,1)],-1,1,1,9,0,-9,1,9,8794202507577778101329651337479061802681029802471385501626167511359815893889396098098359657825985564225080266750365114277933063728856635915201014153971886538595179062959282114791777645870436830341265660966809211305211684688364274879493629251037702348815327400532877260288440959459649997569072861825200352381799255452222799979368020784627443648715762644044083816679615549357866312994997543932750540755032491860271035312684445223148368888296350364740980149922816627326588407316652039420602938256299764907718694733946488390198247271305964096982768373502967983644752920270997984367266044480528087296887858481331987502393231433890274589537894663628455128037794092882828570483465980983244977450142236950666306772115749391153221468945451823034247406075035847043224552715368969116300147407649127573524099757469637276811116775613474940298304729691587946529243332241758343501173483169783773663141657206941342061110785246115195193458498201376717103109252580336889592436812737759311245205104084077145245101725167458071154777465904756991570316809066155217329087820350037475761152869728540064105873813512623235617677025982421363753402651871199693249465267210394879682028281004437244593604319491442575110155357607846327387030194315463017804748538988171916183880075882080932177416339521637604165559639696456898278448739426832966156944045595214557519039573871459255978223093365297457395558578383966075015143302875927902535702196026199976063165173106951353992297880879276090337364243585097307698452923986049141083692593385591782879562077087190400651979101902113568664369930901746437337496772459274751245864261470487848223201777328884182218320743681319589399110521530832394466406051935160969033670564937573926293732352080157116324812346558994463747988691798349597788782846350221657077031809468058560962719002731495137927949019543607262345292425183358526511103451859420379613481777254896121166641004019495539686781927395568086305348450842971619279097918807666881760124107819742559451414314020169463663414857166342310757904319228695116861668790606505737443201911333555349072220744785843724736245724567228327470418902666275451044876579819716867986885108649153250701135399078812374088291893993066614797098225820999895289885221888599725764821866410062929261474822232850942111306219018687857719486884519097919767461444222301113968093756901031256166851241788404599118371313473915955467289344533351908487266809413662587580163842753437206315215087791886141270246960419388800055299176965288433570290792472318509646911087182616877455033752360883430913197096552393195846983019789013142510896206350987979531830950307238089928477751960903855402431180978813151401185234376519103826752368437147480527456543035649121979388554949478630450782558433555791785481144722989063727786454240637047086668160342878844843682553583913983467863533791096704704056956732759616488444113542809738345893961622520285117368030294509157648525802312657020228966898580375197499402636352177032140439061941530735266730145116983683561186085073107032332517248474568106218607827799267692387015714737875059671073292079726039897910848880082268601661131880072240164428631958553352751597502162985253421497871043587852534627197396938668505431065827747633531823314217320931854665313403106570328315162430427144926445948204381002680703195795397997530640259981712724771567670794603023676650411716849187825869487564907848091718976687873816428002255171272095900946421938452957972450515826550514376726466365219687043405989650745205593217559559778234842604261003319394689288976386936599486543675740121839110246163733068121089937234084023131449117354927412937093754070639571363501679377995264463947513482457665427960039150648398389128956229743959253204828256015425006758571221304137976240792017064995795419886933501695097122966079712181529772785415837132343220616345176195696254641455547131603406287771935424198329415966498731220899338551693294888179741373815171791757248222378641148130245537738791265552742862916841244590538961916974105088932212752298905369034153056611160098478482610529073110538873375588808918083008284814039852257122800056716882106196325156867537225886668588746041578306278675126401590123303685320580851515269866256094045869089704519296504621633487390057955338749741155629850853521783771994402830062857112503239240958343705587649880064385781655463403642154809495386467055264749537750289607041649742919435985429719520917562252162638775506851121299467986178984902823273726438814915072670634501784904146150426758380450209476943050803655311180816008072040094003260135912460659506007995222364306281227751810092461198208117782397342988493904583745771983460329911503259509403779927099183103067949843108545512449317409164454388766766089035050321239441029252786820059826597261812981097114110633049612641993784896343694851875008967818794721397807786613759387908595173589944122907711843583592932639619749032129822175489298938434647087684029973959143046464092566981263914338811819062777323356837732641162385140602820834255903318098345209426226535408525126652614258391115524481527241744439319805110304404514321604201097318843203670111561303195855010609411392008176143568571935881125622893598000294232371028390949597226959205086552701085879747493132130336087591048203994065912978602958470284457372182589422143263407556403211010102259331806081796955796908254655222291058295458644118338093773155078194221405909116443458561164,972305863014830297700959066307143518161322361094559884044207199922714012489801231308456102481163185976824111732386663436623595682400267461609335328604559384148237166697035204009854974413693411025046559818350416617935521093505066040277208668105883776400103672336018720815976264846731389865263146187967544577184070896195639788665721656229164519735684850853881040947147726741821925496088462359325872650683060052093476292851436916637305545329653956179220668367330739797157765999216287266106791118364620810605711326870122463528057124574218062147703676944201025680794816939644098758026344155135983627178483555712047465489561155408869831037969145392899881399646294463700287923939467902720939493186716334611808767606337922774880025283882517547915108567475301991308379501733887103773618300867468215595302423098861653749521385103541326529605393277026857646884048280122282774416284506751885226243565823122387848320292460256215100008824488154219795907811624493282878872140076797883332221549919414000379736828306748820092129975519945993747379925120501309494780342980381828634357154024193950726561162325319181848952510590735018999902598096542565975357655320476628308240372028512379283960869751471235072021538466641338336505263119925929344698955195033020636022438233981081022876455249305728611297206695184152457383870869650156854866080720485212962278090374277313150656697871042588,[⟨-10,-1,0,22⟩,⟨-10,-1,1,21⟩,⟨-10,-1,2,20⟩,⟨-10,-1,3,15⟩,⟨-10,-1,4,19⟩,⟨-10,-1,5,15⟩,⟨-10,-1,6,18⟩,⟨-10,-1,7,16⟩,⟨-10,-1,8,17⟩,⟨-9,-1,0,21⟩,⟨-9,-1,1,20⟩,⟨-9,-1,2,19⟩,⟨-9,-1,3,14⟩,⟨-9,-1,4,18⟩,⟨-9,-1,5,14⟩,⟨-9,-1,6,17⟩,⟨-9,-1,7,15⟩,⟨-9,-1,8,16⟩,⟨-8,-1,0,20⟩,⟨-8,-1,1,19⟩,⟨-8,-1,2,18⟩,⟨-8,-1,3,13⟩,⟨-8,-1,4,17⟩,⟨-8,-1,5,13⟩,⟨-8,-1,6,16⟩,⟨-8,-1,7,14⟩,⟨-8,-1,8,15⟩,⟨-7,-1,0,19⟩,⟨-7,-1,1,18⟩,⟨-7,-1,2,17⟩,⟨-7,-1,3,12⟩,⟨-7,-1,4,16⟩,⟨-7,-1,5,12⟩,⟨-7,-1,6,15⟩,⟨-7,-1,7,13⟩,⟨-7,-1,8,14⟩,⟨-6,-1,0,18⟩,⟨-6,-1,1,17⟩,⟨-6,-1,2,16⟩,⟨-6,-1,3,11⟩,⟨-6,-1,4,15⟩,⟨-6,-1,5,11⟩,⟨-6,-1,6,14⟩,⟨-6,-1,7,12⟩,⟨-6,-1,8,13⟩,⟨-5,-1,0,17⟩,⟨-5,-1,1,16⟩,⟨-5,-1,2,15⟩,⟨-5,-1,3,10⟩,⟨-5,-1,4,14⟩,⟨-5,-1,5,10⟩,⟨-5,-1,6,13⟩,⟨-5,-1,7,11⟩,⟨-5,-1,8,12⟩,⟨-4,-1,0,16⟩,⟨-4,-1,1,15⟩,⟨-4,-1,2,14⟩,⟨-4,-1,3,9⟩,⟨-4,-1,4,13⟩,⟨-4,-1,5,9⟩,⟨-4,-1,6,12⟩,⟨-4,-1,7,10⟩,⟨-4,-1,8,11⟩,⟨-3,-1,0,15⟩,⟨-3,-1,1,14⟩,⟨-3,-1,2,13⟩,⟨-3,-1,3,8⟩,⟨-3,-1,4,12⟩,⟨-3,-1,5,8⟩,⟨-3,-1,6,11⟩,⟨-3,-1,7,9⟩,⟨-3,-1,8,10⟩,⟨-2,-1,0,14⟩,⟨-2,-1,1,13⟩,⟨-2,-1,2,12⟩,⟨-2,-1,3,7⟩,⟨-2,-1,4,11⟩,⟨-2,-1,5,7⟩,⟨-2,-1,6,10⟩,⟨-2,-1,7,8⟩,⟨-2,-1,8,9⟩]⟩]

def cfg : GalCert.Cfg 9 := ⟨adj, (0, 0, 6), 9, regsData, 0, 6⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hc : cfg.check = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem hV : cfg.vbound 22 = true := by decide +kernel

theorem hball : ∀ n, ball n = GalCert.ball cfg.adj cfg.x0 n
  | 0 => rfl
  | n + 1 => by rw [ball, GalCert.ball, hball n]; rfl

theorem ha (n : ℕ) (hn : 1 ≤ n) : a n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a, hball, hball]
  exact GalCert.Cfg.card_step hc k

set_option maxHeartbeats 4000000 in
theorem hrec : ∀ k, (([(1, 11), (-1, 10), (-1, 2), (1, 1)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem hgfw : ∀ n < 22 + 2 * cfg.L, ((GalCert.csOfS [1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1] 0).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem hsmall : ∀ n < 11, GalCert.conv a [1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1] n = ([1, 3, 5, 4, 5, 4, 5, 4, 5, 3, 1] : List ℤ).getD n 0 := by
  have e : a = fun n => if n = 0 then 1 else (cfg.A n : ℤ) := by
    funext n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rfl
    · rw [if_neg (by omega)]; exact ha n h
  rw [e]
  decide +kernel

end P312932

open PowerSeries OMA.S_oeis_a312932 in
theorem OMA.solution : type_of% @OMA.S_oeis_a312932.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 11 := ⟨n - 11, by omega⟩
    have h := P312932.hrec k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    rw [show k + 11 - 1 = k + 10 by omega,
      show k + 11 - 9 = k + 2 by omega,
      show k + 11 - 10 = k + 1 by omega,
      P312932.ha (k + 11) (by omega),
      P312932.ha (k + 10) (by omega),
      P312932.ha (k + 2) (by omega),
      P312932.ha (k + 1) (by omega)]
    linarith
  · have hD : (X^10 - X^9 - X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : (X^10 + 3*X^9 + 5*X^8 + 4*X^7 + 5*X^6 + 4*X^5 + 5*X^4 + 4*X^3 + 5*X^2 + 3*X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 3, 5, 4, 5, 4, 5, 4, 5, 3, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from2 P312932.hc P312932.hV a P312932.ha _ _ 0 11 (by decide) (by decide) P312932.hgfw P312932.hsmall
