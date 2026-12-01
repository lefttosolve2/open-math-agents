import OMAStatements.S_oeis_a310516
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
    (Nat.add (Nat.mul (Nat.add (Nat.mul b 6) e) (ncases R.kind)) c))) 2047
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


namespace P310516
open OMA.S_oeis_a310516

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 14) := [
⟨0,0,0,0,0,[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)],0,0,0,0,0,0,0,0,24384930745037869353213959943663231403501976757605368986981597674707907269359433278616724579235253373478059317516928824308285099713660756487452810535438451180511729496583454985734409381038075312125247733156142225537688799909264495208303377000728417852800531158795991599877853299,52181533272939390166727654517237578918790633339165764255744,[⟨0,0,0,0⟩,⟨0,0,1,2⟩,⟨0,0,2,4⟩,⟨0,0,3,3⟩,⟨0,0,4,3⟩,⟨0,0,5,1⟩,⟨0,0,6,4⟩,⟨0,0,7,3⟩,⟨0,0,8,3⟩,⟨0,0,9,4⟩,⟨0,0,10,2⟩,⟨0,0,11,4⟩,⟨0,0,12,2⟩,⟨0,0,13,3⟩]⟩,
⟨1,-2,-1,0,0,[(1,-2,0),(-1,2,0),(-2,-1,5)],-2,-1,5,5,0,0,0,0,3468077870736805853344230795461782192227659877074971669269852298094159203325321732169559366574465219799707651099287336301258923019290641346073437021725744307409079917374217141754039984200935227703362055296756381241004370858260642552166523296951147705591282296977151077207119296842162692013622385258769803030375093369301160285173587864174611281777676113476441294187154999221684179932151031227940859717697862114509155220730090727156983030608146108454280004736763741949837965451446814177851280130048715259354176350176382739201912634062525046608070669299329141,2739222285030399674397113373474636779008134255631746264320921497657091872141894373004848445462334648381302910541240840,[⟨-2,-1,0,9⟩,⟨-2,-1,1,7⟩,⟨-2,-1,2,7⟩,⟨-2,-1,3,6⟩,⟨-2,-1,4,8⟩,⟨-2,-1,5,8⟩,⟨-2,-1,6,6⟩,⟨-2,-1,7,7⟩,⟨-2,-1,8,7⟩,⟨-2,-1,9,6⟩,⟨-2,-1,10,7⟩,⟨-2,-1,11,5⟩,⟨-2,-1,12,8⟩,⟨-2,-1,13,6⟩]⟩,
⟨1,0,-2,0,0,[(1,0,0),(-1,0,0),(0,-1,1)],0,-1,1,2,0,0,0,0,158460307939154100913690724997979865312131833232577685483027218445221338283886345653138561311320743310257393923957741591793856326301811621546350006011057197697015897862203906459720645325908024920221656668182274249872691128259215176321068647291457456316905541085143075863529768507503769370797984512290090878447474111029048604788091833011144747188687138882188628342268783788668040261745195849983170214513363880364562311230259949978906249248135173412621667668815435234558171144306174280537872434127190646706328607843858820964090376859996838338486100834249884101159195575696950013215999724095001779472463406214568021451959652983666354224184514214603423190140731731232464336341350537963993839575411855403655452099319164487187086932310336903322303561232462387087620106984448112925737496253387065077629828164659475415728741962866212177504901571941214679568448574672040138675210675401185070906861037098703133277935280433175702334469400885612607270589233260968138703535702425497405132802728895372159171073693079083233453935300064148711707338097184746752420697218584390112952308631141625658367052595040178135972674204024935,42144123369084697895270987732560846182004207723460749695370327975370330681646383165956434232016889623840686297515548291864415610819464794198021545625594454454651189028598319570774643750790777859888626366483639839440598111084870910906530,[⟨0,-1,0,4⟩,⟨0,-1,1,5⟩,⟨0,-1,2,1⟩,⟨0,-1,3,5⟩,⟨0,-1,4,1⟩,⟨0,-1,5,3⟩,⟨0,-1,6,2⟩,⟨0,-1,7,4⟩,⟨0,-1,8,2⟩,⟨0,-1,9,4⟩,⟨0,-1,10,3⟩,⟨0,-1,11,3⟩,⟨0,-1,12,2⟩,⟨0,-1,13,3⟩,⟨0,-2,0,8⟩,⟨0,-2,1,9⟩,⟨0,-2,2,5⟩,⟨0,-2,3,9⟩,⟨0,-2,4,5⟩,⟨0,-2,5,7⟩,⟨0,-2,6,6⟩,⟨0,-2,7,8⟩,⟨0,-2,8,6⟩,⟨0,-2,9,8⟩,⟨0,-2,10,7⟩,⟨0,-2,11,7⟩,⟨0,-2,12,6⟩,⟨0,-2,13,7⟩]⟩,
⟨1,2,-1,0,0,[(1,2,0),(-1,-2,0),(2,-1,5)],2,-1,5,5,0,0,0,0,3487727037567924531568817122194587400400347824689671901590226260617269184019890125776500261166786106900310107482374834259237713901534080554059052318200385866995380844723614518585483434029956502102453109813188288349189471284584501479583859379337972868423268800531431424614080220686962403752019017360475135231924385405393451823074689681025579127482401925374628646709113570705631144310166033903040713371711460423456509173215579860266691341715998439494084096220437906418410865860089121950221294693428851437463269979637283331463106374208261338703904956760672361,6464170526994445226876265292139595802812334352053747497201532758960635483296348347088313202067563172269808828198574185,[⟨2,-1,0,8⟩,⟨2,-1,1,10⟩,⟨2,-1,2,9⟩,⟨2,-1,3,11⟩,⟨2,-1,4,8⟩,⟨2,-1,5,8⟩,⟨2,-1,6,10⟩,⟨2,-1,7,10⟩,⟨2,-1,8,9⟩,⟨2,-1,9,11⟩,⟨2,-1,10,9⟩,⟨2,-1,11,11⟩,⟨2,-1,12,8⟩,⟨2,-1,13,10⟩]⟩,
⟨1,2,1,0,0,[(-1,2,0),(1,-2,0),(2,1,5)],2,1,5,5,0,0,0,0,3497551620983483870681110285560990004486691798497022017750413241878894141865221552526115138993730219631225833413306291799636966740408191517234147925567151704607196199830824471954507451845528504921518616677274452073872563540648253573265916894517034258516345821944045463100768540210227305843947562190688006069941564291752410320487870094191788277427418882292906546711716559708405230726995225856150285916036817648184223607327594275359540813171224634712092197001382593529550638152775621876391960938236366839339137295757519133354453462339013761625908835506157679,5243249476707730672872598218321631576505434481397085992421814280062777921616413922580737997687551133058560796443531375,[⟨2,1,0,9⟩,⟨2,1,1,10⟩,⟨2,1,2,12⟩,⟨2,1,3,11⟩,⟨2,1,4,11⟩,⟨2,1,5,9⟩,⟨2,1,6,12⟩,⟨2,1,7,11⟩,⟨2,1,8,11⟩,⟨2,1,9,12⟩,⟨2,1,10,10⟩,⟨2,1,11,12⟩,⟨2,1,12,10⟩,⟨2,1,13,11⟩]⟩,
⟨1,0,2,0,0,[(-1,0,0),(1,0,0),(0,1,1)],0,1,1,2,0,0,0,0,159053052238829591561210337036249183486575499078974001128691313794740521453706180740799143394109417450509478925517193784704001797371414381530809929811108843997930827833346044545246563407705796023855149224838701880083225919655135421119147753301903844683301032642106658216175363780311103373715808865017693070241640675671067443856623276824239793362280557054258560330703725941938503827901707883963518326271564045339596583958386857260181729013203662507067691493306619103259528030336064149045604788558725679399281768270207329694941090088253886386897847127522042306233634151185068374955922901510440279215803670015016642990092069478281289584084507242230596123784171646403559426212859979865446626139444343717704011655971774090262825127681282781385741235571923025221213867024621401148559633990575649495206624003464689729734294347582754478692450161116917093810711984108958254798605385510471539737007363519568638267110435669641094232527813356604332643410822632735974902015766862531829320736541188310006651018239483595464147568766719302802173888563812913095196330509405203376055363993253469614603549992841874266942362446827633,55080493687517898004570923251269095156397340699316408436810698008422704207236666894226897934802763708647319336551207843898131058120169198842202655342472997154626893676862895989987429857570361867046516869961951749635412915344552313839744,[⟨0,1,0,4⟩,⟨0,1,1,5⟩,⟨0,1,2,8⟩,⟨0,1,3,6⟩,⟨0,1,4,7⟩,⟨0,1,5,5⟩,⟨0,1,6,8⟩,⟨0,1,7,6⟩,⟨0,1,8,7⟩,⟨0,1,9,7⟩,⟨0,1,10,6⟩,⟨0,1,11,8⟩,⟨0,1,12,6⟩,⟨0,1,13,7⟩,⟨0,2,0,8⟩,⟨0,2,1,9⟩,⟨0,2,2,12⟩,⟨0,2,3,10⟩,⟨0,2,4,11⟩,⟨0,2,5,9⟩,⟨0,2,6,12⟩,⟨0,2,7,10⟩,⟨0,2,8,11⟩,⟨0,2,9,11⟩,⟨0,2,10,10⟩,⟨0,2,11,12⟩,⟨0,2,12,10⟩,⟨0,2,13,11⟩]⟩,
⟨1,-2,1,0,0,[(-1,-2,0),(1,2,0),(-2,1,5)],-2,1,5,5,0,0,0,0,3517200787814602548905696612293795212659379746111722250070787204402103243182023521890094065735158762503059581556029176327349059298480431581011169168601081043999516566710903241536748062771913947804240391481774869449971607874058116776896113152763008551143743896973316922385008688003440048365142773898178074624039719489170584668715584646082333592563818866792120037680343781062407225575876952749213583128178908693221546867319334493011228721802412088980864791402013331446281611302907985782106484434359402133361668584037126362169527281854161004765208314003038324,5185374242887131395030904177156642855824881097464735114643207807820735461308195561990236131917836921622793441098702230,[⟨-2,1,0,8⟩,⟨-2,1,1,7⟩,⟨-2,1,2,11⟩,⟨-2,1,3,7⟩,⟨-2,1,4,11⟩,⟨-2,1,5,9⟩,⟨-2,1,6,10⟩,⟨-2,1,7,8⟩,⟨-2,1,8,10⟩,⟨-2,1,9,8⟩,⟨-2,1,10,9⟩,⟨-2,1,11,9⟩,⟨-2,1,12,10⟩,⟨-2,1,13,9⟩]⟩,
⟨1,-2,-1,0,0,[(-2,0,2),(1,-2,1),(-1,2,-1)],-2,0,2,4,0,0,0,0,3527025371230161888017989775660197816745723719919072366230974185663582435406423219585275726140455354157519452642778388072076487194135721324893466124244354321919574333601350337146356940678663110147916403486656117286893692221947234952342794053929108556036043946060571093679969469159680136227973775110828770889353385359633428236285257572199638720807066403369829108201763055567446322680998746262112341452017417740784157786917343840043002369097159156516962359787519417248393788614340397310880784471908182520341349822719024939466634744349527661494951617337952353,2742916443594203844868371475281512918009335207198559126519727112488625460185245067888755801358099980595050920228278439,[⟨-1,-1,0,6⟩,⟨-1,-1,1,5⟩,⟨-1,-1,2,3⟩,⟨-1,-1,3,4⟩,⟨-1,-1,4,4⟩,⟨-1,-1,5,5⟩,⟨-1,-1,6,3⟩,⟨-1,-1,7,4⟩,⟨-1,-1,8,4⟩,⟨-1,-1,9,3⟩,⟨-1,-1,10,4⟩,⟨-1,-1,11,2⟩,⟨-1,-1,12,5⟩,⟨-1,-1,13,3⟩]⟩,
⟨2,-2,-1,0,-2,[(-2,0,2),(1,-2,2)],-2,0,2,4,1,-2,2,4,22274483584464627082957130684547768835485830064496862437473891823239574891978937455774362063271263856329870704111303621353131154851144622389983908734008399294679549465534392350323746381846512553597148938682399224395387041721909756463402743318401795748416644425340475116834586911150124065720013957463600895213109944130220706810097978230008527252578396527531813068443807953594674238822779513515809081766659444293044371010903416384114907317103520669902284137952940170855189346010821046826480636347317558863092705371028675115767599471807118110439682888804270148748293314677771097493904687894582862374816495309052943323870057764008756922565610621069921550020480801828744233551925648920699381948263635596335763382284239821458496092239923938016441195813812165012441659646418081234200835085805268648247509697734851797528112321308838218738386468576288538261629745602699701141854055772084500569890733724561986803477812346554163957934269086508211665331873310301984310125755976258160027409398841176106614272211483050156654759528720473073794277831079039765830875604002811883276224837618540393119492976609506248265231937595035887145538742518347541102595171969484997272732174780776829169366125986023310411745540462286263402061563122758312946388532965007242187454322339809451024679198533472172885488468116005461659766701078588351255024025298647612204532796359176741734352728761518636770772131801203174923193429415114048661056859590099746039914952558191184360872547840541428326432802617296966295496320303508970895800758894229138086019750117651235471663981153297791813639031024377115701694640536449325639686622087462423002973807409982828677250972738760857726305067976892226386309903390576482044538996187973126321776486499760840980152187431385978190266316719054587756566014420687157302389166286484824986833815784096862579130600754774218700966914824522655737926383040777735289695745373356436681723715384629928499208425714396371068876420191436045089907872866897007369058166045429342287569569180837315500847544791711659384170548892229485172521212516493176949975200073952381427569945009155517547831083423181466952038121175577292249849754228502162260236073523675143080403086149090076304253512078953415637779657771600776722796303090064118503377217945391193357351573251398163261303017639895235230208050962396105681818692545614306649336324175196582896486343613709664858584290985415866300969054054487910810842144517350844252797821980523894820722982676060709733736637350088735464522768887656521325590264422833759279124659492006913910229723178974353771033959346648182962548535662147828470409462037624528781018736615144953237437192667554576966245430752248660135164644727388856942637002104902421516945936306754658901223857693230532400658737348059239540122972503386634556910825497482515621260382503385722120028434090888702024999837191439303316297921599573189877254640811533077630099487632594127375541181364809209006092901287348477582929461879548934846481930738812962418139429034866054232093854180374538885201497411466810646914905237730067410875505548816439477365505360672109038277587809023599684721330676969153470288189206427092613966467252415285331421943196412143170559843322115625307548555237115057546701523238170996834197522680882449822774528246022379877914339546775763267486708928769347881380334924533117170899381547430992675865175437669000823966535843493308502539934717770918205639654167991032644057449259625160246570264281317435658802650667807377687167808204769832897459125837386993033532990658536962394760957173065656886624103846276975566833895721524212252382077969548023463671120652839110773190595832919496587027284143644072862130932330041264880655922231985103422295058056663770918380857799376804183090970290727626127309828881453269885205839054629944186471678325428770451098786405574528318890395411241543677681896009521253245066605801558521063844259672111466977380383637246082092670757999177455354021802362084566674694563341195365474521552494205551767749731465606617304560127303599918815559751816158811761669777793380007924013154058502185385651391179866768657115949728725080311890315543229041474100680201578007342172762232983535904216792239423569439075306293179219205376007143011210874482937054831040940235415442846512459761847317328173716201664823190042315898967404558811203901274163811947499242801997421205164843613130765663346715165739512839545732715367598039082000335954007866895233550743832310724518218281481019771676343249383655349424484795064755725624414774961875273128,50290545410250529313061931915218313667059295181736968338049348234887736456117426039177045655900603057533625517193482896905172824359149842869181531639017991733542292623702513089387150784231708534829905267515518625775565182889604846804222302480620303288901901248714892900209512533804748998342806013072471770122041652259917188763956842747676460801592565135862606705003342458305405618919369516940241573276190595165692803298405599719364963995863566377015486329320782325046497043391720169286719612608829805853316438980492309081865792148480521947343690655081989512628783010403786957749375474233902510522434904181432646827055851904013934602451881358132511826518084266211850540935065260998648326754637180553010625427505365486895887703035315145403325734453550066916997428614669077144030782952420069893408339887107291179514509042008490760503224452455975171472870965737965229959402806779323723960468203335500577376778180360515311542900609424057854384017576,[⟨-2,-3,0,16⟩,⟨-2,-3,1,15⟩,⟨-2,-3,2,12⟩,⟨-2,-3,3,14⟩,⟨-2,-3,4,13⟩,⟨-2,-3,5,15⟩,⟨-2,-3,6,12⟩,⟨-2,-3,7,14⟩,⟨-2,-3,8,13⟩,⟨-2,-3,9,13⟩,⟨-2,-3,10,14⟩,⟨-2,-3,11,12⟩,⟨-2,-3,12,14⟩,⟨-2,-3,13,13⟩,⟨-2,-2,0,12⟩,⟨-2,-2,1,11⟩,⟨-2,-2,2,8⟩,⟨-2,-2,3,10⟩,⟨-2,-2,4,9⟩,⟨-2,-2,5,11⟩,⟨-2,-2,6,8⟩,⟨-2,-2,7,10⟩,⟨-2,-2,8,9⟩,⟨-2,-2,9,9⟩,⟨-2,-2,10,10⟩,⟨-2,-2,11,8⟩,⟨-2,-2,12,10⟩,⟨-2,-2,13,9⟩,⟨-1,-3,0,14⟩,⟨-1,-3,1,13⟩,⟨-1,-3,2,10⟩,⟨-1,-3,3,12⟩,⟨-1,-3,4,11⟩,⟨-1,-3,5,13⟩,⟨-1,-3,6,10⟩,⟨-1,-3,7,12⟩,⟨-1,-3,8,11⟩,⟨-1,-3,9,11⟩,⟨-1,-3,10,12⟩,⟨-1,-3,11,10⟩,⟨-1,-3,12,12⟩,⟨-1,-3,13,11⟩,⟨-1,-2,0,10⟩,⟨-1,-2,1,9⟩,⟨-1,-2,2,6⟩,⟨-1,-2,3,8⟩,⟨-1,-2,4,7⟩,⟨-1,-2,5,9⟩,⟨-1,-2,6,6⟩,⟨-1,-2,7,8⟩,⟨-1,-2,8,7⟩,⟨-1,-2,9,7⟩,⟨-1,-2,10,8⟩,⟨-1,-2,11,6⟩,⟨-1,-2,12,8⟩,⟨-1,-2,13,7⟩]⟩,
⟨1,2,-1,0,0,[(2,0,2),(-1,-2,1),(1,2,-1)],2,0,2,4,0,0,0,0,3546674538061280566242576102393003024918411667533772598551348148194647371758973835131147002785289747872118773456373613442113284903701065740456215425545307170701265945483367593500331701617114315848071333846750803729826626102371385024738658623121178865892088416174234948652164588767687998451808680203615521493025778816306516213520160240521743606669691387899141637049943792570717531050453472503035387164951666065390678349384858958540678260698789782476364890493857679431227894381264045043265334608786638175547952595455516136017303074744783392310785918983032930,6467864689069620831787662838557021768007609862629176593347823976254714862475403358018032874227433069091593111483357282,[⟨1,-1,0,6⟩,⟨1,-1,1,7⟩,⟨1,-1,2,5⟩,⟨1,-1,3,7⟩,⟨1,-1,4,4⟩,⟨1,-1,5,5⟩,⟨1,-1,6,6⟩,⟨1,-1,7,6⟩,⟨1,-1,8,5⟩,⟨1,-1,9,7⟩,⟨1,-1,10,5⟩,⟨1,-1,11,7⟩,⟨1,-1,12,4⟩,⟨1,-1,13,6⟩]⟩,
⟨2,0,-2,2,-1,[(-1,-2,2),(2,0,2)],-1,-2,2,4,2,0,2,4,22300627344540289818708971534223551707282368179713715517310376842143236524242929321902760057134104394766862705023799997978443154578247489221076119837783213208977202866177708586467780058087015914116211656389285337599560555779686607036213240871052544141158132166714655716779085788280494852525740862564301908007565781140545007954333839322353094695636827392907085859363133421950071793189940090382046133065601935568911869405134865929197238200726512645195414301205122988871818665890190233673187286201425249673675341716672345251545866960270372630926894375698766444950700539636439041314068890840535880476182455068291341969173658576298902596840761877274319655072678635504918228571146562757958237506073435139102192252771740096234361105616100374270552293096008616166404247743182442313290514392096671219641356178376483799195863850643556837005201866609174366913250936618690952091256331668141726430239839302077981897818102085180989976766291842121640817934711646138622641562755009559951686378529892588593264192671933932386885946650180102404894711723371070536734920021369891283808550283454241861821438548775394827296787312635465844049214215477681147763753627370950469924696632102566555571009854584077955343592805105988083702830444221435430013246831236806120589189125192416020793152619721532728231427664930476788702652850246171051254696727800155380789779470298783366361799343188938154914991834460551336324367785046627798669123573509394376545325502334657315048651444023697011200663719319981966409985720532491507218172014530135340620654559596041098419530926656099281021330244965713207513363408967810846238735733783173781238501916693697064437429774670675300487627358586169785698396588332112731898245489113548231070572853965166267603732669736358146955040208099567619393395299672942184372812999308663093364519738447120679631696531861379673222936409496521127651730446026530929905870606154423588280771298561578696354046698583165646392707030796727906926525502085022760199275163710952329351329325724069979084166051158636564888673877406586719878726208565571321469303205076616107661207224897757074064074844664511336894067939010574593192332178591855537744000110772994930810615677323996706910731317978320557756475499853902282141251594906245686374030045505486299086928884663849883939383239914840573401883960746588566292792368665356230098175272884853003218104287430005484918212059539267409703029747947266018803632824402785009755472000612571029978308371661057397651405083649632136540554206682796667405678729118410373704497678199594738840465249644084951660833256026223498940804182095790570270632072474472977835906536606274919945749249940069239020984931715791433755859606789399941509338662363124840873578084482161311666653506563581797768107201945277616731630415991490971943660868161891588949035527333109685321471075774609129783834880159157829580001294788940490010181958449738216615120118660552863193196769807284940176915043295266463379217678530202322659383546397322041450663921199705648433233125922549575004969021489676080917767060728335974269969420679849289381838456050481257624106848851855872029723221532521671834555605363569181109334365861682846095650137579110500711270191311027397131323105756279649203898749209178170339265375512529852773590764303034048843583402912173957259949042073782731580220707259248426937918776459182368513388704732143219397055706499901055405789849868083520694677265408005752320111543300851394428422831159689301873192172062789182438739256655320976525432616480192356397149698425320732220236645098425043128739136491300973950545951107201591734279423333115910369838732997446769670517826469680740993424264898943032348798191646360625191220197357577147635583847426228484729996705668867292084051656963242517422796515969752946412727107623339564026843931100466408763947651875787106708152822279618381867147277559787672928267579345381951205554849790958184078979584952085547508793359921315361311581884789724357979344299899589763325567083203923990090330347143679749075192564356589625558104928198305903286767182982095423840394100456697168813060126911453560095627657698586701826776920826222678937258010118392251210010059515973267132200416988035013496398723993905042943703010650322877597782842895369762977892107544785050657199065357862273793950648083554618751556368390863867696033520294465645063743312452059331996012744476552621025196920391972097981456948645136188098150167761617314505821064153843688782650096304139647192309527110610424461009349761688859756033347646620514324578,50303628278463393779630318033092858637785613587418101318949929220717089635527380220154651456883119042740830755904294190837859430625916091359497772224952089274210152120646348012296654937961441156147668952629883073212039647706447357308350299063262822385276579767990135685644347933541364209209176221268141285193055927378446985078871753350357868986286758493578060681935208831857262096696253027131932926899914152004828743283625725206862118735310875276840329152219810835556400230490378412479643216237682825542604763350279254425960710694408071893224841031541062966838814383459764924949603081685827390868951428948562825260458155128902642605422730674637309287123953633859493242926591764508681625568893061847011885219894571841134247862282489324978723018304184652153224918801867346663295500699366278379634115955892944531213944271363667065116007313518290729399475535236365405466346432964398170723315899188591708325022969352747007803178496713728518816045154,[⟨1,-3,0,14⟩,⟨1,-3,1,15⟩,⟨1,-3,2,11⟩,⟨1,-3,3,15⟩,⟨1,-3,4,11⟩,⟨1,-3,5,13⟩,⟨1,-3,6,12⟩,⟨1,-3,7,14⟩,⟨1,-3,8,12⟩,⟨1,-3,9,14⟩,⟨1,-3,10,13⟩,⟨1,-3,11,13⟩,⟨1,-3,12,12⟩,⟨1,-3,13,13⟩,⟨1,-2,0,10⟩,⟨1,-2,1,11⟩,⟨1,-2,2,7⟩,⟨1,-2,3,11⟩,⟨1,-2,4,7⟩,⟨1,-2,5,9⟩,⟨1,-2,6,8⟩,⟨1,-2,7,10⟩,⟨1,-2,8,8⟩,⟨1,-2,9,10⟩,⟨1,-2,10,9⟩,⟨1,-2,11,9⟩,⟨1,-2,12,8⟩,⟨1,-2,13,9⟩,⟨2,-3,0,16⟩,⟨2,-3,1,17⟩,⟨2,-3,2,13⟩,⟨2,-3,3,17⟩,⟨2,-3,4,13⟩,⟨2,-3,5,15⟩,⟨2,-3,6,14⟩,⟨2,-3,7,16⟩,⟨2,-3,8,14⟩,⟨2,-3,9,16⟩,⟨2,-3,10,15⟩,⟨2,-3,11,15⟩,⟨2,-3,12,14⟩,⟨2,-3,13,15⟩,⟨2,-2,0,12⟩,⟨2,-2,1,13⟩,⟨2,-2,2,9⟩,⟨2,-2,3,13⟩,⟨2,-2,4,9⟩,⟨2,-2,5,11⟩,⟨2,-2,6,10⟩,⟨2,-2,7,12⟩,⟨2,-2,8,10⟩,⟨2,-2,9,12⟩,⟨2,-2,10,11⟩,⟨2,-2,11,11⟩,⟨2,-2,12,10⟩,⟨2,-2,13,11⟩]⟩,
⟨0,0,0,0,0,[(1,-2,1),(1,2,1),(-1,2,-1),(-1,-2,-1)],0,0,0,0,0,0,0,0,25146993674712902807511648920283199333040371374553430973466809571345400073863094786564013227139062099490674063028064052539917975063229578195285631312490274384456341816895153517526526375528177530347606031331882609865048633154954801969176357318224948364448206948969784427656923232,52249777215244785217453868828570806196860789964330281097312,[⟨1,0,0,4⟩,⟨1,0,1,6⟩,⟨1,0,2,6⟩,⟨1,0,3,7⟩,⟨1,0,4,5⟩,⟨1,0,5,4⟩,⟨1,0,6,7⟩,⟨1,0,7,6⟩,⟨1,0,8,6⟩,⟨1,0,9,7⟩,⟨1,0,10,5⟩,⟨1,0,11,7⟩,⟨1,0,12,5⟩,⟨1,0,13,6⟩]⟩,
⟨1,2,-1,0,0,[(1,-2,2),(1,2,1),(-1,-2,-1)],1,-2,2,4,0,0,0,0,3576148288307958583579455592492210837177443588955822947031909091971543967137636816792310863169693838451570183762524068371628765940546761028999720931379396306486432602768574772092062883136668907454956080428989453272721063503710974523033417404389465243616249499030244313923728544065307328359332300378614632707603263113537234807801915510267169460705811249822820065747134262336681328162261437093969390209706879676611851267937898985130662968908007660041180824193587815107462497309962590393353365831035511477499375057127164990948390911639666672274768563661903971,6469711772292183288424158329403158458636973610476619076773283888344210569458605066779921534152925338180125200584595555,[⟨3,-1,0,12⟩,⟨3,-1,1,14⟩,⟨3,-1,2,13⟩,⟨3,-1,3,15⟩,⟨3,-1,4,12⟩,⟨3,-1,5,12⟩,⟨3,-1,6,14⟩,⟨3,-1,7,14⟩,⟨3,-1,8,13⟩,⟨3,-1,9,15⟩,⟨3,-1,10,13⟩,⟨3,-1,11,15⟩,⟨3,-1,12,12⟩,⟨3,-1,13,14⟩]⟩,
⟨1,2,1,0,0,[(1,2,2),(1,-2,1),(-1,2,-1)],1,2,2,4,0,0,0,0,3585972871723517922691748755858613441263787562763173063192096073233139771858781897731032099868463242622079151245576974078044128414375760378402810549334434704527377479406670701041242886317037114585031995123579963184713046037971986948068348623155998171478609282533087859345500419160792689138600443643901757151396737017082328638392726194885861569666177633221487407157974053115711590001172072269494044865935690672976392878247508111778872394295745077972143064437281207892565590928468093052916770568568448038012850038867945448295203743708947007839631605061853284,5248790721994000541420308967463324343830877599890703044568830824415262283021352196568288503703597967523597205936609380,[⟨3,1,0,12⟩,⟨3,1,1,14⟩,⟨3,1,2,14⟩,⟨3,1,3,15⟩,⟨3,1,4,13⟩,⟨3,1,5,12⟩,⟨3,1,6,15⟩,⟨3,1,7,14⟩,⟨3,1,8,14⟩,⟨3,1,9,15⟩,⟨3,1,10,13⟩,⟨3,1,11,15⟩,⟨3,1,12,13⟩,⟨3,1,13,14⟩]⟩,
⟨2,2,-1,2,1,[(1,-2,2),(1,2,2)],1,-2,2,4,1,2,2,4,22352914864691615290212653233575117450875444410147421676983346879950559788770913054159556044859785471640846706848792751229067154032455285497328376275073134556903414517716776028580317836173075517928399217483642802891147524004665721207874762568509697593070804950689156938261539854350892853517740041016471660938552456204576400578884542142724070714440746597148510242175991686750115567502162304000757075155757557756307322465251277404342570567162542895609900505537447073919469122320105984880923594523817100083007144440987670902224491581586326005209260737516998444486876472848835367184835383717378464587220600420191093572591615582410898570411291163970986170340116462641610904004580749877949678662269261330599840718317267057882994329197070870643893003524943571316743822563320204219279111365822410527213879076429572429761527533025502078906688143237794233660912369678052940291565348510805427202861514967304687945643068782908403842288288763198083520894733306979920133028919468105720417157193025564679762161357177244571997836558618266689436646323704554354448270489928180211017076158110700848335143738786566859199780712587464086898133572308537374914618230125055625251999899983825135539046058693348327405832430280692076307126933276743861465746138591630293265180696618271467743616145548638975460813846216060278454970753428473591578477941018315591733212836300257651218291042183867426849492599633925583821460390007941396764697592421958427512904785996432144658440218786352464717486927756106153374693486937188848420449988925231213194482076842348795794969241176401650140248026104671446538020439863332993541934273763642448136487846318465113265699448875261832149132121911469045405866541238865116382517873619529854500226213186814964694697584989757171014930559450065919013565182311770945732089471609969211314103405871499969908957337656800458029693528601085607740512684072673887713504159550385608511288860664424739896242006771750169128348184386174668817069827603787201245486987249714538948177859443699356882615594593410296845467661121324570220870248430320634901322374811353017385348851858515060862335524235764591731510220479673329237926079996468242738046036850575372556450956235819947548327514117301256128222909540193988145294839528255710740374002765807321445836680268832269873237538900673485916392813569919110641740320225369702689897932575104458737864357266930142598805105127382224043707877790301189465430028341488756449793205715214848614780116464181522127721193549861155553813441927675172707207911055836196051627202637517558843578904650852892785361865804570309626326908884882241989139527893857384951239111005414116900458862601124303804183490395051701676424815465900859505869084333311811464529379080598704996732764410056260752334312766957729140541231435227562237975109884585025571726762730853865748747624920348649399154171062276213214282092115862970716948194868879588374618325494410919372055143225416140501231556025358956818463755199094282600562636487406100384660250710825583985886788896978568387037769737715991975829738949633292424110495772590689568746495951915250270265571572923833935063016714909809193562600472239030112114515323897419879794633307120167191230868489071248779670726806200284376265985456232574801030779932868626008492364222273110114253234433543372865425421182416687321831119256410575523648677113238675727774686854504415376457964355419911676333103292116771906465047863690185783472239201635907542340281051349137528760324636224538182437798864407556888765252730488206303238719001156544553368645492733943381476410123152090532251334117767161526440208132569134812282947828746326674465157333182745683782002861384105443239225732917826026154776827302913570413688983699380470628244623164034642887208256134608776654152823619792452061060126234911382189022826603886600131314748712103851888551375908256155551113496330825685444159209388807542485579497708786742306173358800118526377421236334844024880421805412832136525412371243508685059062574064289293604131168369832602541708530713315049566991261808064268574621899864264485422856892192594050286098067928839107711962805238800994223702084948690879952721114270375921849394887961249965022642157193298335430429694475676008184181897792903148479639935784402604003505058924250920083573990857405879213690533654799110196947904781405129813517808602462247694325750065972562215742315129143743952650545999197319435110462903095894572602379788595887467731274230112053785448277705471123241141800288549287500283441517211899488974676194593300587,77542159897646952946874617910621147584643085119133981582504033543340258708956959915285310162917427131244135961572513592945524940657720648306981383729399300092263185913154543700978931992444438043377345502041340345556549269760095657903576766665022273796674923605486654719069441819586884746631775974301529439822445433556390046817918534366093157358658664215233226528675616738473985774476215999870158725521575769278843518269910088818288013426855098099874065248480407948409002070966651595222046387253711211735079032479082566317000844240193705621733829086389089635527032240619359910497772478713765282537600402804134408519861256680373422023944542778984761530738173064621009455544990676609886227834574698589074234275183122962245963197912453165194910126874507049681529061105746611690534286558562235007512829687035855122156398713165056650472589808507615063405404470335022099040166536214076028349246711705487856855968944691643155390336175678213693195884651,[⟨2,0,0,8⟩,⟨2,0,1,10⟩,⟨2,0,2,9⟩,⟨2,0,3,11⟩,⟨2,0,4,8⟩,⟨2,0,5,8⟩,⟨2,0,6,10⟩,⟨2,0,7,10⟩,⟨2,0,8,9⟩,⟨2,0,9,11⟩,⟨2,0,10,9⟩,⟨2,0,11,11⟩,⟨2,0,12,8⟩,⟨2,0,13,10⟩,⟨3,0,0,12⟩,⟨3,0,1,14⟩,⟨3,0,2,13⟩,⟨3,0,3,15⟩,⟨3,0,4,12⟩,⟨3,0,5,12⟩,⟨3,0,6,14⟩,⟨3,0,7,14⟩,⟨3,0,8,13⟩,⟨3,0,9,15⟩,⟨3,0,10,13⟩,⟨3,0,11,15⟩,⟨3,0,12,12⟩,⟨3,0,13,14⟩,⟨4,0,0,16⟩,⟨4,0,1,18⟩,⟨4,0,2,17⟩,⟨4,0,3,19⟩,⟨4,0,4,16⟩,⟨4,0,5,16⟩,⟨4,0,6,18⟩,⟨4,0,7,18⟩,⟨4,0,8,17⟩,⟨4,0,9,19⟩,⟨4,0,10,17⟩,⟨4,0,11,19⟩,⟨4,0,12,16⟩,⟨4,0,13,18⟩,⟨5,0,0,20⟩,⟨5,0,1,22⟩,⟨5,0,2,21⟩,⟨5,0,3,23⟩,⟨5,0,4,20⟩,⟨5,0,5,20⟩,⟨5,0,6,22⟩,⟨5,0,7,22⟩,⟨5,0,8,21⟩,⟨5,0,9,23⟩,⟨5,0,10,21⟩,⟨5,0,11,23⟩,⟨5,0,12,20⟩,⟨5,0,13,22⟩]⟩,
⟨1,2,1,0,0,[(2,0,2),(-1,2,1),(1,-2,-1)],2,0,2,4,0,0,0,0,3605622038554636600916335082591418649436475510377873295512470035761611346448670910718035801220742843534512200813362638648414445495169881923462887823583903895377729034325753099355246594107290256463200780767709203910305743672075929037913173163341178790380485026729547380907015808162776471838686160448959407162170431412163312157436935012232858863076975647382473769316066398952387889748418338282777100417966050652571660042115131306116983961658732686154314665038832951947963740276476856496622629939699090547746356007143387485298945469833562877219125841589403749,5190915495267498487961306152173711740549646282199076303597062500634518751105423596335587293727408850170882419088121995,[⟨1,1,0,6⟩,⟨1,1,1,7⟩,⟨1,1,2,10⟩,⟨1,1,3,8⟩,⟨1,1,4,9⟩,⟨1,1,5,7⟩,⟨1,1,6,10⟩,⟨1,1,7,8⟩,⟨1,1,8,9⟩,⟨1,1,9,9⟩,⟨1,1,10,8⟩,⟨1,1,11,10⟩,⟨1,1,12,8⟩,⟨1,1,13,9⟩]⟩,
⟨2,2,1,0,2,[(2,0,2),(-1,2,2)],2,0,2,4,-1,2,2,4,22379058624767278025964494083250900322671982525364274756819831898854221421034904920287954038722626010077838707761289127854379153759556089714352753149107654951870163068107657295448777276983332541729303427186679501336231830799390011825219450797262265935014637581636367631238615349432727970727527879397713559618527779967390148749690705709935311455474013995687877607076719487104218748353622225973454539690316853721153988024004708717750851352939683004084999320465608620527873196491847125219719609812095009757772157429074731631367839098437306313840669693316874256798634468279931148003074112723961083016078764558206475503929160846678701274544598303131496182638897745114733856663089908962912160517770254584652317409256785668638081032235814415156575396213526664335684976488921356293541087967861626006709405332089141193142681695141634583291070705397496220971394782778017764932791091181699099540939502568705920074876675726036368824918111643565797325552908597289254809349116265021260175415176522733192070390710571316985980065953378791694749717669192931847786941428646010650146048089530453321501372351585367026057392930647928062256838023673610667612673523130231092143407836082628718606007743076429004414913926757901616488888440351077862858079263656755732474442281404002682101234065562457322084585795064028847271866062659737554038638827831747988972007047436359917663588732691821596062429080044669446431625546864843355960795619325777495428116998297149358162919471385169591277037088189715853115017163093910981430376141796436038965957187219454251702164512396080999701821576331088467896627086655618043617390858447473022315333064826849174732737304321875937846790948221077402781969391972475222291595849872851116500870054011670206803232577140970230178400952271670808290452884946363618331958127315378644733326636712626444142911039306157466908266878573753885735807582464771568553965211744886219565678385787984856748026714774475966558026529835694378794088873072438734487912886149191900673365386080510611827492324183968298217309094748204231070000672217911982752623860150977521758333469631439509688724136436527614411432020347758177072062194488066499241374933731475293040250582293611493586988610572097978358503955534871651000305091351483914942848964327694429364818814938047406596575934195081014508690865964428532437226088731135939879921548660289469332423851734002535359857838858395299066347222440822327061695531059610024540301284914944797448959102414239571783131678018180247415404966334638949072830830292747882314982158029995821539643288923795879456279756403590997750815431191135095007145819005193065453288659893472363506876833742431049102654311670071608161272688906645294276553900190686553313005196393252745857059706844170855053228837391511424280716297579746724558233020698391809499112623237111159766492131310224460474347181747210164197224848008755266935812990572458308989546580188084159951089825212854557101542353960344279843737235212716690616471150640910994368974709725456409379419943005279822314328761335216332755975626025363094326205009708882166102174986040015293998689868985098367979870987581183746584356228455833951987798419272725366752061191034598389442772814302456654266426917896415004977297756479539948712073387438489070684551947202341760896244402684905767835090079504350819994148800956234423431374467502747478632065955452607848687449865673788146469425902897226119304022716759966511489188794332617154355934215581138990341663859306154549377617430196439208690714393147083344901676741570386323744257983470993141162438137998837229607134256185948742163928354922553899303020877572504011369702102300039119584632054915228654275538502699362533544979096316013404368848026264661065357383650708499917383496107375323336763962284096680171812513787730722518788202702954033206744872562853930535901255253681473200431058608081204807466375024166101821530079179011661939929794089903412140866586873455563443142573511778898008581055268757262054562486810201309037353511878605472535348654209630183334254499078454252902390447898662427719675607081837678390778371651205469457002866524717515635802337291908386219813414955244904227189578454811832946296193146079635682168256959460108580196074257474166238015070381328067449580679009505836347243540871762763741020212104974096669247347292121288039400877191632642837827586449250996733367747321757685166741063993341879800244868588377321150831458026308832588878190440175579853829902551642701772692460178212772574918793566039285514689291280133941021737509,63949059824480902116280461383679866828519454625698983922779073285271790292022171036965657862846977063835288022649282290430896133081075492410772330538658927380877293518722014326444188756511821726045506514616171870721640495287131846810679129129609707126408672050166893804810985623725381545795876006766712604165091274045268153459271871962769117206658737110636655027634631911321594248581830430969293169031487380495932984388471056843847831399142763113187293112334308797417810081467355873609303108102045026664575447199557935017216853353345222458882630504354618291223849217664185167245249679343462963446554500925963883176017639440410797748277361478243744889533620543532204936389278452828840002357126977761824743620855182660409325002135044087529362596616663160577116612473851909228818047513752907412362386512920642255664461207590005707136780752731946429669386926269325934349104168419944465770607146320807847283918088260164425625173927144362467494453391,[⟨1,2,0,10⟩,⟨1,2,1,11⟩,⟨1,2,2,14⟩,⟨1,2,3,12⟩,⟨1,2,4,13⟩,⟨1,2,5,11⟩,⟨1,2,6,14⟩,⟨1,2,7,12⟩,⟨1,2,8,13⟩,⟨1,2,9,13⟩,⟨1,2,10,12⟩,⟨1,2,11,14⟩,⟨1,2,12,12⟩,⟨1,2,13,13⟩,⟨1,3,0,14⟩,⟨1,3,1,15⟩,⟨1,3,2,18⟩,⟨1,3,3,16⟩,⟨1,3,4,17⟩,⟨1,3,5,15⟩,⟨1,3,6,18⟩,⟨1,3,7,16⟩,⟨1,3,8,17⟩,⟨1,3,9,17⟩,⟨1,3,10,16⟩,⟨1,3,11,18⟩,⟨1,3,12,16⟩,⟨1,3,13,17⟩,⟨2,2,0,12⟩,⟨2,2,1,13⟩,⟨2,2,2,16⟩,⟨2,2,3,14⟩,⟨2,2,4,15⟩,⟨2,2,5,13⟩,⟨2,2,6,16⟩,⟨2,2,7,14⟩,⟨2,2,8,15⟩,⟨2,2,9,15⟩,⟨2,2,10,14⟩,⟨2,2,11,16⟩,⟨2,2,12,14⟩,⟨2,2,13,15⟩,⟨2,3,0,16⟩,⟨2,3,1,17⟩,⟨2,3,2,20⟩,⟨2,3,3,18⟩,⟨2,3,4,19⟩,⟨2,3,5,17⟩,⟨2,3,6,20⟩,⟨2,3,7,18⟩,⟨2,3,8,19⟩,⟨2,3,9,19⟩,⟨2,3,10,18⟩,⟨2,3,11,20⟩,⟨2,3,12,18⟩,⟨2,3,13,19⟩]⟩,
⟨1,-2,1,0,0,[(-2,0,2),(1,2,1),(-1,-2,-1)],-2,0,2,4,0,0,0,0,3625271205385755279140921409324223857609163457992573527832843998279511329493687683161559937397612224884570310728056116826911174865034804082161433025235788349186245119371271690166521560369250365293628883309930131310502850255057098372283786430508318833007354627447964163159603186500848573854123718258188482946902735985258967673143614027557008507489216729272120633030497792161141897238751618792109935387155658565168412993281496334565403518736496887835571984953514597721082393058129256510153286659758718852657151547564768013864893421744446186534887049079763046,5192146876070861289034552945814520193093702714127472751084454367927331075817658794919595263132251315081275808712824915,[⟨-1,1,0,6⟩,⟨-1,1,1,5⟩,⟨-1,1,2,9⟩,⟨-1,1,3,5⟩,⟨-1,1,4,9⟩,⟨-1,1,5,7⟩,⟨-1,1,6,8⟩,⟨-1,1,7,6⟩,⟨-1,1,8,8⟩,⟨-1,1,9,6⟩,⟨-1,1,10,7⟩,⟨-1,1,11,7⟩,⟨-1,1,12,8⟩,⟨-1,1,13,7⟩]⟩,
⟨2,0,2,-2,1,[(1,2,2),(-2,0,2)],1,2,2,4,-2,0,2,4,22405202384842940761716334932926683194468520640581127836656316917757883053298896786416352032585466548514830708673785504479691153486658956545444964252882468866167816468750973531775636161000276949993925096915483885960515102976691746666050105821224056835376342196337624882905489566707031813236418984527155674442917288467857117128112964864233432779828905272873175769655079930266144555796688379931765000077419921244478515715261185279808405613984077039075659184488792227222775694203467917867257311822584019032671618338139262454067245431759185871600085099134391119758124977511311207375558304791430574878147648715339356285232981581717355234745553655146979532842274057913164360002705331633162630871571683364978260308123082047541446903367448302225355753452502328424623563079676739894825432594643839978690812437606811226081059542486741938123061926008515241250752996089208559463462931817263358041530239362917054146423009184972277423749616889318569390237671391375075636032814741981643393611276328591880866826207479759202066018739277593079393500154132662836142438129730459920019959093128505479661648878268618112430403321031687235879766335861873319980801577012887571009872097603832195740984746792073295827970388082846704114553435235428148796656670076849661300337411791449346718393194729409184643379632413997162614404281981637736637706849206089296957417490011970538938667854130421590539887860153100923450307334745543112837982231764108858161867670765768125874633023301350686793905065360435084314458410190521115748333969553155949489797623778834798650999250805991680200545615097788516721670247853083678693897341106399399065735638892489883409930611714510296968679353716719714831816205325995619874247310913332690419326780076158421967648944780691702373992979807881463630509298200557286818040901830676596404699580164627036797835273688085432753101357177546815104278802966454732859010017501865075363627824594304466574127237203885080240133683901645507414626396515302905582342889535752783157757411876122247605326389831727150906976083630151614816496542835918834728899575474074045434379294069866238456771361419739803401852233756797568862110042424621327234787798049956505589100704452420688437329057146565895867927476701890735006235665870429495815126260596547317103190508608615430766931933989152018288068149989503945193844776563592122604810058557733996063576604023873616931176705251022778647480937917172081756666420338433902316261376175861237142357845452194555298376072264234273442074749846525799696186473104560311078016859903520679997029534103923009264715525154735337885117594335001158595277463268350393838216059427080904403323598741302530426031531615776568318504108857670509511433449793341932524799733875391818096439283073285021361897876803139207819478188412318935463329894973537675512573690894594879784925674403496708350017034241275428611322701687944083263794473816212901787628257365242935220825056460715709753342356270450792516538637164278108597617428552033190898974249276110263326204228860973615524768282340348270932090455279763640707578319581289829282587747882122444420705818268868017359912142508260194767366358475074357222322275279428601971060257465515013463331057840447661869231973975086179472606834328643461649477397216995607826432937668432258821376665874094453961983619024548373648126895263307619931569752408075917181616290395534811102728764122086613812134236054430266273158496462714663075827187094582795978370895043630707712259073246647490425103440011677036589999707041738104623312567066634077227201313327684145744562881688434517743949992277027228820184140453301973105519043427466878057579986667862194554550660580035780437129327874305128012286116291048942997332728490866181550468787602396895932822237015408784726215852334294213360662889155972716210007730381624309989798745012856482250129515452385845618433591140630122289477025846860404240425470911346614259473794961210798708865659542846107762768554974348057045308159339164934998607339633913888826356759477864709772053976836066747082651040552750195583185449635363652523669549617378924101581227244146215508280172811059365025080368708196321908491184415322771999255834662443842276450830307917269151543007233510357893187653006404822594358138872343566033352226496728946538907317762852032710602639993365954176706586108078170304882604521171249814712966129995479189648224232704830566227054225539308946357132608344750630345890855471909106938068691276855811763892121811091861518006356941984064804118413323610838739331184144581234801,63962142692693766341735482301782217194458965753728785806254072340937943914195856590854439308480886509039534905765558700249036673925579901649702853892148388028631845133807673957246950965325123388456350341869305780508324870221078426954469129992390403839426046272262296228835139049233634013777010203581203016840331868759466510143600628644902920552208073772798628927917478542538286066983474747921710323238549740771701886023067074108574662333373933075113926030421190938831945217454570425431724797271988319245645734214045238304340238665834492621367906017128208594985505628318102587181016368310205940251270065502497456381134327563218666149737578658904561099121075564196631484407992090790198640169056738285664472613110098591316332541694775915876276482745618834331315819427428718259490390377481215392046552442144306231036773256352914248280934272017868025578735091363233578530314952197121998046870384621859999098184656693439264699157378740079602050570310,[⟨-2,2,0,12⟩,⟨-2,2,1,11⟩,⟨-2,2,2,15⟩,⟨-2,2,3,11⟩,⟨-2,2,4,15⟩,⟨-2,2,5,13⟩,⟨-2,2,6,14⟩,⟨-2,2,7,12⟩,⟨-2,2,8,14⟩,⟨-2,2,9,12⟩,⟨-2,2,10,13⟩,⟨-2,2,11,13⟩,⟨-2,2,12,14⟩,⟨-2,2,13,13⟩,⟨-2,3,0,16⟩,⟨-2,3,1,15⟩,⟨-2,3,2,19⟩,⟨-2,3,3,15⟩,⟨-2,3,4,19⟩,⟨-2,3,5,17⟩,⟨-2,3,6,18⟩,⟨-2,3,7,16⟩,⟨-2,3,8,18⟩,⟨-2,3,9,16⟩,⟨-2,3,10,17⟩,⟨-2,3,11,17⟩,⟨-2,3,12,18⟩,⟨-2,3,13,17⟩,⟨-1,2,0,10⟩,⟨-1,2,1,9⟩,⟨-1,2,2,13⟩,⟨-1,2,3,9⟩,⟨-1,2,4,13⟩,⟨-1,2,5,11⟩,⟨-1,2,6,12⟩,⟨-1,2,7,10⟩,⟨-1,2,8,12⟩,⟨-1,2,9,10⟩,⟨-1,2,10,11⟩,⟨-1,2,11,11⟩,⟨-1,2,12,12⟩,⟨-1,2,13,11⟩,⟨-1,3,0,14⟩,⟨-1,3,1,13⟩,⟨-1,3,2,17⟩,⟨-1,3,3,13⟩,⟨-1,3,4,17⟩,⟨-1,3,5,15⟩,⟨-1,3,6,16⟩,⟨-1,3,7,14⟩,⟨-1,3,8,16⟩,⟨-1,3,9,14⟩,⟨-1,3,10,15⟩,⟨-1,3,11,15⟩,⟨-1,3,12,16⟩,⟨-1,3,13,15⟩]⟩,
⟨0,0,0,0,0,[(-1,2,1),(-1,-2,1),(1,-2,-1),(1,2,-1)],0,0,0,0,0,0,0,0,25701221259931108956091786357825067832006914855916429380238338149082444925599831787173950781944150716928584249332064052178831365085017876031029212649870420405410414528386898635097652669026856344418357056622659632753318934863090030606988551365984589101566940258758054629194481078,51708825227640131032105710047170929563361641334654795307079,[⟨-1,0,0,4⟩,⟨-1,0,1,2⟩,⟨-1,0,2,5⟩,⟨-1,0,3,1⟩,⟨-1,0,4,5⟩,⟨-1,0,5,4⟩,⟨-1,0,6,4⟩,⟨-1,0,7,2⟩,⟨-1,0,8,4⟩,⟨-1,0,9,2⟩,⟨-1,0,10,3⟩,⟨-1,0,11,3⟩,⟨-1,0,12,4⟩,⟨-1,0,13,3⟩]⟩,
⟨1,-2,1,0,0,[(-1,2,2),(-1,-2,1),(1,2,-1)],-1,2,2,4,0,0,0,0,3654744955632433296477800899423431669868195379414623876313404942072210901561297179054235455998492232543073312384007266314057038129868221779546555899706167202918002134016548506192407161813089199929343746007112342632766673835186147623212271729539239190326193913399485046158706415988253955769322135825459655893767336106915640131567276571511297518944628488326757709137536659449793470979862267891272409224894861553688060718988865951880926621316386536619072610507139314557566547368124967222261398366061716686108911669595729874866526756979946087602229521335301558,5193993953517852492348534251539502020193025025295843326770718745984010701986846858012009226106808020657280327930452950,[⟨-3,1,0,12⟩,⟨-3,1,1,10⟩,⟨-3,1,2,13⟩,⟨-3,1,3,9⟩,⟨-3,1,4,13⟩,⟨-3,1,5,12⟩,⟨-3,1,6,12⟩,⟨-3,1,7,10⟩,⟨-3,1,8,12⟩,⟨-3,1,9,10⟩,⟨-3,1,10,11⟩,⟨-3,1,11,11⟩,⟨-3,1,12,12⟩,⟨-3,1,13,11⟩]⟩,
⟨1,-2,-1,0,0,[(-1,-2,2),(-1,2,1),(1,-2,-1)],-1,-2,2,4,0,0,0,0,3664569539047992635590094062789834273954539353221973992473591923333800875657604990830777585177059764091517269672228072927335340095788658481431519500752766824243019983399760222683066556252967116802784767989749126114690438991948455099404283981448596271063471663045943331647382252627960880399893877241420369850200305153334166009273798980897313604275198631004016395377045216638247327703365493411398374228544563123917623270579728506182049465480565414603261548447788064592794409890632404597004723847384779191323518638845951534423746988025337755757658021158565302,3973072907770248636869682128990359085732654972533589253185688032095084857061109179048783181651569055792010387728226375,[⟨-3,-1,0,12⟩,⟨-3,-1,1,10⟩,⟨-3,-1,2,11⟩,⟨-3,-1,3,9⟩,⟨-3,-1,4,12⟩,⟨-3,-1,5,12⟩,⟨-3,-1,6,10⟩,⟨-3,-1,7,10⟩,⟨-3,-1,8,11⟩,⟨-3,-1,9,9⟩,⟨-3,-1,10,11⟩,⟨-3,-1,11,9⟩,⟨-3,-1,12,12⟩,⟨-3,-1,13,10⟩]⟩,
⟨2,-2,1,-2,-1,[(-1,2,2),(-1,-2,2)],-1,2,2,4,-1,-2,2,4,22457489904994266233220016632278248938061596871014833996329286955565206317826880518673148020311147625388814710498778257730315152940866752821697220690172390214094028120290040973887350749034743424842286016413454666963701425789161905487332260878655960852325726122129849998598124684497870051824988116542180865524061330127944352023375875411061792035304367821560868791047357416640902390902721280082724039854809852983130875437012442035620578440705833043303075022263906477770365582546309210689911057042863533173523375214748548052055820897706096983498772074007470258061889334384854847325281615388702967447410815131565414077732865954343082603681638060430243629175653094068816990457521384574706827529780792854393253878337765546251467478635840018201578543228839388163936899089109028065936698191406221731783285292107956797128012063637909067490703558653630370863042258499884359323056783630764760690200977883518138504957035203171749832281116869143850494223197630950284261182065383963853012049076278519463820893328957771299786825920844712020602197410227881956850948276306332209498099489515408174672070266072907324986294585746972171601895237444432078370442924842730894314192465106806787574360281742707630630434089378813322913018181564501741186413991561943684945317800910390665504933165989346816585279337113309039602752573291934731649583183294991773108025266666135232403495752072197739717521589394416068915314019062047271071949648511549968549350178805004589689261014473204278995276727675773602691752147645523844552370723152325869094417576359582074084226878947879438104428993097276861121995412035234573428037907022792478180298226142146292944159548950344542981379343325425759109493746526017104280186867678356451997107099927042238748656763418117611469257242363779745414312177450755505420809966510124073234268799099028613450811565980526791180392104662541905996460570952872319918881884054579446477300491803946203386751202348676571130173654731289581818844986237041619910314327957227344881298490105996041632504640554153231366586741680739786981164549189246295535141160853468863321155142392216904864714705690287223217096630389010169725637260522038110729991992462122997589289538774957697470170152874237245661839048857986045920098604861604868438090201139153338137127885280273358480752680166544537282451198164237663268308937639715050339282043180402829919646719029955975599286375055784949643195814498562035057123099662804810697962007768499895846638109764414803951404808004371988574553841784795120424159852099216338315852043817928284012316831090170398765048098297030450049735531029739242280276663521782928299415038688435577015990113802612705684537402118109535760835926899771909063236525756226403937086888288789604648254492568602192201820064160008884589900529934236717366949316936526852013830131203820449984643382718161302007685402551772330059480049343599402760450104606656126482871538028866236542041968967136898001749173630051057816097434598122898021432375918098155499626528477541551446527358555714263130775492486009836119198948204052332665708695893552855616058992631597876613253286740581903450166544887532018987699791581619369060063340292002252524069686586808401345704514222470871017933432545558138916338657022325360494931712074779270524560933132786645277000636951857104112859191807383134073761364241946549798114224795691604281050646475249587144791749189390295786508225621960332394347363429075927580187143315314468975208468450730038117276048544902126315320636280637193542861270356399705507287296362054475731058407903244851763936761978398028298549021395882331308423804728240986712766092196001445577306310939588504742391017096516833450108134086024221374042020567352890807039989861267431899813046331209753071383193298269224089632814078011114561544047161494523006329111003772344234957973869856135857671419363359800531946724810705827427873360322226118538198587931503168750837710643104787001953944824828385533225957275819867541726593058241172834255416736156034719592624896884017028830886100376705328990006218304171268475579585575530835421729108012953469547459096407659448487872816020035193655416344737231729798697739210589255670600663105801214268598236914022958446171473129581362367995425692131329592275875812908181430470733481818068511233637928857462970436395980426085751782151736467970486219097403613014974631674045249731093721096501135796967270838286965965362192420838853154914271871424468622023924710518193885887776721546980830774629968185951952536785128540487991298750206142883673526,51010103161958068292868470091377765288635888967497297597910608581806227515575854700436709586735008478609001821760907361362713386114622571311953130932064638142131452062415842408113283230682881109746907077738960032404767256379572570316761958852102216477951462673340728681632019181471110314789876497528686679704938754212211062789389142579953846592989475262438825783921385947194669500112307313210022579846972482672771281213939339539007977505080056312695318747839003923203493365338431275127171999497884997228730200600712777278172209641564818877620399959501947112880961690242257919168271547194929714108691146869262482587226676489796663360698201198576466444948342977080539683951222180777363028836572276656482932590414425400342651132122330432336814397360314705488350869318698061659937427158180341288944751940003138275626901944025268594995317096960543674176493567355125037918840114099135895156808816824160238441366220964530257158749512721997967524207574,[⟨-5,0,0,20⟩,⟨-5,0,1,18⟩,⟨-5,0,2,19⟩,⟨-5,0,3,17⟩,⟨-5,0,4,20⟩,⟨-5,0,5,20⟩,⟨-5,0,6,18⟩,⟨-5,0,7,18⟩,⟨-5,0,8,19⟩,⟨-5,0,9,17⟩,⟨-5,0,10,19⟩,⟨-5,0,11,17⟩,⟨-5,0,12,20⟩,⟨-5,0,13,18⟩,⟨-4,0,0,16⟩,⟨-4,0,1,14⟩,⟨-4,0,2,15⟩,⟨-4,0,3,13⟩,⟨-4,0,4,16⟩,⟨-4,0,5,16⟩,⟨-4,0,6,14⟩,⟨-4,0,7,14⟩,⟨-4,0,8,15⟩,⟨-4,0,9,13⟩,⟨-4,0,10,15⟩,⟨-4,0,11,13⟩,⟨-4,0,12,16⟩,⟨-4,0,13,14⟩,⟨-3,0,0,12⟩,⟨-3,0,1,10⟩,⟨-3,0,2,11⟩,⟨-3,0,3,9⟩,⟨-3,0,4,12⟩,⟨-3,0,5,12⟩,⟨-3,0,6,10⟩,⟨-3,0,7,10⟩,⟨-3,0,8,11⟩,⟨-3,0,9,9⟩,⟨-3,0,10,11⟩,⟨-3,0,11,9⟩,⟨-3,0,12,12⟩,⟨-3,0,13,10⟩,⟨-2,0,0,8⟩,⟨-2,0,1,6⟩,⟨-2,0,2,7⟩,⟨-2,0,3,5⟩,⟨-2,0,4,8⟩,⟨-2,0,5,8⟩,⟨-2,0,6,6⟩,⟨-2,0,7,6⟩,⟨-2,0,8,7⟩,⟨-2,0,9,5⟩,⟨-2,0,10,7⟩,⟨-2,0,11,5⟩,⟨-2,0,12,8⟩,⟨-2,0,13,6⟩]⟩]

def cfg : GalCert.Cfg 14 := ⟨adj, (0, 0, 0), 8, regsData, 0, 0⟩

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

set_option maxHeartbeats 4000000 in
theorem hrec : ∀ k, (([(1, 12), (-1, 10), (-1, 4), (1, 2)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem hgfw : ∀ n < 23 + 2 * cfg.L, (((GalCert.csOf [1, 0, -1, 0, 0, 0, 0, 0, -1, 0, 1]).map fun p => (p.1, p.2 + 1)).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem hsmall : ∀ n < 12, GalCert.conv a [1, 0, -1, 0, 0, 0, 0, 0, -1, 0, 1] n = ([1, 4, 9, 12, 12, 8, 10, 14, 9, 4, 3, -2] : List ℤ).getD n 0 := by
  have e : a = fun n => if n = 0 then 1 else (cfg.A n : ℤ) := by
    funext n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rfl
    · rw [if_neg (by omega)]; exact ha n h
  rw [e]
  decide +kernel

end P310516

open PowerSeries OMA.S_oeis_a310516 in
theorem OMA.solution : type_of% @OMA.S_oeis_a310516.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 12 := ⟨n - 12, by omega⟩
    have h := P310516.hrec k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    rw [show k + 12 - 2 = k + 10 by omega,
      show k + 12 - 8 = k + 4 by omega,
      show k + 12 - 10 = k + 2 by omega,
      P310516.ha (k + 12) (by omega),
      P310516.ha (k + 10) (by omega),
      P310516.ha (k + 4) (by omega),
      P310516.ha (k + 2) (by omega)]
    linarith
  · have hD : (X^10 - X^8 - X^2 + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 0, -1, 0, 0, 0, 0, 0, -1, 0, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : (-2*X^11 + 3*X^10 + 4*X^9 + 9*X^8 + 14*X^7 + 10*X^6 + 8*X^5 + 12*X^4 + 12*X^3 + 9*X^2 + 4*X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 4, 9, 12, 12, 8, 10, 14, 9, 4, 3, -2] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from_s P310516.hc P310516.hV a P310516.ha _ _ 12 1 (by decide) (by decide) P310516.hgfw P310516.hsmall
