import OMAStatements.S_oeis_a312943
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


namespace P312943
open OMA.S_oeis_a312943

def tg (n : ℕ) : GalCert.Tgt := ⟨n % 13, n / 13 % 64, n / 832 % 2, n / 1664 % 2, n / 3328 % 3, n / 9984 % 2, n / 19968 % 2, n / 39936 % 3, n / 119808⟩

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 8) := [
⟨0,0,0,0,0,[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)],0,0,0,0,0,0,0,0,290203394571891481702297192192840133666435232127027359665106650749817881858835642042983933217724545322900825873838169094,5309234803997884335412664861712,[⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,0,2,0⟩,⟨0,0,3,5⟩,⟨0,0,4,1⟩,⟨0,0,5,4⟩,⟨0,0,6,2⟩,⟨0,0,7,3⟩]⟩,
⟨1,-1,-1,0,0,[(1,-1,0),(-1,1,0),(-1,-1,2)],-1,-1,2,2,0,0,0,0,1609970050272685237300586389277311696817061211626219077671782605685042313538167680338399268175608744633167347869902555846078961335385748188771020908020628915175058977971580970870051988997928815081656208043546807853272520056610818382389719948,62226229066302896702330428611348506021197791615356269139993617,[⟨-1,-1,0,10⟩,⟨-1,-1,1,9⟩,⟨-1,-1,2,8⟩,⟨-1,-1,3,4⟩,⟨-1,-1,4,7⟩,⟨-1,-1,5,5⟩,⟨-1,-1,6,6⟩,⟨-1,-1,7,5⟩]⟩,
⟨1,1,-1,0,0,[(1,1,0),(-1,-1,0),(1,-1,2)],1,-1,2,2,0,0,0,0,782171582066463112411050619907342152692993362118855503258650505353531159435000307611514244927018579985477086387324071174915939580381137122978508707913719360650538786512345635009319180406603454844649348534390354366585696126876650701319183495,218118248445051854986306665080857256020487161511705362546443282,[⟨1,-1,0,10⟩,⟨1,-1,1,9⟩,⟨1,-1,2,8⟩,⟨1,-1,3,4⟩,⟨1,-1,4,7⟩,⟨1,-1,5,5⟩,⟨1,-1,6,7⟩,⟨1,-1,7,6⟩]⟩,
⟨1,8,0,0,0,[(0,1,0),(0,-1,0),(1,0,1)],1,0,1,8,0,0,0,0,439333520820781611668458747298354112366103253247685929173797337951563720585025491135314534867854741516831505725208273186041936772811223617365308443909166713664910646380072383941271849803604023973576272799692976319342190160869550258193966504436302690102026162235908404222499436076239674739660044507863167203903641455117091020244362202133028600054333338598967992356795599804098048074860807271394270559000972671908345470455719350987099049888191075378381798972726758898979254910702200551000200473047992637149160350231524469158817779577198035227290121257362543913133761305904514984378073739847427003339646640852013384400292841364518682749860214912936021360721214828787452259203582917705522960834234740827683011679919932967805163987220694777126697498104688335647808422179231570438150466770670195871747826276388688242998786815027106723434586315425046032195924283989752908406875805813166366375906531655723303795398419063778252623999201010707700166508032776547181681361436462250721908850066854196780357303939981665339255838356658365458883548902460731195580920416699473280155307461010870307430636843926389940556561929208606876817658735317961589047072513440236280867696447634086483318085189880968092700898523344659283137910951893773551489687580902017986480533689543966016485081637930461465184417050680808844467209146413074390080711847447330422168991423148022878770608199613885679947474846843995775641131801196290118558358332238716042815069574701022481791242654009662052194408736392083149497535664866479543027976319192430649858402944291422336540358557147643241383418861874782815539538183071654878257998264016530587479188247572516324692968859229652241535747050900782534058918648192056651015248067798852494601319453709273234375425225923038915087388827882937044662036023803380810399793684595611539294005707291201474024828948757042678031949735297213720786622169884939675955859702071982311032167157373064089337286622641697644205125819020741632,498560635440357735049742831220264597848996483820285954760511025053536709605434192235765386464255295247730241864322381314485754355905762865120782008614290945784265197869204002517508570361446368495184133559649266486427691052875298783650047629753315964700604852983686314177987243791529491023996635450965238684405298349030296731498793112586248729731537321272273316585100150369156912576919834189027552766737540126419546291037281297215638638804589249379653551330667178531851607751422281032282058586426731520,[⟨1,0,0,3⟩,⟨1,0,1,2⟩,⟨1,0,2,1⟩,⟨1,0,3,5⟩,⟨1,0,4,2⟩,⟨1,0,5,4⟩,⟨1,0,6,3⟩,⟨1,0,7,4⟩,⟨2,0,0,4⟩,⟨2,0,1,3⟩,⟨2,0,2,2⟩,⟨2,0,3,6⟩,⟨2,0,4,3⟩,⟨2,0,5,5⟩,⟨2,0,6,4⟩,⟨2,0,7,5⟩,⟨3,0,0,5⟩,⟨3,0,1,4⟩,⟨3,0,2,3⟩,⟨3,0,3,7⟩,⟨3,0,4,4⟩,⟨3,0,5,6⟩,⟨3,0,6,5⟩,⟨3,0,7,6⟩,⟨4,0,0,6⟩,⟨4,0,1,5⟩,⟨4,0,2,4⟩,⟨4,0,3,8⟩,⟨4,0,4,5⟩,⟨4,0,5,7⟩,⟨4,0,6,6⟩,⟨4,0,7,7⟩,⟨5,0,0,7⟩,⟨5,0,1,6⟩,⟨5,0,2,5⟩,⟨5,0,3,9⟩,⟨5,0,4,6⟩,⟨5,0,5,8⟩,⟨5,0,6,7⟩,⟨5,0,7,8⟩,⟨6,0,0,8⟩,⟨6,0,1,7⟩,⟨6,0,2,6⟩,⟨6,0,3,10⟩,⟨6,0,4,7⟩,⟨6,0,5,9⟩,⟨6,0,6,8⟩,⟨6,0,7,9⟩,⟨7,0,0,9⟩,⟨7,0,1,8⟩,⟨7,0,2,7⟩,⟨7,0,3,11⟩,⟨7,0,4,8⟩,⟨7,0,5,10⟩,⟨7,0,6,9⟩,⟨7,0,7,10⟩,⟨8,0,0,10⟩,⟨8,0,1,9⟩,⟨8,0,2,8⟩,⟨8,0,3,12⟩,⟨8,0,4,9⟩,⟨8,0,5,11⟩,⟨8,0,6,10⟩,⟨8,0,7,11⟩]⟩,
⟨1,1,1,0,0,[(-1,1,0),(1,-1,0),(1,1,2)],1,1,2,2,0,0,0,0,788689680241327158156776134030337799486228676166185057395322549138054288343098155155787509920608395550934129639949694233322985174015516921646953918159343467322994193973046751959605590462978921000334245895543528832831924882767655715701008394,107878885772485649581935289480809109807649391520642397209307187,[⟨1,1,0,6⟩,⟨1,1,1,7⟩,⟨1,1,2,8⟩,⟨1,1,3,13⟩,⟨1,1,4,9⟩,⟨1,1,5,12⟩,⟨1,1,6,10⟩,⟨1,1,7,11⟩]⟩,
⟨1,-1,1,0,0,[(-1,-1,0),(1,1,0),(-1,1,2)],-1,1,2,2,0,0,0,0,795207778416185275726751494548847980727652993468532900232724966656790941905370066073169175776943723255024324341079014511452413620207769748956539883180199181192064040961441796290260725112997330216859757816026602936141039450172869672776380299,107929108717099296676872319544806144649444442594218817707534390,[⟨-1,1,0,6⟩,⟨-1,1,1,7⟩,⟨-1,1,2,8⟩,⟨-1,1,3,13⟩,⟨-1,1,4,9⟩,⟨-1,1,5,12⟩,⟨-1,1,6,10⟩,⟨-1,1,7,11⟩]⟩,
⟨1,-8,0,0,0,[(0,-1,0),(0,1,0),(-1,0,1)],-1,0,1,8,0,0,0,0,3384779037672401597585273670103647982717595138966021692163907086857630413372539360915344007818831753132605092190181321999785567854305984387995256023902146739615741398737116254157839213112233599950026703337024630272288212913348506657667210691814040374576710484903296322099533655455503010981659652385342412752668805071149945697581404344884917246372902608511015939357346405312571785362824530805474986271070583954355102079130805625339213155292276881711668498767799348514401626529508906007958046038280669212305197857618943136979816319221315496522469925087852022462572168499564346109091795680942587689282013141713271469998334389389202500303197336565695408915064980135447502487639135835565932837065506583071290405477459679817889712141270233245920527404098756708133007860330181488417934996221962216600601141587409458756467322581594209831201243045206344209036340394603102774293947065258659054189296647233861877586087432986916551366986243469819959511816493331267866537736321474028311806957038244521675588491839161097028398797764168437188605946060561298466715986958903613643447304056388860668907701528780557595205740883347647239900362992086676593975396331767014738544648875249460429038553589411961744909570966682855492999398100090388794308052695757569973000400844793620432344987325728883783347545256642294309186238355047946039598513870328759518900983528089385470187564723959546285415676804127271426342464626782900423169480853484140517799474056624953313199426334536175859785630472453049767202020658644797238722992632614136726984198103125914287897267969436990683127454894002010408789681000013977857776279653763403100393343585219079901377211594637216927371608820128734022352069245917747828911785440004168652189571303229013976128970961075698341591877679528657821464091629877359258060917930262862393642776363765111039029984349657798605045793934525279557943467127477604996704888562553750754810494167040073702839698813420653144192442188287842438,305004154815817550655361224138025830330521433891309165767995295328085707490551050705112515552127455302187382770249674043124143082199061320642798148996803223145161759711919753964949884063921617843595144807268136230149711648365790385299284838537732054616975720515598521668544291197744669848784843397660471057779606594667684842090116255030373019658604033345877109887041525325193503653531737427936806970063143192922666143418973735063826915454241807804699407117470241396836658292198872787968192019305776150,[⟨-1,0,0,3⟩,⟨-1,0,1,2⟩,⟨-1,0,2,1⟩,⟨-1,0,3,5⟩,⟨-1,0,4,2⟩,⟨-1,0,5,4⟩,⟨-1,0,6,2⟩,⟨-1,0,7,3⟩,⟨-2,0,0,4⟩,⟨-2,0,1,3⟩,⟨-2,0,2,2⟩,⟨-2,0,3,6⟩,⟨-2,0,4,3⟩,⟨-2,0,5,5⟩,⟨-2,0,6,3⟩,⟨-2,0,7,4⟩,⟨-3,0,0,5⟩,⟨-3,0,1,4⟩,⟨-3,0,2,3⟩,⟨-3,0,3,7⟩,⟨-3,0,4,4⟩,⟨-3,0,5,6⟩,⟨-3,0,6,4⟩,⟨-3,0,7,5⟩,⟨-4,0,0,6⟩,⟨-4,0,1,5⟩,⟨-4,0,2,4⟩,⟨-4,0,3,8⟩,⟨-4,0,4,5⟩,⟨-4,0,5,7⟩,⟨-4,0,6,5⟩,⟨-4,0,7,6⟩,⟨-5,0,0,7⟩,⟨-5,0,1,6⟩,⟨-5,0,2,5⟩,⟨-5,0,3,9⟩,⟨-5,0,4,6⟩,⟨-5,0,5,8⟩,⟨-5,0,6,6⟩,⟨-5,0,7,7⟩,⟨-6,0,0,8⟩,⟨-6,0,1,7⟩,⟨-6,0,2,6⟩,⟨-6,0,3,10⟩,⟨-6,0,4,7⟩,⟨-6,0,5,9⟩,⟨-6,0,6,7⟩,⟨-6,0,7,8⟩,⟨-7,0,0,9⟩,⟨-7,0,1,8⟩,⟨-7,0,2,7⟩,⟨-7,0,3,11⟩,⟨-7,0,4,8⟩,⟨-7,0,5,10⟩,⟨-7,0,6,8⟩,⟨-7,0,7,9⟩,⟨-8,0,0,10⟩,⟨-8,0,1,9⟩,⟨-8,0,2,8⟩,⟨-8,0,3,12⟩,⟨-8,0,4,9⟩,⟨-8,0,5,11⟩,⟨-8,0,6,9⟩,⟨-8,0,7,10⟩]⟩,
⟨2,-1,-1,1,-1,[(-1,-1,1),(1,-1,1)],-1,-1,1,2,1,-1,1,2,229953301615472766722683914009764129623873695135683910310349466206791298614876015381423940689784879134690297901675750968046876617588886548316640704901419037116940759091642246986871585389006647235504635398584560303920386948328830068543578296951234239293786532486884093736417224428165194482974872366034833674679005476754504892862708483948402589176922332008283347860421069847742419465800365946092505076664066165566882573534115049037581834902516807388480107462999079687546199642040751708763831204847108258171760938674249362596421561512308639582870211510247848970812607268528287202974848117908358753377590625561700216774977735229484451626111456714223329065695041643317976264695831437308761142700303576600259964574067905831254270189287609006430126936888554015086118138192766956452941773794714941451053865553027282551617988697575602698391360638022148167858833541917083538050457236828188189130065985037682064437486949506720242898645880618387554058768983173873774644829319,11492623267003685895578482428860150149206518682059874996732057448840350868193702454612174016869642816525986893694572832292863820870582237690900987743515232068384931526392118728582203283240339137832605151950808808070565605158327600659290051354642539543,[⟨0,-2,0,18⟩,⟨0,-2,1,17⟩,⟨0,-2,2,16⟩,⟨0,-2,3,11⟩,⟨0,-2,4,15⟩,⟨0,-2,5,12⟩,⟨0,-2,6,14⟩,⟨0,-2,7,13⟩,⟨0,-1,0,10⟩,⟨0,-1,1,9⟩,⟨0,-1,2,8⟩,⟨0,-1,3,3⟩,⟨0,-1,4,7⟩,⟨0,-1,5,4⟩,⟨0,-1,6,6⟩,⟨0,-1,7,5⟩]⟩,
⟨2,1,-1,8,0,[(0,-8,1),(1,1,1)],0,-8,1,8,1,1,1,8,1791637365488911846768627955004587577342793875061954648828721625226858026577747206123316283311191050571790387681353748858141310652320864885466854398193302092198459022874911631392429669796119369895115647633209617464505307804236282880857384346271829149345432984608762347158364810954773382340618699296788813081730367026657294204777886220410660280889645928733569782752954545222387820601777123346988946560131882109856093287102221216798410948118913967552316042586638668190959048032453222176527898151259375513105133186254354273219707506222161340080032320498275350389768998643355291103238679491836658896975068584187287591922385934826907634789382249724675825424652670186202750313443736220309569380615807424418971784186146565311412797433681462428299003903294896093357182520026049278721386007402293933618109259569429314087844394368267877809129446417063402109700043527452860007470263637086209168767732400875889389868475642707433461060208809627416363091702371683951799550044715798949103776808403731212371722996129518358115037266586494603747723983412523996012603449682700394550371765009143677875295739284554411471559002354735570620105102419634945999897059295128229495132120552215870119132087874045794905253245769940438473092679223608311248342445498018859027300915119556151462707457602427782281342821488445783629454472328589900471153076368116360482208307089647566119095073119507526115789424110463717096831842021862568806234989115429399459116360643106936631147528048967430395291028972939810232291194969014821752377162526565111877113303756077793012672667049340405674902301621056082657009711158145044718055611181240767876750468595507380205227462354098861846531828581000046929477362763270895586694308358317107096367591074527000398400654818828176942588442417921725835292052065968076076421230233796448222471888776198270172536211079368550691862102971077356983362368431265932840072688817690639214331911923632141003716658035624354823409447660180543239437338986587799881760397413612205057722556586476211119961291584015123643069959068521039613683844803138078459762726970917753122386444284387098938597140348026859474649324604533357420529716627456505341067361467979679695443564820774470715190032923678838087517380509798284558294198805833145919604873121578768961866591002995041375474310078632353053963047074595963444406914864303537016507069944852002352274246250030295595998055751400339748657482857612387077228695898798193298681634689498444838565807890861457360520097251840582965266534624406700810962075786433450875024966303803840176612314859469990227586536037963861721771518578102689458594797973150930325861608464686525858596930348932924211344227174235749981782865592692506339875587518237866849283003244121880527730796262885967807806134997645849030739460494895240409738819832917715402362105075808843263579366915927374604423277362412277097655174859468845811617948601494514264457691369655057857489935877445432849607280523096452749008118687619207989926436427062643846745464806660641808980249659457372505016616173519011909111435662854581045204326595758100517144535560118123585200245630506277254621328045030789450212451605742912892678515419464090110614071372729149526329957917908054557836164870143012899324407630274929576646912955236429405088540181369401858564799150167125572851902685818348291562246442742365833097991558464354546687883939334255105092131346214923312375562634756421050891336085344239994231290145698725874554896720260106837453736444423445477262464512267556112575510336250328693151396988043392461961586804033874441315552690435017838568178656871503154511428199948543618617399925706724150966137733720676947520006825053526002725696790339383663517272498962267877557020964850048691503628010920162602876787935531561148874954992357846809265827391667391754180304061123786554289069086532932720919639868805519720767813998866913871129163238878997052916512481948278533150249942589114370,409323498546457625461069744863731366348751641698514448039279931981003607953735514111159779642798657108382809094290183094763348387654352343774942254105526126276054107030482195589647036227531972155154051119751953608428272954811726555879096729644438464040435481485484947942676531468166507706965553346053604754607263059890473129264565091593222170566509070338712405161530500383037328256911015103690798576223610502354891371598244068669027599856599299646206836378220919549963928985615456883533829737980817191579084287384566234742329349767830598815975603591673223639270829700225436159939061767480093640649653810344152587372281797626368959613674929822628642446098756707087633422417027713726966389022771058415632159481004047125719383636296873084757853914797279246351934190727192136362443312281582154647903040096071980550590563925069232201615765512283816443656443977404690770094646816781620761141168751997273010136010702926194092837536843678394777322819715239410448981916130349063666056911062083735232910379207682,[⟨2,-1,0,11⟩,⟨2,-1,1,10⟩,⟨2,-1,2,9⟩,⟨2,-1,3,5⟩,⟨2,-1,4,8⟩,⟨2,-1,5,6⟩,⟨2,-1,6,8⟩,⟨2,-1,7,7⟩,⟨3,-1,0,12⟩,⟨3,-1,1,11⟩,⟨3,-1,2,10⟩,⟨3,-1,3,6⟩,⟨3,-1,4,9⟩,⟨3,-1,5,7⟩,⟨3,-1,6,9⟩,⟨3,-1,7,8⟩,⟨4,-1,0,13⟩,⟨4,-1,1,12⟩,⟨4,-1,2,11⟩,⟨4,-1,3,7⟩,⟨4,-1,4,10⟩,⟨4,-1,5,8⟩,⟨4,-1,6,10⟩,⟨4,-1,7,9⟩,⟨5,-1,0,14⟩,⟨5,-1,1,13⟩,⟨5,-1,2,12⟩,⟨5,-1,3,8⟩,⟨5,-1,4,11⟩,⟨5,-1,5,9⟩,⟨5,-1,6,11⟩,⟨5,-1,7,10⟩,⟨6,-1,0,15⟩,⟨6,-1,1,14⟩,⟨6,-1,2,13⟩,⟨6,-1,3,9⟩,⟨6,-1,4,12⟩,⟨6,-1,5,10⟩,⟨6,-1,6,12⟩,⟨6,-1,7,11⟩,⟨7,-1,0,16⟩,⟨7,-1,1,15⟩,⟨7,-1,2,14⟩,⟨7,-1,3,10⟩,⟨7,-1,4,13⟩,⟨7,-1,5,11⟩,⟨7,-1,6,13⟩,⟨7,-1,7,12⟩,⟨8,-1,0,17⟩,⟨8,-1,1,16⟩,⟨8,-1,2,15⟩,⟨8,-1,3,11⟩,⟨8,-1,4,14⟩,⟨8,-1,5,12⟩,⟨8,-1,6,14⟩,⟨8,-1,7,13⟩,⟨9,-1,0,18⟩,⟨9,-1,1,17⟩,⟨9,-1,2,16⟩,⟨9,-1,3,12⟩,⟨9,-1,4,15⟩,⟨9,-1,5,13⟩,⟨9,-1,6,15⟩,⟨9,-1,7,14⟩]⟩,
⟨2,8,0,1,1,[(1,-1,1),(0,8,1)],1,-1,1,8,0,8,1,8,1806567676867989733235458451808944852252487160430612946729096859043178898557374086025352485464699909124933683767238767952659204618951737967907878559298076306506692078038908140483863930309486390811619747074251420767316352493516877396974256848105026809011945976053432766292967193181487404600005941309763088009543993892947999411977628151442068547064372506372270083994503854636825450089077509901383650950119659729791429192214071178227728570288077589283130777267084205805676433902420414309708405714373675393663726892977249660913267872636292342778157511844723355669461251749120908222349039457318942990540913444922568406130916241228990007096939609572284609265600309523109248100160208502995531763127505696439067237837076949084727345936854835268239133894983240910238260381661983242928085373626317437675523399442056520841771914843058070892286237869256819897034665243277804800692936102510532386593468720254436879202948907428296000344383238044945112651172140025256581509340402297749761254406503004821718260828724403827428794046596268028922986145241039697711377029199784517016341274477823302563956810965598148750070047544049368540783201084542432817849194670978098776280401682047769719493751004097713254629755873541347852546955543244479937065399162892347590071246617983930869161880927230989981147299578333769806947733503576330863361097156608512912117566138623701166439458652431856708846029183332544385589558304827645189281960190070237828631377639315449074260005233520905201672033914684069853051180415237028095378945995278523707688363188764096177670706360787287873350430581710939693101507817984789668369704794317967167081250668340423891593234965965244751188993770675796648368839471621495515719520297348560833002852979058567400498203262954831388884823505633673325499662443744509068994337483466771729092077580511178603268597716180749413354332406783153584109070036437226082118722011475772197803759073247539187789688936255901804376551933350356711206786510675060828020694818370670728046123682289585351833097775165696516950610009204741328682590588397269374773110072563586454830474283445529193654051586588705080626196488497818325555019146920234526805265243224525167768373614220319303655548601651096508615823483041656362612915877024940922529337886617551311424873346143685547106655875569910287822535480470140403691941852579019532858268724495648083639265078169944454838678622111694562569180521224406508022836646444796637510349115868224790610698689747898825650325888400153528576314820817995321963970576709427057945874792058350031943152560621066737985546156691644023208878106987735684089181561838968916717949485063024625590419013942245490001264085820663817670863875766611050457179277664549417482735143648469954574976293531940515120949278264307101878005645187850540029566301252809084303490814798951817623146695620795981816938198673161544802719285372428274533558441282934733136467067433177336318441978917934451287550993370860274925541487712196316067214688485640794672066649970749539935791033357104046564632473415290929543228561510760728177360843956065963931451044991931841990245130279219392722804621992507592746920701429133141882430444354885840829758965981941518556624362534136787319854683698016550692297038157227732888002205732841761148894668595039615446001121062051136998895156889244568026509194512714399333644523108522350406627391544495229355197015691636010508150264863910551843673810353227630485167331567318266211023710975209250268973408816076592035392299200196998594570787522954997179735772751769670670168943881081070895133316300654651221063067492695732585843829858993881569175792000126238440751871407242796007510885963341924151775486866518801613307059650930212797812193562693239180370975157326059388657808311961216500760493134231988840262473846950871914528886045991454916780695523889052211737213524587411663703552532748246733726802736764018609146864169104515011578017564468228,409405626054191665915675050896033984905470000633440187330173620524791889521327510383403604234038507562186618693567725076467788120735893192174723015350959830954129340702537560591976682386969981730499028767188075020866960652938780384446270427355515885685858995302593752985367861662844773868418478835620345726420774596079172462987240309028043229430829279873861403479867195166221283091166912544176935031329952861716484184814568255966995322466270876386911533887759423189316037037698796820648326021600102681935664108433069610282351677164978375300948647506758182988831392740054594203801440159690007894499934926987082318773253781924823729173567078323123421397085111485318942412442797089063317595095821441367146770666518005398285955163775816191694971644879518686412454797832829518798226042813478912881907325301005391451247870575919445385255708332760929160633293046323260178121700899476532110036046345050985758923888540597240973423992959245102872387228214025320524903873470707978495632348503361225945066400459780,[⟨2,1,0,7⟩,⟨2,1,1,8⟩,⟨2,1,2,9⟩,⟨2,1,3,13⟩,⟨2,1,4,10⟩,⟨2,1,5,12⟩,⟨2,1,6,11⟩,⟨2,1,7,12⟩,⟨3,1,0,8⟩,⟨3,1,1,9⟩,⟨3,1,2,10⟩,⟨3,1,3,14⟩,⟨3,1,4,11⟩,⟨3,1,5,13⟩,⟨3,1,6,12⟩,⟨3,1,7,13⟩,⟨4,1,0,9⟩,⟨4,1,1,10⟩,⟨4,1,2,11⟩,⟨4,1,3,15⟩,⟨4,1,4,12⟩,⟨4,1,5,14⟩,⟨4,1,6,13⟩,⟨4,1,7,14⟩,⟨5,1,0,10⟩,⟨5,1,1,11⟩,⟨5,1,2,12⟩,⟨5,1,3,16⟩,⟨5,1,4,13⟩,⟨5,1,5,15⟩,⟨5,1,6,14⟩,⟨5,1,7,15⟩,⟨6,1,0,11⟩,⟨6,1,1,12⟩,⟨6,1,2,13⟩,⟨6,1,3,17⟩,⟨6,1,4,14⟩,⟨6,1,5,16⟩,⟨6,1,6,15⟩,⟨6,1,7,16⟩,⟨7,1,0,12⟩,⟨7,1,1,13⟩,⟨7,1,2,14⟩,⟨7,1,3,18⟩,⟨7,1,4,15⟩,⟨7,1,5,17⟩,⟨7,1,6,16⟩,⟨7,1,7,17⟩,⟨8,1,0,13⟩,⟨8,1,1,14⟩,⟨8,1,2,15⟩,⟨8,1,3,19⟩,⟨8,1,4,16⟩,⟨8,1,5,18⟩,⟨8,1,6,17⟩,⟨8,1,7,18⟩,⟨9,1,0,14⟩,⟨9,1,1,15⟩,⟨9,1,2,16⟩,⟨9,1,3,20⟩,⟨9,1,4,17⟩,⟨9,1,5,19⟩,⟨9,1,6,18⟩,⟨9,1,7,19⟩]⟩,
⟨2,1,1,-1,1,[(1,1,1),(-1,1,1)],1,1,1,2,-1,1,1,2,235760107952898603787705507530994974844241500230157165900779397366555061927256950239146255598900996592775516242141553424910861298616679043800987850396820987828009046338077621609454824677247800524846589617911657992985017470968542647007025405388182478050241603821920496106319521983475849915693933425793278841083236799898741810097612126687858873218189226722812326502843675334657242360222013160061357731245516902317010844489150136443921834910625273582455022363239847642259327860755272778464702875322433916428517010883082734639941736650864603615181234449774287231601144181902660000595134722983805868416779325642431652569966773992603343964300713832670424592638118936448090823871215721502084552797587466167499279378862781744708307633353822531211119899668034297189050671855354967108680956107759273351950686867526123074424648530390025440342964197832777580303878974126816147668599208106544522585888573904078001847274882462136208599913223014980529177725594090400780450408453,7978754577213999240230113313617389385731520611202384307442593688442050965947185576763122356911607948894519133114142216445737218566418401553268941005062677976580982633298899714593630835320981181305482283853928788712449029018821601555601845367920298032,[⟨0,1,0,6⟩,⟨0,1,1,7⟩,⟨0,1,2,8⟩,⟨0,1,3,13⟩,⟨0,1,4,9⟩,⟨0,1,5,12⟩,⟨0,1,6,10⟩,⟨0,1,7,11⟩,⟨0,2,0,14⟩,⟨0,2,1,15⟩,⟨0,2,2,16⟩,⟨0,2,3,21⟩,⟨0,2,4,17⟩,⟨0,2,5,20⟩,⟨0,2,6,18⟩,⟨0,2,7,19⟩]⟩,
⟨2,-1,1,-8,0,[(0,8,1),(-1,-1,1)],0,8,1,8,-1,-1,1,8,1836428214194299991278635674571162935184867302792474091697019325366718199868707185518985600856401882594577107342994151954207439016153778805662427456745411908331949034876403322584307744278156789485124861994806915625836019038837831021416346305097166577644457457555662635323577720966731032199791540879659435068027573217868950529819157018299664395736936568100690829743925199470455137124368661999660476364081288321291474828343147423052199300549181569214113067193929862690733931016832866572058991431270806488888562602797293356863227690902596003520109873961604125317999793009702073810752329976317883635595014346639408085875651996790949180221749729731988519992759838504871976745693305536702905248676730428740833999293697762562769810341774489375262566460705541058772020102098053384727406147282241512519524868688009097568434181089206924096685079522479279108730419104493619623535376381891897927530016669026402755980862414235011603842214719395512031799500917920132987505532276540522647983155954884089209349491845565767602507937252031058071681224600554651035838247341594054280683343193794679447362081365730056797413346041113637067529312741500084525214676942100186931815296931872805237272952556953087277857758509921350886045343504959795535341399899947184078757240328439128910062953947873970521871432791451942772243748292306568222606811720231150200821065296546038530359210435248170839900013368474755720547038915770442360462546732023744327370787847145815355559055934560398271197999481984662216832051361373669094885400650637275519886525506198118966420863704084011575150579084941471299449475112907502076709407652842881724228112671539216327007840141295571011883741679183568129837645873848571412699659402409047948659320758550485352095830857842217107206166128791223027712215009860659664751330200205922261803727182174817426251644871299012651940487284162893641181377444613015359730350922487531424371644585668031960180063636690694524732232087033105970677328438216660188520817104163085254929903293622011810012411410885572550103476430179105765095055738947991904936167624050598289860016297630254388240427133035964392539588042603234825918533857908106603586547292999155891834579500733552062380076441172779002791916901770881113210994367745127382357208844160809970583214663058877249233920948533383895808952613039559441531743029869635684036478803431292105594453658563600828016579714675699527007865324134147284687228337437727406957010262779164694593189542310502836689666824419600488807411830963611234541057315709389246176973261119142500720926048828878498560538836843840738479966212516418831571305154853006332634360134841970000739972251660617590533494043783068446471710221225250019595433942982106475820192396324115242233350861241706091478640835649474640726353528469601769927423384503108257451010355745616115162613908061632877783700777826084549930694650627052577039859661043189453593849569614949756301015711020036579548480051402241359636310210617042455795341453568775276893120667602890567679411898534409383039860834577472313017165051653009492850424804542654903733818401215501010671670676147653259196073677637235742229631943371899125113169864976770612719102281729252167630979544023290167598681805752635680383300885328420633398907128811997204271646221644706581343311165425680727976256728925211518636135257613815040742827268679528157540945751210710594712386353718440953711763833949915375729608238846141777572038988173214974797962540414216312279389483019120230189910751935758119948311304318695523627590591452651238328211668761945224622517989825036906716465410712012739309956282773159955019049951291806528574424224280624536830703137979361310374857463327668393953276238837914705569877076428725416348463791309823769626094818902628822454465815366697963180647862583423367659023852456756474545968411236189654572162351902143080158217588803908391924671527464283065708611347711728146973796651023347595,250571026096557391404175246757496714667958968962102498728582657620165938951131352298144605887253140659870666177627866552802585947822181005079410962859401494047017850799453445679341864281740835032856309311689082402749019078893067868679624323486754724759128884002909893138415407809763194304035375214666030309512687862070545778574715186607507138239153689027002120398947486602364756024725071151671629817487087603648691643439813489984158712529720877988504515665873257055915785517072052124013791190508017191029181918260637545019830088239658104680244987375723526978787641054544946813337924669070242081521707317279777556476745950921041050087196042889605322996672899015574091356407156892979435293919618781053237190277334344946869168469040268985428363921353659859744554705549679672035176969270131113486267085520020259861537442593902899976875640757290521961016116935187106442474768721190151315148284624388699364847677167777235747450867661816125482174701393487622798478940633732832355701538665074662420505981052982,[⟨-9,1,0,14⟩,⟨-9,1,1,15⟩,⟨-9,1,2,16⟩,⟨-9,1,3,20⟩,⟨-9,1,4,17⟩,⟨-9,1,5,19⟩,⟨-9,1,6,17⟩,⟨-9,1,7,18⟩,⟨-8,1,0,13⟩,⟨-8,1,1,14⟩,⟨-8,1,2,15⟩,⟨-8,1,3,19⟩,⟨-8,1,4,16⟩,⟨-8,1,5,18⟩,⟨-8,1,6,16⟩,⟨-8,1,7,17⟩,⟨-7,1,0,12⟩,⟨-7,1,1,13⟩,⟨-7,1,2,14⟩,⟨-7,1,3,18⟩,⟨-7,1,4,15⟩,⟨-7,1,5,17⟩,⟨-7,1,6,15⟩,⟨-7,1,7,16⟩,⟨-6,1,0,11⟩,⟨-6,1,1,12⟩,⟨-6,1,2,13⟩,⟨-6,1,3,17⟩,⟨-6,1,4,14⟩,⟨-6,1,5,16⟩,⟨-6,1,6,14⟩,⟨-6,1,7,15⟩,⟨-5,1,0,10⟩,⟨-5,1,1,11⟩,⟨-5,1,2,12⟩,⟨-5,1,3,16⟩,⟨-5,1,4,13⟩,⟨-5,1,5,15⟩,⟨-5,1,6,13⟩,⟨-5,1,7,14⟩,⟨-4,1,0,9⟩,⟨-4,1,1,10⟩,⟨-4,1,2,11⟩,⟨-4,1,3,15⟩,⟨-4,1,4,12⟩,⟨-4,1,5,14⟩,⟨-4,1,6,12⟩,⟨-4,1,7,13⟩,⟨-3,1,0,8⟩,⟨-3,1,1,9⟩,⟨-3,1,2,10⟩,⟨-3,1,3,14⟩,⟨-3,1,4,11⟩,⟨-3,1,5,13⟩,⟨-3,1,6,11⟩,⟨-3,1,7,12⟩,⟨-2,1,0,7⟩,⟨-2,1,1,8⟩,⟨-2,1,2,9⟩,⟨-2,1,3,13⟩,⟨-2,1,4,10⟩,⟨-2,1,5,12⟩,⟨-2,1,6,10⟩,⟨-2,1,7,11⟩]⟩,
⟨2,-8,0,-1,-1,[(-1,1,1),(0,-8,1)],-1,1,1,8,0,-8,1,8,1851198383273350361659232737022994994259300981878140206726619566078835490314836109514472346802396945258473853986546104344424160341664851388061583968180653898910590278382402688277325641759309683498543755576256319154515421631926212952567349180342914348039560148619955894174002382696188570215980560432553474071863553703622412401945060695655474747366052816155676869446506318671617710620346262478494976559083992857893900001942669249405584593810621960837832927339457540877719416304846806732898334999326972781426760057127679867760381605724637140340117991160458186060671129547739720579133439964812142802073679421969218765491135631992202094954063889786521903379369975218035897176647742403348523784368827863936610797540487968494003057070649285069214533295161551120657811555055803048732065166391984172790105763287486172564690732097897219868809118634545614624537925911992855049615338818122621996509163792629757051650743930365085245229356513597787182140479194778542303343668711482746807100237748268008134755109056007355801509218358547100481729666612697853319703800955556568087566133840967910855484240242243995086548100406881686230244620177846731915607716907565045502675723148001600869750467308739989965697124467054818316174810064040760334506244005286227419770186639752085518812835053800360829151316906289715581940387254708034748850430066998870516318848195717875472569872411872487532668272923970126719878015680257857697568930463425493137864300135185059692926518183814907846713965392366730644557168393834965201382366225435028040275800806548483726472881268661269841292653759784983165321710745403798758693775296209983473226488538049632216870375562186032477156136691616609663321365800988019117970017002397574749697818455691253886459086508423228475121548695599450223321658333727189594343286512238827643779128294133035530668498994803644694820151597684581189624755618742689835990066203107781114215809076074246371029574287214273416503372008142414565410181139180100474299831052659998176937242369777650495798660539981891533743373810652995297870576901165893614393372283578872675776989747023898965713693805319839762936793964119108639186810911273993887198846564183485631959821549582181475029044799530668508790876587230131362205390142309657618936114545535812098123120054663281262240079937336353987281953233741114100458788260786185342761977287885471703919926008962485220058089215998889884986198980584197609769644613729238280307478216922002756472211962727775752596129908401553608805380729586953728845947090621596981078358909212926301916542966431873846257507197991040846284404077180442685605535496696634541987519330048153934532390227933002776497235250067293677108189666558830075625498676088990102584140040596857330221725841839060833934063327600738411841612187811765460766525095520357516261248290410990891292546901495688475349221753136269425159607525746080432817961299575147699155760671819302413741386432373838907669626562530466051798477037074914158469223087470878680983041457706573555398023789125970150767087702291072038037598061358719054101246752903501499677827152042713308470883010575996430187521597692935805752772566303223005148526428817842011136603048589666821518509488956709569004417105975544557061137383775095656975001084026610937872233137155815941334768253302155729116229342292521101857829108115106744520769666935343663569855523741110923733018072504895957969105480151625404540463669772360399028095560614537897630382816659222298154301454556153454241260097475838760944860254876756286057570590766474868375593658366747495034029228368559160015154887337312917649360440241651799470418540028974767076425248250821791253357115661846865257821135391739118565369983851393679071023697223648961195230694631006323847339383630400788699349342377709336941406412821176242272909221302736618034069608657811735694788871560301331956548331037423305196655120830255678875075057274034491012901071915725708,91654188366013414054797253236466041676411664532287358416753163916341348702206395568589029900249676599717780963123615654485174106114706728162088176413895942286535939939288825160948366949885340810513399698956515332944006946855806758346802278006643547936030123884978438610858985584722915884171289816768735310941315841968596632420431194567779581215696370689372853516621184827530908357481361757588768015898831958956316204256459321930911469725808996914000748113438414658316827015696644980259088648556426767226366534433582212478061249925000582873958072478078831377353029146202153284875129244801389518604575021193974192970792719310307562055161336893023796491165976069313791023964121813903778891005883548302701775296749687128014749280752235821326217982506432644919603129391693659165404518967361112754259592902600037508853797451223251417023621812513568841553135039390419724928719707002556547200956064616054722749318776042618080409717045676415693017304654130513248935334653783723400406966747320696960797689218076,[⟨-9,-1,0,18⟩,⟨-9,-1,1,17⟩,⟨-9,-1,2,16⟩,⟨-9,-1,3,12⟩,⟨-9,-1,4,15⟩,⟨-9,-1,5,13⟩,⟨-9,-1,6,14⟩,⟨-9,-1,7,13⟩,⟨-8,-1,0,17⟩,⟨-8,-1,1,16⟩,⟨-8,-1,2,15⟩,⟨-8,-1,3,11⟩,⟨-8,-1,4,14⟩,⟨-8,-1,5,12⟩,⟨-8,-1,6,13⟩,⟨-8,-1,7,12⟩,⟨-7,-1,0,16⟩,⟨-7,-1,1,15⟩,⟨-7,-1,2,14⟩,⟨-7,-1,3,10⟩,⟨-7,-1,4,13⟩,⟨-7,-1,5,11⟩,⟨-7,-1,6,12⟩,⟨-7,-1,7,11⟩,⟨-6,-1,0,15⟩,⟨-6,-1,1,14⟩,⟨-6,-1,2,13⟩,⟨-6,-1,3,9⟩,⟨-6,-1,4,12⟩,⟨-6,-1,5,10⟩,⟨-6,-1,6,11⟩,⟨-6,-1,7,10⟩,⟨-5,-1,0,14⟩,⟨-5,-1,1,13⟩,⟨-5,-1,2,12⟩,⟨-5,-1,3,8⟩,⟨-5,-1,4,11⟩,⟨-5,-1,5,9⟩,⟨-5,-1,6,10⟩,⟨-5,-1,7,9⟩,⟨-4,-1,0,13⟩,⟨-4,-1,1,12⟩,⟨-4,-1,2,11⟩,⟨-4,-1,3,7⟩,⟨-4,-1,4,10⟩,⟨-4,-1,5,8⟩,⟨-4,-1,6,9⟩,⟨-4,-1,7,8⟩,⟨-3,-1,0,12⟩,⟨-3,-1,1,11⟩,⟨-3,-1,2,10⟩,⟨-3,-1,3,6⟩,⟨-3,-1,4,9⟩,⟨-3,-1,5,7⟩,⟨-3,-1,6,8⟩,⟨-3,-1,7,7⟩,⟨-2,-1,0,11⟩,⟨-2,-1,1,10⟩,⟨-2,-1,2,9⟩,⟨-2,-1,3,5⟩,⟨-2,-1,4,8⟩,⟨-2,-1,5,6⟩,⟨-2,-1,6,7⟩,⟨-2,-1,7,6⟩]⟩]

def cfg : GalCert.Cfg 8 := ⟨adj, (0, 0, 2), 8, regsData, 0, 2⟩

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

theorem hrec : ∀ k, (([(1, 7), (-2, 6), (1, 5), (1, 3), (-2, 2), (1, 1)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide) (by decide +kernel)

theorem hgfw : ∀ n < 21 + 2 * cfg.L, ((GalCert.csOfS [1, -2, 1, 0, 1, -2, 1] 0).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 := by
  decide +kernel

theorem hsmall : ∀ n < 7, GalCert.conv a [1, -2, 1, 0, 1, -2, 1] n = ([1, 2, 2, -1, 2, 2, 1] : List ℤ).getD n 0 := by
  have e : a = fun n => if n = 0 then 1 else (cfg.A n : ℤ) := by
    funext n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rfl
    · rw [if_neg (by omega)]; exact ha n h
  rw [e]
  decide +kernel

end P312943

open PowerSeries OMA.S_oeis_a312943 in
theorem OMA.solution : type_of% @OMA.S_oeis_a312943.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
    have h := P312943.hrec k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    rw [show k + 7 - 1 = k + 6 by omega,
      show k + 7 - 2 = k + 5 by omega,
      show k + 7 - 4 = k + 3 by omega,
      show k + 7 - 5 = k + 2 by omega,
      show k + 7 - 6 = k + 1 by omega,
      P312943.ha (k + 7) (by omega),
      P312943.ha (k + 6) (by omega),
      P312943.ha (k + 5) (by omega),
      P312943.ha (k + 3) (by omega),
      P312943.ha (k + 2) (by omega),
      P312943.ha (k + 1) (by omega)]
    linarith
  · have hD : ((X - 1)^2*(X^4 + 1) : PowerSeries ℤ) = GalCert.polyOf [1, -2, 1, 0, 1, -2, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : (X^6 + 2*X^5 + 2*X^4 - X^3 + 2*X^2 + 2*X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 2, 2, -1, 2, 2, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from2 P312943.hc P312943.hV a P312943.ha _ _ 0 7 (by decide) (by decide) P312943.hgfw P312943.hsmall
