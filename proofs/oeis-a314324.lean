import OMAStatements.S_oeis_a314324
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
  let r2 := Nat.land pk 63
  let b2 := Nat.shiftRight pk 6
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
  let r2 := Nat.land pk 63
  let b2 := Nat.land (Nat.shiftRight pk 6) 15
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


namespace P314324
open OMA.S_oeis_a314324

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 13) := [
⟨0,0,0,0,0,[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)],0,0,0,0,0,0,0,0,4375775657407910231930247559765073569097544290330361600565529668706044963755859554449225081787309090219540156560308857234608702288799389623622825997798353626843629329872653844969559095641906404010810660616164552501530253249870521827584,315702911194342595921520195568469403833957483020672,[⟨0,0,0,1⟩,⟨0,0,1,3⟩,⟨0,0,2,3⟩,⟨0,0,3,4⟩,⟨0,0,4,2⟩,⟨0,0,5,3⟩,⟨0,0,6,0⟩,⟨0,0,7,2⟩,⟨0,0,8,1⟩,⟨0,0,9,2⟩,⟨0,0,10,1⟩,⟨0,0,11,2⟩,⟨0,0,12,1⟩]⟩,
⟨0,0,0,0,0,[(1,0,0),(-1,0,0),(0,-1,1),(0,1,-1)],0,0,0,0,0,0,0,0,4381991800229086872978986517830375239378366906938434209820034449284928647897367216628177829339063720531310696036647197186362861663306944958780886480320357219368562609108925606559249961773346256375955240072417266184257729657823204607233,421069483260093976453339653251818708901646884675841,[⟨0,-1,0,4⟩,⟨0,-1,1,6⟩,⟨0,-1,2,7⟩,⟨0,-1,3,8⟩,⟨0,-1,4,3⟩,⟨0,-1,5,5⟩,⟨0,-1,6,5⟩,⟨0,-1,7,6⟩,⟨0,-1,8,4⟩,⟨0,-1,9,5⟩,⟨0,-1,10,6⟩,⟨0,-1,11,6⟩,⟨0,-1,12,5⟩]⟩,
⟨1,0,-1,0,0,[(1,0,0),(-1,0,0),(0,-1,2)],0,-1,2,1,0,0,0,0,27907585605941560468359476957976442702451846809941725052309242379106721418467410853868698718524045887425074728465691674839723739464016240340557195520997588767732877211473955563068905265286996683052326070735194826868986209050375370367606806859322726176426838788203451253641792244009789815182079154304411878720225498407143860606058356302826351821295567379488517724161185192758866731806701011947529979282395910154303107520922843081539566618545947067884031552457472729155842,315139277992901245584755038036174698431330670817877303048049603008500287037573922931618463483057684738,[⟨0,-2,0,8⟩,⟨0,-2,1,10⟩,⟨0,-2,2,11⟩,⟨0,-2,3,12⟩,⟨0,-2,4,7⟩,⟨0,-2,5,9⟩,⟨0,-2,6,9⟩,⟨0,-2,7,10⟩,⟨0,-2,8,8⟩,⟨0,-2,9,9⟩,⟨0,-2,10,10⟩,⟨0,-2,11,10⟩,⟨0,-2,12,9⟩]⟩,
⟨0,0,0,0,0,[(1,1,0),(-1,-1,0),(1,-1,1),(-1,1,-2)],0,0,0,0,0,0,0,0,4394424085871440155076464433960978622996685732450251336326370442176891468486376734033947139236657360477889076952118748036553842026121998204264842879752508265066085029644548865173302230007759670550699278283103924694035804330584779918595,427071799045301503296952056753758666182376953504003,[⟨1,-1,0,4⟩,⟨1,-1,1,3⟩,⟨1,-1,2,5⟩,⟨1,-1,3,6⟩,⟨1,-1,4,3⟩,⟨1,-1,5,2⟩,⟨1,-1,6,5⟩,⟨1,-1,7,4⟩,⟨1,-1,8,4⟩,⟨1,-1,9,3⟩,⟨1,-1,10,5⟩,⟨1,-1,11,5⟩,⟨1,-1,12,4⟩]⟩,
⟨1,1,-1,0,0,[(1,1,0),(-1,-1,0),(1,-1,4)],1,-1,4,2,0,0,0,0,27986643928940462479467292695228688895917637986009261308977868415506163329582451276263453506650748240862203926829404449441626443571027455332953780431541665777751293342472507783497826153340438532776943827007482477202111679748072624955400624162803661745459402063998908155561669566327208838222849041786843455520233722546827865151783250350130868093553188010124951696623957144682470238263148142633323873100280304842197317814216915924528168687497139542791145869841186464993540,319651030886816216285942798757463680020844549639287813140082475754081902441416225526441912215957176580,[⟨2,-2,0,9⟩,⟨2,-2,1,7⟩,⟨2,-2,2,9⟩,⟨2,-2,3,9⟩,⟨2,-2,4,8⟩,⟨2,-2,5,6⟩,⟨2,-2,6,9⟩,⟨2,-2,7,8⟩,⟨2,-2,8,8⟩,⟨2,-2,9,7⟩,⟨2,-2,10,9⟩,⟨2,-2,11,9⟩,⟨2,-2,12,8⟩]⟩,
⟨0,0,0,0,0,[(0,1,0),(0,-1,0),(1,0,1),(-1,0,-1)],0,0,0,0,0,0,0,0,4406856371513793437173942350091581906149510200627782606959502496278070795893378874430005912447111432525101715379457362314753554728478608111781027851366295513652299667677679620832203654537111014868466678023810654749517398614631003854085,415558926354775460806372324534756266769816083235333,[⟨1,0,0,5⟩,⟨1,0,1,2⟩,⟨1,0,2,2⟩,⟨1,0,3,1⟩,⟨1,0,4,5⟩,⟨1,0,5,3⟩,⟨1,0,6,5⟩,⟨1,0,7,3⟩,⟨1,0,8,4⟩,⟨1,0,9,3⟩,⟨1,0,10,4⟩,⟨1,0,11,3⟩,⟨1,0,12,4⟩]⟩,
⟨1,1,0,0,0,[(0,1,0),(0,-1,0),(1,0,2)],1,0,2,1,0,0,0,0,28065702251939364490575108432480935089383429162076797565646494451905394059719365890335016642037963097372617672145664007032196821158644531414643180337584186908792108227700264566198641735282842463324748908384302968266201282675752059189064195720332559399149053355054292333438630374607704854420044038854060691799393873540261339706596934761056889507308513943043920689776923191047855654799164059262186959082965907034268818599610638668094409566481320571737004272927333406742790,311037679527935590591973815025154220975010633688548546479356832553939555703750695295722630331779564038,[⟨2,0,0,9⟩,⟨2,0,1,6⟩,⟨2,0,2,6⟩,⟨2,0,3,5⟩,⟨2,0,4,9⟩,⟨2,0,5,7⟩,⟨2,0,6,9⟩,⟨2,0,7,7⟩,⟨2,0,8,8⟩,⟨2,0,9,7⟩,⟨2,0,10,8⟩,⟨2,0,11,7⟩,⟨2,0,12,8⟩]⟩,
⟨0,0,0,0,0,[(-1,0,0),(1,0,0),(0,1,1),(0,-1,-1)],0,0,0,0,0,0,0,0,4419288657156146719271420266222185222790913312320338478574639869065790410121253391132828389836766998962964907552980598401000648574716695350907318447641239980913698257503440912784645324270638261746925690342403199363282484964125285162247,439127011755182216164196464950265525073071232835975,[⟨0,1,0,6⟩,⟨0,1,1,5⟩,⟨0,1,2,3⟩,⟨0,1,3,4⟩,⟨0,1,4,6⟩,⟨0,1,5,6⟩,⟨0,1,6,5⟩,⟨0,1,7,4⟩,⟨0,1,8,5⟩,⟨0,1,9,5⟩,⟨0,1,10,4⟩,⟨0,1,11,3⟩,⟨0,1,12,4⟩]⟩,
⟨1,0,1,0,0,[(-1,0,0),(1,0,0),(0,1,2)],0,1,2,1,0,0,0,0,28144760574938266501682924169733181282849220338144333822315120488304272966512209954030811515457348707783794016670749122893925662378100393522904477070193613279189404234263138935728450547094913386774004087999876854631733725191470700563837584683089188426177482452274994996302029744912030557288702328132207924014198743718173754052496543121202828635483459923152851100619417045770892150980776887809846021389557062233685729980216809100783462777979572430308727641453272594915592,328674541303356640440893101673229631735500514583243121227113621787391795209857794729661664205462372744,[⟨0,2,0,10⟩,⟨0,2,1,9⟩,⟨0,2,2,7⟩,⟨0,2,3,7⟩,⟨0,2,4,10⟩,⟨0,2,5,10⟩,⟨0,2,6,9⟩,⟨0,2,7,8⟩,⟨0,2,8,9⟩,⟨0,2,9,9⟩,⟨0,2,10,8⟩,⟨0,2,11,7⟩,⟨0,2,12,8⟩]⟩,
⟨0,0,0,0,0,[(-1,-1,0),(1,1,0),(-1,1,1),(1,-1,-2)],0,0,0,0,0,0,0,0,4431720942798500001368898182352788606409104407316895846201553981969870207319928886004568596495991650344012881807741625196679070977026441915872108163244830312825998934826249974396471300030166025825424245154025527619389044851302508930313,246373024752149877241250279604470625224541049790857,[⟨-1,1,0,6⟩,⟨-1,1,1,7⟩,⟨-1,1,2,6⟩,⟨-1,1,3,7⟩,⟨-1,1,4,7⟩,⟨-1,1,5,7⟩,⟨-1,1,6,5⟩,⟨-1,1,7,6⟩,⟨-1,1,8,6⟩,⟨-1,1,9,6⟩,⟨-1,1,10,4⟩,⟨-1,1,11,5⟩,⟨-1,1,12,5⟩]⟩,
⟨1,-1,1,0,0,[(-1,-1,0),(1,1,0),(-1,1,4)],-1,1,4,2,0,0,0,0,28223818897937168512790739906985427476315011514211870078983746524703926012830805966735008039778189638783982771303746726078491761830579922392689943433552277237036570382139650697348970299028365251737420630172558996941020843842703695230511124770921433586882652037171228503208539386759642437397002446390314721478540827954837174368317076545732067718669478107753661429137471973267735925414933951008102308780341503538009657441411829559917109625743627266163792879557525205428490,184435089739345700065527823359463886760507408992162663471404527486982995284193336674375173063041958282,[⟨-2,2,0,10⟩,⟨-2,2,1,11⟩,⟨-2,2,2,10⟩,⟨-2,2,3,11⟩,⟨-2,2,4,11⟩,⟨-2,2,5,11⟩,⟨-2,2,6,9⟩,⟨-2,2,7,10⟩,⟨-2,2,8,10⟩,⟨-2,2,9,10⟩,⟨-2,2,10,8⟩,⟨-2,2,11,9⟩,⟨-2,2,12,9⟩]⟩,
⟨0,0,0,0,0,[(0,-1,0),(0,1,0),(-1,0,1),(1,0,-1)],0,0,0,0,0,0,0,0,4444153228440853283466376098483392042652050529832747772475785426107480222911684842655446083171342309446396245595823712907618057126390169985474588893802276459533664004992622570660253320144988862973922466881354722053285757165714036632843,316707814568974591787198157004317800496268734718016,[⟨-1,0,0,4⟩,⟨-1,0,1,7⟩,⟨-1,0,2,7⟩,⟨-1,0,3,8⟩,⟨-1,0,4,5⟩,⟨-1,0,5,7⟩,⟨-1,0,6,5⟩,⟨-1,0,7,7⟩,⟨-1,0,8,5⟩,⟨-1,0,9,6⟩,⟨-1,0,10,5⟩,⟨-1,0,11,6⟩,⟨-1,0,12,6⟩]⟩,
⟨1,-1,0,0,0,[(0,-1,0),(0,1,0),(-1,0,2)],-1,0,2,1,0,0,0,0,28302877220936070523898555644237673669780802690279406335652372561103156811629575331644924392592791285523737552481035898614951114382884607444722472026709104571848680041478552289359312595995006231346291369761663931285792862232646672605839754881844758649156223813307226021343330388249199404782551152478331478907966679487471483744024486416022747327350075817735972911218918987796110540454680291423401631908182287267939186758971153471374374680882776932294662939524803267408140,237072234954980703626751143263847254051663667391109802551185234005122814532745533463729541486068990027,[⟨-2,0,0,8⟩,⟨-2,0,1,11⟩,⟨-2,0,2,11⟩,⟨-2,0,3,12⟩,⟨-2,0,4,9⟩,⟨-2,0,5,11⟩,⟨-2,0,6,9⟩,⟨-2,0,7,11⟩,⟨-2,0,8,9⟩,⟨-2,0,9,10⟩,⟨-2,0,10,9⟩,⟨-2,0,11,10⟩,⟨-2,0,12,10⟩]⟩,
⟨0,0,0,0,0,[(-1,-1,1),(1,0,1),(1,1,-1),(-1,0,-1)],0,0,0,0,0,0,0,0,4456585514083206565563854014613995282748351841500753029446905697417916114259073351495163248987610513748866846832665203476594384050125514885565244121011480812322979731392289645752308798831705607391863818653212534977915369238836649800973,422165743308696849866721661383689168215765733187853,[⟨1,-2,0,7⟩,⟨1,-2,1,8⟩,⟨1,-2,2,10⟩,⟨1,-2,3,10⟩,⟨1,-2,4,6⟩,⟨1,-2,5,7⟩,⟨1,-2,6,8⟩,⟨1,-2,7,9⟩,⟨1,-2,8,7⟩,⟨1,-2,9,8⟩,⟨1,-2,10,9⟩,⟨1,-2,11,9⟩,⟨1,-2,12,8⟩]⟩,
⟨1,0,-1,0,0,[(-1,-1,2),(1,0,1),(-1,0,-1)],-1,-1,2,1,0,0,0,0,28381935543934972535006371381489919863246593866346942592320998597501824560331578589321549258937961768535828311998541403696778920320889181311160841089163000217686123533869715349614953439112741373872151917934211156486306765600756703822188648004674447193851311666887688162605325586398641031436761951598887960099514088099603774689353730846691808150799087294304405781095042159235929275302803441854219713815903386919292366341767138746412490239158403686054267253799267906894094,315959597151310891858918152917245471438837317163461864011660691694695916688854094547970067177056354574,[⟨1,-3,0,11⟩,⟨1,-3,1,12⟩,⟨1,-3,2,14⟩,⟨1,-3,3,14⟩,⟨1,-3,4,10⟩,⟨1,-3,5,11⟩,⟨1,-3,6,12⟩,⟨1,-3,7,13⟩,⟨1,-3,8,11⟩,⟨1,-3,9,12⟩,⟨1,-3,10,13⟩,⟨1,-3,11,13⟩,⟨1,-3,12,12⟩]⟩,
⟨1,1,-1,0,0,[(1,0,2),(-1,-1,1),(1,1,-1)],1,0,2,1,0,0,0,0,28421464705434423540560279250116042959979489454380710720655311615701439948287320706635786813182746192510790058660270161020196025464260406867446410194241429576688352428482732200051326456808466103792665294755051918344586680020481137549197233250200400320273927750796722745905444229854082124335278399393727449552172857477098410713537546311606081723043004618611012040393324396064804496841511911651758744356943202409025243638007469375628189803364865274593446952793527620484367,316027954669033351045778982243320857226587806019185117589468560136841401381861461105320121090980307215,[⟨2,-3,0,11⟩,⟨2,-3,1,11⟩,⟨2,-3,2,13⟩,⟨2,-3,3,13⟩,⟨2,-3,4,10⟩,⟨2,-3,5,10⟩,⟨2,-3,6,12⟩,⟨2,-3,7,12⟩,⟨2,-3,8,11⟩,⟨2,-3,9,11⟩,⟨2,-3,10,13⟩,⟨2,-3,11,13⟩,⟨2,-3,12,12⟩]⟩,
⟨2,0,-1,1,-1,[(-1,-1,2),(1,0,2)],-1,-1,2,1,1,0,2,1,1150915222694227012995683918431689218916130372517994516854280442075258279070673272929428010874063842206870669328540525582430353264965219979331888354723843246108733795924115987095742090787003021079501435301913865816753457380808192466502792578660632769341403817008883694836142497215656273025378239778286593266704431693394914362497625996765625448308280428351498073194816216906716203042358618595102855007575514513428449308805472806468366467891646812194279972033315338775472528407796132465977191165390255465339815079635207231627706777802386318927311250898541248645542541137935483543695264174108539685426256162792897292240582776725648172187881344645568233143270335304125435044632403767728906668677672347592482165818030972474550866937174759885012806157007103773781975566984944504160136517749106374706893264913950849550787348011743968158952758545801644938983755385066676574496956954164429670098969702252113454451886743530294088426876964564566819088,176993765281734979328159686289305761209133869912673182637563137366561395798453674203368397281188767302965201167545750418216779121062358972202186586327585083535497566826821690845504412934328156031354536208,[⟨2,-4,0,15⟩,⟨2,-4,1,15⟩,⟨2,-4,2,17⟩,⟨2,-4,3,17⟩,⟨2,-4,4,14⟩,⟨2,-4,5,14⟩,⟨2,-4,6,16⟩,⟨2,-4,7,16⟩,⟨2,-4,8,15⟩,⟨2,-4,9,15⟩,⟨2,-4,10,17⟩,⟨2,-4,11,17⟩,⟨2,-4,12,16⟩]⟩,
⟨0,0,0,0,0,[(0,-1,1),(1,1,1),(0,1,-1),(-1,-1,-1)],0,0,0,0,0,0,0,0,4481450085367913129758809846875201896894826816320083767881585686459382080355631253689709095267822258710376029175434862693871828273263976515607205510152394412729054860736587716275766320950628019555013156793891179876060183084871863125265,416658754522812141776083936236920604923537527955729,[⟨2,-1,0,8⟩,⟨2,-1,1,5⟩,⟨2,-1,2,7⟩,⟨2,-1,3,6⟩,⟨2,-1,4,7⟩,⟨2,-1,5,5⟩,⟨2,-1,6,8⟩,⟨2,-1,7,6⟩,⟨2,-1,8,7⟩,⟨2,-1,9,6⟩,⟨2,-1,10,8⟩,⟨2,-1,11,7⟩,⟨2,-1,12,7⟩]⟩,
⟨1,1,-1,0,0,[(0,-1,2),(1,1,1),(-1,-1,-1)],0,-1,2,1,0,0,0,0,28540052189932776557222002855994412250178176218482015105658250670299863841747436987257845214952915742862209149579826289983758356367615259843749336276067598500935352189249401866278437816189659832697782529455147283438850569781025475636751231331917615022574501931449305359036166807086566197016798408936955140615999524356971422285485756913641019752411999324524881265662186301169703261668729417709721675947838378999807219073797042611199077906707085680621354363446775404316946,320608069578995261533369530264134879470492390895863057733273302660571354661243253575804125426869223698,[⟨3,-2,0,12⟩,⟨3,-2,1,10⟩,⟨3,-2,2,11⟩,⟨3,-2,3,10⟩,⟨3,-2,4,11⟩,⟨3,-2,5,9⟩,⟨3,-2,6,12⟩,⟨3,-2,7,11⟩,⟨3,-2,8,11⟩,⟨3,-2,9,10⟩,⟨3,-2,10,12⟩,⟨3,-2,11,12⟩,⟨3,-2,12,11⟩]⟩,
⟨1,1,0,0,0,[(1,1,2),(0,-1,1),(0,1,-1)],1,1,2,1,0,0,0,0,28579581351432227562775910724620535346911071806515783233992563688499807616467473714389141340782840052809485001146332727083098887067033165818293963907652729520949671901535353907994868644257137250709359493288790395837926238216695601655039599670679703185282550147249446711823227499738012980825315770197819933986493252321617586101197278913153131213621164001733479146641535713222696284337403738125063429178810891795936663157696789438810420518812343916243417678558726049778963,311926358616212707388984154106078093994653576902565468860863822852071048009184536465503121339108712723,[⟨3,-1,0,12⟩,⟨3,-1,1,9⟩,⟨3,-1,2,10⟩,⟨3,-1,3,9⟩,⟨3,-1,4,11⟩,⟨3,-1,5,9⟩,⟨3,-1,6,12⟩,⟨3,-1,7,10⟩,⟨3,-1,8,11⟩,⟨3,-1,9,10⟩,⟨3,-1,10,12⟩,⟨3,-1,11,11⟩,⟨3,-1,12,11⟩]⟩,
⟨2,1,-1,1,0,[(0,-1,2),(1,1,2)],0,-1,2,1,1,1,2,1,1157309196153639902204325239581457848061731260280474535368310376824600519998938428275297209115910073962148868878408995757322180966173811881354574296887565094523244923064088046189819321454456263997462915631081722586000247228512726876848021045189760714519219302625904527040785260554237970118427891639692516606842020121648692323751056299648992216598685490385598397625481800857562899098722897584927286150284343520424219518924137898299861671641172083262766205134925155252749845570852728322627500211605241759885004095189973121625876947174866020608749688809487786636214342478557756978289478176799946591680067092385351691329088875701329564191659899591780079397525751032763098958092086839792514191698298418578407281641620183684094060700426075522833541422158097167985597496824500271490541336952976754732238275886923107170214419211074664680877053345849473522046698621037095853273597802681804959818960881798884360727244306153569808067998277597598601492,174697133379290318996098471769948338850851761263855489728365024410295737718332666199900468020495429878045568881615375906517778753819918277417724924634884255798211837596581793230020431643026869082612990228,[⟨4,-2,0,16⟩,⟨4,-2,1,13⟩,⟨4,-2,2,14⟩,⟨4,-2,3,13⟩,⟨4,-2,4,15⟩,⟨4,-2,5,13⟩,⟨4,-2,6,16⟩,⟨4,-2,7,14⟩,⟨4,-2,8,15⟩,⟨4,-2,9,14⟩,⟨4,-2,10,16⟩,⟨4,-2,11,15⟩,⟨4,-2,12,15⟩]⟩,
⟨0,0,0,0,0,[(1,0,1),(0,1,1),(-1,0,-1),(0,-1,-1)],0,0,0,0,0,0,0,0,4506314656652619693953765679136408563665970038721297514674253442184217889284590960034841752617121055404283956342070540186678357183547954085676340467116374875032819130486268125828408401906153276301502961462690952098857876504184786146581,417021855261473461708441954493624095545760688431509,[⟨1,1,0,9⟩,⟨1,1,1,7⟩,⟨1,1,2,5⟩,⟨1,1,3,4⟩,⟨1,1,4,9⟩,⟨1,1,5,8⟩,⟨1,1,6,8⟩,⟨1,1,7,6⟩,⟨1,1,8,8⟩,⟨1,1,9,7⟩,⟨1,1,10,7⟩,⟨1,1,11,6⟩,⟨1,1,12,7⟩]⟩,
⟨1,1,0,0,0,[(1,0,2),(0,1,1),(0,-1,-1)],1,0,2,1,0,0,0,0,28698168835930580579437634330498904637109758570617087618995502743098184636768036129663118909360701531978265752935591310516106447980247309344829933190353343666710686722354504698691286908747007700691941629479940005703863585737382655164419310879872926890908133852364357738307597857532445969372898280634902345424744232580125656975939043938440913820020129854208925734516514352906014516066935081246427891658916115036920257771768430818804741822643033553839353566942528060807446,312131438519903058682875696443304604714601527605944903299965586422410707987843903795380012851626426774,[⟨2,1,0,13⟩,⟨2,1,1,10⟩,⟨2,1,2,9⟩,⟨2,1,3,8⟩,⟨2,1,4,13⟩,⟨2,1,5,11⟩,⟨2,1,6,12⟩,⟨2,1,7,10⟩,⟨2,1,8,12⟩,⟨2,1,9,11⟩,⟨2,1,10,11⟩,⟨2,1,11,10⟩,⟨2,1,12,11⟩]⟩,
⟨1,0,1,0,0,[(0,1,2),(1,0,1),(-1,0,-1)],0,1,2,1,0,0,0,0,28737697997430031584991542199125027733842654158650855747329815761298151870955134653067073597406530018987750755395108303175225275606577764518817858436253493785613132173884413493584411703001991147128686959017706431271182692211933412415887863943592733859047676381007094201738959218059130151743674872099624780335937664608013335851598293488785765443641341255315590148315091612738143942445836098884143048427433779921426339187163261778343505981708430095496452110007356114623767,329699940251368573952788381385415117513323842807616857771608940082998016560431395706243975447305183639,[⟨1,2,0,13⟩,⟨1,2,1,11⟩,⟨1,2,2,10⟩,⟨1,2,3,9⟩,⟨1,2,4,13⟩,⟨1,2,5,12⟩,⟨1,2,6,12⟩,⟨1,2,7,11⟩,⟨1,2,8,12⟩,⟨1,2,9,12⟩,⟨1,2,10,11⟩,⟨1,2,11,10⟩,⟨1,2,12,11⟩]⟩,
⟨2,1,0,0,1,[(1,0,2),(0,1,2)],1,0,2,1,0,1,2,1,1163703169613052791412966560731226477207332148042954553882340311573942760927203583621166407357756305717427068428277465932214008667382403783378334086065570847333825388151455289993413634450770305615389954475702759297462207737140913080849099496840140333666121842041363547685686532661234442810471385838628870697819174513666821045090950337071192142269524554144928521748980113647692517479655662858798695028448497604592976626634771842284961537072758540104334690415189226009383961263899395189664468516056513496849313325099107921240789229318421182196477696619414959233013661474587387330053968455162693982349297483674257333109704995614414058253248453547489093240657790588641926930639825436327742184889119488078824221539327769889328639620461756291466798541945541060412826392880985169441044462784073004044032128625768626055901115951912263674300157578965371722506272063735921892755162036783379996386781276587666705724259235555394071572183005257103859992,174850242172786630627752174482846534917252433192230905833264191468403020058177595045532515993266575059997839345534773507224881064269142851867087370521215213074548445979248024302830578825953498337350189464,[⟨2,2,0,17⟩,⟨2,2,1,14⟩,⟨2,2,2,13⟩,⟨2,2,3,12⟩,⟨2,2,4,17⟩,⟨2,2,5,15⟩,⟨2,2,6,16⟩,⟨2,2,7,14⟩,⟨2,2,8,16⟩,⟨2,2,9,15⟩,⟨2,2,10,15⟩,⟨2,2,11,14⟩,⟨2,2,12,15⟩]⟩,
⟨0,0,0,0,0,[(1,1,1),(-1,0,1),(-1,-1,-1),(1,0,-1)],0,0,0,0,0,0,0,0,4531179227937326258148721511397615244789232956745054008300635007503621722626733117703914151177605620452793681416979840818371037625633691204950586895981586263977623440411604783927481826828196633564695692831476451694294797861259557889305,247853080619016522690817634614230796736371361522073,[⟨-1,2,0,9⟩,⟨-1,2,1,10⟩,⟨-1,2,2,8⟩,⟨-1,2,3,8⟩,⟨-1,2,4,10⟩,⟨-1,2,5,10⟩,⟨-1,2,6,8⟩,⟨-1,2,7,9⟩,⟨-1,2,8,9⟩,⟨-1,2,9,9⟩,⟨-1,2,10,7⟩,⟨-1,2,11,8⟩,⟨-1,2,12,8⟩]⟩,
⟨1,0,1,0,0,[(1,1,2),(-1,0,1),(1,0,-1)],1,1,2,1,0,0,0,0,28856285481928384601653265805003397024041340922752160132332754815896927679308461173157023121470793865754825239173211347910058822834652070288020607846808742566792142531809510038112330827763960369626557126703807480139257003516698527939133448920104625574754410352244403606494645507468750681271304632358759783222959474192555440478981826360139942264703919785651655917833079408721872234346586539264597841495326119783071993845544343159542901710691070511108837169926463337818394,185528850312245922603689190083570137253898943233545966492229774787648226587736443415089333393299816858,[⟨-1,3,0,13⟩,⟨-1,3,1,13⟩,⟨-1,3,2,11⟩,⟨-1,3,3,11⟩,⟨-1,3,4,14⟩,⟨-1,3,5,14⟩,⟨-1,3,6,12⟩,⟨-1,3,7,12⟩,⟨-1,3,8,13⟩,⟨-1,3,9,13⟩,⟨-1,3,10,11⟩,⟨-1,3,11,11⟩,⟨-1,3,12,12⟩]⟩,
⟨1,-1,1,0,0,[(-1,0,2),(1,1,1),(-1,-1,-1)],-1,0,2,1,0,0,0,0,28895814643427835607207173673629520120774236510785928260667067834096120819744377730701050336834644911224163774184989462494191939107115421302607955928012634906347033168612503550406102439451477886684471166853558556856412092394208205817938803482112187044253236327555366556174492365994177012494608771568318352229817875479782409234300382241442168160061629393759959399995753292323370323997272106858032345002162134127437258235056401391364349718613763181342028762556495106960667,185597210224796598307965128099216734388220613673553850718948718518469658254810971430128765081249603995,[⟨-2,3,0,13⟩,⟨-2,3,1,14⟩,⟨-2,3,2,12⟩,⟨-2,3,3,12⟩,⟨-2,3,4,14⟩,⟨-2,3,5,14⟩,⟨-2,3,6,12⟩,⟨-2,3,7,13⟩,⟨-2,3,8,13⟩,⟨-2,3,9,13⟩,⟨-2,3,10,11⟩,⟨-2,3,11,12⟩,⟨-2,3,12,12⟩]⟩,
⟨2,0,1,-1,1,[(1,1,2),(-1,0,2)],1,1,2,1,-1,0,2,1,1170097143072465680621607881880995106352933035805434572396370246323285001855468738967035605599602537472705267978145936107105836368590995684853893926796019714336731939088531998018051699130309399981098456107684030474085466525464355811613095914503717402606116353057885411638964825914832187897794270424117629280503844511855228943029843830314624273439602906601947060594590693145828511863412628395978128592371313607332196260544985102812513628064713632276381243582334412059497671584015252247203270457736309338371361807722594672474093174044232423899617328949518279919978239769520946660481550088701712963522918566833580595672718640928765036446599830646535977000537594083366959715827189085187430080385332069200960903649513482111870980724207988570648472329471034360760881163698504097950162008465577136574680632542074868769852038707202398923876662825433731123628999508618136329031208844312329855701589524234244848796808553349572637658477367093350396188,103960870783994864645964938038006286507502324957888176703197573443896923265313569698335795160168295182927334955875693993923301651660315134359969934615110035054669911216453424999252004435956659115839947164,[⟨-2,4,0,17⟩,⟨-2,4,1,17⟩,⟨-2,4,2,15⟩,⟨-2,4,3,15⟩,⟨-2,4,4,18⟩,⟨-2,4,5,18⟩,⟨-2,4,6,16⟩,⟨-2,4,7,16⟩,⟨-2,4,8,17⟩,⟨-2,4,9,17⟩,⟨-2,4,10,15⟩,⟨-2,4,11,15⟩,⟨-2,4,12,16⟩]⟩,
⟨0,0,0,0,0,[(0,1,1),(-1,-1,1),(0,-1,-1),(1,1,-1)],0,0,0,0,0,0,0,0,4556043799222032822343677343658821921128498591680789108213436087391129822622578939482059692699806921359049617671462622557880609127851392637109639053352938734466970482049115056326103667304399237769301996529941553750456607780230122599709,318352203413082056574098530959788168868580678148169,[⟨-2,1,0,8⟩,⟨-2,1,1,11⟩,⟨-2,1,2,10⟩,⟨-2,1,3,11⟩,⟨-2,1,4,9⟩,⟨-2,1,5,11⟩,⟨-2,1,6,8⟩,⟨-2,1,7,10⟩,⟨-2,1,8,9⟩,⟨-2,1,9,10⟩,⟨-2,1,10,8⟩,⟨-2,1,11,9⟩,⟨-2,1,12,9⟩]⟩,
⟨1,-1,1,0,0,[(0,1,2),(-1,-1,1),(1,1,-1)],0,1,2,1,0,0,0,0,29014402127926188623868897279507889410972923274887232645670006888695342312197307244617188779635177266963183323823374520491335449552863521535222222569357690430389063708775884561931411961947835848473738438565389241892722393398377149027380035081549036668296101198715812387914689943228427659400348033896531344375461669184502305255169344945359214341520762441316660031390677132826114397187668727614285721141219566191710757011429552930278943463140501513755041261445789983734046,238302713692595159437653987173716801434273125125593470126047740866787595224185235262070245812312031306,[⟨-3,2,0,12⟩,⟨-3,2,1,15⟩,⟨-3,2,2,14⟩,⟨-3,2,3,15⟩,⟨-3,2,4,13⟩,⟨-3,2,5,15⟩,⟨-3,2,6,12⟩,⟨-3,2,7,14⟩,⟨-3,2,8,13⟩,⟨-3,2,9,14⟩,⟨-3,2,10,12⟩,⟨-3,2,11,13⟩,⟨-3,2,12,13⟩]⟩,
⟨1,-1,0,0,0,[(-1,-1,2),(0,1,1),(0,-1,-1)],-1,-1,2,1,0,0,0,0,29053931289425639629422805148134012507705818862921000774004319906894441614764976894442524026475190464675248196755099369515746329822139121589104479018333836943131064846222616727242169542415782749589031746537082357770936598214903966630168741513743358735872129509559035936979024950645511589754370499415242746271659002573040374563954962170322817551434700577292677267873210943897612041914346097821425756801719461858924274016641799247314290141266761018990398926180333558988063,238371073622462629672102674522330862560740659365811149444223945441668779744842417216857107882977255517,[⟨-3,1,0,12⟩,⟨-3,1,1,15⟩,⟨-3,1,2,14⟩,⟨-3,1,3,15⟩,⟨-3,1,4,13⟩,⟨-3,1,5,15⟩,⟨-3,1,6,12⟩,⟨-3,1,7,14⟩,⟨-3,1,8,13⟩,⟨-3,1,9,14⟩,⟨-3,1,10,12⟩,⟨-3,1,11,13⟩,⟨-3,1,12,13⟩]⟩,
⟨2,-1,1,-1,0,[(0,1,2),(-1,-1,2)],0,1,2,1,-1,-1,2,1,1176491116531878569830249203030763735498533923567914590910400181072627242783733894312904803841448769227983467528014406281997664069799587586877653715974025467147312404175899241410034081616393521503529891564128835155940921295054077358584998026977214849591567481595754477045068586129120339350623982744219342104926121903002891045726892946965586262416862912557950689264028550423189197868777439878289775913593226114228056919037303682246058467059723659119274662861488656416558250854633221875650139180126660717875459176143463955062247509879552469433935369717730620101080434221299632909806882519431171195263963518503150284668618268281435770681413679432394673017118012455025556452677286228773783131006852493468239015102296500643148062327505948414053209260138779133458519754617124783967995815715199822222134186582405549429119313470637421210854539889931400606196933412285595353549837824122613941144936714977309792229390502837651205732517267245516488992,133510867928782778919607728323619768858693719968881267964458239428515775277162124896072663082445454532627146284413342539667568736050725284324715418508220243212883818737060236602759520970758545650888720478,[⟨-4,2,0,16⟩,⟨-4,2,1,19⟩,⟨-4,2,2,18⟩,⟨-4,2,3,19⟩,⟨-4,2,4,17⟩,⟨-4,2,5,19⟩,⟨-4,2,6,16⟩,⟨-4,2,7,18⟩,⟨-4,2,8,17⟩,⟨-4,2,9,18⟩,⟨-4,2,10,16⟩,⟨-4,2,11,17⟩,⟨-4,2,12,17⟩]⟩,
⟨0,0,0,0,0,[(-1,0,1),(0,-1,1),(1,0,-1),(0,1,-1)],0,0,0,0,0,0,0,0,4580908370506739386538633175920028693149037768005575676600197312454461245329360515978394519093796988826496602676397499404577352660094792095611104173048044140051222816629424377242961981234084260482423585116747332043393837607628412716321,318717626328556128096847239838646029878762339573825,[⟨-1,-1,0,7⟩,⟨-1,-1,1,10⟩,⟨-1,-1,2,11⟩,⟨-1,-1,3,12⟩,⟨-1,-1,4,7⟩,⟨-1,-1,5,9⟩,⟨-1,-1,6,8⟩,⟨-1,-1,7,10⟩,⟨-1,-1,8,8⟩,⟨-1,-1,9,9⟩,⟨-1,-1,10,9⟩,⟨-1,-1,11,10⟩,⟨-1,-1,12,9⟩]⟩,
⟨1,-1,0,0,0,[(-1,0,2),(0,-1,1),(0,1,-1)],-1,0,2,1,0,0,0,0,29172518773923992646084528754012381797904505627022305159007258961493710049039315259202234001875234170102021742721500995577548784482596764660351360547088721381217050129607080755253379046940273648457921272254450499567214781364645044287276658767651662762027476976226930732104840208726775440843849020861435027311250735384086108663636258136695045576375784758746628784091464284674170574645323786824174425753948377521433697067547410840726485521201539524605996296691779367110946,238576153412065073586993204491465926161696844950657224429782073000155660338417711517088161859994665057,[⟨-2,-1,0,11⟩,⟨-2,-1,1,14⟩,⟨-2,-1,2,15⟩,⟨-2,-1,3,16⟩,⟨-2,-1,4,11⟩,⟨-2,-1,5,13⟩,⟨-2,-1,6,12⟩,⟨-2,-1,7,14⟩,⟨-2,-1,8,12⟩,⟨-2,-1,9,13⟩,⟨-2,-1,10,13⟩,⟨-2,-1,11,14⟩,⟨-2,-1,12,13⟩]⟩,
⟨1,0,-1,0,0,[(0,-1,2),(-1,0,1),(1,0,-1)],0,-1,2,1,0,0,0,0,29212047935423443651638436622638504894637401215056073287341571979693255058593871752999929998194174743026481894939158122474766281913418592117624123351830271698206076458866441023268409449936796417001531956639161535945115069826545733789486636399723142286595412071636496406559097259209428127482328721935418462471802271029070698633730234558875445600655500657130767278791474088643640804537343305081419847402111857624376687518147679784343602683977871486512404087954342587698467,238644513341932544109840153651536993317053994428658526149442009482703293981736272712463231852147654722,[⟨-1,-2,0,11⟩,⟨-1,-2,1,14⟩,⟨-1,-2,2,15⟩,⟨-1,-2,3,16⟩,⟨-1,-2,4,11⟩,⟨-1,-2,5,13⟩,⟨-1,-2,6,12⟩,⟨-1,-2,7,14⟩,⟨-1,-2,8,12⟩,⟨-1,-2,9,13⟩,⟨-1,-2,10,13⟩,⟨-1,-2,11,14⟩,⟨-1,-2,12,13⟩]⟩,
⟨2,-1,0,0,-1,[(-1,0,2),(0,-1,2)],-1,0,2,1,0,-1,2,1,1182885089991291459038890524180532364644134811330394609424430115821969483711999049658774002083295000983261667077882876456889491771008179489450687300613872010161636121360952205704525343368304480079404961542636610627585133278270384852781320979950132904016091013761810386450594348047677103519959197477888877469257097446567809667668609450277285720129748016090638964018996649457432245465103411078094883665033877844211817287730708414365814937122778319715575652785153355737449350234165114673107951718182883257091825565395535770206422422537387093338420320172948530051506601380588952371760588904226145448147843048122729486805868061813682104920123998282980179859113506940486307340576817065873919213909058727411056591235506237988913215126123022476794808324712278479380707472746477442562307681203553216406266902667311836015788737228907325013058850770604510951911948757350616634099280722089146091561793411907923313950067175694577579034983023394886553892,133663976722279089463358021291852154080722640982644816563076639310050684781966612300525131911461616737534578983721592642408814542388676520363935456807996655807673314282244450438964633042083425792247496803,[⟨-2,-2,0,15⟩,⟨-2,-2,1,18⟩,⟨-2,-2,2,19⟩,⟨-2,-2,3,20⟩,⟨-2,-2,4,15⟩,⟨-2,-2,5,17⟩,⟨-2,-2,6,16⟩,⟨-2,-2,7,18⟩,⟨-2,-2,8,16⟩,⟨-2,-2,9,17⟩,⟨-2,-2,10,17⟩,⟨-2,-2,11,18⟩,⟨-2,-2,12,17⟩]⟩]

def cfg : GalCert.Cfg 13 := ⟨adj, (0, 0, 6), 4, regsData, 0, 6⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hc : cfg.check = true := by decide +kernel

theorem hV : cfg.vbound 20 = true := by decide +kernel

theorem hball : ∀ n, ball n = GalCert.ball cfg.adj cfg.x0 n
  | 0 => rfl
  | n + 1 => by rw [ball, GalCert.ball, hball n]; rfl

theorem ha (n : ℕ) (hn : 1 ≤ n) : a n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a, hball, hball]
  exact GalCert.Cfg.card_step hc k

theorem hrec : ∀ k, (([(1, 17), (-2, 13), (1, 9)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide) (by decide +kernel)

theorem hgfw : ∀ n < 20 + 2 * cfg.L, ((GalCert.csOf [1, 0, 0, 0, -2, 0, 0, 0, 1] 17).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 := by
  decide +kernel

theorem hsmall : ∀ n < 17, GalCert.conv a [1, 0, 0, 0, -2, 0, 0, 0, 1] n = ([1, 5, 7, 13, 15, 16, 11, 8, 4, 1, 0, 1, 0, 0, -2, 0, -2] : List ℤ).getD n 0 := by
  have e : a = fun n => if n = 0 then 1 else (cfg.A n : ℤ) := by
    funext n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rfl
    · rw [if_neg (by omega)]; exact ha n h
  rw [e]
  decide +kernel

end P314324

open PowerSeries OMA.S_oeis_a314324 in
theorem OMA.solution : type_of% @OMA.S_oeis_a314324.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 17 := ⟨n - 17, by omega⟩
    have h := P314324.hrec k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    rw [show k + 17 - 4 = k + 13 by omega,
      show k + 17 - 8 = k + 9 by omega,
      P314324.ha (k + 17) (by omega),
      P314324.ha (k + 13) (by omega),
      P314324.ha (k + 9) (by omega)]
    linarith
  · have hD : (X^8 - 2*X^4 + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 0, 0, 0, -2, 0, 0, 0, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : (-2*X^16 - 2*X^14 + X^11 + X^9 + 4*X^8 + 8*X^7 + 11*X^6 + 16*X^5 + 15*X^4 + 13*X^3 + 7*X^2 + 5*X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 5, 7, 13, 15, 16, 11, 8, 4, 1, 0, 1, 0, 0, -2, 0, -2] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from P314324.hc P314324.hV a P314324.ha _ _ 17 (by decide) (by decide) P314324.hgfw P314324.hsmall
