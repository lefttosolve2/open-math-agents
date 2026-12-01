import OMAStatements.S_oeis_a316317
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
  let pk := Nat.land (Nat.shiftRight R.outN (Nat.mul 11
    (Nat.add (Nat.mul (Nat.add (Nat.mul b 4) e) (ncases R.kind)) c))) 2047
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

namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

theorem lin_const (hc : C.check = true) {V : ℕ} (hV : C.vbound V = true) (cs : List (ℤ × ℕ))
    (κ : ℤ) (hs : ∀ p ∈ cs, 1 ≤ p.2)
    (hw : ∀ n < V + 2 * C.L, (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = κ) :
    ∀ n, (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = κ := by
  have F := facts C hc
  intro n
  have key := zero_of_window (g := fun n => (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum - κ)
    (L := C.L) (N := V) F.Lpos (fun n hn => by
      have := lin_rec hc hV cs hs n hn
      linarith) (fun n _ h2 => by rw [hw n h2]; ring)
  rcases Nat.lt_or_ge n (V + 2 * C.L) with h | h
  · exact hw n h
  · have := key n (by omega)
    linarith

theorem closed_of_window (hc : C.check = true) {V : ℕ} (hV : C.vbound V = true) (c : ℕ → ℤ)
    (n1 : ℕ) (hn1 : 1 ≤ n1) (hcrec : ∀ n, n1 ≤ n → c (n + 2 * C.L) + c n = 2 * c (n + C.L))
    (hw : ∀ n < V + 2 * C.L, (C.A (n + n1) : ℤ) = c (n + n1)) :
    ∀ n, (C.A (n + n1) : ℤ) = c (n + n1) := by
  have F := facts C hc
  intro n
  have key := zero_of_window (g := fun n => (C.A (n + n1) : ℤ) - c (n + n1))
    (L := C.L) (N := V) F.Lpos (fun n hn => by
      have h2 := A_rec hc (vbound_spec hV) (n := n + n1) (by omega)
      have h3 : (C.A (n + n1 + 2 * C.L) : ℤ) + C.A (n + n1) = 2 * C.A (n + n1 + C.L) := by
        exact_mod_cast h2
      have h4 := hcrec (n + n1) (by omega)
      rw [show n + 2 * C.L + n1 = n + n1 + 2 * C.L by omega,
        show n + C.L + n1 = n + n1 + C.L by omega]
      linarith) (fun n _ h2 => by rw [hw n h2]; ring)
  rcases Nat.lt_or_ge n (V + 2 * C.L) with h | h
  · exact hw n h
  · have := key n (by omega)
    linarith

end Cfg
end GalCert


namespace P316317
open OMA.S_oeis_a316317

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 5) := [
⟨0,0,0,0,0,[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)],0,0,0,0,0,0,0,0,2429241436585842794793725555205981902275543763255564578209889,18592020485650776096,[⟨0,0,0,1⟩,⟨0,0,1,0⟩,⟨0,0,2,1⟩,⟨0,0,3,2⟩,⟨0,0,4,1⟩]⟩,
⟨1,-3,-3,0,0,[(1,-1,0),(-1,1,0),(-1,-1,2)],-1,-1,2,6,0,0,0,0,3881305523198410304190726967454185644745185695323564315789636203399103818452387249468933739356407746294211804903747843757007475272788454683527334854661266511472708797724246773564656831388931243585018532486355841366973069450452676203686028152653269511057335334158337621109908960966193500662761489254847024136811553884473196799846168342162853523250842277191514710543234346029307279424488999169,758889074712064389268491818540096423004215637566659020156426663584935320807222339326150189670172803736496839688724513,[⟨-1,-1,0,5⟩,⟨-1,-1,1,4⟩,⟨-1,-1,2,3⟩,⟨-1,-1,3,2⟩,⟨-1,-1,4,3⟩,⟨-2,-2,0,9⟩,⟨-2,-2,1,8⟩,⟨-2,-2,2,7⟩,⟨-2,-2,3,6⟩,⟨-2,-2,4,7⟩,⟨-3,-3,0,13⟩,⟨-3,-3,1,12⟩,⟨-3,-3,2,11⟩,⟨-3,-3,3,10⟩,⟨-3,-3,4,11⟩]⟩,
⟨1,0,-4,0,0,[(1,0,0),(-1,0,0),(0,-1,1)],0,-1,1,4,0,0,0,0,2437084431530551977177134401413142282872795896466290978015306081513537372934633964628939180249160868095536106721391366101022091729447277312276165020106596494839119878076149283452207215655397336962111928227514794130086341616515506696490372195638234491293087690313368834224346742352908047835291356522850191020346996686598217509028043047574836387106086498491306233580828279579630169450105676763855856481412448795854722622888697373399367006770981481576427264147606429364918705012820545073321058537052352852754884167419469385545,1851341465170342457585778735587445732826172105625509292701221935978565467009843830335456978903217389612077131268272683218655709983054236226177976327899525185,[⟨0,-1,0,4⟩,⟨0,-1,1,3⟩,⟨0,-1,2,4⟩,⟨0,-1,3,3⟩,⟨0,-1,4,2⟩,⟨0,-2,0,7⟩,⟨0,-2,1,6⟩,⟨0,-2,2,7⟩,⟨0,-2,3,6⟩,⟨0,-2,4,5⟩,⟨0,-3,0,10⟩,⟨0,-3,1,9⟩,⟨0,-3,2,10⟩,⟨0,-3,3,9⟩,⟨0,-3,4,8⟩,⟨0,-4,0,13⟩,⟨0,-4,1,12⟩,⟨0,-4,2,13⟩,⟨0,-4,3,12⟩,⟨0,-4,4,11⟩]⟩,
⟨1,3,-3,0,0,[(1,1,0),(-1,-1,0),(1,-1,2)],1,-1,2,6,0,0,0,0,455840375603961812739468634666003699777481655859892727337942506145175419392300837531549817481271152811962603840647397488679126804758073036457269600914029188957549811552796272890639502635803188586086385505941808255322397444038063064429630948770822174662421315284561952759906737518212447639332449015394742700949143785050214977065557368008301439927817678781800051056035963398477273975267610882,1313663167101135747022680265311017430263693326636899296899947325579066245401077050528467910241820431396359056061190210,[⟨1,-1,0,5⟩,⟨1,-1,1,4⟩,⟨1,-1,2,5⟩,⟨1,-1,3,4⟩,⟨1,-1,4,3⟩,⟨2,-2,0,9⟩,⟨2,-2,1,8⟩,⟨2,-2,2,9⟩,⟨2,-2,3,8⟩,⟨2,-2,4,7⟩,⟨3,-3,0,13⟩,⟨3,-3,1,12⟩,⟨3,-3,2,13⟩,⟨3,-3,3,12⟩,⟨3,-3,4,11⟩]⟩,
⟨1,4,0,0,0,[(0,1,0),(0,-1,0),(1,0,1)],1,0,1,4,0,0,0,0,3723743366974671612517118821620289664911611474610496094062375215320330572523292870098274227903377366350038228506277528128492884298571485621333168740643089716860783441587863211755135725818849029164068858197928567129798865849958093658655338691291407138598005898406710252030569333094085927805346763394604337266760220283751190688200080277969546678967306355379551543198165756064211505357813329117146862725227990254397110445272901300535746476949967075363567626441178781717374565808583090923875527629908301919530022036699365529698,1932636222823755564599094120642310406846798351807106914190147277569394655722186184259638324962131172842420983848954111113296097029655966340756885491808301120,[⟨1,0,0,2⟩,⟨1,0,1,3⟩,⟨1,0,2,4⟩,⟨1,0,3,5⟩,⟨1,0,4,4⟩,⟨2,0,0,5⟩,⟨2,0,1,6⟩,⟨2,0,2,7⟩,⟨2,0,3,8⟩,⟨2,0,4,7⟩,⟨3,0,0,8⟩,⟨3,0,1,9⟩,⟨3,0,2,10⟩,⟨3,0,3,11⟩,⟨3,0,4,10⟩,⟨4,0,0,11⟩,⟨4,0,1,12⟩,⟨4,0,2,13⟩,⟨4,0,3,14⟩,⟨4,0,4,13⟩]⟩,
⟨1,3,3,0,0,[(-1,1,0),(1,-1,0),(1,1,2)],1,1,2,6,0,0,0,0,3446791269503228371451662236575576251367785821507382747143400970396595881818460071617668825662750498686406991297962068018963885161223496010430572445769756233826988646570883675640633416012978045297028579719525392744456750812138943009325231863946635383088355018840894958872529034354596539731266316334790832353618501065479080193613594343467840865990498841112407160378687460465919414145876043872,1370926196333569265266162809032907047835368909419901203724452600215492266700546632396557239177894909622532665100251232,[⟨1,1,0,3⟩,⟨1,1,1,4⟩,⟨1,1,2,5⟩,⟨1,1,3,6⟩,⟨1,1,4,5⟩,⟨2,2,0,7⟩,⟨2,2,1,8⟩,⟨2,2,2,9⟩,⟨2,2,3,10⟩,⟨2,2,4,9⟩,⟨3,3,0,11⟩,⟨3,3,1,12⟩,⟨3,3,2,13⟩,⟨3,3,3,14⟩,⟨3,3,4,13⟩]⟩,
⟨1,0,4,0,0,[(-1,0,0),(1,0,0),(0,1,1)],0,1,1,4,0,0,0,0,45412541925554139458072787429165481892144566146783675185575293164893949151398067815136854223542347756193266047539366186535652523831603704874488993446032094237717852249110005411576547010681294942643935397483175749317103782838696177836958266865094536104564190617364986517392773199993426480717815390053556261340724136927417339174227107611280136009100034744949111049768017839561157411836240498386720204134044938324694722607512065655748358539930423129337391811003808487375161894221095425318666003725111889435195784864189476968,1933474313125321992350892667925825374544532710023383559867137477607017265328416004765632569893887052170683006444614066997663174297617154556448216297053212800,[⟨0,1,0,2⟩,⟨0,1,1,3⟩,⟨0,1,2,4⟩,⟨0,1,3,5⟩,⟨0,1,4,4⟩,⟨0,2,0,5⟩,⟨0,2,1,6⟩,⟨0,2,2,7⟩,⟨0,2,3,8⟩,⟨0,2,4,7⟩,⟨0,3,0,8⟩,⟨0,3,1,9⟩,⟨0,3,2,10⟩,⟨0,3,3,11⟩,⟨0,3,4,10⟩,⟨0,4,0,11⟩,⟨0,4,1,12⟩,⟨0,4,2,13⟩,⟨0,4,3,14⟩,⟨0,4,4,13⟩]⟩,
⟨1,-3,3,0,0,[(-1,-1,0),(1,1,0),(-1,1,2)],-1,1,2,6,0,0,0,0,37320511708930395289552519608159528122270114973584547957435758381362752396422878924839591859458556770787242896542533966492683734486932372340215741034403408187342226516454597225526646059898865666954702956017532821585220290019342391227452777150617900427206833969347011710643557556472778639138812525272313365274596193798739158024969526856604259672972157595358527867759719774149944539436841224,1371541927842925712405742013240379249763314984011050436828363671600584957431724668822480630516663714454244594182910088,[⟨-1,1,0,5⟩,⟨-1,1,1,4⟩,⟨-1,1,2,3⟩,⟨-1,1,3,4⟩,⟨-1,1,4,5⟩,⟨-2,2,0,9⟩,⟨-2,2,1,8⟩,⟨-2,2,2,7⟩,⟨-2,2,3,8⟩,⟨-2,2,4,9⟩,⟨-3,3,0,13⟩,⟨-3,3,1,12⟩,⟨-3,3,2,11⟩,⟨-3,3,3,12⟩,⟨-3,3,4,13⟩]⟩,
⟨1,-4,0,0,0,[(0,-1,0),(0,1,0),(-1,0,1)],-1,0,1,4,0,0,0,0,7379368456994820801643827506864519208900420157583596011131113361180952491160600024257478127172892398298517635342784081191543177546825667734712706689865558044983130676773342958667657272191166618072317588734507354685303758230898980597190202613754132797165804098068596202965424129885322225059996804574016876361242645203339528152356490759830646563564938522172626004692947815281713538982486820170656327772115753962853986523847433197935835071181741663521278575519685107487502091192539586905899845831220462332925227310594391705424,1934312403426888402237713780802802252860197324778982889774441642398176266603904190682723208572206714870602175951934113639381980363379065152619700004398174337,[⟨-1,0,0,4⟩,⟨-1,0,1,3⟩,⟨-1,0,2,2⟩,⟨-1,0,3,3⟩,⟨-1,0,4,4⟩,⟨-2,0,0,7⟩,⟨-2,0,1,6⟩,⟨-2,0,2,5⟩,⟨-2,0,3,6⟩,⟨-2,0,4,7⟩,⟨-3,0,0,10⟩,⟨-3,0,1,9⟩,⟨-3,0,2,8⟩,⟨-3,0,3,9⟩,⟨-3,0,4,10⟩,⟨-4,0,0,13⟩,⟨-4,0,1,12⟩,⟨-4,0,2,11⟩,⟨-4,0,3,12⟩,⟨-4,0,4,13⟩]⟩,
⟨2,-3,-3,0,-4,[(-4,0,1),(3,-3,1)],-4,0,1,12,3,-3,1,12,2695065804385680444123219910601489805855093192974643859061968698206430538659000819740382479997854819241597488497563835688437246868202151501336405587744418301238790374785241544948898152221959646146967359535678653847703489376481167141878968514541911388420124623574233619535006669709754510329550694130618490201826691731327709738771397046200578459864287711480615589552204383865513415646895013213811803538425713240262774379881469592092221657778058394792155110341513789354700137431704587238468631939919227036056159014860200932918950470550849291841001485280996015545637784901235481302067611051046749530531234342270944616190002828857951802036074959601696698809253558380794880825115421352226717595325874502138425147261895129753039298728339531160169621135874061505425253992094990962835783570459325136578187215407108401287894972593566991774090863816058963547608092451481325874675042841322442448403205756781514164563426993872715332489494304127314627381202846753356904690298068853855315592124099951117942183002879318046984155570201018431014946953680228601586806707175008304905120155431095753103229683459406953570049178132258687022238641111947194004031913051779982725439319274384077074937489492774575412268044017555437350023207420616586601529596710676175586731721274534004145883304944279621589124210066255712606697726764360926715960645945293441756255811943609799004994666687615734400393450003980391396471979496719548455021208508905515084081430368975911172303860377155926599337271405461666183649507392646360502339008236387053530969596499823435023685457302852199994125335266987051073462945337824110156298503254257211175346088303690542447259266328894976651118044908792036460664369606609156093916016017404796196519976427009434867222515134089660303373002553073030273292817880486811904731244813530630298720899910689033933169571563367442069526758679667262259133703242700368662045249610747011316959248052228185739901149362271043845646290616596416531151949720108448635912809973429885595603049017450112272072459945338256992531979051473408975007663954594891481696968484997352365556782364446331360628836945163591000453178924877588432152176942363219424803337974222245292687950375042246204970449594890845398209693244624908956312209344737282684193925207601726799378541288899385907670335792958456981470347587059690974411657005008478667956926070539341752349777110888769788570372529873360439661407052469052753454131193004718209579682186064947341111367749522875372138619946004675479297464602565992472850279097707713733938062959918984404447658261843870351583835997861888901963514701852990382985428938998516495799072768087678438835886908154954068937558237715694670639910408616820961201934028532482778380237871526754729286651246599008530842280222692170354124400531663887928068681648861173019608161407564648609298249064141854561809455254126490820688147033498167798202609497157811553864709721312677150424877105864302043581747953070586630530077392303863335678897750767902465373957811711303785154512001307774246569457721962892826726167519274324018796685643570581155226667496592832082560877651112859661180526571943436211062347180439658877490316749767101266136940760430396958021476172060550647759884109172073,781194889636684504828254660818527035673953820153484728336660837520326758573030348971600926498227880305687318013505170659256655494676690135988002562845405731846415117660315724541590373555599642088221596841295153183367823370945750370142156189694377239101932916119377583620604976046677757195902425951853604498757198746028314036253473668498774411584969668588949835884303900879595628315888753816594816281226660476493966022323911437505837923108374283148595296334576751560444991533636350140504410363322202666444897725411234393366100826894973000670980243125204537015353244145388280124088863778218309864954994353256012993631349874650838949679192481420482665604776390260429631016631805997696121383676909984875799263836731819710463894575875592142759817686452502730612470955780927379282346856533665344971704601957120525236127393699782080277866808934188853322161439414035935685782073075841055965994965206058292900539638523975533899095314009986139239913,[⟨-3,-7,0,25⟩,⟨-3,-7,1,24⟩,⟨-3,-7,2,23⟩,⟨-3,-7,3,22⟩,⟨-3,-7,4,23⟩,⟨-3,-6,0,22⟩,⟨-3,-6,1,21⟩,⟨-3,-6,2,20⟩,⟨-3,-6,3,19⟩,⟨-3,-6,4,20⟩,⟨-3,-5,0,19⟩,⟨-3,-5,1,18⟩,⟨-3,-5,2,17⟩,⟨-3,-5,3,16⟩,⟨-3,-5,4,17⟩,⟨-3,-4,0,16⟩,⟨-3,-4,1,15⟩,⟨-3,-4,2,14⟩,⟨-3,-4,3,13⟩,⟨-3,-4,4,14⟩,⟨-2,-6,0,21⟩,⟨-2,-6,1,20⟩,⟨-2,-6,2,19⟩,⟨-2,-6,3,18⟩,⟨-2,-6,4,19⟩,⟨-2,-5,0,18⟩,⟨-2,-5,1,17⟩,⟨-2,-5,2,16⟩,⟨-2,-5,3,15⟩,⟨-2,-5,4,16⟩,⟨-2,-4,0,15⟩,⟨-2,-4,1,14⟩,⟨-2,-4,2,13⟩,⟨-2,-4,3,12⟩,⟨-2,-4,4,13⟩,⟨-2,-3,0,12⟩,⟨-2,-3,1,11⟩,⟨-2,-3,2,10⟩,⟨-2,-3,3,9⟩,⟨-2,-3,4,10⟩,⟨-1,-5,0,17⟩,⟨-1,-5,1,16⟩,⟨-1,-5,2,15⟩,⟨-1,-5,3,14⟩,⟨-1,-5,4,15⟩,⟨-1,-4,0,14⟩,⟨-1,-4,1,13⟩,⟨-1,-4,2,12⟩,⟨-1,-4,3,11⟩,⟨-1,-4,4,12⟩,⟨-1,-3,0,11⟩,⟨-1,-3,1,10⟩,⟨-1,-3,2,9⟩,⟨-1,-3,3,8⟩,⟨-1,-3,4,9⟩,⟨-1,-2,0,8⟩,⟨-1,-2,1,7⟩,⟨-1,-2,2,6⟩,⟨-1,-2,3,5⟩,⟨-1,-2,4,6⟩]⟩,
⟨2,0,-4,3,-3,[(-3,-3,1),(4,0,1)],-3,-3,1,12,4,0,1,12,2696170529794842040074058169780552106367341233199440436392427356860043936988958984776964043195286797836500770030996347939556785556125248246914840202146504720489591243247636512527289164058862026737099920829387104063908318759381522010227213637165632150766482491110287358711226597705791903998010453271001259171504243871659247042301419987951253347406304136994510598634610847067666537184103407791312083473345434376696122011444995560704253970744174441857128209722120177198721112459768014556100767585168732052138948306154926232983389654750236442320074246125224154374970660923137807877166674636791813707505289500034059956390884760264320442797782128288467475876042936692185917376179276952993960582226929075632396343974242222491725691143568178903490516854257590306160741805131314102258591446608696464960428430731777802316728723867779277472093400294764601786113228205109540564016561705615361727438316940970364753890265556383941171266244739899597964758659890300346626667411164650346298811279464073719236973968607222650557940922222458005756367391934629922350304943651099708747143876060942064210843724080913454044305774838956866908650320571362215516739279352076823898431456591636286725019780790738086049257832900972376749185812368595858818587194165007212073657017852663614930438079473178340225260172345531641968993218455852361267670784261964026004515447436423871794397607147319421055328678443800869371405293156361037448711513583650501630801197076126554199088392510831371732065335354179123282308278439989767857934041261763755337040676982624037217036667389271653163220230054499005363566742758420097234672615120870428887003685972063376594571563072032174342842125054610347531254350913082746052819364104408284976863733456786966273531495010125330548743862691763873608977170877122317082615275442219616707847716180814344227693080714323487743161988300275420730360855610981147705114388248995765013382919485113963824936777647312851065150165226296234114701425461450019060621084766017225918326980491993409004945041517856285283910897088318339498778675274915901177540774548785769340797963159410155606188873307453719833938019682989717902207847358646409567328533492639321258132563091826074002047130180732564118103030730184465786100809775946895995106577184351645273400152070188075994292390281016759813822733487145452288241483083166290000782069136751746137536250227978141043844860935844770400761266262312525688000722685654439530155396634805147368342630744505116775757368646910134982308327626719562852374589237941581863980063717848975473198965900407314048760105191688956767737616961848522871604544002864488359916679891464213908186223791875015280515884402636830113804442215922407159591379376153019529829867391327306804534464463763623277957890976689656894419925168180858732062624523143978901771583067123812243959833097774855633364695734403538792739087706255166267028651209828692672266397188298933880502378581389410252908946840555275233723700641531870010476237818479167048536939322870252398029903928152603930639263297996954400890497459671800324059902336149636885758557228508891522329947586016006331553734409544456143894936989708021283045226261142977967717062898367852041320344273400459709691472109900034,1075242390247206105147587105262574138653451708595687204430168144971651116163425956068408888915230677746035420103118618576180389462159677575698201900827425865503482876766559353315437752421370926781183090159350763889413618339855865108964569852285867476016859103937930674787554017994108666765166725181452634859138574195556396088665432876385818088442166861486821329526250269994334128454529568294978255262310621834800533407622890571180942062712431238672252819380379482731519011480441794924399018600028164397945723850553878758475291098329040268934532093740738883279197823749634724120104314249916439283520690497136053835231615387938927854910066535620309610213372386018767645127629155421227674600054980944284646380891476128454830002863325849142829547627536410234053750621614980247069963862011765391568275831569504118333208757169074431589927895319412772698649277443628493086519838385378347515533841554380511961253095793062175955849627122475142238274,[⟨1,-5,0,17⟩,⟨1,-5,1,16⟩,⟨1,-5,2,17⟩,⟨1,-5,3,16⟩,⟨1,-5,4,15⟩,⟨1,-4,0,14⟩,⟨1,-4,1,13⟩,⟨1,-4,2,14⟩,⟨1,-4,3,13⟩,⟨1,-4,4,12⟩,⟨1,-3,0,11⟩,⟨1,-3,1,10⟩,⟨1,-3,2,11⟩,⟨1,-3,3,10⟩,⟨1,-3,4,9⟩,⟨1,-2,0,8⟩,⟨1,-2,1,7⟩,⟨1,-2,2,8⟩,⟨1,-2,3,7⟩,⟨1,-2,4,6⟩,⟨2,-6,0,21⟩,⟨2,-6,1,20⟩,⟨2,-6,2,21⟩,⟨2,-6,3,20⟩,⟨2,-6,4,19⟩,⟨2,-5,0,18⟩,⟨2,-5,1,17⟩,⟨2,-5,2,18⟩,⟨2,-5,3,17⟩,⟨2,-5,4,16⟩,⟨2,-4,0,15⟩,⟨2,-4,1,14⟩,⟨2,-4,2,15⟩,⟨2,-4,3,14⟩,⟨2,-4,4,13⟩,⟨2,-3,0,12⟩,⟨2,-3,1,11⟩,⟨2,-3,2,12⟩,⟨2,-3,3,11⟩,⟨2,-3,4,10⟩,⟨3,-7,0,25⟩,⟨3,-7,1,24⟩,⟨3,-7,2,25⟩,⟨3,-7,3,24⟩,⟨3,-7,4,23⟩,⟨3,-6,0,22⟩,⟨3,-6,1,21⟩,⟨3,-6,2,22⟩,⟨3,-6,3,21⟩,⟨3,-6,4,20⟩,⟨3,-5,0,19⟩,⟨3,-5,1,18⟩,⟨3,-5,2,19⟩,⟨3,-5,3,18⟩,⟨3,-5,4,17⟩,⟨3,-4,0,16⟩,⟨3,-4,1,15⟩,⟨3,-4,2,16⟩,⟨3,-4,3,15⟩,⟨3,-4,4,14⟩]⟩,
⟨2,3,-3,4,0,[(0,-4,1),(3,3,1)],0,-4,1,12,3,3,1,12,357530149217727342418337458556781291700423806117378838283311788120885410521455372767920553842351011571929328514829211930293598226262162379232288345903246033884422486205602651378456019769953651832999268009986555382211547005354475588144559087970497580358901089637231111652773295532965733747118856762203683168203599049709299938559769428737653790525410678182881798303370473733212334102653681073321560164170015507055620354878921397881798200498063163087679708025858084334468796643073930382845781610980933950068985338161995629899516680600789426999648691250742249627027711654303780101136107427696398328330735446172993515487458553466686863769274196404391623921753779414708002592045274768346813999062894857161007969593267044271125301956383844489221959130970595980550694519806175327985433656828636047381670083072419892010625722327733625443430839986537965507535102990347783450110834611090532474237224971019353776214431644433885823861358488224530637438780632762092514253807537134184929658356599862333285446699973927575577173981830717285162512740397683813727976427400852221890460423146862834682562851844985899767754977679271543133498595365864645933757226663393006367861895324282913304542691624362115816733643505817617805410673334263322791964684279241994541024986653108094288973238525465363144083256422138173757560247898982926689726360753157263732727950340657767205238041597755119228273250148553521200527911336778200575132738837497235325086765048491228922306590536926865414390786764029777936479393419807933158735292103260132913321771506996692143853401412430933739863767558396460313570861575919180225750324025921506033500541975284470922133827133191984949895420443275841743271955258902776829487176212073795062823000872713783795865410673114399602638039031907836567327503882035398630868193072842197581640813975308187641131533146503811821704434163266171407083336643960374876999969167518789312371014482261050587922596743519335944933220474747103789638383662962973608254501155119622921305547860572330738983537507866657476965036741467043347311934533666270562718152059334087682396445369739928885803215059067974766117887483912364349333889977453342612297482656502331023757711887028473473472604795124407921328044703729702467402351468868070098400433552874847020504603985928030942718304215886472166262288273110691692047746409956306092395498432371646537504728343510581127062872233934492458979057352186029704943188168543073784185977365983150986127025122103511135305175274896420700587063660084788675158003228018618749259998755769795174398480585102056596626034970246647228076788818391558309999980405289964193984890367055845579728878330973539989613474687387121375006842744044248489835670484741465697112380446506095454487513426338516388627152763497724354492243417939455415781103891580304026104457048850880249410578474088316160379564663110434399849634463675996696144264904658082682351466139394336566445340082750646484834951916514322695163448928768341864772082947267837630652084404014899734179682567317444429063005137557582150388678861296978668610405866363087739032171798303603894349548843556194887296861832432157930224156619950442133346512761053565307349653047428687323544056356389108710771615184605770,851867772573404900144344573782978501059002864605980389032132333715304971701166220457655641857767157694755835856030311037485718697362534493796279386124508713102778787842166727182403327223704379457712599435565030326310474918016771167731055098215700792269811495195946159472586446752795786150441513468012137244388899837528865196369219712686020467477413867206730530951026702995192927425566496117919190296436499382387119890364969188144203098491924335254792030709081670496761254182339890546171215580366755707911605127286077814473812181245746026655352893141506043934520490794473678418874243160986473416805108630193125749148943303004361347147112962460571670150615901707503856398919071328107936844829910964857917791466271544985905545258747915800146501576577194157424418246159575704633759534754723925209680897731926945189269083692678039610283814183084256900150383767058517659819916240497981377339853375708434453008734152034212869927203182023002320963,[⟨2,-1,0,6⟩,⟨2,-1,1,7⟩,⟨2,-1,2,8⟩,⟨2,-1,3,7⟩,⟨2,-1,4,6⟩,⟨3,-2,0,10⟩,⟨3,-2,1,11⟩,⟨3,-2,2,12⟩,⟨3,-2,3,11⟩,⟨3,-2,4,10⟩,⟨3,-1,0,9⟩,⟨3,-1,1,10⟩,⟨3,-1,2,11⟩,⟨3,-1,3,10⟩,⟨3,-1,4,9⟩,⟨4,-3,0,14⟩,⟨4,-3,1,15⟩,⟨4,-3,2,16⟩,⟨4,-3,3,15⟩,⟨4,-3,4,14⟩,⟨4,-2,0,13⟩,⟨4,-2,1,14⟩,⟨4,-2,2,15⟩,⟨4,-2,3,14⟩,⟨4,-2,4,13⟩,⟨4,-1,0,12⟩,⟨4,-1,1,13⟩,⟨4,-1,2,14⟩,⟨4,-1,3,13⟩,⟨4,-1,4,12⟩,⟨5,-3,0,17⟩,⟨5,-3,1,18⟩,⟨5,-3,2,19⟩,⟨5,-3,3,18⟩,⟨5,-3,4,17⟩,⟨5,-2,0,16⟩,⟨5,-2,1,17⟩,⟨5,-2,2,18⟩,⟨5,-2,3,17⟩,⟨5,-2,4,16⟩,⟨5,-1,0,15⟩,⟨5,-1,1,16⟩,⟨5,-1,2,17⟩,⟨5,-1,3,16⟩,⟨5,-1,4,15⟩,⟨6,-3,0,20⟩,⟨6,-3,1,21⟩,⟨6,-3,2,22⟩,⟨6,-3,3,21⟩,⟨6,-3,4,20⟩,⟨6,-2,0,19⟩,⟨6,-2,1,20⟩,⟨6,-2,2,21⟩,⟨6,-2,3,20⟩,⟨6,-2,4,19⟩,⟨7,-3,0,23⟩,⟨7,-3,1,24⟩,⟨7,-3,2,25⟩,⟨7,-3,3,24⟩,⟨7,-3,4,23⟩]⟩,
⟨2,4,0,3,3,[(3,-3,1),(0,4,1)],3,-3,1,12,0,4,1,12,1028683236345325412605556968052965223275433970471066496484669874288728199728459763490431919069644677836811228955667604880638963268291318489463736251462609282557630612308751351473967757180760544810720200644280541771408923029121105944347292773486705930797359283338050481572346338126174434670560355731736837858571730000252214742624491972531595418639954789871967903304922151940636669439360818110480734916902636278988503133524156305787687441098945124223741355588822966565300490475915900783785253146774434723727652882638527182326874735171941205882628913630373853328154850018434000385960962438492112384349773569602738108874370606969993573583391440744803506506310911128292591344582880042541383311939528517540074153545337450720648050176437057203687012960000846078085247025393035492574886326202853766708485402337071807889540174062582863142801849612021409001537104096611104065635512692984604483108604201159474312809331235936147726294997947323313521910972514149908101489663106624861602321835110417786725996621063052115224580823083446988163734454774168052922118683643319678744207748855544716394432350356192783346285061558563916907514760381419308757135092239229913098967773486414699749113255746637968332737824803866559065823388796499434531119411950087598496268755032832873551953500880654374250972250087066646932580249984916667203836538052612324213838769777578048605042487562293847818246441217911144583072607820778461456222732065574163996645793387443974371334006559861413205649148264666300069318704792236783881428332616961069689232730348013190911473586636598116021332250908086393649770428067176294863979418538992243951876136660841325971543312997876226720113572955392360820875589733922482882136694389319462771442599695319775145047352020991882174951417738546932969319089083054900705053679189258975062465029855805959454202202259280014352590210317956315895531437827392028551320349609968845203489372921532564748777108440738988898219769985109308536615344178977129564283481138026474243680534952792369671154112607926063512893150407227237462840870026441587874161299810549607845621481165756310554234932762476335782535880441338443976097773832025603903872219500500932894147708764475912293965784974183456830210945416334678236124263542489967133267159345199128071323988040275665023226900201468680453098205701959209291125187262653890132674535423765586847953418783204469106353239105509208032202875459406503860679262685267245248623301904997610255572541471490435755745971277012698313572408691092884327104688291274880999420559229210900449209174685492295390835231850884583624075707171770007147270873101928813403543133783894138819550968710930013687811111941365976725130715204847953798494398419681059764746001239752758691026645186831751011185564208704086627931568251275059019799148170623830495965418819650556251799702871299588646730852996877415282798534375085953936614199078838587226576098708928075083729466719128442562829176385820558285626914884093785447804334293368080191978476201579467103690435611487301366855945129956210722574904375303014929944829338311072244716112509823230976457725931948247561284552707595937824706836323309636797758395570969709111288273610354945787351157727463307758458098526920804,1177881382278670872559974374227800052892829245106255165264621835992559913301647043223383852856878145900663221242038718535024316395705020594582896958542047445868420353070320398899023408185285270532346871167363628778709278660609762766586447347810220090668970631348398704142136392093686437121842953362794918439696977240136006327626003929859135579440958617830974292682123176343229248218103200912680137296962244485377286312117569405356107619895021402520700739909008152461385240235745972851260484166387828288231070912938310540940728012693899525684235580917542746184900820777867629239176365932252719102715661864765660098718206215257334564832568356336112678254565937583695709207210977398602721802064625982816948923745010633657400087864586403734957412342282388396329423998326265487200925388614142643930300009686322497387119718677741812439856534882379724567024161025486573317335941030248242894172255731428315396282567561052277241127510506877987098724,[⟨2,1,0,6⟩,⟨2,1,1,7⟩,⟨2,1,2,8⟩,⟨2,1,3,9⟩,⟨2,1,4,8⟩,⟨3,1,0,9⟩,⟨3,1,1,10⟩,⟨3,1,2,11⟩,⟨3,1,3,12⟩,⟨3,1,4,11⟩,⟨3,2,0,10⟩,⟨3,2,1,11⟩,⟨3,2,2,12⟩,⟨3,2,3,13⟩,⟨3,2,4,12⟩,⟨4,1,0,12⟩,⟨4,1,1,13⟩,⟨4,1,2,14⟩,⟨4,1,3,15⟩,⟨4,1,4,14⟩,⟨4,2,0,13⟩,⟨4,2,1,14⟩,⟨4,2,2,15⟩,⟨4,2,3,16⟩,⟨4,2,4,15⟩,⟨4,3,0,14⟩,⟨4,3,1,15⟩,⟨4,3,2,16⟩,⟨4,3,3,17⟩,⟨4,3,4,16⟩,⟨5,1,0,15⟩,⟨5,1,1,16⟩,⟨5,1,2,17⟩,⟨5,1,3,18⟩,⟨5,1,4,17⟩,⟨5,2,0,16⟩,⟨5,2,1,17⟩,⟨5,2,2,18⟩,⟨5,2,3,19⟩,⟨5,2,4,18⟩,⟨5,3,0,17⟩,⟨5,3,1,18⟩,⟨5,3,2,19⟩,⟨5,3,3,20⟩,⟨5,3,4,19⟩,⟨6,2,0,19⟩,⟨6,2,1,20⟩,⟨6,2,2,21⟩,⟨6,2,3,22⟩,⟨6,2,4,21⟩,⟨6,3,0,20⟩,⟨6,3,1,21⟩,⟨6,3,2,22⟩,⟨6,3,3,23⟩,⟨6,3,4,22⟩,⟨7,3,0,23⟩,⟨7,3,1,24⟩,⟨7,3,2,25⟩,⟨7,3,3,26⟩,⟨7,3,4,25⟩]⟩,
⟨2,3,3,0,4,[(4,0,1),(-3,3,1)],4,0,1,12,-3,3,1,12,2703429724785219484793353698163142303065760832663706193319316342665945224820533408371632246458557828261776176150319543341752214545672919393474364979236629635591822496656420789812770452503667396054179353484610766052336515600061392220770006057826152279077046981890920078480524085746495881963459641850865053021230376582579111815350850444528323460787972530842098142914769457699624512448058686458486675289650501861920424717524472512222295863045210236902633063608406836749223638517173697234856795470692867567247358337698617420929426598490843261195498630645131185479297578880272713982835269731171247555473365780305049135381493846604407818943604858199851300498558016699232740651392018200358071664975852900625348702521824704790366487968114639758348060613586956283805850289983508048161165950042871354776284280730616758142808584142098376291299995310015442586871960001095550612220722206435598131462235862719021813987937470757024091772937424965332053387138560039779317358003606954810040807833100735334724416424416854426639641691063187737768336612324045367283876241530344486627956444291205864641835177233650372659254435928779989435152986102315264914748835130922172022942385611756199124675510679583732911446043927879934862184681788961698115098830429812927811427352772645285321563861635557231205234365173955439101524306271749022349034748646074644145889899111626147659288941435599207484980217429421050190673647714818156244051406731651359187724031885709027647545814131503143963335503893987061848351627485278493345017500166303162212362392099608377251992851537979356937383231309621827503906396314793967398402909405478346121437063307223844806816894668361881868952111012433131033145686445622200914279369174034997112344752072688449531570534529430519005845218892023375422993337726531963117642292973397204841363603715445324102002241091073750526146384775060991378093758251401263911562549842703526894820316796511439682569722405205837239647079210585394388528676642125720632943462862631586660361016335135918450271995366951391160823514754541463748633389638739586005114618585966437068218966295191334453275635087601971345666683997537719169836416158205337751404109470204565696740743241006596652040468055767528117826442947644044981747038475605744980417243907222049611051428832707121265784108026778084756124610525376228334517522345600930512940084964587665160127976273945356262730177299883637032512359931061178836667464234962077126474546949659045843883715272381490778949998877859494066664720566509873757831446662629124485098380702803771915180781465193371983018913603124275033994726857564803325657364300562866427234720412399299115989703362927215275281430760923837592513781187284647880272506296442557809754019430000102128346439512126862178455544726992366504418049873420752140044752143516569000697473702635767191483448236881105846786025284400549187921167658509887840513467392961359406835329094737412794021756839914146698721155312363996021641704727479944343013987946087508671291779840603018906333103092325798161909836812334228699351033935169006527703152244072801175190797361033056730534376930308390879467963634353723081344818707798267468760057431862360906486736826066731055383308555916234197993334869026918,1178081023190921494756911258354775187419014988854912748555424320980975770269529799779943453013384693095175547171651788048517925672476894455964886181593821307192734776469175721596765092968561041639988617445905888248101670269424583568205645902892854931267677199996530873216614384201841656340228205860096383544556493125376262920328259524551368727382003848792037929411144907205559060489262338726522872648146595409362688793229664642123095254072012067229643978651983111248628907103882657523412370799296617393302563388480413016672563511081340019059918040265742528500771176275620371587568384393796436582686269217365823175824847289945060806551409617248767589252383040769102021246094556865355522278496903758074578233923691045131579251175108674999923039336433779598814184315278340564930181987716701566308419326531858728257154048890382194569195414958691076584309492142609642451669135070851884420930500259326302544608787315267066031460512529883379642470,[⟨1,2,0,6⟩,⟨1,2,1,7⟩,⟨1,2,2,8⟩,⟨1,2,3,9⟩,⟨1,2,4,8⟩,⟨1,3,0,9⟩,⟨1,3,1,10⟩,⟨1,3,2,11⟩,⟨1,3,3,12⟩,⟨1,3,4,11⟩,⟨1,4,0,12⟩,⟨1,4,1,13⟩,⟨1,4,2,14⟩,⟨1,4,3,15⟩,⟨1,4,4,14⟩,⟨1,5,0,15⟩,⟨1,5,1,16⟩,⟨1,5,2,17⟩,⟨1,5,3,18⟩,⟨1,5,4,17⟩,⟨2,3,0,10⟩,⟨2,3,1,11⟩,⟨2,3,2,12⟩,⟨2,3,3,13⟩,⟨2,3,4,12⟩,⟨2,4,0,13⟩,⟨2,4,1,14⟩,⟨2,4,2,15⟩,⟨2,4,3,16⟩,⟨2,4,4,15⟩,⟨2,5,0,16⟩,⟨2,5,1,17⟩,⟨2,5,2,18⟩,⟨2,5,3,19⟩,⟨2,5,4,18⟩,⟨2,6,0,19⟩,⟨2,6,1,20⟩,⟨2,6,2,21⟩,⟨2,6,3,22⟩,⟨2,6,4,21⟩,⟨3,4,0,14⟩,⟨3,4,1,15⟩,⟨3,4,2,16⟩,⟨3,4,3,17⟩,⟨3,4,4,16⟩,⟨3,5,0,17⟩,⟨3,5,1,18⟩,⟨3,5,2,19⟩,⟨3,5,3,20⟩,⟨3,5,4,19⟩,⟨3,6,0,20⟩,⟨3,6,1,21⟩,⟨3,6,2,22⟩,⟨3,6,3,23⟩,⟨3,6,4,22⟩,⟨3,7,0,23⟩,⟨3,7,1,24⟩,⟨3,7,2,25⟩,⟨3,7,3,26⟩,⟨3,7,4,25⟩]⟩,
⟨2,0,4,-3,3,[(3,3,1),(-4,0,1)],3,3,1,12,-4,0,1,12,2705520544371286886980188393916664135830559865124759133485583443678252330933098730253347193355133168431118179800376495812879496468453946796641670471787720301083480478909978126678873172679694800307167803245190205437040432041887822050122346262020192128070515424723014707187393953662621608435052010604859449564230358571786108663380146606651733557224113243263674891655574186814049879915903578645272229944512772230156043489104528174182760550722013243427849231432013949505165409169847896142643707957936665753381206535551191891488387171008546089664478793364636572213908469425937985220810275711230477932037612863110861459411230983402740462191983003787559101087829101903161359325087351697723676546474904745159817014731010655667736602590610747663946645613980033274076226127940596317257278067599350896429481848907691266620049456917502799652662441622707829306909486731329732237096965327387703936208958163622088793572264459587524064523864542301596790021986257264126039277663017790791431254030372882013832407421738767055980593497022494800745476262073328876213424379985905681740919919940424733613553808771208727083791838850955460811190471774196361670800468215856838431986833885156239880161846420888215996074020254218753169867737368055855217235897770937438624293999065141735356247567426590438069125214139417144524356895801374239633558860156073245466177373018893296117602803642123401023626993642026026510014439911038584612237096338162930639388609732620124899132723068517181408045788549251688536254545235740665372559071361145875741445413446045663637193259720680493609251695058011801382981143762926722016067443305379156882543050247766868319339914968688033269038400605540927350524627075432650198384330691299459879487888938354353612420672782306264785435819396122724202506898262816398131520593703718370130935840204373099816940836749728251779916672997918298784272678761263250592626477236571642373207122032096953974166038615809874389504953406852465920324230530325947723101226915588590524401795163832417300042990621575958319572885553305252692569612434192028168298490212273414405378915019698384599716739348119442600076574654707611953016683807781614338995096017506552228974260189710044328102062588453823889185194089122360339027560292159813459875669137610255674626671752115098951569350761484203611014942139089409078211602155509670299474185827708084418880836610221127176036296128308023665887799822766033689054425076738326636760834752606578388598196751767990805666474306534029917745164520088960763246839472506493031685060319668395617792574455546789996749923677541101561596176725364431733096165236204657544155331189862818285417322623357899565711439602498698584272487695423577457699436398517003320023467713702621954710877545510057483536175261148590692108688833185655583870180449271102596224013241113871326440007222211336287572417385574988388593242601624030019323353038613418681879400247047727363271823441164402901314578853586856682471730443677934696462325274463438187995760754012819611075900546588834003218078907796898626165884495589180638329170252074771082930533300187848262652406151328194246435391376193800208485678002846973279394104353822647440543273133627373092413857867282707352387157388260719,1178280664103172116953848142481732683187194755689589291017585709658714136638306555187915609394566296339472030921736906070376683288162696787636700603610114472755811051417444027995328109673499862836976682685844975640759213205596779784939574548955573454037509775132012933345860162720141270221643978021074178245245236858175202180721007953577673312529860955325675256712310626973103932911968032530731663027998320092753057150823276324646101635254587141532265830307503555519310908677570471137789980656450638947904990683638985285999499829665586354879321082429343106833679105101909589155194146573100766731428697982520772906703196294564829673957535710899873993767614619975114058155509048596663378409603793419733416322099028313489822496569755028151600233015462038169008424558056058980307041025256663911180199915858399940665335309364389728770312568136390264776317623249897037294568761921742938115730205181029143665570741905478045444006264946251814785479,[⟨-3,4,0,14⟩,⟨-3,4,1,15⟩,⟨-3,4,2,14⟩,⟨-3,4,3,15⟩,⟨-3,4,4,16⟩,⟨-3,5,0,17⟩,⟨-3,5,1,18⟩,⟨-3,5,2,17⟩,⟨-3,5,3,18⟩,⟨-3,5,4,19⟩,⟨-3,6,0,20⟩,⟨-3,6,1,21⟩,⟨-3,6,2,20⟩,⟨-3,6,3,21⟩,⟨-3,6,4,22⟩,⟨-3,7,0,23⟩,⟨-3,7,1,24⟩,⟨-3,7,2,23⟩,⟨-3,7,3,24⟩,⟨-3,7,4,25⟩,⟨-2,3,0,10⟩,⟨-2,3,1,11⟩,⟨-2,3,2,10⟩,⟨-2,3,3,11⟩,⟨-2,3,4,12⟩,⟨-2,4,0,13⟩,⟨-2,4,1,14⟩,⟨-2,4,2,13⟩,⟨-2,4,3,14⟩,⟨-2,4,4,15⟩,⟨-2,5,0,16⟩,⟨-2,5,1,17⟩,⟨-2,5,2,16⟩,⟨-2,5,3,17⟩,⟨-2,5,4,18⟩,⟨-2,6,0,19⟩,⟨-2,6,1,20⟩,⟨-2,6,2,19⟩,⟨-2,6,3,20⟩,⟨-2,6,4,21⟩,⟨-1,2,0,6⟩,⟨-1,2,1,7⟩,⟨-1,2,2,6⟩,⟨-1,2,3,7⟩,⟨-1,2,4,8⟩,⟨-1,3,0,9⟩,⟨-1,3,1,10⟩,⟨-1,3,2,9⟩,⟨-1,3,3,10⟩,⟨-1,3,4,11⟩,⟨-1,4,0,12⟩,⟨-1,4,1,13⟩,⟨-1,4,2,12⟩,⟨-1,4,3,13⟩,⟨-1,4,4,14⟩,⟨-1,5,0,15⟩,⟨-1,5,1,16⟩,⟨-1,5,2,15⟩,⟨-1,5,3,16⟩,⟨-1,5,4,17⟩]⟩,
⟨2,-3,3,-4,0,[(0,4,1),(-3,-3,1)],0,4,1,12,-3,-3,1,12,365893423574076023017087452722747099988492783726529443376400088806944438007767100834694933150284216648186091436432713582862272801858774925847070873018242176453842248952839629865281787824594119995401513320959756235896762637542482180014271627712573109490205752552220967125471104958789964618594544801143042323973440731245846535306882316399821427386478481308952794161118129580724825442620580971894404043652379727419861019656484008643896637002782301116536353316412864870579802301116224927469687325251054202863782647874948039642664743782409219674717983741105412506765899785177267268012498947171422960110045994802989371823898910214094408170218474828228252356605886667306577543663466639602916846221720653881126688116206356658313486790815138320504202996521699852510700568280042339242753694458884308440752664851428034158947223931403347032898635714378918748000741609148808838742068906963152903031435182942320569768695942665616841522264152300676155036204931074884675036368109464850558423577850576547793363951169274117387179636043501179589971710687325163496343812681147515413205796221323503185688281108983719318149649747982888180379297142047523398527357703748390373740034598979052960153080552148366657704694651724648551123213135966570653901393659651810009219847115467108283380914254990387031965647061997269495976492868001908579855714436698850492367921984588484359979804249995856000298105920583105902976968231576696537783946484004686945709888232329793110632738262677161760921761881351300843263321462903287469545335644324153984496528209268761396061768095997744298496134756851958345868380373590227049158853880274069690173050130671763879896332186476921771236275212819499063376904088652285772372144875149097860914250447626223024302071784164198479642257671975920856341050715191203563003725908616412526058959239193648605227211713243989556108341058169677732672858786465563816663065178426564629242711453272987377071192412994172141991008261660837553798637934377526649920120658304201943906140090096985297859154691754046114102443088824571173551344174808086229480009497693071177776894507658484542365878563712342824655690930537483123205380254628556906979844245968432243639178969873876715858041873635371083202129462037145694595494960198794716875207241912403768083159695577555411074821560847429391749849234681992231233573039392323176689642786560840982310501343294057270983567344271529010302845184014235879633703437861443803663213506034793371357941107318726950493128691957594044266958805240545850171527462938913012723892956357005668090716175660325507802353503089383220470782201455658888939988437334162688875845313822948317073031249879952836825779362461018045213509334110388941465437377339739723142972892671386142220736951492692026540645762598968175688663429895064220198544455899137218238208515903379529318041190664303607435680544163862115178359062531581051946440365071790831940195625134233988414066598215006069831266154926402747094560546759798972511669432676221381701761003429996971796317013319672658807235906150801508448160706060075009577465588841402192445956813960297604867271469516630639910136917910628516776784770588116022996172886792808900181808948603727523505126019831160783426179100474575,1178480305015422739150785026608712542380632811627941534252622258133303245563383820023280182532200191469403090772707196610491828433868804593214705108636438758992570331241576628347560915047485490840763109409901500769283375467685537694516037900483094300597583129899561621442533167177780312554181992056123585363371334627166578701801351512027080782835441218238791537878305560292523755924899517624037891064641534907598532259755547316687873844740726938769965285936559086130443044639244813858606287480846642896201520019292532958841450121213631767139118011880913099816598777185730315223658219769048256143040447268796937647522074755443118419852256850328839357434103011377546077121159440057695484607535279341107015659631198191204245523487079375233037723162576194871168542910182954355955918540472242611870516777262228434326580285925667224618766264392783663140599389373820334724590238408239760061743373730292620869445987970800266126286642833939414775503,[⟨-7,3,0,25⟩,⟨-7,3,1,24⟩,⟨-7,3,2,23⟩,⟨-7,3,3,24⟩,⟨-7,3,4,25⟩,⟨-6,2,0,21⟩,⟨-6,2,1,20⟩,⟨-6,2,2,19⟩,⟨-6,2,3,20⟩,⟨-6,2,4,21⟩,⟨-6,3,0,22⟩,⟨-6,3,1,21⟩,⟨-6,3,2,20⟩,⟨-6,3,3,21⟩,⟨-6,3,4,22⟩,⟨-5,1,0,17⟩,⟨-5,1,1,16⟩,⟨-5,1,2,15⟩,⟨-5,1,3,16⟩,⟨-5,1,4,17⟩,⟨-5,2,0,18⟩,⟨-5,2,1,17⟩,⟨-5,2,2,16⟩,⟨-5,2,3,17⟩,⟨-5,2,4,18⟩,⟨-5,3,0,19⟩,⟨-5,3,1,18⟩,⟨-5,3,2,17⟩,⟨-5,3,3,18⟩,⟨-5,3,4,19⟩,⟨-4,1,0,14⟩,⟨-4,1,1,13⟩,⟨-4,1,2,12⟩,⟨-4,1,3,13⟩,⟨-4,1,4,14⟩,⟨-4,2,0,15⟩,⟨-4,2,1,14⟩,⟨-4,2,2,13⟩,⟨-4,2,3,14⟩,⟨-4,2,4,15⟩,⟨-4,3,0,16⟩,⟨-4,3,1,15⟩,⟨-4,3,2,14⟩,⟨-4,3,3,15⟩,⟨-4,3,4,16⟩,⟨-3,1,0,11⟩,⟨-3,1,1,10⟩,⟨-3,1,2,9⟩,⟨-3,1,3,10⟩,⟨-3,1,4,11⟩,⟨-3,2,0,12⟩,⟨-3,2,1,11⟩,⟨-3,2,2,10⟩,⟨-3,2,3,11⟩,⟨-3,2,4,12⟩,⟨-2,1,0,8⟩,⟨-2,1,1,7⟩,⟨-2,1,2,6⟩,⟨-2,1,3,7⟩,⟨-2,1,4,8⟩]⟩,
⟨2,-4,0,-3,-3,[(-3,3,1),(0,-4,1)],-3,3,1,12,0,-4,1,12,1037046351184836967260755408294070120718416858677769761044645026573994559656253636948432417742650308467122069884130850437126137857206595110342987253749137533767487515308528154099258631502582095737883084742872368583343590880058607171977578624423660261992708161862928663707873724816011256443498227954921927266064437418609564247405207925070956442422005514032788912271402454476005336936302548611006326990064007515062407322843148585241807401462469740641345531799165937959172232243953729007916893985179197769989973072716093540222038475389012589502178827776714533306784589653925632799933570918046505017091498860163204630508355037180876634988371009273678991078443189264915002426676816597239862796380393912798290078058899394614864110949610896458950070686965414898587870218273034382812299806886107881305821918637032469681666589665293339737760661965816429014453269063463852587616744857215121911214411514426456540348212520391576320039938226665861889548145930830738879491732850353482556887036755237005396756383889093981560698650291045662245853945084385724294871434729020629573096587030201713366216103802934880116991226107888668348505706858158089318063017567047708832227024962761319303245339327972939408265285803186797489317048115319653447889470887291127872846945073306392363440987383944885594674740851948785389431044769471735927373541547475984036720212885563727199713124537518061592076830127328964601758493736326237433504478773689728595651290839229649511552881597805592081855214851622764367247978657632057292538207773007420414961361215877466754428208156027922775483469759109749285154127399579848135438277283082032607624996279581806645014546159146467897374526113961071967546503617855816659848742377534632579773508648402035653103928034519835247183137212375074283347345073104394646273777553717906870743002319525656167754002774615059564452388261107184780305625531061676168503751366015451321633896619256321508163901830772278109592724640852806211210284508854948278079648952866200302009053608901466859121512595710241364227632149806091909661798691709689641792246926983661720948680488030046978254809837393185079036883303808761754628699569384239847596554739363794639336874430643626618769797904414456754848854388888953117898161605151883427571940109678124095776037620268210431653062014053857644237821236642726792084295090227332271322760366089513616983140803414508565049175149373882015957879926859092500720546676294708621037716059086115705933688660249719532890859162904734975766454901176526361378731213662527018137640129854173770884524264312168398750323747757826163466036911468922126867216871127062314131184916996937088826919815131467759869748840644738307276891667241373555163220087585447966045983037943035180060914762275329106160847600449931840412263931087053794264390652394916436400102946807255503132964497397341555548121738357460293373382838895081697786642130677707974290378702474654873166148114816392558078178045472089169400461328138996932787405553705687175245248702806942164997012383367305563060060264140550142992007396132828711246870020261710404953858202184882685403075413222321256817244602799177076375658701590551605566126068488984371795749131079807677513684638329975184671618899936144,782592376022438881487457174940721022041934160794640737093110440739883851555549933764452222639044909440638785543602172980096104760508464188805392945704202554000650997951870694276728117589625036363076160404670361988613533349736416065039597271712661553738511223204727644440993797195287669204278419407189951141394122147991230925394623738862263181879233176463099271117361337904451580083774999586574646634034558566208322074823764561790315591538168700967955365536866404548621807274005240560678147347814720378737677029061404612677662312858576482332053292068563092142230086350573937839313155018405917520650078238343906083635124269485257384586135523871313237798094325833723769029478032011234624461195349882550046473614772547753066338220434685942104329231521824657014505778490825034200164620226013220537428289059597009024601227818990542086664112430714841428733974241658158620993266197670383500902285808013123870250185117307943183588153619332723774864,[⟨-7,-3,0,25⟩,⟨-7,-3,1,24⟩,⟨-7,-3,2,23⟩,⟨-7,-3,3,22⟩,⟨-7,-3,4,23⟩,⟨-6,-3,0,22⟩,⟨-6,-3,1,21⟩,⟨-6,-3,2,20⟩,⟨-6,-3,3,19⟩,⟨-6,-3,4,20⟩,⟨-6,-2,0,21⟩,⟨-6,-2,1,20⟩,⟨-6,-2,2,19⟩,⟨-6,-2,3,18⟩,⟨-6,-2,4,19⟩,⟨-5,-3,0,19⟩,⟨-5,-3,1,18⟩,⟨-5,-3,2,17⟩,⟨-5,-3,3,16⟩,⟨-5,-3,4,17⟩,⟨-5,-2,0,18⟩,⟨-5,-2,1,17⟩,⟨-5,-2,2,16⟩,⟨-5,-2,3,15⟩,⟨-5,-2,4,16⟩,⟨-5,-1,0,17⟩,⟨-5,-1,1,16⟩,⟨-5,-1,2,15⟩,⟨-5,-1,3,14⟩,⟨-5,-1,4,15⟩,⟨-4,-3,0,16⟩,⟨-4,-3,1,15⟩,⟨-4,-3,2,14⟩,⟨-4,-3,3,13⟩,⟨-4,-3,4,14⟩,⟨-4,-2,0,15⟩,⟨-4,-2,1,14⟩,⟨-4,-2,2,13⟩,⟨-4,-2,3,12⟩,⟨-4,-2,4,13⟩,⟨-4,-1,0,14⟩,⟨-4,-1,1,13⟩,⟨-4,-1,2,12⟩,⟨-4,-1,3,11⟩,⟨-4,-1,4,12⟩,⟨-3,-2,0,12⟩,⟨-3,-2,1,11⟩,⟨-3,-2,2,10⟩,⟨-3,-2,3,9⟩,⟨-3,-2,4,10⟩,⟨-3,-1,0,11⟩,⟨-3,-1,1,10⟩,⟨-3,-1,2,9⟩,⟨-3,-1,3,8⟩,⟨-3,-1,4,9⟩,⟨-2,-1,0,8⟩,⟨-2,-1,1,7⟩,⟨-2,-1,2,6⟩,⟨-2,-1,3,5⟩,⟨-2,-1,4,6⟩]⟩]

def cfg : GalCert.Cfg 5 := ⟨adj, (0, 0, 1), 12, regsData, 0, 1⟩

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

theorem ae : a = fun n => if n = 0 then 1 else (cfg.A n : ℤ) := by
  funext n
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; rfl
  · rw [if_neg (by omega)]; exact ha n h

theorem hsh1 : ∀ k, (([(1, 13), (-1, 1)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 40 :=
  GalCert.Cfg.lin_const hc hV _ 40 (by decide) (by decide +kernel)

theorem hgfw2 : ∀ n < 26 + 2 * cfg.L, ((GalCert.csOf [1, -1, 1, -2, 1, -1, 1] 7).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 := by
  decide +kernel

theorem hsmall2 : ∀ n < 7, GalCert.conv a [1, -1, 1, -2, 1, -1, 1] n = ([1, 2, 4, 6, 4, 2, 1] : List ℤ).getD n 0 := by
  rw [ae]
  decide +kernel

def cc3 (n : ℕ) : ℤ := (30 * (n : ℤ) - 9 * A056594 (n - 1) + 6 * A102283 n) / 9

theorem ccrec3 : ∀ n, 1 ≤ n → cc3 (n + 2 * cfg.L) + cc3 n = 2 * cc3 (n + cfg.L) := by
  intro n hn
  rw [show cfg.L = 12 from rfl]
  have h1 : A056594 (n + 2 * 12 - 1) = A056594 (n - 1) := by
    unfold A056594; rw [show (n + 2 * 12 - 1) % 4 = (n - 1) % 4 by omega]
  have h2 : A056594 (n + 12 - 1) = A056594 (n - 1) := by
    unfold A056594; rw [show (n + 12 - 1) % 4 = (n - 1) % 4 by omega]
  have h3 : A102283 (n + 2 * 12) = A102283 n := by
    unfold A102283; rw [show (n + 2 * 12) % 3 = n % 3 by omega]
  have h4 : A102283 (n + 12) = A102283 n := by
    unfold A102283; rw [show (n + 12) % 3 = n % 3 by omega]
  unfold cc3
  rw [h1, h2, h3, h4]
  have e1 : (30 * ((n + 2 * 12 : ℕ) : ℤ) - 9 * A056594 (n - 1) + 6 * A102283 n) =
      (30 * (n : ℤ) - 9 * A056594 (n - 1) + 6 * A102283 n) + 720 := by push_cast; ring
  have e2 : (30 * ((n + 12 : ℕ) : ℤ) - 9 * A056594 (n - 1) + 6 * A102283 n) =
      (30 * (n : ℤ) - 9 * A056594 (n - 1) + 6 * A102283 n) + 360 := by push_cast; ring
  rw [e1, e2]
  generalize (30 * (n : ℤ) - 9 * A056594 (n - 1) + 6 * A102283 n) = X
  omega

theorem hcl3 : ∀ n, (cfg.A (n + 1) : ℤ) = cc3 (n + 1) :=
  GalCert.Cfg.closed_of_window hc hV _ 1 (by omega) ccrec3 (by decide +kernel)

end P316317

open PowerSeries OMA.S_oeis_a316317 in
theorem OMA.solution : type_of% @OMA.S_oeis_a316317.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h := P316317.hsh1 k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    rw [show k + 1 + 12 = k + 13 by omega, P316317.ha (k + 13) (by omega), P316317.ha (k + 1) (by omega)]
    linarith
  · have hD : ((1-X)^2*(1+X+X^2)*(1+X^2) : PowerSeries ℤ) = GalCert.polyOf [1, -1, 1, -2, 1, -1, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : ((1+X)^2*(1+3*X^2+X^4) : PowerSeries ℤ) = GalCert.polyOf [1, 2, 4, 6, 4, 2, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from P316317.hc P316317.hV a P316317.ha _ _ 7 (by decide) (by decide) P316317.hgfw2 P316317.hsmall2
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [P316317.ha (k + 1) (by omega), P316317.hcl3 k]
    rfl
