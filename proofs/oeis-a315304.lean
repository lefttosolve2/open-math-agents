import OMAStatements.S_oeis_a315304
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

def head : Bool :=
  decide (0 < C.L) &&
  decide (C.r0 < C.regs.length) && decide (C.b0 < (C.reg C.r0).bases.length) &&
  decide ((C.bas C.r0 C.b0).v = 0) && decide (C.dec C.r0 C.b0 0 0 = C.x0)

def regOk (r : ℕ) : Bool :=
  okRegCoord (C.reg r) &&
    (List.range (C.reg r).bases.length).all (fun b => C.okBase r b)

def certRow (r1 : ℕ) : Bool :=
  (List.range C.regs.length).all (fun r2 => decide (r1 = r2) || C.hasCert r1 r2)

theorem check_eq : C.check =
    (C.head && (List.range C.regs.length).all C.regOk && (List.range C.regs.length).all C.certRow) := rfl

theorem check_of_parts (hh : C.head = true) (hr : ∀ r < C.regs.length, C.regOk r = true)
    (hc : ∀ r < C.regs.length, C.certRow r = true) : C.check = true := by
  rw [check_eq]
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range]
  exact ⟨⟨hh, fun r h => hr r h⟩, fun r h => hc r h⟩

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


namespace P315304
open OMA.S_oeis_a315304

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 9) := [
⟨0,0,0,0,0,[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)],0,0,0,0,0,0,0,0,4148968209806184927144428953785554332214022333116501330788452731867961808739718601133221509398096324432245080314030487824975712182033076783792350216115592099543807151753698916358,2636834569148799542012806403983376,[⟨0,0,0,5⟩,⟨0,0,1,4⟩,⟨0,0,2,3⟩,⟨0,0,3,3⟩,⟨0,0,4,2⟩,⟨0,0,5,2⟩,⟨0,0,6,1⟩,⟨0,0,7,1⟩,⟨0,0,8,0⟩]⟩,
⟨1,-2,-1,0,0,[(1,-2,0),(-1,2,0),(-2,-1,5)],-2,-1,5,5,0,0,0,0,277236723651602112969907690064715392140159719408275368130275816791803701199992635221481519699491747463508228528557854136606941910604382909815219962894338785303566169139492649012657042097324065910089891654656069861439735372166153654194782759567241574368161057055138446970942088947469305150318839356051642524745343093909266902696038518423216547431506589803660,1859278305202269033496502716728567206733639684660967027624549497365512603665,[⟨-2,-1,0,14⟩,⟨-2,-1,1,13⟩,⟨-2,-1,2,12⟩,⟨-2,-1,3,7⟩,⟨-2,-1,4,11⟩,⟨-2,-1,5,7⟩,⟨-2,-1,6,10⟩,⟨-2,-1,7,8⟩,⟨-2,-1,8,9⟩]⟩,
⟨1,2,-1,0,0,[(1,2,0),(-1,-2,0),(2,-1,5)],2,-1,5,5,0,0,0,0,279290329091773914316086506283470309206746376742233659660443275796422785282808585739498725748317712112479066434487448220642789643345036455643385099442931189308429543450011495390164712075493577862587029743558285910827029068960572910959701887995961857080136510440284404041690174396143561700500579907242668231361648471302316388187478610321054630310112972880311,3862121693670389899295642034025032683805635177082557935330130601770936993810,[⟨2,-1,0,14⟩,⟨2,-1,1,13⟩,⟨2,-1,2,12⟩,⟨2,-1,3,7⟩,⟨2,-1,4,11⟩,⟨2,-1,5,8⟩,⟨2,-1,6,10⟩,⟨2,-1,7,9⟩,⟨2,-1,8,9⟩]⟩,
⟨1,9,0,0,0,[(0,1,0),(0,-1,0),(1,0,1)],1,0,1,9,0,0,0,0,26234209970870715490711416084606906865036680272760960473269958737260851584092465144609032245695715892773510275285621969270650556213408408899505627630719186753184185684637450854414426567284418458443598199831382147156586032741423258796395305780481669699437477141171816431709113979059474834020501097952123861876268177377771083396836797812742995498415840728473725786357668553859326046046293185205563796741572197391881871581974865128697597561548724963094047525974626582490507697364288645561479474366323375036078663352047897606510515587658310960221676315845982686178777993232722231881041014427967094243727479390983786135536386732380330016741248902133184784849004302741357722074277728474040155097648989507193697535599100521966030127842108071132443362301059045239297986014728965953665378892896509898246030653762279135327681149699879128659570383345382551179307830942550262600547185293366695691205452168256510937131835816664012511965311205932896613976892729343000588164086193749554098250167472590336011487129193050232676160335131931950818371964086956784759868208001507323065278514230053359081036698611490368469128948493065304565094202229564569349724766788613694933114871282946704820686229908262541233080935010310328107099029550285766560201754020041930525786662845981229239921901419817293764034299574647731539932500898783160831498487386715453919030041697643662957760376604159307766841631476184862575387863312924724350590235059779877902049548851561140288714470538065328356960085401709311858482083490488743851466294598131432779190075022601528950557879251925800809043293201506970474469180726811098396457937617681161328273187753569820514434046223034462056271552698992254862869738297623669153703359132720949807828802234431736383664073049919524763361569622648689613849457699090170268240640742714182124283446110245469885142761076153164250829642330974407890985474276756360593913708091769381767919841607909260166835026742237499223185266767444859746908488077305390655808353576298881193622727754153487731569608244045523447568307951432663860125029170276555961459866272756973293118771783094280076099922567655369526627875224288822426562213969821437629952351268469347846737946233693998172943362748023410290701910925009375287559085831200206972024403056325762133628356512565156601167325647202638785008600257876459218825617331185966138094059641078550052698352777589630097130427791352864415263780368766834677769917971678594012683058282900269279606651206370484420265072197643799762589215588123210466801397570861866337591648200308148105204517394206050088394389233715422899587177845984859116070048085387646316434012151485861157721251850575950305126820113166346940014201203179142381664155028380215219032767742513272006933913464499291669746525539171259555353121055487904586561685708085967964235105962793928908996766198270754518475131720304717959581783333294292824104763045311384990962432158448842340795976379086582647707888947241692511562231878566587250383776562439317660980010051841111784821723075494826275122766106225969252327654475169883711060241721137512441369661043484442943571850781200219465859063177645049037654316221361073893317453659972624449408208916916501014926829761130626968674141256713869432807692915445112087589654889679757327316522637312,37821681362199496324415784265035737603936658090193037745230119343882709863441495495982291809680057161293042972680181486932863840820604560397554495596895340338446413236298869947268475025667854512853943007319833711470816338614756506730361952830199823603279119753769529867445560530046683631483660342944803463536892116459756170718372561673362866434601532778080907591274621693652042895257196725476280444930923404727549614220988691295187798185699351438127431303442565883912911095312825173909189284610524094146304009193612966666084511976114544005353981414365883313535499869217845979339753515834737348111572932227224720556591709805641090846205562215109666490653737076068946890440477736224787,[⟨1,0,0,5⟩,⟨1,0,1,4⟩,⟨1,0,2,3⟩,⟨1,0,3,3⟩,⟨1,0,4,3⟩,⟨1,0,5,3⟩,⟨1,0,6,2⟩,⟨1,0,7,2⟩,⟨1,0,8,1⟩,⟨2,0,0,6⟩,⟨2,0,1,5⟩,⟨2,0,2,4⟩,⟨2,0,3,4⟩,⟨2,0,4,4⟩,⟨2,0,5,4⟩,⟨2,0,6,3⟩,⟨2,0,7,3⟩,⟨2,0,8,2⟩,⟨3,0,0,7⟩,⟨3,0,1,6⟩,⟨3,0,2,5⟩,⟨3,0,3,5⟩,⟨3,0,4,5⟩,⟨3,0,5,5⟩,⟨3,0,6,4⟩,⟨3,0,7,4⟩,⟨3,0,8,3⟩,⟨4,0,0,8⟩,⟨4,0,1,7⟩,⟨4,0,2,6⟩,⟨4,0,3,6⟩,⟨4,0,4,6⟩,⟨4,0,5,6⟩,⟨4,0,6,5⟩,⟨4,0,7,5⟩,⟨4,0,8,4⟩,⟨5,0,0,9⟩,⟨5,0,1,8⟩,⟨5,0,2,7⟩,⟨5,0,3,7⟩,⟨5,0,4,7⟩,⟨5,0,5,7⟩,⟨5,0,6,6⟩,⟨5,0,7,6⟩,⟨5,0,8,5⟩,⟨6,0,0,10⟩,⟨6,0,1,9⟩,⟨6,0,2,8⟩,⟨6,0,3,8⟩,⟨6,0,4,8⟩,⟨6,0,5,8⟩,⟨6,0,6,7⟩,⟨6,0,7,7⟩,⟨6,0,8,6⟩,⟨7,0,0,11⟩,⟨7,0,1,10⟩,⟨7,0,2,9⟩,⟨7,0,3,9⟩,⟨7,0,4,9⟩,⟨7,0,5,9⟩,⟨7,0,6,8⟩,⟨7,0,7,8⟩,⟨7,0,8,7⟩,⟨8,0,0,12⟩,⟨8,0,1,11⟩,⟨8,0,2,10⟩,⟨8,0,3,10⟩,⟨8,0,4,10⟩,⟨8,0,5,10⟩,⟨8,0,6,9⟩,⟨8,0,7,9⟩,⟨8,0,8,8⟩,⟨9,0,0,13⟩,⟨9,0,1,12⟩,⟨9,0,2,11⟩,⟨9,0,3,11⟩,⟨9,0,4,11⟩,⟨9,0,5,11⟩,⟨9,0,6,10⟩,⟨9,0,7,10⟩,⟨9,0,8,9⟩]⟩,
⟨1,2,1,0,0,[(-1,2,0),(1,-2,0),(2,1,5)],2,1,5,5,0,0,0,0,281343935021563406763498554784759976382112456721695824713714794546628082429224963831341869701426614975496811579197656916962921625295520800330847769633336162760627668917497674360619399406186081320647774995510676715186424685738492711990958814263908471715193334286234355199473301804130973837332266647050092433723707171383998857558231254765427033823121444295098,3856379092911244010023239971694267101670173538707817896833736566678091635130,[⟨2,1,0,5⟩,⟨2,1,1,6⟩,⟨2,1,2,7⟩,⟨2,1,3,12⟩,⟨2,1,4,8⟩,⟨2,1,5,11⟩,⟨2,1,6,9⟩,⟨2,1,7,10⟩,⟨2,1,8,9⟩]⟩,
⟨1,-2,1,0,0,[(-1,-2,0),(1,2,0),(-2,1,5)],-2,1,5,5,0,0,0,0,283397540461735208149921782898411284818119744190350331161264429623864181732973488487743581061878662836901309719847454930982779306327127691837800909614767094174785409044724708027008995464627051517806931745025175843731126178482219046357029596334595455767437947792935927942159616761997665983996203106048798058053084298462990982698033670084573424035007398435979,1853977447314543364233620998709062750968123330884158094144686674747518015686,[⟨-2,1,0,5⟩,⟨-2,1,1,6⟩,⟨-2,1,2,7⟩,⟨-2,1,3,12⟩,⟨-2,1,4,7⟩,⟨-2,1,5,11⟩,⟨-2,1,6,8⟩,⟨-2,1,7,10⟩,⟨-2,1,8,9⟩]⟩,
⟨1,-9,0,0,0,[(0,-1,0),(0,1,0),(-1,0,1)],-1,0,1,9,0,0,0,0,228697760656761947312391061866377871929496214731171423545073595537248268307331913050364787246591088739622141070968881771428934118482695855499415508640477162564191382694372259214279971072325989899612992249020294224805995440285530976123446114382759495254697590797466907755375228706511307135028849724111955829181754772896722733321569225337313456633840360495886399162244122547377512236110848432498630809632265939549127026693471118787342234825315926927732159987389941577776184747186900001776894738169813876432940577666834409513304888964347405338450079172337439534605070146042963635547965389829265003140833534330495193836322372825370101315286681281357900326192471084711938330803625103297080485969034476048671030075979605245482583706600263774820901393197300660952977020523498321088131074775845910919708280958158770446162267112667473886814075560560507493838591176198260506306493072910777035952145085313583273345519707404816613821326396235010726124782776070128541779181555079253103520559200746261048859985125801916686601554465797167774956267913969814509453515775585087545702094883537357014777042542486279159032350557840914190774521496060200891572689835099110069708328205829883915534339064976250219270705715296327385574757047622102801650430318095086993423862819699829448083420234451129122759022691216974171243868346660508383657758606182937066916069968138613445582295670088334903281461947138544048819075691352158088793751406724686383253608621647354930752179181233284777952770349173625325514140064802772696180518251724800565291379526590974209558989560296151147631606476422284064380171440885609260745749640115955891730264329119195861922486250183068184641644298630717519098991263273868613684605599893885343002208753879685907554479231864777874174584296463962899888640209009057183291152825422372737948643097220056552539546198810405147039853122399890727336880034796215122568550055170920878805321381683869002504367049048867746383865101807158349491588538550612884018718382129816022825502261979275765983041957251113431180444252369423631334434674857439676169255889555850027230114696539315336927924888640171591935424941451346572474408414832124726412410453012966549799913232746355581766087834867903601994327561157019661075793883854721344267198975292195538487180880250419690397208182869348847516460900980530834712139303566989070515068885486664405822380188656348092953493072557410505446615546884317658233819944578884336462141596212224623740617587439247232555870322576847965174686203905991572436877452777639521151756186357125927606069808205167983147254266770754980039010234915754406222585789124395209434524601318562443244002624990074940454204595690993342239611368456443313165285476810526182559538796461831851268441551950996437415645695644129437489493574292095254098647579607034263652922876579403195531900462399073142669763651063694265182437929272431473942101678039575401063639120787331817188551462115281156034727633233386953463920074592473893071913529772011104633129712915612562992921177841991182461698554131533332484065274505588844657098886829917815113266248847110098692113557706593613321325299405589051252261590462618330377829840805862638671053037440404312584786627039343495190862633228231309694408104051658439536363928899864750093866423857302,17410138558970815793127436580439298438300830505155403458193167028170169865806763461610725186861450400398675190777836826580565130879431383543312966981091595252282207820200247253121896232701959240830864666216872549949682093470982762115550279060897589569703938197214112328448609715301768488556891525087149276435789845300797115254565032609882444577721999078444476409018379794623666208095400431947835791065626913622630143971537973075830181872951550314747784790256030741643680669890300161862240314603760241962696711455904562815666500062161097386261355353587172351578503878923280885167519697270493422101068687848235293058449057560561768007594441440085117289558579661317554649812688599091222,[⟨-1,0,0,5⟩,⟨-1,0,1,4⟩,⟨-1,0,2,3⟩,⟨-1,0,3,3⟩,⟨-1,0,4,2⟩,⟨-1,0,5,2⟩,⟨-1,0,6,1⟩,⟨-1,0,7,1⟩,⟨-1,0,8,1⟩,⟨-2,0,0,6⟩,⟨-2,0,1,5⟩,⟨-2,0,2,4⟩,⟨-2,0,3,4⟩,⟨-2,0,4,3⟩,⟨-2,0,5,3⟩,⟨-2,0,6,2⟩,⟨-2,0,7,2⟩,⟨-2,0,8,2⟩,⟨-3,0,0,7⟩,⟨-3,0,1,6⟩,⟨-3,0,2,5⟩,⟨-3,0,3,5⟩,⟨-3,0,4,4⟩,⟨-3,0,5,4⟩,⟨-3,0,6,3⟩,⟨-3,0,7,3⟩,⟨-3,0,8,3⟩,⟨-4,0,0,8⟩,⟨-4,0,1,7⟩,⟨-4,0,2,6⟩,⟨-4,0,3,6⟩,⟨-4,0,4,5⟩,⟨-4,0,5,5⟩,⟨-4,0,6,4⟩,⟨-4,0,7,4⟩,⟨-4,0,8,4⟩,⟨-5,0,0,9⟩,⟨-5,0,1,8⟩,⟨-5,0,2,7⟩,⟨-5,0,3,7⟩,⟨-5,0,4,6⟩,⟨-5,0,5,6⟩,⟨-5,0,6,5⟩,⟨-5,0,7,5⟩,⟨-5,0,8,5⟩,⟨-6,0,0,10⟩,⟨-6,0,1,9⟩,⟨-6,0,2,8⟩,⟨-6,0,3,8⟩,⟨-6,0,4,7⟩,⟨-6,0,5,7⟩,⟨-6,0,6,6⟩,⟨-6,0,7,6⟩,⟨-6,0,8,6⟩,⟨-7,0,0,11⟩,⟨-7,0,1,10⟩,⟨-7,0,2,9⟩,⟨-7,0,3,9⟩,⟨-7,0,4,8⟩,⟨-7,0,5,8⟩,⟨-7,0,6,7⟩,⟨-7,0,7,7⟩,⟨-7,0,8,7⟩,⟨-8,0,0,12⟩,⟨-8,0,1,11⟩,⟨-8,0,2,10⟩,⟨-8,0,3,10⟩,⟨-8,0,4,9⟩,⟨-8,0,5,9⟩,⟨-8,0,6,8⟩,⟨-8,0,7,8⟩,⟨-8,0,8,8⟩,⟨-9,0,0,13⟩,⟨-9,0,1,12⟩,⟨-9,0,2,11⟩,⟨-9,0,3,11⟩,⟨-9,0,4,10⟩,⟨-9,0,5,10⟩,⟨-9,0,6,9⟩,⟨-9,0,7,9⟩,⟨-9,0,8,9⟩]⟩,
⟨2,-2,-1,2,-1,[(-1,-2,1),(1,-2,1)],-1,-2,1,4,1,-2,1,4,13287765099425562410877679761243600098926388017825144686714858293567678572918436838212477053818702277410759120793306467540045216922511388861407709023209076807586213716134387712034726772758633411407486830101954169982659772673039219195748784175209762382722972215901599548947320188652687714663034529384157534128158380928969979860292250968330314425014409573782225653895350371879923277124320536388290412109394028891816321625367084950988727334529569589431282473255421837518142142241310662802210288444108527366941385088132581903927514891675756352284959751786662354083471177269754046386586500603457709015423527180212123834429449008627620967024318424500710189974619647006008086069707692082522114589796042293127815893171118498195755368145934807556030758562343582424559721938167868182979103050378342794998257852238427845131406037320281149810897570529864327933598285238968444071839549674527543848541969038953848169195935460846966655394486862132683407462551460084018830204450682184829464926750054724584497307973074452680696824182433863143683840657120869678048366630822025698236647274698187925180464159728859526055516045134566286980516075919788750453739309185998036109090492109717485544178776927379508383048098734885532354539177831856308495292157381171939962501995840094727383236114659750410681022524773856050904444211125938067268089440667974822555748747781812312689987469567403967117414411254381510025431694509792494751783839368967344391975526534867362332510708794282863311054966566825055009653391110808398686631776302239966028996379411131544567187044474409866230123672966753390156712562817007896788487557635594624799440058644800630424538397422060409388947698438002226577388229149496125550418883099314922904259401469869651511260676177617397358603585554754414168905129479043804794292958237270403030488524574523663987987240311662356965388138725809984084649117570841337119459473769931028474689114913143981295075506220926202738340722183869931630288687480735796264964307281834849191222302560697302911153850364277621552875213202758135619690738965705387013532918289551221022113790999140485168085377584377225506131400792505060294085909915574698305155197495989415396825627134959137779869108599311519935736351596683248309400953384978015143133334472163943537683347164841913998481689291364792172785038609818400175369303597382316582349613114549375673098658714591835230434677263871551111925605045758117390615691982712222216346188459670084928919614119545863107063148879103415713183890627206972631389668379101726147305298838409319413730893528706937178375537502260057351669852208763858462416587529246411850750724130165436302127093925710935820815269865377878315809383103008310005890165031100464736361118058335135772972170293002609235119029896137873862940987628234401232494604164968759625750170052686067490577437777016644515622057301050242547491431431419204315445226787123142283798705724196865,3949351388744424006570162166851650496116709167551032373160713051695615822223443545999540705629621096115578943926690312160344343650408622325289127799211528702311893820301171698312981112466358074522496975882771097603919733157294999905144415911348762587740039122632235399187596626411517026545580314999990647241199871169234469565592235311226116023147712090110666872398512117491470370681777958501752833958884453220587826618980518224934942153978862455360165142164306770971847411720214660191349281868339472580980378305394298372285540207152403088413322390776398880019730819184421304586863362668477270575188862683159,[⟨-1,-1,0,14⟩,⟨-1,-1,1,13⟩,⟨-1,-1,2,12⟩,⟨-1,-1,3,6⟩,⟨-1,-1,4,11⟩,⟨-1,-1,5,7⟩,⟨-1,-1,6,10⟩,⟨-1,-1,7,8⟩,⟨-1,-1,8,9⟩,⟨0,-2,0,23⟩,⟨0,-2,1,22⟩,⟨0,-2,2,21⟩,⟨0,-2,3,15⟩,⟨0,-2,4,20⟩,⟨0,-2,5,16⟩,⟨0,-2,6,19⟩,⟨0,-2,7,17⟩,⟨0,-2,8,18⟩,⟨0,-1,0,14⟩,⟨0,-1,1,13⟩,⟨0,-1,2,12⟩,⟨0,-1,3,6⟩,⟨0,-1,4,11⟩,⟨0,-1,5,7⟩,⟨0,-1,6,10⟩,⟨0,-1,7,8⟩,⟨0,-1,8,9⟩,⟨1,-1,0,14⟩,⟨1,-1,1,13⟩,⟨1,-1,2,12⟩,⟨1,-1,3,6⟩,⟨1,-1,4,11⟩,⟨1,-1,5,7⟩,⟨1,-1,6,10⟩,⟨1,-1,7,8⟩,⟨1,-1,8,9⟩]⟩,
⟨2,2,-1,9,0,[(0,-9,1),(1,2,1)],0,-9,1,9,1,2,1,9,11164733070031883685917754348649123947163266989232241970817683357032802660093806051886371543611053398008804706923942661639976670418899137581945294298380615666057548602193265815286720268486770160036652117763307023292332218753024315978965162125687088243355736910185115145506728574557200094164010116903350699661718467321522765978141434224500690235536714819936727691552496389820494569543294901037413331722901184740263616154616606228821821274169625550011396657102983973031392474201750801555825285079979529986295209568553575592234141536602225040744432199113765604683855634891290661317860327357378985565913110984735215681455096689265388686610831996617077254985434909986783553523737184517705950319857635746227779558763846336293668660033503699456447609582347836082502451640172393861942410608568850222413279928719527501202150478427401226236195240654364223833565847629140699804671071970453490638448277770284553850256817689078250414785006471401465202012705359633063485678150545643419763177535622228891775037788010549113778656684175971286183315046880056168900648694375062954998663706950014959304004945727712673533341063147687662797151415061415315163061467358075183683935988670308218654872524180842269538230219793799176599496830263094001962645599394281705004262642223371260033551483863076433411641926557109269580837102581385091485423622039306388847864126304999465507126495878834931081137763833577079798408390446909611981185319392132717606771117319006512713926015044272808820547707186072153009674463473338516902839204611126158224812657888059174381901683248727068183643645289431517774772808940742044545744053921688021456902176828075721676217848285732541684231039622092923388972920612305203970878053159051898805139344948256036945973223115626365129898318161565554502770286813346263431571081895830664789581144597880493329790842021739932361195139176347496962619853355758373487255444075349799233721186461973003998391328721825147290418068097950786497072384154183512787857630423656551174617406964967161916226199161667347311022330528909146492918651983990282344600093849205589753263006132403632279280009163282979903247121758321001176232915228726414988207048078941739938774558187429967970586072165304549338775780801065654157349341756917975046240365846362247869548506334628546985250272160567163370788029851884090499772107877902659800824460607732681287809844707406525099364338175925388904133631302591245686263710565017671906026238462739782942209188884682585299031232665035145996074486004657503275102742396554583985434249420762520564719316472551540906862258513944639356282013103792140096528911812384111034769878851843092623333339862439088925766188648410758570977441640353944558663718408583741064707858603422764953526799049590686609038993304592608397683973766243349402573320993347718178658376302701404883102591020513093831631866778183990722189272162587016113604929820427692204751730989321426478983630495791056605687176638795473134185632790634309247535347533007673968267779873273428126316868778792597568935854053802406264884632459950196350289981052831171335725193590660904157541070470063940627283257803267792626951348973480142356696920551100849444465682702644573374360175886664336569782455926589630707551509557404954014711427155694601600026193709473011767788169855589484452905309071437317674994484608677766506645648177102856981479479354297271903261190825728208134159063877871134451807914111010951312363930248673016707978133990774628416357319158637768757929872476231220065350795574838450609918351192201154552869869421188945923194774326880519614095855926130973773542752122248864089648064985139047958199873196854591337582485085351651108044224708622026485010132618453767636499236248445147277987446476703622567704341271609263797533019253705104161691568685930742756355630549683777439345263953707112889513489333007903572577419629114688798586582386266992739085836748206970498663356679891455601047171550523687187500196529216374453379307823555303589324512104492396711389203097559921266654380071674068643644552511201065747323773059163039356584052820712758648768407692816629149066560956316800856595940887199366072461594176435367945537156352966276131640593783949936437600968797465505630804152282361487026809300781309554784483396090726624286390895769321675655892436690519515803080853006757637628334490200295595814938271824311015857782899190600674281072572570146841059975724399312353047970043506260333928516575780357324841683998054474732554313279462290658143131049286805996328467706085629155017896878112078720764865417166085848244199485279639278908293158337188882516930533079370178741702930644183998414720926707057263197460167198854417814057732040033478611994667374615277294422145211217899474807879886111904684105840062493237185088375849020151890391803944753984399667272439102161084350272663227932142517873254237982327376558679058009987000093154938373186917756235448011334567673583412832042624300715721339830532855692935043686602265166629586321016596871059301019291323078149986113777945559769831816989382245151041953755652984365872515983288761112163024568730930232619327130056858830744465224983026267544146069097620599929100058956154120276433236583882231576067648588689212515763096619313875477367251416684122681887744174467125519309890981463789624757742152940565896641179956389499857153324302593047780298992703001297759019862354601393163457334560899467644995621046075750799061457940722826612135693527439797745201374493855499913606136697907882386440202359891486559749958717318278542813002928632080637327030497774846633734542853128655906794030805606554579342723266566978777112609176857403619577311994875025707904838373481580422661841393722177476452578020782880518914459190553060785097966576749287133251372617449524839537731516826009481973227249362229246518809923408279316522584644055447989318668899636214121011894117787931898343058462048176780475447823251741369797419573865433577101495540033907149235201671125999029311668188625488138702715468883727642868469787955150544903658098014815354444972163633407535135960278692202766842837187297234160289424889927625681005621186659244385505599409566973736187222763365265845478699351589546764421404010104320979488386107417307627774426406696992957913582017365447326926920415317728231374736913207542887171033310559707597946321157267120945518271165551835206927537700526957590280787921130398490934000384424280434816485179546808218276100262264035480931544753591090312351598927065280962105926618422780017671443943933468728269934742233905458628763062274,1686874654374202968668552981063664595051787142304720399490923883264733789127095928013313692915050876238392614887826392617476500653454908585951182919899189597399062922028552822898453291753605412887971154819384792510333015222174612315771315316130589908358254207160252567737062933543271483222094896297765178753160224603721957531089140310771409834368690295900988819364517365009339204436803771585888771100077640161234689202289003936581617842164718357281563711138341843360399989069990882851459190469954059205022264789270126454076490068031193843853632326993806132058367525253719030769954248535599781426299715727703716730539499453770993339814212842513734881295568139998928292544972118730169749665523098804934180736816492571503471687281904642256476289382311513906546979065094503912577754837662667696794461229704394146896323666223263803164754188542839159202367843143647482186853432794848940462538418682512245932340332072966495510414483966027875432604351573570044973348130145574428456889087298770387507838550002906496739729920794098792001044770853570882106512671396653005886344650841626904612360824764277713900426681577678959210129851395180658401032492107304193134234806954886005594820695829027128423769184582901488382324241209199876522579907567259150885623391603076881103587803504621210928496787174932022640654480698904889331518912513653363184800518559288615607920043116333080,[⟨3,-1,0,14⟩,⟨3,-1,1,13⟩,⟨3,-1,2,12⟩,⟨3,-1,3,8⟩,⟨3,-1,4,12⟩,⟨3,-1,5,9⟩,⟨3,-1,6,11⟩,⟨3,-1,7,10⟩,⟨3,-1,8,10⟩,⟨4,-1,0,15⟩,⟨4,-1,1,14⟩,⟨4,-1,2,13⟩,⟨4,-1,3,9⟩,⟨4,-1,4,13⟩,⟨4,-1,5,10⟩,⟨4,-1,6,12⟩,⟨4,-1,7,11⟩,⟨4,-1,8,11⟩,⟨5,-1,0,16⟩,⟨5,-1,1,15⟩,⟨5,-1,2,14⟩,⟨5,-1,3,10⟩,⟨5,-1,4,14⟩,⟨5,-1,5,11⟩,⟨5,-1,6,13⟩,⟨5,-1,7,12⟩,⟨5,-1,8,12⟩,⟨6,-1,0,17⟩,⟨6,-1,1,16⟩,⟨6,-1,2,15⟩,⟨6,-1,3,11⟩,⟨6,-1,4,15⟩,⟨6,-1,5,12⟩,⟨6,-1,6,14⟩,⟨6,-1,7,13⟩,⟨6,-1,8,13⟩,⟨7,-1,0,18⟩,⟨7,-1,1,17⟩,⟨7,-1,2,16⟩,⟨7,-1,3,12⟩,⟨7,-1,4,16⟩,⟨7,-1,5,13⟩,⟨7,-1,6,15⟩,⟨7,-1,7,14⟩,⟨7,-1,8,14⟩,⟨8,-1,0,19⟩,⟨8,-1,1,18⟩,⟨8,-1,2,17⟩,⟨8,-1,3,13⟩,⟨8,-1,4,17⟩,⟨8,-1,5,14⟩,⟨8,-1,6,16⟩,⟨8,-1,7,15⟩,⟨8,-1,8,15⟩,⟨9,-1,0,20⟩,⟨9,-1,1,19⟩,⟨9,-1,2,18⟩,⟨9,-1,3,14⟩,⟨9,-1,4,18⟩,⟨9,-1,5,15⟩,⟨9,-1,6,17⟩,⟨9,-1,7,16⟩,⟨9,-1,8,16⟩,⟨10,-1,0,21⟩,⟨10,-1,1,20⟩,⟨10,-1,2,19⟩,⟨10,-1,3,15⟩,⟨10,-1,4,19⟩,⟨10,-1,5,16⟩,⟨10,-1,6,18⟩,⟨10,-1,7,17⟩,⟨10,-1,8,17⟩,⟨11,-1,0,22⟩,⟨11,-1,1,21⟩,⟨11,-1,2,20⟩,⟨11,-1,3,16⟩,⟨11,-1,4,20⟩,⟨11,-1,5,17⟩,⟨11,-1,6,19⟩,⟨11,-1,7,18⟩,⟨11,-1,8,18⟩]⟩,
⟨2,9,0,2,1,[(1,-2,1),(0,9,1)],1,-2,1,9,0,9,1,9,11246826695546785028285242877059661661038063187949713090611882522696461410656808699365188281714231023144724579650528880050190409173124120747893676658079165236268790528649296219652704364849032493228633766752814723574205603891982518581454890560447018841482555617433151458717975290968576649889893902320463759533576593093628524496173493467063711811974756430155068486801748276126795340861837868766081583447223924053169693918348454329076394226518252366533423690626134118066076947169467632631969124275083483112200319089562294621658086662683002069181308874219623141810242822537969944735705286690174055152144639164111650629167339036721248414518882458438824837885174161514347409868942014709607274284410002056799611616246956398716146167310248738548243683123431676748563459118475901342049780325106725043874610180033524608050283003101532470732665400808599577930948993972764736320909733204475019813315843803642559942110372010790336080171804233446549192644481492362895351299016884091386125736472950615337011233804953898154023795211697493780776172146086946050269894115161882000708852982946374999576728396146426264524640945447618552748363971222677421253514940209901602658569389254862544724160505959500501070139505822890285640660460813790836415197132331591626987316509198793882882482308418378239570722174218572800925618119860004364902367771587032314856872095061695653383214730798890708920421088096559950098148660825968406454373256917650384168361655778528264141353055142710379218886484781096409777189981595171075319286996846474865917281574091775728167849541876238397863172651360974230866563571813593585721963160618855783836938079826805990066812918597335936245294309109233008364230741464369113824973956902706990438176933996871356443370432195823830520460241989578419044378653444889112641653529867847164937658136338364791557114665719817493674670660562225715807842590923132450271629667947912205544149934630634847531468083308903827084034057137109402416042135587952316887236629079273378767271585578411203682253595870807141074514308800277090170315114434321067525425127292604779729224673384187084361367522690013986108172808247515816650592412935650119971768221512400042345107655069287667987056554027071114350932369105962617606283084032685713084908597306980922086112159187726339067149837971358395290879587666452124867623319932106884514421774492229056394780509252601328034642946751344396886553668444861210274404458668209068733966589177997738264160801743968750706432544794456331872364968835460411325575158463148960296789906396357579219800724731748260763056159376493776021561278127094695373710547461379548623774787472092801025186486483648917116998396923268655574462784004504413748988223127974085164748110999999395622490597010283230979973431396864359220958150180498065925403385834169673808433161974807477358874943681143390427434381569915118103836809550760450134438847485665170256800710992229173759460083515133213985000684295623539325187698635224782044152506075116083382092677506142123058585559986551681062554941162782786765510489384683466870811816453251959273711541127314565664935161740473886023550627229932903598184338381147786020740546411529728630630195103274180778804793639455603041811108856608290643970308344859906905206539365668068132159472635552985034903545429145712453682919575022319719178235527859256353789740316899065788534059683668125578902238158731746136471833253480453185295792435092268763100996997130449143114835632634431664417484081984487896834135180261342501650575432880130472146679575709943787434813066947197150421092459636128814211257164157974198752686670628232749538779393147652983142284355692219297050015767540925322628991623009494768438459254573072474400898647442491573166181325005366173750074577683889444556477309030804624361639196966838362560538938401889677893875904038063059403592561810177040180149540782675008261364871874994905587642540294925186542945174021071229888502431793542645533370612032118096171776730238324249354530315595592982175082919558512490180209512572246797471581252994777368018224026740896332442186924756415312162815147604878110700988246321860682872794985068976281320905040291573417683593418638873268180419474173641899495815275566211309479077839639782641021304523657814341303480365835427932863989482079239194950004682215439159293936377084306892869850799599395959035894468867488188176423982815329864276602128510389531284056614562363955478483794372233891712521602394134806415137036889388248428683070969789379858334649021781911252934022136665585739478257896898800149497258435603724413727787311647583564003391050551655489205295927169981242891399837464563236606162772211006946764356478031672515372929366540112196816288997277938004889789488809559626073407118951027926627642605179688239001004956651458750423442380216802991561777234893185960556925103330944638642269564860429452605163015641861072535682034286614923943186294619940482807013028757610303738815719642376455718853143188503125987484952084195659812613580575945921344514818914626829592531887328970065753865621441426809746384708992271592625972140944954211380920007684186955552603176025640725859901989982397770945482276156059418749568914138385464166906323623257715492379551410648697157092498949468157716653531074682378326516648065942582755926918926495933313062439354446327985618328060855912701926466817152405189895221175690405066950586290885507245732602525147758079263362675234403007089884262951522443565941936728913987008623857555035317467439470859991743515039030135172699254681038545154964655147991147484517555128275013365220945846784433432259890000217194944649239244075104701315293386778605604391466650264148939885111578755939630663762941186470848324331139055148446760159208416546694187557432512156867386904328821452795428159649630842673767560778254873691473001209923785149391020646442259127216867299612055680788120971311018158082283782748041270451174901636174955403900483064954655789414187400793022922746078309430308484903781657738428266447934932202229838496024515049108297503930620940235789207611508282153771334860411113467474176320011545710894480121652952992144387339176628018904583810991369614951600229490169643818397300704932679055039908479730866308516443631254636063014895663560238968361875491489458484352110032010093192693975196602229970813901894777031918282612568412081491469005882444813283234902458388772318799381539794948592455459003662330653146248407307527272989046329321677694264399434053848811929309496603455861410858204208054185669508357342997881680802419484356003844,1684159727355360367356039059885372348813584227815107845293804218245808307573021582347783548551456189512275901184633527748947657008719335242881698317309506419102964849569751754269754312267368240315958272504452032080341305354190485761382574947463437881675596615885813289228409169170123963869062821590538552381914889816821643499336832449183800711261679788048386229409307738372657428903126786911394042861655274554905334660660197097761526324805644842325516686582132832908000212698507188931399329055858893077614403345052309346514787184806075544874239627603324624064063083430012761769630918571663998594398027551130107655377223306752444445041619401428304084549002821553798713562983319736424506210318710953638322731627933547918430771615640813929169933663929280441843729617186724192396956616448744743219073625979468949591741600959077613940136301537390605760897233684743328895806790723261239962663135329291632197927432554925303988225777424416754366192117165285849799891999533559919790591029592590256575476227321819126028277504331340853450051203673181935718773845793919644052165980456366078151176695577620602155233519492644648422326112302380692289371245609851292875917932099115120369673247637912520449715540615315464574566789280582325619696561886421500830037423957751782728257478036075119872532054338680312227424069810118574550224914677402292858496744134005485932557668836333572,[⟨3,1,0,6⟩,⟨3,1,1,7⟩,⟨3,1,2,8⟩,⟨3,1,3,12⟩,⟨3,1,4,9⟩,⟨3,1,5,12⟩,⟨3,1,6,10⟩,⟨3,1,7,11⟩,⟨3,1,8,10⟩,⟨4,1,0,7⟩,⟨4,1,1,8⟩,⟨4,1,2,9⟩,⟨4,1,3,13⟩,⟨4,1,4,10⟩,⟨4,1,5,13⟩,⟨4,1,6,11⟩,⟨4,1,7,12⟩,⟨4,1,8,11⟩,⟨5,1,0,8⟩,⟨5,1,1,9⟩,⟨5,1,2,10⟩,⟨5,1,3,14⟩,⟨5,1,4,11⟩,⟨5,1,5,14⟩,⟨5,1,6,12⟩,⟨5,1,7,13⟩,⟨5,1,8,12⟩,⟨6,1,0,9⟩,⟨6,1,1,10⟩,⟨6,1,2,11⟩,⟨6,1,3,15⟩,⟨6,1,4,12⟩,⟨6,1,5,15⟩,⟨6,1,6,13⟩,⟨6,1,7,14⟩,⟨6,1,8,13⟩,⟨7,1,0,10⟩,⟨7,1,1,11⟩,⟨7,1,2,12⟩,⟨7,1,3,16⟩,⟨7,1,4,13⟩,⟨7,1,5,16⟩,⟨7,1,6,14⟩,⟨7,1,7,15⟩,⟨7,1,8,14⟩,⟨8,1,0,11⟩,⟨8,1,1,12⟩,⟨8,1,2,13⟩,⟨8,1,3,17⟩,⟨8,1,4,14⟩,⟨8,1,5,17⟩,⟨8,1,6,15⟩,⟨8,1,7,16⟩,⟨8,1,8,15⟩,⟨9,1,0,12⟩,⟨9,1,1,13⟩,⟨9,1,2,14⟩,⟨9,1,3,18⟩,⟨9,1,4,15⟩,⟨9,1,5,18⟩,⟨9,1,6,16⟩,⟨9,1,7,17⟩,⟨9,1,8,16⟩,⟨10,1,0,13⟩,⟨10,1,1,14⟩,⟨10,1,2,15⟩,⟨10,1,3,19⟩,⟨10,1,4,16⟩,⟨10,1,5,19⟩,⟨10,1,6,17⟩,⟨10,1,7,18⟩,⟨10,1,8,17⟩,⟨11,1,0,14⟩,⟨11,1,1,15⟩,⟨11,1,2,16⟩,⟨11,1,3,20⟩,⟨11,1,4,17⟩,⟨11,1,5,20⟩,⟨11,1,6,18⟩,⟨11,1,7,19⟩,⟨11,1,8,18⟩]⟩,
⟨2,2,1,-2,1,[(1,2,1),(-1,2,1)],1,2,1,4,-1,2,1,4,20294131748110528084893350006688130600349566861465017103399767495703778030737196465147156937049904991808183393361748172970929245167239609943066131855719517005109943304954921044055210397390868050352660100136610598019180978588160677307994920020062551035100285156111192750491197179337175932811376612508128504643777115570655943222113260617629776563899132451130634068112902553975890875575714351144535687278592672057827510787977023267547095596963879419872248148419881470675770467290084297790085977432420732177279178849290830855643274750926108684153787477023502556350827388902988185473188344020632120374740465769762532077320172667699138344184503991540691523367894921172614893946223302977316948170747425209622649470062996654621367221356732749602518775427047597103373099052858494713697032038694122448292061871694694683598492485348127406804657842782390757889597829219205464912912776012845659672096090690046470957397562762215696856995026856837686580382746876089909036729972125795016147342272301846503654248634945729687367106321503343698258372189118001356978494762708746453698867899357239032911905563843440633011664620983814845037882782075149600836946675855611803365036911522951116266296694764758105551213233471597529610871089911470438021457022055132648439589482484446970457101107985752744082524018446964085253603839655617300545702393285930993849891933973693336349946904235002343128696131193457458875807096888249795306178772828917548707060064397751282764599765867622752183377194738609091412409444314544953631188630501578728083882673851392495732914810112458086349765425478979064195803979810814932863282398041320790925987035522867528607008292640478574331255508354499715500099199836399182403263736548727293664727083090219275004439971040299008553949980505456912279034189487756835083934929095641771280694075595655707053972669486373980540694169915766197710483662687087561473604895474473645145380452527668424289737219627362156867957473847930353386354394097103894426767638226889909057049697882116765651598364096284300000688609013461422217949865261237615620304355673780751481078287990442976335828358089984243739178557571568098702110196501315663894509245638624675852147122425080860780405506662059451845487283965271094636473316840302652201610818543608444025179224808798994224143784615720915042392452159185795206988052392583128743502650501624805977846056052267549691414382953412883699332783373812472906483741388903461884689908390724822656476844643412174982215872721399943753570867149749256484839842202541713561304747439172935371543160954896695345116575768890252693421472595705021912630788108982248542694871541635631625175346271267542099159374508565554263703731856918627871858186877069105412424901623407017238298339644691062617114483532117260884852968347605149433610307941489415717323891101607813341133563198356877527297604942706716672636294346973742179079414014495634768576392844627973,3877244380018656552549520913157380208123579390193289374226945721844085938990891962837730982621431447512109781571419117196225900536880115714516849197825566369243952264234023239105379649563221456249111405414143672091044549489902737034312743666206931515908765356000530111336877363540485327416090311459682213525286067612194811527782438719502329269092584303737076353565566296227946276795705268794412826752028434407269807310154443737303216881419178699519797338241422662794349864753652086171574248371092469564416969596691277050901038049157981953316595315610683045190296141503308086706651709493966416673894217455670,[⟨-1,1,0,4⟩,⟨-1,1,1,5⟩,⟨-1,1,2,6⟩,⟨-1,1,3,12⟩,⟨-1,1,4,7⟩,⟨-1,1,5,11⟩,⟨-1,1,6,8⟩,⟨-1,1,7,10⟩,⟨-1,1,8,9⟩,⟨0,1,0,4⟩,⟨0,1,1,5⟩,⟨0,1,2,6⟩,⟨0,1,3,12⟩,⟨0,1,4,7⟩,⟨0,1,5,11⟩,⟨0,1,6,8⟩,⟨0,1,7,10⟩,⟨0,1,8,9⟩,⟨0,2,0,13⟩,⟨0,2,1,14⟩,⟨0,2,2,15⟩,⟨0,2,3,21⟩,⟨0,2,4,16⟩,⟨0,2,5,20⟩,⟨0,2,6,17⟩,⟨0,2,7,19⟩,⟨0,2,8,18⟩,⟨1,1,0,4⟩,⟨1,1,1,5⟩,⟨1,1,2,6⟩,⟨1,1,3,12⟩,⟨1,1,4,7⟩,⟨1,1,5,11⟩,⟨1,1,6,8⟩,⟨1,1,7,10⟩,⟨1,1,8,9⟩]⟩,
⟨2,-2,1,-9,0,[(0,9,1),(-1,-2,1)],0,9,1,9,-1,-2,1,9,11411013829140742420562934326161342494224094286233953686150243139842767880497586290934649532401064362779530718455859359975225296327203189035224745890864992954582262763614495930340510038162082539912826550919533000828330138676020416109960681739410836089582953201747150919301451757974011700959571161401682115837074443671712941796436905530796703093225079976610221323249219233162605733160860361301216527801579510824757851609556484190931112393757672857618488298596820912240079696362100706050950790979977102314723244197878039085158897533000548761620572849677145262035759399350665020431111036019875339132370883524752148755600497415368870605148214607557560722466120490617901780612892003833151102626479790210644288925576303628596870488108116617186188262525640059279963782999167424548648619303807721862726022005329453781075784921865858102713820646472379407849631747685016248268606006249216668778817652928000992696498377889443353706534024374334109467019291091835149616897613033536665451285503399171976031356483334685247942962867972866749756914510891017915710185107403765433676215181584649603225662797472982786500787299242486176843060587439975176260430031502314381451906228329230270228003490956940971656717450579695559624186789724781005479646270513698412575662766374031688661427898918971483559104296189089677750493777211102019390383485136509887583102811291988661162203454362460438010414005378983862141431049893483836369057039982881333804725434354731905685457943590829647513475688268256207188584830115557054167913147444954712312398624040727110538333556961171110746170882199569754645877856637001908609421890432700741496941686742132536008105424083516633100880477028162763615066921387630686898624484802132519417651970676519295611565675836193674423163813451957635973122008222967352468087842847386757460149568725638356549331165131080827814715614651778444192866127158716257850534566753339760922365484337827659610576496397602888769010808607861871693208695610314792720379175430083858810749935969653270081118648119811241317226283742542149721249593533743331941753703760302560220264348446670812868039257181906885567936657681149726351863565367498874977657096408846653507604458888004633663336391806758789193957512402879447725666874091497219545172279077427663898285068351883264707960093404497273487291934417371243032786556328698584509400151850156956110796212032325251987568663737251137799001005202430623173923731082287319984319785841066353469788455873228159352242969109526213405922077607874477492934406801174194191664930304589134463602908963023237925945732061472457208402762233331987380917197957133370597115929897927618456010224337761422831949463528899300712310548602835946826502028903059830706930271412504030798737563224908546270604437804963605577113484362309378807439473683581768042009620757979208131674481580387181246910078092205143051259538264986899273531171159290578622276772986828829193585513969246658311496642612990063893455356121043369782825967012381210454170540937341692754753390253320135591905826940981251758825887148955215237928107219729579183374064616376835558700724480423036301306872432883994745789386980145583978051335806691148634729438641903572700739528774371504506737859986134681431608967772227831433484862469978379896100784136977943786590576661703419751490886107859688840443062941162931001029755532391615725923194235642144319906166769967189949453488110365031665310440217013112517273207394631235232721060018802671310361130660758589168770050617079012969977849789685915122510018372266909674147720312940992684063524638432841963841429281673470578949043227773769798017496520317218527832381338791949626885885565553268930259034140574330553656551724181359838735588592357272121697136582671614119300600007283087656125842606813074262886890561188057174132406020797624734090872821591712772774696458880676913758431042913463315588565130563410352465644936507793615699716193344635661967863388918629836356892173158871251696366024631759580664459474849770058537767320146606958279140210488226200306176783328980249190242305693434089030396588609005710499269182191712851616679573313812167450513456349369489951466521402585226501308102714262773170039296329253993724857598542730973905781040095934045874520488976830876249139639329017855039589953111832993007266200627047430287142846035818138373804330242485521029175747254753597222192879659093035180423074705813026477834710998345805040757527281056847071802908690816335043036084439517560328445328444469880556323271958810564820405857615955977854714521123530011713036543793672516495052945650884947619467581010169983315331925715675550534350474144137949230820001305385184456308473537476410826424132402252416122215154735110022769941680703607501790005463987809660050409885580426735863842995526763911781048886031142515884417014516645677229896588643435953823897096689064247411798760739874595150767701305082547377771537987842934968757209565354495769329723203680426199823369239849190125465435442830584157082753271854781746070895608171847048518915817440295284562570101729900706937459944325084095211451467455831745428093465208338817325991037545534450842571208163002389815640000254820010515641250200751310173129151296594392576195578114231821974876578434898048083843432831860973584823941003601445249100615560036155545158753494983647031879297182173655362780051794770705865036597543497262878849233574643032534390987926340929657251980591597626175929475279279606114226621132208613056275563312879961316955663793531399178201504059545264239633130004178264754663750707653956311002178304181704719870725248408699973052336803071427620588869456074394161097437896933184557928667824370049177716240768984531455619006217978027129132271403107525175885745674692979131361641562906693052029624099298364550756245814068428439284000125885991695996692415826359561474546762106360875881590325458141511748065616124569224239653405303891259752425282522377351432881430722750163737392997857961040568298925081517550694917915586092051322676863855543463036742831335598582375478849875015382417977600655414184714966843352843445284282157690066315458819840682706717683378325034672218610794248630786554522351318579059764271619381274065058675997002577179451586697394622581518431632342280993429652797082423651038268874545301358337778397458395269931213358870179443221521807101686999786556596923035960495703649483423481199930419405943233188872132307559033917018344084177922478105725849978283783138728207999195288773975893764948199884989721552915646837975003875422721832369383018693155979,969228945726808669773139674505906488825783896230657693848433333253367709438846258886538737480715636938101845730222334281980833451068029638335840157765655589618980076231451332587633318059823988105955781985120049460340986392950090942196487438246187703908247370263413910593677983609877745580978098353631703765477847222771276538986366717198097546651926644005616329642754944032871060595244397195930023650647985094288230942837665880708599413801463570608899565172836317669679091351242149692906828839258437738197826988776437100905467786601176762390513055697402672808318571888490697568216346894636886007264910056587633743473907696194876630431211502390769884009824352525869616720790519025004838806234022055120649704035861128755605840281084650970574927750939297577145136307577664195572631481091870036990882918399188137070794440913683941716702850027826126889211313991597227123824451564579171672261149526705826906642013219896228600306699257228628895264794824946568822096398000897642423144926767977087875090550780285809696725107816416402929039651324908779757073523507444848005459881392957632340730481863675848881646247561305124373525049867683639476981125477778608179214762911585145819275513733954789028548661201457338506410950741407473310292953216782211207955461111129800822232143984187953850725133481613553767268425016731754159115973373478129504488757690794254379747916640868550,[⟨-11,1,0,14⟩,⟨-11,1,1,15⟩,⟨-11,1,2,16⟩,⟨-11,1,3,20⟩,⟨-11,1,4,16⟩,⟨-11,1,5,19⟩,⟨-11,1,6,17⟩,⟨-11,1,7,18⟩,⟨-11,1,8,18⟩,⟨-10,1,0,13⟩,⟨-10,1,1,14⟩,⟨-10,1,2,15⟩,⟨-10,1,3,19⟩,⟨-10,1,4,15⟩,⟨-10,1,5,18⟩,⟨-10,1,6,16⟩,⟨-10,1,7,17⟩,⟨-10,1,8,17⟩,⟨-9,1,0,12⟩,⟨-9,1,1,13⟩,⟨-9,1,2,14⟩,⟨-9,1,3,18⟩,⟨-9,1,4,14⟩,⟨-9,1,5,17⟩,⟨-9,1,6,15⟩,⟨-9,1,7,16⟩,⟨-9,1,8,16⟩,⟨-8,1,0,11⟩,⟨-8,1,1,12⟩,⟨-8,1,2,13⟩,⟨-8,1,3,17⟩,⟨-8,1,4,13⟩,⟨-8,1,5,16⟩,⟨-8,1,6,14⟩,⟨-8,1,7,15⟩,⟨-8,1,8,15⟩,⟨-7,1,0,10⟩,⟨-7,1,1,11⟩,⟨-7,1,2,12⟩,⟨-7,1,3,16⟩,⟨-7,1,4,12⟩,⟨-7,1,5,15⟩,⟨-7,1,6,13⟩,⟨-7,1,7,14⟩,⟨-7,1,8,14⟩,⟨-6,1,0,9⟩,⟨-6,1,1,10⟩,⟨-6,1,2,11⟩,⟨-6,1,3,15⟩,⟨-6,1,4,11⟩,⟨-6,1,5,14⟩,⟨-6,1,6,12⟩,⟨-6,1,7,13⟩,⟨-6,1,8,13⟩,⟨-5,1,0,8⟩,⟨-5,1,1,9⟩,⟨-5,1,2,10⟩,⟨-5,1,3,14⟩,⟨-5,1,4,10⟩,⟨-5,1,5,13⟩,⟨-5,1,6,11⟩,⟨-5,1,7,12⟩,⟨-5,1,8,12⟩,⟨-4,1,0,7⟩,⟨-4,1,1,8⟩,⟨-4,1,2,9⟩,⟨-4,1,3,13⟩,⟨-4,1,4,9⟩,⟨-4,1,5,12⟩,⟨-4,1,6,10⟩,⟨-4,1,7,11⟩,⟨-4,1,8,11⟩,⟨-3,1,0,6⟩,⟨-3,1,1,7⟩,⟨-3,1,2,8⟩,⟨-3,1,3,12⟩,⟨-3,1,4,8⟩,⟨-3,1,5,11⟩,⟨-3,1,6,9⟩,⟨-3,1,7,10⟩,⟨-3,1,8,10⟩]⟩,
⟨2,-9,0,-2,-1,[(-1,2,1),(0,-9,1)],-1,2,1,9,0,-9,1,9,11492666854726596979528881413287793880253331629789433215878018123002859061186160951643449954113741014292222538334244817090998735474360583916365675235305885754425070697255908975508763390425521576885787897847273759443740280646661295927669633331430321978988077197935655689664664607563329404757771758556226267815358640285578171040720182453022767218684259236240742543267811327599539853808594263098115825627576769457250080246928581907338871809327983897658335089560354882400189998751564650587404172203671391681662500232139722870150385813179620869531708675182899427539374733388991696591806049907844454354165278374334781579726780577647783616619501099487427653328836777995845526476461307879378232080349562039847434342391321944947510939122049950746118759106782227510590870089941728978295943684308377183231736807443364009190563015693183111087397638391415665888132142102879676262969970551754095814095002551470256999141740876509383796755107831333239743234878470343316073034752481110668162196261110132970733916822638305224626832376794707770491055716972133881124191020906797280676861984088558182647788675072917044572501796128001509768532927868571205292721883606489567266109708330405471528925182352040868635389538588865065491251453206461917836694479071160131398534930964675268840877348715109205234858931552434029431315708490453099209195206301861429398584976143898816076506440057362693983470349912686899499102464574385238502311374519270581536124851651343412487087755361886483766180068011483025476658247943707854431826912927116768426809638558496609146590813472876844176815188281725326667177983238912015561566326010648516475418029660869113206084174384986546926861641391262928906279866448697187041754001413046925878129080891987497463929058040778240762118725420057889339311384025612044545641466024482965814065402359099619893333247110138118885877898540073904861497974925496844389423776928167064223612858466769929507834323588044920337727749901087326353534149049236066194893809099481681530096460049509960097004514890769315398879200087998721759622255832579442295562937908924756907808136304501525622328593426911046074060874141565470512426643617702337191311342366150433508401220339888916621821320723360151397305157219754952024261293171416030335711454099553141673127613116650598593291330576904945564751010579201804517698882100500941852155280996522291843495682543527759346394060661744746204496164715394424131777909232649949910967788223050775678142246421285130340953675588929189841747369537544917119581577028550094709781469468529706593483870296943899273776400656552359563689415850004757830597449587679334711443070172218018194702623813218641013181541081142325145162713093129394542178917556783055934757477716096886797010883512535072688502078045876425125686025791207441421729837983551733243418930802398472954105390646502029784028864063299533984240685698050562448578754906832025225013930520860034239501968962078880754633099839433399250699039469176532685960589839343307980933208186328522067068757875090873278644366225866232880958225426649167058549539899894743811363556506778819773986083601839761574444702029756161552705659673028963163301112915743793892105972819947567393597675383214538329186536127030437636889755344672167289417850770733422947173225249379895110590478693629793688707702948490304108855891438524123846653723710787667710521410845702749348744185362633227128843874001872134797283148965752112189702594850396029794806537953062485013108975404082751280710492354936597580213563339529772256774890147156750975700950048300205870560885715744965594274092885203835782605451347114906805798368890157839912401369807809079606307797494770593595914766970864109780381653887676746600050632207899058642369816604312186840103815057603221026996545601880744579014184183228393764349200025505178817010706129287256128350052556062195906748578235076570305112644535697147561476560597336911378790731216265468831368851014658352518867823919580047811277862826113734609500615460508165408718707320613638559519619733581272235386069442427588416458659328586302056699081425971763300841854455228979599873478587171411999266002971381690723291358911777732079057991982793312797094590808484355168986898010264551276983053183780357852632432774263619268802705895622518339426161626732664739782144655090827245841551763013910890340879718612015479370253184339600871314571808628541108798923423968722366951972264028423642617479397415160147934475526528871599795028046857605020795424189592663321697158775389517803833942180726285333892516729734065879342092892524556538667048250017575981559445891402718484462183683064600750057848373020839032898221245347302012828947458402986563339584523766004820619121840243521984778230119015054448436912832031338661052899862034189294293187027215236660435676383869245828821442892225005447209281947102107544965491289920228514501905494562015169542637960020068333535635493794999637844467255540046015795806383187133503137488315269961922398496074277435429059280498348445431364513611881903847344360804387506599918278090743486958339514127439935387896202358777419565667724248634684901352882238674022593788278011436726066905416426466997078823805766683673685685574117497140295761346152052320730567913566787065605157643113637663479128140116209424635857628190123941898867327713692788083435660345461419849690240813862910797081101458305167719511487680441084641123180283023256829445576310901437693286597422072913826906898300312062436547547251287325088677144963907409054314748871187345648263059600367953849465526931217523173802747399637098280920695099334052287509798251775449996083807148029263084883833851232375531001834014194080122485232809642860714058311319032140977346707718427482531043194194126004943609310293446338252109654835107132582393636158189601693728033058698333784986508981176418146801675681211684013444988734498628340413940000338824245791816117726200127439069465940932883887296840776713115810419315846838928258585208285469367797536680770727002136253298900090218068490794326971110854967609675323632001305346529829170753582498015065032780706152210989045763648641757810755112637160439855966519328342385283581053336788674277939548959783314447579825435800511406451524812715058877733147104047944776391525779851466171792705216132611487533880198724830684159696390498271698309113547747707126873862794975591839228320414666614536864813393172192616839023203881703220334578616471922527135655675912111523862501919898910654158346432042979173377329921211606266648292149354624617978892245851694539806060340364,972305863014830297700959066307143405499034561139808902837989981587125546373747505183696432225711583065045906385695784297447144618188303789172364707085626227902263926959165260592446226190176018404495053812331235923070082213247487701422099441141830503432836297637868382468871084504134798400642354470778737939012688349298170879318873357176043523024356073122886777347794500571882924827981740410198512235832088965821327847740892206921057055713232400813925479291462089656540466207058519921227146541739793821034305401809313416760799774164239792647215223123700273603180738844378168352997447909358819377307421679938661468073833576857860166132636888259516540703243832808410759757074873275218012904711896837052518432002882660576659624634346468417033376071353750891964783863266223663408417750053413262266262136700494340388316888504710877648564312151839349257456872755950245593036248047733594795585481518781027914509374344964708897597025692905326340274286369960545414853284690207445682786467102299316197438254323587833201553062717308982951085911849936743516585801923347514128213632545107559753082275120439086713152465383175472489428302667717482173722066107593449344992796763173929912893039030759777940583182171650621373624699418391289366396800650397643511174447169843055732187247212476779750221587792703802592786927482697157925260438623777524694929800549031637114464824503765020,[⟨-11,-1,0,22⟩,⟨-11,-1,1,21⟩,⟨-11,-1,2,20⟩,⟨-11,-1,3,16⟩,⟨-11,-1,4,19⟩,⟨-11,-1,5,16⟩,⟨-11,-1,6,18⟩,⟨-11,-1,7,17⟩,⟨-11,-1,8,18⟩,⟨-10,-1,0,21⟩,⟨-10,-1,1,20⟩,⟨-10,-1,2,19⟩,⟨-10,-1,3,15⟩,⟨-10,-1,4,18⟩,⟨-10,-1,5,15⟩,⟨-10,-1,6,17⟩,⟨-10,-1,7,16⟩,⟨-10,-1,8,17⟩,⟨-9,-1,0,20⟩,⟨-9,-1,1,19⟩,⟨-9,-1,2,18⟩,⟨-9,-1,3,14⟩,⟨-9,-1,4,17⟩,⟨-9,-1,5,14⟩,⟨-9,-1,6,16⟩,⟨-9,-1,7,15⟩,⟨-9,-1,8,16⟩,⟨-8,-1,0,19⟩,⟨-8,-1,1,18⟩,⟨-8,-1,2,17⟩,⟨-8,-1,3,13⟩,⟨-8,-1,4,16⟩,⟨-8,-1,5,13⟩,⟨-8,-1,6,15⟩,⟨-8,-1,7,14⟩,⟨-8,-1,8,15⟩,⟨-7,-1,0,18⟩,⟨-7,-1,1,17⟩,⟨-7,-1,2,16⟩,⟨-7,-1,3,12⟩,⟨-7,-1,4,15⟩,⟨-7,-1,5,12⟩,⟨-7,-1,6,14⟩,⟨-7,-1,7,13⟩,⟨-7,-1,8,14⟩,⟨-6,-1,0,17⟩,⟨-6,-1,1,16⟩,⟨-6,-1,2,15⟩,⟨-6,-1,3,11⟩,⟨-6,-1,4,14⟩,⟨-6,-1,5,11⟩,⟨-6,-1,6,13⟩,⟨-6,-1,7,12⟩,⟨-6,-1,8,13⟩,⟨-5,-1,0,16⟩,⟨-5,-1,1,15⟩,⟨-5,-1,2,14⟩,⟨-5,-1,3,10⟩,⟨-5,-1,4,13⟩,⟨-5,-1,5,10⟩,⟨-5,-1,6,12⟩,⟨-5,-1,7,11⟩,⟨-5,-1,8,12⟩,⟨-4,-1,0,15⟩,⟨-4,-1,1,14⟩,⟨-4,-1,2,13⟩,⟨-4,-1,3,9⟩,⟨-4,-1,4,12⟩,⟨-4,-1,5,9⟩,⟨-4,-1,6,11⟩,⟨-4,-1,7,10⟩,⟨-4,-1,8,11⟩,⟨-3,-1,0,14⟩,⟨-3,-1,1,13⟩,⟨-3,-1,2,12⟩,⟨-3,-1,3,8⟩,⟨-3,-1,4,11⟩,⟨-3,-1,5,8⟩,⟨-3,-1,6,10⟩,⟨-3,-1,7,9⟩,⟨-3,-1,8,10⟩]⟩]

def cfg : GalCert.Cfg 9 := ⟨adj, (0, 0, 8), 9, regsData, 0, 8⟩

set_option maxHeartbeats 0 in
theorem hh : cfg.head = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr0 : PLift (cfg.regOk 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr1 : PLift (cfg.regOk 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr2 : PLift (cfg.regOk 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr3 : PLift (cfg.regOk 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr4 : PLift (cfg.regOk 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr5 : PLift (cfg.regOk 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr6 : PLift (cfg.regOk 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr7 : PLift (cfg.regOk 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr8 : PLift (cfg.regOk 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr9 : PLift (cfg.regOk 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr10 : PLift (cfg.regOk 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr11 : PLift (cfg.regOk 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr12 : PLift (cfg.regOk 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hqAll : PLift ((List.range 13).all cfg.certRow = true) := ⟨by decide +kernel⟩

theorem hc : cfg.check = true := by
  have e : cfg.regs.length = 13 := by decide +kernel
  refine GalCert.Cfg.check_of_parts cfg hh (fun r hr => ?_) (fun r hr => ?_)
  · rw [e] at hr; interval_cases r
    exacts [hr0.down, hr1.down, hr2.down, hr3.down, hr4.down, hr5.down, hr6.down, hr7.down, hr8.down, hr9.down, hr10.down, hr11.down, hr12.down]
  · rw [e] at hr; exact GalCert.Cfg.all_range hqAll.down hr

theorem hV : cfg.vbound 23 = true := by decide +kernel

theorem hball : ∀ n, ball n = GalCert.ball cfg.adj cfg.x0 n
  | 0 => rfl
  | n + 1 => by rw [ball, GalCert.ball, hball n]; rfl

theorem ha (n : ℕ) (hn : 1 ≤ n) : a n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a, hball, hball]
  exact GalCert.Cfg.card_step hc k

theorem hrec : ∀ k, (([(1, 11), (-1, 10), (-1, 2), (1, 1)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide) (by decide +kernel)

theorem hgfw : ∀ n < 23 + 2 * cfg.L, ((GalCert.csOf [1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1] 11).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 := by
  decide +kernel

theorem hsmall : ∀ n < 11, GalCert.conv a [1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1] n = ([1, 5, 4, 6, 4, 4, 4, 6, 4, 5, 1] : List ℤ).getD n 0 := by
  have e : a = fun n => if n = 0 then 1 else (cfg.A n : ℤ) := by
    funext n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rfl
    · rw [if_neg (by omega)]; exact ha n h
  rw [e]
  decide +kernel

end P315304

open PowerSeries OMA.S_oeis_a315304 in
theorem OMA.solution : type_of% @OMA.S_oeis_a315304.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 11 := ⟨n - 11, by omega⟩
    have h := P315304.hrec k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    rw [show k + 11 - 1 = k + 10 by omega,
      show k + 11 - 9 = k + 2 by omega,
      show k + 11 - 10 = k + 1 by omega,
      P315304.ha (k + 11) (by omega),
      P315304.ha (k + 10) (by omega),
      P315304.ha (k + 2) (by omega),
      P315304.ha (k + 1) (by omega)]
    linarith
  · have hD : (X^10 - X^9 - X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : (X^10 + 5*X^9 + 4*X^8 + 6*X^7 + 4*X^6 + 4*X^5 + 4*X^4 + 6*X^3 + 4*X^2 + 5*X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 5, 4, 6, 4, 4, 4, 6, 4, 5, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from P315304.hc P315304.hV a P315304.ha _ _ 11 (by decide) (by decide) P315304.hgfw P315304.hsmall
