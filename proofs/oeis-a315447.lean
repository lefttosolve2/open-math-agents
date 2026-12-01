import OMAStatements.S_oeis_a315447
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


namespace P315447
open OMA.S_oeis_a315447

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 8) := [
⟨0,0,0,0,0,[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)],0,0,0,0,0,0,0,0,98292656313104946302656190604202802638926784074830943585532810864380807176259983326509835553118913858265258923523555632395596357266691470060115650284533999627,1348943027758459469960020810532896,[⟨0,0,0,3⟩,⟨0,0,1,2⟩,⟨0,0,2,4⟩,⟨0,0,3,1⟩,⟨0,0,4,3⟩,⟨0,0,5,0⟩,⟨0,0,6,2⟩,⟨0,0,7,1⟩]⟩,
⟨0,0,0,0,0,[(1,-2,0),(-1,2,0),(-2,-1,1),(2,1,-5)],0,0,0,0,0,0,0,0,211991077171903018204183286609748581004138174228788879175784221608970368689176999224916013167049396913219100066146108744356162638644114768424643921881344405787,1359285669198959941928662427256865,[⟨-2,-1,0,11⟩,⟨-2,-1,1,10⟩,⟨-2,-1,2,6⟩,⟨-2,-1,3,9⟩,⟨-2,-1,4,7⟩,⟨-2,-1,5,8⟩,⟨-2,-1,6,7⟩,⟨-2,-1,7,8⟩]⟩,
⟨1,-2,-1,0,0,[(1,-2,0),(-1,2,0),(-2,-1,10)],-2,-1,10,5,0,0,0,0,186330721038225348480453827837355328056004246973367341810447571459680261146944779779629430866315038540466105304728440686831580783063541854611957595995385828523873469878363304554634544435097048919102174055225061231294593915564256086095438475791090525991919612445140669133480626298735494509039485936805719127617815763227,7059645426165942402975215865906938731359988609793764900151296034850,[⟨-4,-2,0,19⟩,⟨-4,-2,1,18⟩,⟨-4,-2,2,14⟩,⟨-4,-2,3,17⟩,⟨-4,-2,4,15⟩,⟨-4,-2,5,16⟩,⟨-4,-2,6,15⟩,⟨-4,-2,7,16⟩]⟩,
⟨0,0,0,0,0,[(1,2,0),(-1,-2,0),(2,-1,1),(-2,1,-5)],0,0,0,0,0,0,0,0,103441883356279878647961293167410348144121389570572980170136333344571214527139953668602883174088461594932666221304690074511610251885992644719625736449113618447,3310948922955571075115888301099043,[⟨2,-1,0,11⟩,⟨2,-1,1,10⟩,⟨2,-1,2,5⟩,⟨2,-1,3,9⟩,⟨2,-1,4,6⟩,⟨2,-1,5,8⟩,⟨2,-1,6,7⟩,⟨2,-1,7,7⟩]⟩,
⟨1,2,-1,0,0,[(1,2,0),(-1,-2,0),(2,-1,10)],2,-1,10,5,0,0,0,0,90902243467480756918687513517200278681194096703174670526784137220150443564512563441722621568710710029668791993596558459605329284964953258043129343813707202423933825603508385566932735504945227127632557570603147284230885324178560986084147498350487890252629738377975751059434238968254612202255420738422497000038558889999,17191635391932775652282537780021492084109338262772889866290900568100,[⟨4,-2,0,19⟩,⟨4,-2,1,18⟩,⟨4,-2,2,13⟩,⟨4,-2,3,17⟩,⟨4,-2,4,14⟩,⟨4,-2,5,16⟩,⟨4,-2,6,15⟩,⟨4,-2,7,15⟩]⟩,
⟨0,0,0,0,0,[(0,1,0),(0,-1,0),(1,0,1),(-1,0,-1)],0,0,0,0,0,0,0,0,98722754162775222507903508704050115704554462395867636825742735094378986978620082644082143365887489445272632737164942239082070286919496574101707352550173472768,3296054456283385841441975551215653,[⟨1,0,0,3⟩,⟨1,0,1,2⟩,⟨1,0,2,4⟩,⟨1,0,3,1⟩,⟨1,0,4,3⟩,⟨1,0,5,1⟩,⟨1,0,6,2⟩,⟨1,0,7,1⟩]⟩,
⟨1,8,0,0,0,[(0,1,0),(0,-1,0),(1,0,2)],1,0,2,8,0,0,0,0,14191037739257203895862747893118160538569492349568734099341830361951610637390690599636136531929536339967922649056861805855731800782222098677460236746960592769254208510670735333756314035579431479062752807602078969270481815699964486752827406154285372071897220304737283736667605207890486147445705454517451090264008523076730027198712400234684906219306339877154627823038553689746432724499101233764425046861818019341485370922495493354497488801944049181253662664598920704514937672444452071266072822336204291121121163595595023483645287671709752250737748660064059234511785872615639117452180490394887333054875037926118941273915358885694909053791242531829519348952237178754350149816561369125058983318580967525064982083307761632734524654482572073097752182774663952328413904021524815689949952326344478361041538261373168884165317012526668971975671873331460183101707465184086758188700399938778652400726197715520131147865498286144164733248450249363396670092630646004280608839962419523015703446315358750519482043741963241435273498791344627837881564671651229979745629508195211252111227165261924304222410936705393956632526272732205652857132691844821260823539901671867004430981744985419057255278086122959911772076597581203675236092830979366370801401024434631515004424804122398334583805206233012517706091881564497405523435453917884416692954168393959644681608626617217399133380000679389892996911524551846507388260615557642775986109331165230494605354957468978072833855491160678833233391537009452475117248747576770540444229906271740357262876830579354151969073098984699812658538611789590106261405221137245199890390834413253697578706906816534442412801613688978506362003482294704086819371079592376632965245211728965167592471439587599579534421187779260976890169651076661863053823816217792894528162692388380036956260539290606897933386660491512700993265549615496428782344610544122966695857154099745264188688111684209000926199592471478495357351584791260097018446067630423970524213947185891683328375292789606820792132253889204299944736731259223866713549439938141692215222232480500541992512098101729799690688577151483934269133808859817686263400364658663130325741435624955636205069411126080234130862201711262719498587080848895179588537795200211241746272620925793390728539453418613821269837894936937434885318275395205015754590830081565283167662917150533718390758409613683402249070445364950449796910822608142920698411064425167329098877066423397405313852079565842270433261186728931941628928194129826454562153307997885052719851334550131003168931444354612412092167342763780477562885,203439774214964114665225069093794612509862582174265351273607681010767660230973961183785370715346662663957483042262564353029184265442223021116466528908085638310112845409728961239810210908165443994830726218951663897953132432962427729679290917140559964793791415079900218823970637900581209799847077101149066514593608871697975028213908581632181043510038934571809306439355906640115068114546635333071970106041664471021519731899249011334000541758560719915551778926724859023485811403537109743365114115707659428848353044767503456966890883371128428549,[⟨2,0,0,4⟩,⟨2,0,1,3⟩,⟨2,0,2,4⟩,⟨2,0,3,2⟩,⟨2,0,4,3⟩,⟨2,0,5,2⟩,⟨2,0,6,3⟩,⟨2,0,7,2⟩,⟨3,0,0,5⟩,⟨3,0,1,4⟩,⟨3,0,2,5⟩,⟨3,0,3,3⟩,⟨3,0,4,4⟩,⟨3,0,5,3⟩,⟨3,0,6,4⟩,⟨3,0,7,3⟩,⟨4,0,0,6⟩,⟨4,0,1,5⟩,⟨4,0,2,6⟩,⟨4,0,3,4⟩,⟨4,0,4,5⟩,⟨4,0,5,4⟩,⟨4,0,6,5⟩,⟨4,0,7,4⟩,⟨5,0,0,7⟩,⟨5,0,1,6⟩,⟨5,0,2,7⟩,⟨5,0,3,5⟩,⟨5,0,4,6⟩,⟨5,0,5,5⟩,⟨5,0,6,6⟩,⟨5,0,7,5⟩,⟨6,0,0,8⟩,⟨6,0,1,7⟩,⟨6,0,2,8⟩,⟨6,0,3,6⟩,⟨6,0,4,7⟩,⟨6,0,5,6⟩,⟨6,0,6,7⟩,⟨6,0,7,6⟩,⟨7,0,0,9⟩,⟨7,0,1,8⟩,⟨7,0,2,9⟩,⟨7,0,3,7⟩,⟨7,0,4,8⟩,⟨7,0,5,7⟩,⟨7,0,6,8⟩,⟨7,0,7,7⟩,⟨8,0,0,10⟩,⟨8,0,1,9⟩,⟨8,0,2,10⟩,⟨8,0,3,8⟩,⟨8,0,4,9⟩,⟨8,0,5,8⟩,⟨8,0,6,9⟩,⟨8,0,7,8⟩,⟨9,0,0,11⟩,⟨9,0,1,10⟩,⟨9,0,2,11⟩,⟨9,0,3,9⟩,⟨9,0,4,10⟩,⟨9,0,5,9⟩,⟨9,0,6,10⟩,⟨9,0,7,9⟩]⟩,
⟨0,0,0,0,0,[(-1,2,0),(1,-2,0),(2,1,1),(-2,-1,-5)],0,0,0,0,0,0,0,0,104300821461315458903301039144052719871557549192158429944789943549460546402224927076163025949956116550803014260430994946424980358382111616174224371436927201302,3303026570785123544935896702898246,[⟨2,1,0,5⟩,⟨2,1,1,6⟩,⟨2,1,2,12⟩,⟨2,1,3,7⟩,⟨2,1,4,11⟩,⟨2,1,5,8⟩,⟨2,1,6,10⟩,⟨2,1,7,9⟩]⟩,
⟨1,2,1,0,0,[(-1,2,0),(1,-2,0),(2,1,10)],2,1,10,5,0,0,0,0,91656619145381600532335424430603426498651269075720661716611579740776910784434763942483944837547738051383281720723907517352324252338478998648942529078894360910547661860534477671951625712474642156202188717402150317599619828139875089350897581455253308203186377718609879383396593194832251644649300084320961785908854566934,17150495267312310251421593398457561514941475755279076847120400306515,[⟨4,2,0,13⟩,⟨4,2,1,14⟩,⟨4,2,2,20⟩,⟨4,2,3,15⟩,⟨4,2,4,19⟩,⟨4,2,5,16⟩,⟨4,2,6,18⟩,⟨4,2,7,17⟩]⟩,
⟨0,0,0,0,0,[(-1,-2,0),(1,2,0),(-2,1,1),(2,-1,-5)],0,0,0,0,0,0,0,0,215854202649965436212837616262708407939678712465405425206201180732521515981084145557047865611928179298601454681867606409344615788452873292912609701742396989721,1351795418554883971652501513588812,[⟨-2,1,0,6⟩,⟨-2,1,1,7⟩,⟨-2,1,2,12⟩,⟨-2,1,3,8⟩,⟨-2,1,4,11⟩,⟨-2,1,5,8⟩,⟨-2,1,6,10⟩,⟨-2,1,7,9⟩]⟩,
⟨1,-2,1,0,0,[(-1,-2,0),(1,2,0),(-2,1,10)],-2,1,10,5,0,0,0,0,189725410689493472978675781432771217672567973490540382850313627036432142056334162315234252929794531899852421721506039924468550636949898610249877498210366495304004508351830298090050406530106183613270462832418855593687973717493918040441256042840077648766835780212804258727487965998741075973661744913320421207510107080985,7020150943042697834669963721539504056249385477795064874129021096025,[⟨-4,2,0,14⟩,⟨-4,2,1,15⟩,⟨-4,2,2,20⟩,⟨-4,2,3,16⟩,⟨-4,2,4,19⟩,⟨-4,2,5,16⟩,⟨-4,2,6,18⟩,⟨-4,2,7,17⟩]⟩,
⟨0,0,0,0,0,[(0,-1,0),(0,1,0),(-1,0,1),(1,0,-1)],0,0,0,0,0,0,0,0,96149712636580083492244646833356146052890811291123814688445182562254428818319510626066663961824751068696320605094896752795199982405121961162418867560740712460,1352310224853915215765734348736555,[⟨-1,0,0,4⟩,⟨-1,0,1,3⟩,⟨-1,0,2,4⟩,⟨-1,0,3,2⟩,⟨-1,0,4,3⟩,⟨-1,0,5,1⟩,⟨-1,0,6,2⟩,⟨-1,0,7,2⟩]⟩,
⟨1,-8,0,0,0,[(0,-1,0),(0,1,0),(-1,0,2)],-1,0,2,8,0,0,0,0,109332494583072278733163632045763541633315680570835225789799339263278723209219659524290002347825516337960050831780309381271719677052418341322274004250230280008651165172548131169048648782941962937183538864481768258598159021387722902748888698372771964588451525279993347920480673733130843479568335695082648510730947775557483048526346431860558154234577090739922609499431355637398018236026058756038420124161811256120371821038167030689887089049254280429581808913850203887047502055573186091361799681615892361028384591066932161035995690695699797365863041342024683726932533187228007705831736639089324177304140640633054945301796953539849397611987153939430488285986704111132993982818578745919480421241876726695073896400429798357162247151291601333303457323794386905654833275732688346511882542078129211276792703010448195181742287044314329333692544620002368107285221558094237352437601445205958835198338355421045864442947578265042582245235410748412366722480359292067775687415039496429165301005099325546485935003593572683401527893172301496955390473086358730220075196740319918139299400231630910774000877494845501691346572101920220417548625562561277739863095726012882135932056954034513641507865255749248880976644297754354788264292258287498576865060450594511839746391130968355350385735473124436246432438600512031812735284660699537396605675565046481045334664943853607372314047543231158386822746172744832302172967886833181831165614963070120576535382393973758691149313059676709971199743296537610294481095674530493834966104420903950499661971092747613511056677643822470848991051394229587922650376028725378338651740782653346796901227755701337025320207084512003446280086382491903877990859843545056895602393637601525332490063985341097649665446322541149578822289928438365797918999160169930703570220921020331508491709937165918343769868045632348342369143978555253362567780258025911720123599065535024519654123553750552218961935434032094934186901338141437029445991809630678236450206398347286205631516214230772856676893659156455490198864292489023777820050691696788625073721229253385941082719774451287235479926374079112728872801611938844651291156658545142381714314110412475546131367617298280420157570866803254001215871485789814901481106544463552696781885510264758463235030806018934536626619904375549092153327790808951586183546859501038907287839424054050706183889057325911557375327489454853476449731157142821823637209350560882226267924538242921098989940968549800939414158913850498865312187119398025963454181158394700098184833329475422717005643919650154969271206231522214509306124,103236060060626066922017091904931048955090581188480162893105215747073451552369823459961858441718316362573848780563361312102478930009987612925104699083165389034444217565616015003197662889427286536230620511789273670280423253866568729358353882047617451305659429795881586210061478381893893105671026315878590279228507461234213236065407081787568755996391180568439590094929801415190225793681410177293730279504301686545918455350706981487006059645197928455166708605241614484404305390364487249634994152172848740995786877877244872638710225995999938604,[⟨-2,0,0,5⟩,⟨-2,0,1,4⟩,⟨-2,0,2,5⟩,⟨-2,0,3,3⟩,⟨-2,0,4,4⟩,⟨-2,0,5,2⟩,⟨-2,0,6,3⟩,⟨-2,0,7,3⟩,⟨-3,0,0,6⟩,⟨-3,0,1,5⟩,⟨-3,0,2,6⟩,⟨-3,0,3,4⟩,⟨-3,0,4,5⟩,⟨-3,0,5,3⟩,⟨-3,0,6,4⟩,⟨-3,0,7,4⟩,⟨-4,0,0,7⟩,⟨-4,0,1,6⟩,⟨-4,0,2,7⟩,⟨-4,0,3,5⟩,⟨-4,0,4,6⟩,⟨-4,0,5,4⟩,⟨-4,0,6,5⟩,⟨-4,0,7,5⟩,⟨-5,0,0,8⟩,⟨-5,0,1,7⟩,⟨-5,0,2,8⟩,⟨-5,0,3,6⟩,⟨-5,0,4,7⟩,⟨-5,0,5,5⟩,⟨-5,0,6,6⟩,⟨-5,0,7,6⟩,⟨-6,0,0,9⟩,⟨-6,0,1,8⟩,⟨-6,0,2,9⟩,⟨-6,0,3,7⟩,⟨-6,0,4,8⟩,⟨-6,0,5,6⟩,⟨-6,0,6,7⟩,⟨-6,0,7,7⟩,⟨-7,0,0,10⟩,⟨-7,0,1,9⟩,⟨-7,0,2,10⟩,⟨-7,0,3,8⟩,⟨-7,0,4,9⟩,⟨-7,0,5,7⟩,⟨-7,0,6,8⟩,⟨-7,0,7,8⟩,⟨-8,0,0,11⟩,⟨-8,0,1,10⟩,⟨-8,0,2,11⟩,⟨-8,0,3,9⟩,⟨-8,0,4,10⟩,⟨-8,0,5,8⟩,⟨-8,0,6,9⟩,⟨-8,0,7,9⟩,⟨-9,0,0,12⟩,⟨-9,0,1,11⟩,⟨-9,0,2,12⟩,⟨-9,0,3,10⟩,⟨-9,0,4,11⟩,⟨-9,0,5,9⟩,⟨-9,0,6,10⟩,⟨-9,0,7,10⟩]⟩,
⟨0,0,0,0,0,[(-1,-2,1),(1,-2,1),(1,2,-2),(-1,2,-2)],0,0,0,0,0,0,0,0,102585879654430127162321437241183075896919403815861274880052704403634137296237553359213464659704877593618462555235369859241630862244809622372897289850712129806,3391720758024556493912677591762989,[⟨0,-1,0,11⟩,⟨0,-1,1,10⟩,⟨0,-1,2,4⟩,⟨0,-1,3,9⟩,⟨0,-1,4,5⟩,⟨0,-1,5,8⟩,⟨0,-1,6,6⟩,⟨0,-1,7,7⟩]⟩,
⟨1,-2,-1,0,0,[(-1,-2,3),(1,-2,1),(-1,2,-2)],-1,-2,3,4,0,0,0,0,69312116984711063819446385483362510979193813844377246272056892341666519482948743902294413307354480091175353799596720252942041257777583819476927767256113793126951994192428053351127567321167938043168974574922766578453085687196784795435240816301487767166843411262208943413465505235782635610327384057832999730834327798805370330857942566735908246485366165224864548137661709409824180780518912441049345596559141202707146293064613472418744780282065845818028209203613420232064599152413642878721273986925318501806879862263262427444157081943826309339894849821563041286307078062482114011264611016133980244699319974011560614822459257693030767423758,202217597444154148756767365039141225261220058222702209630483919480139189050133618615629059285011916005695759391368460451819408014936110,[⟨-2,-2,0,19⟩,⟨-2,-2,1,18⟩,⟨-2,-2,2,12⟩,⟨-2,-2,3,17⟩,⟨-2,-2,4,13⟩,⟨-2,-2,5,16⟩,⟨-2,-2,6,14⟩,⟨-2,-2,7,15⟩,⟨-1,-1,0,11⟩,⟨-1,-1,1,10⟩,⟨-1,-1,2,5⟩,⟨-1,-1,3,9⟩,⟨-1,-1,4,6⟩,⟨-1,-1,5,8⟩,⟨-1,-1,6,6⟩,⟨-1,-1,7,7⟩]⟩,
⟨1,2,-1,0,0,[(1,-2,3),(-1,-2,1),(1,2,-2)],1,-2,3,4,0,0,0,0,69603487030537784435381297104950015524468850315320728613974877835993099149800844071628148685774354614304515284374711240726487031031422290310636424401455674043756186772430578458597919510929704332770599324704322374840437295475402144553705017952972218850817950059948834276425579445073233902664602846459398159201214058461951500153662764342620327506142126799191827837504265572432216493085355868847251279251153219832903887605125830953380569457279767692644839571154859684757690360227702606767228518569448750280081538446380282623864046573408914317991835511606306293701867606029343663955110475658817077579837251056103146046772079967939708090381,497602583107276672202598835289035754149720911797673628400038679278066476082665979017889907562647730799831304651992419056546670264961071,[⟨1,-1,0,11⟩,⟨1,-1,1,10⟩,⟨1,-1,2,4⟩,⟨1,-1,3,9⟩,⟨1,-1,4,5⟩,⟨1,-1,5,8⟩,⟨1,-1,6,6⟩,⟨1,-1,7,7⟩,⟨2,-2,0,19⟩,⟨2,-2,1,18⟩,⟨2,-2,2,12⟩,⟨2,-2,3,17⟩,⟨2,-2,4,13⟩,⟨2,-2,5,16⟩,⟨2,-2,6,14⟩,⟨2,-2,7,15⟩]⟩,
⟨2,-2,-1,2,-1,[(-1,-2,3),(1,-2,3)],-1,-2,3,4,1,-2,3,4,30603195440105519829025290775868507976213841645760128286196388173727436435361749798950441508372591062303993402429249879495625283450963975516396435475129760017721164089228263006168914521954239665300065046346228771418726123161273270271627080410997039919702160205497006469680569444358778147756720230347252247618023728571460535152383052102525497793625577275314194815234426478035352558828763921864252461595955423719143624971693631778645689154631741918984423743179615822540481712471166854161119261442813614246351609477743600350549852000715769213132565750832421099727871841637570984448381274228317742355712373983563414039498273527311191040212421107637421234719327962377339763117885710626018761733525853945807815859898690131777290618646773438147608620723660865294903563063267872134636581355735145528394082153952978741780381300624158839547350056334121034686706016625013190403588453325240123780759050427699186895734841020226655606479753012782982133292311748636931129046501063667617481699548954948333980942828586876664486209778727178027721598630781753637700605961663494372588300665891826748010083757464725713041757690809085108336389149044799643850131344385024869395932268982009117680253848648397668584063391886520860015352618623333373393481828780466633202072704337927606652459229771944496104709786674707645997275041431833336146167077633760078835342064533336517967144944297347908320937426779302684331232292849419385833024849896023049430118941125127969292782535486598776692110436175548800156631234753264552056065893012762897969234899510771499590115930055325190929163354549229126155714984381444191337531961200680417557626024688683288965920313085254404118051017070642698407575030304414347874619947321900090136422309947733692892656749087103222644220313369994538101930465229707116994066496648026765324498387152768084481700004896996448754666453487856469121712696632356733189876682340441063495441564195098825321843583556522690099265064310274662318824148951786588318259993913571762297470928496612655494397128299047922871489904299493466799899321760251629041288556761851385728443200240915755575693636158348453900266147243207581278865812063885329716186414508473878259862048173705576865847163116583788393845265771737626094697235592164219874204253973333004845658371899515080938319154689502863326820969384181054493844161127783259650057327202060086390004903770842987524190264123487438409354334243217003852036895971912275514163603038551529785206314576139939930834704378418189067542188620182307861519168087548849260101054209157778829295184278531639714898206240981995515918,186710762585684064597978083345600869151471827115592433325606206438414971446103723305724779271693585656651136524051507924432003065337926381966192862563213879925794401893179495886221542136589670187774783857774733528047948598741922396799483574411855732626434235082409957308157168285389362394360098653206668326510993093788158132455003000479389207019951922309394238720118938029648554179668887686738299620981745327609675744310238407841208708070944876203853044938130039525406159951604394347068909987758238335837116786978418981918671170257067706416,[⟨-1,-2,0,19⟩,⟨-1,-2,1,18⟩,⟨-1,-2,2,12⟩,⟨-1,-2,3,17⟩,⟨-1,-2,4,13⟩,⟨-1,-2,5,16⟩,⟨-1,-2,6,14⟩,⟨-1,-2,7,15⟩,⟨0,-3,0,27⟩,⟨0,-3,1,26⟩,⟨0,-3,2,20⟩,⟨0,-3,3,25⟩,⟨0,-3,4,21⟩,⟨0,-3,5,24⟩,⟨0,-3,6,22⟩,⟨0,-3,7,23⟩,⟨0,-2,0,19⟩,⟨0,-2,1,18⟩,⟨0,-2,2,12⟩,⟨0,-2,3,17⟩,⟨0,-2,4,13⟩,⟨0,-2,5,16⟩,⟨0,-2,6,14⟩,⟨0,-2,7,15⟩,⟨1,-2,0,19⟩,⟨1,-2,1,18⟩,⟨1,-2,2,12⟩,⟨1,-2,3,17⟩,⟨1,-2,4,13⟩,⟨1,-2,5,16⟩,⟨1,-2,6,14⟩,⟨1,-2,7,15⟩]⟩,
⟨1,2,-1,0,0,[(0,-8,3),(1,2,1),(-1,-2,-2)],0,-8,3,8,0,0,0,0,70477170703496397020613246956750161047045803586959890616055082817805349662243046610915353075066788771062957391978814539792728462808008909733363922261525392847048765693150734605760770441217197543345326680511878026028407368032794268934444890078996267057167326914900624743089022746711326472739487801967549615062971714226218312563488245059833940773357806686012438928669530589354760353673505868602474731656523818694582297944774073953181882391028083513719435659607360047943873741204410436132147976186469792895656273614698256368215753415028966268802284572995140084387987147253146513273096361175351496724876298953253128169472983077003353661443,463574304133519929853230392083355528939043404305230821547632521431440892716154856374916851852325662143221615746968695009955674374031409,[⟨3,-1,0,11⟩,⟨3,-1,1,10⟩,⟨3,-1,2,6⟩,⟨3,-1,3,9⟩,⟨3,-1,4,7⟩,⟨3,-1,5,9⟩,⟨3,-1,6,8⟩,⟨3,-1,7,8⟩,⟨4,-1,0,12⟩,⟨4,-1,1,11⟩,⟨4,-1,2,7⟩,⟨4,-1,3,10⟩,⟨4,-1,4,8⟩,⟨4,-1,5,10⟩,⟨4,-1,6,9⟩,⟨4,-1,7,9⟩]⟩,
⟨2,2,-1,8,0,[(0,-8,3),(1,2,3)],0,-8,3,8,1,2,3,8,1885837476046047718165282477513118281104940036790813905305394492318690219526399536172487519112311426171567422711584523818097489537183392533593861134608142386084316735809737383444982284725202665719562158863867120254368202626657977660326619793023330277809765847455412393267396335526851256776899495096774686363501855881686987286698914162670226114032259512844716836122377432411052550836762386780159102466808902422477500222316533193576650553749941011313017698649264157998764673122114431560157803659713724399007592513776078164121439419014929857163898522264024684538836159270112553679299225650003566957272420619318504659423604782790236525257610690980942274778791377423832066579153523468208162145882344117990631239135881740130150662945456692471272517588742744540534055792786177947333253209060997689065858049086274361283204254172174190895501069098581969274584050972273660164610688270581893121455556555405665506949945428697407933335958505794968335927174385989736794427031013956766895714601455296056202751378634733933773806814753446573272771133172023251527551455544004069122435778178945931478939971134393604450903041292461115097533697390318054418350772669046897500981620517685863712818885018547676827013637245954981308789716295209981118159209309882689492651368434610455239991179554617660479179957567121654465450617814738313477444857854013239787852307148172337726160843181745744745199191128802605432109409346224643836479303104669184485380412711185339576821901626734852433540982686265854951802533595138178735833454640849686685357269235016263430040873346092555690607891708585718027659733622515031788287351971392822102857124776340108079124315625576830768881630572162807588910760801947057893407825848963917892920626219908652742500048848914072432479418342364662282738188495815298661845527666090006096813975416046370003121147425200352094021921893472306017192960316165791654340647179701234566559870180747923273735957752097728819299199514105488491359876132088304171408695840958404574774402411403864500302427568242749251067503786188971297584347715643204902794012183301191505528056600886439605468257237531446679511505388437664311692309322895232448449241333203967692946212435919694235805707660887406640073930064062067815391998867757820012691992626249061320758715149666639225327688209661345771708204609694029030160555205316489139588026698603265403052096769111993541162735114318316748660424552583967854022423870145580720613526819069430544465199551447994861063827439402081082748807515128393147923438010607436507291999062562044962198034807840798452709560007009750670023929503930602472186945183762671792869169567769558465522783219192709656140271061566340775622163154429812593400728038818637515438070070544584953614539204265528386251707551016633155394372401758491066420045984757262241682950913055659888908354842924721979983584250054468872505154412609014319395035037131353692702001094612630634672877041660128794897161307616891614768113490366863382580155788623366265263415691621417051223640032922395754945322602000601124628442909954930785622725583751602024112393983115230725778142395078849167363554007382430969917024520564842937414880928695571910493585424956607816975999996261821310668973229988005858738980200129221558060119854346972879965870568507119009602215507579942409813390022410915948944375008376718491024233117036436084204962753362386642630672438860862082668671990030655622432645400633058753870760711201818922079688748152311394988076239377805579212210326106342294717244613907493731912651172091462847104019112344013648076971164149911888343237126042873206986610282734413669195344336033768104994577281917838612189179236771128613347770903870788123101330002122269492304026411552389315610176670886955653275305489083576539851191557312977950895621310848123703774800462062100514983042103808029302132915856103289288664748301878009293480286508784382177984916478981809799609951687668212331063157275936089196491390868945174800734209860496789354251134434701926348994860257573639279032285112604137129157327692484894207021397062669538706072138215141748870766891998758163302915375972993807695783443007336495082153574882245128418132089842873016720892965380315481392274216585749852484014410932980496308722652663034031171008453468924482453952489115521208663217368058992957099116444420698950180517170904260250284131130979632063549338495813475461250751964850800057394996405056492592178559023222114141550908527492476172115599524924508546434311965729885801301396010313159138404617080070940848696085868529518140771812288997252237760623670332532382204177792865913435948524799083757536023837860588238327469972037511823199264346524736376073611452886179986489729240162629431225914193526308866936353595448985552018084943752684702730611799513840161623283764843366546161403858294593478340777849632416791946676372192166296133823764797127128728629378524807224246438641705918867134625796447727777305020327444741696018709408564283453534143965750999052993451902101797625064291075938081490404842205531397798267030735309458508373569749532290445625311877902122497413462452160206886759599428711244561294442204105483247595240130235955545898464896911633,56988247505101425603217873495657676103152336724776231798332802734540664948200822629918669907982241831989141916531723135566957458613024993662642364615519740373768791040191261898875968475564813029588072497817664714052193976239144595416551715392569266074051752342387776281498354412517120600637830504318796078044388752789234053179878235793315096146620674780118001253742268571195293133711914862588172158675466203222279025498889712367174390081304414718119854512797060719224812876778681223532549848737430895945250608851455083058663473274538462387297550492192354413676924941208811244570618446662667395736262583320207586131930204858023353262088430723140972143906223108670724319533966884634314010472503737597382877275292727567468560681310792110734303227584716252780979020880419765853948277713212606876186969546032260463750659905865089811261551543191502803021205481581753528144842522267386414812581190433487389169346311824267118873960599466708894919435424247412417325136145331765839438002275165583983084143164231249260157254246580094407208035717182898962435864450447971189444453494612580625,[⟨5,-1,0,13⟩,⟨5,-1,1,12⟩,⟨5,-1,2,8⟩,⟨5,-1,3,11⟩,⟨5,-1,4,9⟩,⟨5,-1,5,11⟩,⟨5,-1,6,10⟩,⟨5,-1,7,10⟩,⟨6,-1,0,14⟩,⟨6,-1,1,13⟩,⟨6,-1,2,9⟩,⟨6,-1,3,12⟩,⟨6,-1,4,10⟩,⟨6,-1,5,12⟩,⟨6,-1,6,11⟩,⟨6,-1,7,11⟩,⟨7,-1,0,15⟩,⟨7,-1,1,14⟩,⟨7,-1,2,10⟩,⟨7,-1,3,13⟩,⟨7,-1,4,11⟩,⟨7,-1,5,13⟩,⟨7,-1,6,12⟩,⟨7,-1,7,12⟩,⟨8,-1,0,16⟩,⟨8,-1,1,15⟩,⟨8,-1,2,11⟩,⟨8,-1,3,14⟩,⟨8,-1,4,12⟩,⟨8,-1,5,14⟩,⟨8,-1,6,13⟩,⟨8,-1,7,13⟩,⟨9,-1,0,17⟩,⟨9,-1,1,16⟩,⟨9,-1,2,12⟩,⟨9,-1,3,15⟩,⟨9,-1,4,13⟩,⟨9,-1,5,15⟩,⟨9,-1,6,14⟩,⟨9,-1,7,14⟩,⟨10,-1,0,18⟩,⟨10,-1,1,17⟩,⟨10,-1,2,13⟩,⟨10,-1,3,16⟩,⟨10,-1,4,14⟩,⟨10,-1,5,16⟩,⟨10,-1,6,15⟩,⟨10,-1,7,15⟩,⟨11,-1,0,19⟩,⟨11,-1,1,18⟩,⟨11,-1,2,14⟩,⟨11,-1,3,17⟩,⟨11,-1,4,15⟩,⟨11,-1,5,17⟩,⟨11,-1,6,16⟩,⟨11,-1,7,16⟩,⟨12,-1,0,20⟩,⟨12,-1,1,19⟩,⟨12,-1,2,15⟩,⟨12,-1,3,18⟩,⟨12,-1,4,16⟩,⟨12,-1,5,18⟩,⟨12,-1,6,17⟩,⟨12,-1,7,17⟩]⟩,
⟨1,2,1,0,0,[(0,8,3),(1,-2,1),(-1,2,-2)],0,8,3,8,0,0,0,0,71059626531758235733995076381946505298427536341893503769736561202792016360596753096697202188454162777421741293328881129976861490516802961424271735279629054367116316154801602585963100494666478225448031002581208994683722410202102594205030613267052100276075029210175024534915831302891735097852300836375950190081923722274373378097634146183828348914178382656986390127735281034005816281083112811265690817030246202831309669194993299239438371361865328523776495207049332197591540958922013121006019745057561951492680453659044866474309456568788889584810897829722880000760448885731678876895802423317699268378269533784007003776144209467230486806535,462243341450115041934338594218071383018250342455526355896474767121005283398027823509577185683592306854339428406746351830775821485873159,[⟨3,1,0,6⟩,⟨3,1,1,7⟩,⟨3,1,2,12⟩,⟨3,1,3,8⟩,⟨3,1,4,11⟩,⟨3,1,5,9⟩,⟨3,1,6,10⟩,⟨3,1,7,9⟩,⟨4,1,0,7⟩,⟨4,1,1,8⟩,⟨4,1,2,12⟩,⟨4,1,3,9⟩,⟨4,1,4,11⟩,⟨4,1,5,10⟩,⟨4,1,6,11⟩,⟨4,1,7,10⟩]⟩,
⟨2,8,0,2,1,[(1,-2,3),(0,8,3)],1,-2,3,8,0,8,3,8,1901422909732372247920243985587839389715696086810111790742482980408049949944021635128453059295035225689725890969174212136155927165696527191195407275999161458823777639941776884336822835571973708658657714955383700234208267939440769331771727561674260163252670299684118631557799365313172701828693459128712937519136120434554153628079567796619983601085125646448886789929646029741818739333400735076579462283782376673069770767591764156231709821629356968902544616423782719809081604400020749130980570676462413203980802330672534856948628455191741064802509942081575077795302992255571065735489792742914939648949691955062648797629297834442506722509231857749863229914944270711065078552865073798989742250199736106444393255922311222844359422803343803385297572431672153277344191641443084285764022129455172001749972020502872635938994842195743915296281109401473768505203702944630001083294396804354124479148312117255941315632216811795301984920188479303414604557582919680646234055105827049602906963455889544650528603471687442593270618423565970542892328679999849492162333808338561096627922336513797796076166220751848031457776734799110922092820038041813505219645556510754115977626621353086574197713789285314203023247142434126589309228822658024996835387022708579541239659984182982236758904334585837894893846230358358989042093506573940049224705830901321552335274954825545402782237831198153361209455829039325474448490461463613022282332181203975125779913808623752281744523434758991727381488637831952271517062425567155711868393964205095034078847003904992212187452588457474590232150645356906336836006915231593289322670753554796697527465286904743886201374580229203490735587060035175653451788201989674755773439551713531392463468408585040743067061423007680290082708771352144384952877262933790111232564845255065695321815384665249175774207248092681421052903295971752394221731270683861581096049455650383352360137599693794812582868538349894242793331386732696708840575075612737854661754893118285287289272611254030087551642411914408366594977786435116104904904485244854912717216254108635724699904777770691296922011565720907440947737052462861948673112046595791357356030729457088350799541523229676558096987644335442682956632539851874424567927020294921040447613261341261908217580404144491352839948946781563313742807403145966907242980884331352353425283834978234588188967907700784376800050327411590319760269527042126385441557853947516810324337933406280395368206792350680172869220127433801668147174376503070999404682240229837929197420365621719602900028127868676432756330557263842428759088281350064514456551669736848263873525368697655836367735412210792646184147010193564565476132509660936876944552142028229590070749969675671324122587216449910530219912798050273338192153260277622843761390736982432990872647336789775192222259332931389853502322043674230548941931773825670074858363430333727114705113273434612393209488047711567463437877459887717411210949617649062809302090035074383804878365180928574856773802103870823270922704666825020009955536749824382730423569998979768263050834572731231114291866951625442963234716905606644645568170202329279892621427663908910086574662574809673521526940418315419494762300968484045958795410494597718063650369470964653946189996948924663800601108523482692396258812756856474406124676006866909084487827587639344049620979642055325688081512360058500068362976748974902209052693691990305245123031736486765866581685536804203776335725318261328893580303703595414461499471671572587064914450073595802227870443866721762569932794787940467343626008322015575368499212594726285868013727878337801840955405970606896860070470825090655205838667003186983843025425052229798503290042066240902233860929432479800849100968363662062485032128290716498224217009037011274076191092805635901431509980578201299286167071865823691760802431438091550483226435573352746994641959457033136224567529026572569788188574161925976697570471960594773248340272375744561395517116425150203484377628137382743464476287483935573411177135123398725195670547526293017466875841143256381519205784191415421450081274111485984447583464834062468561787733262900730254441716019075875679592736861840746991690647401504450882871069898868939938192722665089027603301449517513138730583602282556794656571652679911403930908333430180012163355928476950699392675357779088112497231654879642861206305813458589899998397711152497272014667330737701445411889881892537483813700632663039978810932712042425455507924942695116379991093862652399212651541794810415602729678272315350175502022723777781475522062000340538576795105022129147131503091312159476087565635329190302150460973235138352183368008636343099272996688486659451221991729773998443981370733550067776570557380944051698496022738160589072195133796580362007704779060839996269991294448340486349507501636537233066846337248538357006896842035441862399050359914470963371096291879106514249799023260939111402184480973453466843027766884207497810871516679930179408374131391177446459323519514196921085239857580169122014036923060344159157637534522662827514052352856632490415591938496302756301825051662485398508031790504351237666922607936494149907,56845610476471937638355312292477886311309708983005889231960559516404543670872806040668954013991809182730430328651091977747475138281236906207603802611688303021579400378572635891134494304662646246512694955532563138019305133871443163319112745262753730817492732318053857446776861521125044315530805018661789280938735042347107194450290973526034730236182773785377943778179335301491152307489649664359622587957730353618588909674185257715698115312194914877427618631180223978242688423120632665095467526302542192957474223144986164933652421594720406006035912392301265854203269933875363667190021230609035615951858205953022715333781321672811619200812856891046287089200258021501383918347631014197807118296717255431811557882676567194147771955190873885551228249683294647650003779015614038098037050925536052224598394911461934090171113081802188400852534702873590283294769024757153611123715421493676412353832535581164110319691233289007684260491078353143049076189919963527974013441813399047361179941843965872924465851131365728077708778099567235480488263430042057515387949914910831850128722497303288083,[⟨5,1,0,8⟩,⟨5,1,1,9⟩,⟨5,1,2,13⟩,⟨5,1,3,10⟩,⟨5,1,4,12⟩,⟨5,1,5,11⟩,⟨5,1,6,12⟩,⟨5,1,7,11⟩,⟨6,1,0,9⟩,⟨6,1,1,10⟩,⟨6,1,2,14⟩,⟨6,1,3,11⟩,⟨6,1,4,13⟩,⟨6,1,5,12⟩,⟨6,1,6,13⟩,⟨6,1,7,12⟩,⟨7,1,0,10⟩,⟨7,1,1,11⟩,⟨7,1,2,15⟩,⟨7,1,3,12⟩,⟨7,1,4,14⟩,⟨7,1,5,13⟩,⟨7,1,6,14⟩,⟨7,1,7,13⟩,⟨8,1,0,11⟩,⟨8,1,1,12⟩,⟨8,1,2,16⟩,⟨8,1,3,13⟩,⟨8,1,4,15⟩,⟨8,1,5,14⟩,⟨8,1,6,15⟩,⟨8,1,7,14⟩,⟨9,1,0,12⟩,⟨9,1,1,13⟩,⟨9,1,2,17⟩,⟨9,1,3,14⟩,⟨9,1,4,16⟩,⟨9,1,5,15⟩,⟨9,1,6,16⟩,⟨9,1,7,15⟩,⟨10,1,0,13⟩,⟨10,1,1,14⟩,⟨10,1,2,18⟩,⟨10,1,3,15⟩,⟨10,1,4,17⟩,⟨10,1,5,16⟩,⟨10,1,6,17⟩,⟨10,1,7,16⟩,⟨11,1,0,14⟩,⟨11,1,1,15⟩,⟨11,1,2,19⟩,⟨11,1,3,16⟩,⟨11,1,4,18⟩,⟨11,1,5,17⟩,⟨11,1,6,18⟩,⟨11,1,7,17⟩,⟨12,1,0,15⟩,⟨12,1,1,16⟩,⟨12,1,2,20⟩,⟨12,1,3,17⟩,⟨12,1,4,19⟩,⟨12,1,5,18⟩,⟨12,1,6,19⟩,⟨12,1,7,18⟩]⟩,
⟨0,0,0,0,0,[(1,2,1),(-1,2,1),(-1,-2,-2),(1,-2,-2)],0,0,0,0,0,0,0,0,105590905425525915107706833854225797429094831861877263139018076302169814752031685664547299011683320939947212529060734011217071471769953935739165529812272021783,3384473392665717679212282933235776,[⟨0,1,0,5⟩,⟨0,1,1,6⟩,⟨0,1,2,12⟩,⟨0,1,3,7⟩,⟨0,1,4,11⟩,⟨0,1,5,8⟩,⟨0,1,6,10⟩,⟨0,1,7,9⟩]⟩,
⟨1,2,1,0,0,[(1,2,3),(-1,2,1),(1,-2,-2)],1,2,3,4,0,0,0,0,71642082429454219932221646967352084963086091911616987948034470719750582271917433402974935705508769999783282661893187135730898140266497205266656197391239030241956197885600625447431031369248912273259033225669112855623234382185341865784880105618192040143531103474636950866883952654430648443096530385261498598571879201900003770868096277064318966182216557801835581932814847598870072841532550842651927860284012071244903046983617374852637090341175171515179976531086840992609880705047825269766636017260214810943150458694555501841232732882893583356620525980208950548109934613144053316472585547143095068912158454164183147928280061120982410637333,496537813315792867433503764897796514630684749469990743196625437487124162177927015994795270069375453865698155541619984613760217440899141,[⟨1,1,0,5⟩,⟨1,1,1,6⟩,⟨1,1,2,12⟩,⟨1,1,3,7⟩,⟨1,1,4,11⟩,⟨1,1,5,8⟩,⟨1,1,6,10⟩,⟨1,1,7,9⟩,⟨2,2,0,13⟩,⟨2,2,1,14⟩,⟨2,2,2,20⟩,⟨2,2,3,15⟩,⟨2,2,4,19⟩,⟨2,2,5,16⟩,⟨2,2,6,18⟩,⟨2,2,7,17⟩]⟩,
⟨1,-2,1,0,0,[(-1,2,3),(1,2,1),(-1,-2,-2)],-1,2,3,4,0,0,0,0,71933026080193536773499184801595209877167808470973655381892012540235402311691701681518018177261978497187206631885971919583129603337497134523117962356616360620557774031150394687141474513641818818221233810773210571037397134798323461019860286837276237033906781894423079168627085718680039009381856666972081955461095140347315125504206645578659564866915887933446113307474088737853946104830136127866280943419971286346564721459288339366431706201700231588228348253825805823266500307147188601383012260436935782181786358845326282383616722135691888955985174382495380914726088139729083893661938765195387856840268791775430860031774823887211367807255,461844049985569192906166883766082738572511970311382917804351932147988446085249539753137208546351091768416268817790147640859430248157257,[⟨-2,2,0,13⟩,⟨-2,2,1,14⟩,⟨-2,2,2,20⟩,⟨-2,2,3,15⟩,⟨-2,2,4,19⟩,⟨-2,2,5,16⟩,⟨-2,2,6,18⟩,⟨-2,2,7,17⟩,⟨-1,1,0,5⟩,⟨-1,1,1,6⟩,⟨-1,1,2,12⟩,⟨-1,1,3,7⟩,⟨-1,1,4,11⟩,⟨-1,1,5,8⟩,⟨-1,1,6,10⟩,⟨-1,1,7,9⟩]⟩,
⟨2,2,1,-2,1,[(1,2,3),(-1,2,3)],1,2,3,4,-1,2,3,4,46892035357547099195888226390806414799784402229505056622922628028290355152682795546512187843937878020202572899475346767150259017016738840084657689982219296411405826400805543343600562777890545863540865309298937985582160831277179310241814936903618463280119756701615231990306396253939753002702828919794248780767157813976602950437698448850757698078847604122230499342449190656541461351356195048407207129425582453384801535649119663419452596617727162248681884247623674313367367427027377302782051337377899445100700151103438258092339901341380278451891602497884987888093483019488052550278693828015637266374821444050489212712679533548900045584720800051516231324657766230317722591572380803006662498288682401794494531735971524900692599406126650579168171270506501326535753260711157442015888157059802593247714468715167047020675385381310128624965865704053469792498040158201245962471285439297207955416995918910231773703157674780718133909234883587366241234044019358660572799239375802431981087253439257514795163877309655496902340191291777008224088809204598184996519832153394400019816828998135523990606315380006541697268318326296458183956840198349275707204137274355151794278846762861955744317396578803392435643654436951250754364946590827241653028910565902429874496027057691808266668005161305939645777716388818103772527686415233857711586917940186383087213132471645679530474472549507770075461482924175920192913217665335696574818892213822194723294020737115485062204493458151378752246567555438786786029887038355479682820917371446468892276803911982816728914227501773880205320187469604047704652929355523017993063566799454115672950626619677996175550747868850214921518885823272119538886073637559464602475130535543108150884238960676164754840265654948742462391455522285826609541218750902288951587476208541959141795300371404850004730272896869084691883678924415263053947492579180588165143209860417182175193136169110703012017880737180184983106157133527401785427186215618794616470834965788577364009892656246824033186015685213225048891125008752104842518230341092884937446815870883863622252080123830505078292125542548262643009416390717675429160938752167932319663365235893801681651782688661574223409535744400706419522955537064043161568103754769195502493327006481852992978831442581198238522238208417088682351571233797946366993286465599220632690440825584929580114577493132803554003132826854368927115978019606350286456469796864924734730530272301569861664888815780107904073300072361472820633905137928497258658763828004267888316550748996664212086971378417021963191551905507163553972247,181940779599918413864015277301889004064819935104670324306121220857292812657431663100015763099347848141198173987684220141282841394232011993224979791542821565742520804730403496144399990573000930392969802723028289842042858713118098458128477965169909837344179646156960405098311687599290144392326606870480326087044845774281648235632424564610202678173197959018745865410352328640967808664274279997558829749949615957305122224660474725948417926073643480588477353520304919719218930226899086168767567207788247040998506881336479382574052318229034307927,[⟨-1,2,0,13⟩,⟨-1,2,1,14⟩,⟨-1,2,2,20⟩,⟨-1,2,3,15⟩,⟨-1,2,4,19⟩,⟨-1,2,5,16⟩,⟨-1,2,6,18⟩,⟨-1,2,7,17⟩,⟨0,2,0,13⟩,⟨0,2,1,14⟩,⟨0,2,2,20⟩,⟨0,2,3,15⟩,⟨0,2,4,19⟩,⟨0,2,5,16⟩,⟨0,2,6,18⟩,⟨0,2,7,17⟩,⟨0,3,0,21⟩,⟨0,3,1,22⟩,⟨0,3,2,28⟩,⟨0,3,3,23⟩,⟨0,3,4,27⟩,⟨0,3,5,24⟩,⟨0,3,6,26⟩,⟨0,3,7,25⟩,⟨1,2,0,13⟩,⟨1,2,1,14⟩,⟨1,2,2,20⟩,⟨1,2,3,15⟩,⟨1,2,4,19⟩,⟨1,2,5,16⟩,⟨1,2,6,18⟩,⟨1,2,7,17⟩]⟩,
⟨1,-2,1,0,0,[(0,8,3),(-1,-2,1),(1,2,-2)],0,8,3,8,0,0,0,0,68147206369699568619814811271245200795385338154771328740798586124718071175772801740955392198305551034640025448261915953818378564828428247649600626129604791463040243542051589168963252229090557376091042112124952325215658847962560875582515376560829564934291676537924994465787604784739596218969279077135471935796122071784298657978549924966544833667092909236752829964107049531087241792505074518598715700944364062693225424768166063747188761693212178883582735274552508798880255984264710884328456781698695147507565837489993554216420531012700388510851603091347197702161756569996145095210513950337582368271483063828894392339483523847318029260570,201285923580744556019379595452178172184213551886212693946397904538082155683510508515176872154071447142007379009462629806127383867462220,[⟨-4,1,0,8⟩,⟨-4,1,1,9⟩,⟨-4,1,2,13⟩,⟨-4,1,3,10⟩,⟨-4,1,4,12⟩,⟨-4,1,5,10⟩,⟨-4,1,6,11⟩,⟨-4,1,7,11⟩,⟨-3,1,0,7⟩,⟨-3,1,1,8⟩,⟨-3,1,2,12⟩,⟨-3,1,3,9⟩,⟨-3,1,4,11⟩,⟨-3,1,5,9⟩,⟨-3,1,6,10⟩,⟨-3,1,7,10⟩]⟩,
⟨2,-2,1,-8,0,[(0,8,3),(-1,-2,3)],0,8,3,8,-1,-2,3,8,1948179208933417803062235226463945172956261239130436842189421621530652038322726546728307364168719455788265278093462087683331851194792378345705207292195631223915372560101858649975134423904033378619829001851113072742540360894774240959835595800548199455609282640290842693755090817547133250813374031874280761472476128188831945770040313155136616302752568669778223421248488366793155560250352150114778002286722789630409532657274155106741042478328457900148395180266782239645620970446144316352373380988006442689167581181845712640910836873422218231781553475940643442060545418086232435179724932279339412429316458001570873686755064255149931175574386459020677910725051831334315025623135084180011149345319397162708991040158713300892966016282126665901870471912005564600447647950827306572801316247868300775725382113795794685197286937176471722641395560656745588997069874997278504256047047039137715170836614629668376779765121519068907956860021573774695992023718744088113280019289949748612328319740236776027560984438593698084083373481077930299769517053156134190620399906209999746246898033813844252835114647507587557682905403176788547076716364387354752622175867683955400157162194990076405919483066961754332350549557237981823506997259340849137411541863094237198381819300376628967475731344154106745139728512955876997112695718710413817097769523553010464291052523449128492026561260409988562872812432570726878763727316012817500368522194551091773747551684867774710356269649650217244103544731503366533521914606594273646793223404984216755831861057025114973288407508780752217487654208601089625181280876612743188951467375834598660807033386353715136525362788011313053299132584227850664232175052928957766092717654793454648363713843543679287351288428986874225514326678459248881382177272721518665588976083699290468782880175421764962616808781548706941478358775246911156846075034026074148370382831789233093132407289059498857129989797005154173509189097970686971366709534893944657215490184582932959655550650703667856787721004055470984702545227329980494439884168224791261592681461921248659621796446928292186618676872962711296823459717723518797907443704750362932062488481271243230219524413928427327111811830417394929033380364314567590987303686032004455791715996232531195256701531713082253887206117192496771479196302715590845590543652497203583698553097329716645009551900971714571992702468274851428092094609900538458987485635214193994064222561211858561090660089911870946037653872567216873768161948219236188107800849359641475201172860489306924610082920171366728936850946457838475429164019659397852180481840929458949617811144735265585225411839228193394769512684868640623450826994483348948107157090223805710169616613353706292574383900230095349590709326715767192268878254057422128304885388722338050894827789140705911002330327472486625318973425332842011780807879358976947788369579831094253911035847448835921460499310421580555868270101039207820769929776832631809357873965848628641174140866365687035374259050376130639950206723610085473891536668862461876819734390645226605783654206141811101435329075605920136333975745128299677109891806828937906658020156427567531835034656940206725866269161612125881022991900898872418606167598589634306261956497238084878147370990240972691879192195366023452337616091682949301994979246229430082378087229193985958275539001717454647989027433937656583265178270008549608636494104705390477777079010697797012511252206919704052685108293774902969483424575763801484647536863766828488983336139985486049842701373358288173124408737617769385832604111397708425861186348731850895680917413970822706303465012334376963770145317683244271969915440603263596296947840603484060121980189321362794620031002334832919460297226694779775063322933842109144452942615539931294171061960008909112475094388131975066325993553860714584152081711614479433719924494708482136278506418769308376870923915082616426348227920334587796754303642771169392954398148495570760333445306049429083607247187717496950789053876686444590603614886009825161194832633566851770278386067960778549046020911718685968763050234866602430864835158283896825629731725250880128437788919413494205539614745649201084900164581109456506904433839173830038123219286031730691116004594836238584275938507024060202177043140507903058731097109759485632440805657446201235236804320476337709623868111668459703539621348684529182132530681563150769369364317688677211628067356926566849182452615095603949806371665821284196364871617789187118105691647276279813622155489052479913068897276993752412736835601583341640270523312183278975431131183597736369917226563916120203444033103963825040197038052889688813931445593104280571012533661040515402686094884137678953986739953035955064596382616097154095006594682235992834371609971832924173901470999911810316374052025040193886635644908571639090932714025333747122954997345931594969697669893072626135644958231038864925772701648789515903611655202187009786133404370967180398408379570224199340740424639467072337641537963632875713462317334805416033880099622261542719146847916092088417716251383520884455807599473542220110931795706182443813856794018684535189486096144154,28879243729850329993609494001585815694147948463081838982181985655727555012679943096807443761366423433367329135208416621305936199901160934631183433752259676404848805251562439821768282670968606713545029444589381701126490682072829263206843338199909219598690887102671696103783850285475196628683697149933380044719812498551038223452485472614049038795888330005299580223775942066140065220083208134193799444192475424748018689666838836750957340773773618792616751767798445786850278394120541539508623770136025983640914431285346714334621362318706054443027666505289065349663300184861856726225461867096961048692211595091064656289917786223629682860844597812601047262966628038347110870561218672981689184347629424481082565419720889179880181516163519846180952263021641151435611272705810304963967401949477445132816053940304141766450686276952525903355373436614128575706330466996344438784974125964919087528915771696233885280308545913620792509719198932339367001354471102960485223048233982713805581160598969624105373576503338835924514222661347692366211853991018040092997733217423016243612476965213606476,[⟨-12,1,0,16⟩,⟨-12,1,1,17⟩,⟨-12,1,2,21⟩,⟨-12,1,3,18⟩,⟨-12,1,4,20⟩,⟨-12,1,5,18⟩,⟨-12,1,6,19⟩,⟨-12,1,7,19⟩,⟨-11,1,0,15⟩,⟨-11,1,1,16⟩,⟨-11,1,2,20⟩,⟨-11,1,3,17⟩,⟨-11,1,4,19⟩,⟨-11,1,5,17⟩,⟨-11,1,6,18⟩,⟨-11,1,7,18⟩,⟨-10,1,0,14⟩,⟨-10,1,1,15⟩,⟨-10,1,2,19⟩,⟨-10,1,3,16⟩,⟨-10,1,4,18⟩,⟨-10,1,5,16⟩,⟨-10,1,6,17⟩,⟨-10,1,7,17⟩,⟨-9,1,0,13⟩,⟨-9,1,1,14⟩,⟨-9,1,2,18⟩,⟨-9,1,3,15⟩,⟨-9,1,4,17⟩,⟨-9,1,5,15⟩,⟨-9,1,6,16⟩,⟨-9,1,7,16⟩,⟨-8,1,0,12⟩,⟨-8,1,1,13⟩,⟨-8,1,2,17⟩,⟨-8,1,3,14⟩,⟨-8,1,4,16⟩,⟨-8,1,5,14⟩,⟨-8,1,6,15⟩,⟨-8,1,7,15⟩,⟨-7,1,0,11⟩,⟨-7,1,1,12⟩,⟨-7,1,2,16⟩,⟨-7,1,3,13⟩,⟨-7,1,4,15⟩,⟨-7,1,5,13⟩,⟨-7,1,6,14⟩,⟨-7,1,7,14⟩,⟨-6,1,0,10⟩,⟨-6,1,1,11⟩,⟨-6,1,2,15⟩,⟨-6,1,3,12⟩,⟨-6,1,4,14⟩,⟨-6,1,5,12⟩,⟨-6,1,6,13⟩,⟨-6,1,7,13⟩,⟨-5,1,0,9⟩,⟨-5,1,1,10⟩,⟨-5,1,2,14⟩,⟨-5,1,3,11⟩,⟨-5,1,4,13⟩,⟨-5,1,5,11⟩,⟨-5,1,6,12⟩,⟨-5,1,7,12⟩]⟩,
⟨1,-2,-1,0,0,[(0,-8,3),(-1,2,1),(1,-2,-2)],0,-8,3,8,0,0,0,0,65817383750993668584343973718095075307564089262613205829214254362537876846679654453360393616159390351949799007034257677200438316325101871014044681554088528610892724468459918498643571626838209211703646173616260606646852882013001688105429831860479912551985710139011093843266562149854076368691103114696675061346876471358179636899110652660100482126733550666471778603235312957415205988760803938079208582920748306170811978514472740642415676134789251813975979880668930645475408984384798934147674894685842101220719382113333669987946101480536482646996896202310211375548975611726023124213484619675063715043973534147087574458824468903296780265244,202794347938456211454149404927546308780982552920365628184593279533101996246566222867764727468016069510801244968106914224704896661112891,[⟨-4,-1,0,13⟩,⟨-4,-1,1,12⟩,⟨-4,-1,2,8⟩,⟨-4,-1,3,11⟩,⟨-4,-1,4,9⟩,⟨-4,-1,5,10⟩,⟨-4,-1,6,9⟩,⟨-4,-1,7,10⟩,⟨-3,-1,0,12⟩,⟨-3,-1,1,11⟩,⟨-3,-1,2,7⟩,⟨-3,-1,3,10⟩,⟨-3,-1,4,8⟩,⟨-3,-1,5,9⟩,⟨-3,-1,6,8⟩,⟨-3,-1,7,9⟩]⟩,
⟨2,-8,0,-2,-1,[(-1,2,3),(0,-8,3)],-1,2,3,8,0,-8,3,8,1963760841297171020028468342350124907568753510082673159006056086894166289569869212662307974989374498640486409625255202731683148872781860580931895029342331167569971224956969373577509412312633406281792162799653427440334618905396558977388495813360714766028118149162443495175187481730783833571546593276257209401819234070890854880823627194396755651516963263071083985827273920211515962278364327158861916993455199563047473984523809148511986932754607566794508678751518129060274450312294975578380084935521831256446258420443140331153831241975793287254554360963274662435105046574859959380840138226855535551088171271155337258793389588414602394459097003130071453681586321333084155012073747108292294022308320362557377643008907751483758008808022580950190526011058981473973025806163740551485756330489436601396950401200505615045769120612663757799417394306052984248143061365970783641198518439280972553857030740146739448781113789675430532675359139204118820896740751065850326553258157127108848802289396245573194593325399595316164309839851736138817891244403425370788607144283865105830288950648392777832680434082997425762860831945032160294043827886597331826005891367610359657630915895730001053118642145646409780375369954881282244325335506240212209675571837282977368258768117573206232686199055807998460811682728074795471514574304758821142070735337662360311438402863586137314449101558586102952157209312824278889677647578703387347687913540259417131017546294954769256805669318566057207400306988303743768548745704845768954765200364573330560229423832980993972166744762814042541311889612455245461643999704894260674297713931432994252029614982450800759325019416914420884486867448903386354264342480980388829164147064597770183676255606344647529209710024904502098821650171992235390306556655858543564809228309770950170100058021137260654463611376317579025197689855040628463086116137030500177031556231481225362800841522596748136501976826770388855049024975001519679769714393099810235392311235667534078698316363314996571100668869728261307380048381433891911683722975505580437058191712486416860497220894893828776674000019404447677256213063836890882490607735247551398822232436080098544538400162440508916729419046348924717692967296943141891802690778483623603268983380288697824945642861004664552197168269952522852398704060124883429514324361184648414169879826627720327080531112884933095023539823635103053419039781236283248521383746751547951215345024253306246996762846445838111880352719592488593030280251790216809318901171729910431893979289143406668482098345770985743685497898460271955283820621840042468956304149668271736717050092971694555542931946799273484976719802450138896154686767306027226150187994755669313835571328877209786492121413136847085103436599359127358827861545238307833493129968845658681771716441906535111335997667645173615062791295702456648379817534571706883750542965734502017821096829446930120806772072907150838182858212246144751608800656678210913549724774303222047553776134376103856252907791136345417860476895332736465173962112432187330074420203843894913910377763053232383738962318768995779871552183923380636609604921247989100270941344113668742450865128702761140000467183412687570031567161338664906062489150573167436770768656314565389062138713423980000722017038699200604611231859928492536271612858591362363350906605121396563476550455480660692094305216808346857124058366416367121743351616546817109987958456751484878124477253879932173631619319894049392612660968876417371365686597006218554975524828383977361694718337693786734745500342422941761388858863654128887875606819637019223878418614643304355692335755475111625816572670744029431983795328943782987585826088712965923290950271695492240323150109218194008754789539229526303901349998282351779701181818432934847764897042341260371639285666297203271094956298134719976509398550290305493286652947345585835929127940376989170813197480360197289277730125919384727664167495458836132595051963872148440696887768085961238680761773289208612125774549457610653618120461473787787485094924568626787731007387750825308761553032835528291575323061687834969196933813428804111333264334240936114826331773272337384625299483851597135634561989900145995725063905804733050094870275734544106794140671837806762639478468901799401824739501586640849191983088918692570362289010610571687372422322498039284668848662945210763748433809249049463481536671067719387431047971562354775855103987840519280699213609201076416130936553306023338438018039910433771867369791221491696632808023815191153440674450009738840318387709600468910945049176066220694933427448600344850125337884114504342794901948350960531991031847678743876398051341308087623746690123025085982332224279605154612827572481654228893329180218752632022877334382769826182836235093039589955563868648647050687188100465950339582061748577947611293816648808292621745639748949927698848961870381643316931882813716159186827720235842202884628261264430223318919463834867132980089234274334377256620408383858223255004411371520600609175049276322458577527614050810679986982259700431276490294503437158591161034819453766016912858350978470841546229453964891797208636369463068,29040899028963749818311954663625358485404655111863925315014396934646303445657374254458698586355440140954622639957520119149963708421295553885667311722826257535635968543587388684152383413156152526389400120182576428067451467524400096741943421076277136628590069607858445984305179296548596144861409828788349406012039357824297369387202129409428403359228065604913807375147243638904853479444602152341692667152312536854173724650811078363088826077785537518282687663804006507238569312596157350655816978149747707602116007686903997052645620743616895821801708380437713812337276305356389203129518826312917039981781195505135915544209067333364476892602329383513654951769995145634346212345666376583642421490040901163092353037750684525256741422388424566346914340145394435639269184392858818522142049990399431647210274099113708437963184882748682575331735944322121748960784788621549395723895436406289412502543810803622967032766484834116549766844671983525364040200683403367359868714041340204217853916536347848944010714796937683745675859037366638906161899346712688164785886938780126863174494328359684156,[⟨-12,-1,0,21⟩,⟨-12,-1,1,20⟩,⟨-12,-1,2,16⟩,⟨-12,-1,3,19⟩,⟨-12,-1,4,17⟩,⟨-12,-1,5,18⟩,⟨-12,-1,6,17⟩,⟨-12,-1,7,18⟩,⟨-11,-1,0,20⟩,⟨-11,-1,1,19⟩,⟨-11,-1,2,15⟩,⟨-11,-1,3,18⟩,⟨-11,-1,4,16⟩,⟨-11,-1,5,17⟩,⟨-11,-1,6,16⟩,⟨-11,-1,7,17⟩,⟨-10,-1,0,19⟩,⟨-10,-1,1,18⟩,⟨-10,-1,2,14⟩,⟨-10,-1,3,17⟩,⟨-10,-1,4,15⟩,⟨-10,-1,5,16⟩,⟨-10,-1,6,15⟩,⟨-10,-1,7,16⟩,⟨-9,-1,0,18⟩,⟨-9,-1,1,17⟩,⟨-9,-1,2,13⟩,⟨-9,-1,3,16⟩,⟨-9,-1,4,14⟩,⟨-9,-1,5,15⟩,⟨-9,-1,6,14⟩,⟨-9,-1,7,15⟩,⟨-8,-1,0,17⟩,⟨-8,-1,1,16⟩,⟨-8,-1,2,12⟩,⟨-8,-1,3,15⟩,⟨-8,-1,4,13⟩,⟨-8,-1,5,14⟩,⟨-8,-1,6,13⟩,⟨-8,-1,7,14⟩,⟨-7,-1,0,16⟩,⟨-7,-1,1,15⟩,⟨-7,-1,2,11⟩,⟨-7,-1,3,14⟩,⟨-7,-1,4,12⟩,⟨-7,-1,5,13⟩,⟨-7,-1,6,12⟩,⟨-7,-1,7,13⟩,⟨-6,-1,0,15⟩,⟨-6,-1,1,14⟩,⟨-6,-1,2,10⟩,⟨-6,-1,3,13⟩,⟨-6,-1,4,11⟩,⟨-6,-1,5,12⟩,⟨-6,-1,6,11⟩,⟨-6,-1,7,12⟩,⟨-5,-1,0,14⟩,⟨-5,-1,1,13⟩,⟨-5,-1,2,9⟩,⟨-5,-1,3,12⟩,⟨-5,-1,4,10⟩,⟨-5,-1,5,11⟩,⟨-5,-1,6,10⟩,⟨-5,-1,7,11⟩]⟩]

def cfg : GalCert.Cfg 8 := ⟨adj, (0, 0, 5), 8, regsData, 0, 5⟩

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
def hr13 : PLift (cfg.regOk 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr14 : PLift (cfg.regOk 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr15 : PLift (cfg.regOk 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr16 : PLift (cfg.regOk 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr17 : PLift (cfg.regOk 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr18 : PLift (cfg.regOk 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr19 : PLift (cfg.regOk 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr20 : PLift (cfg.regOk 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr21 : PLift (cfg.regOk 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr22 : PLift (cfg.regOk 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr23 : PLift (cfg.regOk 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr24 : PLift (cfg.regOk 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr25 : PLift (cfg.regOk 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr26 : PLift (cfg.regOk 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr27 : PLift (cfg.regOk 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hr28 : PLift (cfg.regOk 28 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hqAll : PLift ((List.range 29).all cfg.certRow = true) := ⟨by decide +kernel⟩

theorem hc : cfg.check = true := by
  have e : cfg.regs.length = 29 := by decide +kernel
  refine GalCert.Cfg.check_of_parts cfg hh (fun r hr => ?_) (fun r hr => ?_)
  · rw [e] at hr; interval_cases r
    exacts [hr0.down, hr1.down, hr2.down, hr3.down, hr4.down, hr5.down, hr6.down, hr7.down, hr8.down, hr9.down, hr10.down, hr11.down, hr12.down, hr13.down, hr14.down, hr15.down, hr16.down, hr17.down, hr18.down, hr19.down, hr20.down, hr21.down, hr22.down, hr23.down, hr24.down, hr25.down, hr26.down, hr27.down, hr28.down]
  · rw [e] at hr; exact GalCert.Cfg.all_range hqAll.down hr

theorem hV : cfg.vbound 28 = true := by decide +kernel

theorem hball : ∀ n, ball n = GalCert.ball cfg.adj cfg.x0 n
  | 0 => rfl
  | n + 1 => by rw [ball, GalCert.ball, hball n]; rfl

theorem ha (n : ℕ) (hn : 1 ≤ n) : a n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a, hball, hball]
  exact GalCert.Cfg.card_step hc k

theorem hrec : ∀ k, (([(1, 7), (-2, 6), (1, 5), (1, 3), (-2, 2), (1, 1)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide) (by decide +kernel)

theorem hgfw : ∀ n < 28 + 2 * cfg.L, ((GalCert.csOf [1, -2, 1, 0, 1, -2, 1] 7).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 := by
  decide +kernel

theorem hsmall : ∀ n < 7, GalCert.conv a [1, -2, 1, 0, 1, -2, 1] n = ([1, 4, 0, 0, 0, 4, 1] : List ℤ).getD n 0 := by
  have e : a = fun n => if n = 0 then 1 else (cfg.A n : ℤ) := by
    funext n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rfl
    · rw [if_neg (by omega)]; exact ha n h
  rw [e]
  decide +kernel

end P315447

open PowerSeries OMA.S_oeis_a315447 in
theorem OMA.solution : type_of% @OMA.S_oeis_a315447.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
    have h := P315447.hrec k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    rw [show k + 7 - 1 = k + 6 by omega,
      show k + 7 - 2 = k + 5 by omega,
      show k + 7 - 4 = k + 3 by omega,
      show k + 7 - 5 = k + 2 by omega,
      show k + 7 - 6 = k + 1 by omega,
      P315447.ha (k + 7) (by omega),
      P315447.ha (k + 6) (by omega),
      P315447.ha (k + 5) (by omega),
      P315447.ha (k + 3) (by omega),
      P315447.ha (k + 2) (by omega),
      P315447.ha (k + 1) (by omega)]
    linarith
  · have hD : ((X - 1)^2*(X^4 + 1) : PowerSeries ℤ) = GalCert.polyOf [1, -2, 1, 0, 1, -2, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : (X^6 + 4*X^5 + 4*X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 4, 0, 0, 0, 4, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from P315447.hc P315447.hV a P315447.ha _ _ 7 (by decide) (by decide) P315447.hgfw P315447.hsmall
