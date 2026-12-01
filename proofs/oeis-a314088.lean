import OMAStatements.S_oeis_a314088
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


namespace P314088
open OMA.S_oeis_a314088

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 9) := [
⟨0,0,0,0,0,[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)],0,0,0,0,0,0,0,0,2025863383694412131112639515514592595978497829409370289164099138014469706987642981359205710366742688721622406544051224785889670974733602813703912676196170338564960819658504198,32483009228702892616560995353129388048,[⟨0,0,0,4⟩,⟨0,0,1,3⟩,⟨0,0,2,4⟩,⟨0,0,3,2⟩,⟨0,0,4,3⟩,⟨0,0,5,1⟩,⟨0,0,6,2⟩,⟨0,0,7,0⟩,⟨0,0,8,1⟩]⟩,
⟨1,-2,-1,0,0,[(1,-2,0),(-1,2,0),(-2,-1,5)],-2,-1,5,5,0,0,0,0,66098385727787521593548700799595001032672759026295964866046578778797535887100379566612596269818531541668952770944722604407065077732932432740435127650030664497275275412484317022559344301422118605232144356557065223619120621000990510754058700783440466369722751914726279685650653799492745872072654770569366463403061162036640585362926396524080088324793484,1852210489033196857331478549286952879005292219994894084555205189383877838865,[⟨-2,-1,0,13⟩,⟨-2,-1,1,12⟩,⟨-2,-1,2,6⟩,⟨-2,-1,3,11⟩,⟨-2,-1,4,7⟩,⟨-2,-1,5,10⟩,⟨-2,-1,6,7⟩,⟨-2,-1,7,9⟩,⟨-2,-1,8,8⟩]⟩,
⟨1,2,-1,0,0,[(1,2,0),(-1,-2,0),(2,-1,5)],2,-1,5,5,0,0,0,0,66588003418868521288892389816594260992221427074743468378152969281347094901162788141023302745131541178397365920353064653009769316558450108528484251931150522366074587026932964348107050595357743509711601528842304010380549656348158213166089413295644272148498263294926603572584921689117243906526742825792393533154613365266685911737290981712539181827078583,4759734784496637102672266539793575021522406614172113776965093321465483528210,[⟨2,-1,0,13⟩,⟨2,-1,1,12⟩,⟨2,-1,2,6⟩,⟨2,-1,3,11⟩,⟨2,-1,4,7⟩,⟨2,-1,5,10⟩,⟨2,-1,6,8⟩,⟨2,-1,7,9⟩,⟨2,-1,8,8⟩]⟩,
⟨1,9,0,0,0,[(0,1,0),(0,-1,0),(1,0,1)],1,0,1,9,0,0,0,0,6254723065107039330175260561526656491450900605424141002132506839893090531726300979238968884335959406000350015269147203302445294522352990459613573780046809412613089709106515918350444046803706809511920646325789467913821256216934641635614269423590387069220973165798668556334793998210823179657144902633060770798404845326807498483065861157722022551992035934694243461492199388485252417112525572377989191419784761282910485631070337477658411241862772100382703481745905605008782707193100909265236757658193713559340762903180963698277225112628830891001974940406586631554604529544960403376632307105098555554009870565004673521844254574070904002218362472547692940795638856614227207914194688735338041844518199008686497646717195767280351398464149112014100851718633390530321881831278878018089253539843227084993547635165483879163104025190373508799866213641406778741010165491565248412916127540185694015619343422389267869000010649210335456727459260693899544030852607908467791281804289139854860808377731782584318944564523285234783679026260438256245425009605335109584172402329286594315530023794659277851996645849862643393825830256253392471547433435958582745773567540895006846347610209490252184044360937037776717912005418606600248310938424026258074302005094298175599747113193589226999926458434715473848114492470951243355034657517232061032766204094967101470767720536042829858915436649017003611902902546608734965487627460393784954702233444932713308419379067187863863291242239551672646502232877149015164965155820737914602129781760300742779420710921626759733286326753866623293403289817822782413588200691421208405191584954678198752571017691414808164850796764401452000004097171423804829597589767565848834864217563285013341742292255953262236069531257815216795904251987948093434232003262523040336176086647484786329816378729370653151675969508536821728345216030830678987666825019095186803141966567083718147794599815613098181020416214920747479533368517886000346104904599306745239499901801174402107629256786204920661434128344734273752249805404061766770273260184860182211503642758970887773159004716209593726820074867123070762577781408580415766505231266679790106021262226666448689650925142825751415962603443655224356364888325710412609823652246931674150677274438784575378749892863700550102563037552062122916214684833962683305585915425289377994047191371102868675024890230338743182409533766208827581527815914750195039444072696396594882465123293433989706651373374488934538515999703381333499603574499366018690715653269222437896251058596654105954593326369125073813526688218352281332986681347329375107246502814808774670326417208194352471318105890573630443541575515821774966472635034077449371456697118756506386551430410423693939232208443256924226848185996181155946985986771494968601988660590213751676616597823464639965935257052971856757483928273676567084310608710108692068546835853068750520639412822186429215080003584824888253390019384794879937999890335220098364963417696842252513283376010093616953261908832944992431555340882512084635271308537474775068567216586788168673332432887218418958975517258451722237380581316284229135653355920783280904622237100240208517304469029838659716492449525666877601602202575664894050107546736886795009765684344104577736644608,31014509997673049222409244922254643641104386036177734413706228178108378006337184067311741996267345302215976450373225851529383508700269138015817670652926864202174059567406382546484120191314119997809560068478717253529163488026881630322637333386430324515898775519180824429322870948779770620277075591569629564653384341290789473002757927816580244200278715651860056110686376594070110369490749306458136707801199350564841229003477675004950280435562809776600638420054121118813111507885821202702770550779528061295240661121519861048773469847049418123173158246637194483523334072927694593469639226071586274090915065616641625720603481994740593138545260134575703275619738546270155858962188060379155,[⟨1,0,0,4⟩,⟨1,0,1,3⟩,⟨1,0,2,4⟩,⟨1,0,3,2⟩,⟨1,0,4,3⟩,⟨1,0,5,2⟩,⟨1,0,6,3⟩,⟨1,0,7,1⟩,⟨1,0,8,2⟩,⟨2,0,0,5⟩,⟨2,0,1,4⟩,⟨2,0,2,5⟩,⟨2,0,3,3⟩,⟨2,0,4,4⟩,⟨2,0,5,3⟩,⟨2,0,6,4⟩,⟨2,0,7,2⟩,⟨2,0,8,3⟩,⟨3,0,0,6⟩,⟨3,0,1,5⟩,⟨3,0,2,6⟩,⟨3,0,3,4⟩,⟨3,0,4,5⟩,⟨3,0,5,4⟩,⟨3,0,6,5⟩,⟨3,0,7,3⟩,⟨3,0,8,4⟩,⟨4,0,0,7⟩,⟨4,0,1,6⟩,⟨4,0,2,7⟩,⟨4,0,3,5⟩,⟨4,0,4,6⟩,⟨4,0,5,5⟩,⟨4,0,6,6⟩,⟨4,0,7,4⟩,⟨4,0,8,5⟩,⟨5,0,0,8⟩,⟨5,0,1,7⟩,⟨5,0,2,8⟩,⟨5,0,3,6⟩,⟨5,0,4,7⟩,⟨5,0,5,6⟩,⟨5,0,6,7⟩,⟨5,0,7,5⟩,⟨5,0,8,6⟩,⟨6,0,0,9⟩,⟨6,0,1,8⟩,⟨6,0,2,9⟩,⟨6,0,3,7⟩,⟨6,0,4,8⟩,⟨6,0,5,7⟩,⟨6,0,6,8⟩,⟨6,0,7,6⟩,⟨6,0,8,7⟩,⟨7,0,0,10⟩,⟨7,0,1,9⟩,⟨7,0,2,10⟩,⟨7,0,3,8⟩,⟨7,0,4,9⟩,⟨7,0,5,8⟩,⟨7,0,6,9⟩,⟨7,0,7,7⟩,⟨7,0,8,8⟩,⟨8,0,0,11⟩,⟨8,0,1,10⟩,⟨8,0,2,11⟩,⟨8,0,3,9⟩,⟨8,0,4,10⟩,⟨8,0,5,9⟩,⟨8,0,6,10⟩,⟨8,0,7,8⟩,⟨8,0,8,9⟩,⟨9,0,0,12⟩,⟨9,0,1,11⟩,⟨9,0,2,12⟩,⟨9,0,3,10⟩,⟨9,0,4,11⟩,⟨9,0,5,10⟩,⟨9,0,6,11⟩,⟨9,0,7,9⟩,⟨9,0,8,10⟩]⟩,
⟨1,2,1,0,0,[(-1,2,0),(1,-2,0),(2,1,5)],2,1,5,5,0,0,0,0,67077621226683475199579847974441108151904496139450118154930466367152912562401292999417606226843717907964216088022122618446556831014072859607934580631290933868549340814214051640878937764797146109330728669950549972783687859518033704504975434312466608287060416491183596395158926013838956321038905535661027763063952809275546747647113211744868355160265146,2765284443354308777314961001915812342044623403304121871342442383990422673850,[⟨2,1,0,6⟩,⟨2,1,1,7⟩,⟨2,1,2,13⟩,⟨2,1,3,8⟩,⟨2,1,4,12⟩,⟨2,1,5,9⟩,⟨2,1,6,11⟩,⟨2,1,7,9⟩,⟨2,1,8,10⟩]⟩,
⟨1,-2,1,0,0,[(-1,-2,0),(1,2,0),(-2,1,5)],-2,1,5,5,0,0,0,0,67567238917764474904518552492199040763698660732694479081527665139859538559010266176074703390774345618097460525033550957147430833465682904107196186103126605933323855405131094134980337552222895214554111608076824410804674592723499646705865462230963325942187159140301382199857425225672462701808981732237934172252349094495248468986067806706820576042048651,2765726171250723595118940586997080626301681033284769934611817519121810510006,[⟨-2,1,0,6⟩,⟨-2,1,1,7⟩,⟨-2,1,2,13⟩,⟨-2,1,3,8⟩,⟨-2,1,4,12⟩,⟨-2,1,5,8⟩,⟨-2,1,6,11⟩,⟨-2,1,7,9⟩,⟨-2,1,8,10⟩]⟩,
⟨1,-9,0,0,0,[(0,-1,0),(0,1,0),(-1,0,1)],-1,0,1,9,0,0,0,0,54525795139494406536195531333929210076286731589958918740018455845523496388821205868485337008032325445445677965937750472717121664345166087472938403076426332499242719479310721106167501605607193657045720360312466757023721134523467596355906759630498430030163147548332547319165750200907948709198287710236652943048617614820226196182451859115903297250638073621007035634033443493713279209480601213728943922740322232997746440438555887591503988012618532834090871898859076394895459636529418772736236287354496501039590190086418976503912757213348746383372393647127373839858691842227625686542352817156343203946883394298177023092967316243397108828557906114247228187612610248760118565495629669984747298044259058608551954370856088277374012871678461507890805790314086866217929227371981779685244516455760753214129601771292759293074872278326793994878645287919729263103269783177626798739593173882137387094508424076114277404015308514768482684166440244211290166879826414800174777797323177755842825761065930305450905631179030754298325484675172338575015605803202196864837250577950316845544977109540787503447178559465268417523069879515979845661624453771650314806450760438444230722789739869085853149248721695270507449496029327443604951985666274828789251549267474054621695563157997915131880064288161280743882038904122067809630807784654969374993672728047285843136817901503457180693395742619513781189179979973342214180349446544975562621779730255862963125375557899337130129781662885888601962288849727603657293644341846070922967218678503013879641396742238263470920287991389001924411072083427820820179978078574393592218032425398573214785444424608222121921670062940939692177438814163584350065683582549964441740357507198999108125604412745404370357164924025118255954260563567022348810859735773450685222600682286343831568415484742617703128683969939106108370802640678113942333143960488913161776140548023124026176511828586951870542061050852719689731115104402545175864361202922351857906427431636785483687065550910345666301257030769827728544463827669263652453368856129568148800622017082313941956350644943134531300937413720948716448560929069218408565986922656553351951948794475743832413212402699182381727586580679733974004005159657117672055442044976254253437350517529364810686313680655013703551329785630460264582648125620722868724610446680496907749005661550226790465869662673340666036813294487864231422820998593194096942867650441482238712517842428607421168255610147495579163966125582366313410017947538617668415769643667477383443532413170666225736726737616393816606308927852130636905784037535955263967877794969332251904199497123624047936741254192838195601447554844570567215358345838152522908476881318008209333735813018735142601321292957590401232587462782269857460860587066394905594343056321430782297664643306092206018924923611940935549926903651614928786891724190439610029846526270463417610407232478075262336971202628867263716287704609698087101408696977319877058882746986122359716419204879315362564717088809920975556422547700886294432309913151439836792598951029466954765238013469159571186426427752157084276896760898599186315541988456867460417449570081541342331484905134361616970501934915694106987467967773876112126479682054189567546107312194304507319201942,24642758186082463112964513900168320643832931457000433873485526207367963508871907399838927305153851293967849962694885369834768216236692527858003650747798149559842889610744643239801240334452148652390504605025290466527326459854022602326260061235399920801696784152325429604682892813506768289203562375180453467549304626683537134783456903860130819089419085324292953913524803709475297955417092530318830550520185212285308841441659835010984448291655669841620905256410170892251398941072846979622293380515798974609564392495849847156033202887153714435309959647403256882149862269077464098302303153427361319628904202331989965020198310551075683945721182581312923533751324425025104645852490117777430,[⟨-1,0,0,4⟩,⟨-1,0,1,3⟩,⟨-1,0,2,4⟩,⟨-1,0,3,2⟩,⟨-1,0,4,3⟩,⟨-1,0,5,1⟩,⟨-1,0,6,2⟩,⟨-1,0,7,1⟩,⟨-1,0,8,2⟩,⟨-2,0,0,5⟩,⟨-2,0,1,4⟩,⟨-2,0,2,5⟩,⟨-2,0,3,3⟩,⟨-2,0,4,4⟩,⟨-2,0,5,2⟩,⟨-2,0,6,3⟩,⟨-2,0,7,2⟩,⟨-2,0,8,3⟩,⟨-3,0,0,6⟩,⟨-3,0,1,5⟩,⟨-3,0,2,6⟩,⟨-3,0,3,4⟩,⟨-3,0,4,5⟩,⟨-3,0,5,3⟩,⟨-3,0,6,4⟩,⟨-3,0,7,3⟩,⟨-3,0,8,4⟩,⟨-4,0,0,7⟩,⟨-4,0,1,6⟩,⟨-4,0,2,7⟩,⟨-4,0,3,5⟩,⟨-4,0,4,6⟩,⟨-4,0,5,4⟩,⟨-4,0,6,5⟩,⟨-4,0,7,4⟩,⟨-4,0,8,5⟩,⟨-5,0,0,8⟩,⟨-5,0,1,7⟩,⟨-5,0,2,8⟩,⟨-5,0,3,6⟩,⟨-5,0,4,7⟩,⟨-5,0,5,5⟩,⟨-5,0,6,6⟩,⟨-5,0,7,5⟩,⟨-5,0,8,6⟩,⟨-6,0,0,9⟩,⟨-6,0,1,8⟩,⟨-6,0,2,9⟩,⟨-6,0,3,7⟩,⟨-6,0,4,8⟩,⟨-6,0,5,6⟩,⟨-6,0,6,7⟩,⟨-6,0,7,6⟩,⟨-6,0,8,7⟩,⟨-7,0,0,10⟩,⟨-7,0,1,9⟩,⟨-7,0,2,10⟩,⟨-7,0,3,8⟩,⟨-7,0,4,9⟩,⟨-7,0,5,7⟩,⟨-7,0,6,8⟩,⟨-7,0,7,7⟩,⟨-7,0,8,8⟩,⟨-8,0,0,11⟩,⟨-8,0,1,10⟩,⟨-8,0,2,11⟩,⟨-8,0,3,9⟩,⟨-8,0,4,10⟩,⟨-8,0,5,8⟩,⟨-8,0,6,9⟩,⟨-8,0,7,8⟩,⟨-8,0,8,9⟩,⟨-9,0,0,12⟩,⟨-9,0,1,11⟩,⟨-9,0,2,12⟩,⟨-9,0,3,10⟩,⟨-9,0,4,11⟩,⟨-9,0,5,9⟩,⟨-9,0,6,10⟩,⟨-9,0,7,9⟩,⟨-9,0,8,10⟩]⟩,
⟨2,-2,-1,2,-1,[(-1,-2,1),(1,-2,1)],-1,-2,1,4,1,-2,1,4,755321997270673501297874268018608751101873395886351811370610639707147169251374753535257198526950808156837965890695819190161279701545074120188911284761074533956256176516664223026089258944387285450430047771970511740131317469244746092135009842304123589220525369386488285460283324146447784063819161994513936325239763884640722768473833612664634281263657343033551591431174935106495399026435184709105054671017643771183914843495277717569301617689178921923467486590490855003761442916582476810822717867624591710850866013246349917318026564499386786613239485518686002445900732436836668765594207273856483920239113457926483894965402557144349119329301934775004313993794900335276444179486101846845728300867904738132152748373480743617211322520109591828823263008490534055932723488281630154707891424273751286977635300713170305446141705727464808551937655687289074707561049419669643200750309702253303896332347633884624228547758476171026856350051743816527735323317807518009611870667465725263604092527741941824346040654648148294932115737704452810067379803075844315638310448310551120871554729620193727130815532217399903449810927948964558131678416395820419569449066860036274674189287013748968162858602352078202111464363844760462610441297153355634487146891337194076347403855968510375999982330799192705824541454927743900975208138559039076578611514613919018703302466246984633869051151620866296940409962104586983119582761311663411046252943341857576683677305781509739306987932091171476584092987339279412177121524865506879407793621986272528762705486135285939536824506521994229682216270910700580100204622683841287032355340645969093227182599240456606140350738675541498870458490628852041327809373479528945042398905402427862239928057061707628307812287581760475793994064743051299310979143326200089981718132098733840007065325988815111804733527329920916131857657068641771001360037947958742033488865326743782068955530754985684912926018346849672968645919490048125195763448361166229276274203872158284764449674722017406398058307682994791387826390084032460810202607425646097475821590879028486578320586614228138213229780658628250241407125442255747889511482338901032473617608401640250002163785034774486666520327965077061932444518017735886696786458492738543009778035416071517311392067096848423505354896037289789778305843679908799809268531689315168378366828077483511706743377675750870597375701598963066225598500626707387459405360481810881777969278519072863411089356998871050877842726540397188996302303703582130044537436486863635661772026429107008878370405862880469167405583872602023171023895895179468048739421289755549320623883466569790125321690342024193379443668141925249681869501494203098418172166816237728655436565904947082756919007163706930858577106636267253989529095950552089493209365000664508258619525136221221450722093855468446511252770984710248501508849805614966654015267498403190278145,4882608979386204403878834877302390063386531587955120687599305928738525636260089427958071478027026250839196726672542440598193484480208066932231245997088018722535057719994005572495252285594332802170568825559440348024294107922783111401067734285509483778480352566054883659222913687850997184136310468237606630332981769276820940038914513603233182872076813518485739906134748516995066067515195650678595039533723404295669735300225464886122647723010565468996717588376085544172900992455378321725440333282406997729649475084196173291205588985196974936395614391968201649285421047919618082845925627974558949343047132235799,[⟨-1,-1,0,13⟩,⟨-1,-1,1,12⟩,⟨-1,-1,2,5⟩,⟨-1,-1,3,11⟩,⟨-1,-1,4,6⟩,⟨-1,-1,5,10⟩,⟨-1,-1,6,7⟩,⟨-1,-1,7,9⟩,⟨-1,-1,8,8⟩,⟨0,-2,0,22⟩,⟨0,-2,1,21⟩,⟨0,-2,2,14⟩,⟨0,-2,3,20⟩,⟨0,-2,4,15⟩,⟨0,-2,5,19⟩,⟨0,-2,6,16⟩,⟨0,-2,7,18⟩,⟨0,-2,8,17⟩,⟨0,-1,0,13⟩,⟨0,-1,1,12⟩,⟨0,-1,2,5⟩,⟨0,-1,3,11⟩,⟨0,-1,4,6⟩,⟨0,-1,5,10⟩,⟨0,-1,6,7⟩,⟨0,-1,7,9⟩,⟨0,-1,8,8⟩,⟨1,-1,0,13⟩,⟨1,-1,1,12⟩,⟨1,-1,2,5⟩,⟨1,-1,3,11⟩,⟨1,-1,4,6⟩,⟨1,-1,5,10⟩,⟨1,-1,6,7⟩,⟨1,-1,7,9⟩,⟨1,-1,8,8⟩]⟩,
⟨2,2,-1,9,0,[(0,-9,1),(1,2,1)],0,-9,1,9,1,2,1,9,634641598368937348250128385907892376688054525245220358846388778715372043362156978100580631138245042737461031042725313730014871420244050449016597214998686271692209198122347462136762649164430184202952286507374764084507211897860129638020027137204551222301605925967064307728583506963078004992344089864746364777624311616288616699523874061788741274108281416126284122292927497695035903996358063064595964575153405488069070316845384039522425452195957476666731167286662119094602831231439663292202612032514269245922676921544764156395330146366895481012306227853208701470259579869679149185132120339556312455950957588037622305422813935165613286162070739616340970411477544475363469981636567207785424985437968350848761621421385823005551256365436201372575333424173748927061088997673069092084675028149575078923117968005902308125773832069810060507933809232565900211908662143240167954579425462763892798835944676057530155112476534557607572591431553841579493689464606546202748468204133999166203906225574063066131888197839061149556229563561713431929652669414350271140813749466751915245214815191991936592237620852030950604942884377914117933269681022980763291660721936975277266646522660984923982158461064371977195403375969241094507100267025221579040709114460876360017782203834104496792722603994532937656837483819844339237853122293873830543912483435505155786325657187406787895605311521488191954054150023728951874005729786427999537433926706435600909640383527864289594275766471034233000002698781985210512029590772629375041461642158610265291933032602750266613971137583680759644292573245232302660371484738285472065994043277949586562228393651702988285497499356010657360169595619244954080500046302181689648154197671895464250870996428663330406245550024673281973402721473474484107555087833760522067762357007723507738868107252955156847526844447967955158484683788069833940134584511383763594734354431754737223809495848532624540063702410795331544721030359287627410725562864786942533310947727659193982291325032053655353953378461909596342717693725282247140845126892871966760332504111962357024671584023902475362166562127551526544237993079185267059381010486019887389452326683312850432036910657527141709080130030703229201259489594646486506664090516126144717399504095954777012814903754499064167188220192504826150058713271858273704036703161001629569318178779759151340175392455892234005342139943722570520189417177153399910376973120325023891698154157597289714627879631392006549071768498391548430770412112966979681299981546944007900848939518998539961128370579992609994968501752058925490782111573726452041593116907566091740119733410041040180312645652779817951098383550281009955723914543570806454823636689644226164301179550003840890523474632083547254543750184220904236459925187346302250509479808139724454108866889929971103227019147010490908252385922566596741236335901913272562051304593417336115406024555971533318242404192248016302831011000284975874325784412708947404144441783475030227603511345072109619257682237641837521587722543700454832701468458598349084411337244552525698642099674932596270533428429936991125703255034429777549725621910244072145024558413900509283830673943219926452322238166652979319340299424338615962596609370976692453352500385234795673192975023176112894452649792455029858650393296339129376682099153195377289677693818680461108717131857549702582563388488609621594454570820233270441417322384917651921950606692562029290430147980020440711272078873455814958922112131050494304663049661053004244191368184884198235914334180821944171274514272295585945682630900385126500610758228262590809018515549849791366185264880709071634547605471576327385078189518769308207579045810553531671604265798930337919428558357457795972121057124359460513542328178322349310214136912277689775700107887699876637698893213657584845404854098594003390598094967947489997507065594778677588570452329414694644507749852184217563041315829842971413743839875087291208714598791809820437727981282797836529807396729867486005051213484080619418610967000220952300030809878538788124914031163086941044851023101374847802580441108676157809229539603959959677684923623983037942206986928170229450671126754364491122464847271551115748953840977873622522525529471745074034209978774881182613998820055543534023716612135637849332846587379756674563055413791313345109288923217376545948849360303731651670212367228960863140314531083599800289908674491031253848468896268905096407035663748579190219029329822262607478331691760549235874286184297467530237514531635181531922718054275313972284315302947027296905293057584927366784605780239712604808082231706839939403763637419794916700007162071331284113059697308630917327959928286288258890547862462354759648943343716888829922938791219978712231147828991037540132198645186925320658528195916105153440005504721836831167335364170322774358817520153712957538090295448344561061855160218998500713936379997950079594784023780205086974424175299300621582896526886630445110766065631812736273577436972266050811711942325804960665882768431592889373707091368005121904557578326078382768271343667401387104984262813375105410128490056572042808510582047231165113409343837673349466835302753660552714883126792722595270648552454719234347343733489415024795063777775070885389348824842684089175154990331454647825249398798765668613289035778853204063519987149247118231430040603764073398905888710865461714989414872089080049759184743056386096639195580553358396314245122289272204341176399535638538162443362262520391664439902316151100276011067959748298938997596064406340081749794792545038776821745445177819290539658037448188199995894033063153678924696923990775066814092576594078021899604954032281304035643712820651699002733803079557578460245608182362390916013466136445471775076448688060760072870669936910007140751012880010849932470917113757961824733520009160593569069572539660234280139563698850253782205683643949675985328249506142200860339018236838296176524039698661153188218628913586837654678404081000908169427804112343659248296074101113411740072271362004209248208466738413654810963638178857036159762569085100020573783466051591255698318912572293873975062973945734395891960606681645407696577787957795569065608903650496833997390448725766460228193475896516262212414220484441509916481129484883977736905532456770041623129598844324622725609578910138097967209791037607083345297254179226442497374847486576108347257427750630369485317412745214798434459441162596982004601747208277915808445800022170399499526582592930642787152433154,2054656767860080698621563435667250759200572820892304697806960550992998253042729026139129020810448523655672525233550971274376016971059078968313693259528027666504690423451359222896698367974471908456155994315989869170026027674633557865456978713929407734594618281787323778837213830103605736348218703094793626387488527935440216449045594072307030722369407458415749402817145413407376275354737946674419913278713942042518313086238914385863496173722723824385342284197075477960374603218810062903310350214582754725558817495166494617018772501890571620994111398600775634792662166841841254687318083400647046064872032642611378805087238938580207473403921857217822817476380220794727574422649175910086801862843057155503077253754933119412223358943789320513025274407609447621339036711330047718301932380092690938266164847358690540185683759048092836576849345030215354044297827523066131633708779500798057256161866387650043662062202423572196357854420795567916960000726590235013730703041097866638814869341630072208770366765856522257544670321042865905824621252872560748983276063264284119945565998591055705218178703942704789590739120363385939886597011500760933159019177993750257840511743011979678334560193099062347856451842875692622035027534495353190770990023931789063831521444855934778211144417875620650852555293722262766599858383958736631588799503928368299113506137304730950032143091396642840,[⟨3,-1,0,13⟩,⟨3,-1,1,12⟩,⟨3,-1,2,7⟩,⟨3,-1,3,11⟩,⟨3,-1,4,8⟩,⟨3,-1,5,11⟩,⟨3,-1,6,9⟩,⟨3,-1,7,10⟩,⟨3,-1,8,9⟩,⟨4,-1,0,14⟩,⟨4,-1,1,13⟩,⟨4,-1,2,8⟩,⟨4,-1,3,12⟩,⟨4,-1,4,9⟩,⟨4,-1,5,12⟩,⟨4,-1,6,10⟩,⟨4,-1,7,11⟩,⟨4,-1,8,10⟩,⟨5,-1,0,15⟩,⟨5,-1,1,14⟩,⟨5,-1,2,9⟩,⟨5,-1,3,13⟩,⟨5,-1,4,10⟩,⟨5,-1,5,13⟩,⟨5,-1,6,11⟩,⟨5,-1,7,12⟩,⟨5,-1,8,11⟩,⟨6,-1,0,16⟩,⟨6,-1,1,15⟩,⟨6,-1,2,10⟩,⟨6,-1,3,14⟩,⟨6,-1,4,11⟩,⟨6,-1,5,14⟩,⟨6,-1,6,12⟩,⟨6,-1,7,13⟩,⟨6,-1,8,12⟩,⟨7,-1,0,17⟩,⟨7,-1,1,16⟩,⟨7,-1,2,11⟩,⟨7,-1,3,15⟩,⟨7,-1,4,12⟩,⟨7,-1,5,15⟩,⟨7,-1,6,13⟩,⟨7,-1,7,14⟩,⟨7,-1,8,13⟩,⟨8,-1,0,18⟩,⟨8,-1,1,17⟩,⟨8,-1,2,12⟩,⟨8,-1,3,16⟩,⟨8,-1,4,13⟩,⟨8,-1,5,16⟩,⟨8,-1,6,14⟩,⟨8,-1,7,15⟩,⟨8,-1,8,14⟩,⟨9,-1,0,19⟩,⟨9,-1,1,18⟩,⟨9,-1,2,13⟩,⟨9,-1,3,17⟩,⟨9,-1,4,14⟩,⟨9,-1,5,17⟩,⟨9,-1,6,15⟩,⟨9,-1,7,16⟩,⟨9,-1,8,15⟩,⟨10,-1,0,20⟩,⟨10,-1,1,19⟩,⟨10,-1,2,14⟩,⟨10,-1,3,18⟩,⟨10,-1,4,15⟩,⟨10,-1,5,18⟩,⟨10,-1,6,16⟩,⟨10,-1,7,17⟩,⟨10,-1,8,16⟩,⟨11,-1,0,21⟩,⟨11,-1,1,20⟩,⟨11,-1,2,15⟩,⟨11,-1,3,19⟩,⟨11,-1,4,16⟩,⟨11,-1,5,19⟩,⟨11,-1,6,17⟩,⟨11,-1,7,18⟩,⟨11,-1,8,17⟩]⟩,
⟨2,9,0,2,1,[(1,-2,1),(0,9,1)],1,-2,1,9,0,9,1,9,639308080709883201296022598231710484301292080314721776909341511308098237785952023536552497854162616294292833891851638474971950136234679725876241380175532651703873688387199150519212714037285444362040194538938799323392991196836035068847989546788502624481323519479565359096216746838734899228085762351233899773148992729213085681091648237274861971740652168284191298618988346474967243814502835478991595110052628330053966093791771721120262682631475659114187857841361552535182504780635906643695547372980331188373413156821537155310306412093931301279917960027068045582447913511660634125824165576050096148017969134886311679367321502229802596797572608273204732517860171757376070300383522906868651667241887802681665029913881844581068157313997216860399660260739111837385167387574452113865669607698925802145066557907408141054753797065183433894818859339933988804781175623092544056048013990370456312363521466487284183840632936616688087889773224694472533336394383113008517176669244937930743188179472322268150843707523333631530224504209633392308253385582554247548099349536832628495604165477827136142890626352161354496991806478598830538744476516039213519675194938456408238550284490379505593899831030979235533590793225298992734178163163782502598980127987217140853145485434940358791274232150312412324696388335290355726525569288026135427033659399952562691569080637109214196143221915834546189492507564590745836404216117420473624044755385413262756661506489509293055338319059306980351943758605350460950597913404012991493289959617135258807376267901601955267334048697253026647535147562203314374865934280190098665386011501067619505774927160160097540945305449916330722015245796117525498324776148928946411479651837364691926059866581986314548783626925038713429431369767141713901878119900218715374731317325312833178189343104536388916957831625465417603375734373587202115937800043818332199713322464229252337907372140358226364442188150113931201398393577498865468345972951443219635099128615143647566890789868678791946851931358547241256811735337284599261289372803053781919933539254604495861357188354770951864975942093913115511768868934860501316636670495005467220357681273022080736215576354389890948800383270751739527665587925927320736972267644868319834468052873483195873749447076075596731917529685897327861324912433782563719695795244491205868552655383670246851677526688039727804599310573718021227477742341221461808011714503109424740306235108257773020325395406145742553227380090848775857974275635312263599550071064272302453919893969364113280697625003937402709464067232479186640127675276974459132615309162398430616559094991763034068312149642050439713051736240611907961908374190244742832126984542945908475039024884862085578835369962782076432583774165014107166631083878143299128219409317323273245767966221940585230275132489442005028802406053648238211724101145810291712617191689416812700243069637634059957533318350188096907636258371413140666775767195905056754303297415717426101877042684471915644305541892132237151983143648000050796757734761495261631063822786510584966040334540650225525441383191257751017424217788868143268449638673046843961731946240877313485946282099313634352103939035930606390599747486522175747768910461338681002307887185690758399614597365046380227674105333255291254703397960371571634339533866857402242520034046719935041946625852348266096504981144993075532960434834774653571687045356491063344484901999151320448879491699411028534761241069484703281006793143620566402250122273988528350263768019253054461855492298894152088577552974392968842118724486025586297780897069388197211134314531597657179919057864860284180043125371279060443692044956266826488997083582958586731459369080151213629201775848216870005491016828717578632581988068686452980302797702008378751641254680936163350013821763810671862533691064454170989758841053464073604644859893320727914939850189528313903189985116323439598547615211391543424132711012655983104086900414200050482807333311355278768776534668045486291037095952210303517449828663213386311301946948746734796811779314231705993650242891404718653899022927963665280003634753702194276928752880522703718303280986142060396525162395053716758011834766137722148337299233078622718074153554508807733694894835616711732518393014795799955440928974027115600190086598831461696282428249012171349177224471861043828299854280522245271975332797938216514347760065795953393732718372410435222674766482287023390108711182618814012950970123804731576968580086456929172395357013597630981752578796930601682789734648905467163731929613134658008297074471288386146154398639471273547312130140595915775423981778614532494793204420460455082380574272688671667968898192276384619233934588853876538693683744082832021643439076155327911058469700176124170132326049892246115071271410788398742145239571102278884917174914468009392041251452145521199799608880241020817921834388629082001844144323518951815803814519353251130415247429816306743752643612340687545222498037723224061693225939448001440633049588211016569031203118837867897915831696026899168285375900947975730570045179886571475648302601729624355866613879884970789901819499337961344689607098200460610287213372750801925766877691453533393006731904938576499562158051806224221408735609261022629397774420126860250041549075726264879321818762461105170906871580351799019814786565238713753000207536307919073106136437654524735292727648673464350338784805030403719951611869962464276115717634083284528187883528575046224687806202755168928759800835798930876130715293738609824642034613926327266407439379342915877495587605952233814625939071600723425159398539483451450653785520991527354463308832513732965539561838927489435655655721634079413053010994135256073889868238525166213093780300837116572249062890280801775188072852961727084742791993027020872699468399724514280960953591270744517696236117865458482668631651232281805462256147466491022968718454050665116426469864788276762769860838915400721176156930929863541395222746555950410302652324089396020749797605473620081965966591592834703237274663743067577200840253061844771548341263180397105388809468240165290366881242317836541917290400963935696743192591642583340422340585153015367515197384433219836627202658028334914267027474400812841380227960598724185253260383273925042837197378523074789327177217688911127667643566746652044781960393816539268045619704643484727916149518716374048828365968327750862793401687646628222056861226004896465421194722612914501612637420456180078791954873819209882828624042936324,1689951571662224593702764885085926764076752386324366260193150269141503855551209635871982162456480023889919879654985546015788620522534355821814205642121472098773663682013099553455025941725108789592221523290321909536706618252236574658986259227490306280122863997758540648850058764070892433718616094552365026792871253145679562951737026295368508429343270477631241166366452797535420269322268597878895813999754360103731040883244853669599890083430082797396459676878598835097587466587840246242732867850233264282547411651201318992180703907694295849798361905973348281320510694218941911089349087017126258238875665075789670715963469842408672129878668575809366156428008892821061815227934300432006218493776427491445504757266356492220146315718413893153894794966225825951718715928166192307366850346375005466929617015342104062313779746883439895490570269435842494565094814058464212255700002891005148995787995353510041873236857061671257498485778022258004413664274699612495495186068944403517625414017506887763853350666379103093141480284258561597807906961993589541076809906910473627634266507853266095897726882202733979828991935364857125605271512932194223284719988422223681508523637887320397399919205708503650061727291972467713018400058817544119703374292839739235741559763145227611314788757389079651484974709978785365359903051432934375775461054700790140404746462447979710603920567106164740,[⟨3,1,0,7⟩,⟨3,1,1,8⟩,⟨3,1,2,13⟩,⟨3,1,3,9⟩,⟨3,1,4,12⟩,⟨3,1,5,10⟩,⟨3,1,6,12⟩,⟨3,1,7,10⟩,⟨3,1,8,11⟩,⟨4,1,0,8⟩,⟨4,1,1,9⟩,⟨4,1,2,14⟩,⟨4,1,3,10⟩,⟨4,1,4,13⟩,⟨4,1,5,11⟩,⟨4,1,6,13⟩,⟨4,1,7,11⟩,⟨4,1,8,12⟩,⟨5,1,0,9⟩,⟨5,1,1,10⟩,⟨5,1,2,15⟩,⟨5,1,3,11⟩,⟨5,1,4,14⟩,⟨5,1,5,12⟩,⟨5,1,6,14⟩,⟨5,1,7,12⟩,⟨5,1,8,13⟩,⟨6,1,0,10⟩,⟨6,1,1,11⟩,⟨6,1,2,16⟩,⟨6,1,3,12⟩,⟨6,1,4,15⟩,⟨6,1,5,13⟩,⟨6,1,6,15⟩,⟨6,1,7,13⟩,⟨6,1,8,14⟩,⟨7,1,0,11⟩,⟨7,1,1,12⟩,⟨7,1,2,17⟩,⟨7,1,3,13⟩,⟨7,1,4,16⟩,⟨7,1,5,14⟩,⟨7,1,6,16⟩,⟨7,1,7,14⟩,⟨7,1,8,15⟩,⟨8,1,0,12⟩,⟨8,1,1,13⟩,⟨8,1,2,18⟩,⟨8,1,3,14⟩,⟨8,1,4,17⟩,⟨8,1,5,15⟩,⟨8,1,6,17⟩,⟨8,1,7,15⟩,⟨8,1,8,16⟩,⟨9,1,0,13⟩,⟨9,1,1,14⟩,⟨9,1,2,19⟩,⟨9,1,3,15⟩,⟨9,1,4,18⟩,⟨9,1,5,16⟩,⟨9,1,6,18⟩,⟨9,1,7,16⟩,⟨9,1,8,17⟩,⟨10,1,0,14⟩,⟨10,1,1,15⟩,⟨10,1,2,20⟩,⟨10,1,3,16⟩,⟨10,1,4,19⟩,⟨10,1,5,17⟩,⟨10,1,6,19⟩,⟨10,1,7,17⟩,⟨10,1,8,18⟩,⟨11,1,0,15⟩,⟨11,1,1,16⟩,⟨11,1,2,21⟩,⟨11,1,3,17⟩,⟨11,1,4,20⟩,⟨11,1,5,18⟩,⟨11,1,6,20⟩,⟨11,1,7,18⟩,⟨11,1,8,19⟩]⟩,
⟨2,2,1,-2,1,[(1,2,1),(-1,2,1)],1,2,1,4,-1,2,1,4,1153587831374268721725306364003707278718000387781615762346621554757134990903879297639446364559723081012202684384146979531635014410282222565146864090200900852160351043599956907603314256012529302023097215724686812639987156497143753329401593402426979458437192759551508431007435541140731857003593408390728040320520486447442018409161084262229625803360051616431615584413551629322612828678443951821848894294881358777585115458513362850044195876227878014734534076833583249839686718569157252615099459238706542476322734666069672209119241172732069033750700253315895203018186444858014953083952554406548751431414680136048781072418026628078066130581133544467938719114622971466618852673377453860411513087664323741311174141904040106974591055133714196517804318550141727486262192358485276444042151038213907513662532121541319440793925299546832170622837620912420797537489464641673198232854501076356631929250567966138202588569751799936088849075043937087187614268088061652691567574402686388935337843645994618223846002097727304033683635503648402308958168262825137873452837207836826360735761702097653063212984831818676152454869698217763472495131735149323324226043459986777017665550470690641657379113846521612434947530258461508086016154919072946262509728197753758782107870858113120031055264601438100626497185166419934925411908029523301462605029897276180952977396169629704624166875404994684983970063684450256719994737022650534816051691595758997537486630926721190135200947049393437921965554846611929335804443409907771653853539272440472740872394389776665618274345054041964386787093244178152785828393650489999126551146322713742887289091555018157143239643372908160911388805315983557497808620265245098294601690911371027628482135114669937904218198182698565045421159758673524951955102934379849803327780902502249490131789310092714931873878654454441553732893355194912827527909408566488302167905849157645670189904676505688363275952725371178355192114060868467439820805519276891957158975911147071915121423216467898947749053195247773611239557323810688312319653798155897927931495043617947510849369240043219512056878645396755424592550746799828096586903911477124289908096854876718349062634670840452081697376608998008329234596472326741678645894003895052632991201273264154620929157171340193149958020357957737103441966765934306189991217741199176338170171483097304296424983682252828597534391644332562773784259311320321531816117983033701788662993186822975499909521793901327489016258219619175870925668830482977153251634325443963107711526043960095505372415469695281711523440621899666146992764652102848716008529899647468618129992083714812052858701235360231307916590131193764431923756255366000614153496376140598861272683994194535004674403699743683199379037684973666088775444463191770845273679569420896745675798107102803533959784360543744083528054357076186623208130788531039192203034013287896071098373,3076259518759175761489310219671492247931492068471880096363200420796519027558227238326995880730482815876651055056527591756084069469035900847118737463125480735963539946211283122456736470050727688730799466664567522094339382788890077519221040734715331032908040869651531945131263360282226540256403335104698999592762714506357071445439561629961251457311375364707546473786233907265301267613454983284099414973482941746949835837329134495323596630667997558742936633395244769515738510314955105150095812932020428040820245311385239288331131995129287816606076309088885924149979772250097077935913474825010667931076528607270,[⟨-1,1,0,5⟩,⟨-1,1,1,6⟩,⟨-1,1,2,13⟩,⟨-1,1,3,7⟩,⟨-1,1,4,12⟩,⟨-1,1,5,8⟩,⟨-1,1,6,11⟩,⟨-1,1,7,9⟩,⟨-1,1,8,10⟩,⟨0,1,0,5⟩,⟨0,1,1,6⟩,⟨0,1,2,13⟩,⟨0,1,3,7⟩,⟨0,1,4,12⟩,⟨0,1,5,8⟩,⟨0,1,6,11⟩,⟨0,1,7,9⟩,⟨0,1,8,10⟩,⟨0,2,0,14⟩,⟨0,2,1,15⟩,⟨0,2,2,22⟩,⟨0,2,3,16⟩,⟨0,2,4,21⟩,⟨0,2,5,17⟩,⟨0,2,6,20⟩,⟨0,2,7,18⟩,⟨0,2,8,19⟩,⟨1,1,0,5⟩,⟨1,1,1,6⟩,⟨1,1,2,13⟩,⟨1,1,3,7⟩,⟨1,1,4,12⟩,⟨1,1,5,8⟩,⟨1,1,6,11⟩,⟨1,1,7,9⟩,⟨1,1,8,10⟩]⟩,
⟨2,-2,1,-9,0,[(0,9,1),(-1,-2,1)],0,9,1,9,-1,-2,1,9,648641038716319964155612429190190510679718402470482128162341499819643166847876252897707220621917548218347124117251486833103720378875340535192255920496995095712601535887082592478509305231690304030956745818571932989322090572153160449559487621351059566364084918262940778592167804106572923128258462800938744949352809941635097079612290724911945024197111661808113818227459817668780313815067002974999218365266179855904575790190400312793564222518619823258541409064458424800232525993789101372530659017257086691565284748393521937830277046940263510366788304985244503316910787755582962338210580269320808976922444913593756478668579727235013707762036016851237521252318995073960123188155031672725477853983985054555998633396857313464138910480923126132646082486081524432536029015196316444501737224799169402056913777888254306541607929490398654867369000803893077651195562858789798647706741081289526639332967760117612790416137620784427725926635181127432236955331418849940582298073754721828622345072827909833031134748488489648794498437496295264478158533247437704040624901222322954963321477655538908171277330414949820325353594723677602274308127303576194223012771667805341168300459050735730615121563325373741526073199257055734878941496401554593144082048805517608555479402525214685313676289823726397369635788683627229313976972284229593680117631646153359269417181219045286966600977689870709569105158534716200452557927215619876845926665325131268115562829927588628827347461170519623245405112743363195230614437990033722846017169672467303874991018884816656503813287345475858027273126099970916200559755258552781494911152034896142149779531875599059492145846261185694624967945456241236041670537644309792919671163566369785687565591569824304608520106921222689932538301706036876204866176586351224102599724708936052409944468242084069129609663038237070728691965177666138056367489559449009846787257428674789305599121393029523804051338587460120457893949809760761687579548985050984225771578091708398296399025950549444023610200411460876505423529563774066934826103121474409419679288463597423054141699439881924896241194437218774201223032171106678391564438690205646225539192055319699469764152749889478018979827126766150204056420542691781111461985192157747985942547953307399560809877352552374162362428635784953763997296910518994057323607394893677429050101210754193227056773774957797469149305080916492583810486886741288304172473429387454580871093466069706641119494408407660675948295283542220243213645574401892907579358072394975344166492250902502498481989407179345911394417477061336328577931166869493007394431164153065718321123232141301373919237093285285142306292098657958330515502403875656974529426997750925100690081946021400732725915863518993445506487323375360588390535551042900685656388991792013082316773350889675228594065998353794799374414828820888201325655150186024334278445145678925201392490658620330847392129385840123340865350070777077493337001842253076209256097650213133345586748657884896006740044983550144884613634361536619760710127006521173815292100653481377570806358392916807135968261720552623815420875972726764154204170632396700751223090664415758276988051218602426005430867660157529685031838521901548774418946192869907714794018681285727091100569831885611469004265127151743116007102739629988799107243526305747633334069070257853511099934948628940997421364740119003765719826834556402019502041923469318652619823564296370951281512156206079580395059007460652002352641377722405819895239181402716466814009248165904352544624111902969854659041746041673383420892150351803156313044657705119842205760012811044804364822855054763363730997470248307403111654122311634783247357408695748489128099325525216678146843872603737773965322703549144203969410337257667310559890504825461729671026860189714843058793861300684137830216671538718976952772723098547694472049465177923533513259351804233171985528155557487086310064621248392162727281694824019532269219542201973299396794609493817454546728270839776164830387978121983047088291210475051215368399914369314959514694399676515809140542283859995551940999364744090185783218932181185422933116134677501285537340473069099778155619666247283557146625125164184428170886334902867657814260406989679161343139341172313284291146812002420897340934699609929679989189477361294584732654114839989641037483402809138475216731629567894298833767819264455248579310453694261972803636587719466237901767153131867022455373690087759331148905047191358592386405039505360130179609101145785575392782958494772527492346470451922030232208600145091132161439729367605784860820592466978156725399152919784210606618324231791852921848166846739327244792400411230388182514213138165226491290216629057612948655231634675867126019401287028903097107728291984246733223109042105509623277695736682997656956193395484668834592879828376827147877420107466997446861983957114631865450348017463915462254202755647463764460078251890577831339890940068062855261991526285854221273299826560540695002202374004899143749079928090097184231662574910841923590418731110457726009552902902928271420297732052589889577808250433042255998222254486793771190031550160225413964236973337710506202129825267355284228953364200230160014554471059073853535376368194153422550439363647771297663916388316525775598121070913248351532918306774863207281655775802560572983394380893459580874859857200231638214359930794957815455240363214618564463161745758684486831572566163057475665806203355652489434149495809213415723089101618811478089517028257902649932377626858302019565141749045732552800768858553521357478417208685366108101600201397888827604910561214125261411069991269531798759087895573200365447459305313566748797242998438362137762517533681713766461205322396050540793120725150867014739228561878226823933937540905828588498181156946391512790379887708604887547402298905837608926651857856745848182911068270702054147478931404117423852779821440590971841837309784245984757812529172190123359240761771896253352685578442075007956793354284002978867243291038050232125111940258666672290968713445436554672218691544506787961259212276366229944032526886791415538493238954741844592215979962478956515183175148863966423270907056674853534811484177453690733155726233674328069637448447408088924995082306088700444274935217938530530816449472625254739999716397069219993937858817384551842845785750426102250635785694726785821034512346801584834388294127162736788680776851719252706685313894649594308304501701228819614098295407276903853909332516635820806241541259,1342802903519550623822292318469195065717906543610183654827047656837147708395153708167809773617481456347089224762297643703100221560158947819411105231600541190906461626456124803141960414604393711889661470843731096666581902772694835413428767308917558721446370857924746018051210607236798004545405258559996180512747273916390349827527298870936281173571491154279721287968085885973711500539199326821530768874691163265262328524315252247548021363062599239218266483648718464625096717823843635878449018570778536558931405008209284765296044873233122199749497492522611950487330349692474222952049306736072961406202409472227095156414831558708647450989519877787050908532750551249528739449272840985159666511654436193993142109091891514019304734280264288655516400603671527146674227260328257860444812021094559492852457657268093005223802272116432980602530454074942201665752880043858733851454732834961327411356508005556515579674789891316063635412636788972847936247300860948767272075999354060371389762049829053839492830800312579450995030982147514219190929328216211217373947444012340502367002362184428508193221352328184445174123823854080392520472970938345982248026401867327620709096232141079209852506234063698884593981019346598894561159694668016876477436418643773756855170677604725845852035289851447331346071548464907943834786385828629625428064796630060551325038159383094760767826126484983990,[⟨-11,1,0,15⟩,⟨-11,1,1,16⟩,⟨-11,1,2,21⟩,⟨-11,1,3,17⟩,⟨-11,1,4,20⟩,⟨-11,1,5,17⟩,⟨-11,1,6,19⟩,⟨-11,1,7,18⟩,⟨-11,1,8,19⟩,⟨-10,1,0,14⟩,⟨-10,1,1,15⟩,⟨-10,1,2,20⟩,⟨-10,1,3,16⟩,⟨-10,1,4,19⟩,⟨-10,1,5,16⟩,⟨-10,1,6,18⟩,⟨-10,1,7,17⟩,⟨-10,1,8,18⟩,⟨-9,1,0,13⟩,⟨-9,1,1,14⟩,⟨-9,1,2,19⟩,⟨-9,1,3,15⟩,⟨-9,1,4,18⟩,⟨-9,1,5,15⟩,⟨-9,1,6,17⟩,⟨-9,1,7,16⟩,⟨-9,1,8,17⟩,⟨-8,1,0,12⟩,⟨-8,1,1,13⟩,⟨-8,1,2,18⟩,⟨-8,1,3,14⟩,⟨-8,1,4,17⟩,⟨-8,1,5,14⟩,⟨-8,1,6,16⟩,⟨-8,1,7,15⟩,⟨-8,1,8,16⟩,⟨-7,1,0,11⟩,⟨-7,1,1,12⟩,⟨-7,1,2,17⟩,⟨-7,1,3,13⟩,⟨-7,1,4,16⟩,⟨-7,1,5,13⟩,⟨-7,1,6,15⟩,⟨-7,1,7,14⟩,⟨-7,1,8,15⟩,⟨-6,1,0,10⟩,⟨-6,1,1,11⟩,⟨-6,1,2,16⟩,⟨-6,1,3,12⟩,⟨-6,1,4,15⟩,⟨-6,1,5,12⟩,⟨-6,1,6,14⟩,⟨-6,1,7,13⟩,⟨-6,1,8,14⟩,⟨-5,1,0,9⟩,⟨-5,1,1,10⟩,⟨-5,1,2,15⟩,⟨-5,1,3,11⟩,⟨-5,1,4,14⟩,⟨-5,1,5,11⟩,⟨-5,1,6,13⟩,⟨-5,1,7,12⟩,⟨-5,1,8,13⟩,⟨-4,1,0,8⟩,⟨-4,1,1,9⟩,⟨-4,1,2,14⟩,⟨-4,1,3,10⟩,⟨-4,1,4,13⟩,⟨-4,1,5,10⟩,⟨-4,1,6,12⟩,⟨-4,1,7,11⟩,⟨-4,1,8,12⟩,⟨-3,1,0,7⟩,⟨-3,1,1,8⟩,⟨-3,1,2,13⟩,⟨-3,1,3,9⟩,⟨-3,1,4,12⟩,⟨-3,1,5,9⟩,⟨-3,1,6,11⟩,⟨-3,1,7,10⟩,⟨-3,1,8,11⟩]⟩,
⟨2,-9,0,-2,-1,[(-1,2,1),(0,-9,1)],-1,2,1,9,0,-9,1,9,653282475850948968600782871663329494836792243278832370501985397366111758466661716204569358173166623820384526968061866862618483009489303384248730658488605407499591252314345869889236782271031078068099562435156820889753824480088841024683756769750788353106226479067331886808551630358418781627679280792954255504949939194887625652608854912449309687103676900815776603778967730232136619143150873920174578879429049859845836703721546460105258201757800195081470878592432131080063938151953792380263730844618985496520896506084097985853180386550926997243590830868326877241587344363473162075546706491160837197420718560437657055176040143705308120730906288417010697867024638375854872628381801384347517873233330160847558916697027174360647337529075371029153638927515257638971462717158545978235488360107207463270761879753894390416764604541872447881395917854525300152363411999629679081937701104845806068644604096906525064542166751556097879484138879675335649520399997330999064354271397110931307383975820672289957386240963536671280521868715139996744680148851481243725394518560020100709054732809022006977521272690690336296621907634895878929506079313090150383581167752966567524752452717163534275751075470004046743253218569252550045107994599166772423881601991427506720182013021614096110417543904008910581582542111813023247447051583921378808619279948860916894805715600870783052472059551093286144259991313426499337826257392861290855610257521758488290413002558434432139764614099431911073208940811655884593364221017292954519545041201939845187753697661394618430026195728765335216455030496337081213945205946566236419458489974322875264286140948367924645277877363831729832831153393471185003213161433560295929920784562658714517299851276269506730072387850110486535545266495316982142147006853645230650990791689667770657298403020264543034778474345151459874688974091728807805145101537581170785836995294567146481172348044559498503117019967308476400431955803306618093372678669422609249946289809609973346176586962997653276852750427022302802242007535551684405346987874743414599207007455820935237082070904076493778723857086552825904019767155252626166187146802090623728936876551004529956244234809247605493158454893784450310448163132123336959576700057606871480315138206386737626583624822866471513665595982730928886071371709537966990810696776145197153728489660352492902172085259013309352615686908752515089263553809517567907205444866183614076770805900820470270234835378806571220482560085984131836769539342752483471120807304673026228704881761026599612836829303353813173815344002896977712546238968434688693816298613944690792296634314619482382555255877954466645345294535546883551624304357081690565186672955332197382211412359243537898675734602934064160029852972402476592333651436952458272652760299212619209525791945952383969367884217718838002824418811841349897172272403853862942194248126310406384519792673700727768411524320621413971335800920668405710607208342301944304872379155075928467845137429797763357880465527397200478120731476417752234040133877848090091054765220694034944201247261092752067821448335250681105869539298261575785502984583690450921040113967686632178282858695006600304775045944050812064259292875672987549737729556109005007614436833534065176934350450316091458479476194194797443485431824036615820046567062788223926535615895798896603612622181999093410175808681527669459520787112216707085205690681894585280875227570395016787407994798852646966314728818830558502473168747504836034519310968232698374299968035810070504597003713210791599344622688182471451515564672127797019713785713572974767974276619436779662978009465814393870363185840605831978513405562697782341414955811206673870470266567553732052191013140018242754179476146360875740673749259371839635977892746475287240392790473747731480235416637473323350275658718354399089484904766441345028847870858673221046380450245682931929079969878151840709854814893988278835823042491847363968141473027066835590819063449380364853491098772988734893041983413765143218364259010725762411155287522282012216606965833355853035479866472510422809303485553165524264733998224565867392565753026438390007876079666093287455399380878259342000387216013616041977069386979941287483255173323245870433019758434040868504389183772172001623896302146861681370478012820800313760822709826440174302345793573965458785151060701205162117565177370803047716520645913182686482968702190119668184130245329071283255110003675163688029035416676855195648725124922125454770360659912733505104884979208741869434873255327893921359720998503932747545560137503998669283734001021114434456508535181788522960081568932274556630656969881219575804970595216529102353709819949955872865577876517107606938462670949817652956429615305475958945155475141982510044018270249063539683647805505005359163465606692866940112072284330223077836285761681135818919305888956662395088348078585641414253528758361025699702562998501009386685540964229398264941526940395054465523409769995177972184382133090292548581112426234878293412816273435450398794193011350632201322478206682778066162242676777062030212478542478594585640339554174306477777965025227710500248877814358918405154519484382422797035533252883409689042330806554155608978224481457056360965996726268583168327366650142214874069860077158917862234278302934505499429671503984175875230651451114249818557504387251141087292984328011613972144333004541061711397483770341275087816581475195785000395630380075083205260630729965883348688161607215267537116165684233966002802579535073286118534058659257684833262838486216825021004048215059702794425530709398933652317761757512434633376169257093817147459803127688256543541106475939018281287556537529829613289893906646441895753754101110245457277688291682634788096170730728845083723995079462947439106927470981549025441158064119808878624756502482534232628423913773594454726901101027799080513100171181467397174275911393374701180190919683076068219216159742136948660529718156494434638173099385619722371154595164093800314939436678448886729027376531422896131258728694620295582433935994962790772553257569359501630066539053940763978106979302478251195712297382155607916009923026657349500213100959068556792859348470436238541202185592169587728846495822876589170130154901766591511962817317454984200392079984534174767084903846410166984151875574738444389752264233951637157485243648137938375083164366717584540505231451410672587254942354107030765296688332555590827175066077891019729762854637744853584788338293388812548188787326608524,969409940861398194896356387253079453248968697017625534966575430364077487647672165357334668267750296488599007839932564120882313698851977578110696173652070446829723373701959014860983510500328498634764406949476504493573795680284571342022220359676841517056226636989041026755166819265475879086737071071542030392481198125482002889361099323639741858027976454610640511310674954654296386161487353248128337140123316589873170720734688980160749690315446499382340243089238105352714061536694486526004342567990818550116034035760074482931179112655121198350568161882311598901332527169065464924227013168483528761126628821016823527291212338287959080201802762083551043370811364943610057711082569736389264911188229532340729430215754461658591796669780660239134896670619930777618356824461016504836836749081228855728224176336613222898688004857386666822596440147296207780154539700828613908323809371817100033183008992488714249165078835262440760889761782915145007292051694126206595360456263834506804090693722035386869589633219485224909019685315727071591850075942755302795073884379715950925078252887126134741431727840902715150731269647610491357531989172260514571530359576375624591200367824156646263314977464587445249408505253122065645904501748718850527495816983699466851322213442603733472553162343271394931739625496202620131411193026270601990191351070641764771757843010777740883799247623227420,[⟨-11,-1,0,21⟩,⟨-11,-1,1,20⟩,⟨-11,-1,2,15⟩,⟨-11,-1,3,19⟩,⟨-11,-1,4,16⟩,⟨-11,-1,5,18⟩,⟨-11,-1,6,16⟩,⟨-11,-1,7,18⟩,⟨-11,-1,8,17⟩,⟨-10,-1,0,20⟩,⟨-10,-1,1,19⟩,⟨-10,-1,2,14⟩,⟨-10,-1,3,18⟩,⟨-10,-1,4,15⟩,⟨-10,-1,5,17⟩,⟨-10,-1,6,15⟩,⟨-10,-1,7,17⟩,⟨-10,-1,8,16⟩,⟨-9,-1,0,19⟩,⟨-9,-1,1,18⟩,⟨-9,-1,2,13⟩,⟨-9,-1,3,17⟩,⟨-9,-1,4,14⟩,⟨-9,-1,5,16⟩,⟨-9,-1,6,14⟩,⟨-9,-1,7,16⟩,⟨-9,-1,8,15⟩,⟨-8,-1,0,18⟩,⟨-8,-1,1,17⟩,⟨-8,-1,2,12⟩,⟨-8,-1,3,16⟩,⟨-8,-1,4,13⟩,⟨-8,-1,5,15⟩,⟨-8,-1,6,13⟩,⟨-8,-1,7,15⟩,⟨-8,-1,8,14⟩,⟨-7,-1,0,17⟩,⟨-7,-1,1,16⟩,⟨-7,-1,2,11⟩,⟨-7,-1,3,15⟩,⟨-7,-1,4,12⟩,⟨-7,-1,5,14⟩,⟨-7,-1,6,12⟩,⟨-7,-1,7,14⟩,⟨-7,-1,8,13⟩,⟨-6,-1,0,16⟩,⟨-6,-1,1,15⟩,⟨-6,-1,2,10⟩,⟨-6,-1,3,14⟩,⟨-6,-1,4,11⟩,⟨-6,-1,5,13⟩,⟨-6,-1,6,11⟩,⟨-6,-1,7,13⟩,⟨-6,-1,8,12⟩,⟨-5,-1,0,15⟩,⟨-5,-1,1,14⟩,⟨-5,-1,2,9⟩,⟨-5,-1,3,13⟩,⟨-5,-1,4,10⟩,⟨-5,-1,5,12⟩,⟨-5,-1,6,10⟩,⟨-5,-1,7,12⟩,⟨-5,-1,8,11⟩,⟨-4,-1,0,14⟩,⟨-4,-1,1,13⟩,⟨-4,-1,2,8⟩,⟨-4,-1,3,12⟩,⟨-4,-1,4,9⟩,⟨-4,-1,5,11⟩,⟨-4,-1,6,9⟩,⟨-4,-1,7,11⟩,⟨-4,-1,8,10⟩,⟨-3,-1,0,13⟩,⟨-3,-1,1,12⟩,⟨-3,-1,2,7⟩,⟨-3,-1,3,11⟩,⟨-3,-1,4,8⟩,⟨-3,-1,5,10⟩,⟨-3,-1,6,8⟩,⟨-3,-1,7,10⟩,⟨-3,-1,8,9⟩]⟩]

def cfg : GalCert.Cfg 9 := ⟨adj, (0, 0, 7), 9, regsData, 0, 7⟩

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

theorem hV : cfg.vbound 22 = true := by decide +kernel

theorem hball : ∀ n, ball n = GalCert.ball cfg.adj cfg.x0 n
  | 0 => rfl
  | n + 1 => by rw [ball, GalCert.ball, hball n]; rfl

theorem ha (n : ℕ) (hn : 1 ≤ n) : a n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a, hball, hball]
  exact GalCert.Cfg.card_step hc k

theorem hrec : ∀ k, (([(1, 11), (-1, 10), (-1, 2), (1, 1)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide) (by decide +kernel)

theorem hgfw : ∀ n < 22 + 2 * cfg.L, ((GalCert.csOf [1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1] 11).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 := by
  decide +kernel

theorem hsmall : ∀ n < 11, GalCert.conv a [1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1] n = ([1, 4, 6, 5, 4, 4, 4, 5, 6, 4, 1] : List ℤ).getD n 0 := by
  have e : a = fun n => if n = 0 then 1 else (cfg.A n : ℤ) := by
    funext n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rfl
    · rw [if_neg (by omega)]; exact ha n h
  rw [e]
  decide +kernel

end P314088

open PowerSeries OMA.S_oeis_a314088 in
theorem OMA.solution : type_of% @OMA.S_oeis_a314088.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 11 := ⟨n - 11, by omega⟩
    have h := P314088.hrec k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    rw [show k + 11 - 1 = k + 10 by omega,
      show k + 11 - 9 = k + 2 by omega,
      show k + 11 - 10 = k + 1 by omega,
      P314088.ha (k + 11) (by omega),
      P314088.ha (k + 10) (by omega),
      P314088.ha (k + 2) (by omega),
      P314088.ha (k + 1) (by omega)]
    linarith
  · have hD : (X^10 - X^9 - X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : ((X + 1)^2*(X^8 + 2*X^7 + X^6 + X^5 + X^4 + X^3 + X^2 + 2*X + 1) : PowerSeries ℤ) = GalCert.polyOf [1, 4, 6, 5, 4, 4, 4, 5, 6, 4, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from P314088.hc P314088.hV a P314088.ha _ _ 11 (by decide) (by decide) P314088.hgfw P314088.hsmall
