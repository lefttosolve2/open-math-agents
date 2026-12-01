import OMAStatements.S_oeis_a310458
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


namespace P310458
open OMA.S_oeis_a310458

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 8) := [
⟨0,0,0,0,0,[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)],0,0,0,0,0,0,0,0,98293701034026556265485936719169197066080289231257651858831159811478330546137875290052177399401099498617668169588709996221445380109614771026379080915910682635,2657157426898381712855713092993024,[⟨0,0,0,0⟩,⟨0,0,1,3⟩,⟨0,0,2,1⟩,⟨0,0,3,2⟩,⟨0,0,4,7⟩,⟨0,0,5,4⟩,⟨0,0,6,5⟩,⟨0,0,7,6⟩]⟩,
⟨0,0,0,0,0,[(1,-2,0),(-1,2,0),(-2,-1,1),(2,1,-5)],0,0,0,0,0,0,0,0,212047456092465645482039438813331295340565032443585601674943660678037180135802994183942053690674281978906810764578276137199604423553424318099980702920554606875,775251922880608932586479025672257,[⟨-2,-1,0,8⟩,⟨-2,-1,1,5⟩,⟨-2,-1,2,7⟩,⟨-2,-1,3,6⟩,⟨-2,-1,4,3⟩,⟨-2,-1,5,4⟩,⟨-2,-1,6,4⟩,⟨-2,-1,7,3⟩]⟩,
⟨1,-2,-1,0,0,[(1,-2,0),(-1,2,0),(-2,-1,10)],-2,-1,10,5,0,0,0,0,186330745139080665627499064037084012538015919301196481416060828368319827029779919866025139100105865138297972917017341968725853260197717673587368086147980827845179981908366612980150196984665315839985032389082152154837557137955587121265739696949686920059806706070328571552741226945905769604893668253486133040017694054683,4025149834356586045469369041899158863808773144367628506559545380930,[⟨-4,-2,0,16⟩,⟨-4,-2,1,13⟩,⟨-4,-2,2,15⟩,⟨-4,-2,3,14⟩,⟨-4,-2,4,11⟩,⟨-4,-2,5,12⟩,⟨-4,-2,6,12⟩,⟨-4,-2,7,11⟩]⟩,
⟨0,0,0,0,0,[(1,2,0),(-1,-2,0),(2,-1,1),(-2,1,-5)],0,0,0,0,0,0,0,0,103444814470782772893832437036060066887609451872517971345588464942466859868807342981731350515436484287517220985933261153516200429571343768045091552589463189519,3321129741777263286945086211608643,[⟨2,-1,0,8⟩,⟨2,-1,1,6⟩,⟨2,-1,2,7⟩,⟨2,-1,3,7⟩,⟨2,-1,4,3⟩,⟨2,-1,5,5⟩,⟨2,-1,6,4⟩,⟨2,-1,7,4⟩]⟩,
⟨1,2,-1,0,0,[(1,2,0),(-1,-2,0),(2,-1,10)],2,-1,10,5,0,0,0,0,90902244636551444110041783314613735130661531583296220982928646100772828203010617714473775337868706470318453085402622831813701712192192628122952182035226794863772246429180215461669830446416789730210578277468750395191477337577513704263726564009245887138313939942076275053030385916818676791753571410194983555562685364239,17244294764198112480945462435255146519489389894716598634134220378180,[⟨4,-2,0,16⟩,⟨4,-2,1,14⟩,⟨4,-2,2,15⟩,⟨4,-2,3,15⟩,⟨4,-2,4,11⟩,⟨4,-2,5,13⟩,⟨4,-2,6,12⟩,⟨4,-2,7,12⟩]⟩,
⟨0,0,0,0,0,[(0,1,0),(0,-1,0),(1,0,1),(-1,0,-1)],0,0,0,0,0,0,0,0,98722960487326942918846492563457592231014686778205076052031262311041707177830815945316446642519502711457542717045603197188492692669828561604440104973489174528,2658741779946689330629455303415808,[⟨1,0,0,1⟩,⟨1,0,1,4⟩,⟨1,0,2,2⟩,⟨1,0,3,3⟩,⟨1,0,4,7⟩,⟨1,0,5,5⟩,⟨1,0,6,5⟩,⟨1,0,7,6⟩]⟩,
⟨1,8,0,0,0,[(0,1,0),(0,-1,0),(1,0,2)],1,0,2,8,0,0,0,0,14191011378151096899600307457772524443908301647899170093137013921354803977157792923920987397038575395477378384151953176638853553795658428332945816674160455241420215919524534013320642936269010813783584900871785472056867700253800844499821494829756854801365770881760812354533161364583884692834027674882587836062496890168021591944740925677519220060467247982263922116937003998879842548890721270944290722422209521039256912316749025626891982998518432774325001830295205425960771329084773323294932027902350305650098405977081558430500576291773101949438208743386962561415758474984476422255188256265086201858689931193403879850208608702474666774945075060852640245820594867606700018660689626940761004882285524850813785145056118618498183033690070989541911400642412537088643539926928559919997879711641630805148587628700939439764336062915682656015722026393761529843741365353574532488904221811829744974232536251283546048476353117218479560134645333637534862821776437012029318868720841069405776797698207201361348326197207834489064774167825746133373435441852745912025202589845967218124046708401720832950342746857048061897822241200802572944120982569780008489677650079112570584950366117267662574818205309811429719879098284665661929491753082987686894820295879371099746744083329872429660364499328900495568372271603075775595365199860265998485261110726272931974176651672299405777030757148887110912519362494079543755849247980440905515834448627578113580721970653458233313127316376123567579685071131654648072528568983174284992190681697237900392927280796465771525539967060782283723402872713088968124506104424392312877512264236178865495173694145425179035530232321947408657440920379869081895569565053612843235397900365717118246536949625560151906612665673319101420605081712461162179873628914999684616486537656091372920562858855557204487448115337927565533488018497593249415126980540291926593942159375967309258241509093366387233297244623566063515383471698869485529875315589243331488360916138533212555936170318020639052853867274665983877557525757875813437900710589161812461027264812245999478576654872642161024673789692654645712927138834913802283879658182017124972837466410661052548237277760995276441062150178156574095703784923903273603012035600020079350934143169603713049520787681899075368549869249397596385308306420909943999298391723955235703331297924018398648887344655570105705268007183080199966394508896457094955333038962898434870100332934219480749019999104578339937222538417321769489800667474518727924371428753891591075049523354744097617097723669835848174786725434998331551749,204530056034189552885265771994636493608123797301457046054985029499902447721738438678875558272896147913394476803571328669738703362742067201291350722217144757765820280488933998525156196904435536365317258267603218399552125467211511603000935585508507563078194364341383829309848375962317900270453879358821173657668273879595253668634147788546558803225867849157784782152517418865772672159876407902844148472736826054387849984314431060416419831248330248998110333091489840175510997818821133596011137357030987043098670100619023534642659786479701694469,[⟨2,0,0,2⟩,⟨2,0,1,5⟩,⟨2,0,2,3⟩,⟨2,0,3,4⟩,⟨2,0,4,7⟩,⟨2,0,5,6⟩,⟨2,0,6,6⟩,⟨2,0,7,7⟩,⟨3,0,0,3⟩,⟨3,0,1,6⟩,⟨3,0,2,4⟩,⟨3,0,3,5⟩,⟨3,0,4,8⟩,⟨3,0,5,7⟩,⟨3,0,6,7⟩,⟨3,0,7,8⟩,⟨4,0,0,4⟩,⟨4,0,1,7⟩,⟨4,0,2,5⟩,⟨4,0,3,6⟩,⟨4,0,4,9⟩,⟨4,0,5,8⟩,⟨4,0,6,8⟩,⟨4,0,7,9⟩,⟨5,0,0,5⟩,⟨5,0,1,8⟩,⟨5,0,2,6⟩,⟨5,0,3,7⟩,⟨5,0,4,10⟩,⟨5,0,5,9⟩,⟨5,0,6,9⟩,⟨5,0,7,10⟩,⟨6,0,0,6⟩,⟨6,0,1,9⟩,⟨6,0,2,7⟩,⟨6,0,3,8⟩,⟨6,0,4,11⟩,⟨6,0,5,10⟩,⟨6,0,6,10⟩,⟨6,0,7,11⟩,⟨7,0,0,7⟩,⟨7,0,1,10⟩,⟨7,0,2,8⟩,⟨7,0,3,9⟩,⟨7,0,4,12⟩,⟨7,0,5,11⟩,⟨7,0,6,11⟩,⟨7,0,7,12⟩,⟨8,0,0,8⟩,⟨8,0,1,11⟩,⟨8,0,2,9⟩,⟨8,0,3,10⟩,⟨8,0,4,13⟩,⟨8,0,5,12⟩,⟨8,0,6,12⟩,⟨8,0,7,13⟩,⟨9,0,0,9⟩,⟨9,0,1,12⟩,⟨9,0,2,10⟩,⟨9,0,3,11⟩,⟨9,0,4,14⟩,⟨9,0,5,13⟩,⟨9,0,6,13⟩,⟨9,0,7,14⟩]⟩,
⟨0,0,0,0,0,[(-1,2,0),(1,-2,0),(2,1,1),(-2,-1,-5)],0,0,0,0,0,0,0,0,104303333377083712353107144471624883966483601987584932479601482564811097314797993460115867428963007402413401750094122529885033184291322157425626510467554095126,2659376028227990300492411572967558,[⟨2,1,0,8⟩,⟨2,1,1,11⟩,⟨2,1,2,9⟩,⟨2,1,3,10⟩,⟨2,1,4,15⟩,⟨2,1,5,12⟩,⟨2,1,6,13⟩,⟨2,1,7,14⟩]⟩,
⟨1,2,1,0,0,[(-1,2,0),(1,-2,0),(2,1,10)],2,1,10,5,0,0,0,0,91656620134595153371069878959719982762003358457589102837189266461403673420483065292652280206974084141942505545222827114865478051581557186027203289840036079704871757648412571996870454477733732086974214258503146099445943382907441344416446572301892623996335067396439532022642536600473470368820259768350422752061789614102,13809917135379378762829163236633075197334649984964558943124237638035,[⟨4,2,0,16⟩,⟨4,2,1,19⟩,⟨4,2,2,17⟩,⟨4,2,3,18⟩,⟨4,2,4,23⟩,⟨4,2,5,20⟩,⟨4,2,6,21⟩,⟨4,2,7,22⟩]⟩,
⟨0,0,0,0,0,[(-1,-2,0),(1,2,0),(-2,1,1),(2,-1,-5)],0,0,0,0,0,0,0,0,215910791170320148995183932101651155367188481281007441584863341555943502393396405436997340471736899714148001291666336933971871192223438953265762911632666943769,2660014863319080744383547182831756,[⟨-2,1,0,8⟩,⟨-2,1,1,11⟩,⟨-2,1,2,9⟩,⟨-2,1,3,10⟩,⟨-2,1,4,15⟩,⟨-2,1,5,12⟩,⟨-2,1,6,13⟩,⟨-2,1,7,14⟩]⟩,
⟨1,-2,1,0,0,[(-1,-2,0),(1,2,0),(-2,1,10)],-2,1,10,5,0,0,0,0,189725434880277357302074375967946568551738283571980816946928776492743249675379702790066299725846662739676006826486835436065698347613336401987875723479541196427176873152322750904557270500684531168137162757241503780007538455712670511579582873811593298187411132208465498943448112171983137374363168480053050681082019105049,13813208346949038991074554798984156134409557367327682212700742899865,[⟨-4,2,0,16⟩,⟨-4,2,1,19⟩,⟨-4,2,2,17⟩,⟨-4,2,3,18⟩,⟨-4,2,4,23⟩,⟨-4,2,5,20⟩,⟨-4,2,6,21⟩,⟨-4,2,7,22⟩]⟩,
⟨0,0,0,0,0,[(0,-1,0),(0,1,0),(-1,0,1),(1,0,-1)],0,0,0,0,0,0,0,0,96147403769323627512384662078987126358760670830342772199812390743591356160616225399621687600404333190060521113798218118789511427539963630169023162676369190924,2660564237899481641243325488611328,[⟨-1,0,0,1⟩,⟨-1,0,1,3⟩,⟨-1,0,2,2⟩,⟨-1,0,3,2⟩,⟨-1,0,4,7⟩,⟨-1,0,5,4⟩,⟨-1,0,6,5⟩,⟨-1,0,7,6⟩]⟩,
⟨1,-8,0,0,0,[(0,-1,0),(0,1,0),(-1,0,2)],-1,0,2,8,0,0,0,0,109332490817199881536531237392798353016879131962839143881900770119220638541273539233651135076296730937102347853933183029163439580809467001530362211981186683817129090323671338594995736115122920188335809124267954899486094250762847518643113256353690106789607833944903511872824013048762170867241525372702720339494729175408275327428905402405873423635676405452524556917912949255558768895839676113431646936374316293326974907195603215147504411198202940578766002875830559031809115736010472716316194139359127289586394522807229257617972564228234444227236028419173193482802304839179100627416551241899755785016180863350990268601057131769920632725931709793150115920533048341463865413132154929799570735625981637311478019253946529356984854808717488923375085690779967828972649626390239292152626389756274392191210735420965757614945061118634749404864349532846618534902775417911715924470477685395634554751080108430503278370323244208832528680769902363574702306507490384419921897482766653457781944803058728065608454905588010508711650297099491132489669400739587502694986737063831432510910942367668693456083856483872631923081282782446411712508805750810334000531852617451265914678145084253436427067435033284019559186755269881493381662138462916281483790816952332648968307650380120302098694363147474277615107713364928837780388637946666381414687995491955207014424511334210802284947695761854382133146034282116816968782341201388925677686609730053012121519686365808237273426790056345486549349729870763734010654715549389822633057154986565686134432698541144913285407881258524952348031008653397402767411635052972200138269302727544375529531345819696454849439472312195059129865080665750420792962001550106965235177840297382379567052143730178199413765007635167870095944790592410232351416133681577254247592022853029423133805301895381564200872804331762002989996721012436227167694757126149228395807359589192925209639500674469067026539978095793617828574613676717901218805264861471551903540635251422805348321429367908169548976196625359601565551081605482192955441169078448371240217431856317392229771378995161225493922949384832570948052038684605515014939380082467545595147537284220398107367803940311743017900393059956088686906400128034448662516499299061849375056726097876047042119469112514496254072359753830662564486469899338803226029228279377765703659413650040323978985901774324053640211160467537973219406108116449091039377591691368646187880529402275972279099220945279246744514845729897871543973208010802497490088002879976248232240322955975658055023392550361506361864720869849861489975564,99420073960388303609842304199549599528255944309369895322319791762051060839639601387350736862714146772040029679599099721983296411716075206834033600469500367031690885729140426384304735179663272887912277903850776625606369960925623422153649952610232787037353895214084071642705377130836259723251534976222587602037638585751667692235781092075924098696909529569785728309746818215719695950833954906125887060997418980229588137668410090778860485689555582452609863503787325503088482985073661907906461497655897100670924814193597494937741299813085020171,[⟨-2,0,0,2⟩,⟨-2,0,1,4⟩,⟨-2,0,2,3⟩,⟨-2,0,3,3⟩,⟨-2,0,4,7⟩,⟨-2,0,5,5⟩,⟨-2,0,6,6⟩,⟨-2,0,7,6⟩,⟨-3,0,0,3⟩,⟨-3,0,1,5⟩,⟨-3,0,2,4⟩,⟨-3,0,3,4⟩,⟨-3,0,4,8⟩,⟨-3,0,5,6⟩,⟨-3,0,6,7⟩,⟨-3,0,7,7⟩,⟨-4,0,0,4⟩,⟨-4,0,1,6⟩,⟨-4,0,2,5⟩,⟨-4,0,3,5⟩,⟨-4,0,4,9⟩,⟨-4,0,5,7⟩,⟨-4,0,6,8⟩,⟨-4,0,7,8⟩,⟨-5,0,0,5⟩,⟨-5,0,1,7⟩,⟨-5,0,2,6⟩,⟨-5,0,3,6⟩,⟨-5,0,4,10⟩,⟨-5,0,5,8⟩,⟨-5,0,6,9⟩,⟨-5,0,7,9⟩,⟨-6,0,0,6⟩,⟨-6,0,1,8⟩,⟨-6,0,2,7⟩,⟨-6,0,3,7⟩,⟨-6,0,4,11⟩,⟨-6,0,5,9⟩,⟨-6,0,6,10⟩,⟨-6,0,7,10⟩,⟨-7,0,0,7⟩,⟨-7,0,1,9⟩,⟨-7,0,2,8⟩,⟨-7,0,3,8⟩,⟨-7,0,4,12⟩,⟨-7,0,5,10⟩,⟨-7,0,6,11⟩,⟨-7,0,7,11⟩,⟨-8,0,0,8⟩,⟨-8,0,1,10⟩,⟨-8,0,2,9⟩,⟨-8,0,3,9⟩,⟨-8,0,4,13⟩,⟨-8,0,5,11⟩,⟨-8,0,6,12⟩,⟨-8,0,7,12⟩,⟨-9,0,0,9⟩,⟨-9,0,1,11⟩,⟨-9,0,2,10⟩,⟨-9,0,3,10⟩,⟨-9,0,4,14⟩,⟨-9,0,5,12⟩,⟨-9,0,6,13⟩,⟨-9,0,7,13⟩]⟩,
⟨0,0,0,0,0,[(-1,-2,1),(1,-2,1),(1,2,-2),(-1,2,-2)],0,0,0,0,0,0,0,0,102586295565181449671109965061670400976776334393564729625310479971451745453476908565667470325012268109359935604329014926034918328993309409923329458830820278542,1342926917462182539333859776614477,[⟨0,-1,0,8⟩,⟨0,-1,1,5⟩,⟨0,-1,2,7⟩,⟨0,-1,3,6⟩,⟨0,-1,4,1⟩,⟨0,-1,5,4⟩,⟨0,-1,6,3⟩,⟨0,-1,7,2⟩]⟩,
⟨1,-2,-1,0,0,[(-1,-2,3),(1,-2,1),(-1,2,-2)],-1,-2,3,4,0,0,0,0,69312099209535403893741354255094489877256963322161648147370893011544947053289952093475645424362511297552954242572986131307684900220698794128474894566580868221056726659035536881561131414142029839352315059480518791290929838794311383160411673951251258264201819553791972260715494199511612109769442475959621108728837783753524369622354900306050078707941542154862319106831372812824610407991407457604946673455542979667402027545340733061105839381065567266018821397498471563594060784304841933311875933682393840427954720140491795779636162620890880043420331578351028524636188647729026636118501571153256293488585846156093279343239871561789086396686,97160273963609612741806976787632726854310621096639899105801951061572920128568713079600934087920697384446902640878140758418185881096270,[⟨-2,-2,0,16⟩,⟨-2,-2,1,13⟩,⟨-2,-2,2,15⟩,⟨-2,-2,3,14⟩,⟨-2,-2,4,9⟩,⟨-2,-2,5,12⟩,⟨-2,-2,6,11⟩,⟨-2,-2,7,10⟩,⟨-1,-1,0,8⟩,⟨-1,-1,1,5⟩,⟨-1,-1,2,7⟩,⟨-1,-1,3,6⟩,⟨-1,-1,4,2⟩,⟨-1,-1,5,4⟩,⟨-1,-1,6,3⟩,⟨-1,-1,7,2⟩]⟩,
⟨1,2,-1,0,0,[(1,-2,3),(-1,-2,1),(1,2,-2)],1,-2,3,4,0,0,0,0,69603469255396011351631237717247929125532281596011864652811518561944369797726129288441305535073668390313401744294107725934860568408071125211783145223148284475869702816787772598920483815394475599412070092174262381048017961641500328413308922716781938308713283893763468572883681985208605090373195840090473408940928450741528540147391038792768093808652494369529031408018382491172606551600088531532974441267316741743317450586430292242395802149107805352356675882456437811910323875059354820344994051780193186316568333342262205726340349264922230484381311912133908753812084781074837148036752764891948991974727455390503415356541782177553442174989,199422576966881037629219406429116489313539679691893384591092046741491631665897680437893703112560529992566938143756889491718868835749967,[⟨1,-1,0,8⟩,⟨1,-1,1,5⟩,⟨1,-1,2,7⟩,⟨1,-1,3,6⟩,⟨1,-1,4,2⟩,⟨1,-1,5,4⟩,⟨1,-1,6,3⟩,⟨1,-1,7,3⟩,⟨2,-2,0,16⟩,⟨2,-2,1,13⟩,⟨2,-2,2,15⟩,⟨2,-2,3,14⟩,⟨2,-2,4,9⟩,⟨2,-2,5,12⟩,⟨2,-2,6,11⟩,⟨2,-2,7,10⟩]⟩,
⟨2,-2,-1,2,-1,[(-1,-2,3),(1,-2,3)],-1,-2,3,4,1,-2,3,4,30603195440103724119475086722785210753052670975554949489566673425540255962817975231788265234509520814493215339970470174432524486090271999979376391187389153756407154024805068640125961544018444208735383578443518861018101680028539660864121241404484989383884227945363985706124451564263171311162675581459549302238218758470501545440117793237471178319650090559670837910364899978726201359154230069292625826036920711345431267851078021148739189316750178824564129453461678970398858951178977678036243428009716713014462095619730745142609263171970831452113398011112959495855294617553048659197277961964599479330504914863832971458024945397962039494872931679409352075075650921259861153080807207406905980390683424891323779372126940887602976751011978976594295023772217311573477875389676378750469185571186445744957063597794112624104100099158266024929118447017286508487847013040571965462817388175215928961116052997319551414928697638523409598894622627558700749150340335380678122127761628886169268586179203519782954254520994010825472886603922722148007180313002325381139656613829609925518338190906958437586862921005122257926532207238745024013833776142396902749659273661832416345763328813357209475105371994442120310299136764132270217020697004748948971901081370531067215491307079116363836984927384854256305828627926519174314484695255488020959131386964703901878451176519311491457253921216791755598999914557165700459073993545237471072623701278497596657982721630578934556366297520932549866491824941797960253694994849327859228695557975737683366394760698158501020042605107648414434903223018653045051680227572028456143205813913903685495019930449851984030691784233808674196319684903094898799156633341847194298059430969580240284636057175837717541773414681248901696105235609664885734692318272301757709185304259451492436788270375351655512872368704870441773326308272605013733575474955343408894457628959280753877994496259248176737438006327272680328108974038671113009632614527510481337175701070026662505477439382597997225436850231276884795578892445004130926369106523702169673293247021574832623224435174932129605328426845572510691943224703420832515339948888321404259227892376814671680873886828455998652691020923385347601632987034805157699253432512159805565472763441542182058390396120355883197797330476757845612671662361704840584059038924558992144647483572879835470582192377513154509414029005468416609191463979935279022996721539481650284868519737303265689051549814419561566754919587187756423649043060396617570901080891760415799665388272468212494475264222237511900545550787343005282318,85314552831122792913103866524355242442031771386836608626533917698407938720522409258849549934137458348519671063882971616609065981823146764886309368508263336833342376945310602687422644025651532741393967389142830674619664421639064518525214733013913672630037885416965042851867176126690975647910522023875563701361800368607148138337897620607890513903874289682427047120627970743072439713372430556655950715798443286409779123253095912673485953768578983326685078257977087345716078211946596132471841471614122515069058551001152144298614082736028389456,[⟨-1,-2,0,16⟩,⟨-1,-2,1,13⟩,⟨-1,-2,2,15⟩,⟨-1,-2,3,14⟩,⟨-1,-2,4,9⟩,⟨-1,-2,5,12⟩,⟨-1,-2,6,11⟩,⟨-1,-2,7,10⟩,⟨0,-3,0,24⟩,⟨0,-3,1,21⟩,⟨0,-3,2,23⟩,⟨0,-3,3,22⟩,⟨0,-3,4,17⟩,⟨0,-3,5,20⟩,⟨0,-3,6,19⟩,⟨0,-3,7,18⟩,⟨0,-2,0,16⟩,⟨0,-2,1,13⟩,⟨0,-2,2,15⟩,⟨0,-2,3,14⟩,⟨0,-2,4,9⟩,⟨0,-2,5,12⟩,⟨0,-2,6,11⟩,⟨0,-2,7,10⟩,⟨1,-2,0,16⟩,⟨1,-2,1,13⟩,⟨1,-2,2,15⟩,⟨1,-2,3,14⟩,⟨1,-2,4,9⟩,⟨1,-2,5,12⟩,⟨1,-2,6,11⟩,⟨1,-2,7,10⟩]⟩,
⟨1,2,-1,0,0,[(0,-8,3),(1,2,1),(-1,-2,-2)],0,-8,3,8,0,0,0,0,70477152997788769421700034980827408415774038282061061851891348516904968041452523071771548009456313856126036736193352934451243292824266880876677045307930600384657030642780982818630069458727982191871392951783226011969501354219253865461006014899876028338165911909541995523144417401834048653527418383668796376194944619988413739376805095639123638947017198624760835331889865572626408229264371771474690094115612453452572639138263504764185415813885619766379121256435632903120621199702455668733704352263915064160976374039377244961405936945963328448453233356223811393604005723856696670173817841691680505578680213918906244849484887408551957372931,464993998001319041095489724575202259572582688447958274289010749822893520032794556171838667340278084784060841650957421439525541594077187,[⟨3,-1,0,9⟩,⟨3,-1,1,7⟩,⟨3,-1,2,8⟩,⟨3,-1,3,8⟩,⟨3,-1,4,4⟩,⟨3,-1,5,6⟩,⟨3,-1,6,5⟩,⟨3,-1,7,5⟩,⟨4,-1,0,10⟩,⟨4,-1,1,8⟩,⟨4,-1,2,9⟩,⟨4,-1,3,9⟩,⟨4,-1,4,5⟩,⟨4,-1,5,7⟩,⟨4,-1,6,6⟩,⟨4,-1,7,6⟩]⟩,
⟨2,2,-1,8,0,[(0,-8,3),(1,2,3)],0,-8,3,8,1,2,3,8,1885837476045253925480979929951983302128848675117752924993142355118234177564720347944946912069882031285356874828030644823384929652303726873995692035642941097720782793406241644994712588664468025654411778954611774357337027820481341017249604149014871586393069727683329044878500043047871123009409772529740363955771497492329264877274135410495194356833697376974254835404626518418992133159724822732759433106022685864273896957730636847687141604063420469149561731986187144966730352070383436137051393160077579662491178557934830130989357683549285043240370097730526090350736241676045901686458321798303636190817944248768220028859361170897186175114223534837180981684203006683813141748938122079956872819255551692237556810599701644550516566828875259860800276187233332038741915590951261388214208273038967840825801038617798197119500142570961859972375589624709863669326820516227185613172650948850594522670107620095002289050413217893228983823515365373732587956391525926620524002026969883871732802193724726357440764429954149313146583449220141562127713149561432739378294616475191987729461655392218196473089080510833982735010009383790969115423031467066539090574690817458536665753782508700230846463168958819029393277031546446512341756504516940363405631003701845315120844719422032216359725375707758709271095356231184102880452691001521612924949184377451411818785006834752100947557815506268212509426052153646058602362919938410710415643234603406488970806143000367346667058935522779998134469259657559182562693437519482982412995250620479539734682275992268453314588564266143362375444640764654506970843779056770757412281936780919496202073955214487126058533350513891603294757831208720435849474242724017020378871705431561744203359140447272544225845023638720834477421651830282952408515124413583415518650163830461764362175970451032821651206566055406164872661855174052474339400686679676410798699062496995334297419803527161829888248284952605040576540195038813992744591731956259047221922779458512337661466177739807621285518977134414997677582016400151741991314509597230498353955374384587771006772462088581875211212646483787846933580993590300060818565217160141528146120208236083857663987074707885159449904209468568511386234950593525553475602341929233166306709475313500526550579215380765269158811871211603803344431074863034630836869785216460006209071439789969590211674774725735212297129010451687812766173951435263370112261273410377920887144996386086333132363212998371552150595714678345841696582737181737119279782878808091893815907600800841613192560022253354703839609920268849356442993908592895632928326580388908258910226404778672239121211914279697605261375594836965995150876379994544991723716694049297713898858784469466998603761296064226494950159418145091845961925358624558754293398905157944884525394346627769679744399046142416668652030366742777542456208563688259272331180694407281718720202049046427165577805508595450276928345899354711545741211921652545263271564702828800720016758674405549564617747171973134628744016403449282081955404948336758257707089745181013958879567302728130839968385452344108760704903407815969529826116483427386541054232481492570240527242704318549254332531531351643792933970424189892736191619078001964766325302486047748585745406050844849984506003278586890893955313940345943887478197360561006221534836211051965147971027750797742073608476494681012891096792571166526854708751772236791133555211463043664361475451484570466171649304243518698303562849842394794078367976889079729002951054134334849271614270307198157887444494047434334433698430063339025815936461092801518885009760197702084211336733400323791859929526430990306051887122461314516192499677354660267644192553930981583856120524417029326067367060707574209901241464019974645856261899523743509759950721120902228592339744153072288025989580528814371727302323455502351563305083210216541425544687320126399700224194679566442675414645309001065768844199959359302817447816373087956791682583852143245281283288891247831671269693049173697167254019231070333030739169316479347120904541487392215325235841988112901062722347011124259134060379591320102003477933465706342188024553216645111423450786442771296884971520620727968532879059095577430296201969142464047812456051872617872820991606764267428487790497118315800477517574720533328118406437796897836186008645561664241236392250289924563435661476904959093119966037417814461092290705518771174455794512204187897590568952333285080278018051430749141486348969430640268618094031738070451932379436599181959445135005224881893602574423281020855207795435737659810957500350618061913423875018621493311725148658186579570672366830180266013865668340891264086002369644523977656913197936827183821691645503393887434813478025043984927504905356880931222383184305589999853114568310937749762970126284868831633991993308850624317245172062464359233496617984609621529232509691199304792572613463921751796711664278937547158021665526631676450233035801453447052184752229692161588609746741347986143207134996906315906646192510207389234157392244154379272885258768979089432599079678266021133800591990305108676854260707572765929003889318342899591816948855900433,57140393668972879567678308315032333190554664005787392219493378674019080726588133698292524547337734069350041386887628607341541677330962058677225604370229186886915626151642230221834520275642683308424446144532629449408284819567041127514959876544876577427428700612939204541419024240120101957571623889066314204946620075682392287811733348901276296357698066662669019573747856393388605627770768699767352853320294809783745708908922964748209512173519391458968123471403978651010562547242559486015785206254828295717363856390081061876988475567550915859964873808582484508281192219750758619958200745630136224625363960614296908195036692764742165547832034797580995002581758595147759503838379893346059368828534881331602645257216106936567882653890670941717237142820859237943684877635417807243539059961274766493581905183256114946906696619542940361847091535059160465067143944848968682913327388331372235471250231597917944319865733733111401011616832534935331520430924117384477068473358527865846725533986772748570047758324270425386275431067690262824524370316352114274172518955242947401533629157637118225,[⟨5,-1,0,11⟩,⟨5,-1,1,9⟩,⟨5,-1,2,10⟩,⟨5,-1,3,10⟩,⟨5,-1,4,6⟩,⟨5,-1,5,8⟩,⟨5,-1,6,7⟩,⟨5,-1,7,7⟩,⟨6,-1,0,12⟩,⟨6,-1,1,10⟩,⟨6,-1,2,11⟩,⟨6,-1,3,11⟩,⟨6,-1,4,7⟩,⟨6,-1,5,9⟩,⟨6,-1,6,8⟩,⟨6,-1,7,8⟩,⟨7,-1,0,13⟩,⟨7,-1,1,11⟩,⟨7,-1,2,12⟩,⟨7,-1,3,12⟩,⟨7,-1,4,8⟩,⟨7,-1,5,10⟩,⟨7,-1,6,9⟩,⟨7,-1,7,9⟩,⟨8,-1,0,14⟩,⟨8,-1,1,12⟩,⟨8,-1,2,13⟩,⟨8,-1,3,13⟩,⟨8,-1,4,9⟩,⟨8,-1,5,11⟩,⟨8,-1,6,10⟩,⟨8,-1,7,10⟩,⟨9,-1,0,15⟩,⟨9,-1,1,13⟩,⟨9,-1,2,14⟩,⟨9,-1,3,14⟩,⟨9,-1,4,10⟩,⟨9,-1,5,12⟩,⟨9,-1,6,11⟩,⟨9,-1,7,11⟩,⟨10,-1,0,16⟩,⟨10,-1,1,14⟩,⟨10,-1,2,15⟩,⟨10,-1,3,15⟩,⟨10,-1,4,11⟩,⟨10,-1,5,13⟩,⟨10,-1,6,12⟩,⟨10,-1,7,12⟩,⟨11,-1,0,17⟩,⟨11,-1,1,15⟩,⟨11,-1,2,16⟩,⟨11,-1,3,16⟩,⟨11,-1,4,12⟩,⟨11,-1,5,14⟩,⟨11,-1,6,13⟩,⟨11,-1,7,13⟩,⟨12,-1,0,18⟩,⟨12,-1,1,16⟩,⟨12,-1,2,17⟩,⟨12,-1,3,17⟩,⟨12,-1,4,13⟩,⟨12,-1,5,15⟩,⟨12,-1,6,14⟩,⟨12,-1,7,14⟩]⟩,
⟨1,2,1,0,0,[(0,8,3),(1,-2,1),(-1,2,-2)],0,8,3,8,0,0,0,0,71059608826050608135081864406023752667155771036994675005572826901891634739806229537904234976451446042765242854343851001626653837808836872192973364989572771354624432356004840706894019338668452028693328594558927602744172112681716471390115062659870244418419775947536069005987886249933477873574360722213489761598454847593312503573922782220707861026201736646136399836012724018645331413696886636234617277436855460335472825124242239311666416648056543869212587775517258899733341235774150582202452365840691636003295804837486050578159683697842488989106146821466614088681763202781520400372424967075648981240562015113997844179943503361137094705159,465082728503461867108977709083752147660168048570551144628733591742785756456518678490002590587633329715837640305368797839158820208777223,[⟨3,1,0,9⟩,⟨3,1,1,12⟩,⟨3,1,2,10⟩,⟨3,1,3,11⟩,⟨3,1,4,15⟩,⟨3,1,5,13⟩,⟨3,1,6,13⟩,⟨3,1,7,14⟩,⟨4,1,0,10⟩,⟨4,1,1,13⟩,⟨4,1,2,11⟩,⟨4,1,3,12⟩,⟨4,1,4,15⟩,⟨4,1,5,14⟩,⟨4,1,6,14⟩,⟨4,1,7,15⟩]⟩,
⟨2,8,0,2,1,[(1,-2,3),(0,8,3)],1,-2,3,8,0,8,3,8,1901422909731578455235941438026704410739604725137050810430230843207593907982342446900912452252605830803515343085620333141443367280816861531597238177033960170460225960496826658670471272778267061470780194423861916186052452328364073371678610647387525255194801249284652062535542560190269228108731190711384443233581876212495059114321794824750658797065727957961470386043673863533981033799552055809911376469265185855766554754027862638828496769579536288609186178960992646391306394906725479423765937630790642845233086121157471467853242642570415356661916378429264911708955708667896245724099929960819106079086482200458964291059527579089139827672628441131889060969639626987599843279444938796465483853877387352326414328807357515454297445395533463663413311260236296140227006248064153126281940984467300294293901419029494190625295489247238509669551986861474225341402638150002665676418308628052455052784430660757148475873246505719818100648614728457106719416310667221665185895787417544963695165952712588109086494162140994035767935159150450908900860811952612616836567431786817312682790869910288817384126537490469904093707111455057252056210888008651911894306929064039739500517395450761776312812215251462267154836792671144551791293246765670270708255381784773178438872111838021668870687320019511102084023784747295156643543090001227429010661206441595047371088248839492588038380545949636575291846842126729160358152100568028575034566834622734754155479292693373009265444561743967813152293371726878194419827261229128933008436779350790937602355811803104528514640255520959707944828585679960438188940145251826797420052262604646226940176439343549878294265996471320393483650304857215393724257145981521526972496821859165891895741288191756905818402704151832577428836611216274564659315309640780378870796230333985282113007628479252485609307602449151215595610928163533520187772276163004481811521703042013229701630870602662493175941656943978054887811255558274867294996208302338947360970851995864576390097727329037320621294579784992228188073541948672357572463629767071599602080996203492669948212814274804880266060624811405130796872529186512842054764727389203503646184951523683649659238593113047446219509066085061075169486162782334105509611817994189809239147943913658079387577359361820331494853852275468490565357203810900518413334521444398120684342265106278572482740873010841023404455427101170279382167128880824175821967788088960081320106976749906195303629200685462485971255137855721603437373452293496442999674633707257094097674608867146891318408377389023483964553592688337454204552653040075169216070582860550836112860376461902866843830479296209832744023108967996701917069163439076096705794336819811154516596485272034007210075155408850410968084417536182039262555359480948588089673689691648322874394627561115585908615499120981110959220468086908300409288670864300134652064600554221222485333282772808120464721317137642910345044936941484215607901450352624600988174914332818450065305666499587594743061808203079845384080569646922161276088577520298052754043684568347741618941312908528251733038772924797662124201696648829385488152539313470970763840457927020687190555262443412452256267621734094470316402526601599695878170826017357757724189767419167532910296740604689948367979509360186114486883825022785865219298743158256924593262024876307367722824301896161932487566425306565978617707425319256263297710133292255797066814975562761472482763064883614363177928726102404529704093899337362497020889400371381963162652923028748056551248906537170145042736060624032026632128417667067591764311689478537442413478826983942116678642777018623504053375994294778962029862794647244534781349243276304840355057514079043927172655897972078860640183471378679611426823784105183761882251774865422340506637114864174161565229274282192440188071668900764313004925346466707605574417275847291605231422240290059123203600172519818494819045423998233921774475210548670578834789315568252531854461078194411493491721241239608923042927471183032386594467984773586948744896614418186216599457122278468238561076979735793917758923913345052620029616709010525651197325674391916843688905737007935597260178152711658673409016369597449261741619322382385614916513783044436727046903427739443725069516816588244288984231344488298976693433282816317536278855849908810862274486806975800329069964605668533768667863653897383240895023393225978895285728301036152073483273747272648659333023852239003152875807933860267364213891114840177815061926241842337817644181460180441433413621223832917019179899633544018502689907762412640952038312652204089633093290283833322017080989451853719424802755021481556284873816109965127354224832861344941792752979603095900105249576435087423641697350292547250098496757586732857985509753032114273195554147389790010433835726838015110506359767494918641989596737515126524298497034639074743755697838565147915470055085236382289847212128342382785118066222658439440997839019150639821075048327614031470217558904205049662649188536179961676020515839142310256528302444226365852167102996764450275761466612719962803275530931227649776289000596378321557079575339429698000052943008080147,57149902804214845294898850971677900635367661347233269018054258241021279791952158231948521612973748169066256216533266060011660030283920605136802056754440744090599657514808133393398079114419340074862790139392791057562749326016125942985236962447637388054402675753508576820325454708609922778740674109687925548423709329939831835981173852286863472117089982578814063239962937691840313121995027833756745781936364298754668565639153343795522297051066965187733601911233159629595786456210434295311353564149956255115438445906118432282196135943314692214796834272301124740368297004598380197077726008604163223479122630518877178036950348243177609149784617643937112502516238643689908722117269926438903188050210189122487035672447532136452384212069750052910145291927341287856170190178693543580427618620795433196830061923298018117279961788156510218207383375466498950190568877866188229283204293147333656546579722792849097237207207313604312087818322671733140709146394686548430665090699573113705083614783587509265016724411192982551716848045293391788761471611002628072811745241325025789440509049468950803,[⟨5,1,0,11⟩,⟨5,1,1,14⟩,⟨5,1,2,12⟩,⟨5,1,3,13⟩,⟨5,1,4,16⟩,⟨5,1,5,15⟩,⟨5,1,6,15⟩,⟨5,1,7,16⟩,⟨6,1,0,12⟩,⟨6,1,1,15⟩,⟨6,1,2,13⟩,⟨6,1,3,14⟩,⟨6,1,4,17⟩,⟨6,1,5,16⟩,⟨6,1,6,16⟩,⟨6,1,7,17⟩,⟨7,1,0,13⟩,⟨7,1,1,16⟩,⟨7,1,2,14⟩,⟨7,1,3,15⟩,⟨7,1,4,18⟩,⟨7,1,5,17⟩,⟨7,1,6,17⟩,⟨7,1,7,18⟩,⟨8,1,0,14⟩,⟨8,1,1,17⟩,⟨8,1,2,15⟩,⟨8,1,3,16⟩,⟨8,1,4,19⟩,⟨8,1,5,18⟩,⟨8,1,6,18⟩,⟨8,1,7,19⟩,⟨9,1,0,15⟩,⟨9,1,1,18⟩,⟨9,1,2,16⟩,⟨9,1,3,17⟩,⟨9,1,4,20⟩,⟨9,1,5,19⟩,⟨9,1,6,19⟩,⟨9,1,7,20⟩,⟨10,1,0,16⟩,⟨10,1,1,19⟩,⟨10,1,2,17⟩,⟨10,1,3,18⟩,⟨10,1,4,21⟩,⟨10,1,5,20⟩,⟨10,1,6,20⟩,⟨10,1,7,21⟩,⟨11,1,0,17⟩,⟨11,1,1,20⟩,⟨11,1,2,18⟩,⟨11,1,3,19⟩,⟨11,1,4,22⟩,⟨11,1,5,21⟩,⟨11,1,6,21⟩,⟨11,1,7,22⟩,⟨12,1,0,18⟩,⟨12,1,1,21⟩,⟨12,1,2,19⟩,⟨12,1,3,20⟩,⟨12,1,4,23⟩,⟨12,1,5,22⟩,⟨12,1,6,22⟩,⟨12,1,7,23⟩]⟩,
⟨0,0,0,0,0,[(1,2,1),(-1,2,1),(-1,-2,-2),(1,-2,-2)],0,0,0,0,0,0,0,0,105591111736934903401195645013869713170952796267404174327191282997554092040910016391994711176910640034502456033036023739320564583738755226672735223083497160983,2663817776448306160306104341190784,[⟨0,1,0,8⟩,⟨0,1,1,11⟩,⟨0,1,2,9⟩,⟨0,1,3,10⟩,⟨0,1,4,15⟩,⟨0,1,5,12⟩,⟨0,1,6,13⟩,⟨0,1,7,14⟩]⟩,
⟨1,2,1,0,0,[(1,2,3),(-1,2,1),(1,-2,-2)],1,2,3,4,0,0,0,0,71642064654312446848467640705435134229722116934628418175998210092174499811716207260319412835109377266749792645156329762083893144272385773452490348227605700337306323746378741569588579875219748808222373070787840249164128116994320700180296987140972430004640787688638608451629595846794990682586720048379219719610668241673401645773810636238431114560058457053161758809228302558421651047778809820790759384159340159965262815066223256378983946321717609814926461013851828649365874088978028762609136057240286613854424824360719907069764203517304378798406742359890476531054457873600579393610722433653027003554051081176034283267128012220820275900437,384293293728477759126039677567094451968349133256693612978083824022609185410853097579691228333504973524397081834475686673964342253508741,[⟨1,1,0,8⟩,⟨1,1,1,11⟩,⟨1,1,2,9⟩,⟨1,1,3,10⟩,⟨1,1,4,15⟩,⟨1,1,5,12⟩,⟨1,1,6,13⟩,⟨1,1,7,14⟩,⟨2,2,0,16⟩,⟨2,2,1,19⟩,⟨2,2,2,17⟩,⟨2,2,3,18⟩,⟨2,2,4,23⟩,⟨2,2,5,20⟩,⟨2,2,6,21⟩,⟨2,2,7,22⟩]⟩,
⟨1,-2,1,0,0,[(-1,2,3),(1,2,1),(-1,-2,-2)],-1,2,3,4,0,0,0,0,71933008304983990002760617918922946881940946250723406666597343805168457852247270265449011850738104248578999615057876038546646522596744410886623686471442925608144554004487648227912906218895900244000753110183931650437764147908804664173923034178313892141419622552289782199320427248999357112648799300138340773745130419742318554186599324355784147373930724961536305772996286714290843552247518979007239297967058147233681606412625812649793370205874204932800768129537601128799709679255756967403545402989751394284175312091880009512977587898512745263320515755787998665663109524945100499663170358233010340179948718305249351213232532329321466476823,384337659022024600377435229655291720295409291030254500834862863595864307536747506217990318051500602997142013796748260607751139891517577,[⟨-2,2,0,16⟩,⟨-2,2,1,19⟩,⟨-2,2,2,17⟩,⟨-2,2,3,18⟩,⟨-2,2,4,23⟩,⟨-2,2,5,20⟩,⟨-2,2,6,21⟩,⟨-2,2,7,22⟩,⟨-1,1,0,8⟩,⟨-1,1,1,11⟩,⟨-1,1,2,9⟩,⟨-1,1,3,10⟩,⟨-1,1,4,15⟩,⟨-1,1,5,12⟩,⟨-1,1,6,13⟩,⟨-1,1,7,14⟩]⟩,
⟨2,2,1,-2,1,[(1,2,3),(-1,2,3)],1,2,3,4,-1,2,3,4,46892035357546201341753229304512172977374211491195421383380520769707417013283569098509403820514333371074678560168005596967280710124747947437878646311679706173413091803267936977737850101433884305789160178663843292822292885994239856241462692826987976495760172477683972441736912012067817896212442401787651442615393145653333286404898687489625175346862111508360617748500146751258020950698789999673686001296985681830033882964976979969366714339883148045455577714872370821446292532023863613131041083998132738093549878510369126082639465470901444289987086608359426698024078089711646711243824486374270681911432673856321737019107240937579184894712879542206926863154278988265065277909189587828651017780002790270542752938843374781283811459627400992736578751235510550875165840868996316512538459188644081602367085476473731139723507863678226922342259257302333852803871028416627740971746452977453685217170234456886848317609706393924950328472197612177487906059313021476547401107385441829514247503468442052111724962972128985653058984788065035621668072547917665501965647321113012001004747524546112024855805631780808432070103399232159641856051831600919434173365841617562172061523536741924040629243312450265273308061307789516006458954185678598444848857992248939164657896820022638721280675519214146338819171794386046115757254938343982005473510181448184244929053796912929289883410757261409459231897854852090625441662613358527111091863996453064744392226565767388532748311682081468364217997791677987018724193811184140329282276410596780896170503703566188694922676517989592373508132348709873417450117199999785628287660747899835889629974840452113601761605152884070362260005966905799680368011374893881988279145607226154286945549306747120714828906375724188566057724551199962441466229723884877428472867683013113585113067376014857943912759730371013731172982758921467035211648663006060168324771739727768357936502483935220838147649146046512568592136212931746128386617654348617029497645471461525589959281903598018048750008155436571894358533522734299306753717112429230787089445046969741867841679401871252498383905926462812734734131005156258147846338651400937279680661811512793778081960051505190212296434389819291705602466258896248650972124345339617012210410486812450418887875367971973531584970631556503415906566808503183854397799760393703384685455483072141970865127637988668086524910871313446239760578424197949646926957839377812833585414761662326087541319651683881776582083897773023479865822404696472700832868457828385375185627981222026623148726926324951233386255003074596277633047,156319156704948629909732508499242456520082944957563199787927859904965404098837373123082302086921040628206663949602568994845202808471858022010958413245331059469068951222097439737751877105748072608123863286107065850178260328474224415625207712172051350164256614025952230301948016132536231561551659444028579942034087428487474965210560323736995782710211800309738835671843134850296090806291281257441099839212911129488489034085483162759778693741954068573103450334709739846707903779507487534388168008970842555342818236445140172152323908850606807447,[⟨-1,2,0,16⟩,⟨-1,2,1,19⟩,⟨-1,2,2,17⟩,⟨-1,2,3,18⟩,⟨-1,2,4,23⟩,⟨-1,2,5,20⟩,⟨-1,2,6,21⟩,⟨-1,2,7,22⟩,⟨0,2,0,16⟩,⟨0,2,1,19⟩,⟨0,2,2,17⟩,⟨0,2,3,18⟩,⟨0,2,4,23⟩,⟨0,2,5,20⟩,⟨0,2,6,21⟩,⟨0,2,7,22⟩,⟨0,3,0,24⟩,⟨0,3,1,27⟩,⟨0,3,2,25⟩,⟨0,3,3,26⟩,⟨0,3,4,31⟩,⟨0,3,5,28⟩,⟨0,3,6,29⟩,⟨0,3,7,30⟩,⟨1,2,0,16⟩,⟨1,2,1,19⟩,⟨1,2,2,17⟩,⟨1,2,3,18⟩,⟨1,2,4,23⟩,⟨1,2,5,20⟩,⟨1,2,6,21⟩,⟨1,2,7,22⟩]⟩,
⟨1,-2,1,0,0,[(0,8,3),(-1,-2,1),(1,2,-2)],0,8,3,8,0,0,0,0,68147187553011726467036898517924772448565894754697877403337535295524043105117987825730712788697344227675414381227350411864936222739615652317999356711083905762349366904835285015497274621938086436188157211240036072942582733314570344563878295446017911852666924016782347804218399189019777673643149872958707150683726225628188393388935642782184525346911093541237598782332497491109611170683077205122741416697594400803525264973807461716041702574880280407797886844408017497438011553738041115714152223833294159375832767342799104457548296981501586077413457761858261315133922723371192254129673004123703450229565564983539911348134007539352244639514,384426389235433620270660503459852161705440342332020439263428862233972496306718286040652185569464293161860739756639628405565653281839756,[⟨-4,1,0,10⟩,⟨-4,1,1,12⟩,⟨-4,1,2,11⟩,⟨-4,1,3,11⟩,⟨-4,1,4,15⟩,⟨-4,1,5,13⟩,⟨-4,1,6,14⟩,⟨-4,1,7,14⟩,⟨-3,1,0,9⟩,⟨-3,1,1,11⟩,⟨-3,1,2,10⟩,⟨-3,1,3,10⟩,⟨-3,1,4,15⟩,⟨-3,1,5,12⟩,⟨-3,1,6,13⟩,⟨-3,1,7,14⟩]⟩,
⟨2,-2,1,-8,0,[(0,8,3),(-1,-2,3)],0,8,3,8,-1,-2,3,8,1948179208932624010377827067921353302747781802805932767875171222536347263405669324992535651932510652271899141422786275892662229778314534328922553708676019265496734842623432919726249140571112711623453625272039259138886736957721556504566595701298330338240503653967807631543107599971979527295504557847528953482642702758628663395827013269883302820278819588574622725611703782556186621967354536838014830938325762814915507811046990305563261541931050962738776643077634710060411699471044302029589926628696119290051820898570368860015383906413423583511506902568422317729374612000348492068527224915036850935067232092757107122849840229316313307137782017594072935613996081706895222560398913088455148785095311604184840642205252110398174542047401336307781969889688814741791550894131842131813636331245201298978622666177491014631153720043291737266302819867242109165815927896037570162427382403997961958766986106476705590500097823886573726300983448921558401542900382517278698930702995005366683199051932609743853413173602076669356655762380065796484015131269418670033946088543815525700927412028945557701696433697920365981971631998504780985194282588472706905837914526622189721084610986401923574881181350710035327972903823810468447260319592197592780986281837526989342471259848019428147828231606803632507481313041287118812335253831926859768863501361566768829405130385221786678326214882542632206005667692244929035111403468390389874233302303948012939956125642715047380963300264377060591185312568034199111201858706461631528731473502752764489774642802621156004586450923377690581687800200418580080018860610091993344179268836330270170871656695905939644609012989226007002778322513662639473809642740218927670606786546771633264080400413829624695422305843958278039086236012185989994088253597588626756460846093412726045305243794567233794141768183929643468044381232434360978798248935135819598497501806325424717896707093127544178911397885436327157330898858850423373719418355325802993504953761027735227460206615665395935154022885656367501938606946229772185603300865329500264495006508515502419721628395154393015801635340464555995452972949843235994831000185709285235062997637553984799820163124919641797073307554231939553775612260493594764721965093360942512677989881321822286537599106053135206235627554359851550443200585404514185162519793913079962743841671336384298703095682902259482594114798285531342258508939593491730712107799911419263855444805302473459527417673151746780337287241167769342202320857121721603149410641533165239236621038614938837473964784134180153848408637227683903946946030831965274046754358056308923097909986955325363572724234831755264543106208825180595660196376893314565881764726584328582016324237232418217340041274169295128817096260564161251504754303446932986960756917582910164722025963996948854441360680055426552795782555223359453167657193105251608008429460167917165071262455154779419762408582046172350747589813532701732437138341599961643265131151490006704754447564722344171700534621831981785737275013123543901419858683188695141938345729010975326743114402288198481264734226115389610024051469475836576773385196675412339644969247361041024051543362451032992948767973299155524172631270455100355638727183676118434600630562851159084219415314827354970389266919848222655806880035768158636632264689068631239443347593353211161433199666119913813542786938149568484909425187409585207907349175019684034699946208425609116022340085307268016255995022978461799277199800999288829697053192741005814692033395518034602511779005187862744816058176898892693197144782333936258462462274231572561852725574522267407413160118356262519668648700749196249928865335170438817799519720761485122986173365663119366106909737668717245947507658828852322246510532284236762237577629731126493478618448420737107926275177848643871890430084216207842107054794461083036781148989816826399754332786196348278186919903686600903583655027661223495601912617401714859317207422649005338006643584047769255207182464837271861447776794885354481077282456074652490436920105576045549771849374456045620558117259648057086490370453391712372490675112225139160858635337353119666971982126253915862540686017653318161168500428720690054619418688811540462856785067996299306296106797777551915162545692507813215993043031286859736673636588472394059766036596936170617175472713375687581880722817563024900383367192204244028261351866857502077622584653788346356738868249446144519148249462128881850585614874721129843536603514709626448445815284883692389033421439490432656911958206629016266407126522203650366895122650796088765131235401475646272934828121208255213830754667251031041265427179280015703115545973086465995291148039612151348919582609711028039546232598938965853506156409469173560915086020684166627086796675893513141972672173508706569588537560755036573724062875461688453566139120038906649731751393146923456028465323404284179227160947200628247296461159126792348959288945390400834114059636959816951173685229483304926636844583564131851986459363728781006509369449470585329047602514792905718925537612302988623917477971390991409012279989707635954074570299138237043249316266857298000363443994,20511204716902657622427148020124508682665126000666771328741678940942185635568573466635872130269421703025505214839001062818911074943202645403583722512933770826527597428535491096243083642084420175754120443144206321760042216234252491447343682863709303467957642991838285376187350259487370547170873194930666834670609324575308393213995687187851165558454131127858634018644132244864186142967157485283735555878311638019942033305094381260445407818088148470727568757374747923996626169813349835809549522076555999038765110354617060283887243567288492984107190756371785951545358849370355088790685191601724052143125773112548016832397352077688321318450295920206083656332079266852316939183772696190508325878528658679574505990744689568197786601892520526016202461700502675408514279716181961099652218864045928250339072802291731291631903736448133118161700620756259746839299181611401856895353938710877367256642184028375521829245181054152034819925511047418485264641097574047278007358926463168159756629670062224816466532819725105061690271506779099466582736845582780882994480595021707145711999988978326156,[⟨-12,1,0,18⟩,⟨-12,1,1,20⟩,⟨-12,1,2,19⟩,⟨-12,1,3,19⟩,⟨-12,1,4,23⟩,⟨-12,1,5,21⟩,⟨-12,1,6,22⟩,⟨-12,1,7,22⟩,⟨-11,1,0,17⟩,⟨-11,1,1,19⟩,⟨-11,1,2,18⟩,⟨-11,1,3,18⟩,⟨-11,1,4,22⟩,⟨-11,1,5,20⟩,⟨-11,1,6,21⟩,⟨-11,1,7,21⟩,⟨-10,1,0,16⟩,⟨-10,1,1,18⟩,⟨-10,1,2,17⟩,⟨-10,1,3,17⟩,⟨-10,1,4,21⟩,⟨-10,1,5,19⟩,⟨-10,1,6,20⟩,⟨-10,1,7,20⟩,⟨-9,1,0,15⟩,⟨-9,1,1,17⟩,⟨-9,1,2,16⟩,⟨-9,1,3,16⟩,⟨-9,1,4,20⟩,⟨-9,1,5,18⟩,⟨-9,1,6,19⟩,⟨-9,1,7,19⟩,⟨-8,1,0,14⟩,⟨-8,1,1,16⟩,⟨-8,1,2,15⟩,⟨-8,1,3,15⟩,⟨-8,1,4,19⟩,⟨-8,1,5,17⟩,⟨-8,1,6,18⟩,⟨-8,1,7,18⟩,⟨-7,1,0,13⟩,⟨-7,1,1,15⟩,⟨-7,1,2,14⟩,⟨-7,1,3,14⟩,⟨-7,1,4,18⟩,⟨-7,1,5,16⟩,⟨-7,1,6,17⟩,⟨-7,1,7,17⟩,⟨-6,1,0,12⟩,⟨-6,1,1,14⟩,⟨-6,1,2,13⟩,⟨-6,1,3,13⟩,⟨-6,1,4,17⟩,⟨-6,1,5,15⟩,⟨-6,1,6,16⟩,⟨-6,1,7,16⟩,⟨-5,1,0,11⟩,⟨-5,1,1,13⟩,⟨-5,1,2,12⟩,⟨-5,1,3,12⟩,⟨-5,1,4,16⟩,⟨-5,1,5,14⟩,⟨-5,1,6,15⟩,⟨-5,1,7,15⟩]⟩,
⟨1,-2,-1,0,0,[(0,-8,3),(-1,2,1),(1,-2,-2)],0,-8,3,8,0,0,0,0,65817364239964371613549049559288041030850733275377088134368362427205772956054753338512424081198887220966974152058397105744934837482732750461386591185306861912488149648729762335489187592651473498273567171806906974028525842470801094740967928073602726428737273442140788277599761913084613644970291984854168122750913119330691055186445822286890683243319866051441129104529479822881707666478237207805668989245189541218186274234225226464573715524539372595231590140093779235770482736206660034805111028599930033641094100280221611313006789916986117174420306849098891363106392270497325991230119275087785406105860404669026518017318811509408136750876,96627888892263997371382038041695162991174014572318241972867148479038890391985391288049572365628147202078228141304510932266116932096091,[⟨-4,-1,0,10⟩,⟨-4,-1,1,7⟩,⟨-4,-1,2,9⟩,⟨-4,-1,3,8⟩,⟨-4,-1,4,5⟩,⟨-4,-1,5,6⟩,⟨-4,-1,6,6⟩,⟨-4,-1,7,5⟩,⟨-3,-1,0,9⟩,⟨-3,-1,1,6⟩,⟨-3,-1,2,8⟩,⟨-3,-1,3,7⟩,⟨-3,-1,4,4⟩,⟨-3,-1,5,5⟩,⟨-3,-1,6,5⟩,⟨-3,-1,7,4⟩]⟩,
⟨2,-8,0,-2,-1,[(-1,2,3),(0,-8,3)],-1,2,3,8,0,-8,3,8,1963760841296377227127980012661344159699805412967432389503311302915423337697568826903646982493093217709992392844942741137320531745394886756048613197830792414504317816954211331062772508544287950607192772555046019429102740273017066311931409736349040307983589387660660777806487532704487330516770818290808218721076379561842510153761350981358810041781098503054018895771426396007292398359635552398766334725964470282943628707579347142034453955701749927499122629173053213989522434123068492151501993290366129610159175528079676946401667811420742927581123466477481958068443878326218244275367186660453086231177737062658715341762701021849175610960224543717210198405021317641534488002828250117791579132251670588377823289116602901657280973302365993917303992724348563414184781272659575799535182125471021127254022845770856747051505794887799598873955751813717958135915618928377486460925619414438163442427916274512400649126125870150596340895003191113325027603729577131955313992913171204441181182497681996967982663827987566871589548888479674141917512599769471948840973786995100783040073113391784922472945662999957661972951076149054913346519083725747028923589740273507304759189185596150952917324923643463700101864955309669936694226381655074826098854812723467888461656682684686705343893189161341221629440622338474858561309850860052541703617230783787053325029928262824739991191297774444912235372733832158150115725361423848125288328200063521452338368200069403260686692187405269764530251885155246592749304733760145670154462593806890477942024034769503742360527207477727744440714068139801055775558743297781670705069858305009626141152938767085967205342658040971229352684426183007918963081556161491824279303574996256500182709721376962343359993400946049413849902403407111235890115151722782015007432777959135397711886684451863203305634026165976019325499497484169019157504895898069900085262407843806050830643637208060370713411113836133635250338093639477145818087904210943494622274846045976140109824011974466012612523798739195215195146326854363144604196759667390401548782113936817087685921047298089961950818745366017922603372718011351963044309783053898761962578332813227532560043936549306045493217052564704867022097186505072468746868825109238940973239879070150921001375840740139370690843958429246961801257466490304206932825120809792883958353487832840133253124951203969602845611000809578797920869213479610385153224969895296827424999761437214433748720978558331385209388222794115964166095795514511254095446317390526121439820084960713898570999259181555826992826597391288672586390072523103196116546410536072279389839929713111135457596566892938699664460072825708055572919134562744309091234316825701311678524917026216408249360565333946111531532255303700516496697240250622220358735756434106070808384453208086925144269620163814674746361421356066492788852229277215657953624993704629978711947040914111862429655035202207068078725601560090264267555343130335303605589314120715620957968351159178114027980360602779371974523536417759664818750826116966381766154939935856842446512539462418168261581453880088207896896245690848998138987907979022144516755451313945991593521287640340480180035871079998232714633696393316706991586761606610047588551008704222828541864186304798632770013019363873361874048172502113241959785673585503278861883910053060970564608288438051665467441628979301748877653787269304185551817851738897707620440002151198788095171841711656511336840107966919723684208342472819026158312553609074544751194376218055227680481876814867089085103871323152871205144659835567047103890294501441606662588106529108834720105190806862023054710673614474897552962177801204857747230612578892987088747797431108462776483307418749300733029156922653441720877391151767245267860255728295485723874470806953448658854482429200398285056161542621870395775412817569481476015101269041912805324178040868630851838322603101988192332389342943338100694753640719384121374326245693290300373837654313208558173822003151372850912496798870778503896941869963027197048778436392402382743690868633290360764480659324507430976871905121243561710087500885650639828512878059088059573168517027622912841475069944157520151006294556424804946905594498830526842557303533371762499967422756325419326039597348963487077451023607600981165087953137016463993133080206814627087240461050602545565157625837232446089872734940782327664994886098373856985358757777145030266831669648672240473517623677426167509389171102783288638786033506271277282318702265370234575155756931900969668342560138522428047409010891745213898168796708233625795439112464300127636805525068034886391346315175383634430278336097526217455413614089922697882400253858401956092974935200878607877594654783623756531838787813115127936277615113275492337630748161120916221432667342449314103851093541523057761565211123944417103381856844475294680399403229288841649373421361821394800931615359902558646620340660536036656637739061388507334863198011469207312388668773104906238962959862831135201131959004830105110469397298082431558306773094802202978815466623048914434026452893182223688116831166685948970898864206335866575625326978278388705847068,10479066746468316315816383517087737092220509910076392196059881169133068008530300673568872592159834520553965969121823418963019173824916996740947625222558623602939901849965414725666274113350178863797210114211983644782464134234825512134565107496095406700916238709710374629087812611696840283403019628755434240554261245102029679705100312692971260410814728439134587404931269543812670862506134770476495395579805178943044567116925209110103152990937622604558081154677581997604804515316832029694711389881610558331658755428940269456217350791084136696571866297423554299265701495546507392203311797918634458594010695282601252211029892711080453693406131756607491695703721262071271905640238698281472276584982907313205846296606795532897784900223857494313939173272828008677264775911348175565723327664608834269353179995457387039304954883897189322117214785906175714225258972646127054609213564337779873479949100675125309876055661878712506008051336784642415104049791091361058559221752277248144464459379625738578283759676383996552962224358572225196105613810274088215576773102471255118734697393208889436,[⟨-12,-1,0,18⟩,⟨-12,-1,1,15⟩,⟨-12,-1,2,17⟩,⟨-12,-1,3,16⟩,⟨-12,-1,4,13⟩,⟨-12,-1,5,14⟩,⟨-12,-1,6,14⟩,⟨-12,-1,7,13⟩,⟨-11,-1,0,17⟩,⟨-11,-1,1,14⟩,⟨-11,-1,2,16⟩,⟨-11,-1,3,15⟩,⟨-11,-1,4,12⟩,⟨-11,-1,5,13⟩,⟨-11,-1,6,13⟩,⟨-11,-1,7,12⟩,⟨-10,-1,0,16⟩,⟨-10,-1,1,13⟩,⟨-10,-1,2,15⟩,⟨-10,-1,3,14⟩,⟨-10,-1,4,11⟩,⟨-10,-1,5,12⟩,⟨-10,-1,6,12⟩,⟨-10,-1,7,11⟩,⟨-9,-1,0,15⟩,⟨-9,-1,1,12⟩,⟨-9,-1,2,14⟩,⟨-9,-1,3,13⟩,⟨-9,-1,4,10⟩,⟨-9,-1,5,11⟩,⟨-9,-1,6,11⟩,⟨-9,-1,7,10⟩,⟨-8,-1,0,14⟩,⟨-8,-1,1,11⟩,⟨-8,-1,2,13⟩,⟨-8,-1,3,12⟩,⟨-8,-1,4,9⟩,⟨-8,-1,5,10⟩,⟨-8,-1,6,10⟩,⟨-8,-1,7,9⟩,⟨-7,-1,0,13⟩,⟨-7,-1,1,10⟩,⟨-7,-1,2,12⟩,⟨-7,-1,3,11⟩,⟨-7,-1,4,8⟩,⟨-7,-1,5,9⟩,⟨-7,-1,6,9⟩,⟨-7,-1,7,8⟩,⟨-6,-1,0,12⟩,⟨-6,-1,1,9⟩,⟨-6,-1,2,11⟩,⟨-6,-1,3,10⟩,⟨-6,-1,4,7⟩,⟨-6,-1,5,8⟩,⟨-6,-1,6,8⟩,⟨-6,-1,7,7⟩,⟨-5,-1,0,11⟩,⟨-5,-1,1,8⟩,⟨-5,-1,2,10⟩,⟨-5,-1,3,9⟩,⟨-5,-1,4,6⟩,⟨-5,-1,5,7⟩,⟨-5,-1,6,7⟩,⟨-5,-1,7,6⟩]⟩]

def cfg : GalCert.Cfg 8 := ⟨adj, (0, 0, 0), 8, regsData, 0, 0⟩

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

theorem hV : cfg.vbound 31 = true := by decide +kernel

theorem hball : ∀ n, ball n = GalCert.ball cfg.adj cfg.x0 n
  | 0 => rfl
  | n + 1 => by rw [ball, GalCert.ball, hball n]; rfl

theorem ha (n : ℕ) (hn : 1 ≤ n) : a n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a, hball, hball]
  exact GalCert.Cfg.card_step hc k

theorem hrec : ∀ k, (([(1, 9), (-2, 8), (2, 7), (-2, 6), (2, 5), (-2, 4), (2, 3), (-2, 2), (1, 1)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide) (by decide +kernel)

theorem hgfw : ∀ n < 31 + 2 * cfg.L, ((GalCert.csOf [1, -2, 2, -2, 2, -2, 2, -2, 1]).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 := by
  decide +kernel

theorem hsmall : ∀ n < 9, GalCert.conv a [1, -2, 2, -2, 2, -2, 2, -2, 1] n = ([1, 2, 4, 1, 4, 1, 4, 2, 1] : List ℤ).getD n 0 := by
  have e : a = fun n => if n = 0 then 1 else (cfg.A n : ℤ) := by
    funext n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rfl
    · rw [if_neg (by omega)]; exact ha n h
  rw [e]
  decide +kernel

end P310458

open PowerSeries OMA.S_oeis_a310458 in
theorem OMA.solution : type_of% @OMA.S_oeis_a310458.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
    have h := P310458.hrec k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    rw [show k + 9 - 1 = k + 8 by omega,
      show k + 9 - 2 = k + 7 by omega,
      show k + 9 - 3 = k + 6 by omega,
      show k + 9 - 4 = k + 5 by omega,
      show k + 9 - 5 = k + 4 by omega,
      show k + 9 - 6 = k + 3 by omega,
      show k + 9 - 7 = k + 2 by omega,
      show k + 9 - 8 = k + 1 by omega,
      P310458.ha (k + 9) (by omega),
      P310458.ha (k + 8) (by omega),
      P310458.ha (k + 7) (by omega),
      P310458.ha (k + 6) (by omega),
      P310458.ha (k + 5) (by omega),
      P310458.ha (k + 4) (by omega),
      P310458.ha (k + 3) (by omega),
      P310458.ha (k + 2) (by omega),
      P310458.ha (k + 1) (by omega)]
    linarith
  · have hD : ((X - 1)^2*(X^2 + 1)*(X^4 + 1) : PowerSeries ℤ) = GalCert.polyOf [1, -2, 2, -2, 2, -2, 2, -2, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : (X^8 + 2*X^7 + 4*X^6 + X^5 + 4*X^4 + X^3 + 4*X^2 + 2*X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 2, 4, 1, 4, 1, 4, 2, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from P310458.hc P310458.hV a P310458.ha _ _ 9 (by decide) (by decide) P310458.hgfw P310458.hsmall
