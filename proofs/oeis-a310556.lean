import OMAStatements.S_oeis_a310556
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
  lT : ℕ
  lU : ℕ
  al : ℕ
  be : ℕ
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
def Region.dflt : Region m := ⟨0, 0, 0, 0, 0, [], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, []⟩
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

def val (r b k j : ℕ) : ℕ := (C.bas r b).v + (C.reg r).lT * k + (C.reg r).lU * j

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
  decide (R'.lT * t.ka + R'.lU * t.ja ≤ R.lT * kk) && decide (R'.lT * t.kb + R'.lU * t.jb ≤ R.lU * jj) &&
  decide (B'.v + R'.lT * t.kc + R'.lU * t.jc ≤ B.v + R.lT * kk + R.lU * jj + 1)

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
  decide (R'.lT * t.ka + R'.lU * t.ja = R.lT * kk) && decide (R'.lT * t.kb + R'.lU * t.jb = R.lU * jj) &&
  decide (B'.v + R'.lT * t.kc + R'.lU * t.jc + 1 = B.v + R.lT * kk + R.lU * jj)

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

def okCost (L : ℕ) (R : Region m) : Bool :=
  (decide (R.kind = 0) || (decide (0 < R.lT) && decide (L % R.lT = 0))) &&
  (decide (R.kind ≤ 1) || (decide (0 < R.lU) && decide (0 < R.al) && decide (0 < R.be) &&
    decide (R.al * R.lT = R.be * R.lU) && decide (L % (R.al * R.lT) = 0)))

def offs (R : Region m) (dx dy : ℤ) : ℕ × ℕ :=
  (if R.kind = 0 then 0 else ((R.px * dx + R.py * dy) / R.pM).toNat,
   if R.kind ≤ 1 then 0 else ((R.qx * dx + R.qy * dy) / R.qM).toNat)

def tgetN (T B k : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight T (Nat.mul B k)) 32767

def ci (k j : ℕ) : ℕ := (if k = 0 then 0 else 1) + (if j = 0 then 0 else 2)
def kkOf (c : ℕ) : ℕ := c % 2
def jjOf (c : ℕ) : ℕ := c / 2

def findOut (R : Region m) (B : Base m) (b e c : ℕ) : Tgt :=
  let kk := kkOf c; let jj := jjOf c
  let d := (C.adj B.i).getD e edflt
  let vx := B.x + d.1 + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux
  let vy := B.y + d.2.1 + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy
  let pk := Nat.land (Nat.shiftRight R.outN (Nat.mul 12
    (Nat.add (Nat.mul (Nat.add (Nat.mul b 6) e) (ncases R.kind)) c))) 4095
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
  let pk := Nat.land (Nat.shiftRight R.predN (Nat.mul 15
    (Nat.add (Nat.mul b (ncases R.kind)) c))) 32767
  let r2 := Nat.land pk 31
  let b2 := Nat.land (Nat.shiftRight pk 5) 127
  let e2 := Nat.shiftRight pk 12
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
  (List.range C.regs.length).all (fun r => okRegCoord (C.reg r) && okCost C.L (C.reg r) &&
    (List.range (C.reg r).bases.length).all (fun b => C.okBase r b)) &&
  (List.range C.regs.length).all (fun r1 => (List.range C.regs.length).all (fun r2 =>
    decide (r1 = r2) || C.hasCert r1 r2))

def head : Bool :=
  decide (0 < C.L) &&
  decide (C.r0 < C.regs.length) && decide (C.b0 < (C.reg C.r0).bases.length) &&
  decide ((C.bas C.r0 C.b0).v = 0) && decide (C.dec C.r0 C.b0 0 0 = C.x0)

def regOk (r : ℕ) : Bool :=
  okRegCoord (C.reg r) && okCost C.L (C.reg r) &&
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

theorem aff_le {vB vB' a b a' b' ka kb kc ja jb jc kk jj K1 J1 : ℕ} (h1 : a' * ka + b' * ja ≤ a * kk)
    (h2 : a' * kb + b' * jb ≤ b * jj) (h3 : vB' + a' * kc + b' * jc ≤ vB + a * kk + b * jj + 1) :
    vB' + a' * (ka * K1 + kb * J1 + kc) + b' * (ja * K1 + jb * J1 + jc) ≤
      vB + a * (kk * K1 + kk) + b * (jj * J1 + jj) + 1 := by
  have e1 : vB' + a' * (ka * K1 + kb * J1 + kc) + b' * (ja * K1 + jb * J1 + jc) =
      (vB' + a' * kc + b' * jc) + K1 * (a' * ka + b' * ja) + J1 * (a' * kb + b' * jb) := by ring
  have e2 : vB + a * (kk * K1 + kk) + b * (jj * J1 + jj) + 1 =
      (vB + a * kk + b * jj + 1) + K1 * (a * kk) + J1 * (b * jj) := by ring
  rw [e1, e2]
  exact Nat.add_le_add (Nat.add_le_add h3 (Nat.mul_le_mul_left _ h1)) (Nat.mul_le_mul_left _ h2)

theorem aff_eq {vB vB' a b a' b' ka kb kc ja jb jc kk jj K1 J1 : ℕ} (h1 : a' * ka + b' * ja = a * kk)
    (h2 : a' * kb + b' * jb = b * jj) (h3 : vB' + a' * kc + b' * jc + 1 = vB + a * kk + b * jj) :
    vB' + a' * (ka * K1 + kb * J1 + kc) + b' * (ja * K1 + jb * J1 + jc) + 1 =
      vB + a * (kk * K1 + kk) + b * (jj * J1 + jj) := by
  have e1 : vB' + a' * (ka * K1 + kb * J1 + kc) + b' * (ja * K1 + jb * J1 + jc) + 1 =
      (vB' + a' * kc + b' * jc + 1) + K1 * (a' * ka + b' * ja) + J1 * (a' * kb + b' * jb) := by ring
  have e2 : vB + a * (kk * K1 + kk) + b * (jj * J1 + jj) =
      (vB + a * kk + b * jj) + K1 * (a * kk) + J1 * (b * jj) := by ring
  rw [e1, e2, h1, h2, h3]

structure Facts (C : Cfg m) : Prop where
  Lpos : 0 < C.L
  r0 : C.r0 < C.regs.length
  b0 : C.b0 < (C.reg C.r0).bases.length
  v0 : (C.bas C.r0 C.b0).v = 0
  d0 : C.dec C.r0 C.b0 0 0 = C.x0
  reg : ∀ r < C.regs.length, okRegCoord (C.reg r) = true
  cost : ∀ r < C.regs.length, okCost C.L (C.reg r) = true
  base : ∀ r < C.regs.length, ∀ b < (C.reg r).bases.length, C.okBase r b = true
  cert : ∀ r1 < C.regs.length, ∀ r2 < C.regs.length, r1 ≠ r2 → C.hasCert r1 r2 = true

theorem facts (hc : C.check = true) : Facts C := by
  unfold check at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hc
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ?_, ?_⟩
  · intro r hr
    have := all_range h6 hr
    simp only [Bool.and_eq_true] at this
    exact this.1.1
  · intro r hr
    have := all_range h6 hr
    simp only [Bool.and_eq_true] at this
    exact this.1.2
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

theorem cost_parts {L : ℕ} {R : Region m} (h : okCost L R = true) :
    (R.kind = 0 ∨ (0 < R.lT ∧ L % R.lT = 0)) ∧
    (R.kind ≤ 1 ∨ (0 < R.lU ∧ 0 < R.al ∧ 0 < R.be ∧ R.al * R.lT = R.be * R.lU ∧
      L % (R.al * R.lT) = 0)) := by
  unfold okCost at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  tauto

theorem cost_of (hc : C.check = true) (r : ℕ) : okCost C.L (C.reg r) = true := by
  rcases Nat.lt_or_ge r C.regs.length with h | h
  · exact (facts C hc).cost r h
  · have e : C.reg r = Region.dflt := by unfold reg; exact List.getD_eq_default _ _ h
    rw [e]
    simp [okCost, Region.dflt]

theorem val_zero (hc : C.check = true) {r b k j : ℕ} (hv : C.Valid r b k j)
    (h0 : C.val r b k j = 0) : C.dec r b k j = C.x0 := by
  have F := facts C hc
  obtain ⟨hr, hb, hk1, hj1⟩ := hv
  obtain ⟨-, -, -, hz, -, -, -⟩ := okBase_parts (F.base r hr b hb)
  obtain ⟨c1, c2⟩ := cost_parts (cost_of hc r)
  unfold val at h0
  have hv0 : (C.bas r b).v = 0 := by omega
  have hk : k = 0 := by
    rcases hk1 with h | h
    · rcases c1 with h' | ⟨h', -⟩
      · omega
      · have e : (C.reg r).lT * k = 0 := by omega
        rcases Nat.mul_eq_zero.mp e with h'' | h''
        · omega
        · exact h''
    · exact h
  have hj : j = 0 := by
    rcases hj1 with h | h
    · rcases c2 with h' | ⟨h', -⟩
      · omega
      · have e : (C.reg r).lU * j = 0 := by omega
        rcases Nat.mul_eq_zero.mp e with h'' | h''
        · omega
        · exact h''
    · exact h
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

def gcnt (M w n : ℕ) : ℕ := if w ≤ n ∧ M ∣ (n - w) then (n - w) / M + 1 else 0

def pcB (R : Region m) (B : Base m) (n : ℕ) : ℕ :=
  if R.kind = 0 then (if B.v = n then 1 else 0)
  else if R.kind = 1 then
    (if B.v ≤ n ∧ R.lT ∣ (n - B.v) then 1 else 0)
  else ((List.range R.al).map (fun ρ => ((List.range R.be).map (fun σ =>
    gcnt (R.al * R.lT) (B.v + R.lT * ρ + R.lU * σ) n)).sum)).sum

def pcard (C : Cfg m) (r b n : ℕ) : ℕ := pcB (C.reg r) (C.bas r b) n

def A (C : Cfg m) (n : ℕ) : ℕ :=
  ((List.range C.regs.length).map (fun r =>
    ((List.range (C.reg r).bases.length).map (fun b => C.pcard r b n)).sum)).sum

def Af (C : Cfg m) (n : ℕ) : ℕ :=
  (C.regs.map (fun R => (R.bases.map (fun B => pcB R B n)).sum)).sum

theorem map_range_getD {α β : Type} (l : List α) (d : α) (f : α → β) :
    (List.range l.length).map (fun i => f (l.getD i d)) = l.map f := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have h3 : i < l.length := by simpa using h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ h3]

theorem Af_eq (C : Cfg m) (n : ℕ) : C.Af n = C.A n := by
  unfold Af A pcard bas reg
  rw [← map_range_getD C.regs Region.dflt]
  congr 1
  apply List.map_congr_left
  intro r _
  try dsimp only
  rw [← map_range_getD (C.regs.getD r Region.dflt).bases Base.dflt]

def sub (C : Cfg m) (r b n ρ σ : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  if (C.bas r b).v + (C.reg r).lT * ρ + (C.reg r).lU * σ ≤ n ∧
      (C.reg r).al * (C.reg r).lT ∣ (n - ((C.bas r b).v + (C.reg r).lT * ρ + (C.reg r).lU * σ)) then
    (Finset.HasAntidiagonal.antidiagonal ((n - ((C.bas r b).v + (C.reg r).lT * ρ + (C.reg r).lU * σ)) /
      ((C.reg r).al * (C.reg r).lT)) : Finset (ℕ × ℕ)).image
      (fun p => (r, b, (C.reg r).al * p.1 + ρ, (C.reg r).be * p.2 + σ))
  else ∅

def piece (C : Cfg m) (r b n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  if (C.reg r).kind = 0 then (if (C.bas r b).v = n then {(r, b, 0, 0)} else ∅)
  else if (C.reg r).kind = 1 then
    (if (C.bas r b).v ≤ n ∧ (C.reg r).lT ∣ (n - (C.bas r b).v) then
      {(r, b, (n - (C.bas r b).v) / (C.reg r).lT, 0)} else ∅)
  else (Finset.range (C.reg r).al).biUnion fun ρ => (Finset.range (C.reg r).be).biUnion fun σ =>
    C.sub r b n ρ σ

def Sph (C : Cfg m) (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range C.regs.length).biUnion fun r =>
    (Finset.range (C.reg r).bases.length).biUnion fun b => C.piece r b n

def vtop (C : Cfg m) (r b : ℕ) : ℕ :=
  if (C.reg r).kind ≤ 1 then (C.bas r b).v
  else (C.bas r b).v + (C.reg r).lT * ((C.reg r).al - 1) + (C.reg r).lU * ((C.reg r).be - 1)

variable {C : Cfg m}

theorem val_iff {v L s n : ℕ} (hL : 0 < L) :
    v + L * s = n ↔ v ≤ n ∧ L ∣ (n - v) ∧ s = (n - v) / L := by
  constructor
  · rintro rfl
    refine ⟨by omega, ⟨s, by omega⟩, ?_⟩
    rw [show v + L * s - v = L * s by omega, Nat.mul_div_cancel_left _ hL]
  · rintro ⟨h1, h2, rfl⟩
    rw [Nat.mul_div_cancel' h2]; omega

theorem split_val {lT lU al be v k j : ℕ} (hM : al * lT = be * lU) :
    v + lT * k + lU * j = (v + lT * (k % al) + lU * (j % be)) + al * lT * (k / al + j / be) := by
  have e1 : lT * k = lT * (k % al) + al * lT * (k / al) := by
    conv_lhs => rw [← Nat.mod_add_div k al]
    ring
  have e2 : lU * j = lU * (j % be) + al * lT * (j / be) := by
    conv_lhs => rw [← Nat.mod_add_div j be]
    rw [hM]; ring
  rw [e1, e2]; ring

theorem arith_fwd {v lT lU al be ρ σ p1 p2 n : ℕ} (hM : al * lT = be * lU) (hMp : 0 < al * lT)
    (hw : v + lT * ρ + lU * σ ≤ n ∧ al * lT ∣ n - (v + lT * ρ + lU * σ))
    (hp : p1 + p2 = (n - (v + lT * ρ + lU * σ)) / (al * lT)) :
    v + lT * (al * p1 + ρ) + lU * (be * p2 + σ) = n := by
  have h2 : lU * (be * p2) = al * lT * p2 := by rw [hM]; ring
  have e : v + lT * (al * p1 + ρ) + lU * (be * p2 + σ) =
      (v + lT * ρ + lU * σ) + al * lT * (p1 + p2) := by
    calc v + lT * (al * p1 + ρ) + lU * (be * p2 + σ)
        = (v + lT * ρ + lU * σ) + al * lT * p1 + lU * (be * p2) := by ring
      _ = (v + lT * ρ + lU * σ) + al * lT * (p1 + p2) := by rw [h2]; ring
  rw [e]
  exact (val_iff hMp).mpr ⟨hw.1, hw.2, hp⟩

theorem kind2_facts (hc : C.check = true) {r : ℕ} (h0 : ¬ (C.reg r).kind = 0) (h1 : ¬ (C.reg r).kind = 1) :
    0 < (C.reg r).lT ∧ 0 < (C.reg r).al ∧ 0 < (C.reg r).be ∧
      (C.reg r).al * (C.reg r).lT = (C.reg r).be * (C.reg r).lU ∧ C.L % ((C.reg r).al * (C.reg r).lT) = 0 := by
  obtain ⟨c1, c2⟩ := cost_parts (cost_of hc r)
  rcases c1 with h | ⟨hT, -⟩
  · exact absurd h h0
  rcases c2 with h | ⟨-, ha, hb, hM, hL⟩
  · omega
  exact ⟨hT, ha, hb, hM, hL⟩

theorem kind1_facts (hc : C.check = true) {r : ℕ} (h0 : ¬ (C.reg r).kind = 0) :
    0 < (C.reg r).lT ∧ C.L % (C.reg r).lT = 0 := by
  obtain ⟨c1, -⟩ := cost_parts (cost_of hc r)
  rcases c1 with h | h
  · exact absurd h h0
  · exact h

theorem mem_piece (hc : C.check = true) {r b n r' b' k j : ℕ} :
    (r', b', k, j) ∈ C.piece r b n ↔ r' = r ∧ b' = b ∧ (1 ≤ (C.reg r).kind ∨ k = 0) ∧
      (2 ≤ (C.reg r).kind ∨ j = 0) ∧ C.val r b k j = n := by
  unfold piece val
  by_cases h0 : (C.reg r).kind = 0
  · rw [if_pos h0]
    by_cases h1 : (C.bas r b).v = n
    · rw [if_pos h1, Finset.mem_singleton]
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨rfl, rfl, Or.inr rfl, Or.inr rfl, by simp [h1]⟩
      · rintro ⟨rfl, rfl, hk, hj, hv⟩
        have hk' : k = 0 := by omega
        have hj' : j = 0 := by omega
        exact ⟨rfl, rfl, hk', hj'⟩
    · rw [if_neg h1]
      simp only [Finset.notMem_empty, false_iff]
      rintro ⟨rfl, rfl, hk, hj, hv⟩
      have hk' : k = 0 := by omega
      have hj' : j = 0 := by omega
      subst hk' hj'
      simp at hv
      exact h1 hv
  rw [if_neg h0]
  by_cases h2 : (C.reg r).kind = 1
  · obtain ⟨hT, -⟩ := kind1_facts hc h0
    rw [if_pos h2]
    by_cases h1 : (C.bas r b).v ≤ n ∧ (C.reg r).lT ∣ (n - (C.bas r b).v)
    · rw [if_pos h1, Finset.mem_singleton]
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl, rfl, rfl⟩
        refine ⟨rfl, rfl, Or.inl (by omega), Or.inr rfl, ?_⟩
        rw [mul_zero, add_zero]
        exact (val_iff hT).mpr ⟨h1.1, h1.2, rfl⟩
      · rintro ⟨rfl, rfl, hk, hj, hv⟩
        have hj' : j = 0 := by omega
        subst hj'
        rw [mul_zero, add_zero] at hv
        exact ⟨rfl, rfl, ((val_iff hT).mp hv).2.2, rfl⟩
    · rw [if_neg h1]
      simp only [Finset.notMem_empty, false_iff]
      rintro ⟨rfl, rfl, -, hj, hv⟩
      have hj' : j = 0 := by omega
      subst hj'
      rw [mul_zero, add_zero] at hv
      have := (val_iff hT).mp hv
      exact h1 ⟨this.1, this.2.1⟩
  rw [if_neg h2]
  obtain ⟨hT, hal, hbe, hM, -⟩ := kind2_facts hc h0 h2
  have hMp : 0 < (C.reg r).al * (C.reg r).lT := Nat.mul_pos hal hT
  simp only [Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨ρ, hρ, σ, hσ, hmem⟩
    unfold sub at hmem
    split_ifs at hmem with hw
    · rw [Finset.mem_image] at hmem
      obtain ⟨⟨p1, p2⟩, hp, he⟩ := hmem
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      exact ⟨rfl, rfl, Or.inl (by omega), Or.inl (by omega), arith_fwd hM hMp hw hp⟩
    · simp at hmem
  · rintro ⟨h1, h2, -, -, hv⟩
    rw [h1, h2]
    refine ⟨k % (C.reg r).al, Nat.mod_lt _ hal, j % (C.reg r).be, Nat.mod_lt _ hbe, ?_⟩
    rw [split_val hM] at hv
    have hb := (val_iff hMp).mp hv
    unfold sub
    rw [if_pos (And.intro hb.1 hb.2.1), Finset.mem_image]
    refine ⟨(k / (C.reg r).al, j / (C.reg r).be), Finset.HasAntidiagonal.mem_antidiagonal.mpr hb.2.2, ?_⟩
    simp only [Nat.div_add_mod]

theorem mem_Sph (hc : C.check = true) {n r b k j : ℕ} :
    (r, b, k, j) ∈ C.Sph n ↔ C.Valid r b k j ∧ C.val r b k j = n := by
  unfold Sph Valid
  simp only [Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨r', hr', b', hb', h⟩
    obtain ⟨rfl, rfl, hk, hj, hv⟩ := (mem_piece hc).mp h
    exact ⟨⟨hr', hb', hk, hj⟩, hv⟩
  · rintro ⟨⟨hr, hb, hk, hj⟩, hv⟩
    exact ⟨r, hr, b, hb, (mem_piece hc).mpr ⟨rfl, rfl, hk, hj, hv⟩⟩

theorem piece_fst (hc : C.check = true) {r b n : ℕ} {c : ℕ × ℕ × ℕ × ℕ} (h : c ∈ C.piece r b n) :
    c.1 = r ∧ c.2.1 = b := by
  obtain ⟨r', b', k, j⟩ := c
  have := (mem_piece hc).mp h
  exact ⟨this.1, this.2.1⟩

theorem mem_sub {r b n ρ σ : ℕ} {c : ℕ × ℕ × ℕ × ℕ} (hρ : ρ < (C.reg r).al) (hσ : σ < (C.reg r).be)
    (h : c ∈ C.sub r b n ρ σ) : c.2.2.1 % (C.reg r).al = ρ ∧ c.2.2.2 % (C.reg r).be = σ := by
  unfold sub at h
  split_ifs at h
  · rw [Finset.mem_image] at h
    obtain ⟨p, -, rfl⟩ := h
    simp only
    constructor
    · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hρ]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hσ]
  · simp at h

theorem card_sub {r b n ρ σ : ℕ} (hal : 0 < (C.reg r).al) (hbe : 0 < (C.reg r).be) :
    (C.sub r b n ρ σ).card = gcnt ((C.reg r).al * (C.reg r).lT)
      ((C.bas r b).v + (C.reg r).lT * ρ + (C.reg r).lU * σ) n := by
  unfold sub gcnt
  split_ifs with hw
  · rw [Finset.card_image_of_injective]
    · simp
    · intro p q h
      have h1 := congrArg (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1) h
      have h2 := congrArg (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2) h
      simp only at h1 h2
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hal (Nat.add_right_cancel h1))
        (Nat.eq_of_mul_eq_mul_left hbe (Nat.add_right_cancel h2))
  · rfl

theorem lsum_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp

theorem card_piece (hc : C.check = true) (r b n : ℕ) : (C.piece r b n).card = C.pcard r b n := by
  unfold piece pcard pcB
  by_cases h0 : (C.reg r).kind = 0
  · rw [if_pos h0, if_pos h0]
    split_ifs <;> simp
  rw [if_neg h0, if_neg h0]
  by_cases h2 : (C.reg r).kind = 1
  · rw [if_pos h2, if_pos h2]
    split_ifs <;> simp
  rw [if_neg h2, if_neg h2]
  obtain ⟨-, hal, hbe, -, -⟩ := kind2_facts hc h0 h2
  rw [Finset.card_biUnion, lsum_range]
  · apply Finset.sum_congr rfl
    intro ρ hρ
    rw [Finset.mem_range] at hρ
    rw [Finset.card_biUnion, lsum_range]
    · apply Finset.sum_congr rfl
      intro σ _
      exact card_sub hal hbe
    · intro s1 hs1 s2 hs2 hne
      rw [Function.onFun, Finset.disjoint_left]
      intro c h1 h2
      have hs1' : s1 < (C.reg r).be := by simpa using hs1
      have hs2' : s2 < (C.reg r).be := by simpa using hs2
      exact hne ((mem_sub hρ hs1' h1).2.symm.trans (mem_sub hρ hs2' h2).2)
  · intro r1 hr1 r2 hr2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro c h1 h2
    have hr1' : r1 < (C.reg r).al := by simpa using hr1
    have hr2' : r2 < (C.reg r).al := by simpa using hr2
    simp only [Finset.mem_biUnion, Finset.mem_range] at h1 h2
    obtain ⟨s1, hs1, h1⟩ := h1
    obtain ⟨s2, hs2, h2⟩ := h2
    exact hne ((mem_sub hr1' hs1 h1).1.symm.trans (mem_sub hr2' hs2 h2).1)

theorem card_Sph (hc : C.check = true) (n : ℕ) : (C.Sph n).card = C.A n := by
  unfold Sph A
  rw [Finset.card_biUnion, lsum_range]
  · apply Finset.sum_congr rfl
    intro r _
    rw [Finset.card_biUnion, lsum_range]
    · apply Finset.sum_congr rfl
      intro b _
      exact card_piece hc r b n
    · intro b1 _ b2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro c h1 h2
      exact hne ((piece_fst hc h1).2.symm.trans (piece_fst hc h2).2)
  · intro r1 _ r2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro c h1 h2
    simp only [Finset.mem_biUnion] at h1 h2
    obtain ⟨b1, -, h1⟩ := h1
    obtain ⟨b2, -, h2⟩ := h2
    exact hne ((piece_fst hc h1).1.symm.trans (piece_fst hc h2).1)

theorem ball_mono (n : ℕ) : ball C.adj C.x0 n ⊆ ball C.adj C.x0 (n + 1) := by
  intro x hx
  simp only [ball, Finset.mem_union]
  exact Or.inl hx

theorem sphere_eq (hc : C.check = true) (n : ℕ) :
    ball C.adj C.x0 (n + 1) \ ball C.adj C.x0 n =
      (C.Sph (n + 1)).image (fun c => C.dec c.1 c.2.1 c.2.2.1 c.2.2.2) := by
  ext x
  rw [Finset.mem_sdiff, Finset.mem_image, ball_iff hc, ball_iff hc]
  constructor
  · rintro ⟨⟨r, b, k, j, hv, hle, rfl⟩, hn⟩
    refine ⟨(r, b, k, j), (mem_Sph hc).mpr ⟨hv, ?_⟩, rfl⟩
    by_contra hne
    exact hn ⟨r, b, k, j, hv, by omega, rfl⟩
  · rintro ⟨⟨r, b, k, j⟩, hc', rfl⟩
    obtain ⟨hv, hval⟩ := (mem_Sph hc).mp hc'
    refine ⟨⟨r, b, k, j, hv, hval.le, rfl⟩, ?_⟩
    rintro ⟨r', b', k', j', hv', hle, hd⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := dec_inj hc hv' hv hd
    omega

theorem card_step (hc : C.check = true) (n : ℕ) :
    ((ball C.adj C.x0 (n + 1)).card : ℤ) - (ball C.adj C.x0 n).card = C.A (n + 1) := by
  have h1 := Finset.card_sdiff_add_card_eq_card (ball_mono (C := C) n)
  have h2 : (ball C.adj C.x0 (n + 1) \ ball C.adj C.x0 n).card = C.A (n + 1) := by
    rw [sphere_eq hc, Finset.card_image_of_injOn, card_Sph hc]
    rintro ⟨r, b, k, j⟩ h1 ⟨r', b', k', j'⟩ h2 hd
    obtain ⟨hv, -⟩ := (mem_Sph hc).mp h1
    obtain ⟨hv', -⟩ := (mem_Sph hc).mp h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := dec_inj hc hv hv' hd
    rfl
  omega

theorem gcnt_rec {M w L n : ℕ} (hM : 0 < M) (hML : M ∣ L) (hw : w ≤ n) :
    gcnt M w (n + 2 * L) + gcnt M w n = 2 * gcnt M w (n + L) := by
  obtain ⟨c, rfl⟩ := hML
  unfold gcnt
  have e2 : n + 2 * (M * c) - w = (n - w) + M * (2 * c) := by
    rw [show M * (2 * c) = 2 * (M * c) by ring]; omega
  have e1 : n + M * c - w = (n - w) + M * c := by omega
  rw [e2, e1]
  have d2 : M ∣ (n - w) + M * (2 * c) ↔ M ∣ (n - w) := Nat.dvd_add_left (Dvd.intro _ rfl)
  have d1 : M ∣ (n - w) + M * c ↔ M ∣ (n - w) := Nat.dvd_add_left (Dvd.intro _ rfl)
  have q2 : ((n - w) + M * (2 * c)) / M = (n - w) / M + 2 * c := Nat.add_mul_div_left _ _ hM
  have q1 : ((n - w) + M * c) / M = (n - w) / M + c := Nat.add_mul_div_left _ _ hM
  have t2 : w ≤ n + 2 * (M * c) := by omega
  have t1 : w ≤ n + M * c := by omega
  simp only [d2, d1, q2, q1, t2, t1, hw, true_and]
  split_ifs <;> omega

theorem v_le_vtop (r b : ℕ) : (C.bas r b).v ≤ C.vtop r b := by
  unfold vtop; split_ifs <;> omega

theorem pcard_rec (hc : C.check = true) {r b n : ℕ} (hv : C.vtop r b < n) :
    C.pcard r b (n + 2 * C.L) + C.pcard r b n = 2 * C.pcard r b (n + C.L) := by
  have hvn : (C.bas r b).v < n := lt_of_le_of_lt (v_le_vtop r b) hv
  unfold pcard pcB
  by_cases h0 : (C.reg r).kind = 0
  · rw [if_pos h0, if_pos h0, if_pos h0]
    split_ifs <;> omega
  rw [if_neg h0, if_neg h0, if_neg h0]
  by_cases h2 : (C.reg r).kind = 1
  · rw [if_pos h2, if_pos h2, if_pos h2]
    obtain ⟨hT, hL⟩ := kind1_facts hc h0
    have hd : (C.reg r).lT ∣ C.L := Nat.dvd_of_mod_eq_zero hL
    have e2 : n + 2 * C.L - (C.bas r b).v = (n - (C.bas r b).v) + 2 * C.L := by omega
    have e1 : n + C.L - (C.bas r b).v = (n - (C.bas r b).v) + C.L := by omega
    rw [e2, e1]
    have d2 : (C.reg r).lT ∣ (n - (C.bas r b).v) + 2 * C.L ↔ (C.reg r).lT ∣ (n - (C.bas r b).v) :=
      Nat.dvd_add_left (Dvd.dvd.mul_left hd 2)
    have d1 : (C.reg r).lT ∣ (n - (C.bas r b).v) + C.L ↔ (C.reg r).lT ∣ (n - (C.bas r b).v) :=
      Nat.dvd_add_left hd
    have t2 : (C.bas r b).v ≤ n + 2 * C.L := by omega
    have t1 : (C.bas r b).v ≤ n + C.L := by omega
    have t0 : (C.bas r b).v ≤ n := by omega
    simp only [d2, d1, t2, t1, t0, true_and]
    split_ifs <;> omega
  rw [if_neg h2, if_neg h2, if_neg h2]
  obtain ⟨hT, hal, hbe, -, hL⟩ := kind2_facts hc h0 h2
  have hd : (C.reg r).al * (C.reg r).lT ∣ C.L := Nat.dvd_of_mod_eq_zero hL
  have hMp : 0 < (C.reg r).al * (C.reg r).lT := Nat.mul_pos hal hT
  have hk1 : ¬ (C.reg r).kind ≤ 1 := by omega
  unfold vtop at hv
  rw [if_neg hk1] at hv
  rw [← List.sum_map_add, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro ρ hρ
  rw [List.mem_range] at hρ
  rw [← List.sum_map_add, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro σ hσ
  rw [List.mem_range] at hσ
  apply gcnt_rec hMp hd
  have a1 : (C.reg r).lT * ρ ≤ (C.reg r).lT * ((C.reg r).al - 1) := Nat.mul_le_mul_left _ (by omega)
  have a2 : (C.reg r).lU * σ ≤ (C.reg r).lU * ((C.reg r).be - 1) := Nat.mul_le_mul_left _ (by omega)
  omega

theorem A_rec (hc : C.check = true) {V : ℕ}
    (hV : ∀ r < C.regs.length, ∀ b < (C.reg r).bases.length, C.vtop r b ≤ V) {n : ℕ}
    (hn : V < n) : C.A (n + 2 * C.L) + C.A n = 2 * C.A (n + C.L) := by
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
  exact pcard_rec hc (lt_of_le_of_lt (hV r hr b hb) hn)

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
    (List.range (C.reg r).bases.length).all (fun b => decide (C.vtop r b ≤ V)))

theorem vbound_spec {V : ℕ} (h : C.vbound V = true) :
    ∀ r < C.regs.length, ∀ b < (C.reg r).bases.length, C.vtop r b ≤ V := by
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

theorem A_of_list {N : ℕ} {Av : List ℕ} (hAv : (List.range N).map C.Af = Av) {n : ℕ} (hn : n < N) :
    C.A n = Av.getD n 0 := by
  have h3 : n < ((List.range N).map C.Af).length := by simpa using hn
  rw [← hAv, ← Af_eq, List.getD_eq_getElem _ _ h3]
  simp

theorem window_of_list {N : ℕ} {Av : List ℕ} (hAv : (List.range N).map C.Af = Av) (cs : List (ℤ × ℕ))
    (W : ℕ) (hN : ∀ p ∈ cs, W + p.2 ≤ N)
    (hw : ∀ n < W, (cs.map fun p => p.1 * (Av.getD (n + p.2) 0 : ℤ)).sum = 0) :
    ∀ n < W, (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = 0 := by
  intro n hn
  refine Eq.trans ?_ (hw n hn)
  congr 1
  apply List.map_congr_left
  intro p hp
  have hlt : n + p.2 < N := by have := hN p hp; omega
  rw [A_of_list hAv hlt]

end Cfg
end GalCert


namespace P310556
open OMA.S_oeis_a310556

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 11) := [
⟨0,0,0,0,0,[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)],0,0,0,0,0,0,0,0,0,0,0,0,1857308541234297573485476515965716572955308520699614430793477696697797096782162970937885951317446101146627709968863764748658635331360718815126657100065798584255958443888716025432327650060539018903996063119176941430315671518386731159687233,29596308962449484123961107276496341812145208426496,[⟨0,0,0,0⟩,⟨0,0,1,5⟩,⟨0,0,2,5⟩,⟨0,0,3,1⟩,⟨0,0,4,2⟩,⟨0,0,5,4⟩,⟨0,0,6,3⟩,⟨0,0,7,4⟩,⟨0,0,8,2⟩,⟨0,0,9,3⟩,⟨0,0,10,3⟩]⟩,
⟨1,-1,-1,0,0,[(1,-1,0),(-1,1,0),(-1,-1,2)],-1,-1,2,2,0,0,0,0,6,0,0,0,49702716539709052353737419702958457813049568895200551264342011656231697988582588982468801604956167235111530656592055724487545414160999615561650732790751014851544587266293989843222882740067421777121312505854716783084746460457471517278013012100622496902259592879301175119608314970883490234231874069939023131159201960249497126954168961799163259682260880256573034667948492597998667323080871361429435710848509887851382261326945048670975156391995441370231484023519004368346861015105,835263171099678251252376924904269510213251090608345635899506182205694779083935459718809533786660961,[⟨-1,-1,0,6⟩,⟨-1,-1,1,2⟩,⟨-1,-1,2,1⟩,⟨-1,-1,3,5⟩,⟨-1,-1,4,5⟩,⟨-1,-1,5,3⟩,⟨-1,-1,6,4⟩,⟨-1,-1,7,2⟩,⟨-1,-1,8,4⟩,⟨-1,-1,9,4⟩,⟨-1,-1,10,3⟩]⟩,
⟨0,0,0,0,0,[(1,2,0),(-1,-2,0),(2,-1,1),(-2,1,-5)],0,0,0,0,0,0,0,0,0,0,0,0,1927261902195433511215680007944395821991566192396733860963868826379705483383238465528373860574693306370297527451974464964852921478282423392752470297328457452867380876536217385536900813278299667757330565691078204824037063941613226448966414,29462149247501311080629932726054192245277637128333,[⟨2,-1,0,6⟩,⟨2,-1,1,5⟩,⟨2,-1,2,6⟩,⟨2,-1,3,6⟩,⟨2,-1,4,7⟩,⟨2,-1,5,5⟩,⟨2,-1,6,7⟩,⟨2,-1,7,6⟩,⟨2,-1,8,6⟩,⟨2,-1,9,5⟩,⟨2,-1,10,6⟩]⟩,
⟨1,4,-2,0,0,[(1,2,0),(-1,-2,0),(2,-1,10)],2,-1,10,10,0,0,0,0,12,0,0,0,73735426435964332432258779225776387622261005595476226946642304726060686952078503819556363503766861196205838055149597492375441117180948024701492374510298941993931408041041906149147027179056511556718717894465617198375990630022226752019281179976014520782476778362866528802926843530959949254473271957452038058406205374166884638024600336997211372430500307000094463839788798534652476236597331553938755060203487432944621951708843815298185886527243156833833699537330560521402538346098527744513714096752903604196650382401127682869884627651796922117575805351602635688311715179482454926088627606976433148743201514035623896842707320166339902857121148520952759729092120605187093192056848204527837181280055893325850658524635317101957778996110358484033641260809353312965087722155975688615109697732151436283192995777350173686126810416637978586902162934006763326257038491135000087866991807379251835999385079151596761461898780560690518567223079766005149577188622308927278,3065323650759486069328064911211863845914205504616071658132524515264718146754211969698534846133684449016526062016605513220713752423651193242795894319758162387351178792487995831159060883521896125477709,[⟨4,-2,0,12⟩,⟨4,-2,1,11⟩,⟨4,-2,2,12⟩,⟨4,-2,3,12⟩,⟨4,-2,4,13⟩,⟨4,-2,5,11⟩,⟨4,-2,6,13⟩,⟨4,-2,7,12⟩,⟨4,-2,8,12⟩,⟨4,-2,9,11⟩,⟨4,-2,10,12⟩,⟨6,-3,0,18⟩,⟨6,-3,1,17⟩,⟨6,-3,2,18⟩,⟨6,-3,3,18⟩,⟨6,-3,4,19⟩,⟨6,-3,5,17⟩,⟨6,-3,6,19⟩,⟨6,-3,7,18⟩,⟨6,-3,8,18⟩,⟨6,-3,9,17⟩,⟨6,-3,10,18⟩]⟩,
⟨0,0,0,0,0,[(0,1,0),(0,-1,0),(1,0,1),(-1,0,-3)],0,0,0,0,0,0,0,0,0,0,0,0,1265137508012690079782780231820664610757567593584415336778179829845646899274409842796127121416098408884951620431229045602232264598628029887380673529722249325508488657525861861405686959810617597060271075823344466051078212080988577364815725481466346989929690449052521870961582292220501929722192593115064367242993901135002852003256304526827179272396243545372633289315659273816026586032190399244355007856169016462839914167663176276695536743775631942398858803563170747572958735176377665758436706016729382286269654923590431226076682581031898619697193945450939143041488521457737357414425372930813533896153376303056951640772692796130131671579146459736717182046795539560575728962495649091099181440816240659527995904869531723,66944779262025073747934944961685553271466070132414015241668960105594796729841614145910562809816393352245845871480717096543827721453882941546835230795,[⟨1,0,0,3⟩,⟨1,0,1,6⟩,⟨1,0,2,7⟩,⟨1,0,3,3⟩,⟨1,0,4,4⟩,⟨1,0,5,5⟩,⟨1,0,6,5⟩,⟨1,0,7,6⟩,⟨1,0,8,4⟩,⟨1,0,9,4⟩,⟨1,0,10,5⟩,⟨2,0,0,5⟩,⟨2,0,1,8⟩,⟨2,0,2,9⟩,⟨2,0,3,5⟩,⟨2,0,4,6⟩,⟨2,0,5,7⟩,⟨2,0,6,7⟩,⟨2,0,7,8⟩,⟨2,0,8,6⟩,⟨2,0,9,6⟩,⟨2,0,10,7⟩,⟨3,0,0,7⟩,⟨3,0,1,10⟩,⟨3,0,2,11⟩,⟨3,0,3,7⟩,⟨3,0,4,8⟩,⟨3,0,5,9⟩,⟨3,0,6,9⟩,⟨3,0,7,10⟩,⟨3,0,8,8⟩,⟨3,0,9,8⟩,⟨3,0,10,9⟩]⟩,
⟨1,3,0,0,0,[(0,1,0),(0,-1,0),(1,0,4)],1,0,4,3,0,0,0,0,6,0,0,0,22343601222677962758617500659212084812425758108100059529996663193495078148764340965019003220425136460107146513165581443764775773993094372153092360489139021537687021688514715593701184478207024636202367306045994429698004041756115714495742024145363671451645177045334009195635556982186912093100695260455481980390555030840388867899273668421092903081097874458483238099368556285583805364835379223564465026472262096584415667148782312325726989056417876845174086715151285649919821728560211207482130093805265085546897853072204931210525011060231518725826843498289795896026467785392204007398266447875236491815728555530959400229830119616229400426076126421814681096720781464213825156081557777792728430531527750139448266736495475200354260960711780293558862368309301998104357625740087662456127971775070520231087530577086549967614669892664540048230321919806755685923638826535205004495425261721381183020111565893825275346330886250026465906721869214427407250035166604084796549562685745494845088845081028729471006544724078513935669423374897285512988941134125918373861742498844991715407005673790897422718030486564515209709371843561913011966655382934300450047538649654096939534510589752063490966037697883429818407208749457015071577860086282103563917412867418856447405951118946140094249067791564849725146743266127971414644770758415673061834666386851166688189494435609228834792967804221947755857883403569943472322904043794346642349764092338923625665073231,6848336264588791668956247355647373451523162628497982016492336278585658101096931081829294970754412345475036747211305346729354116520194052990123072531127481811540430973537140810530012481095763112750949787087623839089050142811060817975483289046621492924754759905833847370567478879366498618290221924431,[⟨4,0,0,9⟩,⟨4,0,1,12⟩,⟨4,0,2,13⟩,⟨4,0,3,9⟩,⟨4,0,4,10⟩,⟨4,0,5,11⟩,⟨4,0,6,11⟩,⟨4,0,7,12⟩,⟨4,0,8,10⟩,⟨4,0,9,10⟩,⟨4,0,10,11⟩,⟨5,0,0,11⟩,⟨5,0,1,14⟩,⟨5,0,2,15⟩,⟨5,0,3,11⟩,⟨5,0,4,12⟩,⟨5,0,5,13⟩,⟨5,0,6,13⟩,⟨5,0,7,14⟩,⟨5,0,8,12⟩,⟨5,0,9,12⟩,⟨5,0,10,13⟩,⟨6,0,0,13⟩,⟨6,0,1,16⟩,⟨6,0,2,17⟩,⟨6,0,3,13⟩,⟨6,0,4,14⟩,⟨6,0,5,15⟩,⟨6,0,6,15⟩,⟨6,0,7,16⟩,⟨6,0,8,14⟩,⟨6,0,9,14⟩,⟨6,0,10,15⟩]⟩,
⟨1,1,1,0,0,[(-1,1,0),(1,-1,0),(1,1,2)],1,1,2,2,0,0,0,0,6,0,0,0,50862487956980058062798846003676948395618459717581980487875392271827766122244777874288262937681235441403675536013177255125818728266164519538455787823087347322241415725271600871344471250804232223807068656319413189085850064588073772258394758722626492182052095505475115656116742301151732062317309047981065034794578650622997614867335720211398690329618411260468140022026297187398008955985054946120061026607535235595894983303055577892956932891788913177352469670098873732578530320448,1384562350332571841442254590675742839832967844511388359550728539421171589472641518981886239398117440,[⟨1,1,0,6⟩,⟨1,1,1,11⟩,⟨1,1,2,11⟩,⟨1,1,3,7⟩,⟨1,1,4,8⟩,⟨1,1,5,10⟩,⟨1,1,6,9⟩,⟨1,1,7,10⟩,⟨1,1,8,8⟩,⟨1,1,9,9⟩,⟨1,1,10,9⟩]⟩,
⟨0,0,0,0,0,[(-1,-2,0),(1,2,0),(-2,1,1),(2,-1,-5)],0,0,0,0,0,0,0,0,0,0,0,0,4203832516652327460902546442848467503017107840044431762923624317243778904052597604519573317446369985858225229684450131737217179797194766429469447688898270539935334625451655165331829292862676385746698109419958370599591684964029585145426697,11976952137552039784354598013651793141620205142409,[⟨-2,1,0,6⟩,⟨-2,1,1,11⟩,⟨-2,1,2,11⟩,⟨-2,1,3,7⟩,⟨-2,1,4,7⟩,⟨-2,1,5,10⟩,⟨-2,1,6,8⟩,⟨-2,1,7,10⟩,⟨-2,1,8,8⟩,⟨-2,1,9,9⟩,⟨-2,1,10,9⟩]⟩,
⟨1,-4,2,0,0,[(-1,-2,0),(1,2,0),(-2,1,10)],-2,1,10,10,0,0,0,0,12,0,0,0,74297434260073020425208537339634636514116703295286708063179075669785335342836906696705171787655834811507663419974924282511815950670633178758220314822590617242356923607925772625288355290716932098248727427484788902420092440637021919033641769311360177280744188076652413558977433336564182051240721509402490417875246786167464754460818798755422070492075498456791535342668070516503062611813564007264173117217595367169408452436627568076257225847659680031787355089992343326366868981843436931462620180931652190988214172898091049982942298602157171394934482525926023546819391857214785398561908887099221904514436102173711557140111660851199331870888473233817640820009073451764983504604051345081444764757766818586955675058523621610620675729540833460969440112214162185951308017777265288851256887559422201646309015027414200370409975960830295319992299712393330068651951329200843188807057949977902664200152855766545293495160124969718577060879130705962940027044943307973401,1276646346163229428438841874372391808587248821931036657652265022180809267694944558822639788090921412698181048388426960023693968086042902625167005592065856320942347163748865425605977106553792011976759,[⟨-4,2,0,12⟩,⟨-4,2,1,17⟩,⟨-4,2,2,17⟩,⟨-4,2,3,13⟩,⟨-4,2,4,13⟩,⟨-4,2,5,16⟩,⟨-4,2,6,14⟩,⟨-4,2,7,16⟩,⟨-4,2,8,14⟩,⟨-4,2,9,15⟩,⟨-4,2,10,15⟩,⟨-6,3,0,18⟩,⟨-6,3,1,23⟩,⟨-6,3,2,23⟩,⟨-6,3,3,19⟩,⟨-6,3,4,19⟩,⟨-6,3,5,22⟩,⟨-6,3,6,20⟩,⟨-6,3,7,22⟩,⟨-6,3,8,20⟩,⟨-6,3,9,21⟩,⟨-6,3,10,21⟩]⟩,
⟨0,0,0,0,0,[(0,-1,0),(0,1,0),(-1,0,1),(1,0,-4)],0,0,0,0,0,0,0,0,0,0,0,0,112523625681594879435628878045756187521035729669259769269467953738401223123707577803526743819982928780130294110145153187971993257104112868411704859290417873074501577445512385345635962620075833811923567220038656731157158441636621115067889227324746260631811436365644183674851162350068243683032221185861532755883959838170789225405519876338432068719573212163502916283048985905070392174087264395907765171873565338384520916043642603230955085909639011525866613233131874824446226742036771220917476604159162090059328989016457623368236255836064017225902747433189709186739322951563515360349016608111253956748378366743691923005309462304395757752998948317305173010132011876214525377668293797651890929467455275874743321332824712087897469782617575994613625108216280821801830929025321807198202415469177291808998641640513802805729006835322786404685080423747994986496156010591015859657601426267025811284560525819219178741397053408441556788656127180221901453010724244590683,1379614930721798463837177129758453211581591404073869296113632600768501114827778452126455320670382743479998207815047319519804500649186840672447614754272277050184234541082275603874119292076723369459745,[⟨-1,0,0,3⟩,⟨-1,0,1,5⟩,⟨-1,0,2,5⟩,⟨-1,0,3,2⟩,⟨-1,0,4,1⟩,⟨-1,0,5,4⟩,⟨-1,0,6,2⟩,⟨-1,0,7,4⟩,⟨-1,0,8,2⟩,⟨-1,0,9,3⟩,⟨-1,0,10,3⟩,⟨-2,0,0,5⟩,⟨-2,0,1,5⟩,⟨-2,0,2,5⟩,⟨-2,0,3,4⟩,⟨-2,0,4,3⟩,⟨-2,0,5,5⟩,⟨-2,0,6,3⟩,⟨-2,0,7,4⟩,⟨-2,0,8,4⟩,⟨-2,0,9,5⟩,⟨-2,0,10,4⟩,⟨-3,0,0,7⟩,⟨-3,0,1,7⟩,⟨-3,0,2,6⟩,⟨-3,0,3,6⟩,⟨-3,0,4,5⟩,⟨-3,0,5,7⟩,⟨-3,0,6,5⟩,⟨-3,0,7,6⟩,⟨-3,0,8,6⟩,⟨-3,0,9,7⟩,⟨-3,0,10,6⟩,⟨-4,0,0,9⟩,⟨-4,0,1,9⟩,⟨-4,0,2,8⟩,⟨-4,0,3,8⟩,⟨-4,0,4,7⟩,⟨-4,0,5,9⟩,⟨-4,0,6,7⟩,⟨-4,0,7,8⟩,⟨-4,0,8,8⟩,⟨-4,0,9,9⟩,⟨-4,0,10,8⟩]⟩,
⟨1,-3,0,0,0,[(0,-1,0),(0,1,0),(-1,0,5)],-1,0,5,3,0,0,0,0,6,0,0,0,49567710524178091384032153618004709734295904991040618135429498509257668471607244737403070409660709535974150347066083626357828165938870848611812449544185068956337323159140822557738895245264924711931122885090675063806697903276395444385974764819499699171473116989787135641588273104763459725382911109878234609798572503780215409808953554561582785720094450374886339109327592401831098433099025585769815234190373746015608550538399686448755746939427330428747918420684372448178859354609207788072557738346298845499465639142229940322639877088886903469661510089214078127108081895291081936288473399080351644947779610894161248074986142825079507820462589939247783459568118309594600298093668760517813821010623705739290072716546261009530867947069470961047527467355584311207822864519130462641572298281508630133845119299529965592910370546239932912127774802153152784744423841857004146336813188241799019888337918995990870869736616953042022709671510415778062164859769821252074159225356726451427656939952766172991348181346255391539399512957197462756141282403816967452910784217601897845431774363362727735858933837112126147029937262309624208857025776398619729528500749243561951486916589972495256387952843731845285266615116794103160935791684774703426485142460796342489352012838573833429510878959815538774266908844110257425950854272129835997939903740524152364279259162188574426922711664864992728097623550603226895225422281956876316514740642503511840763527964,2905393489811672446511426365679047576320547292988831669370906177936249705858019002237757009808561980740153724799265660404142191758999773661642681212764678135379484286685344750659963188901548587390057732427750429721896782775167035665666182890596507734100473423571550807169222740487397709801806774332,[⟨-5,0,0,11⟩,⟨-5,0,1,11⟩,⟨-5,0,2,10⟩,⟨-5,0,3,10⟩,⟨-5,0,4,9⟩,⟨-5,0,5,11⟩,⟨-5,0,6,9⟩,⟨-5,0,7,10⟩,⟨-5,0,8,10⟩,⟨-5,0,9,11⟩,⟨-5,0,10,10⟩,⟨-6,0,0,13⟩,⟨-6,0,1,13⟩,⟨-6,0,2,12⟩,⟨-6,0,3,12⟩,⟨-6,0,4,11⟩,⟨-6,0,5,13⟩,⟨-6,0,6,11⟩,⟨-6,0,7,12⟩,⟨-6,0,8,12⟩,⟨-6,0,9,13⟩,⟨-6,0,10,12⟩,⟨-7,0,0,15⟩,⟨-7,0,1,15⟩,⟨-7,0,2,14⟩,⟨-7,0,3,14⟩,⟨-7,0,4,13⟩,⟨-7,0,5,15⟩,⟨-7,0,6,13⟩,⟨-7,0,7,14⟩,⟨-7,0,8,14⟩,⟨-7,0,9,15⟩,⟨-7,0,10,14⟩]⟩,
⟨0,0,0,0,0,[(-2,-4,1),(1,-1,1),(2,4,-4),(-1,1,-1)],0,0,0,0,0,0,0,0,0,0,0,0,1914557650058264485385529392634217715629062860622156745381728822292655401284390598614700090169139078297607824585285868500396607090001674997012327752800968373831399732805142204496491768322664536402219451695679154389167169243778372984115276,29474993954186896915634296731467496397417771708545,[⟨0,-1,0,6⟩,⟨0,-1,1,1⟩,⟨0,-1,2,2⟩,⟨0,-1,3,5⟩,⟨0,-1,4,5⟩,⟨0,-1,5,2⟩,⟨0,-1,6,4⟩,⟨0,-1,7,2⟩,⟨0,-1,8,4⟩,⟨0,-1,9,3⟩,⟨0,-1,10,3⟩]⟩,
⟨1,-1,-1,0,0,[(-2,-4,5),(1,-1,1),(-1,1,-1)],-2,-4,5,6,0,0,0,0,6,0,0,0,50034108780827833985671414463501168924222356228794604378398608811835228152995490895156744921615016488799325215121082710286649418002268823804736583841096729394870464638023011329325195466567724807789271708934116308873014542366801276732484608953958380479799355921944735511183873774960149646505704784740764244392920910197896814477619120890797773930231269827046128230689348829693952540930984215138615424016511030466988598878695828550179542827459905379089234759768768857397394718796,1378554703461614586665189168970852488085463787260312356948340073431204052759914348540946919683305601,[⟨-1,-2,0,12⟩,⟨-1,-2,1,7⟩,⟨-1,-2,2,7⟩,⟨-1,-2,3,11⟩,⟨-1,-2,4,11⟩,⟨-1,-2,5,8⟩,⟨-1,-2,6,10⟩,⟨-1,-2,7,8⟩,⟨-1,-2,8,10⟩,⟨-1,-2,9,9⟩,⟨-1,-2,10,9⟩]⟩,
⟨1,4,-2,0,0,[(1,-1,2),(-2,-4,1),(2,4,-4)],1,-1,2,6,0,0,0,0,12,0,0,0,15572746258972810614091277533163432343404692634543025051037839759636486719591185556096080883768758277318429068522961598237659800520835039945605305828669734740605892203074276644556276962723164774510898463226488155584702826438504305790246732783774087742276491044829650737586188993588313024284064065513827592257074999122206831389257776966458642208624631224229683682662199611321953333804789764723337886681435577586476979678527382944844835721703002036777725523916823812971659523483644850584773539793712935199176062662662044697073330808694875372052829180738381685836989131952763799005153655610035429098170790933860822742697743282436861586144478004607610893956078364662180494395859046813468338865484355370013226521382496318919043634123135803836951961066553562442617726045492387023095845898934788641914451065989919725050898842150444169437727601591443735819179912452557351584947489278609695004285310184365280266202009015026360280151189108614830936428154673098672844223437411034415684104669416156218176270410344957948166545050278691459242509592870011291995336727036936168372373589741965471377787293066696208940591138077819582318802775043436615938916798314560512728636542095673043107394351062128148192493341635201986380864067311372412799074304690559661685492097975995525018266914042321054585215477472205026298190716663711605387092991207265678086961807203961209158006049524164655179041913020184290331122390294112678090419996173940280235597765659247416647940962531222375666422722327276783490389020120403206803977005510193310470876006695659526732492326204278090066391978853550949124857532109312565001614878879679363619191126578514784078198589940080565626808170897344003149608629289772657062546940063902565846079867936720137560740966030013693876124542318540070437324176381531155831531416540273710457159462096013621855709267323371733743244735770848083054601960186551300067534927589831483751532733097915495819585810902343758,15163428716129391812336213386640115253548728687915376306116116583260686472444104942724087782768200124791757630120832487682477040562160962628599658726376027900735245926912937503941750624973668873605350852081202573205746740159935637296417677472685319598340708000248792809499700785032738298600165093020086120443986384959841785323560522102936570223760020891125993557012359185354454857637565950540034187,[⟨1,-1,0,6⟩,⟨1,-1,1,3⟩,⟨1,-1,2,4⟩,⟨1,-1,3,5⟩,⟨1,-1,4,5⟩,⟨1,-1,5,3⟩,⟨1,-1,6,5⟩,⟨1,-1,7,4⟩,⟨1,-1,8,4⟩,⟨1,-1,9,3⟩,⟨1,-1,10,4⟩,⟨2,-2,0,12⟩,⟨2,-2,1,7⟩,⟨2,-2,2,8⟩,⟨2,-2,3,11⟩,⟨2,-2,4,11⟩,⟨2,-2,5,8⟩,⟨2,-2,6,10⟩,⟨2,-2,7,8⟩,⟨2,-2,8,10⟩,⟨2,-2,9,9⟩,⟨2,-2,10,9⟩,⟨3,-2,0,12⟩,⟨3,-2,1,9⟩,⟨3,-2,2,10⟩,⟨3,-2,3,11⟩,⟨3,-2,4,11⟩,⟨3,-2,5,9⟩,⟨3,-2,6,11⟩,⟨3,-2,7,10⟩,⟨3,-2,8,10⟩,⟨3,-2,9,9⟩,⟨3,-2,10,10⟩,⟨4,-3,0,18⟩,⟨4,-3,1,13⟩,⟨4,-3,2,14⟩,⟨4,-3,3,17⟩,⟨4,-3,4,17⟩,⟨4,-3,5,14⟩,⟨4,-3,6,16⟩,⟨4,-3,7,14⟩,⟨4,-3,8,16⟩,⟨4,-3,9,15⟩,⟨4,-3,10,15⟩]⟩,
⟨2,-1,-1,4,-2,[(-2,-4,5),(1,-1,2)],-2,-4,5,6,1,-1,2,6,6,12,2,1,3970798985035280342333346090449833141549229396147684286016537406319912180852659194750710589681367508409373798243547284104695400722310174390510355110468418601963971960540344282699735915391072963711499813348948550893261572460053358041064186596311215937394450312267914397468972804494359302314242208857387491147514415861211772655495192626219685134395878949874169451802460606992145623600041104492385858150279343386883164256691750220353316329878124558470665652656767377523055799298786314441436294685538566612587887655309711605826254591446880200207017162412005061393866559777383898501892729456163223996567296258467955361039955848047413518716702878202116217635780186829786040571738242503347679632531453907385661215030615214837629610171569646194664519443764252003275182396752809532612169135145412367395440533142196276461312849283934900463276925322998849715012316491918564521559066317213401754342442781997282511960508462287038910216325671789570421990332201816046771196922484487433362228635722938839050420104540651718009066858241988993678089599166909119171974024171061531154867651454529563600151109971045300031546586963656427106931481756633865400684486347790794676315319134132762268946268992530996827243598851274144559446773997523463028987568573416203392194964102528340630040234171224923094766550899350633823336409552279707407588408155235705797245533112869059039097118305343643352348118162271336564325699930632101683554928848296304261045175185020801058129534726394034121553969472902590137356547509630791959568988296957274351096627140651937017853072884245514445828649228040408353301810663573670365805584350780632404340687733450910543203125891462651732017893422613748209888545488678011768522917122348716819848537753784344388589425415776957919361449116757669468360589346527669664449099655672568746667061220832718284358505429620010277159399104400876610233120188630881349716469811382841553798468669219619299497848667309987948876282122046113351357728079058749375212971116975563693690210679738717305203721852068826534580571565728150944598003895184896161684494533329582875886135672661311109096862781604693739863735474137824914101978738110700277038570075198485065553112466903664364119795406512504975182238842622251408629809649753652739435525393277038070914733941858282721562023185247320623447507059924971738495716068671186146892166645489042723003417649143274435123212830833827930209511333272964563793663008168858350494314325223565539781700709959506916991281862809521988756204168696929308463223386752338176921446792771490804729114682513395769290099545101799075734583661627520456366007214832302346326031404213499005170806825941957810344285301751662586313404869092044093002866181527294246084918386208449971455901293046908269289609545303250729232624515402478733156497407480367718740531731550516552716007683876215083385303224299295529874802322719125009548963294905099690160289990334742161434115837543230193350286153031404747541874568895942960412860027958341684476613430542205925717866433088126872695282180081493471216599131338920123006847641942777056576052775573944518317452982426006466396904251218240430039162314795802247914306328826062207450170237104573030439352780656420861709497811716258526781256837551342880913397430322116608808832851532490680799198799106782187064613663550635280917120598793672277686924497988965571685786584247189779775260031857951402310263903858861657514694752254868312868687088507562321806765761192285717725557003131916848399971149272857945559730133669459200257373032226846016373386873504243714526761421321602592446014188147042778730201900105384841688329931004863559482827151466470723944385364678344103354325334626898360299811714595290836970290549860159631845654836587713539344098669356195513664965126077647998236947010022659355004216962522778688534641023050235699581409374875315340831049975409254694229576135473878755394166698442183597327527772863527100802799334973489565873978456344940920085735145222317237773848340162114302306453030090005564772894032636491077804682238079159776126529000501806366967393280750131383006743513602942982661798190848448127923984789593644569842531748823952791077502419465978853407551011735054146941854849081041160959611919465915570082841502753357974723294494773301957954898467575007802854729462642239274377421192386957228631694222480104048982509154786272085523951638731952201460185784167080161439782100391918015002936208199260639208100103209627024721042538943150170614208052019423451716635706223485972949026303910925403471541656511648495953971302995470151542914769398547034132278283371231824280269435136400318213301519694397163261239600299784171208508647844587244006189630947808572757959188479646175454391535408949915224514733139757730980498174946360679384940738161309567017198536175359682048971245564531563498533866639112122321554468971066435429030280405773620700960728384032645343607062809178837197074843559246091301503782674281051111232812214682473214653535938530018668494194243978841956666436786790045969926288179350360985044587418073861238791572131525264149336281247226618388174355771176709636949971640318036215810008343130342455500862114448821840103348777507543372108462037654434046348553822835561654634787122553378803127390596654649420709570373635311243582791386743229275891753208081762861833803466679616161939708170965373781237742438121422717245661506792111307741455346599284958035759859027740838051888381513521256546831311634241100175093630440499739283151425161495346109604318213514352400649324898396253713371529211118621881499358276820266290646601402553022716517673874841185043232904766045958763613214527187440659663966082570686354819570956674535036735269181045989920507098365714243927594603469058733951075777575373420480024356502199220720647728715659126182761292743135746090019905614,8200975525606310406231748399965461708488822355168015444507722969316482044574795835097431073143720154474519667166511711280875144650029535764159965944030982617708634361830490984547047099570530625485921309610821547885623813583098240368158086296282858147152054590561658887273786534821685658883929269879903213481149825061985409347021361310515785795497838397044310751843362234184938795959458945711826973125000302561076092288835450262248603377397887280520286830995924561417401691010552693831747578496687930008218341396448086875789550505005060843653295924698711683281135752170144058065337837853516678382651148843324771723896815127966770661995107283059164805403329401650187099692191314768452218982626892917482059481342560884571174835854872509302800139336410388628642987029924742083839125305534273033063524727127109732851229280353119703881980985688507605520544688282171549965482792073888966687416353779179270056238878077094896593897474095711813063572103298834695927077244328145039055245536124840999473592963913145157963105126564566654433529314533156389944076778586978010036981115263933130049957028998778069641895188189891279042702508439027890762626302149107068427825757519057740462368622841642017501324,[⟨0,-2,0,12⟩,⟨0,-2,1,7⟩,⟨0,-2,2,7⟩,⟨0,-2,3,11⟩,⟨0,-2,4,11⟩,⟨0,-2,5,8⟩,⟨0,-2,6,10⟩,⟨0,-2,7,8⟩,⟨0,-2,8,10⟩,⟨0,-2,9,9⟩,⟨0,-2,10,9⟩,⟨1,-3,0,18⟩,⟨1,-3,1,13⟩,⟨1,-3,2,13⟩,⟨1,-3,3,17⟩,⟨1,-3,4,17⟩,⟨1,-3,5,14⟩,⟨1,-3,6,16⟩,⟨1,-3,7,14⟩,⟨1,-3,8,16⟩,⟨1,-3,9,15⟩,⟨1,-3,10,15⟩,⟨1,-2,0,12⟩,⟨1,-2,1,7⟩,⟨1,-2,2,7⟩,⟨1,-2,3,11⟩,⟨1,-2,4,11⟩,⟨1,-2,5,8⟩,⟨1,-2,6,10⟩,⟨1,-2,7,8⟩,⟨1,-2,8,10⟩,⟨1,-2,9,9⟩,⟨1,-2,10,9⟩,⟨2,-3,0,18⟩,⟨2,-3,1,13⟩,⟨2,-3,2,13⟩,⟨2,-3,3,17⟩,⟨2,-3,4,17⟩,⟨2,-3,5,14⟩,⟨2,-3,6,16⟩,⟨2,-3,7,14⟩,⟨2,-3,8,16⟩,⟨2,-3,9,15⟩,⟨2,-3,10,15⟩,⟨3,-4,0,24⟩,⟨3,-4,1,19⟩,⟨3,-4,2,19⟩,⟨3,-4,3,23⟩,⟨3,-4,4,23⟩,⟨3,-4,5,20⟩,⟨3,-4,6,22⟩,⟨3,-4,7,20⟩,⟨3,-4,8,22⟩,⟨3,-4,9,21⟩,⟨3,-4,10,21⟩,⟨3,-3,0,18⟩,⟨3,-3,1,13⟩,⟨3,-3,2,13⟩,⟨3,-3,3,17⟩,⟨3,-3,4,17⟩,⟨3,-3,5,14⟩,⟨3,-3,6,16⟩,⟨3,-3,7,14⟩,⟨3,-3,8,16⟩,⟨3,-3,9,15⟩,⟨3,-3,10,15⟩]⟩,
⟨0,0,0,0,0,[(0,-3,1),(2,4,1),(0,3,-3),(-2,-4,-2)],0,0,0,0,0,0,0,0,0,0,0,0,1940000318071389692475272416866212688105369177315794107647734810935729650721484239218434565000471236784228304365554634560078476804518143355754413084036700650925738257135932205336915990357519071510134053489524152886320578082820175404999085,29480702988374294953807442312524524606677084876930,[⟨3,-1,0,8⟩,⟨3,-1,1,7⟩,⟨3,-1,2,8⟩,⟨3,-1,3,8⟩,⟨3,-1,4,9⟩,⟨3,-1,5,7⟩,⟨3,-1,6,9⟩,⟨3,-1,7,8⟩,⟨3,-1,8,8⟩,⟨3,-1,9,7⟩,⟨3,-1,10,8⟩]⟩,
⟨1,4,-2,0,0,[(0,-3,4),(2,4,1),(-2,-4,-2)],0,-3,4,6,0,0,0,0,12,0,0,0,113525578098276970234481649082272783432473033632988994646249628061113283678115418621299705297995926569264235278186725253231367628343306177819195617706372909237355268449387834624182053909998693621028404808519323220008643300819378263718268689775829857934330467482957479498971978505439556033683494360430349904023330198900731405462417464313360991801685620571063515545156049536340301955967298552258437236207881054922966747852866357826751744049603162580087607009984074932537928208891635570136054866956151931365624350404405807788732554206378143403354795483410834249118133011991719717664438571551510240892351199055132571406427285980463759723778239655611715021132711156454732968769121548397608763292644727968422478218502053021327119912753393353243319060716200586947763458972793391076430245534850733018255872644079734429170522781239332887791192143351670423627128222692838891395119584271966951707826551035230261428911216134153830897990760602689196281487266022872173,3067221684024529918670522889872309292760611169068956157369477390825387795532557076976080838867188216257156749381392025883024755240162866347190000157073664156228958723781470283033603495260846622355587,[⟨5,-2,0,14⟩,⟨5,-2,1,13⟩,⟨5,-2,2,14⟩,⟨5,-2,3,14⟩,⟨5,-2,4,15⟩,⟨5,-2,5,13⟩,⟨5,-2,6,15⟩,⟨5,-2,7,14⟩,⟨5,-2,8,14⟩,⟨5,-2,9,13⟩,⟨5,-2,10,14⟩,⟨7,-3,0,20⟩,⟨7,-3,1,19⟩,⟨7,-3,2,20⟩,⟨7,-3,3,20⟩,⟨7,-3,4,21⟩,⟨7,-3,5,19⟩,⟨7,-3,6,21⟩,⟨7,-3,7,20⟩,⟨7,-3,8,20⟩,⟨7,-3,9,19⟩,⟨7,-3,10,20⟩]⟩,
⟨1,3,0,0,0,[(2,4,3),(0,-3,1),(0,3,-3)],2,4,3,6,0,0,0,0,6,0,0,0,23258697387432817519439503699940117225495998773184326678826321987482580948626579853627578355179960213387123009408391191515503337331438048998510564846179664877415326232402664158978897151906614270782124296109450623063919309542440985394160144951646794432189585849275132029235736517838062041631391166134291207547435668347847207897295295970793309279627318797295625939540682120313790137556350563366622417294252872986496036349818291625541464709626728559891333125656323223398232794453951924343467565200924482286383605035599515109503071341797960714541822235071165581139679820296641403704504771817050899626050904248039142301361113353139431399062622517630779592929861844579739168076542666362162070666818876490617337564539389660657303802118596214181463952432550825560347702699656477978416851016222777634114263846610181492661871517751935696925918578405294154756595447679149591600067906560062907725292874254921939777802185396591334877389239414145881249891057467670024482482996878213760233540613369198520202098248931954985072655660773811352944852240373447892429580340508431932564060756303493106161145083852730024357003754852469926869486537051584221972760764001295648641857468173574019076559457360158350523673952006045368329767623576010279983597607564106904036506491070412058209254877739136162698981566099546741436856195008756026489959460687161103765060735014309875663485201039813230189813957805575958665463650646590617626527595750770809705407245,6821511352235354225230952454320098634564260221561987763184250531697362037690333221151061580480936896634060310866062655601365815048720713414260104915611129443874925806858473910450689788900274569676230438441451609801080095490906423088177670166655107585486057237726765798427132644197838651379595915407,[⟨4,-1,0,10⟩,⟨4,-1,1,9⟩,⟨4,-1,2,10⟩,⟨4,-1,3,10⟩,⟨4,-1,4,11⟩,⟨4,-1,5,9⟩,⟨4,-1,6,11⟩,⟨4,-1,7,10⟩,⟨4,-1,8,10⟩,⟨4,-1,9,9⟩,⟨4,-1,10,10⟩,⟨5,-1,0,12⟩,⟨5,-1,1,11⟩,⟨5,-1,2,12⟩,⟨5,-1,3,12⟩,⟨5,-1,4,13⟩,⟨5,-1,5,11⟩,⟨5,-1,6,13⟩,⟨5,-1,7,12⟩,⟨5,-1,8,12⟩,⟨5,-1,9,11⟩,⟨5,-1,10,12⟩,⟨6,-1,0,14⟩,⟨6,-1,1,13⟩,⟨6,-1,2,14⟩,⟨6,-1,3,14⟩,⟨6,-1,4,15⟩,⟨6,-1,5,13⟩,⟨6,-1,6,15⟩,⟨6,-1,7,14⟩,⟨6,-1,8,14⟩,⟨6,-1,9,13⟩,⟨6,-1,10,14⟩]⟩,
⟨2,4,-2,3,0,[(0,-3,4),(2,4,3)],0,-3,4,6,2,4,3,6,12,6,1,2,2345443894591432439853351989419820377897190792533882822981098715794603193984289923280825102928618328195447170165886552904807790224826932182367989798353143084098327510965230273394388897004607927137657017601394814306352149158598900948387776640106670997836935204351063934961903476311394834131775756460245900198801998875624306636645571149364649338244229657323500737300167096744869588529073984088422789236836568655655939713005970173063188431190180326096840771036941409285236396517747617324867428780544528405757550732317228319968006864857237264586166572502427267434672011797209493314255208385943570235051317147258723972117188922327580253805025705042982164605245727664951128291570429504176366339066461604532779021805341208874319546185493450496296691742647859868128402209685901367401042709240725356133283166228735909279895480576261654566517859931164603282704688811267489810136273558977345374787799116436893930346423050621583290560148019762164619905253657450311822036139187799156608788147603955849906142332420492718934222083505449561382232032667495533015392550472912976660895550129396749147917506555540038821264747741815751166356347089298899649045404386780224309659931656064025018235262333891651786445317893754594608448329128013238277336261500833688952630384606717873776815978113540314142720073853091159836518639898007676849586975523203156801938568292554900367240793677153604379073715982722872065446806105785836706693710043231093663941569346344622610151888576791250231265900344454194306212460943454378290987966858836369005192311101967821108491883393641913684460936532074152677897194058836159730269685002513303711777739607693256065921435739324956723283251883268012682332724149608345986884923778090928227460043214664056380882263743902574506204029505881306391238371967679142086037344686709874735673048564756765318535193121791433227216990367500520870650745743559450793589599091511242239839419527449692300418328822060117023256004989418908251246696784428352269506841681835204139095216207452836041820026641319380130631277131497056381943094161398598552464533711813635293954917344326009457265944182918977442625550208420138829990814908810274969626391635888711311125235713512429110398593531332792695618806510318763064100152032841513331790414570573363484619091074081580473199000144314289725847630162317951549760826114239878614386388378706470855491326536203856999814813677509995645748214446115332271701304704549044673114426452726745913698279823432557284721050612350831683770244824522379055145982727948302154804465006996396294649342590663214923151054685196849678924174633018157122949148048371279918063335996438870603384740439434345830584266359526200682857655999677163181723346059685211790971340293277318882890223413163392994305616890452268679177304977020481328642405651490030773589452215686396732781035284892986270012237820268278541817418501372415543839482319973352881629841426165531890102524479813499935967089886564363795284506846586894019944454094620232596935332308249149297377889750758977500452654682346063294306590793681527536095071631994795949061461376275948926563106586335218966783314652776780521334377997408460128972650207712037859287259479602266023375185146245273034475990570920946655794307229393561242705409587264810670773034480646272341663077027448447764370263715466686467617751473080064296315372719313335121054412252475531227692881317648534453595506292502452694083528468854800661738432071863932522619150556730005663482456466804370400732673881065426038960287516209028764365360498233011044800291689101294240457827358397441967970566457971317428252541323454739537244779803143608942317319728035671796755009414895211798080721923074786209319868868507300444229196680029818467209533560254952990227426836406648218740776655130503508268398782381605442425275013925986463978843672361722225653241342990740390210887054416042679996062189112766011358520598963510591332913991874916958399445752159877531315666821473948508115104436379275819638711547288721928360695511943930702430399097259305772752647068833390968757958627601840767222223267968411837210886757393265450669539331209812822547986713682807277018870085899593916963359986193926038371329424640740425739002211640813195927669194708273311915390619964515839709486342258455171397749992055115029527337203884976085168774964745551940554424946572137576116054278939959605009063637611596265589693571477236707383277883158339022320115940175064579426474503109631304263337440813921794833173400210876783048417945497961745409673691339490495558878932185433822886151276485105720969280173295992549837106536664210796927605684872377463273357796598368802534734710058466590641580018799465746811535834683149632760761960237212715265994812675806466181584382065896395484818357598935021934303393437226916397727244002867197861608298104695695454299667912378012706281128493752991463485024533691027226195404100541915671476607716416094856765677044760778295684016105652912298445563117952182597738562435277624892869546736936267110016482746516085142353138662905328045728139033366006726163942542344015713797729778259292298592859627354709258771827346727520044774577363506421463106636153083992975492664864569309571643223798855341376909667198044846596420945722297530487887426069803987609980833069798765422730151309762053671371100096286345911226191395877154142065046876072167201636746279751656834215222917399172379296082720252259637646097357745031754360798782445164907643248667370360753987047172304638297953540089573960303262286615624682051980857558903550300844988331605045004329216485211293843040185930837728128196963827186848154414170625906132449620448057019895657872640819425950182277962665799910565009726214538460500866272075627553033673981970611356159943829890883688902167711791010861218914407769847402436470346049446837167257001709645,8202439070805847536780940431014836338147582158968070411609139806677498749789270928042378760720379997808090572800006932221033905739421270672344696007893042445541596388666626265026815635269736472050896564497304391460103539259479618283515546016530399980838211563408786680932006540539248293845012350320867945870763839599935969507501262096052855229228780183028032215472531960649074947293996434492386258559071751872937167891455158422091460874584981640219963666259702975388804101316170738929623326859979487865712984999883075808245977054410885230321792765013537308321945135231331618038640254115129762472811898078175283458468001694879883925431438532762173825390394697868245570377208159484457002977801218508923019348567275866773637450208562776871326779943003245773279572936926468773880235821590358138864244952742860742469883911221477394387444116758206720405797037003220465324229536802526018451483021509595406041469163493756846919987797092232891260180600849594346781930564214776951995442797261433633263581827159275320705394492857739285890875792085086914823152759172140657453717963309538912753150995298796305750956493788740938222991489220970872870391748998398680571421274199243931027634140240256044642448,[⟨6,-2,0,16⟩,⟨6,-2,1,15⟩,⟨6,-2,2,16⟩,⟨6,-2,3,16⟩,⟨6,-2,4,17⟩,⟨6,-2,5,15⟩,⟨6,-2,6,17⟩,⟨6,-2,7,16⟩,⟨6,-2,8,16⟩,⟨6,-2,9,15⟩,⟨6,-2,10,16⟩,⟨7,-2,0,18⟩,⟨7,-2,1,17⟩,⟨7,-2,2,18⟩,⟨7,-2,3,18⟩,⟨7,-2,4,19⟩,⟨7,-2,5,17⟩,⟨7,-2,6,19⟩,⟨7,-2,7,18⟩,⟨7,-2,8,18⟩,⟨7,-2,9,17⟩,⟨7,-2,10,18⟩,⟨8,-3,0,22⟩,⟨8,-3,1,21⟩,⟨8,-3,2,22⟩,⟨8,-3,3,22⟩,⟨8,-3,4,23⟩,⟨8,-3,5,21⟩,⟨8,-3,6,23⟩,⟨8,-3,7,22⟩,⟨8,-3,8,22⟩,⟨8,-3,9,21⟩,⟨8,-3,10,22⟩,⟨8,-2,0,20⟩,⟨8,-2,1,19⟩,⟨8,-2,2,20⟩,⟨8,-2,3,20⟩,⟨8,-2,4,21⟩,⟨8,-2,5,19⟩,⟨8,-2,6,21⟩,⟨8,-2,7,20⟩,⟨8,-2,8,20⟩,⟨8,-2,9,19⟩,⟨8,-2,10,20⟩,⟨9,-3,0,24⟩,⟨9,-3,1,23⟩,⟨9,-3,2,24⟩,⟨9,-3,3,24⟩,⟨9,-3,4,25⟩,⟨9,-3,5,23⟩,⟨9,-3,6,25⟩,⟨9,-3,7,24⟩,⟨9,-3,8,24⟩,⟨9,-3,9,23⟩,⟨9,-3,10,24⟩,⟨10,-3,0,26⟩,⟨10,-3,1,25⟩,⟨10,-3,2,26⟩,⟨10,-3,3,26⟩,⟨10,-3,4,27⟩,⟨10,-3,5,25⟩,⟨10,-3,6,27⟩,⟨10,-3,7,26⟩,⟨10,-3,8,26⟩,⟨10,-3,9,25⟩,⟨10,-3,10,26⟩]⟩,
⟨2,3,0,1,1,[(1,-1,1),(0,3,1)],1,-1,1,3,0,3,1,3,6,6,1,1,7310772337048825276068047966378408181769664554302764365909588197790666903959669112914667900390598373472804054201660747643564602094930330622751207036794930721000785998079000403330973363696668289894786482363899432689426851942021174415989196706813804601897165127274776449189816126328149339008218070679749576477512402582737280078813606591721040207575183014384878865614779595355476657235804192258337902128069386899049199802221664151904287152387303591935728070785629342391616721855136553935403150344681919655547151082732275161175454597745205681294011823679907778566166733261970993379704805371728060884964142382693363586426892062102213144169637534355214150927098494806438028890162876615271038832473801566254656237603999023496748318504300350674742921284375617980987225598309935832538717199920050367747495341913415140238158554481160487833624900816484011791341059526061040160349800686127310105873251488513807717135119057259664971299306071880366537297070700736210189661443567225967212386542798683281179444792719465151442973092036695306326392962772902950084238972475374062857651504103852529148137509353705631219433904476965215342631828387522109120348454784788721947011272841675930661575511275736624341777857225966641528742792402327826453285499302097967570310075041772762871698479867296257043531872278989535838900075890896750527874170377714050435039089934235292568305886416095736456448307631929043685997703098654193177262996540929459049157303330803468585370890959962222137553789581537212835022193921410028101364430069503376283215592954281043149267989629493359282173049096346057850389390458432521612284892102545052482697644675880259833551809169134913211612517656086866164601370933516946941214534455260086329089540125223898854602236109856948163174636477705069360230259020267614218168683583399624797690253271665737402237664638275274873962811036619388047715548280935561365311790329683434073076655104871414925640043361567192216827134073816853676924222618226344020961560825670485793228986250114403482711759209729351728723133538183321799326082173402539639038707115290875438014591971629742495475113742651045098862905410391158970463315984198550197648746938301911247722339580524988493770140419442230613371106461936557489727062698761824143495495938139714654457452531122882826503450118405991998031127515770902168844448229966902627140862802373350814962950713505763488601071548837197292012709302951818584113005275819248022709727700768739624043755160593315332150785090769707824797236680612653889046286081022750255978370965561190859996341734310031892980410018799114148576731443873011622025882789495882282953870669754959895820849866711831679894644855317909930425219643263769474763702348478534081573504757752509029801475417549900002271242127162158126791067580448809114226504291624571126618034892612152432560766189425665826234922353408278862248968849643322927186083834552048089473766639554628,71707439192360655645509942429270553507040131681331265435813427264741058449599707100299629269982191594360576028400875462532623897536761165979723625081723014984795092676141933433343746276695023581818948913777639568825335169644272185738080695354223939579298035087369112849765113086768732015411152643915340456335282096965082182506101416071109977798221426400351819501179734416946132610250533733241619811480490564344825534373406154584273663889423427629615775743646868488297547842828033457726722037095451981678088939301046621165343087718563775194552085530968672554688547969626492692206647960874235641924,[⟨2,1,0,8⟩,⟨2,1,1,12⟩,⟨2,1,2,13⟩,⟨2,1,3,9⟩,⟨2,1,4,10⟩,⟨2,1,5,11⟩,⟨2,1,6,11⟩,⟨2,1,7,12⟩,⟨2,1,8,10⟩,⟨2,1,9,10⟩,⟨2,1,10,11⟩,⟨3,1,0,10⟩,⟨3,1,1,14⟩,⟨3,1,2,15⟩,⟨3,1,3,11⟩,⟨3,1,4,12⟩,⟨3,1,5,13⟩,⟨3,1,6,13⟩,⟨3,1,7,14⟩,⟨3,1,8,12⟩,⟨3,1,9,12⟩,⟨3,1,10,13⟩,⟨4,1,0,12⟩,⟨4,1,1,16⟩,⟨4,1,2,17⟩,⟨4,1,3,13⟩,⟨4,1,4,14⟩,⟨4,1,5,15⟩,⟨4,1,6,15⟩,⟨4,1,7,16⟩,⟨4,1,8,14⟩,⟨4,1,9,14⟩,⟨4,1,10,15⟩]⟩,
⟨1,1,1,0,0,[(2,4,3),(-1,1,1),(1,-1,-1)],2,4,3,6,0,0,0,0,6,0,0,0,48708702083184194499556557969760483585070816585421170395010551935783155317970128658029928656027175003389892157856633634430924338127889723582596155518602732747225389169674538299664047189888299891755754785470484756854784662694253287714240391442853969023032350063458743542272017109574322725557100440418263477479990717468133534738751783240957562158836792585820544806067319100372716825695098211158153942818792382849721765906900803932468356425664884053994398018742837054683639791689,560980715954976045419127023962395944087658996414619428494822603725409056225869125127639385066061897,[⟨0,1,0,6⟩,⟨0,1,1,11⟩,⟨0,1,2,11⟩,⟨0,1,3,7⟩,⟨0,1,4,7⟩,⟨0,1,5,10⟩,⟨0,1,6,8⟩,⟨0,1,7,10⟩,⟨0,1,8,8⟩,⟨0,1,9,9⟩,⟨0,1,10,9⟩]⟩,
⟨1,-4,2,0,0,[(-1,1,2),(2,4,1),(-2,-4,-2)],-1,1,2,6,0,0,0,0,12,0,0,0,34844432576140405889636526438489848799104394423792384068044496542061332723490497188976353490153001468828654477144712707304576519150431874511461541380041800116621692546789229406326218684071736326109629457265921394096311106398822262822410990108908723937487409428975478609270389890566392598209875779031200918547475197484698478137296975793152994334792015102767076379141430026317448834172638887810266871748449530644968213594397073856407331392884354852519117306795336059507375347777335842334990273192781879013434185587215482742571368806296233319123890453139886156599459137616781717700613892331964831733384713532348041240013328179898076956462430359048511755196192522140615673108570256065359520009353923787623695065682256767656007476141859956248542819729853123306392509314505865898847920298367085951292564935556302996538892923463898516517338328559545077162017954233349852056249011831442016572034216387065064950905352132217684758991424294560055614031750435799127,1278544379379592592668395724685953787926123823745695016218241718428768742269201840504260818673224693585518375619037264724945319707337856776599994936171678408094170566028011025673808478459945603055703,[⟨-3,2,0,12⟩,⟨-3,2,1,17⟩,⟨-3,2,2,17⟩,⟨-3,2,3,13⟩,⟨-3,2,4,13⟩,⟨-3,2,5,16⟩,⟨-3,2,6,14⟩,⟨-3,2,7,16⟩,⟨-3,2,8,14⟩,⟨-3,2,9,15⟩,⟨-3,2,10,15⟩,⟨-1,1,0,6⟩,⟨-1,1,1,11⟩,⟨-1,1,2,11⟩,⟨-1,1,3,7⟩,⟨-1,1,4,7⟩,⟨-1,1,5,10⟩,⟨-1,1,6,8⟩,⟨-1,1,7,10⟩,⟨-1,1,8,8⟩,⟨-1,1,9,9⟩,⟨-1,1,10,9⟩]⟩,
⟨2,1,1,-4,2,[(2,4,3),(-1,1,2)],2,4,3,6,-1,1,2,6,6,12,2,1,719888719845304294473414354948334435796837571389223499473986479569825329593971802310658040320236221477732601332583811953472329747878578734580296215987679558271874245657293816967282086513795679932445961298947185767384147916377314280198476893018140226705641845162384504406703945166742580598131238759356090052907277872952680306848865866780891451161590152489600696213863463024694456437415349659398376191023838592972277574231232247453200374641394172457653691195426626467342577592367602029217973772587964519695998288578828570811661124534990622568219317043060365928288156655406160410168885048849502369403082287997207551707275269643296469534891836409797824418882132663831196225552594949200069444301949843290766515434648798438868945221525163964600781277456873149387785773286464538586530917322645903516038364733977024586344504786388057080825392443915351368940300805263811418162637044834533456316924843406950768243234904772180923886316065668143365550056229102341696237746939341930827193717141594117057189875937100139877104811306639333749550356552162821488310301395588656197528909103710463765649033935434205871122802423035903344116023566312981513988187942967337519806607208942422115704946398433747155764215521043817229289206728824478538325612598039468380091513401976870342142763219257560261377358225786540778225995410080936821619387220463257678209140839780132859056715475012880797254117225238001673595608191660541179682727414012509009800586208459957648737193937543899967719422958699471133902527228168457298130619197110536879650082849465779811485618932377796010903560159165692645718172493455580193125719082576850311965556783869479605163761185697499129593241810275558376079166165593676047708303770273544287913597600106923139755251391427698008736846105441365463058994335596323841992620552628642675602806657935154526327186993893039690760643621913895412182171286493698930905693302465366528690662197615549433464255304205720127971421049486755245106732160183589189854699912444777844615411577477781768613819089406740128436603861010869193197422688283139074787210172805412128709776728979542331243360883712546158601045957456431041478285376650708120194031900136992220580821985303953433208399039549587608635764532615625364501899204376355017538233108103610444831665097047455974817619393457752561405369001386927104696041585813916079708617939366722694947270583291417241384877786545227568556505623358868756958562684774563298831790198589014435736589415858326753580216859119750133709733503325677043699810998189496817013233308346453896621663897692295142311649269070353368479907747863255024040958157486661543684173698810588453016846254351190390041159093222612242724733890795670747230420084967494634086793902869827060739990077924135361769337936123962915420593094298207063012411201744424080947770745697893109600107041376529688647768382419232556034252508698757775209375053839420718849746671721723004081008594411410086711714537133288461299791747854594388052331436883695345014617343712090534762548099874255997610186365819125390207339793002773028749995627462355576664784342665583772293097272760420508844801109356979078487787186683173014343515148558821333702341679033986415202734311497064195843027240059490973075988778008398379386639124706306859504025965540677226979957232610071156011886844318254042265296146220070295040052908538680703610710648858792794277331092077571324587778506243838823938467241667574158358056196692524433137055073310331708079363962833610999687585076749113956756551591648586149328679757835930814797124930429334571378589170942764100318934375904232001562746933928963092982759857166493773004496001121662228249397251281769771378030506814028585615575153895373445686734578135133870701492308655574329487084646031994736057738754781479684659481799339092518740149293289031449154579544894912422590448673743786883851421370197300003251559337939382844772081231428208821544313657824094338701201891868654912134011732770009153571166711387298394194642876162995472758167388215837344386663444416232225699715983320948058803883237254376006760224380308628461240975622519776623001394482525230656838888676160099971545751615530006448413114811739881761328178720757331078297601120228076745855352509072591016514967079133322924346979531445773579999639916335020467728482890687812798405673824151574915776400845181140672580905133437823495393295124584158219310724573545900640535833160426322341322475488401647875045981294259683969480068258077578597745576631090290787191090802548022568532348149546777672618845573852088856746759381228758574207067006417803985427163649336632305004749067889838783009281674875704153335152010234844799081652546385355928655680739430651002630758289081271394461358376505143347113503561049730989862532718137251168428139945554771233909162226834447801388211978319788842524002302988702502475964697999301691876257431867886401096216387558817400807262515892176919065338762888002520090463724487194641760137664125715916991310541648234747971529773390590945038315455778600475312554503681425722413500724604988148164783549571450161362426755151441224641820933234489816377071870312092613443434834307892503337930873510283584465893213899878431549034089323654445446736620941219170077062994243532819895834491098691993479025583206979641873401681529031043545166250546128146018073730939913036997321033238670541573808505158464649277516906215634721373055678183943571743975227155945368362408102367765835823860120535521890607354371538225322488268636412623214100962497762548151221284958403510938765336817492955470506842357637861084973171766072989754843086593875257926401258468805876116786520771804203044800051816306035531486112413126180110990244250362441726891925094452391958498289191985756414411154922042295716973289478220154127478327202103026780509941990425305582462628929037432,3719600124623617010650488538987417970003214434773182942709328389063391145139954271147241548671875731060163545207690522261620766897706637587156864325210895339145774907167600185378477738232639086435421657581571055508409385869786984985643181191189684255119360011465954554153079384823174237306325615843222563211023602672234519607663403724945621772170749335103344596176696982722611076006465832077005850007267824897404160313774880931424301601607711046357358466041351698501703590756275213675807129009775293331199544790715069071893013143462205104555403817155624779546512444757461685479816943576467140293668056380897783498043433130803078569950979764959290670458550855387470697929003595127987958132111333726099522759050852835530570726812342903887312514631619397745450614501340172957975256633790759623132172308047739389682018906061595064976821160749130878044617928195720353050327895737836816725380638516186091101425369598381783535053842083521710475290554221503212794475819512618166171240803990828777292703913273817728797534433230526652168772707496143878526137820741822039659854825097454561803483411096728859032643322863053786576629324225397249364852217681677895518832754434186515088186755820450726233208,[⟨-4,3,0,18⟩,⟨-4,3,1,23⟩,⟨-4,3,2,23⟩,⟨-4,3,3,19⟩,⟨-4,3,4,19⟩,⟨-4,3,5,22⟩,⟨-4,3,6,20⟩,⟨-4,3,7,22⟩,⟨-4,3,8,20⟩,⟨-4,3,9,21⟩,⟨-4,3,10,21⟩,⟨-3,3,0,18⟩,⟨-3,3,1,23⟩,⟨-3,3,2,23⟩,⟨-3,3,3,19⟩,⟨-3,3,4,19⟩,⟨-3,3,5,22⟩,⟨-3,3,6,20⟩,⟨-3,3,7,22⟩,⟨-3,3,8,20⟩,⟨-3,3,9,21⟩,⟨-3,3,10,21⟩,⟨-2,2,0,12⟩,⟨-2,2,1,17⟩,⟨-2,2,2,17⟩,⟨-2,2,3,13⟩,⟨-2,2,4,13⟩,⟨-2,2,5,16⟩,⟨-2,2,6,14⟩,⟨-2,2,7,16⟩,⟨-2,2,8,14⟩,⟨-2,2,9,15⟩,⟨-2,2,10,15⟩,⟨-2,3,0,18⟩,⟨-2,3,1,23⟩,⟨-2,3,2,23⟩,⟨-2,3,3,19⟩,⟨-2,3,4,19⟩,⟨-2,3,5,22⟩,⟨-2,3,6,20⟩,⟨-2,3,7,22⟩,⟨-2,3,8,20⟩,⟨-2,3,9,21⟩,⟨-2,3,10,21⟩,⟨-1,2,0,12⟩,⟨-1,2,1,17⟩,⟨-1,2,2,17⟩,⟨-1,2,3,13⟩,⟨-1,2,4,13⟩,⟨-1,2,5,16⟩,⟨-1,2,6,14⟩,⟨-1,2,7,16⟩,⟨-1,2,8,14⟩,⟨-1,2,9,15⟩,⟨-1,2,10,15⟩,⟨0,2,0,12⟩,⟨0,2,1,17⟩,⟨0,2,2,17⟩,⟨0,2,3,13⟩,⟨0,2,4,13⟩,⟨0,2,5,16⟩,⟨0,2,6,14⟩,⟨0,2,7,16⟩,⟨0,2,8,14⟩,⟨0,2,9,15⟩,⟨0,2,10,15⟩]⟩,
⟨0,0,0,0,0,[(0,3,1),(-2,-4,1),(0,-3,-3),(2,4,-4)],0,0,0,0,0,0,0,0,0,0,0,0,48889262426083624870228951885981116839910387250837141179151987735858013082443506638226329612155616146674360036617187580716225337073216278600809511323778733812085781014590989627303284895412003018361321817666544401824063018072806752211835996164326468442915854711990647795159068037263693838823542161990128896424538113576509037993799841137423751137639976991046555769180787331349944787697661783422514742933698660432553130874445596911344412948776781848380377101596190481392734670922,584694362196158990597256754234001846347293295783026401240415781123831711387325788557333804332336201,[⟨-4,1,0,10⟩,⟨-4,1,1,11⟩,⟨-4,1,2,11⟩,⟨-4,1,3,10⟩,⟨-4,1,4,9⟩,⟨-4,1,5,11⟩,⟨-4,1,6,9⟩,⟨-4,1,7,10⟩,⟨-4,1,8,10⟩,⟨-4,1,9,11⟩,⟨-4,1,10,10⟩,⟨-3,1,0,8⟩,⟨-3,1,1,11⟩,⟨-3,1,2,11⟩,⟨-3,1,3,8⟩,⟨-3,1,4,7⟩,⟨-3,1,5,10⟩,⟨-3,1,6,8⟩,⟨-3,1,7,10⟩,⟨-3,1,8,8⟩,⟨-3,1,9,9⟩,⟨-3,1,10,9⟩]⟩,
⟨1,-4,2,0,0,[(0,3,4),(-2,-4,1),(2,4,-4)],0,3,4,6,0,0,0,0,12,0,0,0,15314062869732427062529336595537691015275153899315256965621934657593193731929608174062396300979169764370061064713098003638980473646787116597224003245634239530551438646987829758745531427788063921716315220528950646098281041383984101613532157937896326880982215097874961745738708163147152711748365744700901271154788930852878732350313637260604523481718238372001118441312006357406099766328359317302859793281388953558668809126203667833697528686409145539796802372125107250167316285833626813890142997855329748854327616382779509995373987106279458412452056896643266219010275136219954109752380542476593979829938751523308318923195581966605219392029672439034746227923988074953985010376316701393877116502222270544381537915126180472971352006801314936453067700983865190328395379588436744203200525603084421486357511801871466371130264477631201443543463284009845811733256502420953210592087749215626080509180262326405907184806646361805490716922580446149569498410057691966883784261515601336440979758631259159321797873087835390097475912348132685246240940265003933150117714991141093438710888627704089952519957269497434918419774515174693189800834979731352555425390024023305722062614976716170967189713149519591912063739319154063846526052172190811772048194962840295288725625505533144916871395314595266079479640716558189473074212837060421817545249117530129440378951804482396729635681020833912791923132171214784284973426178294326462979225397250662459507535205102340212502971674927062590670046341563303286788112337447987882123146709948897861461919394497671943090498023542401048398902657989680586735526303086293429680597485460860311359906642891422190882471708727332172219313775894861969515455649249156617766705882906699170626411757416774197821272151222336259921880539155614122712575267816765579805386772791448554288730844535605125615043549544967108213831163070374311525921242243227325244621807493987758305707079805777849793346594667602714,6610469827320734349056757646974105473215595103316054319361864650792626038128748652911853101478544790572191208913268321014782040102575516940795659978305811086748434587688757834543076043447593333761022837146268122407378632041584054292760644331537718040650959936902907872866631774803950072370234282397517310441788378866823897991075087787414153402664443606631392433531921324766952681656479731140085178,[⟨-8,3,0,22⟩,⟨-8,3,1,23⟩,⟨-8,3,2,23⟩,⟨-8,3,3,22⟩,⟨-8,3,4,21⟩,⟨-8,3,5,23⟩,⟨-8,3,6,21⟩,⟨-8,3,7,22⟩,⟨-8,3,8,22⟩,⟨-8,3,9,23⟩,⟨-8,3,10,22⟩,⟨-7,3,0,20⟩,⟨-7,3,1,23⟩,⟨-7,3,2,23⟩,⟨-7,3,3,20⟩,⟨-7,3,4,19⟩,⟨-7,3,5,22⟩,⟨-7,3,6,20⟩,⟨-7,3,7,22⟩,⟨-7,3,8,20⟩,⟨-7,3,9,21⟩,⟨-7,3,10,21⟩,⟨-6,2,0,16⟩,⟨-6,2,1,17⟩,⟨-6,2,2,17⟩,⟨-6,2,3,16⟩,⟨-6,2,4,15⟩,⟨-6,2,5,17⟩,⟨-6,2,6,15⟩,⟨-6,2,7,16⟩,⟨-6,2,8,16⟩,⟨-6,2,9,17⟩,⟨-6,2,10,16⟩,⟨-5,2,0,14⟩,⟨-5,2,1,17⟩,⟨-5,2,2,17⟩,⟨-5,2,3,14⟩,⟨-5,2,4,13⟩,⟨-5,2,5,16⟩,⟨-5,2,6,14⟩,⟨-5,2,7,16⟩,⟨-5,2,8,14⟩,⟨-5,2,9,15⟩,⟨-5,2,10,15⟩]⟩,
⟨1,-3,0,0,0,[(-2,-4,5),(0,3,1),(0,-3,-3)],-2,-4,5,6,0,0,0,0,6,0,0,0,23868724271001784607041232578014526858413155396040050701180039411153567881854047116798607106681066630561917436026441886316524383967467341536700399804403355223764525850824303485293923469791549212305726875559095201525880532079927988207231309652532202965223161925247755021425049114599047662789555412942856928413110356291114519724101341403554481955513304079889366599728996801752808873151824196044491784015892335439501998647911884857748093363033893050612891001434972360307241578693411190580206728250268481661523675214367054355722068034450073047602004768273311597078269332459277648023595690812083214704766612835339163996511987137132043978486779476801949691000969156382557697652438408710192055275178891598525353133627096736379911284648627768599336065290923840481707348759956489632543991820570801081519641481460924998602898101473613887349086317463067704335220178254616105612407284403552000962901154659239208826897555277278914023342825014852901608309473945071923011896722534593589473320651476951389538034422743822607042404790436170695562184573210181329937848930378096269003882850306594863768308171228412852056620257718020972129713044115142730509391532043153086610290580579301793762525595401143004848498666463323347947579001220627472199006304561729551860961471099296580610226073122174758966750796553326508004457836694269495594184892728252367531067250569690967843566806435016060802848919742768441950818074693258284531164870103961062246490186,2910183652738727131929440051630478692610290173917267730338761313835847555694109462496933356685613978032588831362039565475689726435910019250612434604331550852816003801275945429437480314775475487458616085018502569022282811682082781355819650237114035692113226273519426500953543908521756067934944707306,[⟨-7,1,0,16⟩,⟨-7,1,1,17⟩,⟨-7,1,2,16⟩,⟨-7,1,3,16⟩,⟨-7,1,4,15⟩,⟨-7,1,5,17⟩,⟨-7,1,6,15⟩,⟨-7,1,7,16⟩,⟨-7,1,8,16⟩,⟨-7,1,9,17⟩,⟨-7,1,10,16⟩,⟨-6,1,0,14⟩,⟨-6,1,1,15⟩,⟨-6,1,2,14⟩,⟨-6,1,3,14⟩,⟨-6,1,4,13⟩,⟨-6,1,5,15⟩,⟨-6,1,6,13⟩,⟨-6,1,7,14⟩,⟨-6,1,8,14⟩,⟨-6,1,9,15⟩,⟨-6,1,10,14⟩,⟨-5,1,0,12⟩,⟨-5,1,1,13⟩,⟨-5,1,2,12⟩,⟨-5,1,3,12⟩,⟨-5,1,4,11⟩,⟨-5,1,5,13⟩,⟨-5,1,6,11⟩,⟨-5,1,7,12⟩,⟨-5,1,8,12⟩,⟨-5,1,9,13⟩,⟨-5,1,10,12⟩]⟩,
⟨2,-4,2,-3,0,[(0,3,4),(-2,-4,5)],0,3,4,6,-2,-4,5,6,12,6,1,2,2364021667737108386517859549599109765558095106948494146405789889766830811408612225600042277026080947607402867474335385077286395444898390781965768402285044469037264614249146736582631872344099577187791910802091856275974455399017542030430549553676022465347977959509781354449252204139446779379221718711055306384663406956068863028350424783425074729774745860840903560322661054652989257098638605224840235232860732492850551526197652775004791278620937137796592295375727183298874735336096195774919823602323758750187686318829084308774841903166840434222676495800490745156267665674020438058224963331848500888565741044937160645695855663823701388261822203319942704449780141710868068910794063789029028641382888047206904507463624814038327344188077800540180026832744739825171460712485023548366571837148301479384683334358150787738126815421201242881238860806232621647650919337081262118572895681812193873120426547248945916639276855095336759050927035365094017782995743364405553490102916976264229883681530205780212617926881506226302979209064155931616507426546287434944718815805798305740750035352734826145515538495779085378553344262108424320827472749644696889190734717534974578735041464867457941582739341682853122739964610815627656146312350770547557590784256890482407496409967693744323684334853337208196141204019112839831202140749817257603114711661623404112846988957862475746783002326786725338302935206673624776517138006117296855733905567279608356415133848674077309306969575363807714388711466077567184100509345273074494400469718814607297701542132554790583073253498091939545906514834585083049211172704829182590616223008029347774090617896867252837198051982451543971583216111320017370787612956816234465188542039408556220057957529810370646407026603527752371272004950334109960500902521787826193050111723738603687970349142152266158089117135298471189461056328988561135219368362308536947730634823041281651973307709729974303954856899941011594362494580459897997683394361206740976102268523586072778131734013327950684665841284895734896431043627148632817960968271159855640327280146614132187415437303466731045937844193244138727584110180412149133421706605485920889481671066536753049367648046387946627542254480033853070864716566873243153945985300697471095642664708811244341276973129880894899746339606217553002138532799235527374454683002593886122967393285001559043666449150737358780782417548414864266636758256262229821379437786213044216621188034299423621105814526458452463770269758244532024886881107197012786364469678153021247849558798300439925202875955320292865474367806418681940216345925032260893447859746638820533318311686814615069399831303995657153917371066388647682826560666541112491937864656646487717574335302365891723858211684585950296087662383543509743311111569721306994770282778622046111758105117365716947606943205842965371310218462525320227235624187240559484095424934152553827984634986560870787183925145883709946638906520200751690048741263753559381439194808744137850575368898746239436827463348015450359684799366143003217853503779475883276724211714253384901767246632772521527251419335083795113579529731456075245987473419237791833726475956877543672346705631890420476816126615508767090243975893285964555265030741941361262061506646763215134427480991891185266085888067851693226128148925450119728824824359807092398577890239587930986279084008886465621907853828663050848742009083497139282966492338198652078657612344360588307316466880387569320151008904732195505281373516021397501559164845406518353827980969070119029604608888045277553974520993138564062547755955582832013762943134182529147329156300375696523511328347739443224268793221405805581183106495586999648979682733058598883283868395783068535208071969332554844555887583989876147933487611820854407247455457978460626197103948266134850914724851347160843605786675202733893442457420612264784374711396541360154773615839841778603755614619127261219219237783839014772406034114901024040887066993144410578297772783373991360787015445545547606117546079194413250954522194867918612404009571003179283007670638715318918198483549078550689631636600695266500970720240123534541268801702849502389381625342644649366882068262727795801544131274044725147233002862327660000246132392923246174289217623629091902786474232645391111791105907990280696664445687902662773537621284076626588474392740787645471078631920551776272851627352123548759250379266614938227502361672285087389815424895200415841214594019535692895158809385926771884271585290103122750197026251697508464057444950883082177989711659161791562085540561421220998017754873062323132343754488290961136013879330410026979738757314976259175020703770260112335419189661594110293336880452245056433282688124762980193871692713455276423484879196217397247743937669980311035913526571150155979173905888622029256515926835570289403269256087226834937349637347667952104723432911766855067528084958923952201537332534794422145552794317121465914000228257916856813184604806531102822357637316191691163934174120448052810595588006712504225964857129888205447378643808766473903825441484763992829514858872492493631851918722871035385084734730011806984310283677829844827584954332020695201406553142991318804666099917037916018655973260359286064604722095168661557885322760477125322635563055427607743030336517739574241359490319407198384608480882417124590021318526543040679298563147536917594609046826773664809072673854065336002124234195969736364055663868569429679318591517913822662395481073982170364887834815824307617434924721739068690463458075060890823532695671397356523765486356472942956145676292840204202785798159075126402130187872358996836314560233173743656525564011906681619037395602239807578291946786288891630043286998472358993983209198898761832943139674295814274547343407727975218678292343153729558526156598256410,3721063669823154139920102077278521397127847148460827173220006862076415199791922316115171335362697928716129761417466900129495000112839747618934997263994948909418942814356023018046260817342314153119910030836128436325395821772696129450827580063834907149263843037004866954519613113397637470479485100111594554501845254809336893263512097040593656270423649563240169271825916007520701086867086970779177234023336388331745712222621014090744924092575709243519825162351596960112307183485663793749053369463836224157437038765081872423498726999651588059519598644188048363569573633449946329622489227476008007951124568270897744171374358698148384597000356629203333874977505468008112702763519132675977902924434570393181995146382553709562426981335913501835879880021279592722291198310051257295182422490111185035864939044310528089492657349562071449531495782852409010781450002566224415635404867003489104260062059705144714348416000892127664583163746206492381735503549095359719238710661426479900089653749316683837938264326884641362877054605155951091630671407003516109182204618852414259272206627214830882170256941967020749183294858243608924491029323134845489892010305958015262810397211798795883820066291263138854421946,[⟨-11,3,0,28⟩,⟨-11,3,1,29⟩,⟨-11,3,2,28⟩,⟨-11,3,3,28⟩,⟨-11,3,4,27⟩,⟨-11,3,5,29⟩,⟨-11,3,6,27⟩,⟨-11,3,7,28⟩,⟨-11,3,8,28⟩,⟨-11,3,9,29⟩,⟨-11,3,10,28⟩,⟨-10,3,0,26⟩,⟨-10,3,1,27⟩,⟨-10,3,2,26⟩,⟨-10,3,3,26⟩,⟨-10,3,4,25⟩,⟨-10,3,5,27⟩,⟨-10,3,6,25⟩,⟨-10,3,7,26⟩,⟨-10,3,8,26⟩,⟨-10,3,9,27⟩,⟨-10,3,10,26⟩,⟨-9,2,0,22⟩,⟨-9,2,1,23⟩,⟨-9,2,2,22⟩,⟨-9,2,3,22⟩,⟨-9,2,4,21⟩,⟨-9,2,5,23⟩,⟨-9,2,6,21⟩,⟨-9,2,7,22⟩,⟨-9,2,8,22⟩,⟨-9,2,9,23⟩,⟨-9,2,10,22⟩,⟨-9,3,0,24⟩,⟨-9,3,1,25⟩,⟨-9,3,2,24⟩,⟨-9,3,3,24⟩,⟨-9,3,4,23⟩,⟨-9,3,5,25⟩,⟨-9,3,6,23⟩,⟨-9,3,7,24⟩,⟨-9,3,8,24⟩,⟨-9,3,9,25⟩,⟨-9,3,10,24⟩,⟨-8,2,0,20⟩,⟨-8,2,1,21⟩,⟨-8,2,2,20⟩,⟨-8,2,3,20⟩,⟨-8,2,4,19⟩,⟨-8,2,5,21⟩,⟨-8,2,6,19⟩,⟨-8,2,7,20⟩,⟨-8,2,8,20⟩,⟨-8,2,9,21⟩,⟨-8,2,10,20⟩,⟨-7,2,0,18⟩,⟨-7,2,1,19⟩,⟨-7,2,2,18⟩,⟨-7,2,3,18⟩,⟨-7,2,4,17⟩,⟨-7,2,5,19⟩,⟨-7,2,6,17⟩,⟨-7,2,7,18⟩,⟨-7,2,8,18⟩,⟨-7,2,9,19⟩,⟨-7,2,10,18⟩]⟩,
⟨1,-1,-1,0,0,[(0,-3,2),(-1,1,1),(1,-1,-1)],0,-3,2,3,0,0,0,0,6,0,0,0,47880322916907021024123480197996852979248321884954814415674520563489916256378054964565540627838056871612000537905436733647504701629738509142939316978611247654206682194528534668620473931765872282227806388220791481205146514174083710706554839678773904724381467883962937234383602516821554875345681168116206012324338562777495579159597362043298867476796586619614439599559019479699037290375569166887024955037916872945210106548091993286665468051190335023333460216323377401226542297179,836998713530915724754665822980723779030861185028452006780652038629566466533131948330375842273009787,[⟨-2,-1,0,8⟩,⟨-2,-1,1,4⟩,⟨-2,-1,2,3⟩,⟨-2,-1,3,7⟩,⟨-2,-1,4,6⟩,⟨-2,-1,5,5⟩,⟨-2,-1,6,5⟩,⟨-2,-1,7,4⟩,⟨-2,-1,8,6⟩,⟨-2,-1,9,6⟩,⟨-2,-1,10,5⟩]⟩,
⟨2,-3,0,-1,-1,[(-1,1,2),(0,-3,2)],-1,1,2,3,0,-3,2,3,6,6,1,1,7525088840672802214380221717590367078926559531206750286667196226801372397392963274640437792080375807641368789963861302034901365654613234991289495105182213932323021315922243448209351515554063192387116617408093526411744823415312956634815739059617083892609747783430887597084766930281449339673206360740566347350342276451062290134609874023728087839878045830432318630913837165338880863521394059054212138138653541356061863169118734906599868654257505441188386474328016495029594827987462707507316636999442295202703685270577482434514186897706268697228807476337491341245535306778190909084480658534582711996804884341445915660989795258754662388160413272811253723038321895410679429845737134788743861989441952361483813916468375096466476109770556915777916258609616875333726060271320801385114656046471152885132316114248371017155436405900479527028147252855310396831152192854591337105898479238052612732085800218081817841503358083516025529926459702354891942439685103297670005848965735960618109630048379312125896844382158797647093412003427764718259870153729801798199598454787033464167033651627049717447377572211403316805766767581529254776924997444196900748760097075296855661542238920085674991688688950334253051777500563601589306042603451961984817857416306559547764429270019820942336948017492264895319614750923941757439203188608573954568286980287216763129257414297977927847968371389366793562637760913772834480392753534572505275655848000175408053006360628488361600947500920464884086258387219089499805095466491167543665081944746218697192004298612210530717440762817024801691856095300753507354179864572805036537575761108972582695037930871295039783129299928794115332298111448919206090950312831671786243943697816630269219000036168992131274029249287953894392981919374457240994958974816041767518129854803285999008271071539675285338242372610049123613573205853942523774004156880690498349235993553864638367979438134529048513088669226724454356023343113568689430448330199738427337314379123510482869539542623988300243939777441395455006597420966669206099775087899094211263536764177154490725889549024324362780346494952740719463286882483161708310231912802238136382723833402253356265867102651765012443144247963652593446491502051247429227966080387950474519109028849480380755999611487643589023433734821182360014181324137081610423686723230794814271650790277412773201212884852241813785652728047611683444819653522514141603182655827459948872468711618990483593644422976697131332325401828350209125344952098795029246588696015036961573400466535287200430823740896156291081737201838855076369559162671490132960195821986313655538521702602881105410392361774447468552607473573155908527341872421370516907351530635390027404758914078216653423801311076094811711130994140373945226675574465809421959034365884562126273734908839114798626959022478371866724109829805188398802514869041575101671934881277922395566295235458089052,44256178044812177810516694122403675225849905003705740579931599473776701434344166142640401804913468451360727037892702772863993701698402109181291118656185923072849567056679935596531941920877252449760198849971269451635049693118753380717129783217708151612189370509410060787412714726454941035517887217812447632533107062734560984524382872114422905862299879324302633564387995624255007322403339665283300269465772515538302733238709237083713416840823347270562231190745235906373980709501186760322794724325928984141161098337393535831632268938393854341960342017031096988833537060658884834723147535840817586300,[⟨-5,-1,0,14⟩,⟨-5,-1,1,10⟩,⟨-5,-1,2,9⟩,⟨-5,-1,3,13⟩,⟨-5,-1,4,12⟩,⟨-5,-1,5,11⟩,⟨-5,-1,6,11⟩,⟨-5,-1,7,10⟩,⟨-5,-1,8,12⟩,⟨-5,-1,9,12⟩,⟨-5,-1,10,11⟩,⟨-4,-1,0,12⟩,⟨-4,-1,1,8⟩,⟨-4,-1,2,7⟩,⟨-4,-1,3,11⟩,⟨-4,-1,4,10⟩,⟨-4,-1,5,9⟩,⟨-4,-1,6,9⟩,⟨-4,-1,7,8⟩,⟨-4,-1,8,10⟩,⟨-4,-1,9,10⟩,⟨-4,-1,10,9⟩,⟨-3,-1,0,10⟩,⟨-3,-1,1,6⟩,⟨-3,-1,2,5⟩,⟨-3,-1,3,9⟩,⟨-3,-1,4,8⟩,⟨-3,-1,5,7⟩,⟨-3,-1,6,7⟩,⟨-3,-1,7,6⟩,⟨-3,-1,8,8⟩,⟨-3,-1,9,8⟩,⟨-3,-1,10,7⟩]⟩]

def cfg : GalCert.Cfg 11 := ⟨adj, (0, 0, 0), 12, regsData, 0, 0⟩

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

theorem hV : cfg.vbound 35 = true := by decide +kernel

theorem hball : ∀ n, ball n = GalCert.ball cfg.adj cfg.x0 n
  | 0 => rfl
  | n + 1 => by rw [ball, GalCert.ball, hball n]; rfl

theorem ha (n : ℕ) (hn : 1 ≤ n) : a n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a, hball, hball]
  exact GalCert.Cfg.card_step hc k

set_option maxRecDepth 100000 in
def Avals : List ℕ := [1, 4, 10, 18, 22, 30, 28, 38, 46, 50, 58, 62, 58, 70, 82, 82, 94, 94, 88, 102, 118, 114, 130, 126, 118, 134, 154, 146, 166, 158, 148, 166, 190, 178, 202, 190, 178, 198, 226, 210, 238, 222, 208, 230, 262, 242, 274, 254, 238, 262, 298, 274, 310, 286, 268, 294, 334, 306, 346, 318, 298, 326, 370, 338, 382, 350, 328, 358, 406, 370, 418, 382, 358, 390]

set_option maxRecDepth 100000 in
theorem hAv : (List.range 74).map cfg.Af = Avals := by decide +kernel

theorem hrec : ∀ k, (([(1, 14), (-2, 8), (1, 2)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide)
    (GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel))

theorem hgfw : ∀ n < 35 + 2 * cfg.L, ((GalCert.csOf [1, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 1] 14).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel)

theorem hsmall : ∀ n < 14, GalCert.conv a [1, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 1] n = ([1, 4, 10, 18, 22, 30, 26, 30, 26, 14, 14, 2, 3, -2] : List ℤ).getD n 0 := by
  have e : a = fun n => if n = 0 then 1 else if n < 74 then (Avals.getD n 0 : ℤ) else (cfg.A n : ℤ) := by
    funext n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rfl
    · have h0 : n ≠ 0 := by omega
      rw [if_neg h0]
      split_ifs with h2
      · rw [ha n h, GalCert.Cfg.A_of_list hAv h2]
      · exact ha n h
  rw [e]
  decide +kernel

end P310556

open PowerSeries OMA.S_oeis_a310556 in
theorem OMA.solution : type_of% @OMA.S_oeis_a310556.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 14 := ⟨n - 14, by omega⟩
    have h := P310556.hrec k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    rw [show k + 14 - 6 = k + 8 by omega,
      show k + 14 - 12 = k + 2 by omega,
      P310556.ha (k + 14) (by omega),
      P310556.ha (k + 8) (by omega),
      P310556.ha (k + 2) (by omega)]
    linarith
  · have hD : (X^12 - 2*X^6 + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : (-2*X^13 + 3*X^12 + 2*X^11 + 14*X^10 + 14*X^9 + 26*X^8 + 30*X^7 + 26*X^6 + 30*X^5 + 22*X^4 + 18*X^3 + 10*X^2 + 4*X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 4, 10, 18, 22, 30, 26, 30, 26, 14, 14, 2, 3, -2] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from P310556.hc P310556.hV a P310556.ha _ _ 14 (by decide) (by decide) P310556.hgfw P310556.hsmall
