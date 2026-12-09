import OMAStatements.S_mo_499570
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.UniformSpace.Compact

/-!
# Disproof of MathOverflow 499570

We show that the canonical map `inclusionPi0 3 h : π₀(F(V_{3, 2})) → π₀(F̂(V_{3, 2}))` is not
injective (hence not bijective), even when restricted to the group of units (homeomorphisms):

* Because the antipodal map `a(v₁, v₂) = (-v₁, -v₂)` is freely homotopic to `id` via rotation in
  `span{v₁, v₂}`, we have `F̂(V_{3, 2}) = C(V_{3, 2}, V_{3, 2})`, so `F(V_{3, 2}) ⊆ F̂(V_{3, 2})`.
* Both `f₁ = id` and `f₂(v₁, v₂) = (v₁, -v₂)` lie in `F(V_{3, 2})` (satisfying `f ∘ a = a ∘ f`
  and `f ∘ f = id`). They are joined by a path in `F̂(V_{3, 2})` via rotation of `v₂` toward
  `v₁ × v₂` around `v₁`.
* Via the unit-quaternion double cover `Φ : S³ → V_{3, 2}` and discrete plaquette holonomy along
  the half-turn path `γ(s) = cos(πs/2) + sin(πs/2) k` from `1` to `k` (lifting a path from `x₀` to
  `a(x₀)`), any path `g_t` in `F(V_{3, 2})` starting at `f₁` preserves the lifted holonomy `k`,
  whereas `f₂` lifts to `q ↦ q i` with holonomy `i⁻¹ k i = -k ≠ k`.
-/

namespace Mo499570

open OMA.S_mo_499570

/-- Four-component real quaternion structure for the double cover `S³ → SO(3) ≅ V_{3, 2}`. -/
private structure Q where
  w : ℝ
  x : ℝ
  y : ℝ
  z : ℝ

private def Q.one : Q := ⟨1, 0, 0, 0⟩
private def Q.qi : Q := ⟨0, 1, 0, 0⟩
private def Q.qk : Q := ⟨0, 0, 0, 1⟩
private def Q.qneg (a : Q) : Q := ⟨-a.w, -a.x, -a.y, -a.z⟩
private def Q.conj (a : Q) : Q := ⟨a.w, -a.x, -a.y, -a.z⟩
private def Q.normSq (a : Q) : ℝ := a.w ^ 2 + a.x ^ 2 + a.y ^ 2 + a.z ^ 2

private def Q.mul (a b : Q) : Q :=
  ⟨a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z,
   a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y,
   a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x,
   a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w⟩

private lemma Q.ext_iff {a b : Q} :
    a = b ↔ a.w = b.w ∧ a.x = b.x ∧ a.y = b.y ∧ a.z = b.z := by
  cases a; cases b; simp

private lemma Q.mk_eq {a b : Q}
    (hw : a.w = b.w) (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) : a = b :=
  Q.ext_iff.mpr ⟨hw, hx, hy, hz⟩

private lemma Q.mul_assoc (a b c : Q) :
    Q.mul (Q.mul a b) c = Q.mul a (Q.mul b c) := by
  apply Q.mk_eq <;> dsimp [Q.mul] <;> ring

private lemma Q.one_mul (a : Q) : Q.mul Q.one a = a := by
  apply Q.mk_eq <;> dsimp [Q.mul, Q.one] <;> ring

private lemma Q.mul_one (a : Q) : Q.mul a Q.one = a := by
  apply Q.mk_eq <;> dsimp [Q.mul, Q.one] <;> ring

private lemma Q.normSq_mul (a b : Q) :
    (Q.mul a b).normSq = a.normSq * b.normSq := by
  dsimp [Q.mul, Q.normSq]; ring

private lemma Q.normSq_conj (a : Q) : a.conj.normSq = a.normSq := by
  dsimp [Q.conj, Q.normSq]; ring

private lemma Q.mul_conj {a : Q} (ha : a.normSq = 1) : Q.mul a a.conj = Q.one := by
  apply Q.mk_eq <;> dsimp [Q.mul, Q.conj, Q.one, Q.normSq] at ha ⊢ <;> linarith

private lemma Q.conj_mul {a : Q} (ha : a.normSq = 1) : Q.mul a.conj a = Q.one := by
  apply Q.mk_eq <;> dsimp [Q.mul, Q.conj, Q.one, Q.normSq] at ha ⊢ <;> linarith

private lemma Q.mul_w_gt_half {a b : Q}
    (ha : a.normSq = 1) (hb : b.normSq = 1) (haw : 7 / 8 < a.w) (hbw : 7 / 8 < b.w) :
    1 / 2 < (Q.mul a b).w := by
  dsimp [Q.mul, Q.normSq] at ha hb ⊢
  nlinarith [sq_nonneg (a.x - b.x), sq_nonneg (a.y - b.y), sq_nonneg (a.z - b.z)]

private lemma Q.mul_ne_neg_one_of_w {u v : Q}
    (hu : u.normSq = 1) (hv : v.normSq = 1) (huw : 1 / 2 < u.w) (hvw : 1 / 2 < v.w) :
    Q.mul u v ≠ Q.one.qneg := by
  intro h
  have hw : (Q.mul u v).w = -1 := by
    have := (Q.ext_iff.mp h).1
    simpa [Q.one, Q.qneg] using this
  dsimp [Q.mul, Q.normSq] at hu hv hw
  nlinarith [sq_nonneg (u.x - v.x), sq_nonneg (u.y - v.y), sq_nonneg (u.z - v.z)]

private lemma Q.four_cycle_eq_one {q1 q2 q3 q4 : Q}
    (h1 : q1.normSq = 1) (h2 : q2.normSq = 1) (h3 : q3.normSq = 1) (h4 : q4.normSq = 1)
    (w1 : 7 / 8 < q1.w) (w2 : 7 / 8 < q2.w) (w3 : 7 / 8 < q3.w) (w4 : 7 / 8 < q4.w)
    (hpm : Q.mul (Q.mul q1 q2) (Q.mul q3 q4) = Q.one ∨
      Q.mul (Q.mul q1 q2) (Q.mul q3 q4) = Q.one.qneg) :
    Q.mul (Q.mul q1 q2) (Q.mul q3 q4) = Q.one := by
  rcases hpm with h | h
  · exact h
  · exfalso
    exact Q.mul_ne_neg_one_of_w
      (by rw [Q.normSq_mul, h1, h2]; norm_num)
      (by rw [Q.normSq_mul, h3, h4]; norm_num)
      (Q.mul_w_gt_half h1 h2 w1 w2)
      (Q.mul_w_gt_half h3 h4 w3 w4) h

/-- Flat `3 × 3` real matrix for `SO(3)` computations. -/
private structure M3 where
  r00 : ℝ
  r01 : ℝ
  r02 : ℝ
  r10 : ℝ
  r11 : ℝ
  r12 : ℝ
  r20 : ℝ
  r21 : ℝ
  r22 : ℝ

private lemma M3.mk_eq {a b : M3}
    (h00 : a.r00 = b.r00) (h01 : a.r01 = b.r01) (h02 : a.r02 = b.r02)
    (h10 : a.r10 = b.r10) (h11 : a.r11 = b.r11) (h12 : a.r12 = b.r12)
    (h20 : a.r20 = b.r20) (h21 : a.r21 = b.r21) (h22 : a.r22 = b.r22) : a = b := by
  cases a; cases b; simp only [M3.mk.injEq]; exact ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩

private def M3.one : M3 := ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩

private def M3.transpose (m : M3) : M3 :=
  ⟨m.r00, m.r10, m.r20, m.r01, m.r11, m.r21, m.r02, m.r12, m.r22⟩

private def M3.mul (a b : M3) : M3 :=
  ⟨a.r00 * b.r00 + a.r01 * b.r10 + a.r02 * b.r20,
   a.r00 * b.r01 + a.r01 * b.r11 + a.r02 * b.r21,
   a.r00 * b.r02 + a.r01 * b.r12 + a.r02 * b.r22,
   a.r10 * b.r00 + a.r11 * b.r10 + a.r12 * b.r20,
   a.r10 * b.r01 + a.r11 * b.r11 + a.r12 * b.r21,
   a.r10 * b.r02 + a.r11 * b.r12 + a.r12 * b.r22,
   a.r20 * b.r00 + a.r21 * b.r10 + a.r22 * b.r20,
   a.r20 * b.r01 + a.r21 * b.r11 + a.r22 * b.r21,
   a.r20 * b.r02 + a.r21 * b.r12 + a.r22 * b.r22⟩

private def M3.trace (m : M3) : ℝ := m.r00 + m.r11 + m.r22

private lemma M3.mul_assoc (a b c : M3) : M3.mul (M3.mul a b) c = M3.mul a (M3.mul b c) := by
  apply M3.mk_eq <;> dsimp [M3.mul] <;> ring

private lemma M3.mul_one (a : M3) : M3.mul a M3.one = a := by
  apply M3.mk_eq <;> dsimp [M3.mul, M3.one] <;> ring

private lemma M3.one_mul (a : M3) : M3.mul M3.one a = a := by
  apply M3.mk_eq <;> dsimp [M3.mul, M3.one] <;> ring

private lemma M3.transpose_mul (a b : M3) :
    (M3.mul a b).transpose = M3.mul b.transpose a.transpose := by
  apply M3.mk_eq <;> dsimp [M3.mul, M3.transpose] <;> ring

private def M3.IsSO3 (m : M3) : Prop :=
  m.r00 ^ 2 + m.r10 ^ 2 + m.r20 ^ 2 = 1 ∧
  m.r01 ^ 2 + m.r11 ^ 2 + m.r21 ^ 2 = 1 ∧
  m.r00 * m.r01 + m.r10 * m.r11 + m.r20 * m.r21 = 0 ∧
  m.r02 = m.r10 * m.r21 - m.r20 * m.r11 ∧
  m.r12 = m.r20 * m.r01 - m.r00 * m.r21 ∧
  m.r22 = m.r00 * m.r11 - m.r10 * m.r01

private lemma M3.col2_norm {m : M3} (hm : m.IsSO3) :
    m.r02 ^ 2 + m.r12 ^ 2 + m.r22 ^ 2 = 1 := by
  rcases hm with ⟨hc0, hc1, h01, h02, h12, h22⟩
  rw [h02, h12, h22]
  linear_combination (m.r01 ^ 2 + m.r11 ^ 2 + m.r21 ^ 2) * hc0 + hc1 -
    (m.r00 * m.r01 + m.r10 * m.r11 + m.r20 * m.r21) * h01

private lemma M3.mul_transpose_eq_one {m : M3} (hm : m.IsSO3) :
    M3.mul m m.transpose = M3.one := by
  rcases hm with ⟨hc0, hc1, h01, h02, h12, h22⟩
  apply M3.mk_eq <;> dsimp [M3.mul, M3.transpose, M3.one] <;> simp only [h02, h12, h22]
  · linear_combination (m.r11 ^ 2 + m.r21 ^ 2) * hc0 + (1 - m.r00 ^ 2) * hc1 +
      (m.r00 * m.r01 - m.r10 * m.r11 - m.r20 * m.r21) * h01
  · linear_combination -m.r01 * m.r11 * hc0 - m.r00 * m.r10 * hc1 +
      (m.r00 * m.r11 + m.r10 * m.r01) * h01
  · linear_combination -m.r01 * m.r21 * hc0 - m.r00 * m.r20 * hc1 +
      (m.r00 * m.r21 + m.r20 * m.r01) * h01
  · linear_combination -m.r01 * m.r11 * hc0 - m.r00 * m.r10 * hc1 +
      (m.r00 * m.r11 + m.r10 * m.r01) * h01
  · linear_combination (m.r01 ^ 2 + m.r21 ^ 2) * hc0 + (1 - m.r10 ^ 2) * hc1 +
      (m.r10 * m.r11 - m.r00 * m.r01 - m.r20 * m.r21) * h01
  · linear_combination -m.r11 * m.r21 * hc0 - m.r10 * m.r20 * hc1 +
      (m.r10 * m.r21 + m.r20 * m.r11) * h01
  · linear_combination -m.r01 * m.r21 * hc0 - m.r00 * m.r20 * hc1 +
      (m.r00 * m.r21 + m.r20 * m.r01) * h01
  · linear_combination -m.r11 * m.r21 * hc0 - m.r10 * m.r20 * hc1 +
      (m.r10 * m.r21 + m.r20 * m.r11) * h01
  · linear_combination (m.r01 ^ 2 + m.r11 ^ 2) * hc0 + (1 - m.r20 ^ 2) * hc1 +
      (m.r20 * m.r21 - m.r00 * m.r01 - m.r10 * m.r11) * h01

private lemma M3.transpose_mul_eq_one {m : M3} (hm : m.IsSO3) :
    M3.mul m.transpose m = M3.one := by
  have hc2 := M3.col2_norm hm
  rcases hm with ⟨hc0, hc1, h01, h02, h12, h22⟩
  apply M3.mk_eq <;> dsimp [M3.mul, M3.transpose, M3.one]
  · linear_combination hc0
  · exact h01
  · rw [h02, h12, h22]; ring
  · linarith
  · linear_combination hc1
  · rw [h02, h12, h22]; ring
  · rw [h02, h12, h22]; ring
  · rw [h02, h12, h22]; ring
  · linear_combination hc2

private lemma M3.cofactors {m : M3} (hm : m.IsSO3) :
    (m.r11 * m.r22 - m.r12 * m.r21 = m.r00) ∧
    (m.r12 * m.r20 - m.r10 * m.r22 = m.r01) ∧
    (m.r10 * m.r21 - m.r11 * m.r20 = m.r02) ∧
    (m.r21 * m.r02 - m.r22 * m.r01 = m.r10) ∧
    (m.r22 * m.r00 - m.r20 * m.r02 = m.r11) ∧
    (m.r20 * m.r01 - m.r21 * m.r00 = m.r12) ∧
    (m.r01 * m.r12 - m.r02 * m.r11 = m.r20) ∧
    (m.r02 * m.r10 - m.r00 * m.r12 = m.r21) ∧
    (m.r00 * m.r11 - m.r01 * m.r10 = m.r22) := by
  rcases hm with ⟨hc0, hc1, h01, h02, h12, h22⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h12, h22]; linear_combination m.r00 * hc1 - m.r01 * h01
  · rw [h12, h22]; linear_combination m.r01 * hc0 - m.r00 * h01
  · linarith
  · rw [h02, h22]; linear_combination m.r10 * hc1 - m.r11 * h01
  · rw [h02, h22]; linear_combination m.r11 * hc0 - m.r10 * h01
  · linarith
  · rw [h02, h12]; linear_combination m.r20 * hc1 - m.r21 * h01
  · rw [h02, h12]; linear_combination m.r21 * hc0 - m.r20 * h01
  · linarith

private lemma M3.isSO3_transpose {m : M3} (hm : m.IsSO3) : m.transpose.IsSO3 := by
  have hmt := M3.mul_transpose_eq_one hm
  have hc := M3.cofactors hm
  have h00 : m.r00 ^ 2 + m.r01 ^ 2 + m.r02 ^ 2 = 1 := by
    have := congrArg M3.r00 hmt; dsimp [M3.mul, M3.transpose, M3.one] at this; linarith
  have h11 : m.r10 ^ 2 + m.r11 ^ 2 + m.r12 ^ 2 = 1 := by
    have := congrArg M3.r11 hmt; dsimp [M3.mul, M3.transpose, M3.one] at this; linarith
  have h01 : m.r00 * m.r10 + m.r01 * m.r11 + m.r02 * m.r12 = 0 := by
    have := congrArg M3.r01 hmt; dsimp [M3.mul, M3.transpose, M3.one] at this; linarith
  refine ⟨h00, h11, h01, ?_, ?_, ?_⟩ <;> dsimp [M3.transpose]
  · linarith [hc.2.2.2.2.2.2.1]
  · linarith [hc.2.2.2.2.2.2.2.1]
  · linarith [hc.2.2.2.2.2.2.2.2]

private lemma M3.isSO3_mul {a b : M3} (ha : a.IsSO3) (hb : b.IsSO3) : (M3.mul a b).IsSO3 := by
  have hat : M3.mul a.transpose a = M3.one := M3.transpose_mul_eq_one ha
  have hbt : M3.mul b.transpose b = M3.one := M3.transpose_mul_eq_one hb
  have hprod : M3.mul (M3.mul a b).transpose (M3.mul a b) = M3.one := by
    rw [M3.transpose_mul, M3.mul_assoc, ← M3.mul_assoc a.transpose a b, hat, M3.one_mul, hbt]
  have hc0 : (M3.mul a b).r00 ^ 2 + (M3.mul a b).r10 ^ 2 + (M3.mul a b).r20 ^ 2 = 1 := by
    have := congrArg M3.r00 hprod; dsimp [M3.mul, M3.transpose, M3.one] at this ⊢; linarith
  have hc1 : (M3.mul a b).r01 ^ 2 + (M3.mul a b).r11 ^ 2 + (M3.mul a b).r21 ^ 2 = 1 := by
    have := congrArg M3.r11 hprod; dsimp [M3.mul, M3.transpose, M3.one] at this ⊢; linarith
  have h01 : (M3.mul a b).r00 * (M3.mul a b).r01 + (M3.mul a b).r10 * (M3.mul a b).r11 +
      (M3.mul a b).r20 * (M3.mul a b).r21 = 0 := by
    have := congrArg M3.r01 hprod; dsimp [M3.mul, M3.transpose, M3.one] at this ⊢; linarith
  rcases M3.cofactors ha with ⟨ca00, ca01, ca02, ca10, ca11, ca12, ca20, ca21, ca22⟩
  rcases hb with ⟨_, _, _, hb02, hb12, hb22⟩
  refine ⟨hc0, hc1, h01, ?_, ?_, ?_⟩ <;> dsimp [M3.mul] <;> simp only [hb02, hb12, hb22]
  · linear_combination (b.r20 * b.r11 - b.r10 * b.r21) * ca00 +
      (b.r00 * b.r21 - b.r20 * b.r01) * ca01 + (b.r10 * b.r01 - b.r00 * b.r11) * ca02
  · linear_combination (b.r20 * b.r11 - b.r10 * b.r21) * ca10 +
      (b.r00 * b.r21 - b.r20 * b.r01) * ca11 + (b.r10 * b.r01 - b.r00 * b.r11) * ca12
  · linear_combination (b.r20 * b.r11 - b.r10 * b.r21) * ca20 +
      (b.r00 * b.r21 - b.r20 * b.r01) * ca21 + (b.r10 * b.r01 - b.r00 * b.r11) * ca22

/-- The double covering homomorphism `Φ : S³ → SO(3)`. -/
private def phiMat (q : Q) : M3 :=
  ⟨q.w ^ 2 + q.x ^ 2 - q.y ^ 2 - q.z ^ 2,
   2 * (q.x * q.y - q.w * q.z),
   2 * (q.x * q.z + q.w * q.y),
   2 * (q.x * q.y + q.w * q.z),
   q.w ^ 2 - q.x ^ 2 + q.y ^ 2 - q.z ^ 2,
   2 * (q.y * q.z - q.w * q.x),
   2 * (q.x * q.z - q.w * q.y),
   2 * (q.y * q.z + q.w * q.x),
   q.w ^ 2 - q.x ^ 2 - q.y ^ 2 + q.z ^ 2⟩

private lemma phiMat_mul (a b : Q) :
    phiMat (Q.mul a b) = M3.mul (phiMat a) (phiMat b) := by
  apply M3.mk_eq <;> dsimp [phiMat, Q.mul, M3.mul] <;> ring

private lemma phiMat_conj (a : Q) : phiMat a.conj = (phiMat a).transpose := by
  apply M3.mk_eq <;> dsimp [phiMat, Q.conj, M3.transpose] <;> ring

private lemma phiMat_eq_one_iff {q : Q} (hq : q.normSq = 1) :
    phiMat q = M3.one → q = Q.one ∨ q = Q.one.qneg := by
  intro h
  have h00 := congrArg M3.r00 h
  have h11 := congrArg M3.r11 h
  have h22 := congrArg M3.r22 h
  dsimp [phiMat, M3.one] at h00 h11 h22
  dsimp [Q.normSq] at hq
  have hx : q.x = 0 := by nlinarith
  have hy : q.y = 0 := by nlinarith
  have hz : q.z = 0 := by nlinarith
  have hw : q.w = 1 ∨ q.w = -1 := by
    have : (q.w - 1) * (q.w + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h1 | h1
    · left; linarith
    · right; linarith
  rcases hw with hw | hw
  · left; exact Q.mk_eq hw hx hy hz
  · right; exact Q.mk_eq hw (by simpa [Q.one, Q.qneg] using hx)
      (by simpa [Q.one, Q.qneg] using hy) (by simpa [Q.one, Q.qneg] using hz)

/-- Local section `s₀ : {M ∈ SO(3) | 1 + tr(M) > 0} → S³` with positive scalar part. -/
private noncomputable def s0 (m : M3) : Q :=
  let t := 1 + m.trace
  let s := 2 * Real.sqrt t
  ⟨t / s, (m.r21 - m.r12) / s, (m.r02 - m.r20) / s, (m.r10 - m.r01) / s⟩

private lemma s0_alg {m : M3} (hm : m.IsSO3) :
    let t := 1 + m.trace
    let px := m.r21 - m.r12
    let py := m.r02 - m.r20
    let pz := m.r10 - m.r01
    t ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2 = 4 * t ∧
    t ^ 2 + px ^ 2 - py ^ 2 - pz ^ 2 = 4 * t * m.r00 ∧
    t ^ 2 - px ^ 2 + py ^ 2 - pz ^ 2 = 4 * t * m.r11 ∧
    t ^ 2 - px ^ 2 - py ^ 2 + pz ^ 2 = 4 * t * m.r22 ∧
    px * py = t * (m.r10 + m.r01) ∧
    px * pz = t * (m.r20 + m.r02) ∧
    py * pz = t * (m.r21 + m.r12) := by
  have hmt := M3.mul_transpose_eq_one hm
  have htm := M3.transpose_mul_eq_one hm
  rcases M3.cofactors hm with ⟨c00, c01, c02, c10, c11, c12, c20, c21, c22⟩
  have hr0 : m.r00 ^ 2 + m.r01 ^ 2 + m.r02 ^ 2 = 1 := by
    have := congrArg M3.r00 hmt; dsimp [M3.mul, M3.transpose, M3.one] at this; linarith
  have hr1 : m.r10 ^ 2 + m.r11 ^ 2 + m.r12 ^ 2 = 1 := by
    have := congrArg M3.r11 hmt; dsimp [M3.mul, M3.transpose, M3.one] at this; linarith
  have hr2 : m.r20 ^ 2 + m.r21 ^ 2 + m.r22 ^ 2 = 1 := by
    have := congrArg M3.r22 hmt; dsimp [M3.mul, M3.transpose, M3.one] at this; linarith
  have hr01 : m.r00 * m.r10 + m.r01 * m.r11 + m.r02 * m.r12 = 0 := by
    have := congrArg M3.r01 hmt; dsimp [M3.mul, M3.transpose, M3.one] at this; linarith
  have hr02 : m.r00 * m.r20 + m.r01 * m.r21 + m.r02 * m.r22 = 0 := by
    have := congrArg M3.r02 hmt; dsimp [M3.mul, M3.transpose, M3.one] at this; linarith
  have hr12 : m.r10 * m.r20 + m.r11 * m.r21 + m.r12 * m.r22 = 0 := by
    have := congrArg M3.r12 hmt; dsimp [M3.mul, M3.transpose, M3.one] at this; linarith
  have hc0 : m.r00 ^ 2 + m.r10 ^ 2 + m.r20 ^ 2 = 1 := by
    have := congrArg M3.r00 htm; dsimp [M3.mul, M3.transpose, M3.one] at this; linarith
  have hc1 : m.r01 ^ 2 + m.r11 ^ 2 + m.r21 ^ 2 = 1 := by
    have := congrArg M3.r11 htm; dsimp [M3.mul, M3.transpose, M3.one] at this; linarith
  have hc2 : m.r02 ^ 2 + m.r12 ^ 2 + m.r22 ^ 2 = 1 := by
    have := congrArg M3.r22 htm; dsimp [M3.mul, M3.transpose, M3.one] at this; linarith
  have hc01 : m.r00 * m.r01 + m.r10 * m.r11 + m.r20 * m.r21 = 0 := by
    have := congrArg M3.r01 htm; dsimp [M3.mul, M3.transpose, M3.one] at this; linarith
  have hc02 : m.r00 * m.r02 + m.r10 * m.r12 + m.r20 * m.r22 = 0 := by
    have := congrArg M3.r02 htm; dsimp [M3.mul, M3.transpose, M3.one] at this; linarith
  have hc12 : m.r01 * m.r02 + m.r11 * m.r12 + m.r21 * m.r22 = 0 := by
    have := congrArg M3.r12 htm; dsimp [M3.mul, M3.transpose, M3.one] at this; linarith
  dsimp only [M3.trace]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination hr0 + hr1 + hr2 + 2 * c00 + 2 * c11 + 2 * c22
  · linear_combination -hr0 + hr1 + hr2 - 2 * hc0 + 2 * c00 - 2 * c11 - 2 * c22
  · linear_combination hr0 - hr1 + hr2 - 2 * hc1 - 2 * c00 + 2 * c11 - 2 * c22
  · linear_combination hr0 + hr1 - hr2 - 2 * hc2 - 2 * c00 - 2 * c11 + 2 * c22
  · linear_combination c10 + c01 - hc01 - hr01
  · linear_combination c20 + c02 - hc02 - hr02
  · linear_combination c21 + c12 - hc12 - hr12

private lemma s0_normSq {m : M3} (hm : m.IsSO3) (ht : 0 < 1 + m.trace) :
    (s0 m).normSq = 1 := by
  have h1 := (s0_alg hm).1
  have hsne : 2 * Real.sqrt (1 + m.trace) ≠ 0 :=
    mul_ne_zero two_ne_zero (Real.sqrt_ne_zero'.mpr ht)
  dsimp [s0, Q.normSq]
  field_simp [hsne]
  rw [Real.sq_sqrt ht.le]; linarith

private lemma phiMat_s0 {m : M3} (hm : m.IsSO3) (ht : 0 < 1 + m.trace) :
    phiMat (s0 m) = m := by
  rcases s0_alg hm with ⟨_, h00, h11, h22, hxy, hxz, hyz⟩
  have hsne : 2 * Real.sqrt (1 + m.trace) ≠ 0 :=
    mul_ne_zero two_ne_zero (Real.sqrt_ne_zero'.mpr ht)
  apply M3.mk_eq <;> dsimp [phiMat, s0] <;> field_simp [hsne] <;>
    rw [Real.sq_sqrt ht.le] <;> linarith

private lemma s0_w_pos {m : M3} (ht : 0 < 1 + m.trace) : 0 < (s0 m).w := by
  dsimp [s0]
  exact div_pos ht (mul_pos two_pos (Real.sqrt_pos.mpr ht))

private lemma s0_w_gt {m : M3} (ht : 5 / 2 < m.trace) : 7 / 8 < (s0 m).w := by
  have htp : 0 < 1 + m.trace := by linarith
  have hwpos : 0 < (s0 m).w := s0_w_pos htp
  have hwsq : (s0 m).w ^ 2 = (1 + m.trace) / 4 := by
    dsimp [s0]
    rw [div_pow, mul_pow, Real.sq_sqrt htp.le]
    field_simp [htp.ne']
    ring
  nlinarith

private lemma s0_phiMat_eq {q : Q} (hq : q.normSq = 1) (hw : 0 < q.w) :
    s0 (phiMat q) = q := by
  have htr : 1 + (phiMat q).trace = 4 * q.w ^ 2 := by
    dsimp [phiMat, M3.trace, Q.normSq] at hq ⊢; linarith
  have htp : 0 < 1 + (phiMat q).trace := by nlinarith
  have hsq : Real.sqrt (1 + (phiMat q).trace) = 2 * q.w := by
    rw [htr, show (4 * q.w ^ 2 : ℝ) = (2 * q.w) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  apply Q.mk_eq <;> dsimp [s0, phiMat, M3.trace] <;>
    rw [show 1 + (q.w ^ 2 + q.x ^ 2 - q.y ^ 2 - q.z ^ 2 +
      (q.w ^ 2 - q.x ^ 2 + q.y ^ 2 - q.z ^ 2) +
      (q.w ^ 2 - q.x ^ 2 - q.y ^ 2 + q.z ^ 2)) = 4 * q.w ^ 2 by
        dsimp [Q.normSq] at hq; linarith,
      show (4 * q.w ^ 2 : ℝ) = (2 * q.w) ^ 2 by ring,
      Real.sqrt_sq (by linarith)] <;>
    field_simp [hw.ne'] <;> ring

/-- Completing an orthonormal `2`-frame in `ℝ^3` to a right-handed `SO(3)` matrix. -/
private def rotOfFrame (p : Stiefel2 3) : M3 :=
  let a0 := p.1.1 0; let a1 := p.1.1 1; let a2 := p.1.1 2
  let b0 := p.1.2 0; let b1 := p.1.2 1; let b2 := p.1.2 2
  ⟨a0, b0, a1 * b2 - a2 * b1,
   a1, b1, a2 * b0 - a0 * b2,
   a2, b2, a0 * b1 - a1 * b0⟩

private lemma stiefel3_eqs (p : Stiefel2 3) :
    p.1.1 0 ^ 2 + p.1.1 1 ^ 2 + p.1.1 2 ^ 2 = 1 ∧
    p.1.2 0 ^ 2 + p.1.2 1 ^ 2 + p.1.2 2 ^ 2 = 1 ∧
    p.1.1 0 * p.1.2 0 + p.1.1 1 * p.1.2 1 + p.1.1 2 * p.1.2 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [Fin.sum_univ_three] using p.2.1
  · simpa [Fin.sum_univ_three] using p.2.2.1
  · simpa [Fin.sum_univ_three] using p.2.2.2

private lemma rotOfFrame_isSO3 (p : Stiefel2 3) : (rotOfFrame p).IsSO3 := by
  rcases stiefel3_eqs p with ⟨h1, h2, h12⟩
  exact ⟨h1, h2, h12, rfl, rfl, rfl⟩

private def relM (p q : Stiefel2 3) : M3 :=
  M3.mul (rotOfFrame p).transpose (rotOfFrame q)

private lemma relM_isSO3 (p q : Stiefel2 3) : (relM p q).IsSO3 :=
  M3.isSO3_mul (M3.isSO3_transpose (rotOfFrame_isSO3 p)) (rotOfFrame_isSO3 q)

private lemma relM_self_trace (p : Stiefel2 3) : (relM p p).trace = 3 := by
  dsimp [relM]
  rw [M3.transpose_mul_eq_one (rotOfFrame_isSO3 p)]
  dsimp [M3.one, M3.trace]; norm_num

private noncomputable def relQuat (p q : Stiefel2 3) : Q :=
  s0 (relM p q)

private lemma rotOfFrame_antipodal (p : Stiefel2 3) :
    rotOfFrame (antipodalFun p) = M3.mul (rotOfFrame p) (phiMat Q.qk) := by
  apply M3.mk_eq <;> dsimp [rotOfFrame, antipodalFun, phiMat, Q.qk, M3.mul] <;> ring

private lemma q_conj_qk (q : Q) :
    Q.mul (Q.mul Q.qk.conj q) Q.qk = ⟨q.w, -q.x, -q.y, q.z⟩ := by
  apply Q.mk_eq <;> dsimp [Q.mul, Q.conj, Q.qk] <;> ring

private lemma relQuat_antipodal (p q : Stiefel2 3) (ht : 0 < 1 + (relM p q).trace) :
    relQuat (antipodalFun p) (antipodalFun q) =
      Q.mul (Q.mul Q.qk.conj (relQuat p q)) Q.qk := by
  have hqk : Q.qk.normSq = 1 := by dsimp [Q.qk, Q.normSq]; norm_num
  have hrq : (relQuat p q).normSq = 1 := s0_normSq (relM_isSO3 p q) ht
  have hmat : relM (antipodalFun p) (antipodalFun q) =
      phiMat (Q.mul (Q.mul Q.qk.conj (relQuat p q)) Q.qk) := by
    rw [phiMat_mul, phiMat_mul, phiMat_conj, relQuat, phiMat_s0 (relM_isSO3 p q) ht]
    dsimp only [relM]
    rw [rotOfFrame_antipodal p, rotOfFrame_antipodal q, M3.transpose_mul]
    simp only [M3.mul_assoc]
  rw [relQuat, hmat, s0_phiMat_eq]
  · rw [Q.normSq_mul, Q.normSq_mul, Q.normSq_conj, hqk, hrq]; ring
  · rw [q_conj_qk]; exact s0_w_pos ht

private lemma trace_antipodal_lt {p q : Stiefel2 3} (h : 5 / 2 < (relM p q).trace) :
    ¬ 5 / 2 < (relM (antipodalFun p) q).trace := by
  intro h2
  have hc2p := M3.col2_norm (rotOfFrame_isSO3 p)
  have hc2q := M3.col2_norm (rotOfFrame_isSO3 q)
  set rp := rotOfFrame p
  set rq := rotOfFrame q
  have hsum : (relM p q).trace + (relM (antipodalFun p) q).trace =
      2 * (rp.r02 * rq.r02 + rp.r12 * rq.r12 + rp.r22 * rq.r22) := by
    dsimp [relM, M3.trace, M3.mul, M3.transpose]
    rw [rotOfFrame_antipodal]
    dsimp [M3.mul, phiMat, Q.qk, rp, rq]; ring
  nlinarith [sq_nonneg (rp.r02 - rq.r02), sq_nonneg (rp.r12 - rq.r12),
    sq_nonneg (rp.r22 - rq.r22)]

/-- Lift `Φ : S³ → V_{3, 2}` taking `q` to the first two columns of `phiMat q`. -/
private def phiFrame (q : Q) (hq : q.normSq = 1) : Stiefel2 3 :=
  let m := phiMat q
  ⟨(![m.r00, m.r10, m.r20], ![m.r01, m.r11, m.r21]),
    by
      rw [Fin.sum_univ_three]
      dsimp [m, phiMat, Q.normSq] at hq ⊢
      linear_combination (q.w ^ 2 + q.x ^ 2 + q.y ^ 2 + q.z ^ 2 + 1) * hq,
    by
      rw [Fin.sum_univ_three]
      dsimp [m, phiMat, Q.normSq] at hq ⊢
      linear_combination (q.w ^ 2 + q.x ^ 2 + q.y ^ 2 + q.z ^ 2 + 1) * hq,
    by
      rw [Fin.sum_univ_three]
      dsimp [m, phiMat]; ring⟩

private lemma rotOfFrame_phiFrame (q : Q) (hq : q.normSq = 1) :
    rotOfFrame (phiFrame q hq) = phiMat q := by
  dsimp [Q.normSq] at hq
  apply M3.mk_eq <;> dsimp [rotOfFrame, phiFrame, phiMat]
  · linear_combination 2 * (q.x * q.z + q.w * q.y) * hq
  · linear_combination 2 * (q.y * q.z - q.w * q.x) * hq
  · linear_combination (q.w ^ 2 - q.x ^ 2 - q.y ^ 2 + q.z ^ 2) * hq

private lemma relQuat_phiFrame {a b : Q} (ha : a.normSq = 1) (hb : b.normSq = 1)
    (hw : 0 < (Q.mul a.conj b).w) :
    relQuat (phiFrame a ha) (phiFrame b hb) = Q.mul a.conj b := by
  dsimp [relQuat, relM]
  rw [rotOfFrame_phiFrame a ha, rotOfFrame_phiFrame b hb, ← phiMat_conj, ← phiMat_mul]
  exact s0_phiMat_eq (by rw [Q.normSq_mul, Q.normSq_conj, ha, hb, mul_one]) hw

/-- Second witness `f₂(v₁, v₂) = (v₁, -v₂)` in `F(V_{3, 2})`. -/
private def flipFun (p : Stiefel2 3) : Stiefel2 3 :=
  ⟨(p.1.1, -p.1.2), p.2.1,
    (Finset.sum_congr rfl fun i _ => neg_sq (p.1.2 i)).trans p.2.2.1,
    (Finset.sum_congr rfl fun i _ => mul_neg (p.1.1 i) (p.1.2 i)).trans
      (by rw [Finset.sum_neg_distrib, p.2.2.2, neg_zero])⟩

private def flipMap : C(Stiefel2 3, Stiefel2 3) :=
  ⟨flipFun,
    Continuous.subtype_mk
      ((continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_snd.comp continuous_subtype_val).neg)
      _⟩

private lemma flipMap_mem_orbit : flipMap ∈ OrbitPreservingSet 3 := by
  intro x
  apply Quotient.sound
  right
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · ext i; rfl

private lemma id_mem_orbit : ContinuousMap.id (Stiefel2 3) ∈ OrbitPreservingSet 3 := by
  intro x
  exact Quotient.sound (Or.inr rfl)

private lemma flipFun_phiFrame (q : Q) (hq : q.normSq = 1) :
    flipFun (phiFrame q hq) =
      phiFrame (Q.mul q Q.qi) (by rw [Q.normSq_mul, hq]; dsimp [Q.qi, Q.normSq]; norm_num) := by
  apply Subtype.ext
  apply Prod.ext <;> ext i <;> fin_cases i <;>
    dsimp [flipFun, phiFrame, phiMat, Q.mul, Q.qi] <;> ring

private lemma antipodalFun_phiFrame (q : Q) (hq : q.normSq = 1) :
    antipodalFun (phiFrame q hq) =
      phiFrame (Q.mul q Q.qk) (by rw [Q.normSq_mul, hq]; dsimp [Q.qk, Q.normSq]; norm_num) := by
  apply Subtype.ext
  apply Prod.ext <;> ext i <;> fin_cases i <;>
    dsimp [antipodalFun, phiFrame, phiMat, Q.mul, Q.qk] <;> ring

/-- Explicit rotation homotopy proving `antipodal n ≃ id` for every `n`. -/
private noncomputable def antipodalHomotopy (n : ℕ) :
    ContinuousMap.Homotopy (ContinuousMap.id (Stiefel2 n)) (antipodal n) where
  toFun := fun tx =>
    let θ := Real.pi * (tx.1 : ℝ)
    let v1 := tx.2.1.1
    let v2 := tx.2.1.2
    ⟨(fun i => Real.cos θ * v1 i + Real.sin θ * v2 i,
      fun i => -Real.sin θ * v1 i + Real.cos θ * v2 i),
      by
        have h1 := tx.2.2.1; have h2 := tx.2.2.2.1; have h12 := tx.2.2.2.2
        have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
        have hexp : ∀ i : Fin n,
            (Real.cos θ * v1 i + Real.sin θ * v2 i) ^ 2 =
              Real.cos θ ^ 2 * v1 i ^ 2 + 2 * Real.cos θ * Real.sin θ * (v1 i * v2 i) +
                Real.sin θ ^ 2 * v2 i ^ 2 := fun i => by ring
        simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [h1, h2, h12]
        nlinarith,
      by
        have h1 := tx.2.2.1; have h2 := tx.2.2.2.1; have h12 := tx.2.2.2.2
        have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
        have hexp : ∀ i : Fin n,
            (-Real.sin θ * v1 i + Real.cos θ * v2 i) ^ 2 =
              Real.sin θ ^ 2 * v1 i ^ 2 - 2 * Real.cos θ * Real.sin θ * (v1 i * v2 i) +
                Real.cos θ ^ 2 * v2 i ^ 2 := fun i => by ring
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [h1, h2, h12]
        nlinarith,
      by
        have h1 := tx.2.2.1; have h2 := tx.2.2.2.1; have h12 := tx.2.2.2.2
        have hexp : ∀ i : Fin n,
            (Real.cos θ * v1 i + Real.sin θ * v2 i) *
              (-Real.sin θ * v1 i + Real.cos θ * v2 i) =
              -(Real.cos θ * Real.sin θ) * v1 i ^ 2 +
                (Real.cos θ ^ 2 - Real.sin θ ^ 2) * (v1 i * v2 i) +
                (Real.cos θ * Real.sin θ) * v2 i ^ 2 := fun i => by ring
        simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [h1, h2, h12]
        ring⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine Continuous.prodMk ?_ ?_ <;> apply continuous_pi <;> intro i
    · have hθ : Continuous fun tx : unitInterval × Stiefel2 n => Real.pi * (tx.1 : ℝ) :=
        continuous_const.mul (continuous_subtype_val.comp continuous_fst)
      have hv1 : Continuous fun tx : unitInterval × Stiefel2 n => tx.2.1.1 i :=
        (continuous_apply i).comp (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
      have hv2 : Continuous fun tx : unitInterval × Stiefel2 n => tx.2.1.2 i :=
        (continuous_apply i).comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
      exact (Real.continuous_cos.comp hθ).mul hv1 |>.add ((Real.continuous_sin.comp hθ).mul hv2)
    · have hθ : Continuous fun tx : unitInterval × Stiefel2 n => Real.pi * (tx.1 : ℝ) :=
        continuous_const.mul (continuous_subtype_val.comp continuous_fst)
      have hv1 : Continuous fun tx : unitInterval × Stiefel2 n => tx.2.1.1 i :=
        (continuous_apply i).comp (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
      have hv2 : Continuous fun tx : unitInterval × Stiefel2 n => tx.2.1.2 i :=
        (continuous_apply i).comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
      exact (Real.continuous_sin.comp hθ).neg.mul hv1 |>.add
        ((Real.continuous_cos.comp hθ).mul hv2)
  map_zero_left := by
    intro x
    apply Subtype.ext
    apply Prod.ext <;> ext i <;> simp
  map_one_left := by
    intro x
    apply Subtype.ext
    apply Prod.ext <;> ext i
    · change Real.cos (Real.pi * 1) * x.1.1 i + Real.sin (Real.pi * 1) * x.1.2 i = -x.1.1 i
      simp
    · change -Real.sin (Real.pi * 1) * x.1.1 i + Real.cos (Real.pi * 1) * x.1.2 i = -x.1.2 i
      simp

private lemma all_mem_homotopyOrbit {n : ℕ} (f : C(Stiefel2 n, Stiefel2 n)) :
    f ∈ HomotopyOrbitPreservingSet n := by
  left
  exact ⟨ContinuousMap.Homotopy.symm
    { toContinuousMap :=
        ⟨fun tx => f (antipodalHomotopy n (tx.1, tx.2)),
          f.continuous.comp (antipodalHomotopy n).continuous⟩
      map_zero_left := fun x => by simp
      map_one_left := fun x => by simp }⟩

private lemma orbit_subset_homotopyOrbit (n : ℕ) :
    OrbitPreservingSet n ⊆ HomotopyOrbitPreservingSet n :=
  fun f _ => all_mem_homotopyOrbit f

/-- Explicit free homotopy in `C(V_{3, 2}, V_{3, 2})` from `id` to `flipMap`. -/
private noncomputable def idToFlipHomotopy :
    C(unitInterval × Stiefel2 3, Stiefel2 3) where
  toFun := fun tx =>
    let θ := Real.pi * (tx.1 : ℝ)
    let a := tx.2.1.1
    let b := tx.2.1.2
    let c : Fin 3 → ℝ := ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]
    ⟨(a, fun i => Real.cos θ * b i + Real.sin θ * c i),
      tx.2.2.1,
      by
        rcases stiefel3_eqs tx.2 with ⟨h1, h2, h12⟩
        have hcs := Real.cos_sq_add_sin_sq θ
        have hc : c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 = 1 := by
          dsimp [c]
          linear_combination (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) * h1 + h2 -
            (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) * h12
        have hbc : b 0 * c 0 + b 1 * c 1 + b 2 * c 2 = 0 := by dsimp [c]; ring
        rw [Fin.sum_univ_three]
        linear_combination Real.cos θ ^ 2 * h2 + Real.sin θ ^ 2 * hc +
          2 * Real.cos θ * Real.sin θ * hbc + hcs,
      by
        rcases stiefel3_eqs tx.2 with ⟨_, _, h12⟩
        have hac : a 0 * c 0 + a 1 * c 1 + a 2 * c 2 = 0 := by dsimp [c]; ring
        rw [Fin.sum_univ_three]
        linear_combination Real.cos θ * h12 + Real.sin θ * hac⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine Continuous.prodMk ?_ ?_
    · exact continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
    · apply continuous_pi; intro i
      have hθ : Continuous fun tx : unitInterval × Stiefel2 3 => Real.pi * (tx.1 : ℝ) :=
        continuous_const.mul (continuous_subtype_val.comp continuous_fst)
      have ha : ∀ j : Fin 3, Continuous fun tx : unitInterval × Stiefel2 3 => tx.2.1.1 j :=
        fun j => (continuous_apply j).comp
          (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
      have hb : ∀ j : Fin 3, Continuous fun tx : unitInterval × Stiefel2 3 => tx.2.1.2 j :=
        fun j => (continuous_apply j).comp
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
      have hc : Continuous fun tx : unitInterval × Stiefel2 3 =>
          (![tx.2.1.1 1 * tx.2.1.2 2 - tx.2.1.1 2 * tx.2.1.2 1,
             tx.2.1.1 2 * tx.2.1.2 0 - tx.2.1.1 0 * tx.2.1.2 2,
             tx.2.1.1 0 * tx.2.1.2 1 - tx.2.1.1 1 * tx.2.1.2 0] : Fin 3 → ℝ) i := by
        fin_cases i
        · exact ((ha 1).mul (hb 2)).sub ((ha 2).mul (hb 1))
        · exact ((ha 2).mul (hb 0)).sub ((ha 0).mul (hb 2))
        · exact ((ha 0).mul (hb 1)).sub ((ha 1).mul (hb 0))
      exact ((Real.continuous_cos.comp hθ).mul (hb i)).add
        ((Real.continuous_sin.comp hθ).mul hc)

private lemma joined_id_flip_in_homotopyOrbit :
    Joined
      (⟨ContinuousMap.id (Stiefel2 3), all_mem_homotopyOrbit _⟩ : HomotopyOrbitPreserving 3)
      ⟨flipMap, all_mem_homotopyOrbit _⟩ := by
  let pC : C(unitInterval, C(Stiefel2 3, Stiefel2 3)) := ContinuousMap.curry idToFlipHomotopy
  refine ⟨⟨⟨fun t => ⟨pC t, all_mem_homotopyOrbit _⟩,
    Continuous.subtype_mk pC.continuous _⟩, ?_, ?_⟩⟩
  · apply Subtype.ext; ext x i
    · rfl
    · change Real.cos (Real.pi * 0) * x.1.2 i + Real.sin (Real.pi * 0) * _ = x.1.2 i
      simp
  · apply Subtype.ext; ext x i
    · rfl
    · change Real.cos (Real.pi * 1) * x.1.2 i + Real.sin (Real.pi * 1) * _ = -x.1.2 i
      simp

private lemma compactSpace_stiefel3 : CompactSpace (Stiefel2 3) := by
  let S : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
    {p | (∑ i, p.1 i ^ 2) = 1 ∧ (∑ i, p.2 i ^ 2) = 1 ∧ (∑ i, p.1 i * p.2 i) = 0}
  have hS_closed : IsClosed S := by
    have hc1 : Continuous fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => ∑ i, p.1 i ^ 2 :=
      continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_fst).pow 2
    have hc2 : Continuous fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => ∑ i, p.2 i ^ 2 :=
      continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_snd).pow 2
    have hc3 : Continuous fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => ∑ i, p.1 i * p.2 i :=
      continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)
    exact (isClosed_eq hc1 continuous_const).inter
      ((isClosed_eq hc2 continuous_const).inter (isClosed_eq hc3 continuous_const))
  let B : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
    (Set.univ.pi fun _ : Fin 3 => Set.Icc (-1 : ℝ) 1) ×ˢ
      (Set.univ.pi fun _ : Fin 3 => Set.Icc (-1 : ℝ) 1)
  have hB_compact : IsCompact B :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hsub : S ⊆ B := by
    rintro ⟨u, v⟩ ⟨hu, hv, _⟩
    dsimp only at hu hv
    constructor
    · intro i _
      have hsq : u i ^ 2 ≤ 1 := by
        have := Finset.single_le_sum (f := fun j : Fin 3 => u j ^ 2)
          (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)
        linarith
      exact ⟨by change -1 ≤ u i; nlinarith, by change u i ≤ 1; nlinarith⟩
    · intro i _
      have hsq : v i ^ 2 ≤ 1 := by
        have := Finset.single_le_sum (f := fun j : Fin 3 => v j ^ 2)
          (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
        linarith
      exact ⟨by change -1 ≤ v i; nlinarith, by change v i ≤ 1; nlinarith⟩
  exact isCompact_iff_compactSpace.mp (hB_compact.of_isClosed_subset hS_closed hsub)

/-- The half-turn lift `γ(s) = cos(πs/2) + sin(πs/2) k` in `S³` from `1` to `k`. -/
private noncomputable def gammaQ (s : unitInterval) : Q :=
  ⟨Real.cos (Real.pi * (s : ℝ) / 2), 0, 0, Real.sin (Real.pi * (s : ℝ) / 2)⟩

private lemma gammaQ_normSq (s : unitInterval) : (gammaQ s).normSq = 1 := by
  dsimp [gammaQ, Q.normSq]
  have := Real.cos_sq_add_sin_sq (Real.pi * (s : ℝ) / 2)
  linarith

private lemma gammaQ_zero : gammaQ 0 = Q.one := by
  apply Q.mk_eq <;> simp [gammaQ, Q.one]

private lemma gammaQ_one : gammaQ 1 = Q.qk := by
  apply Q.mk_eq <;> simp [gammaQ, Q.qk]

private lemma gammaQ_step_mul (s t : unitInterval) :
    Q.mul (gammaQ s).conj (gammaQ t) =
      ⟨Real.cos (Real.pi * ((t : ℝ) - (s : ℝ)) / 2), 0, 0,
       Real.sin (Real.pi * ((t : ℝ) - (s : ℝ)) / 2)⟩ := by
  have hsub : Real.pi * ((t : ℝ) - (s : ℝ)) / 2 =
      Real.pi * (t : ℝ) / 2 - Real.pi * (s : ℝ) / 2 := by ring
  apply Q.mk_eq <;> dsimp [Q.mul, Q.conj, gammaQ]
  · rw [hsub, Real.cos_sub]; ring
  · ring
  · ring
  · rw [hsub, Real.sin_sub]; ring

private lemma continuous_gammaFrame :
    Continuous fun s : unitInterval => phiFrame (gammaQ s) (gammaQ_normSq s) := by
  have hθ : Continuous fun s : unitInterval => Real.pi * (s : ℝ) / 2 :=
    (continuous_const.mul continuous_subtype_val).div_const 2
  have hc := Real.continuous_cos.comp hθ
  have hs := Real.continuous_sin.comp hθ
  apply Continuous.subtype_mk
  refine Continuous.prodMk ?_ ?_ <;> apply continuous_pi <;> intro i <;>
    fin_cases i <;> dsimp [phiFrame, phiMat, gammaQ]
  · exact (((hc.pow 2).add continuous_const).sub continuous_const).sub (hs.pow 2)
  · exact continuous_const.mul (continuous_const.add (hc.mul hs))
  · exact (show (fun s : unitInterval =>
      2 * (0 * Real.sin (Real.pi * (s : ℝ) / 2) - Real.cos (Real.pi * (s : ℝ) / 2) * 0)) =
      fun _ => 0 by ext; ring) ▸ continuous_const
  · exact continuous_const.mul (continuous_const.sub (hc.mul hs))
  · exact (((hc.pow 2).sub continuous_const).add continuous_const).sub (hs.pow 2)
  · exact (show (fun s : unitInterval =>
      2 * (0 * Real.sin (Real.pi * (s : ℝ) / 2) + Real.cos (Real.pi * (s : ℝ) / 2) * 0)) =
      fun _ => 0 by ext; ring) ▸ continuous_const

/-- Discrete grid coordinate `k / N ∈ [0, 1]`. -/
private noncomputable def gridPt (N : ℕ) (k : ℕ) (hk : k ≤ N) : unitInterval :=
  ⟨(k : ℝ) / (N : ℝ),
    div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N),
    by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp [Nat.le_zero.mp hk]
      · exact (div_le_one (Nat.cast_pos.mpr hN)).mpr (Nat.cast_le.mpr hk)⟩

/-- Left-associated discrete horizontal holonomy product along row `i` up to column `m`. -/
private noncomputable def rowProd (h : unitInterval → unitInterval → Stiefel2 3)
    (N : ℕ) (i : ℕ) (hi : i ≤ N) : (m : ℕ) → m ≤ N → Q
  | 0, _ => Q.one
  | m + 1, hm =>
    Q.mul (rowProd h N i hi m (Nat.le_of_succ_le hm))
      (relQuat (h (gridPt N i hi) (gridPt N m (Nat.le_of_succ_le hm)))
        (h (gridPt N i hi) (gridPt N (m + 1) hm)))

private lemma continuous_relTrace_of_continuous {X : Type*} [TopologicalSpace X]
    {u v : X → Stiefel2 3} (hu : Continuous u) (hv : Continuous v) :
    Continuous fun x => (relM (u x) (v x)).trace := by
  have hcol : ∀ (w : X → Stiefel2 3), Continuous w →
      ∀ j : Fin 3, Continuous (fun x => (w x).1.1 j) ∧ Continuous (fun x => (w x).1.2 j) :=
    fun w hw j =>
      ⟨(continuous_apply j).comp (continuous_fst.comp (continuous_subtype_val.comp hw)),
       (continuous_apply j).comp (continuous_snd.comp (continuous_subtype_val.comp hw))⟩
  have hu0 := (hcol u hu 0).1; have hu1 := (hcol u hu 1).1; have hu2 := (hcol u hu 2).1
  have hb0 := (hcol u hu 0).2; have hb1 := (hcol u hu 1).2; have hb2 := (hcol u hu 2).2
  have hv0 := (hcol v hv 0).1; have hv1 := (hcol v hv 1).1; have hv2 := (hcol v hv 2).1
  have hc0 := (hcol v hv 0).2; have hc1 := (hcol v hv 1).2; have hc2 := (hcol v hv 2).2
  have hru02 := (hu1.mul hb2).sub (hu2.mul hb1)
  have hru12 := (hu2.mul hb0).sub (hu0.mul hb2)
  have hru22 := (hu0.mul hb1).sub (hu1.mul hb0)
  have hrv02 := (hv1.mul hc2).sub (hv2.mul hc1)
  have hrv12 := (hv2.mul hc0).sub (hv0.mul hc2)
  have hrv22 := (hv0.mul hc1).sub (hv1.mul hc0)
  dsimp [relM, M3.trace, M3.mul, M3.transpose, rotOfFrame]
  exact (((hu0.mul hv0).add (hu1.mul hv1)).add (hu2.mul hv2)).add
    (((hb0.mul hc0).add (hb1.mul hc1)).add (hb2.mul hc2)) |>.add
    (((hru02.mul hrv02).add (hru12.mul hrv12)).add (hru22.mul hrv22))

private lemma continuous_eval_stiefel3 :
    Continuous (fun fx : C(Stiefel2 3, Stiefel2 3) × Stiefel2 3 => fx.1 fx.2) := by
  let _ : CompactSpace (Stiefel2 3) := compactSpace_stiefel3
  exact continuous_eval

private lemma not_joined_id_flip_in_orbit :
    ¬ Joined
      (⟨ContinuousMap.id (Stiefel2 3), id_mem_orbit⟩ : OrbitPreserving 3)
      ⟨flipMap, flipMap_mem_orbit⟩ := by
  rintro ⟨g⟩
  have hcont_eval := continuous_eval_stiefel3
  let h : unitInterval → unitInterval → Stiefel2 3 :=
    fun t s => (g t).1 (phiFrame (gammaQ s) (gammaQ_normSq s))
  have hh_cont : Continuous (fun ts : unitInterval × unitInterval => h ts.1 ts.2) :=
    hcont_eval.comp
      ((continuous_subtype_val.comp (g.continuous.comp continuous_fst)).prodMk
        (continuous_gammaFrame.comp continuous_snd))
  let F : (unitInterval × unitInterval) × (unitInterval × unitInterval) → ℝ :=
    fun uv => (relM (h uv.1.1 uv.1.2) (h uv.2.1 uv.2.2)).trace
  have hF_uc : UniformContinuous F :=
    CompactSpace.uniformContinuous_of_continuous
      (continuous_relTrace_of_continuous (hh_cont.comp continuous_fst)
        (hh_cont.comp continuous_snd))
  rcases Metric.uniformContinuous_iff.mp hF_uc (1 / 2) (by norm_num) with ⟨δ, hδ, hδ_spec⟩
  rcases exists_nat_one_div_lt hδ with ⟨M, hM⟩
  let N : ℕ := M + 2
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_lt : (1 : ℝ) / (N : ℝ) < δ := by
    have hle : (M : ℝ) + 1 ≤ (N : ℝ) := by dsimp [N]; push_cast; linarith
    exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hle) hM
  have hclose : ∀ (t s t' s' : unitInterval),
      |(t : ℝ) - (t' : ℝ)| ≤ 1 / (N : ℝ) → |(s : ℝ) - (s' : ℝ)| ≤ 1 / (N : ℝ) →
      5 / 2 < (relM (h t s) (h t' s')).trace := by
    intro t s t' s' ht hs
    have hd : dist ((t, s), (t', s')) ((t, s), (t, s)) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Prod.dist_eq]
      exact max_lt
        (lt_of_le_of_lt (by rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]; exact ht) hN_lt)
        (lt_of_le_of_lt (by rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]; exact hs) hN_lt)
    have hdiff := hδ_spec hd
    rw [Real.dist_eq] at hdiff
    have hdiag : F ((t, s), (t, s)) = 3 := relM_self_trace (h t s)
    dsimp [F] at hdiff hdiag
    linarith [(abs_lt.mp hdiff).1]
  have hH_tr : ∀ (i : ℕ) (hi : i ≤ N) (j : ℕ) (hj : j + 1 ≤ N),
      5 / 2 < (relM (h (gridPt N i hi) (gridPt N j (Nat.le_of_succ_le hj)))
        (h (gridPt N i hi) (gridPt N (j + 1) hj))).trace := by
    intro i hi j hj
    apply hclose
    · simp
    · dsimp [gridPt]
      have : ((j : ℝ) / (N : ℝ) - ((j + 1 : ℕ) : ℝ) / (N : ℝ)) = -(1 / (N : ℝ)) := by
        push_cast; field_simp [hN_pos.ne']; ring
      rw [this, abs_neg, abs_of_pos (one_div_pos.mpr hN_pos)]
  have hV_tr : ∀ (i : ℕ) (hi : i + 1 ≤ N) (j : ℕ) (hj : j ≤ N),
      5 / 2 < (relM (h (gridPt N i (Nat.le_of_succ_le hi)) (gridPt N j hj))
        (h (gridPt N (i + 1) hi) (gridPt N j hj))).trace := by
    intro i hi j hj
    apply hclose
    · dsimp [gridPt]
      have : ((i : ℝ) / (N : ℝ) - ((i + 1 : ℕ) : ℝ) / (N : ℝ)) = -(1 / (N : ℝ)) := by
        push_cast; field_simp [hN_pos.ne']; ring
      rw [this, abs_neg, abs_of_pos (one_div_pos.mpr hN_pos)]
    · simp
  -- Plaquette commutativity around every grid square `(i, j)`.
  have hplaq : ∀ (i : ℕ) (hi : i + 1 ≤ N) (j : ℕ) (hj : j + 1 ≤ N),
      Q.mul
        (relQuat (h (gridPt N i (Nat.le_of_succ_le hi)) (gridPt N j (Nat.le_of_succ_le hj)))
          (h (gridPt N i (Nat.le_of_succ_le hi)) (gridPt N (j + 1) hj)))
        (relQuat (h (gridPt N i (Nat.le_of_succ_le hi)) (gridPt N (j + 1) hj))
          (h (gridPt N (i + 1) hi) (gridPt N (j + 1) hj))) =
      Q.mul
        (relQuat (h (gridPt N i (Nat.le_of_succ_le hi)) (gridPt N j (Nat.le_of_succ_le hj)))
          (h (gridPt N (i + 1) hi) (gridPt N j (Nat.le_of_succ_le hj))))
        (relQuat (h (gridPt N (i + 1) hi) (gridPt N j (Nat.le_of_succ_le hj)))
          (h (gridPt N (i + 1) hi) (gridPt N (j + 1) hj))) := by
    intro i hi j hj
    set a := h (gridPt N i (Nat.le_of_succ_le hi)) (gridPt N j (Nat.le_of_succ_le hj))
    set b := h (gridPt N i (Nat.le_of_succ_le hi)) (gridPt N (j + 1) hj)
    set c := h (gridPt N (i + 1) hi) (gridPt N (j + 1) hj)
    set d := h (gridPt N (i + 1) hi) (gridPt N j (Nat.le_of_succ_le hj))
    have hab : 5 / 2 < (relM a b).trace := hH_tr i (Nat.le_of_succ_le hi) j hj
    have hbc : 5 / 2 < (relM b c).trace := hV_tr i hi (j + 1) hj
    have hdc : 5 / 2 < (relM d c).trace := hH_tr (i + 1) hi j hj
    have had : 5 / 2 < (relM a d).trace := hV_tr i hi j (Nat.le_of_succ_le hj)
    set q1 := relQuat a b; set q2 := relQuat b c
    set q3 := (relQuat d c).conj; set q4 := (relQuat a d).conj
    have n1 : q1.normSq = 1 := s0_normSq (relM_isSO3 a b) (by linarith)
    have n2 : q2.normSq = 1 := s0_normSq (relM_isSO3 b c) (by linarith)
    have n3 : q3.normSq = 1 := by
      rw [Q.normSq_conj]; exact s0_normSq (relM_isSO3 d c) (by linarith)
    have n4 : q4.normSq = 1 := by
      rw [Q.normSq_conj]; exact s0_normSq (relM_isSO3 a d) (by linarith)
    have hphi : phiMat (Q.mul (Q.mul q1 q2) (Q.mul q3 q4)) = M3.one := by
      rw [phiMat_mul, phiMat_mul, phiMat_mul, phiMat_conj, phiMat_conj]
      dsimp only [q1, q2, q3, q4, relQuat]
      rw [phiMat_s0 (relM_isSO3 a b) (by linarith),
        phiMat_s0 (relM_isSO3 b c) (by linarith),
        phiMat_s0 (relM_isSO3 d c) (by linarith),
        phiMat_s0 (relM_isSO3 a d) (by linarith)]
      dsimp [relM]
      rw [M3.transpose_mul, M3.transpose_mul]
      have htt : ∀ m : M3, m.transpose.transpose = m := fun m => by cases m; rfl
      rw [htt, htt]
      have hrb := M3.mul_transpose_eq_one (rotOfFrame_isSO3 b)
      have hrc := M3.mul_transpose_eq_one (rotOfFrame_isSO3 c)
      have hrd := M3.mul_transpose_eq_one (rotOfFrame_isSO3 d)
      have hra := M3.transpose_mul_eq_one (rotOfFrame_isSO3 a)
      calc
        M3.mul (M3.mul (M3.mul (rotOfFrame a).transpose (rotOfFrame b))
            (M3.mul (rotOfFrame b).transpose (rotOfFrame c)))
          (M3.mul (M3.mul (rotOfFrame c).transpose (rotOfFrame d))
            (M3.mul (rotOfFrame d).transpose (rotOfFrame a)))
          = M3.mul (rotOfFrame a).transpose
              (M3.mul (M3.mul (rotOfFrame b) (rotOfFrame b).transpose)
                (M3.mul (M3.mul (rotOfFrame c) (rotOfFrame c).transpose)
                  (M3.mul (M3.mul (rotOfFrame d) (rotOfFrame d).transpose) (rotOfFrame a)))) := by
            simp only [M3.mul_assoc]
        _ = M3.one := by rw [hrb, hrc, hrd, M3.one_mul, M3.one_mul, M3.one_mul, hra]
    have hnu : (Q.mul (Q.mul q1 q2) (Q.mul q3 q4)).normSq = 1 := by
      rw [Q.normSq_mul, Q.normSq_mul, Q.normSq_mul, n1, n2, n3, n4]; ring
    have hcyc : Q.mul (Q.mul q1 q2) (Q.mul q3 q4) = Q.one :=
      Q.four_cycle_eq_one n1 n2 n3 n4 (s0_w_gt hab) (s0_w_gt hbc)
        (by dsimp only [q3, relQuat, Q.conj]; exact s0_w_gt hdc)
        (by dsimp only [q4, relQuat, Q.conj]; exact s0_w_gt had)
        (phiMat_eq_one_iff hnu hphi)
    have ndc : (relQuat d c).normSq = 1 := s0_normSq (relM_isSO3 d c) (by linarith)
    have nad : (relQuat a d).normSq = 1 := s0_normSq (relM_isSO3 a d) (by linarith)
    calc Q.mul q1 q2
        = Q.mul (Q.mul q1 q2) Q.one := (Q.mul_one _).symm
      _ = Q.mul (Q.mul q1 q2) (Q.mul (Q.mul q3 q4) (Q.mul (relQuat a d) (relQuat d c))) := by
          rw [show Q.mul (Q.mul q3 q4) (Q.mul (relQuat a d) (relQuat d c)) = Q.one by
            rw [Q.mul_assoc, ← Q.mul_assoc q4, Q.conj_mul nad, Q.one_mul, Q.conj_mul ndc]]
      _ = Q.mul (Q.mul (Q.mul q1 q2) (Q.mul q3 q4)) (Q.mul (relQuat a d) (relQuat d c)) :=
          (Q.mul_assoc _ _ _).symm
      _ = Q.mul (relQuat a d) (relQuat d c) := by rw [hcyc, Q.one_mul]
  -- Telescope across row `i`.
  have htelescope : ∀ (i : ℕ) (hi : i + 1 ≤ N) (m : ℕ) (hm : m ≤ N),
      Q.mul (rowProd h N i (Nat.le_of_succ_le hi) m hm)
        (relQuat (h (gridPt N i (Nat.le_of_succ_le hi)) (gridPt N m hm))
          (h (gridPt N (i + 1) hi) (gridPt N m hm))) =
      Q.mul
        (relQuat (h (gridPt N i (Nat.le_of_succ_le hi)) (gridPt N 0 (Nat.zero_le N)))
          (h (gridPt N (i + 1) hi) (gridPt N 0 (Nat.zero_le N))))
        (rowProd h N (i + 1) hi m hm) := by
    intro i hi m
    induction m with
    | zero => intro hm; dsimp [rowProd]; rw [Q.one_mul, Q.mul_one]
    | succ m ih =>
      intro hm
      dsimp [rowProd]
      rw [Q.mul_assoc, hplaq i hi m hm, ← Q.mul_assoc, ih (Nat.le_of_succ_le hm), Q.mul_assoc]
  -- Constant antipodal sign on the endpoints `s = 0` and `s = 1`.
  have hgrid0 : gridPt N 0 (Nat.zero_le N) = 0 := by
    apply Subtype.ext; dsimp [gridPt]; simp
  have hgridN : gridPt N N (le_refl N) = 1 := by
    apply Subtype.ext; dsimp [gridPt]; exact div_self hN_pos.ne'
  have hanti_end : ∀ (i : ℕ) (hi : i ≤ N),
      h (gridPt N i hi) (gridPt N N (le_refl N)) =
        antipodalFun (h (gridPt N i hi) (gridPt N 0 (Nat.zero_le N))) := by
    intro i
    induction i with
    | zero =>
      intro hi
      dsimp [h]
      rw [hgrid0, hgridN, g.source]
      dsimp
      have h1 : phiFrame (gammaQ 1) (gammaQ_normSq 1) =
          antipodalFun (phiFrame (gammaQ 0) (gammaQ_normSq 0)) := by
        rw [antipodalFun_phiFrame]
        apply Subtype.ext; apply Prod.ext <;> ext r <;> fin_cases r <;>
          simp [phiFrame, phiMat, gammaQ_zero, gammaQ_one, Q.mul, Q.one, Q.qk]
      exact h1
    | succ i ih =>
      intro hi
      have horb := (g (gridPt N (i + 1) hi)).2 (phiFrame (gammaQ 0) (gammaQ_normSq 0))
      have hga : antipodal 3 (phiFrame (gammaQ 0) (gammaQ_normSq 0)) =
          phiFrame (gammaQ 1) (gammaQ_normSq 1) := by
        change antipodalFun (phiFrame (gammaQ 0) (gammaQ_normSq 0)) =
          phiFrame (gammaQ 1) (gammaQ_normSq 1)
        rw [antipodalFun_phiFrame]
        apply Subtype.ext; apply Prod.ext <;> ext r <;> fin_cases r <;>
          simp [phiFrame, phiMat, gammaQ_zero, gammaQ_one, Q.mul, Q.one, Q.qk]
      rw [hga] at horb
      have hrel : h (gridPt N (i + 1) hi) (gridPt N N (le_refl N)) =
          h (gridPt N (i + 1) hi) (gridPt N 0 (Nat.zero_le N)) ∨
        h (gridPt N (i + 1) hi) (gridPt N N (le_refl N)) =
          antipodalFun (h (gridPt N (i + 1) hi) (gridPt N 0 (Nat.zero_le N))) := by
        have := Quotient.exact horb
        dsimp [h]; rw [hgrid0, hgridN]; exact this
      rcases hrel with heq | heq
      · exfalso
        have hprev := ih (Nat.le_of_succ_le hi)
        have ht0 := hV_tr i hi 0 (Nat.zero_le N)
        have htN := hV_tr i hi N (le_refl N)
        rw [hprev, heq] at htN
        exact trace_antipodal_lt ht0 htN
      · exact heq
  -- Compute row `0` holonomy: `rowProd 0 N = k`.
  have hstep_cos_pos : 0 < Real.cos (Real.pi / (2 * (N : ℝ))) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · have : 0 < Real.pi / (2 * (N : ℝ)) := by positivity [Real.pi_pos]
      linarith [Real.pi_pos]
    · have h2N : (2 : ℝ) < 2 * (N : ℝ) := by dsimp [N]; push_cast; linarith
      exact (div_lt_div_iff₀ (by positivity) two_pos).mpr (by nlinarith [Real.pi_pos])
  have hrow0 : ∀ (m : ℕ) (hm : m ≤ N),
      rowProd h N 0 (Nat.zero_le N) m hm = gammaQ (gridPt N m hm) := by
    intro m
    induction m with
    | zero => intro hm; dsimp [rowProd]; rw [hgrid0, gammaQ_zero]
    | succ m ih =>
      intro hm
      dsimp [rowProd]
      rw [ih (Nat.le_of_succ_le hm)]
      have hh0 : ∀ k hk, h (gridPt N 0 (Nat.zero_le N)) (gridPt N k hk) =
          phiFrame (gammaQ (gridPt N k hk)) (gammaQ_normSq _) := fun k hk => by
        dsimp [h]; rw [hgrid0, g.source]; rfl
      rw [hh0, hh0, relQuat_phiFrame (gammaQ_normSq _) (gammaQ_normSq _)]
      · rw [← Q.mul_assoc, Q.mul_conj (gammaQ_normSq _), Q.one_mul]
      · rw [gammaQ_step_mul]
        dsimp [gridPt]
        have heq : Real.pi * (((m + 1 : ℕ) : ℝ) / (N : ℝ) - (m : ℝ) / (N : ℝ)) / 2 =
            Real.pi / (2 * (N : ℝ)) := by push_cast; field_simp [hN_pos.ne']; ring
        rw [heq]; exact hstep_cos_pos
  -- Propagate `rowProd i N = k` to every row `i ≤ N`.
  have hqk_norm : Q.qk.normSq = 1 := by dsimp [Q.qk, Q.normSq]; norm_num
  have hrow_k : ∀ (i : ℕ) (hi : i ≤ N), rowProd h N i hi N (le_refl N) = Q.qk := by
    intro i
    induction i with
    | zero => intro hi; rw [hrow0 N (le_refl N), hgridN, gammaQ_one]
    | succ i ih =>
      intro hi
      have htel := htelescope i hi N (le_refl N)
      rw [ih (Nat.le_of_succ_le hi), hanti_end i (Nat.le_of_succ_le hi),
        hanti_end (i + 1) hi] at htel
      have ht0 : 0 < 1 + (relM (h (gridPt N i (Nat.le_of_succ_le hi))
            (gridPt N 0 (Nat.zero_le N)))
          (h (gridPt N (i + 1) hi) (gridPt N 0 (Nat.zero_le N)))).trace := by
        linarith [hV_tr i hi 0 (Nat.zero_le N)]
      set v := relQuat (h (gridPt N i (Nat.le_of_succ_le hi)) (gridPt N 0 (Nat.zero_le N)))
        (h (gridPt N (i + 1) hi) (gridPt N 0 (Nat.zero_le N)))
      have hv_norm : v.normSq = 1 := s0_normSq (relM_isSO3 _ _) ht0
      rw [relQuat_antipodal _ _ ht0] at htel
      have hsimp : Q.mul Q.qk (Q.mul (Q.mul Q.qk.conj v) Q.qk) = Q.mul v Q.qk := by
        rw [← Q.mul_assoc, ← Q.mul_assoc, Q.mul_conj hqk_norm, Q.one_mul]
      rw [hsimp] at htel
      have hcancel := congrArg (Q.mul v.conj) htel
      rw [← Q.mul_assoc, ← Q.mul_assoc, Q.conj_mul hv_norm, Q.one_mul, Q.one_mul] at hcancel
      exact hcancel.symm
  -- Compute row `N` holonomy: `rowProd N N = i⁻¹ k i = -k`.
  have hqi_norm : Q.qi.normSq = 1 := by dsimp [Q.qi, Q.normSq]; norm_num
  have hrowN : ∀ (m : ℕ) (hm : m ≤ N),
      rowProd h N N (le_refl N) m hm = Q.mul (Q.mul Q.qi.conj (gammaQ (gridPt N m hm))) Q.qi := by
    intro m
    induction m with
    | zero =>
      intro hm; dsimp [rowProd]; rw [hgrid0, gammaQ_zero, Q.mul_one, Q.conj_mul hqi_norm]
    | succ m ih =>
      intro hm
      dsimp [rowProd]
      rw [ih (Nat.le_of_succ_le hm)]
      have hhN : ∀ k hk, h (gridPt N N (le_refl N)) (gridPt N k hk) =
          phiFrame (Q.mul (gammaQ (gridPt N k hk)) Q.qi)
            (by rw [Q.normSq_mul, gammaQ_normSq, hqi_norm, mul_one]) := fun k hk => by
        dsimp [h]; rw [hgridN, g.target]; exact flipFun_phiFrame _ _
      rw [hhN, hhN, relQuat_phiFrame]
      · have hconj_prod : (Q.mul (gammaQ (gridPt N m (Nat.le_of_succ_le hm))) Q.qi).conj =
            Q.mul Q.qi.conj (gammaQ (gridPt N m (Nat.le_of_succ_le hm))).conj := by
          apply Q.mk_eq <;> dsimp [Q.mul, Q.conj] <;> ring
        rw [hconj_prod]
        calc
          Q.mul (Q.mul (Q.mul Q.qi.conj (gammaQ (gridPt N m (Nat.le_of_succ_le hm)))) Q.qi)
            (Q.mul (Q.mul Q.qi.conj (gammaQ (gridPt N m (Nat.le_of_succ_le hm))).conj)
              (Q.mul (gammaQ (gridPt N (m + 1) hm)) Q.qi))
            = Q.mul Q.qi.conj
                (Q.mul (gammaQ (gridPt N m (Nat.le_of_succ_le hm)))
                  (Q.mul (Q.mul Q.qi Q.qi.conj)
                    (Q.mul (gammaQ (gridPt N m (Nat.le_of_succ_le hm))).conj
                      (Q.mul (gammaQ (gridPt N (m + 1) hm)) Q.qi)))) := by
              simp only [Q.mul_assoc]
          _ = Q.mul Q.qi.conj
                (Q.mul (Q.mul (gammaQ (gridPt N m (Nat.le_of_succ_le hm)))
                    (gammaQ (gridPt N m (Nat.le_of_succ_le hm))).conj)
                  (Q.mul (gammaQ (gridPt N (m + 1) hm)) Q.qi)) := by
              rw [Q.mul_conj hqi_norm, Q.one_mul]; simp only [Q.mul_assoc]
          _ = Q.mul (Q.mul Q.qi.conj (gammaQ (gridPt N (m + 1) hm))) Q.qi := by
              rw [Q.mul_conj (gammaQ_normSq _), Q.one_mul, Q.mul_assoc]
      · have hconj_prod : (Q.mul (gammaQ (gridPt N m (Nat.le_of_succ_le hm))) Q.qi).conj =
            Q.mul Q.qi.conj (gammaQ (gridPt N m (Nat.le_of_succ_le hm))).conj := by
          apply Q.mk_eq <;> dsimp [Q.mul, Q.conj] <;> ring
        rw [hconj_prod, Q.mul_assoc, ← Q.mul_assoc (gammaQ _).conj, gammaQ_step_mul]
        dsimp [Q.mul, Q.conj, Q.qi, gridPt]
        have heq : Real.pi * (((m + 1 : ℕ) : ℝ) / (N : ℝ) - (m : ℝ) / (N : ℝ)) / 2 =
            Real.pi / (2 * (N : ℝ)) := by push_cast; field_simp [hN_pos.ne']; ring
        linarith [heq ▸ hstep_cos_pos]
  have h1 : rowProd h N N (le_refl N) N (le_refl N) = Q.qk := hrow_k N (le_refl N)
  have h2 : rowProd h N N (le_refl N) N (le_refl N) = Q.qk.qneg := by
    rw [hrowN N (le_refl N), hgridN, gammaQ_one]
    apply Q.mk_eq <;> dsimp [Q.mul, Q.conj, Q.qi, Q.qk, Q.qneg] <;> ring
  have hz : Q.qk.z = Q.qk.qneg.z := congrArg Q.z (h1.symm.trans h2)
  dsimp [Q.qk, Q.qneg] at hz
  linarith

end Mo499570

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499570.main) := by
  intro hmain
  have hbij := hmain 3 (le_refl 3) (Mo499570.orbit_subset_homotopyOrbit 3)
  let f1 : OMA.S_mo_499570.OrbitPreserving 3 :=
    ⟨ContinuousMap.id (OMA.S_mo_499570.Stiefel2 3), Mo499570.id_mem_orbit⟩
  let f2 : OMA.S_mo_499570.OrbitPreserving 3 :=
    ⟨Mo499570.flipMap, Mo499570.flipMap_mem_orbit⟩
  have heq :
      OMA.S_mo_499570.inclusionPi0 3 (Mo499570.orbit_subset_homotopyOrbit 3) (Quotient.mk _ f1) =
      OMA.S_mo_499570.inclusionPi0 3 (Mo499570.orbit_subset_homotopyOrbit 3) (Quotient.mk _ f2) :=
    Quotient.sound Mo499570.joined_id_flip_in_homotopyOrbit
  have hf12 : Quotient.mk (pathSetoid _) f1 = Quotient.mk (pathSetoid _) f2 := hbij.1 heq
  exact Mo499570.not_joined_id_flip_in_orbit (Quotient.exact hf12)
