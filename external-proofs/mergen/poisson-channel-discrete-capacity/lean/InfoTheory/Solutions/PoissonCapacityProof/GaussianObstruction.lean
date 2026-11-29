import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Finite Fourier obstruction for a positive atomic probability on the circle.
The proof uses the nonnegative Fejér kernel in its squared geometric-sum form. -/

open scoped BigOperators ComplexConjugate
open Finset

namespace InfoTheory.Solutions.PoissonChannelDiscreteCapacity

noncomputable def atomicMode {k : ℕ} (z : Fin k → ℂ) (w : Fin k → ℝ) (d : ℕ) : ℂ :=
  ∑ i, (w i : ℂ) * z i ^ d

private noncomputable def crossMode {k : ℕ} (z : Fin k → ℂ) (w : Fin k → ℝ)
    (r s : ℕ) : ℂ :=
  ∑ i, (w i : ℂ) * ((z i)^r * conj ((z i)^s))

private theorem conj_crossMode {k : ℕ} (z : Fin k → ℂ) (w : Fin k → ℝ) (r s : ℕ) :
    conj (crossMode z w r s) = crossMode z w s r := by
  simp only [crossMode, map_sum, map_mul, Complex.conj_ofReal, Complex.conj_conj]
  exact sum_congr rfl fun _ _ => by ring

private theorem crossMode_eq_atomicMode {k : ℕ} (z : Fin k → ℂ) (w : Fin k → ℝ)
    (hz : ∀ i, ‖z i‖ = 1) {r s : ℕ} (hs : s ≤ r) :
    crossMode z w r s = atomicMode z w (r - s) := by
  refine sum_congr rfl fun i _ => congrArg ((w i : ℂ) * ·) ?_
  have hunit : z i ^ s * conj (z i ^ s) = 1 := by
    rw [Complex.mul_conj', norm_pow, hz, one_pow]
    simp
  calc
    z i ^ r * conj (z i ^ s) = z i ^ ((r - s) + s) * conj (z i ^ s) := by
      rw [Nat.sub_add_cancel hs]
    _ = z i ^ (r - s) := by rw [pow_add, mul_assoc, hunit, mul_one]

private theorem atomicMode_zero {k : ℕ} (z : Fin k → ℂ) (w : Fin k → ℝ)
    (hw : ∑ i, w i = 1) : atomicMode z w 0 = 1 := by
  simp only [atomicMode, pow_zero, mul_one, ← Complex.ofReal_sum, hw, Complex.ofReal_one]

private theorem weighted_mul_conj {k : ℕ} (w : Fin k → ℝ) (v : Fin k → ℂ) :
    (∑ i, (w i : ℂ) * v i) * conj (∑ i, (w i : ℂ) * v i) =
      ∑ i, ∑ j, ((w i : ℂ) * (w j : ℂ)) * (v i * conj (v j)) := by
  rw [map_sum, sum_mul]
  simp only [mul_sum, map_mul, Complex.conj_ofReal]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

private theorem fejer_energy_identity {k : ℕ} (z : Fin k → ℂ) (w : Fin k → ℝ) (n : ℕ) :
    ∑ r ∈ range n, ∑ s ∈ range n, ‖crossMode z w r s‖ ^ 2 =
      ∑ i, ∑ j, w i * w j * ‖∑ r ∈ range n, z i ^ r * conj (z j ^ r)‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']
  simp_rw [crossMode, weighted_mul_conj]
  let a : ℕ → ℕ → Fin k → Fin k → ℂ := fun r s i j =>
    ((w i : ℂ) * (w j : ℂ)) * ((z i ^ r * conj (z i ^ s)) * conj (z j ^ r * conj (z j ^ s)))
  change (∑ r ∈ range n, ∑ s ∈ range n, ∑ i, ∑ j, a r s i j) = _
  calc
    _ = ∑ p ∈ (range n) ×ˢ (range n), ∑ q : Fin k × Fin k, a p.1 p.2 q.1 q.2 := by
      simp only [← univ_product_univ, sum_product]
    _ = ∑ q : Fin k × Fin k, ∑ p ∈ (range n) ×ˢ (range n), a p.1 p.2 q.1 q.2 := sum_comm
    _ = _ := by
      simp only [← univ_product_univ, sum_product]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      rw [map_sum, sum_mul, mul_sum]
      apply sum_congr rfl
      intro r _
      rw [mul_sum, mul_sum]
      exact sum_congr rfl fun s _ => by
        simp only [a, map_mul, Complex.conj_conj]
        ring

private theorem fejer_energy_lower {k : ℕ} (z : Fin k → ℂ) (w : Fin k → ℝ)
    (hz : ∀ i, ‖z i‖ = 1) (hw : ∀ i, 0 ≤ w i) (n : ℕ) :
    (n : ℝ) ^ 2 * (∑ i, w i ^ 2) ≤
      ∑ r ∈ range n, ∑ s ∈ range n, ‖crossMode z w r s‖ ^ 2 := by
  rw [fejer_energy_identity, mul_sum]
  apply sum_le_sum
  intro i _
  have hunit (r : ℕ) : z i ^ r * conj (z i ^ r) = 1 := by
    rw [Complex.mul_conj', norm_pow, hz, one_pow]
    simp
  have hn : (∑ r ∈ range n, z i ^ r * conj (z i ^ r)) = (n : ℂ) := by
    simp_rw [hunit]
    simp
  calc
    _ = w i * w i * ‖∑ r ∈ range n, z i ^ r * conj (z i ^ r)‖ ^ 2 := by
      rw [hn, Complex.norm_natCast]
      ring
    _ ≤ _ := single_le_sum (a := i)
      (f := fun j => w i * w j * ‖∑ r ∈ range n, z i ^ r * conj (z j ^ r)‖ ^ 2)
      (fun j _ => mul_nonneg (mul_nonneg (hw i) (hw j)) (sq_nonneg _)) (mem_univ i)

private theorem fejer_energy_succ {k : ℕ} (z : Fin k → ℂ) (w : Fin k → ℝ)
    (hz : ∀ i, ‖z i‖ = 1) (hw : ∑ i, w i = 1) (n : ℕ) :
    (∑ r ∈ range (n + 1), ∑ s ∈ range (n + 1), ‖crossMode z w r s‖ ^ 2) =
      (∑ r ∈ range n, ∑ s ∈ range n, ‖crossMode z w r s‖ ^ 2) + 1 +
        2 * (∑ j ∈ range n, ‖atomicMode z w (j + 1)‖ ^ 2) := by
  have hdiag : ‖crossMode z w n n‖ ^ 2 = 1 := by
    rw [crossMode_eq_atomicMode z w hz le_rfl, Nat.sub_self, atomicMode_zero z w hw, norm_one, one_pow]
  have hrow : (∑ s ∈ range n, ‖crossMode z w n s‖ ^ 2) =
      ∑ j ∈ range n, ‖atomicMode z w (j + 1)‖ ^ 2 := by
    rw [← sum_range_reflect (fun j => ‖atomicMode z w (j + 1)‖ ^ 2)]
    apply sum_congr rfl
    intro j hj
    have hj' : j < n := mem_range.mp hj
    rw [crossMode_eq_atomicMode z w hz hj'.le]
    congr 3
    omega
  have hcol : (∑ r ∈ range n, ‖crossMode z w r n‖ ^ 2) =
      ∑ j ∈ range n, ‖atomicMode z w (j + 1)‖ ^ 2 := by
    rw [← hrow]
    exact sum_congr rfl fun r _ => by rw [← conj_crossMode z w n r, Complex.norm_conj]
  rw [sum_range_succ]
  simp_rw [sum_range_succ (fun s => ‖crossMode z w _ s‖ ^ 2) n]
  rw [sum_add_distrib, hrow, hcol, hdiag]
  ring

private theorem fejer_energy_upper {k : ℕ} (z : Fin k → ℂ) (w : Fin k → ℝ)
    (hz : ∀ i, ‖z i‖ = 1) (hw : ∑ i, w i = 1) (n : ℕ) :
    (∑ r ∈ range n, ∑ s ∈ range n, ‖crossMode z w r s‖ ^ 2) ≤
      (n : ℝ) * (1 + 2 * (∑ j ∈ range n, ‖atomicMode z w (j + 1)‖ ^ 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fejer_energy_succ z w hz hw, Nat.cast_succ]
    refine le_trans (add_le_add (add_le_add ih le_rfl) le_rfl) ?_
    rw [sum_range_succ]
    have h : 0 ≤ (n : ℝ) + 1 := by positivity
    nlinarith [mul_nonneg h (sq_nonneg ‖atomicMode z w (n + 1)‖)]

/-- A positive probability with at most `k` atoms has at least one unit of
Fourier energy in the modes `1, …, 3k`. Repeated atoms and zero weights are allowed. -/
theorem atomicMode_energy_lower {k : ℕ} (z : Fin k → ℂ) (w : Fin k → ℝ)
    (hz : ∀ i, ‖z i‖ = 1) (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) :
    1 ≤ ∑ j ∈ range (3 * k), ‖atomicMode z w (j + 1)‖ ^ 2 := by
  have hk : 0 < k := by
    by_contra! h
    have : k = 0 := by omega
    subst k
    simp at hw₁
  let n := 3 * k
  have hnp : (0 : ℝ) < (n : ℝ) := by dsimp [n]; positivity
  have hweight : 1 ≤ (k : ℝ) * ∑ i, w i ^ 2 := by
    have := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin k)) (fun _ => (1 : ℝ)) w
    simpa [hw₁] using this
  have hmul : (n : ℝ) ^ 2 = (3 * (n : ℝ)) * (k : ℝ) := by
    dsimp [n]
    push_cast
    ring
  have hlow : 3 * (n : ℝ) ≤ (n : ℝ) ^ 2 * ∑ i, w i ^ 2 := by
    rw [hmul, mul_assoc]
    exact le_mul_of_one_le_right (by positivity) hweight
  have h := hlow.trans ((fejer_energy_lower z w hz hw n).trans (fejer_energy_upper z w hz hw₁ n))
  have h' := le_of_mul_le_mul_left
    (show (n : ℝ) * 3 ≤ _ by simpa only [mul_comm (n : ℝ) 3] using h) hnp
  dsimp [n] at h'
  linarith

/-- Damping by factors bounded below preserves a positive fraction of the finite energy. -/
theorem damped_atomicMode_energy_lower {k : ℕ} (z : Fin k → ℂ) (w : Fin k → ℝ)
    (hz : ∀ i, ‖z i‖ = 1) (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    (b : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c) (hb : ∀ j < 3 * k, c ≤ b (j + 1)) :
    c ^ 2 ≤ ∑ j ∈ range (3 * k), ‖(b (j + 1) : ℂ) * atomicMode z w (j + 1)‖ ^ 2 := by
  calc
    c ^ 2 ≤ c ^ 2 * (∑ j ∈ range (3 * k), ‖atomicMode z w (j + 1)‖ ^ 2) :=
      le_mul_of_one_le_right (sq_nonneg _) (atomicMode_energy_lower z w hz hw hw₁)
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      have hcb := hb j (mem_range.mp hj)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc.trans hcb), mul_pow]
      exact mul_le_mul_of_nonneg_right (by gcongr) (sq_nonneg _)

/-- For a Gaussian damping factor, the lower bound depends only on the weight of the
quadratic exponent and on the ratio bound `k ≤ B * L`. -/
theorem gaussian_atomicMode_energy_lower {k : ℕ} (z : Fin k → ℂ) (w : Fin k → ℝ)
    (hz : ∀ i, ‖z i‖ = 1) (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    (a B L : ℝ) (ha : 0 ≤ a) (hL : 0 < L) (hk : (k : ℝ) ≤ B * L) :
    Real.exp (-a * (3 * B) ^ 2) ^ 2 ≤
      ∑ j ∈ range (3 * k),
        ‖(Real.exp (-a * (((j + 1 : ℕ) : ℝ) / L) ^ 2) : ℂ) * atomicMode z w (j + 1)‖ ^ 2 := by
  refine damped_atomicMode_energy_lower z w hz hw hw₁
    (fun d => Real.exp (-a * ((d : ℝ) / L) ^ 2)) _ (Real.exp_pos _).le ?_
  intro j hj
  have hj' : (((j + 1 : ℕ) : ℝ) / L) ≤ 3 * B := by
    apply (div_le_iff₀ hL).2
    have hjcast : ((j + 1 : ℕ) : ℝ) ≤ (3 : ℝ) * (k : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hj
    calc
      _ ≤ 3 * (k : ℝ) := hjcast
      _ ≤ (3 * B) * L := by nlinarith
  apply Real.exp_le_exp.mpr
  have hq : 0 ≤ (((j + 1 : ℕ) : ℝ) / L) := by positivity
  have hq₂ : ((((j + 1 : ℕ) : ℝ) / L) ^ 2) ≤ (3 * B) ^ 2 := by gcongr
  exact mul_le_mul_of_nonpos_left hq₂ (neg_nonpos.mpr ha)

end InfoTheory.Solutions.PoissonChannelDiscreteCapacity
