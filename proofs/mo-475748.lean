import OMAStatements.S_mo_475748
import Mathlib

/-!
# Bounding the norm of a sum of fourth-order Gaussian vectors

Source: https://mathoverflow.net/questions/475748
Credit: @cyanseek

The eigenvalues are variances in decreasing order. Independent standard normal
coordinates, multiplied by their standard deviations, give independent samples
with the required diagonal covariance, including singular covariance matrices.
In `boundAt n k`, the sample size is `n+1` and the dimension is `k+1`.
The first assertion is the proposed uniform probability bound. The second is
the update allowing constants and an asymptotic threshold for each fixed
upper bound on the dimension/sample-size ratio.
-/

open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal Matrix.Norms.L2Operator


namespace X475
open Matrix MeasureTheory ProbabilityTheory OMA.S_mo_475748
open scoped NNReal Matrix.Norms.L2Operator

theorem norm_lb {d : ℕ} (a : Fin d → ℝ) :
    (∑ j, a j ^ 2) ^ 2 ≤ ‖weightedGram (fun _ : Fin 1 => a)‖ := by
  set s := ∑ j, a j ^ 2 with hs
  have hM : weightedGram (fun _ : Fin 1 => a) = s • vecMulVec a a := by
    simp [weightedGram, hs]
  have hmv : weightedGram (fun _ : Fin 1 => a) *ᵥ a = (s * s) • a := by
    rw [hM]
    ext i
    have h1 : ∀ j, (s • vecMulVec a a) i j * a j = s * a i * (a j * a j) := by
      intro j
      simp only [Matrix.smul_apply, vecMulVec, Matrix.of_apply, smul_eq_mul]
      ring
    simp only [Matrix.mulVec, dotProduct, h1, ← Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    have h2 : ∑ j, a j * a j = s := by rw [hs]; simp [sq]
    rw [h2]
    ring
  have key := Matrix.l2_opNorm_mulVec (weightedGram (fun _ : Fin 1 => a))
    ((EuclideanSpace.equiv (Fin d) ℝ).symm a)
  have e1 : (EuclideanSpace.equiv (Fin d) ℝ) ((EuclideanSpace.equiv (Fin d) ℝ).symm a) = a :=
    (EuclideanSpace.equiv (Fin d) ℝ).apply_symm_apply a
  have hn : ‖(EuclideanSpace.equiv (Fin d) ℝ).symm a‖ = Real.sqrt s := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  rw [hn] at key
  have hl : ‖(EuclideanSpace.equiv (Fin d) ℝ).symm
      (weightedGram (fun _ : Fin 1 => a) *ᵥ ((EuclideanSpace.equiv (Fin d) ℝ).symm a))‖ =
      (s * s) * Real.sqrt s := by
    have : weightedGram (fun _ : Fin 1 => a) *ᵥ ((EuclideanSpace.equiv (Fin d) ℝ).symm a) =
        (s * s) • a := hmv
    rw [this, map_smul, norm_smul, hn, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [hl] at key
  rcases eq_or_lt_of_le hs0 with h0 | hpos
  · rw [← h0]; simp
  · have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hpos
    have := le_of_mul_le_mul_right key hsq
    nlinarith

end X475

open MeasureTheory ProbabilityTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_475748.main) := by
  intro H
  obtain ⟨⟨C, p, hC, hp, hall⟩, -⟩ := H
  set B : ℝ := max 1 C with hB
  set S : Set ℝ := {x : ℝ | x ^ 2 ≤ B} with hS
  have hSm : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  set q := gaussianReal 0 1 S with hq
  have hq1 : q < 1 := by
    have hc : gaussianReal 0 1 Sᶜ = 1 - q := prob_compl_eq_one_sub hSm
    have hpos : gaussianReal 0 1 (Set.Ioi (B + 1)) ≠ 0 := by
      intro h
      have := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero h
      rw [Real.volume_Ioi] at this
      exact ENNReal.top_ne_zero this
    have hsub : Set.Ioi (B + 1) ⊆ Sᶜ := by
      intro x hx
      simp only [Set.mem_Ioi] at hx
      simp only [hS, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
      have : 1 ≤ B := le_max_left _ _
      nlinarith
    have hne : gaussianReal 0 1 Sᶜ ≠ 0 := fun h0 => hpos (measure_mono_null hsub h0)
    rw [hc] at hne
    have hle : q ≤ 1 := prob_le_one
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso; apply hne; rw [h, tsub_self]
  have hqt : q ≠ ⊤ := ne_top_of_lt hq1
  have hqr : q.toReal < 1 := by
    have := (ENNReal.toReal_lt_toReal hqt ENNReal.one_ne_top).mpr hq1
    simpa using this
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one hp hqr
  have hb := hall 0 d (fun _ => 1) (fun _ _ _ => le_rfl)
  have hsub : {z : Fin (0 + 1) × Fin (d + 1) → ℝ |
      ‖OMA.S_mo_475748.weightedGram (OMA.S_mo_475748.samples (fun _ => (1 : ℝ≥0)) z)‖ ≤
        C * ((0 : ℕ) + 1 : ℝ) * ((fun _ => (1 : ℝ≥0)) (0 : Fin (d + 1)) : ℝ)} ⊆
      Set.pi Set.univ (fun _ => S) := by
    intro z hz ij _
    simp only [Set.mem_ofPred_eq, NNReal.coe_one, mul_one, Nat.cast_zero, zero_add] at hz
    have he : OMA.S_mo_475748.samples (fun _ => (1 : ℝ≥0)) z = fun _ : Fin 1 => fun j => z (0, j) := by
      funext i j
      simp [OMA.S_mo_475748.samples, Fin.fin_one_eq_zero i]
    rw [he] at hz
    have h1 := X475.norm_lb (fun j => z (0, j))
    have h2 : (∑ j, z (0, j) ^ 2) ^ 2 ≤ C := le_trans h1 hz
    have h3 : z ij ^ 2 ≤ ∑ j, z (0, j) ^ 2 := by
      obtain ⟨i, j⟩ := ij
      rw [Fin.fin_one_eq_zero i]
      exact Finset.single_le_sum (f := fun j => z (0, j) ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ j)
    simp only [hS, Set.mem_ofPred_eq]
    have hs0 : 0 ≤ ∑ j, z (0, j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    by_cases hs1 : ∑ j, z (0, j) ^ 2 ≤ 1
    · exact le_trans h3 (le_trans hs1 (le_max_left _ _))
    · push Not at hs1
      have : ∑ j, z (0, j) ^ 2 ≤ C := by nlinarith
      exact le_trans h3 (le_trans this (le_max_right _ _))
  have hm := measure_mono (μ := OMA.S_mo_475748.standard (0 + 1) (d + 1)) hsub
  rw [Measure.pi_pi] at hm
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    one_mul] at hm
  rw [show (0 + 1) * (d + 1) = d + 1 by ring] at hm
  have h4 : q ^ (d + 1) ≤ q ^ d := pow_le_pow_of_le_one zero_le hq1.le (Nat.le_succ d)
  have h5 : q ^ d = ENNReal.ofReal (q.toReal ^ d) := by
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hqt]
  have h6 : ENNReal.ofReal (q.toReal ^ d) < ENNReal.ofReal p :=
    (ENNReal.ofReal_lt_ofReal_iff hp).mpr hd
  have := lt_of_le_of_lt (le_trans hb (le_trans hm h4)) (h5 ▸ h6)
  exact lt_irrefl _ this
