import InfoTheory.Solutions.MrsGerberTernary.NearUniform

/-!
# Ternary counterexample to the generalized Mrs. Gerber conjecture

At noise entropy `log₂ 3 - 1/3`, the law `(2/3, 1/6, 1/6)` gives a
chord with a larger entropy-deficit slope than the bound that holds uniformly
over admissible laws near the uniform input. The strict Jensen inequality
uses weight `10⁻⁶` at the low-entropy endpoint.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.MrsGerberGeneral

noncomputable section

private def sumEntropies (admissible : ℝ → ℝ → Prop) (u v : ℝ) : Set ℝ :=
  {r | ∃ P Q : ProbDist (Fin 3),
    admissible u (shannonEntropy P) ∧ admissible v (shannonEntropy Q) ∧
    r = shannonEntropy (conv P Q)}

/-- Original convention with both input entropies fixed. -/
def exactTernaryEntropy (u v : ℝ) : ℝ := sInf (sumEntropies (· = ·) u v)

private theorem sumEntropies_bddBelow (admissible : ℝ → ℝ → Prop) (u v : ℝ) :
    BddBelow (sumEntropies admissible u v) := by
  refine ⟨0, ?_⟩
  rintro r ⟨P, Q, _, _, rfl⟩
  exact Bridge.shannonEntropy_nonneg (conv P Q)

private theorem far_deficit :
    deficit (conv witness witness) = Real.log (9 / 8) / 2 := by
  have h₀ : (conv witness witness).pmf 0 = 1 / 2 := by norm_num [conv_pmf_zero]
  have h₁ : (conv witness witness).pmf 1 = 1 / 4 := by norm_num [conv_pmf_one]
  have h₂ : (conv witness witness).pmf 2 = 1 / 4 := by norm_num [conv_pmf_two]
  rw [deficit, Fin.sum_univ_three, h₀, h₁, h₂]
  rw [show (3 : ℝ) * (1 / 2) = 3 / 2 by norm_num,
    show (3 : ℝ) * (1 / 4) = 3 / 4 by norm_num]
  rw [← show Real.log (3 / 2) + Real.log (3 / 4) = Real.log (9 / 8) by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num]
  ring

private theorem chord_deficit_gt :
    contraction / 3 * Real.log 2 < deficit (conv witness witness) := by
  -- A rational log bound with enough margin for the finite near-uniform estimate.
  have hpow : (2 : ℝ)^9 < (9 / 8)^53 := by norm_num
  have hlogs := Real.log_lt_log (by positivity : 0 < (2 : ℝ)^9) hpow
  rw [Real.log_pow, Real.log_pow] at hlogs
  have hratio := mul_lt_mul_of_pos_right
    (show contraction / 3 < (9 / 53 : ℝ) / 2 by norm_num [contraction]) logTwoPos
  rw [far_deficit]
  linarith

private theorem chord_entropy_lt :
    shannonEntropy (conv witness witness) < maxEntropy - contraction / 3 := by
  have h := chord_deficit_gt
  rw [deficit_eq] at h
  linarith [lt_of_mul_lt_mul_right h logTwoPos.le]

private theorem noiseEntropy_mem : noiseEntropy ∈ Set.Icc (0 : ℝ) maxEntropy := by
  constructor <;> unfold noiseEntropy <;> linarith [maxEntropy_ge_one]

private theorem mixedEntropy_eq :
    weight * noiseEntropy + (1 - weight) * maxEntropy = maxEntropy - weight / 3 := by
  unfold noiseEntropy
  ring

private theorem mixedEntropy_mem : maxEntropy - weight / 3 ∈ Set.Icc (0 : ℝ) maxEntropy := by
  constructor <;> unfold weight <;> linarith [maxEntropy_ge_one]

private theorem reverse_jensen (admissible : ℝ → ℝ → Prop)
    (hrefl : ∀ u, admissible u u)
    (hle : ∀ {u h}, admissible u h → u ≤ h) :
    weight * sInf (sumEntropies admissible noiseEntropy noiseEntropy) +
      (1 - weight) * sInf (sumEntropies admissible maxEntropy noiseEntropy) <
      sInf (sumEntropies admissible
        (weight * noiseEntropy + (1 - weight) * maxEntropy) noiseEntropy) := by
  have hfar : sInf (sumEntropies admissible noiseEntropy noiseEntropy) ≤
      shannonEntropy (conv witness witness) := by
    apply csInf_le (sumEntropies_bddBelow _ _ _)
    exact ⟨witness, witness, by rw [witness_entropy]; exact hrefl _,
      by rw [witness_entropy]; exact hrefl _, rfl⟩
  have hend : sInf (sumEntropies admissible maxEntropy noiseEntropy) ≤ maxEntropy := by
    apply csInf_le (sumEntropies_bddBelow _ _ _)
    have hconv : conv uniformLaw witness = uniformLaw := conv_uniform_left witness
    exact ⟨uniformLaw, witness, by rw [uniformLaw_entropy]; exact hrefl _,
      by rw [witness_entropy]; exact hrefl _, by rw [hconv, uniformLaw_entropy]⟩
  rw [mixedEntropy_eq]
  obtain ⟨P, hP⟩ := entropy_attained _ mixedEntropy_mem
  have hne : (sumEntropies admissible (maxEntropy - weight / 3) noiseEntropy).Nonempty :=
    ⟨_, P, witness, by rw [hP]; exact hrefl _, by rw [witness_entropy]; exact hrefl _, rfl⟩
  have hmid := le_csInf hne (fun _ ⟨A, B, hA, hB, hr⟩ =>
    hr ▸ near_entropy_bound A B (hle hA) (hle hB))
  have hw₀ : 0 < weight := by norm_num [weight]
  have hw₁ : 0 ≤ 1 - weight := by norm_num [weight]
  calc
    _ ≤ weight * shannonEntropy (conv witness witness) + (1 - weight) * maxEntropy :=
      add_le_add (mul_le_mul_of_nonneg_left hfar hw₀.le) (mul_le_mul_of_nonneg_left hend hw₁)
    _ < maxEntropy - contraction * (weight / 3) := by
      linarith [mul_lt_mul_of_pos_left chord_entropy_lt hw₀]
    _ ≤ _ := hmid

/-- Strict reverse Jensen inequality for the original exact-entropy convention. -/
theorem exact_entropy_reverse_jensen :
    weight * exactTernaryEntropy noiseEntropy noiseEntropy +
      (1 - weight) * exactTernaryEntropy maxEntropy noiseEntropy <
      exactTernaryEntropy (weight * noiseEntropy + (1 - weight) * maxEntropy) noiseEntropy :=
  reverse_jensen (· = ·) (fun _ => rfl) (fun h => h.le)

/-- Disproof of the exact frozen catalogue statement. -/
theorem disproof : ¬ InfoTheory.Problems.MrsGerberGeneral.Statement := by
  intro h
  have hmax : 0 ≤ maxEntropy := le_trans (by norm_num) maxEntropy_ge_one
  have hbad := h 3 (by decide) (by decide) noiseEntropy noiseEntropy maxEntropy weight
    noiseEntropy_mem.1 noiseEntropy_mem.2 noiseEntropy_mem.1 noiseEntropy_mem.2
    hmax (by simp [maxEntropy]) (by norm_num [weight]) (by norm_num [weight])
  exact (not_lt_of_ge hbad) (reverse_jensen (· ≤ ·) (fun _ => le_rfl) (fun h => h))

end

end InfoTheory.Solutions.MrsGerberGeneral
