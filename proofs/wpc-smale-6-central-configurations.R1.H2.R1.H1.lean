import OMAReductions.R_wpc_smale_6_central_configurations_R1_H2_R1

-- Step wpc-smale-6-central-configurations.R1.H2.R1.H1: hypothesis H1 of reduction wpc-smale-6-central-configurations.R1.H2.R1
-- Credit: @ryanchard
-- Normalization: central configurations are invariant under q -> a q + b (a nonzero) and under
-- rescaling the masses, so every central configuration is an affine image of one with
-- p 0 = 0, p 1 = 1 and total mass 1.

open OMA.S_wpc_smale_6_central_configurations Finset

namespace OMA_wpc_smale_H1_aux

lemma com_affine {n : ℕ} (m : Fin n → ℝ) (hm : ∑ k, m k ≠ 0) (p : Fin n → ℂ) (a b : ℂ) :
    centreOfMass m (fun i => a * p i + b) = a * centreOfMass m p + b := by
  have hm' : ((∑ k, m k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hm
  simp only [centreOfMass, Complex.real_smul]
  push_cast at hm' ⊢
  have e : ∑ x, (m x : ℂ) * (a * p x + b) = a * ∑ x, (m x : ℂ) * p x + (∑ x, (m x : ℂ)) * b := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [e]
  field_simp

lemma com_scale {n : ℕ} (m : Fin n → ℝ) (c : ℝ) (hc : c ≠ 0) (p : Fin n → ℂ) :
    centreOfMass (fun i => m i / c) p = centreOfMass m p := by
  simp only [centreOfMass, Complex.real_smul]
  rw [← Finset.sum_div]
  push_cast
  have : ∑ x, ((m x : ℂ) / (c : ℂ)) * p x = (c : ℂ)⁻¹ * ∑ x, (m x : ℂ) * p x := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
  rw [this]
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  by_cases h0 : (∑ x, (m x : ℂ)) = 0
  · simp [h0]
  · field_simp

lemma cc_normalize {n : ℕ} (m : Fin n → ℝ) (hm : ∑ k, m k ≠ 0) (c : ℝ) (hc : c ≠ 0)
    (p : Fin n → ℂ) (a b : ℂ) (ha : a ≠ 0)
    (hq : IsCentralConfiguration m (fun i => a * p i + b)) :
    IsCentralConfiguration (fun i => m i / c) p := by
  obtain ⟨hinj, l, hl⟩ := hq
  refine ⟨?_, l * ‖a‖ ^ 3 / c, ?_⟩
  · intro x y hxy
    apply hinj
    simp [hxy]
  · intro i
    have h := hl i
    rw [com_affine m hm, com_scale m c hc] at *
    have hna : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr ha)
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
    simp only [Complex.real_smul] at h ⊢
    have key : ∑ j ∈ univ.erase i, (((m j / ‖a * p j + b - (a * p i + b)‖ ^ 3 : ℝ)) : ℂ) *
        (a * p j + b - (a * p i + b)) =
        (a * c / (‖a‖ : ℂ) ^ 3) * ∑ j ∈ univ.erase i,
          (((m j / c / ‖p j - p i‖ ^ 3 : ℝ)) : ℂ) * (p j - p i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      have hd : p j - p i ≠ 0 := by
        intro h0
        apply hji
        apply hinj
        have : p j = p i := sub_eq_zero.mp h0
        simp [this]
      have hnd : (‖p j - p i‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hd)
      have e1 : a * p j + b - (a * p i + b) = a * (p j - p i) := by ring
      rw [e1, norm_mul]
      push_cast
      field_simp
    rw [key] at h
    have e2 : a * p i + b - (a * centreOfMass m p + b) = a * (p i - centreOfMass m p) := by ring
    rw [e2] at h
    have hac : a * c / (‖a‖ : ℂ) ^ 3 ≠ 0 := by
      apply div_ne_zero (mul_ne_zero ha hc') (pow_ne_zero _ hna)
    apply mul_left_cancel₀ hac
    rw [h]
    push_cast
    field_simp

theorem key_step :
    (∀ (k : ℕ) (m : Fin (k + 3) → ℝ), (∀ i, 0 < m i) → (∑ i, m i = 1) →
    ∃ T : Finset (Fin (k + 3) → ℂ), ∀ p, IsCentralConfiguration m p →
      p 0 = 0 → p 1 = 1 → p ∈ T) →
  (∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) → 3 ≤ n →
    ∃ T : Finset (Fin n → ℂ), ∀ q, IsCentralConfiguration m q →
      ∃ p ∈ T, ∃ a b : ℂ, a ≠ 0 ∧ ∀ i, q i = a * p i + b) := by
  intro hT n m hm hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  set S : ℝ := ∑ i, m i with hS
  have hSpos : 0 < S := Finset.sum_pos (fun i _ => hm i) Finset.univ_nonempty
  have hS0 : S ≠ 0 := hSpos.ne'
  obtain ⟨T, hT'⟩ := hT k (fun i => m i / S) (fun i => div_pos (hm i) hSpos)
    (by rw [← Finset.sum_div]; exact div_self hS0)
  refine ⟨T, fun q hq => ?_⟩
  have h01 : (0 : Fin (k + 3)) ≠ 1 := by
    intro h
    have := congrArg Fin.val h
    simp at this
  set a : ℂ := q 1 - q 0 with ha_def
  have ha : a ≠ 0 := by
    intro h
    apply h01
    apply hq.1
    exact (sub_eq_zero.mp h).symm
  set p : Fin (k + 3) → ℂ := fun i => (q i - q 0) / a with hp
  have hqp : (fun i => a * p i + q 0) = q := by
    funext i
    simp only [hp]
    field_simp
    ring
  have hcc : IsCentralConfiguration (fun i => m i / S) p := by
    apply cc_normalize m hS0 S hS0 p a (q 0) ha
    rw [hqp]
    exact hq
  refine ⟨p, hT' p hcc (by simp [hp]) (by simp only [hp]; exact div_self ha), a, q 0, ha, fun i => ?_⟩
  exact (congrFun hqp i).symm

end OMA_wpc_smale_H1_aux

theorem OMA.solution : OMA.R_wpc_smale_6_central_configurations_R1_H2_R1.H1 :=
  OMA_wpc_smale_H1_aux.key_step
