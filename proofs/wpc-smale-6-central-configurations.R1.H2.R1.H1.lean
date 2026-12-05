import OMAReductions.R_wpc_smale_6_central_configurations_R1_H2_R1

-- Step wpc-smale-6-central-configurations.R1.H2.R1.H1: hypothesis H1 of reduction wpc-smale-6-central-configurations.R1.H2.R1
-- Credit: @58trgrgy2s-oss
-- Normalize masses to sum 1 (CCs invariant under mass scaling) and gauge-fix q to p = (q - q 0)/(q 1 - q 0) (CCs invariant under affine maps z -> (z-b)/a).

namespace OMA.P_wpc_smale_6_central_configurations_R1_H2_R1_H1

open OMA.S_wpc_smale_6_central_configurations

lemma cc_scale_mass {n : ℕ} (m : Fin n → ℝ) (q : Fin n → ℂ) (s : ℝ) (hs : s ≠ 0)
    (h : IsCentralConfiguration m q) :
    IsCentralConfiguration (fun i => m i / s) q := by
  obtain ⟨hinj, l, hl⟩ := h
  have hc : centreOfMass (fun i => m i / s) q = centreOfMass m q := by
    unfold centreOfMass
    simp only [Complex.real_smul]
    push_cast
    rw [← Finset.sum_div]
    have : ∑ k, ((m k : ℂ) / s) * q k = (s : ℂ)⁻¹ * ∑ k, (m k : ℂ) * q k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [this]
    have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
    field_simp
  refine ⟨hinj, l / s, fun i => ?_⟩
  rw [hc]
  have := hl i
  simp only [Complex.real_smul] at this ⊢
  push_cast at this ⊢
  have e : ∑ j ∈ Finset.univ.erase i, ((m j : ℂ) / s / (‖q j - q i‖ : ℂ) ^ 3) * (q j - q i)
      = (s : ℂ)⁻¹ * ∑ j ∈ Finset.univ.erase i,
          ((m j : ℂ) / (‖q j - q i‖ : ℂ) ^ 3) * (q j - q i) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [e, this]; ring

lemma cc_affine {n : ℕ} (m : Fin n → ℝ) (hm : ∑ i, m i ≠ 0) (q : Fin n → ℂ) (a b : ℂ)
    (ha : a ≠ 0) (h : IsCentralConfiguration m q) :
    IsCentralConfiguration m (fun i => (q i - b) / a) := by
  obtain ⟨hinj, l, hl⟩ := h
  have hm' : ((∑ i, m i : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hm
  have hc : centreOfMass m (fun i => (q i - b) / a) = (centreOfMass m q - b) / a := by
    unfold centreOfMass
    simp only [Complex.real_smul]
    have : ∑ k, (m k : ℂ) * ((q k - b) / a)
        = (∑ k, (m k : ℂ) * q k - (∑ k, (m k : ℂ)) * b) / a := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [this]
    push_cast at hm' ⊢
    field_simp
  refine ⟨fun i j hij => hinj ?_, ‖a‖ ^ 3 * l, fun i => ?_⟩
  · have h2 : q i - b = q j - b := (div_left_inj' ha).mp hij
    exact sub_left_inj.mp h2
  · rw [hc]
    have := hl i
    simp only [Complex.real_smul] at this ⊢
    have hd : ∀ j, (q j - b) / a - (q i - b) / a = (q j - q i) / a := fun j => by ring
    simp only [hd, norm_div]
    push_cast at this ⊢
    have e : ∑ j ∈ Finset.univ.erase i,
        ((m j : ℂ) / ((‖q j - q i‖ : ℂ) / (‖a‖ : ℂ)) ^ 3) * ((q j - q i) / a)
      = ((‖a‖ : ℂ) ^ 3 / a) * ∑ j ∈ Finset.univ.erase i,
          ((m j : ℂ) / (‖q j - q i‖ : ℂ) ^ 3) * (q j - q i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by simp only [div_pow, div_div_eq_mul_div]; ring
    rw [e, this]
    field_simp
    ring

theorem main (HT : ∀ (k : ℕ) (m : Fin (k + 3) → ℝ), (∀ i, 0 < m i) → (∑ i, m i = 1) →
    ∃ T : Finset (Fin (k + 3) → ℂ), ∀ p, IsCentralConfiguration m p →
      p 0 = 0 → p 1 = 1 → p ∈ T)
    (n : ℕ) (m : Fin n → ℝ) (hpos : ∀ i, 0 < m i) (hn : 3 ≤ n) :
    ∃ T : Finset (Fin n → ℂ), ∀ q, IsCentralConfiguration m q →
      ∃ p ∈ T, ∃ a b : ℂ, a ≠ 0 ∧ ∀ i, q i = a * p i + b := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  set s := ∑ i, m i with hs
  have hspos : 0 < s := Finset.sum_pos (fun i _ => hpos i) Finset.univ_nonempty
  have hs0 : s ≠ 0 := hspos.ne'
  obtain ⟨T, hT⟩ := HT k (fun i => m i / s) (fun i => div_pos (hpos i) hspos)
    (by rw [← Finset.sum_div]; exact div_self hs0)
  refine ⟨T, fun q hq => ?_⟩
  have hq' := cc_scale_mass m q s hs0 hq
  have h01 : q 1 ≠ q 0 := fun e => by
    have := hq.1 e
    exact absurd this (by simp)
  have ha : q 1 - q 0 ≠ 0 := sub_ne_zero.mpr h01
  have hsum' : ∑ i, m i / s ≠ 0 := by rw [← Finset.sum_div, div_self hs0]; exact one_ne_zero
  have hp := cc_affine (fun i => m i / s) hsum' q (q 1 - q 0) (q 0) ha hq'
  refine ⟨_, hT _ hp (by simp) (div_self ha), q 1 - q 0, q 0, ha, fun i => ?_⟩
  field_simp
  ring

end OMA.P_wpc_smale_6_central_configurations_R1_H2_R1_H1

theorem OMA.solution : OMA.R_wpc_smale_6_central_configurations_R1_H2_R1.H1 := by
  intro HT n m hpos hn
  exact OMA.P_wpc_smale_6_central_configurations_R1_H2_R1_H1.main HT n m hpos hn

