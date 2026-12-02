import OMAStatements.S_mo_447497
import Mathlib

open OMA.S_mo_447497 Filter Topology

/-- An analytic additive function on the punctured plane vanishes. -/
theorem OMA.add447497 (a : ℂ → ℂ) (ha : AnalyticOnNhd ℂ a ({0}ᶜ : Set ℂ))
    (hadd : ∀ z w : ℂ, z ≠ 0 → w ≠ 0 → a (z * w) = a z + a w) : ∀ z : ℂ, z ≠ 0 → a z = 0 := by
  have h1 : a 1 = 0 := by
    have h := hadd 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at h
    linear_combination (-1 : ℂ) * h
  have hpow : ∀ (m : ℕ) (z : ℂ), z ≠ 0 → a (z ^ m) = m * a z := by
    intro m z hz
    induction m with
    | zero => simp [h1]
    | succ m ih =>
      rw [pow_succ, hadd _ _ (pow_ne_zero m hz) hz, ih]
      push_cast
      ring
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℂ, ∀ m, u m
      = Complex.exp (2 * Real.pi * Complex.I * ((((m : ℝ) + 2)⁻¹ : ℝ) : ℂ)) := ⟨_, fun _ => rfl⟩
  have hm2 : ∀ m : ℕ, ((m : ℝ) + 2) ≠ 0 := fun m => by positivity
  have hu_pow : ∀ m, u m ^ (m + 2) = 1 := by
    intro m
    rw [hu, ← Complex.exp_nat_mul]
    have e : ((m + 2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * ((((m : ℝ) + 2)⁻¹ : ℝ) : ℂ))
        = 2 * Real.pi * Complex.I := by
      have h2 : ((m : ℂ) + 2) ≠ 0 := by exact_mod_cast hm2 m
      push_cast
      field_simp
    rw [e, Complex.exp_two_pi_mul_I]
  have hu0 : ∀ m, a (u m) = 0 := by
    intro m
    have hne : u m ≠ 0 := by
      rw [hu]
      exact Complex.exp_ne_zero _
    have h2 := hpow (m + 2) (u m) hne
    rw [hu_pow, h1] at h2
    have h3 : ((m + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
    exact (mul_eq_zero.1 h2.symm).resolve_left h3
  have hu_ne : ∀ m, u m ≠ 1 := by
    intro m h
    rw [hu, Complex.exp_eq_one_iff] at h
    obtain ⟨j, hj⟩ := h
    have h2 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h3 : ((((m : ℝ) + 2)⁻¹ : ℝ) : ℂ) = (j : ℂ) := by
      have h6 : 2 * (Real.pi : ℂ) * Complex.I * ((((m : ℝ) + 2)⁻¹ : ℝ) : ℂ)
          = 2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) := by
        rw [hj]
        ring
      exact mul_left_cancel₀ h2 h6
    have h4 : ((m : ℝ) + 2)⁻¹ = (j : ℝ) := by exact_mod_cast h3
    have h5 : (1 : ℝ) = (j : ℝ) * ((m : ℝ) + 2) := by
      rw [← h4]
      field_simp
    have h7 : (1 : ℤ) = j * ((m : ℤ) + 2) := by exact_mod_cast h5
    rcases Int.isUnit_iff.1 (isUnit_of_dvd_one ⟨(m : ℤ) + 2, h7⟩) with hj1 | hj1 <;>
      rw [hj1] at h7 <;> omega
  have ht : Tendsto u atTop (𝓝 1) := by
    have hr : Tendsto (fun m : ℕ => ((m : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    have hc : Tendsto (fun m : ℕ => ((((m : ℝ) + 2)⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp hr
    have hc2 := hc.const_mul (2 * (Real.pi : ℂ) * Complex.I)
    have hc3 := (Complex.continuous_exp.tendsto _).comp hc2
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hc3
    refine hc3.congr fun m => ?_
    rw [hu]
    rfl
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), a z = 0 := by
    have ht' : Tendsto u atTop (𝓝[≠] 1) :=
      tendsto_nhdsWithin_iff.2 ⟨ht, Eventually.of_forall hu_ne⟩
    exact ht'.frequently (Eventually.of_forall hu0).frequently
  have hconn : IsPreconnected ({0}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) 0).isPreconnected
  have hz := ha.eqOn_zero_of_preconnected_of_frequently_eq_zero hconn
    (show (1 : ℂ) ∈ ({0}ᶜ : Set ℂ) by simp) hfreq
  intro z hz0
  exact hz (show z ∈ ({0}ᶜ : Set ℂ) by simpa using hz0)

theorem OMA.zero447497 (n : ℕ) (f : ℕ → ℂ → ℂ) (hf : IsEndomorphism n f) :
    ∀ k, 0 < k → k ≤ n → ∀ z : ℂ, z ≠ 0 → f k z = 0 := by
  obtain ⟨han, h01, hk1, hmul, hrec⟩ := hf
  have hf0 : ∀ z : ℂ, z ≠ 0 → f 0 z ≠ 0 := by
    intro z hz h0
    have h := hmul z z⁻¹ hz (inv_ne_zero hz)
    rw [mul_inv_cancel₀ hz, h01, h0, zero_mul] at h
    exact one_ne_zero h
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk0 hkn z hz
    have hrec' : ∀ z w : ℂ, z ≠ 0 → w ≠ 0 →
        f k (z * w) = f 0 z * f k w + f k z * f 0 w := by
      intro z w hz hw
      rw [hrec k hk0 hkn z w hz hw, Finset.sum_eq_zero, add_zero]
      intro j hj
      rw [Finset.mem_Ioo] at hj
      rw [ih j hj.2 hj.1 (by omega) z hz, zero_mul]
    have ha : AnalyticOnNhd ℂ (fun x => f k x / f 0 x) ({0}ᶜ : Set ℂ) :=
      (han k hkn).div (han 0 (Nat.zero_le n)) (fun x hx => hf0 x (by simpa using hx))
    have hadd : ∀ z w : ℂ, z ≠ 0 → w ≠ 0 → (fun x => f k x / f 0 x) (z * w)
        = (fun x => f k x / f 0 x) z + (fun x => f k x / f 0 x) w := by
      intro z w hz hw
      show f k (z * w) / f 0 (z * w) = f k z / f 0 z + f k w / f 0 w
      rw [hrec' z w hz hw, hmul z w hz hw]
      have h1 := hf0 z hz
      have h2 := hf0 w hw
      first | (field_simp; ring) | field_simp
    have h := OMA.add447497 _ ha hadd z hz
    have h' : f k z / f 0 z = 0 := h
    rcases div_eq_zero_iff.1 h' with h3 | h3
    · exact h3
    · exact absurd h3 (hf0 z hz)

theorem OMA.solution : type_of% @OMA.S_mo_447497.main := by
  intro n f g hf hg h0 k hk z hz
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact h0 z hz
  · rw [OMA.zero447497 n f hf k hkpos hk z hz, OMA.zero447497 n g hg k hkpos hk z hz]
