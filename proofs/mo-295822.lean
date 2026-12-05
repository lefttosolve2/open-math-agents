import OMAStatements.S_mo_295822
import Mathlib

lemma OMA.not_prop {K : Type*} [Field K] [Algebra ℚ K] (z : Fin 3 → K) (h0 : z 0 = 1)
    (h1 : z 1 ∉ Set.range (algebraMap ℚ K)) : ¬ OMA.S_mo_295822.ProportionalToRational z := by
  rintro ⟨c, r, hr⟩
  apply h1
  have e0 := hr 0
  have e1 := hr 1
  rw [h0] at e0
  have hc : c = (algebraMap ℚ K (r 0))⁻¹ := eq_inv_of_mul_eq_one_left e0.symm
  refine ⟨(r 0)⁻¹ * r 1, ?_⟩
  rw [map_mul, map_inv₀, e1, hc]

theorem OMA.solution : type_of% @OMA.S_mo_295822.main := by
  intro K _ _ _ _ h
  have hcard : Nat.card (K ≃ₐ[ℚ] K) = 3 := by rw [IsGalois.card_aut_eq_finrank, h]
  obtain ⟨σ, hσ⟩ : ∃ σ : K ≃ₐ[ℚ] K, σ ≠ 1 := by
    by_contra hall
    push Not at hall
    have hs : Subsingleton (K ≃ₐ[ℚ] K) := ⟨fun a b => (hall a).trans (hall b).symm⟩
    have h1 := Nat.card_of_subsingleton (1 : K ≃ₐ[ℚ] K)
    omega
  have h3 : σ ^ 3 = 1 := by rw [← hcard]; exact pow_card_eq_one'
  have hσ3 : ∀ d : K, σ (σ (σ d)) = d := by
    intro d
    have h4 := congrArg (fun τ : K ≃ₐ[ℚ] K => τ d) h3
    simpa [pow_succ, AlgEquiv.mul_apply] using h4
  obtain ⟨c, hc⟩ : ∃ c : K, c ∉ Set.range (algebraMap ℚ K) := by
    by_contra hall
    push Not at hall
    have h1 : Module.finrank ℚ K = 1 := by
      rw [finrank_eq_one_iff_of_nonzero' (1 : K) one_ne_zero]
      intro w
      obtain ⟨q, hq⟩ := hall w
      exact ⟨q, by rw [← hq, Algebra.algebraMap_eq_smul_one]⟩
    omega
  obtain ⟨d, hd⟩ : ∃ d : K, d = σ c * c / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : K, b = (d - σ d + σ (σ d)) / 2 := ⟨_, rfl⟩
  haveI : CharZero K := algebraRat.charZero K
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hσb : σ b = (σ d - σ (σ d) + d) / 2 := by
    rw [hb, map_div₀, map_add, map_sub, hσ3, map_ofNat]
  have hb' : 2 * b = d - σ d + σ (σ d) := by rw [hb]; field_simp
  have hσb' : 2 * σ b = σ d - σ (σ d) + d := by rw [hσb]; field_simp
  have hd' : 2 * d = σ c * c := by rw [hd]; field_simp
  have key : 2 * σ b + 2 * b = σ c * c := by
    linear_combination hσb' + hb' + hd'
  refine ⟨σ, hσ, ![1, σ c, σ b], ![1, c, b], ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp
  · show 2 * σ b * 1 - σ c * c + 2 * 1 * b = 0
    linear_combination key
  · refine OMA.not_prop _ rfl ?_
    rintro ⟨q, hq⟩
    apply hc
    have h5 := congrArg σ.symm hq
    exact ⟨q, by simpa using h5⟩
  · exact OMA.not_prop _ rfl hc
