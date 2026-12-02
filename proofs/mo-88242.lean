import OMAStatements.S_mo_88242

open scoped ComplexConjugate IsMulCommutative

namespace KummerProof

open OMA.S_mo_88242

lemma cyclotomic (p : ℕ) (hp : p ≠ 0) :
    IsCyclotomicExtension (Set.range (fun k : ℕ => p ^ k)) ℚ (K p) := by
  have hs : {z : ℂ | ∃ n ∈ Set.range (fun k : ℕ => p ^ k), n ≠ 0 ∧ z ^ n = 1} =
      {z : ℂ | ∃ k : ℕ, z ^ (p ^ k) = 1} := by
    ext z
    constructor
    · rintro ⟨n, ⟨k, rfl⟩, _, h⟩
      exact ⟨k, h⟩
    · rintro ⟨k, h⟩
      exact ⟨p ^ k, ⟨k, rfl⟩, pow_ne_zero _ hp, h⟩
  have h := IntermediateField.isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot
    (Set.range (fun k : ℕ => p ^ k)) ℚ ℂ (by
      intro n hn hn0
      exact ⟨_, Complex.isPrimitiveRoot_exp_of_coprime 1 n hn0 (by simp)⟩)
  rw [hs] at h
  exact h

lemma same_norm {n : ℕ} (hn : n ≠ 0) {x y : ℂ} (h : x ^ n = y ^ n) :
    x * conj x = y * conj y := by
  have hnorm : ‖x‖ = ‖y‖ := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hn).mp
    (by simpa only [norm_pow] using congrArg norm h)
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]

lemma rational_norm (L : IntermediateField ℚ ℂ) [IsAbelianGalois ℚ L]
    (p : ℕ) (hp : p ≠ 0) (x : L) (hx : x ^ p = (p : L)) :
    ∃ q : ℚ, (q : ℂ) = (x : ℂ) * conj (x : ℂ) := by
  let c : L ≃ₐ[ℚ] L := (Complex.conjAe.restrictScalars ℚ).restrictNormal L
  have hc (y : L) : (c y : ℂ) = conj (y : ℂ) :=
    AlgEquiv.restrictNormal_commutes (Complex.conjAe.restrictScalars ℚ) L y
  have hfix : ∀ σ : L ≃ₐ[ℚ] L, σ (x * c x) = x * c x := by
    intro σ
    have hcomm : σ (c x) = c (σ x) := congrArg (fun f : L ≃ₐ[ℚ] L => f x) (mul_comm σ c)
    apply Subtype.ext
    simp only [map_mul, hcomm, IntermediateField.coe_mul, hc]
    apply same_norm hp
    have hs : (σ x) ^ p = (p : L) := by rw [← map_pow, hx, map_natCast]
    exact congrArg (fun y : L => (y : ℂ)) (hs.trans hx.symm)
  obtain ⟨q, hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (x * c x)).mpr hfix
  refine ⟨q, ?_⟩
  have h := congrArg (fun y : L => (y : ℂ)) hq
  simpa [hc] using h

lemma odd_prime_not_power (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) :
    ¬ ∃ x ∈ K p, x ^ p = (p : ℂ) := by
  let : Fact p.Prime := ⟨hp⟩
  let := cyclotomic p hp.ne_zero
  let := IsCyclotomicExtension.isAbelianGalois
    (Set.range (fun k : ℕ => p ^ k)) ℚ (K p)
  rintro ⟨x, hmem, hx⟩
  let y : K p := ⟨x, hmem⟩
  have hy : y ^ p = (p : K p) := Subtype.ext hx
  obtain ⟨q, hq⟩ := rational_norm (K p) p hp.ne_zero y hy
  have hqpow : q ^ p = (p : ℚ) ^ 2 := by
    apply (algebraMap ℚ ℂ).injective
    simp only [map_pow, map_natCast]
    rw [show (algebraMap ℚ ℂ) q = (q : ℂ) from map_ratCast (algebraMap ℚ ℂ) q]
    rw [hq, mul_pow, ← map_pow, hx]
    simp [pow_two]
  have hv := congrArg (padicValRat p) hqpow
  simp only [padicValRat.pow, padicValRat.self hp.one_lt, mul_one] at hv
  have hpdvd : (p : ℤ) ∣ 2 := ⟨padicValRat p q, hv.symm⟩
  have hp_le : (p : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) hpdvd
  have hp_ge := hp.two_le
  omega

lemma square_root_two : ∃ x ∈ K 2, x ^ 2 = (2 : ℂ) := by
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((1 : ℂ) / 8))
  have hz : IsPrimitiveRoot z 8 := by
    simpa [z] using Complex.isPrimitiveRoot_exp_of_coprime 1 8 (by norm_num) (by norm_num)
  have h8 : z ^ 8 = 1 := hz.pow_eq_one
  have h4 : z ^ 4 = -1 := by
    have hh : (z ^ 4 - 1) * (z ^ 4 + 1) = 0 := by
      calc
        _ = z ^ 8 - 1 := by ring
        _ = 0 := by rw [h8]; ring
    rcases mul_eq_zero.mp hh with h | h
    · have he : z ^ 4 = 1 := sub_eq_zero.mp h
      have hd := hz.dvd_of_pow_eq_one 4 he
      norm_num at hd
    · linear_combination h
  have hzmem : z ∈ K 2 := IntermediateField.subset_adjoin ℚ _ ⟨3, h8⟩
  refine ⟨z - z ^ 3, (K 2).sub_mem hzmem ((K 2).pow_mem hzmem 3), ?_⟩
  calc
    (z - z ^ 3) ^ 2 = z ^ 2 * (z ^ 4 + 1) - 2 * z ^ 4 := by ring
    _ = 2 := by rw [h4]; ring

end KummerProof

theorem OMA.solution : type_of% @OMA.S_mo_88242.main := by
  exact ⟨KummerProof.odd_prime_not_power, KummerProof.square_root_two⟩
