import OMAStatements.S_mo_298910

namespace OMA.P_mo_298910

lemma eval_zero_iff (f : Polynomial (ZMod 2)) : f.eval 0 = 0 ↔ f.coeff 0 = 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]

lemma zmod2_eq_one_of_ne_zero : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide

lemma eval_one_iff (f : Polynomial (ZMod 2)) : f.eval 1 = 0 ↔ Even f.support.card := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  have hcoeff : ∀ x ∈ f.support, f.coeff x * (1 : ZMod 2) ^ x = 1 := by
    intro x hx
    have hne : f.coeff x ≠ 0 := Polynomial.mem_support_iff.mp hx
    have hval : f.coeff x = 1 := zmod2_eq_one_of_ne_zero (f.coeff x) hne
    simp [hval]
  rw [Finset.sum_congr rfl hcoeff, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

lemma common_root_iff (f g : Polynomial (ZMod 2)) :
    (∃ α : AlgebraicClosure (ZMod 2), Polynomial.aeval α f = 0 ∧ Polynomial.aeval α g = 0) ↔
      ¬ IsCoprime f g := by
  constructor
  · rintro ⟨α, hf, hg⟩ ⟨a, b, hab⟩
    have h1 := congrArg (Polynomial.aeval α) hab
    simp [hf, hg] at h1
  · intro hnc
    let d := EuclideanDomain.gcd f g
    have hdu : ¬ IsUnit d := by
      rintro ⟨u, hu⟩
      apply hnc
      refine ⟨(u⁻¹ : (Polynomial (ZMod 2))ˣ) * EuclideanDomain.gcdA f g,
              (u⁻¹ : (Polynomial (ZMod 2))ˣ) * EuclideanDomain.gcdB f g, ?_⟩
      have hab : (u : Polynomial (ZMod 2)) = f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g := by
        rw [hu]
        exact EuclideanDomain.gcd_eq_gcd_ab f g
      calc (u⁻¹ : (Polynomial (ZMod 2))ˣ) * EuclideanDomain.gcdA f g * f +
            (u⁻¹ : (Polynomial (ZMod 2))ˣ) * EuclideanDomain.gcdB f g * g
          = (u⁻¹ : (Polynomial (ZMod 2))ˣ) * (f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g) := by ring
        _ = (u⁻¹ : (Polynomial (ZMod 2))ˣ) * (u : Polynomial (ZMod 2)) := by rw [← hab]
        _ = 1 := Units.inv_mul u
    by_cases hd0 : d = 0
    · have hf0 : f = 0 := by
        have := EuclideanDomain.gcd_dvd_left f g
        rw [show EuclideanDomain.gcd f g = 0 from hd0] at this
        exact zero_dvd_iff.mp this
      have hg0 : g = 0 := by
        have := EuclideanDomain.gcd_dvd_right f g
        rw [show EuclideanDomain.gcd f g = 0 from hd0] at this
        exact zero_dvd_iff.mp this
      exact ⟨0, by simp [hf0], by simp [hg0]⟩
    · have hdeg : (Polynomial.map (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))) d).degree ≠ 0 := by
        rw [Polynomial.degree_map_eq_of_injective (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))).injective]
        intro hdeg0
        apply hdu
        exact Polynomial.isUnit_iff_degree_eq_zero.mpr hdeg0
      obtain ⟨α, hα⟩ := IsAlgClosed.exists_root _ hdeg
      have haeval_d : Polynomial.aeval α d = 0 := by
        rwa [Polynomial.aeval_def, ← Polynomial.eval_map]
      obtain ⟨qf, hqf⟩ := EuclideanDomain.gcd_dvd_left f g
      obtain ⟨qg, hqg⟩ := EuclideanDomain.gcd_dvd_right f g
      refine ⟨α, ?_, ?_⟩
      · rw [hqf, map_mul, haeval_d, zero_mul]
      · rw [hqg, map_mul, haeval_d, zero_mul]

end OMA.P_mo_298910

theorem OMA.solution : type_of% @OMA.S_mo_298910.main :=
  ⟨OMA.P_mo_298910.eval_zero_iff,
   OMA.P_mo_298910.eval_one_iff,
   OMA.P_mo_298910.common_root_iff⟩
