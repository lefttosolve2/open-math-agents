import OMAStatements.S_mo_460539

open Polynomial CategoryTheory

namespace OMA.P_mo_460539

open OMA.S_mo_460539

private theorem galois_extension : IsGalois ℚ K :=
  isGalois_iff.2 ⟨inferInstance, Polynomial.SplittingField.instNormal definingPolynomial⟩

private theorem root_exists : ∃ z : K, z ^ 2 + z + 1 = 0 := by
  let f : K[X] := thirdRootPolynomial.map (algebraMap ℚ K)
  have hdeg : f.natDegree = 2 := by
    dsimp only [f, thirdRootPolynomial]
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
    compute_degree!
  have hdeg0 : f.natDegree ≠ 0 := by rw [hdeg]; decide
  have hdef : definingPolynomial.natDegree = 4 := by
    unfold definingPolynomial thirdRootPolynomial
    compute_degree!
  have hdef0 : definingPolynomial ≠ 0 := by
    intro h
    simp [h] at hdef
  have hsplit : f.Splits := by
    apply (Polynomial.SplittingField.splits definingPolynomial).of_dvd
    · exact Polynomial.map_ne_zero hdef0
    · exact Polynomial.map_dvd _ (dvd_mul_right _ _)
  obtain ⟨z, hz⟩ := hsplit.exists_eval_eq_zero (degree_ne_of_natDegree_ne hdeg0)
  exact ⟨z, by simpa [f, thirdRootPolynomial, Polynomial.eval_add, Polynomial.eval_pow] using hz⟩

private theorem root_not_rat {z : K} (hz : z ^ 2 + z + 1 = 0) :
    z ∉ Set.range (algebraMap ℚ K) := by
  rintro ⟨a, rfl⟩
  have ha : a ^ 2 + a + 1 = 0 := (algebraMap ℚ K).injective (by simpa using hz)
  nlinarith [sq_nonneg (a + 1 / 2)]

private theorem primitive_and_moved {z : K} (hz : z ^ 2 + z + 1 = 0) :
    ∃ ζ : Kˣ, IsPrimitiveRoot ζ 3 ∧ ∃ σ : G, σ (ζ : K) ≠ (ζ : K) := by
  let : IsGalois ℚ K := galois_extension
  have hz0 : z ≠ 0 := by
    rintro rfl
    norm_num at hz
  have hz1 : z ≠ 1 := by
    rintro rfl
    norm_num at hz
  have hpow : z ^ 3 = 1 := by linear_combination (z - 1) * hz
  let ζ := Units.mk0 z hz0
  have hpow' : ζ ^ 3 = 1 := by
    apply Units.ext
    simpa [ζ] using hpow
  have ho : orderOf ζ = 3 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (orderOf_dvd_of_pow_eq_one hpow') with h | h
    · exact False.elim (hz1 (by simpa [ζ] using congrArg Units.val (orderOf_eq_one_iff.mp h)))
    · exact h
  refine ⟨ζ, ⟨hpow', fun m hm => ?_⟩, ?_⟩
  · simpa [ho] using orderOf_dvd_of_pow_eq_one hm
  · change ∃ σ : K ≃ₐ[ℚ] K, σ z ≠ z
    by_contra h
    push Not at h
    exact root_not_rat hz ((IsGalois.mem_range_algebraMap_iff_fixed z).2 h)

private theorem no_coefficients {ζ : Kˣ} {σ : G} (hmoved : σ (ζ : K) ≠ (ζ : K))
    (n : ℕ) (ρ : G →* SL n) :
    ¬ ∃ φ : Rep.res ρ (Rep.trivial ℤ (SL n) (ZMod 3)) ⟶ Rep.ofAlgebraAutOnUnits ℚ K,
      φ.hom (1 : ZMod 3) = Additive.ofMul ζ := by
  rintro ⟨φ, hφ⟩
  have he := Rep.hom_comm_apply φ σ (1 : ZMod 3)
  rw [Rep.coe_res_obj_ρ', Rep.trivial_ρ_apply, hφ] at he
  have he' := congrArg (fun x : Additive Kˣ => ((Additive.toMul x : Kˣ) : K)) he
  exact hmoved he'.symm

theorem answer : type_of% @OMA.S_mo_460539.main := by
  obtain ⟨z, hz⟩ := root_exists
  obtain ⟨ζ, hζ, σ, hσ⟩ := primitive_and_moved hz
  exact ⟨galois_extension, inferInstance, ζ, hζ, ⟨σ, hσ⟩, no_coefficients hσ⟩

end OMA.P_mo_460539

theorem OMA.solution : type_of% @OMA.S_mo_460539.main := OMA.P_mo_460539.answer
