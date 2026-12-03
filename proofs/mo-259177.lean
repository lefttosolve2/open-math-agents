import OMAStatements.S_mo_259177

open scoped NumberField
namespace D7Unity

lemma norm_bound (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    (e : K →ₐ[ℚ] ℂ) (x : 𝓞 K) (hx : x ≠ 0) (M : ℝ)
    (hb : ∀ σ : K ≃ₐ[ℚ] K, σ ≠ AlgEquiv.refl → ‖e (σ (x : K))‖ ≤ M) :
    1 ≤ ‖e (x : K)‖ * M^(Module.finrank ℚ K - 1) := by
  classical
  letI : Fintype (K ≃ₐ[ℚ] K) := Fintype.ofFinite _
  have hn : Algebra.norm ℤ x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
  have ha : (1 : ℤ) ≤ |Algebra.norm ℤ x| := by
    have hh := abs_pos.mpr hn
    omega
  have hlow : (1 : ℝ) ≤ ‖(Algebra.norm ℤ x : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast ha
  have hcast : e (algebraMap ℚ K (Algebra.norm ℚ (x : K))) = (Algebra.norm ℤ x : ℂ) := by
    rw [← Algebra.coe_norm_int x, e.commutes]
    simp
  have hnorm : (Algebra.norm ℤ x : ℂ) = ∏ σ : K ≃ₐ[ℚ] K, e (σ (x : K)) := by
    rw [← hcast, Algebra.norm_eq_prod_automorphisms, map_prod]
    apply Finset.prod_congr (by ext σ; simp)
    intro σ hσ
    rfl
  calc
    1 ≤ ‖(Algebra.norm ℤ x : ℂ)‖ := hlow
    _ = ∏ σ : K ≃ₐ[ℚ] K, ‖e (σ (x : K))‖ := by rw [hnorm, norm_prod]
    _ = ‖e (x : K)‖ * ∏ σ ∈ (Finset.univ.erase (AlgEquiv.refl : K ≃ₐ[ℚ] K)),
        ‖e (σ (x : K))‖ := by
      simpa only [AlgEquiv.coe_refl, id_eq] using
        (Finset.mul_prod_erase Finset.univ (fun σ : K ≃ₐ[ℚ] K => ‖e (σ (x : K))‖)
          (Finset.mem_univ (AlgEquiv.refl : K ≃ₐ[ℚ] K))).symm
    _ ≤ ‖e (x : K)‖ * M^(Fintype.card (K ≃ₐ[ℚ] K) - 1) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have hh := Finset.prod_le_prod
        (fun σ (_ : σ ∈ Finset.univ.erase (AlgEquiv.refl : K ≃ₐ[ℚ] K)) => norm_nonneg (e (σ (x : K))))
        (fun σ hσ => hb σ (Finset.mem_erase.mp hσ).1)
      simpa only [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ] using hh
    _ = _ := by rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank]


theorem whole : type_of% @OMA.S_mo_259177.main := by
  classical
  intro n z hn hz S hS
  letI : NeZero n := ⟨hn.ne'⟩
  let F : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {z}
  letI : IsCyclotomicExtension {n} ℚ F :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin (n := n) (K := ℚ) (L := ℂ) F hz).mpr rfl
  letI : NumberField F := IsCyclotomicExtension.numberField (S := {n}) (K := ℚ) (L := F)
  letI : IsGalois ℚ F := IsCyclotomicExtension.isGalois (S := {n}) (K := ℚ) (L := F)
  let ζ : F := ⟨z, IntermediateField.subset_adjoin ℚ {z} (by simp)⟩
  have hζ : IsPrimitiveRoot ζ n :=
    (IsPrimitiveRoot.coe_submonoidClass_iff (N := F) (ζ := ζ)).mp hz
  let e : F →ₐ[ℚ] ℂ := F.val
  let a : F := ∑ i ∈ S, ζ^i.val
  have hint : IsIntegral ℤ a := by
    dsimp only [a]
    exact IsIntegral.sum (fun i : Fin n => ζ^i.val) (fun i hi => (hζ.isIntegral hn).pow i.val)
  let A : 𝓞 F := ⟨a, hint⟩
  have hea : e a = ∑ i ∈ S, z^i.val := by
    dsimp only [a]
    simp only [map_sum, map_pow]
    rfl
  have ha : a ≠ 0 := by
    intro he
    apply hS
    rw [← hea, he, map_zero]
  have hA : A ≠ 0 := fun h => ha (congrArg (fun t : 𝓞 F => (t : F)) h)
  have hb (σ : F ≃ₐ[ℚ] F) : ‖e (σ a)‖ ≤ (S.card : ℝ) := by
    have hp : IsPrimitiveRoot (e (σ ζ)) n :=
      (hζ.map_of_injective (f := σ) σ.injective).map_of_injective (f := e) e.injective
    have he : e (σ a) = ∑ i ∈ S, (e (σ ζ))^i.val := by
      dsimp only [a]
      simp only [map_sum, map_pow]
    rw [he]
    calc
      _ ≤ ∑ i ∈ S, ‖(e (σ ζ))^i.val‖ := norm_sum_le _ _
      _ = _ := by simp [norm_pow, hp.norm'_eq_one hn.ne']
  have hdim : Module.finrank ℚ F = n.totient :=
    IsCyclotomicExtension.finrank (K := ℚ) (n := n) F (Polynomial.cyclotomic.irreducible_rat hn)
  have hmain := norm_bound F e A hA (S.card : ℝ) (fun σ hσ => hb σ)
  rw [hdim] at hmain
  change 1 ≤ ‖e a‖ * (S.card : ℝ)^(n.totient-1) at hmain
  rw [hea] at hmain
  exact hmain

end D7Unity

theorem OMA.solution : type_of% @OMA.S_mo_259177.main := D7Unity.whole
