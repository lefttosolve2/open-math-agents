import FormalConjectures.Wikipedia.NoetherProblem

open MvPolynomial NoetherProblem Equiv

variable (K : Type) {L ι : Type} [Field K] [Field L] [Algebra K L]

abbrev F (I : Type) := FractionRing (MvPolynomial I K)

noncomputable abbrev ph (σ : Perm ι) : F K ι ≃ₐ[K] F K ι :=
  IsFractionRing.algEquivOfAlgEquiv (renameEquiv K σ)

lemma pa (σ : Perm ι) (a : MvPolynomial ι K) :
    ph K σ (algebraMap _ _ a) = algebraMap _ _ (rename σ a) :=
  IsFractionRing.algEquivOfAlgEquiv_algebraMap _ a

lemma p1 : ph K (1 : Perm ι) = 1 := AlgEquiv.ext fun y => by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial ι K) y
  simp

variable [Fintype ι]

lemma m (e : L ≃ₐ[K] F K ι) (E : IntermediateField K L)
    (hE : ∀ x : L, x ∈ E ↔ ∀ σ : Perm ι, e.symm (ph K σ (e x)) = x) :
    IsRationalExtension K E (Fin (Fintype.card ι)) := by
  classical
  set P := MvPolynomial (Fin (Fintype.card ι)) K
  set A := MvPolynomial ι K
  set FR := F K ι
  let s := esymmAlgEquiv ι K rfl
  let f : P →ₐ[K] L := e.symm.toAlgHom.comp ((IsScalarTower.toAlgHom K A FR).comp
    ((symmetricSubalgebra ι K).val.comp s.toAlgHom))
  have fmem : ∀ p, f p ∈ E := fun p => (hE _).2 fun σ => by
    dsimp [f]
    rw [AlgEquiv.apply_symm_apply, pa, (s p).2 σ]
  let g : P →ₐ[K] E := f.codRestrict E.toSubalgebra fmem
  have ginj : Function.Injective g := fun p q h => s.injective (Subtype.ext
    (IsFractionRing.injective A FR (e.symm.injective (congrArg Subtype.val h))))
  let : Algebra P E := g.toAlgebra
  have hg : ∀ p, (algebraMap P E p : L) = e.symm (algebraMap A FR (s p : A)) := fun _ => rfl
  have : FaithfulSMul P E := (faithfulSMul_iff_algebraMap_injective P E).2 ginj
  have : IsFractionRing P E := .of_field _ _ fun z => by
    obtain ⟨p, q, hq, hpq⟩ := IsFractionRing.div_surjective (A := A) (e z)
    have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
    have haq : algebraMap A FR q ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A FR)).2 hq0
    set Q := ∏ σ : Perm ι, rename σ q with hQd
    obtain ⟨R, hR⟩ : q ∣ Q := by
      simpa [hQd] using Finset.dvd_prod_of_mem (fun σ : Perm ι => rename σ q) (Finset.mem_univ 1)
    have hQsym : Q.IsSymmetric := fun τ => by
      simp only [hQd, map_prod, rename_rename]
      exact Fintype.prod_equiv (Equiv.mulLeft τ) _ _ fun σ => rfl
    have hQ0 : Q ≠ 0 := Finset.prod_ne_zero_iff.2 fun σ _ =>
      by simpa using (renameEquiv K σ).injective.ne hq0
    have hkey : algebraMap A FR (p * R) = e z * algebraMap A FR Q := by
      rw [← hpq, hR, map_mul, map_mul, div_mul_eq_mul_div, eq_div_iff haq]
      ring
    have hPsym : (p * R).IsSymmetric := fun τ => IsFractionRing.injective A FR (by
      rw [← pa, hkey, map_mul, e.symm_apply_eq.1 ((hE z).1 z.2 τ), pa, hQsym τ])
    refine ⟨s.symm ⟨p * R, hPsym⟩, s.symm ⟨Q, hQsym⟩, ?_⟩
    have hgy : algebraMap P E (s.symm ⟨Q, hQsym⟩) ≠ 0 :=
      (map_ne_zero_iff _ ginj).2 (by simpa [Subtype.ext_iff] using hQ0)
    rw [eq_div_iff hgy]
    exact Subtype.ext (e.injective (by simpa [hg] using hkey.symm))
  have : IsScalarTower K P E := .of_algebraMap_eq' g.comp_algebraMap.symm
  exact ⟨⟨((FractionRing.algEquiv P E).restrictScalars K).symm⟩⟩

open IntermediateField in
theorem OMA.solution : type_of% @NoetherProblem.noether_problem.variants.two := by
  intro K L ι _ _ _ _ _ hι e H hH
  classical
  obtain rfl | ⟨h, hh, hne⟩ := H.bot_or_exists_ne_one
  · exact ⟨ι, ⟨⟨((equivOfEq fixedField_bot).trans topEquiv).trans e⟩⟩⟩
  obtain ⟨σ, rfl⟩ := hH h hh
  refine ⟨_, m _ e _ fun x => (mem_fixedField_iff _ _).trans ⟨fun hx τ => ?_, fun hx h' hh' => ?_⟩⟩
  · by_contra hc
    have := Fintype.two_lt_card_iff.2 ⟨1, σ, τ, by rintro rfl; simp [p1, AlgEquiv.ext_iff] at hne,
      by rintro rfl; simp [p1] at hc, by rintro rfl; exact hc (hx _ hh)⟩
    simp [Fintype.card_perm, hι] at this
  obtain ⟨τ, rfl⟩ := hH h' hh'
  exact hx τ
