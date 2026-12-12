import OMAStatements.S_mo_413518

open scoped CStarAlgebra MultiplierAlgebra ComplexOrder
open OMA.S_mo_413518

open ContinuousLinearMap

private theorem noIdentity_prod {A : Type} [Mul A] [Zero A] (h : NoIdentity A) :
    NoIdentity (A × A) := by
  rintro ⟨e, he⟩
  apply h
  exact ⟨e.1, fun a => ⟨congrArg Prod.fst (he (a, 0)).1, congrArg Prod.fst (he (a, 0)).2⟩⟩

private theorem not_equiv_prod {A : Type} [NonUnitalRing A] [Nontrivial A] (h : PrimeMul A) :
    ¬ Nonempty ((A × A) ≃+* A) := by
  rintro ⟨e⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : A)
  let p : A × A := (x, 0)
  let q : A × A := (0, x)
  have hp : p ≠ 0 := fun h => hx (congrArg Prod.fst h)
  have hq : q ≠ 0 := fun h => hx (congrArg Prod.snd h)
  have hep : e p ≠ 0 := fun h => hp (e.injective (h.trans (map_zero e).symm))
  have heq : e q ≠ 0 := fun h => hq (e.injective (h.trans (map_zero e).symm))
  obtain ⟨r, hr⟩ := h (e p) (e q) hep heq
  obtain ⟨z, rfl⟩ := e.surjective r
  have hz : p * z * q = 0 := by ext <;> simp [p, q]
  apply hr
  simp only [← map_mul, hz, map_zero]

private theorem traceless_prod {A : Type} [NonUnitalCStarAlgebra A] (h : Traceless A) :
    Traceless (A × A) := by
  intro τ hpos htr
  have hleft : τ.comp (inl ℂ A A) = 0 := by
    apply h
    · intro a
      have hs : star (a, (0 : A)) * (a, 0) = (star a * a, 0) :=
        Prod.ext rfl (by change star (0 : A) * 0 = 0; simp)
      simpa only [comp_apply, inl_apply, hs] using hpos (a, (0 : A))
    · intro a b
      simpa using htr (a, (0 : A)) (b, (0 : A))
  have hright : τ.comp (inr ℂ A A) = 0 := by
    apply h
    · intro a
      have hs : star ((0 : A), a) * (0, a) = (0, star a * a) :=
        Prod.ext (by change star (0 : A) * 0 = 0; simp) rfl
      simpa only [comp_apply, inr_apply, hs] using hpos ((0 : A), a)
    · intro a b
      simpa using htr ((0 : A), a) ((0 : A), b)
  apply ContinuousLinearMap.ext
  intro z
  have hsum : z = inl ℂ A A z.1 + inr ℂ A A z.2 := by ext <;> simp
  have h₁ : τ (inl ℂ A A z.1) = 0 := DFunLike.congr_fun hleft z.1
  have h₂ : τ (inr ℂ A A z.2) = 0 := DFunLike.congr_fun hright z.2
  rw [zero_apply]
  conv_lhs => rw [hsum, map_add]
  rw [h₁, h₂, add_zero]

private noncomputable def joinDC {A : Type} [NonUnitalCStarAlgebra A]
    (x : 𝓜(ℂ, A) × 𝓜(ℂ, A)) : 𝓜(ℂ, A × A) where
  fst := x.1.fst.prodMap x.2.fst
  snd := x.1.snd.prodMap x.2.snd
  central a b := Prod.ext (x.1.central a.1 b.1) (x.2.central a.2 b.2)

private lemma dc_left_fst {A : Type} [NonUnitalCStarAlgebra A]
    (d : 𝓜(ℂ, A × A)) (a : A) : (d.fst (a, 0)).2 = 0 := by
  have h := congrArg Prod.snd (d.central (0, star (d.fst (a, 0)).2) (a, 0))
  have hz : star (d.fst (a, 0)).2 * (d.fst (a, 0)).2 = 0 := by simpa using h.symm
  exact (CStarRing.star_mul_self_eq_zero_iff _).mp hz

private lemma dc_left_snd {A : Type} [NonUnitalCStarAlgebra A]
    (d : 𝓜(ℂ, A × A)) (a : A) : (d.snd (a, 0)).2 = 0 := by
  have h := congrArg Prod.snd (d.central (a, 0) (0, star (d.snd (a, 0)).2))
  have hz : (d.snd (a, 0)).2 * star (d.snd (a, 0)).2 = 0 := by simpa using h
  exact (CStarRing.mul_star_self_eq_zero_iff _).mp hz

private lemma dc_right_fst {A : Type} [NonUnitalCStarAlgebra A]
    (d : 𝓜(ℂ, A × A)) (a : A) : (d.fst (0, a)).1 = 0 := by
  have h := congrArg Prod.fst (d.central (star (d.fst (0, a)).1, 0) (0, a))
  have hz : star (d.fst (0, a)).1 * (d.fst (0, a)).1 = 0 := by simpa using h.symm
  exact (CStarRing.star_mul_self_eq_zero_iff _).mp hz

private lemma dc_right_snd {A : Type} [NonUnitalCStarAlgebra A]
    (d : 𝓜(ℂ, A × A)) (a : A) : (d.snd (0, a)).1 = 0 := by
  have h := congrArg Prod.fst (d.central (0, a) (star (d.snd (0, a)).1, 0))
  have hz : (d.snd (0, a)).1 * star (d.snd (0, a)).1 = 0 := by simpa using h
  exact (CStarRing.mul_star_self_eq_zero_iff _).mp hz

private noncomputable def restrictDCLeft {A : Type} [NonUnitalCStarAlgebra A]
    (d : 𝓜(ℂ, A × A)) : 𝓜(ℂ, A) where
  fst := (fst ℂ A A).comp (d.fst.comp (inl ℂ A A))
  snd := (fst ℂ A A).comp (d.snd.comp (inl ℂ A A))
  central a b := congrArg Prod.fst (d.central (a, 0) (b, 0))

private noncomputable def restrictDCRight {A : Type} [NonUnitalCStarAlgebra A]
    (d : 𝓜(ℂ, A × A)) : 𝓜(ℂ, A) where
  fst := (snd ℂ A A).comp (d.fst.comp (inr ℂ A A))
  snd := (snd ℂ A A).comp (d.snd.comp (inr ℂ A A))
  central a b := congrArg Prod.snd (d.central (0, a) (0, b))

private theorem join_surjective {A : Type} [NonUnitalCStarAlgebra A] :
    Function.Surjective (joinDC (A := A)) := by
  intro d
  refine ⟨(restrictDCLeft d, restrictDCRight d), DoubleCentralizer.ext ℂ (A × A) _ _ ?_⟩
  apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro z
  · have hz : z = (z.1, 0) + (0, z.2) := by ext <;> simp
    change ((d.fst (z.1, 0)).1, (d.fst (0, z.2)).2) = d.fst z
    have he : d.fst z = d.fst (z.1, 0) + d.fst (0, z.2) := by rw [← map_add, ← hz]
    rw [he]
    apply Prod.ext
    · change _ = (d.fst (z.1, 0)).1 + (d.fst (0, z.2)).1
      rw [dc_right_fst, add_zero]
    · change _ = (d.fst (z.1, 0)).2 + (d.fst (0, z.2)).2
      rw [dc_left_fst, zero_add]
  · have hz : z = (z.1, 0) + (0, z.2) := by ext <;> simp
    change ((d.snd (z.1, 0)).1, (d.snd (0, z.2)).2) = d.snd z
    have he : d.snd z = d.snd (z.1, 0) + d.snd (0, z.2) := by rw [← map_add, ← hz]
    rw [he]
    apply Prod.ext
    · change _ = (d.snd (z.1, 0)).1 + (d.snd (0, z.2)).1
      rw [dc_right_snd, add_zero]
    · change _ = (d.snd (z.1, 0)).2 + (d.snd (0, z.2)).2
      rw [dc_left_snd, zero_add]

private theorem join_injective {A : Type} [NonUnitalCStarAlgebra A] :
    Function.Injective (joinDC (A := A)) := by
  intro d e h
  apply Prod.ext <;> apply DoubleCentralizer.ext <;> apply Prod.ext <;>
    apply ContinuousLinearMap.ext <;> intro a
  · exact congrArg (fun z : 𝓜(ℂ, A × A) => (z.fst (a, 0)).1) h
  · exact congrArg (fun z : 𝓜(ℂ, A × A) => (z.snd (a, 0)).1) h
  · exact congrArg (fun z : 𝓜(ℂ, A × A) => (z.fst (0, a)).2) h
  · exact congrArg (fun z : 𝓜(ℂ, A × A) => (z.snd (0, a)).2) h

private noncomputable def joinHom {A : Type} [NonUnitalCStarAlgebra A] :
    (𝓜(ℂ, A) × 𝓜(ℂ, A)) →⋆ₙₐ[ℂ] 𝓜(ℂ, A × A) where
  toFun := joinDC
  map_zero' := by
    apply DoubleCentralizer.ext
    apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro x <;> rfl
  map_add' a b := by
    apply DoubleCentralizer.ext
    apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro x <;> rfl
  map_smul' c a := by
    apply DoubleCentralizer.ext
    apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro x <;> rfl
  map_mul' a b := by
    apply DoubleCentralizer.ext
    apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro x <;> rfl
  map_star' a := by
    apply DoubleCentralizer.ext
    apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro x
    · change ((star a.1).fst x.1, (star a.2).fst x.2) = (star (joinDC a)).fst x
      simp only [DoubleCentralizer.star_fst]
      rfl
    · change ((star a.1).snd x.1, (star a.2).snd x.2) = (star (joinDC a)).snd x
      simp only [DoubleCentralizer.star_snd]
      rfl

private theorem traceless_multipliers_prod {A : Type} [NonUnitalCStarAlgebra A]
    (h : Traceless (𝓜(ℂ, A))) : Traceless (𝓜(ℂ, A × A)) := by
  intro τ hpos htr
  let j := joinHom (A := A)
  let jL : (𝓜(ℂ, A) × 𝓜(ℂ, A)) →L[ℂ] 𝓜(ℂ, A × A) :=
    (j : _ →ₗ[ℂ] _).mkContinuous 1 (fun x => by
      rw [one_mul]
      exact (NonUnitalStarAlgHom.norm_map j join_injective x).le)
  have hz : τ.comp jL = 0 := by
    apply traceless_prod h
    · intro a
      change 0 ≤ τ (j (star a * a))
      rw [map_mul, map_star]
      exact hpos (j a)
    · intro a b
      change τ (j (a * b)) = τ (j (b * a))
      simp only [map_mul]
      exact htr (j a) (j b)
  apply ContinuousLinearMap.ext
  intro d
  obtain ⟨x, rfl⟩ := join_surjective d
  exact DFunLike.congr_fun hz x

private def prodCP {A B : Type} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [PartialOrder A] [PartialOrder B] [StarOrderedRing A] [StarOrderedRing B]
    (f : A →CP B) : (A × A) →CP (B × B) where
  toLinearMap := f.toLinearMap.prodMap f.toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    let f₁ := NonUnitalStarAlgHom.fst ℂ A A
    let f₂ := NonUnitalStarAlgHom.snd ℂ A A
    let j₁ := NonUnitalStarAlgHom.inl ℂ B B
    let j₂ := NonUnitalStarAlgHom.inr ℂ B B
    have hp₁ : 0 ≤ M.map f₁ := map_nonneg (CStarMatrix.mapₙₐ f₁) hM
    have hp₂ : 0 ≤ M.map f₂ := map_nonneg (CStarMatrix.mapₙₐ f₂) hM
    have hq₁ : 0 ≤ ((M.map f₁).map f).map j₁ :=
      map_nonneg (CStarMatrix.mapₙₐ j₁) (f.map_cstarMatrix_nonneg _ hp₁)
    have hq₂ : 0 ≤ ((M.map f₂).map f).map j₂ :=
      map_nonneg (CStarMatrix.mapₙₐ j₂) (f.map_cstarMatrix_nonneg _ hp₂)
    have he : M.map (f.toLinearMap.prodMap f.toLinearMap) =
        ((M.map f₁).map f).map j₁ + ((M.map f₂).map f).map j₂ := by
      apply CStarMatrix.ext
      intro i j
      simp only [CStarMatrix.map_apply, CStarMatrix.add_apply]
      change (f (M i j).1, f (M i j).2) = (f (M i j).1, 0) + (0, f (M i j).2)
      exact Prod.ext (add_zero _).symm (zero_add _).symm
    rw [he]
    exact add_nonneg hq₁ hq₂

private theorem nuclear_prod {A : Type} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (h : Nuclear A) : Nuclear (A × A) := by
  classical
  intro s ε hε
  let s' := s.image Prod.fst ∪ s.image Prod.snd
  obtain ⟨F, φ, ψ, hφ, hψ, hap⟩ := h s' ε hε
  let Fprod : FiniteCStar := { Carrier := F.Carrier × F.Carrier }
  refine ⟨Fprod, prodCP φ, prodCP ψ, ?_, ?_, ?_⟩
  · intro a
    change ‖(φ a.1, φ a.2)‖ ≤ ‖a‖
    simp only [Prod.norm_def, max_le_iff]
    exact ⟨(hφ a.1).trans (le_max_left _ _), (hφ a.2).trans (le_max_right _ _)⟩
  · intro b
    change ‖(ψ b.1, ψ b.2)‖ ≤ ‖b‖
    simp only [Prod.norm_def, max_le_iff]
    exact ⟨(hψ b.1).trans (le_max_left _ _), (hψ b.2).trans (le_max_right _ _)⟩
  · intro a ha
    change ‖(ψ (φ a.1) - a.1, ψ (φ a.2) - a.2)‖ < ε
    simp only [Prod.norm_def, max_lt_iff]
    exact ⟨hap _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)),
      hap _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))⟩

private theorem rankOne_compact {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) : IsCompactOperator (InnerProductSpace.rankOne ℂ x y) := by
  rw [InnerProductSpace.rankOne_def']
  exact (isCompactOperator_of_locallyCompactSpace_rng (toSpanSingleton ℂ x)).comp_clm
    (innerSL ℂ y)

private theorem compact_prime {H A : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NonUnitalCStarAlgebra A]
    (j : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (hj : Function.Injective j)
    (hK : ∀ T : H →L[ℂ] H, (∃ a : A, j a = T) ↔ IsCompactOperator T) :
    PrimeMul A := by
  classical
  intro a b ha hb
  obtain ⟨v, hv⟩ : ∃ v, j a v ≠ 0 := by
    by_contra! h
    apply ha
    apply hj
    rw [map_zero]
    exact ContinuousLinearMap.ext h
  obtain ⟨u, hu⟩ : ∃ u, j b u ≠ 0 := by
    by_contra! h
    apply hb
    apply hj
    rw [map_zero]
    exact ContinuousLinearMap.ext h
  obtain ⟨r, hr⟩ := (hK _).2 (rankOne_compact v (j b u))
  refine ⟨r, fun h => ?_⟩
  have he := DFunLike.congr_fun (congrArg j h) u
  rw [map_mul, map_mul, map_zero, hr] at he
  change j a (InnerProductSpace.rankOne ℂ v (j b u) (j b u)) = 0 at he
  rw [InnerProductSpace.rankOne_apply, map_smul] at he
  have hc : inner ℂ (j b u) (j b u) ≠ 0 :=
    fun h => hu (by simpa using h)
  exact hc ((smul_eq_zero.mp he).resolve_right hv)

private theorem compact_noIdentity {H A : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NonUnitalCStarAlgebra A]
    (j : A →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (hK : ∀ T : H →L[ℂ] H, (∃ a : A, j a = T) ↔ IsCompactOperator T)
    (hH : ¬ FiniteDimensional ℂ H) (z : H) (hz : z ≠ 0) : NoIdentity A := by
  rintro ⟨e, he⟩
  have hI : j e = ContinuousLinearMap.id ℂ H := by
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨r, hr⟩ := (hK _).2 (rankOne_compact v z)
    have h := DFunLike.congr_fun (congrArg j (he r).1) z
    rw [map_mul, hr] at h
    change j e (InnerProductSpace.rankOne ℂ v z z) = InnerProductSpace.rankOne ℂ v z z at h
    rw [InnerProductSpace.rankOne_apply, map_smul] at h
    have hc : inner ℂ z z ≠ 0 := fun h => hz (by simpa using h)
    exact smul_right_injective H hc h
  have hcompact := (hK (ContinuousLinearMap.id ℂ H)).mp ⟨e, hI⟩
  exact hH (FiniteDimensional.of_isCompactOperator_id hcompact)

theorem OMA.solution : type_of% @OMA.S_mo_413518.main := by
  intro H A _ _ _ _ _ _ _ j hj hK hH hn ht hm
  have : Nontrivial H := by
    rcases subsingleton_or_nontrivial H with h | h
    · let := h
      exact False.elim (hH inferInstance)
    · exact h
  obtain ⟨z, hz⟩ := exists_ne (0 : H)
  obtain ⟨a, ha⟩ := (hK _).2 (rankOne_compact z z)
  have : Nontrivial A := ⟨⟨a, 0, by
    intro h
    rw [h, map_zero] at ha
    exact InnerProductSpace.rankOne_ne_zero hz hz ha.symm⟩⟩
  exact ⟨noIdentity_prod (compact_noIdentity j hK hH z hz),
    nuclear_prod hn, traceless_prod ht, traceless_multipliers_prod hm,
    not_equiv_prod (compact_prime j hj hK)⟩
