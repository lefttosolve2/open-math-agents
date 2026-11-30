import OMAStatements.S_mo_371269

-- Credit: @faddat

open Polynomial IntermediateField Field in
theorem OMA.prim_aux (F : Type) [Field F] [Infinite F] {E : Type} [Field E] [Algebra F E]
    (α β : E) (hα : IsIntegral F α) (hβ : IsIntegral F β) (hsep : IsSeparable F β) :
    ∃ γ : E, F⟮α, β⟯ = F⟮γ⟯ := by
  let f := minpoly F α
  let g := minpoly F β
  let ιFE := algebraMap F E
  let ιEE' := algebraMap E (SplittingField (g.map ιFE))
  obtain ⟨c, hc⟩ := primitive_element_inf_aux_exists_c (ιEE'.comp ιFE) (ιEE' α) (ιEE' β) f g
  let γ := α + c • β
  suffices β_in_Fγ : β ∈ F⟮γ⟯ by
    use γ
    apply le_antisymm
    · rw [adjoin_le_iff]
      have α_in_Fγ : α ∈ F⟮γ⟯ := by
        rw [← add_sub_cancel_right α (c • β)]
        exact F⟮γ⟯.sub_mem (mem_adjoin_simple_self F γ) (F⟮γ⟯.toSubalgebra.smul_mem β_in_Fγ c)
      rintro x (rfl | rfl) <;> assumption
    · rw [adjoin_simple_le_iff]
      have α_in_Fαβ : α ∈ F⟮α, β⟯ := subset_adjoin F {α, β} (Set.mem_insert α {β})
      have β_in_Fαβ : β ∈ F⟮α, β⟯ := subset_adjoin F {α, β} (Set.mem_insert_of_mem α rfl)
      exact F⟮α, β⟯.add_mem α_in_Fαβ (F⟮α, β⟯.smul_mem β_in_Fαβ)
  classical
  let p := EuclideanDomain.gcd ((f.map (algebraMap F F⟮γ⟯)).comp
    (C (AdjoinSimple.gen F γ) - (C ↑c : F⟮γ⟯[X]) * X)) (g.map (algebraMap F F⟮γ⟯))
  let h := EuclideanDomain.gcd ((f.map ιFE).comp (C γ - C (ιFE c) * X)) (g.map ιFE)
  have map_g_ne_zero : g.map ιFE ≠ 0 := map_ne_zero (minpoly.ne_zero hβ)
  have h_ne_zero : h ≠ 0 :=
    mt EuclideanDomain.gcd_eq_zero_iff.mp (not_and.mpr fun _ => map_g_ne_zero)
  suffices p_linear : p.map (algebraMap F⟮γ⟯ E) = C h.leadingCoeff * (X - C β) by
    have finale : β = algebraMap F⟮γ⟯ E (-p.coeff 0 / p.coeff 1) := by
      simp [map_div₀, map_neg, ← coeff_map, ← coeff_map, p_linear,
        mul_sub, coeff_C, mul_div_cancel_left₀ β (mt leadingCoeff_eq_zero.mp h_ne_zero)]
    rw [finale]
    exact Subtype.mem (-p.coeff 0 / p.coeff 1)
  have h_sep : h.Separable := separable_gcd_right _ (.map hsep)
  have h_root : h.eval β = 0 := by
    apply eval_gcd_eq_zero
    · rw [eval_comp, eval_sub, eval_mul, eval_C, eval_C, eval_X, eval_map_algebraMap, ←
        Algebra.smul_def, add_sub_cancel_right, minpoly.aeval]
    · rw [eval_map_algebraMap, minpoly.aeval]
  have h_splits : Splits (h.map ιEE') := by
    rw [← Polynomial.gcd_map]
    exact (SplittingField.splits _).of_dvd (map_ne_zero map_g_ne_zero)
      (EuclideanDomain.gcd_dvd_right _ _)
  have h_roots : ∀ x ∈ (h.map ιEE').roots, x = ιEE' β := by
    intro x hx
    rw [mem_roots_map h_ne_zero] at hx
    specialize hc (ιEE' γ - ιEE' (ιFE c) * x) (by
      have f_root := root_left_of_root_gcd hx
      rw [eval₂_comp, eval₂_sub, eval₂_mul, eval₂_C, eval₂_C, eval₂_X, eval₂_map] at f_root
      exact (mem_roots_map (minpoly.ne_zero hα)).mpr f_root)
    specialize hc x (by
      rw [mem_roots_map (minpoly.ne_zero hβ), ← eval₂_map]
      exact root_right_of_root_gcd hx)
    by_contra a
    apply hc
    apply (div_eq_iff (sub_ne_zero.mpr a)).mpr
    simp only [γ, Algebra.smul_def, map_add, map_mul, RingHom.comp_apply]
    ring
  rw [← eq_X_sub_C_of_separable_of_root_eq h_sep h_root h_splits h_roots]
  trans EuclideanDomain.gcd (?_ : E[X]) (?_ : E[X])
  · dsimp only [γ]
    convert! (gcd_map (algebraMap F⟮γ⟯ E)).symm
  · simp only [map_comp, Polynomial.map_map, ← IsScalarTower.algebraMap_eq, Polynomial.map_sub,
      map_C, AdjoinSimple.algebraMap_gen, Polynomial.map_mul, map_X]
    congr

open IntermediateField in
theorem OMA.solution : type_of% @OMA.S_mo_371269.main := by
  intro M L K _ _ _ _ _ _ _ _ _ hsep ⟨a, ha⟩
  have : FiniteDimensional M K := FiniteDimensional.trans M L K
  rcases finite_or_infinite M with hfin | hinf
  · exact Field.exists_primitive_element_of_finite_bot M K
  let S : IntermediateField M K := separableClosure M K
  obtain ⟨c, hc⟩ := Field.exists_primitive_element M S
  let a' : K := algebraMap L K a
  let c' : K := (c : K)
  have hc'sep : IsSeparable M c' := mem_separableClosure_iff.mp c.2
  obtain ⟨γ, hγ⟩ := OMA.prim_aux M a' c' (Algebra.IsIntegral.isIntegral a')
    (Algebra.IsIntegral.isIntegral c') hc'sep
  refine ⟨γ, ?_⟩
  rw [← hγ]
  set E : IntermediateField M K := M⟮a', c'⟯ with hE
  have ha'E : a' ∈ E := subset_adjoin M {a', c'} (Set.mem_insert a' {c'})
  have hc'E : c' ∈ E := subset_adjoin M {a', c'} (Set.mem_insert_of_mem a' rfl)
  -- the image of `L` lies in `E`
  have hL : ∀ l : L, algebraMap L K l ∈ E := by
    intro l
    have h1 : (M⟮a⟯).map (IsScalarTower.toAlgHom M L K) ≤ E := by
      rw [adjoin_map, adjoin_le_iff]
      rintro _ ⟨x, rfl, rfl⟩
      exact ha'E
    apply h1
    rw [ha]
    exact (IntermediateField.mem_map _).mpr ⟨l, IntermediateField.mem_top, rfl⟩
  -- `S` lies in `E`
  have hS : S ≤ E := by
    have h1 : (M⟮c⟯).map S.val ≤ E := by
      rw [adjoin_map, adjoin_le_iff]
      rintro _ ⟨x, rfl, rfl⟩
      exact hc'E
    intro s hs
    apply h1
    rw [hc]
    exact (IntermediateField.mem_map _).mpr ⟨⟨s, hs⟩, IntermediateField.mem_top, rfl⟩
  let EL : IntermediateField L K := { E.toSubfield with algebraMap_mem' := hL }
  have hSEL : ∀ s : S, algebraMap S K s ∈ EL := fun s => hS s.2
  let _ : Algebra S EL := (RingHom.codRestrict (algebraMap S K) EL hSEL).toAlgebra
  have : IsScalarTower S EL K := IsScalarTower.of_algebraMap_eq (fun x => rfl)
  have : IsPurelyInseparable S K := separableClosure.isPurelyInseparable M K
  have : IsPurelyInseparable EL K := IsPurelyInseparable.tower_top S EL K
  have : Algebra.IsSeparable L K := hsep
  rw [eq_top_iff]
  intro x _
  obtain ⟨y, hy⟩ := IsPurelyInseparable.surjective_algebraMap_of_isSeparable EL K x
  rw [← hy]
  exact y.2
