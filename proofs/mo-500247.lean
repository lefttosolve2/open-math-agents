import OMAStatements.S_mo_500247
import Mathlib

open OMA.S_mo_500247

theorem OMA.solution : type_of% @OMA.S_mo_500247.main := by
  intro G _ _ H R _ _ _ _
  letI : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  intro V hV
  -- any two sections give the same span (one inclusion)
  have L1 : ∀ r s : G ⧸ H → G, (∀ q, QuotientGroup.mk (r q) = q) →
      (∀ q, QuotientGroup.mk (s q) = q) → translatedProduct H V s ≤ translatedProduct H V r := by
    intro r s hr hs
    unfold translatedProduct
    rw [Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    have hmem : ∀ q, (r q)⁻¹ * s q ∈ H := fun q =>
      QuotientGroup.eq.1 ((hr q).trans (hs q).symm)
    let v' : G ⧸ H → V := fun q =>
      ⟨((r q)⁻¹ * s q) • (v q : R), hV ⟨_, hmem q⟩ _ (v q).2⟩
    apply Submodule.subset_span
    refine ⟨v', ?_⟩
    refine Finset.prod_congr rfl fun q _ => ?_
    show r q • ((r q)⁻¹ * s q) • (v q : R) = s q • (v q : R)
    rw [smul_smul, mul_inv_cancel_left]
  intro r s hr hs
  refine ⟨le_antisymm (L1 s r hs hr) (L1 r s hr hs), ?_, ?_⟩
  · intro a p hp
    unfold translatedProduct at hp
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, rfl⟩ := hx
      let t : G ⧸ H → G := fun q' => a * r (a⁻¹ • q')
      have ht : ∀ q', QuotientGroup.mk (t q') = q' := by
        intro q'
        show ((a * r (a⁻¹ • q') : G) : G ⧸ H) = q'
        rw [show ((a * r (a⁻¹ • q') : G) : G ⧸ H) = a • ((r (a⁻¹ • q') : G) : G ⧸ H) from rfl,
          hr, smul_inv_smul]
      apply L1 r t hr ht
      apply Submodule.subset_span
      refine ⟨fun q' => v (a⁻¹ • q'), ?_⟩
      simp only
      rw [Finset.smul_prod']
      refine (Fintype.prod_equiv (MulAction.toPerm a) _ _ fun q => ?_).symm
      simp only [MulAction.toPerm_apply, t, inv_smul_smul, mul_smul]
    | zero => rw [smul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ c hx
  · intro v hVv
    apply le_antisymm
    · unfold translatedProduct
      rw [Submodule.span_le]
      rintro _ ⟨w, rfl⟩
      have hc : ∀ q, ∃ c : ℂ, c • v = (w q : R) := fun q => by
        exact Submodule.mem_span_singleton.1 (hVv.le (w q).2)
      choose c hc using hc
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      refine ⟨∏ q, c q, ?_⟩
      simp_rw [← hc, smul_comm _ (c _) v, Algebra.smul_def, Finset.prod_mul_distrib, map_prod]
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      apply Submodule.subset_span
      have hv : v ∈ V := by rw [hVv]; exact Submodule.mem_span_singleton_self v
      exact ⟨fun _ => ⟨v, hv⟩, rfl⟩
