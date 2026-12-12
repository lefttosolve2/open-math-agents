import OMAStatements.S_mo_288744
open Set

theorem OMA.solution : type_of% @OMA.S_mo_288744.main := by
  intro H D X _ _ _ _ _ _ _ _ _ T i j L dL P U V core dense init lift uniq diff cont comm t ht
  have eq : (fun x => L t (V t x)) = (fun x => U t (L 0 x)) := by
    refine Continuous.ext_on dense ((L t).continuous.comp (V t).continuous)
      ((U t).continuous.comp (L 0).continuous) ?_
    intro x hx
    have hc : ContinuousOn (fun s => L s (V s x)) (Icc 0 T) := by
      intro s hs
      exact ((diff s hs).continuousAt.continuousWithinAt.clm_apply (cont x hx s hs))
    have hd : ∀ s ∈ Ioo 0 T, ∃ z, j z = L s (V s x) ∧
        HasDerivAt (fun r => L r (V r x)) (P s z) s := by
      intro s hs
      obtain ⟨y, a, b, hy, _, _, hb, he⟩ := comm x hx s hs
      refine ⟨b, hb, ?_⟩
      have h : HasDerivAt (fun r => L r (V r x)) (dL s (V s x) + L s y) s :=
        (diff s (Ioo_subset_Icc_self hs)).clm_apply hy
      rwa [he, sub_add_cancel] at h
    simpa only [init] using uniq _ hc hd t ht
  have law (x : D) : L t (V t x) = U t (L 0 x) := congrFun eq x
  refine ⟨law, ?_, ?_⟩
  · intro l x
    rw [law, lift t ht, ← map_smul, (U t).injective.eq_iff]
  · intro l
    have e : (fun x => L t x - l • i x) ∘ V t = U t ∘ (fun x => L 0 x - l • i x) := by
      funext x
      simp only [Function.comp_apply, law, lift t ht, map_sub, map_smul]
    constructor
    · intro h
      have h' := h.comp (V t).bijective
      rw [e] at h'
      exact (Function.Bijective.of_comp_iff' (U t).bijective _).mp h'
    · intro h
      have h' := (U t).bijective.comp h
      rw [← e] at h'
      exact (Function.Bijective.of_comp_iff _ (V t).bijective).mp h'
