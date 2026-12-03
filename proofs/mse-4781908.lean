import OMAStatements.S_mse_4781908

-- Credit: @Oceanswave
/-! Direct proof of `mse-4781908`: dominating set equivalence on the doubled graph. -/

theorem OMA.solution : type_of% @OMA.S_mse_4781908.main := by
  intro V _ G k
  constructor
  · rintro ⟨S, hS, hcard⟩
    have hdom : ∀ c : Bool, OMA.S_mse_4781908.dominates (OMA.S_mse_4781908.doubled G) (S.image (·, c)) := fun c ⟨v, b⟩ => by
      rcases hS v with ⟨u, hu, rfl | hadj⟩
      · refine ⟨(u, c), Finset.mem_image.mpr ⟨u, hu, rfl⟩, ?_⟩
        by_cases hcb : c = b
        · exact Or.inl (congrArg (u, ·) hcb)
        · exact Or.inr (Or.inr ⟨rfl, hcb⟩)
      · exact ⟨(u, c), Finset.mem_image.mpr ⟨u, hu, rfl⟩, Or.inr (Or.inl hadj)⟩
    refine ⟨S.image (·, true), S.image (·, false), hdom true, hdom false, ?_⟩
    have hdisj : Disjoint (S.image (·, true)) (S.image (·, false)) := Finset.disjoint_left.mpr fun p hp1 hp2 => by
      rcases Finset.mem_image.mp hp1 with ⟨u, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨w, _, h⟩
      exact Bool.noConfusion (congrArg Prod.snd h)
    rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty,
      Finset.card_image_of_injective S (fun _ _ h => congrArg Prod.fst h),
      Finset.card_image_of_injective S (fun _ _ h => congrArg Prod.fst h)]
    omega
  · rintro ⟨A, B, hA, hB, hcard⟩
    have hproj : ∀ C : Finset (V × Bool), OMA.S_mse_4781908.dominates (OMA.S_mse_4781908.doubled G) C →
        OMA.S_mse_4781908.dominates G (C.image Prod.fst) := fun C hC v => by
      rcases hC (v, true) with ⟨⟨u, b⟩, hu, hEq | hadj | ⟨huv, _⟩⟩
      · exact ⟨u, Finset.mem_image.mpr ⟨(u, b), hu, rfl⟩, Or.inl (congrArg Prod.fst hEq)⟩
      · exact ⟨u, Finset.mem_image.mpr ⟨(u, b), hu, rfl⟩, Or.inr hadj⟩
      · exact ⟨u, Finset.mem_image.mpr ⟨(u, b), hu, rfl⟩, Or.inl huv⟩
    rcases le_or_gt A.card k with hAk | hAk
    · exact ⟨A.image Prod.fst, hproj A hA, Finset.card_image_le.trans hAk⟩
    · exact ⟨B.image Prod.fst, hproj B hB, Finset.card_image_le.trans (by omega)⟩
