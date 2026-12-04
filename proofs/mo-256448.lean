import OMAStatements.S_mo_256448

namespace OMA.P_mo_256448

open OMA.S_mo_256448

theorem solution : type_of% @OMA.S_mo_256448.main := by
  intro A B _ _ _ h x y b
  have hmap_compl : ∀ (f : BoundedLatticeHom A B) (a : A), f (aᶜ) = (f a)ᶜ := by
    intro f a
    exact (compl_unique
      (by rw [← map_inf, inf_compl_eq_bot, map_bot])
      (by rw [← map_sup, sup_compl_eq_top, map_top])).symm
  constructor
  · rintro ⟨g, hgx, hdiff⟩
    have hg_sdiff : g (x \ y) = ⊥ := by
      rw [sdiff_eq, map_inf, hmap_compl]
      exact disjoint_iff.mp (disjoint_compl_right.mono_left hgx)
    refine ⟨?_, ?_⟩
    · intro htop
      rw [htop, map_top] at hg_sdiff
      exact top_ne_bot hg_sdiff
    · have h1 := hdiff (x \ y)
      rw [hg_sdiff, symmDiff_bot] at h1
      exact h1
  · rintro ⟨hne_top, hle_b⟩
    let P : Set (Order.Ideal A) := {I | x \ y ∈ I ∧ ⊤ ∉ I}
    have hP_chain : ∀ c ⊆ P, IsChain (· ≤ ·) c → ∀ _ ∈ c, ∃ ub ∈ P, ∀ I ∈ c, I ≤ ub := by
      intro c hcP hchain I0 hI0c
      let U : Set A := ⋃ I ∈ c, (I : Set A)
      have hU_nonempty : U.Nonempty := ⟨x \ y, Set.mem_biUnion hI0c (hcP hI0c).1⟩
      have hU_lower : IsLowerSet U := by
        intro a₁ a₂ hle ha₁
        obtain ⟨I, hIc, ha₁I⟩ := Set.mem_iUnion₂.mp ha₁
        exact Set.mem_biUnion hIc (I.lower hle ha₁I)
      have hU_dir : DirectedOn (· ≤ ·) U := by
        intro a₁ ha₁ a₂ ha₂
        obtain ⟨I₁, hI₁c, ha₁I₁⟩ := Set.mem_iUnion₂.mp ha₁
        obtain ⟨I₂, hI₂c, ha₂I₂⟩ := Set.mem_iUnion₂.mp ha₂
        rcases hchain.total hI₁c hI₂c with hle | hle
        · obtain ⟨a₃, ha₃I₂, h1, h2⟩ := I₂.directed a₁ (hle ha₁I₁) a₂ ha₂I₂
          exact ⟨a₃, Set.mem_biUnion hI₂c ha₃I₂, h1, h2⟩
        · obtain ⟨a₃, ha₃I₁, h1, h2⟩ := I₁.directed a₁ ha₁I₁ a₂ (hle ha₂I₂)
          exact ⟨a₃, Set.mem_biUnion hI₁c ha₃I₁, h1, h2⟩
      let ub : Order.Ideal A := ⟨⟨U, hU_lower⟩, hU_nonempty, hU_dir⟩
      refine ⟨ub, ⟨Set.mem_biUnion hI0c (hcP hI0c).1, ?_⟩, fun I hIc a ha => Set.mem_biUnion hIc ha⟩
      intro htop
      obtain ⟨I, hIc, htopI⟩ := Set.mem_iUnion₂.mp htop
      exact (hcP hIc).2 htopI
    have hP_mem : Order.Ideal.principal (x \ y) ∈ P :=
      ⟨Order.Ideal.mem_principal.mpr le_rfl, fun htop =>
        hne_top (top_le_iff.mp (Order.Ideal.mem_principal.mp htop))⟩
    obtain ⟨M, _, hM_mem, hM_max⟩ := zorn_le_nonempty₀ P hP_chain _ hP_mem
    have hM_prime : ∀ a : A, a ∈ M ∨ aᶜ ∈ M := by
      intro a
      by_contra hneither
      push Not at hneither
      let S : Set A := {z | ∃ m ∈ M, z ≤ m ⊔ a}
      have hS_lower : IsLowerSet S := fun u v hvu ⟨m, hm, hum⟩ => ⟨m, hm, hvu.trans hum⟩
      have hS_ne : S.Nonempty := ⟨a, x \ y, hM_mem.1, le_sup_right⟩
      have hS_dir : DirectedOn (· ≤ ·) S := fun u ⟨m₁, hm₁, hu⟩ v ⟨m₂, hm₂, hv⟩ =>
        ⟨(m₁ ⊔ m₂) ⊔ a, ⟨m₁ ⊔ m₂, Order.Ideal.sup_mem hm₁ hm₂, le_rfl⟩,
          hu.trans (sup_le_sup_right le_sup_left a),
          hv.trans (sup_le_sup_right le_sup_right a)⟩
      let M' : Order.Ideal A := ⟨⟨S, hS_lower⟩, hS_ne, hS_dir⟩
      have hle : M ≤ M' := fun m hm => ⟨m, hm, le_sup_left⟩
      have hnot_top : ⊤ ∉ M' := by
        rintro ⟨m, hm, htop⟩
        have hac_le : aᶜ ≤ m := by
          have h1 : aᶜ ⊓ ⊤ ≤ aᶜ ⊓ (m ⊔ a) := inf_le_inf_left (aᶜ) htop
          rw [inf_top_eq, inf_sup_left, compl_inf_self, sup_bot_eq] at h1
          exact h1.trans inf_le_right
        exact hneither.2 (M.lower hac_le hm)
      have hM'P : M' ∈ P := ⟨hle hM_mem.1, hnot_top⟩
      have heq : M' ≤ M := hM_max hM'P hle
      exact hneither.1 (heq ⟨x \ y, hM_mem.1, le_sup_right⟩)
    have hM_inf : ∀ u v : A, u ⊓ v ∈ M ↔ u ∈ M ∨ v ∈ M := by
      intro u v
      constructor
      · intro huv
        by_contra hneither
        push Not at hneither
        have huc : uᶜ ∈ M := (hM_prime u).resolve_left hneither.1
        have hvc : vᶜ ∈ M := (hM_prime v).resolve_left hneither.2
        have hsup : (u ⊓ v) ⊔ (uᶜ ⊔ vᶜ) ∈ M :=
          Order.Ideal.sup_mem huv (Order.Ideal.sup_mem huc hvc)
        rw [← compl_inf, sup_compl_eq_top] at hsup
        exact hM_mem.2 hsup
      · rintro (hu | hv)
        · exact M.lower inf_le_left hu
        · exact M.lower inf_le_right hv
    classical
    let c : B := h (x \ y)
    let φ : A → B := fun z => if z ∉ M then c else ⊥
    have hφ_le : ∀ z : A, φ z ≤ c := fun z => by
      dsimp only [φ]
      by_cases hz : z ∉ M
      · rw [if_pos hz]
      · rw [if_neg hz]; exact bot_le
    have hφ_sup : ∀ u v : A, φ (u ⊔ v) = φ u ⊔ φ v := by
      intro u v
      have hnot : (u ⊔ v ∉ M) ↔ (u ∉ M ∨ v ∉ M) := by
        constructor
        · intro huv; by_contra hboth; push Not at hboth; exact huv (Order.Ideal.sup_mem hboth.1 hboth.2)
        · rintro (hu | hv) huv
          · exact hu (M.lower le_sup_left huv)
          · exact hv (M.lower le_sup_right huv)
      dsimp only [φ]
      by_cases hu : u ∉ M <;> by_cases hv : v ∉ M
      · rw [if_pos (hnot.mpr (Or.inl hu)), if_pos hu, if_pos hv, sup_idem]
      · rw [if_pos (hnot.mpr (Or.inl hu)), if_pos hu, if_neg hv, sup_bot_eq]
      · rw [if_pos (hnot.mpr (Or.inr hv)), if_neg hu, if_pos hv, bot_sup_eq]
      · rw [if_neg (fun h1 => (hnot.mp h1).elim hu hv), if_neg hu, if_neg hv, sup_bot_eq]
    have hφ_inf : ∀ u v : A, φ (u ⊓ v) = φ u ⊓ φ v := by
      intro u v
      have hnot : (u ⊓ v ∉ M) ↔ (u ∉ M ∧ v ∉ M) := by rw [hM_inf]; tauto
      dsimp only [φ]
      by_cases hu : u ∉ M <;> by_cases hv : v ∉ M
      · rw [if_pos (hnot.mpr ⟨hu, hv⟩), if_pos hu, if_pos hv, inf_idem]
      · rw [if_neg (fun h1 => hv (hnot.mp h1).2), if_pos hu, if_neg hv, inf_bot_eq]
      · rw [if_neg (fun h1 => hu (hnot.mp h1).1), if_neg hu, if_pos hv, bot_inf_eq]
      · rw [if_neg (fun h1 => hu (hnot.mp h1).1), if_neg hu, if_neg hv, inf_bot_eq]
    let gFun : A → B := fun z => (h z ⊓ cᶜ) ⊔ φ z
    have hg_sup : ∀ u v : A, gFun (u ⊔ v) = gFun u ⊔ gFun v := by
      intro u v
      simp only [gFun, map_sup, inf_sup_right, hφ_sup]
      ac_rfl
    have hg_inf : ∀ u v : A, gFun (u ⊓ v) = gFun u ⊓ gFun v := by
      intro u v
      simp only [gFun, map_inf, hφ_inf]
      have hd1 : (h u ⊓ cᶜ) ⊓ φ v = ⊥ :=
        le_bot_iff.mp ((inf_le_inf_left _ (hφ_le v)).trans (by rw [inf_assoc, compl_inf_self, inf_bot_eq]))
      have hd2 : φ u ⊓ (h v ⊓ cᶜ) = ⊥ :=
        le_bot_iff.mp ((inf_le_inf_right _ (hφ_le u)).trans
          (by rw [inf_comm c (h v ⊓ cᶜ), inf_assoc, compl_inf_self, inf_bot_eq]))
      have hd3 : (h u ⊓ cᶜ) ⊓ (h v ⊓ cᶜ) = (h u ⊓ h v) ⊓ cᶜ := by
        rw [inf_assoc (h u), inf_comm cᶜ (h v ⊓ cᶜ), inf_assoc (h v), inf_idem, ← inf_assoc]
      calc (h u ⊓ h v) ⊓ cᶜ ⊔ φ u ⊓ φ v
          = ((h u ⊓ cᶜ) ⊓ (h v ⊓ cᶜ) ⊔ φ u ⊓ (h v ⊓ cᶜ)) ⊔ ((h u ⊓ cᶜ) ⊓ φ v ⊔ φ u ⊓ φ v) := by
            rw [hd1, hd2, hd3, sup_bot_eq, bot_sup_eq]
        _ = ((h u ⊓ cᶜ) ⊔ φ u) ⊓ (h v ⊓ cᶜ) ⊔ ((h u ⊓ cᶜ) ⊔ φ u) ⊓ φ v := by
            rw [← inf_sup_right, ← inf_sup_right]
        _ = ((h u ⊓ cᶜ) ⊔ φ u) ⊓ ((h v ⊓ cᶜ) ⊔ φ v) := (inf_sup_left _ _ _).symm
    have hg_top : gFun ⊤ = ⊤ := by
      have hφ_top : φ ⊤ = c := if_pos hM_mem.2
      simp only [gFun, map_top, top_inf_eq, hφ_top, compl_sup_eq_top]
    have hg_bot : gFun ⊥ = ⊥ := by
      have hbotM : (⊥ : A) ∈ M := M.lower bot_le hM_mem.1
      have hφ_bot : φ ⊥ = ⊥ := if_neg (not_not.mpr hbotM)
      simp only [gFun, map_bot, bot_inf_eq, hφ_bot, bot_sup_eq]
    let g : BoundedLatticeHom A B :=
      { toFun := gFun
        map_sup' := hg_sup
        map_inf' := hg_inf
        map_top' := hg_top
        map_bot' := hg_bot }
    refine ⟨g, ?_, ?_⟩
    · have hg_xy : g (x \ y) = ⊥ := by
        change (h (x \ y) ⊓ cᶜ) ⊔ φ (x \ y) = ⊥
        have hφ_xy : φ (x \ y) = ⊥ := if_neg (not_not.mpr hM_mem.1)
        simp only [c, inf_compl_self, hφ_xy, bot_sup_eq]
      rw [sdiff_eq, map_inf, hmap_compl] at hg_xy
      have hdecomp : g x = (g x ⊓ g y) ⊔ (g x ⊓ (g y)ᶜ) := by
        rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq]
      rw [hg_xy, sup_bot_eq] at hdecomp
      exact hdecomp ▸ inf_le_right
    · intro z
      have h1 : h z \ g z ≤ c := by
        rw [sdiff_le_iff]
        calc h z = (h z ⊓ cᶜ) ⊔ (h z ⊓ c) := by rw [← inf_sup_left, compl_sup_eq_top, inf_top_eq]
          _ ≤ g z ⊔ c := sup_le (le_sup_of_le_left le_sup_left) (le_sup_of_le_right inf_le_right)
      have h2 : g z \ h z ≤ c := by
        rw [sdiff_le_iff]
        change (h z ⊓ cᶜ) ⊔ φ z ≤ h z ⊔ c
        exact sup_le (le_sup_of_le_left inf_le_left) (le_sup_of_le_right (hφ_le z))
      exact (sup_le h1 h2).trans hle_b

end OMA.P_mo_256448

theorem OMA.solution : type_of% @OMA.S_mo_256448.main :=
  OMA.P_mo_256448.solution
