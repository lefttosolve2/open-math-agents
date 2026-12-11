import OMAReductions.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R3

namespace SSWTwoColors

open Finset

private theorem reflTransGen_eq_or_transGen {α : Type*} {r : α → α → Prop} {x y : α}
    (h : Relation.ReflTransGen r x y) : x = y ∨ Relation.TransGen r x y := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hstep ih =>
    rcases ih with rfl | ht
    · exact Or.inr (Relation.TransGen.single hstep)
    · exact Or.inr (ht.tail hstep)

-- Every finite subset with a preorder admits an antichain absorbing the subset.
private theorem exists_preorder_kernel {V : Type*} [DecidableEq V]
    (B : V → V → Prop) (hB_refl : ∀ x, B x x) (hB_trans : ∀ x y z, B x y → B y z → B x z) :
    ∀ (W : Finset V), ∃ T ⊆ W,
      (∀ a ∈ T, ∀ b ∈ T, a ≠ b → ¬ B a b) ∧ (∀ w ∈ W, ∃ t ∈ T, B w t) := by
  classical
  intro W
  induction hcard : W.card using Nat.strong_induction_on generalizing W with
  | h n ih =>
    rcases W.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, Subset.rfl, by simp, by simp⟩
    · obtain ⟨m, hmW, hm_min⟩ :=
        Finset.exists_min_image W (fun x => (W.filter (fun z => B x z)).card) hne
      have hm_max : ∀ z ∈ W, B m z → B z m := by
        intro z hz hmz
        have hsub : W.filter (fun w => B z w) ⊆ W.filter (fun w => B m w) := by
          intro w hw
          simp only [mem_filter] at hw ⊢
          exact ⟨hw.1, hB_trans m z w hmz hw.2⟩
        have hle := hm_min z hz
        have heq : W.filter (fun w => B z w) = W.filter (fun w => B m w) :=
          Finset.eq_of_subset_of_card_le hsub hle
        have hmem : m ∈ W.filter (fun w => B m w) := mem_filter.mpr ⟨hmW, hB_refl m⟩
        rw [← heq] at hmem
        exact (mem_filter.mp hmem).2
      let W' := W.filter (fun z => ¬ B z m)
      have hW'_sub : W' ⊆ W := filter_subset _ _
      have hm_notin : m ∉ W' := by
        simp only [W', mem_filter, not_and, not_not]
        intro _
        exact hB_refl m
      have hlt : W'.card < n := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_of_subset hW'_sub |>.mpr ⟨m, hmW, hm_notin⟩)
      obtain ⟨T', hT'_sub, hT'_anti, hT'_abs⟩ := ih W'.card hlt W' rfl
      refine ⟨insert m T', ?_, ?_, ?_⟩
      · exact insert_subset_iff.mpr ⟨hmW, hT'_sub.trans hW'_sub⟩
      · intro a ha b hb hab
        simp only [mem_insert] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact (hab rfl).elim
        · intro hmb
          have hb' := mem_filter.mp (hT'_sub hb)
          exact hb'.2 (hm_max b hb'.1 hmb)
        · exact (mem_filter.mp (hT'_sub ha)).2
        · exact hT'_anti a ha b hb hab
      · intro w hw
        by_cases hwm : B w m
        · exact ⟨m, mem_insert_self m T', hwm⟩
        · obtain ⟨t, ht, hwt⟩ := hT'_abs w (mem_filter.mpr ⟨hw, hwm⟩)
          exact ⟨t, mem_insert_of_mem ht, hwt⟩

-- Sands-Sauer-Woodrow theorem for two preorders on a finite set via a monotone potential.
private theorem two_preorder_kernel {V : Type*} [Fintype V] [DecidableEq V]
    (R B : V → V → Prop)
    (hR_refl : ∀ x, R x x) (hR_trans : ∀ x y z, R x y → R y z → R x z)
    (hB_refl : ∀ x, B x x) (hB_trans : ∀ x y z, B x y → B y z → B x z) :
    ∃ T : Finset V,
      (∀ a ∈ T, ∀ b ∈ T, a ≠ b → ¬ R a b ∧ ¬ B a b) ∧
      (∀ v : V, ∃ t ∈ T, R v t ∨ B v t) := by
  classical
  let Good (T : Finset V) : Prop :=
    (∀ a ∈ T, ∀ b ∈ T, a ≠ b → ¬ B a b) ∧ (∀ v : V, ∃ t ∈ T, R v t ∨ B v t)
  let dB (T : Finset V) : Finset V := Finset.univ.filter (fun y => ∃ t ∈ T, B y t)
  let dR (T : Finset V) : Finset V := Finset.univ.filter (fun y => ∃ t ∈ T, R y t)
  let pot (T : Finset V) : ℕ := (dB T).card + (Fintype.card V - (dR T).card)
  let F : Finset (Finset V) := (Finset.univ : Finset V).powerset.filter Good
  have hF_ne : F.Nonempty := by
    obtain ⟨T0, _, hT0_anti, hT0_abs⟩ := exists_preorder_kernel B hB_refl hB_trans Finset.univ
    refine ⟨T0, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hT0_anti, ?_⟩⟩
    intro v
    obtain ⟨t, ht, hvt⟩ := hT0_abs v (mem_univ v)
    exact ⟨t, ht, Or.inr hvt⟩
  obtain ⟨T, hTF, hT_min⟩ := Finset.exists_min_image F pot hF_ne
  obtain ⟨hT_antiB, hT_abs⟩ := (mem_filter.mp hTF).2
  refine ⟨T, ?_, hT_abs⟩
  intro u hu v hv huv
  refine ⟨?_, hT_antiB u hu v hv huv⟩
  intro hRuv
  let T' := T.erase u
  let U : Finset V := Finset.univ.filter (fun x => ∀ t ∈ T', ¬ R x t ∧ ¬ B x t)
  have hvT' : v ∈ T' := mem_erase.mpr ⟨huv.symm, hv⟩
  have hU_B : ∀ x ∈ U, B x u := by
    intro x hx
    have hx' := (mem_filter.mp hx).2
    obtain ⟨t, ht, hxt⟩ := hT_abs x
    by_cases htu : t = u
    · subst htu
      rcases hxt with hRxu | hBxu
      · exact False.elim ((hx' v hvT').1 (hR_trans x t v hRxu hRuv))
      · exact hBxu
    · have ht' : t ∈ T' := mem_erase.mpr ⟨htu, ht⟩
      rcases hxt with hRxt | hBxt
      · exact False.elim ((hx' t ht').1 hRxt)
      · exact False.elim ((hx' t ht').2 hBxt)
  have hU_notR : ∀ x ∈ U, ¬ R x u := by
    intro x hx hRxu
    exact ((mem_filter.mp hx).2 v hvT').1 (hR_trans x u v hRxu hRuv)
  obtain ⟨M, hMU, hM_antiB, hM_abs⟩ := exists_preorder_kernel B hB_refl hB_trans U
  let T1 := T' ∪ M
  have hT1_good : Good T1 := by
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [T1, mem_union] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact hT_antiB a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) hab
      · intro hBab
        have hBbu : B b u := hU_B b (hMU hb)
        have ha' := mem_erase.mp ha
        exact hT_antiB a ha'.2 u hu ha'.1 (hB_trans a b u hBab hBbu)
      · exact ((mem_filter.mp (hMU ha)).2 b hb).2
      · exact hM_antiB a ha b hb hab
    · intro x
      by_cases hxU : x ∈ U
      · obtain ⟨m, hm, hBxm⟩ := hM_abs x hxU
        exact ⟨m, mem_union_right T' hm, Or.inr hBxm⟩
      · simp only [U, mem_filter, mem_univ, true_and, not_forall, not_and_or, not_not] at hxU
        obtain ⟨t, ht, hxt⟩ := hxU
        exact ⟨t, mem_union_left M ht, hxt⟩
  have hT1F : T1 ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hT1_good⟩
  have hdB_sub : dB T1 ⊆ dB T := by
    intro y hy
    simp only [dB, mem_filter, mem_univ, true_and] at hy ⊢
    obtain ⟨t, ht, hByt⟩ := hy
    rcases mem_union.mp ht with ht | ht
    · exact ⟨t, mem_of_mem_erase ht, hByt⟩
    · exact ⟨u, hu, hB_trans y t u hByt (hU_B t (hMU ht))⟩
  have hdR_sub : dR T ⊆ dR T1 := by
    intro y hy
    simp only [dR, mem_filter, mem_univ, true_and] at hy ⊢
    obtain ⟨t, ht, hRyt⟩ := hy
    by_cases htu : t = u
    · subst htu
      exact ⟨v, mem_union_left M hvT', hR_trans y t v hRyt hRuv⟩
    · exact ⟨t, mem_union_left M (mem_erase.mpr ⟨htu, ht⟩), hRyt⟩
  have hle_B : (dB T1).card ≤ (dB T).card := Finset.card_le_card hdB_sub
  have hle_R : (dR T).card ≤ (dR T1).card := Finset.card_le_card hdR_sub
  have hcap_T1 : (dR T1).card ≤ Fintype.card V := by
    simpa [Finset.card_univ] using Finset.card_filter_le (s := (Finset.univ : Finset V)) _
  have hpot_ge : pot T ≤ pot T1 := hT_min T1 hT1F
  rcases M.eq_empty_or_nonempty with hM_emp | ⟨x, hxM⟩
  · have hu_in : u ∈ dB T := mem_filter.mpr ⟨mem_univ u, u, hu, hB_refl u⟩
    have hu_notin : u ∉ dB T1 := by
      simp only [dB, T1, hM_emp, union_empty, mem_filter, mem_univ, true_and, not_exists, not_and]
      intro t ht hBut
      have ht' := mem_erase.mp ht
      exact hT_antiB u hu t ht'.2 ht'.1.symm hBut
    have hlt_B : (dB T1).card < (dB T).card :=
      Finset.card_lt_card (Finset.ssubset_iff_of_subset hdB_sub |>.mpr ⟨u, hu_in, hu_notin⟩)
    dsimp only [pot] at hpot_ge
    omega
  · have hx_in : x ∈ dR T1 :=
      mem_filter.mpr ⟨mem_univ x, x, mem_union_right T' hxM, hR_refl x⟩
    have hx_notin : x ∉ dR T := by
      simp only [dR, mem_filter, mem_univ, true_and, not_exists, not_and]
      intro t ht hRxt
      by_cases htu : t = u
      · subst htu
        exact hU_notR x (hMU hxM) hRxt
      · exact ((mem_filter.mp (hMU hxM)).2 t (mem_erase.mpr ⟨htu, ht⟩)).1 hRxt
    have hlt_R : (dR T).card < (dR T1).card :=
      Finset.card_lt_card (Finset.ssubset_iff_of_subset hdR_sub |>.mpr ⟨x, hx_in, hx_notin⟩)
    dsimp only [pot] at hpot_ge
    omega

end SSWTwoColors

theorem OMA.solution :
    OMA.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R3.H1 := by
  classical
  intro k hk
  refine ⟨1, fun V _ G col => ?_⟩
  interval_cases k
  · refine ⟨fun _ => ∅, fun _ u hu => False.elim hu, fun v => Fin.elim0 (col v v)⟩
  · let c0 : Fin 1 := ⟨0, by decide⟩
    let R : V → V → Prop := Relation.ReflTransGen (fun x y => G.Adj x y ∧ col x y = c0)
    obtain ⟨T, _, hT_anti, hT_abs⟩ := SSWTwoColors.exists_preorder_kernel R
      (fun _ => Relation.ReflTransGen.refl) (fun _ _ _ => Relation.ReflTransGen.trans) Finset.univ
    refine ⟨fun _ => (T : Set V), ?_, ?_⟩
    · intro _ u hu v hv huv hadj
      have hc : col u v = c0 := Subsingleton.elim _ _
      exact hT_anti u hu v hv huv (Relation.ReflTransGen.single ⟨hadj, hc⟩)
    · intro v
      obtain ⟨t, ht, hvt⟩ := hT_abs v (Finset.mem_univ v)
      rcases SSWTwoColors.reflTransGen_eq_or_transGen hvt with rfl | htr
      · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨0, by decide⟩, ht⟩)
      · exact Or.inr ⟨t, Set.mem_iUnion.mpr ⟨⟨0, by decide⟩, ht⟩, c0, htr⟩
  · let c0 : Fin 2 := ⟨0, by decide⟩
    let c1 : Fin 2 := ⟨1, by decide⟩
    let R : V → V → Prop := Relation.ReflTransGen (fun x y => G.Adj x y ∧ col x y = c0)
    let B : V → V → Prop := Relation.ReflTransGen (fun x y => G.Adj x y ∧ col x y = c1)
    obtain ⟨T, hT_anti, hT_abs⟩ := SSWTwoColors.two_preorder_kernel R B
      (fun _ => Relation.ReflTransGen.refl) (fun _ _ _ => Relation.ReflTransGen.trans)
      (fun _ => Relation.ReflTransGen.refl) (fun _ _ _ => Relation.ReflTransGen.trans)
    refine ⟨fun _ => (T : Set V), ?_, ?_⟩
    · intro _ u hu v hv huv hadj
      have hcol : col u v = c0 ∨ col u v = c1 := by
        generalize col u v = c
        fin_cases c
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hcol with hc | hc
      · exact (hT_anti u hu v hv huv).1 (Relation.ReflTransGen.single ⟨hadj, hc⟩)
      · exact (hT_anti u hu v hv huv).2 (Relation.ReflTransGen.single ⟨hadj, hc⟩)
    · intro v
      obtain ⟨t, ht, hvt⟩ := hT_abs v
      rcases hvt with hRvt | hBvt
      · rcases SSWTwoColors.reflTransGen_eq_or_transGen hRvt with rfl | htr
        · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨0, by decide⟩, ht⟩)
        · exact Or.inr ⟨t, Set.mem_iUnion.mpr ⟨⟨0, by decide⟩, ht⟩, c0, htr⟩
      · rcases SSWTwoColors.reflTransGen_eq_or_transGen hBvt with rfl | htr
        · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨0, by decide⟩, ht⟩)
        · exact Or.inr ⟨t, Set.mem_iUnion.mpr ⟨⟨0, by decide⟩, ht⟩, c1, htr⟩
