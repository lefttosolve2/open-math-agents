import OMAStatements.S_mo_218180

private lemma run_eq_misses_snd {V : Type} [DecidableEq V] :
    ∀ (t : OMA.S_mo_218180.QueryTree V) (v : V),
      v ∉ t.misses.1 → t.run v = t.misses.2
  | .answer a, _, _ => rfl
  | .query q hit miss, v, hv => by
    simp only [OMA.S_mo_218180.QueryTree.misses, List.mem_cons, not_or] at hv
    simp only [OMA.S_mo_218180.QueryTree.run, OMA.S_mo_218180.QueryTree.misses]
    rw [if_neg (Ne.symm hv.1)]
    exact run_eq_misses_snd miss v hv.2

theorem OMA.solution : type_of% @OMA.S_mo_218180.main := by
  intro n
  refine ⟨?_, ?_⟩
  · intro v
    refine ⟨?_, ?_⟩
    · refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
      simp only [OMA.S_mo_218180.objective, smul_eq_mul]
      have hdecomp : a • x + b • y - OMA.S_mo_218180.vertex v =
          a • (x - OMA.S_mo_218180.vertex v) + b • (y - OMA.S_mo_218180.vertex v) := by
        ext i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc a * x i + b * y i - OMA.S_mo_218180.vertex v i
            = a * x i + b * y i - (a + b) * OMA.S_mo_218180.vertex v i := by rw [hab, one_mul]
          _ = a * (x i - OMA.S_mo_218180.vertex v i) + b * (y i - OMA.S_mo_218180.vertex v i) := by
              ring
      rw [hdecomp]
      calc ‖a • (x - OMA.S_mo_218180.vertex v) + b • (y - OMA.S_mo_218180.vertex v)‖
          ≤ ‖a • (x - OMA.S_mo_218180.vertex v)‖ + ‖b • (y - OMA.S_mo_218180.vertex v)‖ :=
            norm_add_le _ _
        _ = |a| * ‖x - OMA.S_mo_218180.vertex v‖ + |b| * ‖y - OMA.S_mo_218180.vertex v‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ = a * ‖x - OMA.S_mo_218180.vertex v‖ + b * ‖y - OMA.S_mo_218180.vertex v‖ := by
            rw [abs_of_nonneg ha, abs_of_nonneg hb]
    · intro w
      simp only [OMA.S_mo_218180.objective]
      split_ifs with h
      · subst h; simp
      · have hex : ∃ i : Fin n, w i ≠ v i := by
          by_contra hall
          push_neg at hall
          exact h (funext hall)
        obtain ⟨i, hi⟩ := hex
        apply le_antisymm
        · rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          intro j
          simp only [Pi.sub_apply, OMA.S_mo_218180.vertex, Real.norm_eq_abs]
          cases w j <;> cases v j <;> norm_num
        · calc (2 : ℝ) = ‖(OMA.S_mo_218180.vertex w - OMA.S_mo_218180.vertex v) i‖ := by
                simp only [Pi.sub_apply, OMA.S_mo_218180.vertex, Real.norm_eq_abs]
                cases hw : w i <;> cases hv : v i
                · exact absurd (hw.trans hv.symm) hi
                · norm_num
                · norm_num
                · exact absurd (hw.trans hv.symm) hi
            _ ≤ ‖OMA.S_mo_218180.vertex w - OMA.S_mo_218180.vertex v‖ := norm_le_pi_norm _ i
  · intro t ht
    have hsub : (Finset.univ : Finset (Fin n → Bool)) ⊆ insert t.misses.2 t.misses.1.toFinset := by
      intro v _
      by_cases hv : v ∈ t.misses.1
      · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr hv)
      · have hveq : v = t.misses.2 := (ht v).symm.trans (run_eq_misses_snd t v hv)
        exact Finset.mem_insert_self _ _ |> fun h => hveq ▸ h
    have hcard : 2 ^ n ≤ 1 + t.misses.1.length := by
      calc 2 ^ n = Fintype.card (Fin n → Bool) := by simp
        _ = (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_univ.symm
        _ ≤ (insert t.misses.2 t.misses.1.toFinset).card := Finset.card_le_card hsub
        _ ≤ t.misses.1.toFinset.card + 1 := Finset.card_insert_le _ _
        _ ≤ t.misses.1.length + 1 := Nat.add_le_add_right (List.toFinset_card_le _) 1
        _ = 1 + t.misses.1.length := Nat.add_comm _ _
    omega
