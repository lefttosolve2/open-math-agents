import OMAStatements.S_mo_391406

-- Credit: @Oceanswave
/-! Direct proof of `mo-391406`: identifies `oddNegated t d = codimMatrix (-t) d`, proves
`codimMatrix a d * codimMatrix b d = codimMatrix (a + b) d` via `Finset.prod_add`, and
evaluates at `t + (-t) = 0`. -/

open OMA.S_mo_391406

theorem OMA.solution : type_of% @OMA.S_mo_391406.main := by
  intro R _ t d
  have hneg : oddNegated t d = codimMatrix (-t) d := by
    ext F1 F2; dsimp only [oddNegated, codimMatrix]; by_cases hsub : F1.1 ⊆ F2.1
    · rw [if_pos hsub, if_pos hsub]; by_cases hodd : Odd (F2.1.card - F1.1.card)
      · rw [if_pos hodd, hodd.neg_pow]
      · rw [if_neg hodd, (Nat.not_odd_iff_even.mp hodd).neg_pow]
    · rw [if_neg hsub, if_neg hsub]
  have hzero : codimMatrix (0 : R) d = 1 := by
    ext F1 F2; dsimp only [codimMatrix]; rw [Matrix.one_apply]; by_cases heq : F1 = F2
    · subst heq; rw [if_pos Finset.Subset.rfl, if_pos rfl, Nat.sub_self, pow_zero]
    · rw [if_neg heq]; by_cases hsub : F1.1 ⊆ F2.1
      · rw [if_pos hsub]
        have hlt : F1.1.card < F2.1.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => heq (Subtype.ext h)⟩)
        exact zero_pow (by omega)
      · rw [if_neg hsub]
  have hmul : ∀ a b : R, codimMatrix a d * codimMatrix b d = codimMatrix (a + b) d := by
    intro a b; ext F1 F2; rw [Matrix.mul_apply]; dsimp only [codimMatrix]; by_cases hsub : F1.1 ⊆ F2.1
    · rw [if_pos hsub, ← Finset.card_sdiff_of_subset hsub, ← Finset.prod_const,
        Finset.prod_add (fun _ => a) (fun _ => b) (F2.1 \ F1.1)]
      let T : Finset (Face d) := Finset.univ.filter fun F : Face d => F1.1 ⊆ F.1 ∧ F.1 ⊆ F2.1
      rw [← Finset.sum_subset (Finset.subset_univ T) (fun F _ hF => by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hF
        by_cases h1 : F1.1 ⊆ F.1
        · rw [if_pos h1, if_neg (hF h1), mul_zero]
        · rw [if_neg h1, zero_mul])]
      refine Finset.sum_nbij' (fun F => F.1 \ F1.1) (fun S => ⟨F1.1 ∪ S, F1.2.mono Finset.subset_union_left⟩)
        (fun F hF => Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.mem_filter.mp hF).2.2 Finset.Subset.rfl))
        (fun S hS => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left,
          Finset.union_subset hsub ((Finset.mem_powerset.mp hS).trans Finset.sdiff_subset)⟩)
        (fun F hF => Subtype.ext (Finset.union_sdiff_of_subset (Finset.mem_filter.mp hF).2.1))
        (fun S hS => Finset.union_sdiff_cancel_left (Finset.disjoint_left.mpr fun y hy1 hyS =>
          (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hS hyS)).2 hy1))
        (fun F hF => by
          rcases (Finset.mem_filter.mp hF).2 with ⟨h1, h2⟩
          have hd : (F2.1 \ F1.1) \ (F.1 \ F1.1) = F2.1 \ F.1 := by
            ext x; simp only [Finset.mem_sdiff]
            exact ⟨fun ⟨⟨hx2, hx1⟩, h⟩ => ⟨hx2, fun hx => h ⟨hx, hx1⟩⟩,
              fun ⟨hx2, hxf⟩ => ⟨⟨hx2, fun hx1 => hxf (h1 hx1)⟩, fun ⟨hx, _⟩ => hxf hx⟩⟩
          rw [if_pos h1, if_pos h2, Finset.prod_const, Finset.prod_const, hd,
            Finset.card_sdiff_of_subset h1, Finset.card_sdiff_of_subset h2])
    · rw [if_neg hsub]
      exact Finset.sum_eq_zero fun F _ => by
        by_cases h1 : F1.1 ⊆ F.1
        · rw [if_pos h1, if_neg (fun h2 => hsub (h1.trans h2)), mul_zero]
        · rw [if_neg h1, zero_mul]
  rw [hneg, hmul, hmul, add_neg_cancel, neg_add_cancel, hzero]; exact ⟨rfl, rfl⟩
