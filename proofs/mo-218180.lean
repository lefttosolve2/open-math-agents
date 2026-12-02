import OMAStatements.S_mo_218180

namespace OMA.X_mo_218180

open Set OMA.S_mo_218180

private theorem leaf {V : Type} [DecidableEq V] (t : QueryTree V) (v : V)
    (h : v ∉ t.misses.1) : t.run v = t.misses.2 := by
  induction t with
  | answer a => rfl
  | query a hit miss _ hm =>
    have ha : a ≠ v := by
      rintro rfl
      exact h (by simp [QueryTree.misses])
    simp only [QueryTree.run, if_neg ha, QueryTree.misses]
    exact hm (fun hv ↦ h (List.mem_cons_of_mem a hv))

theorem result : type_of% @OMA.S_mo_218180.main := by
  intro n
  constructor
  · intro v
    constructor
    · let g := (AffineMap.id ℝ (Fin n → ℝ)) - AffineMap.const ℝ _ (vertex v)
      have hn : ConvexOn ℝ (Set.univ : Set (Fin n → ℝ)) norm := convexOn_norm convex_univ
      change ConvexOn ℝ Set.univ (fun x ↦ ‖x - vertex v‖)
      simpa [g, Function.comp_def] using hn.comp_affineMap g
    intro w
    split_ifs with hw
    · subst w
      simp [objective]
    · have hmax : ‖vertex w - vertex v‖ ≤ 2 := by
        apply (pi_norm_le_iff_of_nonneg (by norm_num)).2
        intro i
        cases hw' : w i <;> cases hv : v i <;> norm_num [vertex, hw', hv, Real.norm_eq_abs]
      obtain ⟨i, hi⟩ : ∃ i, w i ≠ v i := by
        by_contra! hn
        exact hw (funext hn)
      have he : ‖(vertex w - vertex v) i‖ = 2 := by
        cases hw' : w i <;> cases hv : v i <;> simp_all [vertex, Real.norm_eq_abs] <;> norm_num
      have hl := norm_le_pi_norm (vertex w - vertex v) i
      rw [he] at hl
      exact le_antisymm hmax hl
  · intro t ht
    classical
    let s := (t.misses.2 :: t.misses.1).toFinset
    have hs : s = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro v
      by_cases hv : v ∈ t.misses.1
      · exact List.mem_toFinset.2 (List.mem_cons_of_mem _ hv)
      · exact List.mem_toFinset.2 (List.mem_cons.2 (Or.inl ((ht v).symm.trans (leaf t v hv))))
    have hh := List.toFinset_card_le (t.misses.2 :: t.misses.1)
    change s.card ≤ _ at hh
    rw [hs] at hh
    simp at hh
    omega

end OMA.X_mo_218180

theorem OMA.solution : type_of% @OMA.S_mo_218180.main := OMA.X_mo_218180.result
