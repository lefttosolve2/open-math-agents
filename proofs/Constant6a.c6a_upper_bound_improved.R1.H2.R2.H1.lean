import OMAReductions.R_Constant6a_c6a_upper_bound_improved_R1_H2_R2


namespace FranklTable

/-- In a finite join-semilattice the principal ideals needed for separation
are exactly those whose generator has a least strict upper bound. -/
theorem separates_iff {α : Type*} [Finite α] [SemilatticeSup α] (P : α → Prop) :
    (∀ x y : α, x ≠ y → ∃ z, P z ∧ (x ≤ z ↔ ¬ y ≤ z)) ↔
    ∀ z : α, (∃ u, z < u ∧ ∀ v, z < v → u ≤ v) → P z := by
  constructor
  · intro h z ⟨u,hzu,hu⟩
    obtain ⟨w,hw,hs⟩ := h z u hzu.ne
    have hzw : z ≤ w := by
      by_contra hn
      exact hn (hs.mpr (fun huw => hn (hzu.le.trans huw)))
    have hnot := hs.mp hzw
    have he : z = w := eq_of_le_of_not_lt hzw (fun hlt => hnot (hu w hlt))
    simpa [he] using hw
  · intro h x y hxy
    have orient (a b : α) (hn : ¬ b ≤ a) : ∃ z, P z ∧ a ≤ z ∧ ¬ b ≤ z := by
      obtain ⟨z,haz,hz⟩ := Finite.exists_le_maximal (p := fun t => ¬ b ≤ t) hn
      have hlt : z < z ⊔ b := lt_of_le_of_ne le_sup_left (fun he => hz.1 (he ▸ le_sup_right))
      refine ⟨z,h z ⟨z ⊔ b,hlt,?_⟩,haz,hz.1⟩
      intro v hv
      apply sup_le hv.le
      by_contra hn'
      exact hv.not_ge (hz.2 hn' hv.le)
    by_cases hy : y ≤ x
    · obtain ⟨z,hz,hyz,hxz⟩ := orient y x (fun hx => hxy (le_antisymm hx hy))
      exact ⟨z,hz,⟨fun hx => False.elim (hxz hx),fun hn => False.elim (hn hyz)⟩⟩
    · obtain ⟨z,hz,hxz,hyz⟩ := orient x y hy
      exact ⟨z,hz,⟨fun _ => hyz,fun _ => hxz⟩⟩

end FranklTable

open FranklTable

theorem OMA.solution : OMA.R_Constant6a_c6a_upper_bound_improved_R1_H2_R2.H1 := by
  intro n j hc ha hi ht
  letI : Max (Fin n) := ⟨j⟩
  let S : SemilatticeSup (Fin n) := SemilatticeSup.mk' hc ha hi
  letI : PartialOrder (Fin n) := S.toPartialOrder
  letI : LE (Fin n) := S.toLE
  letI : LT (Fin n) := S.toLT
  let P := fun z => n < 2*(Finset.univ.filter (fun t => j t z = z)).card
  apply (@separates_iff (Fin n) inferInstance S P).mpr
  intro z ⟨u,hzu,hu⟩
  apply ht z
  refine ⟨u,ne_of_lt hzu,show z ≤ u from le_of_lt hzu,?_⟩
  intro v hne hzv
  exact hu v (lt_of_le_of_ne hzv hne)
