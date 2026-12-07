import OMAReductions.R_Erdos644_erdos_644_parts_ii_R2

-- Step Erdos644.erdos_644.parts.ii.R2.H1: hypothesis H1 of reduction Erdos644.erdos_644.parts.ii.R2
-- Credit: @Matrikzin

namespace OMA.P_Erdos644_R2_H1

open Filter Asymptotics

private lemma three_subfamily_transversal {k : ℕ} (hk : 1 ≤ k)
    (E : Finset (Finset (Fin (3 * k - 1))))
    (hu : ∀ e ∈ E, e.card = k) (hcard : E.card ≤ 3) :
    (E : Set (Finset (Fin (3 * k - 1)))).HasFiniteTransversal 2 := by
  classical
  have hne : ∀ e ∈ E, e.Nonempty := fun e he =>
    Finset.card_pos.mp (by rw [hu e he]; omega)
  by_cases hE2 : E.card ≤ 2
  · rcases (by omega : E.card = 0 ∨ E.card = 1 ∨ E.card = 2) with h0 | h1 | h2
    · rw [Finset.card_eq_zero.mp h0]
      exact ⟨∅, by simp, by simp⟩
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      obtain ⟨x, hxa⟩ := hne a (by simp)
      refine ⟨{x}, by simp, ?_⟩
      intro e he
      simp only [Finset.mem_coe, Finset.mem_singleton] at he
      subst he
      exact ⟨x, by simp, hxa⟩
    · obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.mp h2
      obtain ⟨x, hxa⟩ := hne a (by simp)
      obtain ⟨y, hyb⟩ := hne b (by simp)
      refine ⟨{x, y}, Finset.card_le_two, ?_⟩
      intro e he
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact ⟨x, by simp, hxa⟩
      · exact ⟨y, by simp, hyb⟩
  · have hE3 : E.card = 3 := by omega
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hE3
    have ha : a ∈ ({a, b, c} : Finset _) := by simp
    have hb : b ∈ ({a, b, c} : Finset _) := by simp
    have hc : c ∈ ({a, b, c} : Finset _) := by simp
    have hnot : ¬ (Disjoint a b ∧ Disjoint a c ∧ Disjoint b c) := by
      rintro ⟨hdab, hdac, hdbc⟩
      have hdisj1 : Disjoint a (b ∪ c) := Finset.disjoint_union_right.mpr ⟨hdab, hdac⟩
      have hcard_u : (a ∪ (b ∪ c)).card = 3 * k := by
        rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdbc,
          hu a ha, hu b hb, hu c hc]
        omega
      have hle : (a ∪ (b ∪ c)).card ≤ 3 * k - 1 := by
        simpa using (a ∪ (b ∪ c)).card_le_univ
      omega
    have hpair : (∃ x, x ∈ a ∧ x ∈ b) ∨ (∃ x, x ∈ a ∧ x ∈ c) ∨ (∃ x, x ∈ b ∧ x ∈ c) := by
      by_contra h
      push Not at h
      exact hnot ⟨Finset.disjoint_left.mpr h.1, Finset.disjoint_left.mpr h.2.1,
        Finset.disjoint_left.mpr h.2.2⟩
    rcases hpair with ⟨x, hxa, hxb⟩ | ⟨x, hxa, hxc⟩ | ⟨x, hxb, hxc⟩
    · obtain ⟨y, hyc⟩ := hne c hc
      refine ⟨{x, y}, Finset.card_le_two, ?_⟩
      intro e he
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact ⟨x, by simp, hxa⟩
      · exact ⟨x, by simp, hxb⟩
      · exact ⟨y, by simp, hyc⟩
    · obtain ⟨y, hyb⟩ := hne b hb
      refine ⟨{x, y}, Finset.card_le_two, ?_⟩
      intro e he
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact ⟨x, by simp, hxa⟩
      · exact ⟨y, by simp, hyb⟩
      · exact ⟨x, by simp, hxc⟩
    · obtain ⟨y, hya⟩ := hne a ha
      refine ⟨{x, y}, Finset.card_le_two, ?_⟩
      intro e he
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact ⟨y, by simp, hya⟩
      · exact ⟨x, by simp, hxb⟩
      · exact ⟨x, by simp, hxc⟩

private lemma lower_bound_three {k : ℕ} (hk : 1 ≤ k) :
    ((2 * k : ℕ) : ℕ∞) ≤ Hypergraph.subfamilyTransversalBound k 3 2 := by
  classical
  unfold Hypergraph.subfamilyTransversalBound
  refine le_iInf fun b => le_iInf fun hb => ?_
  let F : Set (Finset (Fin (3 * k - 1))) := {e | e.card = k}
  have hF := hb (Fin (3 * k - 1)) F (fun e he => he) (fun E hEF hcard =>
    three_subfamily_transversal hk E (fun e he => hEF he) hcard)
  obtain ⟨T, hTb, hhit⟩ := hF
  have hTge : 2 * k ≤ T.card := by
    by_contra hlt
    have hcomp : k ≤ Tᶜ.card := by
      have hc := Finset.card_compl_add_card T
      simp only [Fintype.card_fin] at hc
      omega
    obtain ⟨e, hesub, hecard⟩ := Finset.exists_subset_card_eq hcomp
    obtain ⟨x, hxT, hxe⟩ := hhit e hecard
    exact (Finset.mem_compl.mp (hesub hxe)) hxT
  exact_mod_cast le_trans hTge hTb

private lemma exact_three {k : ℕ} (hk : 1 ≤ k) :
    (Hypergraph.subfamilyTransversalBound k 3 2).toNat = 2 * k := by
  have hle : Hypergraph.subfamilyTransversalBound k 3 2 ≤ ((2 * k : ℕ) : ℕ∞) :=
    Erdos644.erdos_644.variants.elementary_upper_bound k 3 le_rfl
  have hge : ((2 * k : ℕ) : ℕ∞) ≤ Hypergraph.subfamilyTransversalBound k 3 2 :=
    lower_bound_three hk
  have heq : Hypergraph.subfamilyTransversalBound k 3 2 = ((2 * k : ℕ) : ℕ∞) :=
    le_antisymm hle hge
  rw [heq]
  rfl

end OMA.P_Erdos644_R2_H1

theorem OMA.solution : OMA.R_Erdos644_erdos_644_parts_ii_R2.H1 := by
  refine ⟨2, by norm_num, ?_⟩
  refine (Asymptotics.IsEquivalent.refl (l := Filter.atTop) (u := fun k : ℕ => (2 : ℝ) * k)).congr_left ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  rw [OMA.P_Erdos644_R2_H1.exact_three hk]
  push_cast
  ring
