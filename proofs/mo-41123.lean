import OMAStatements.S_mo_41123
import Mathlib

theorem OMA.pair_eq {α : Type} [DecidableEq α] (s : Finset α) (h : s.card = 2) {u v : α}
    (hu : u ∈ s) (hv : v ∈ s) (huv : u ≠ v) : s = {u, v} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption
  · rw [h, Finset.card_pair huv]

theorem OMA.solution : type_of% @OMA.S_mo_41123.main := by
  intro α ι _ E ⟨i0⟩ hc hi
  by_cases h : ∃ v : α, ∀ i, v ∈ E i
  · exact Or.inl h
  right
  obtain ⟨a, b, hab, h0⟩ := Finset.card_eq_two.mp (hc i0)
  have ha : ∃ j, a ∉ E j := by
    by_contra hh; push_neg at hh; exact h ⟨a, hh⟩
  have hb : ∃ j, b ∉ E j := by
    by_contra hh; push_neg at hh; exact h ⟨b, hh⟩
  obtain ⟨j, hj⟩ := ha
  obtain ⟨k, hk⟩ := hb
  have hjb : b ∈ E j := by
    obtain ⟨z, hz⟩ := hi i0 j
    rw [h0] at hz; simp at hz
    rcases hz with ⟨rfl | rfl, hz⟩
    · exact absurd hz hj
    · exact hz
  have hka : a ∈ E k := by
    obtain ⟨z, hz⟩ := hi i0 k
    rw [h0] at hz; simp at hz
    rcases hz with ⟨rfl | rfl, hz⟩
    · exact hz
    · exact absurd hz hk
  obtain ⟨c, hcm⟩ := hi j k
  rw [Finset.mem_inter] at hcm
  have hca : c ≠ a := fun e => hj (e ▸ hcm.1)
  have hcb : c ≠ b := fun e => hk (e ▸ hcm.2)
  have hEj := OMA.pair_eq _ (hc j) hjb hcm.1 (Ne.symm hcb)
  have hEk := OMA.pair_eq _ (hc k) hka hcm.2 (Ne.symm hca)
  refine ⟨a, b, c, fun i x hx => ?_⟩
  by_contra hn
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  obtain ⟨y, hy⟩ : ∃ y, y ≠ x ∧ y ∈ E i := by
    obtain ⟨p, q, hpq, hh⟩ := Finset.card_eq_two.mp (hc i)
    rw [hh] at hx ⊢
    simp at hx
    rcases hx with rfl | rfl
    · exact ⟨q, Ne.symm hpq, by simp⟩
    · exact ⟨p, hpq, by simp⟩
  have hEi := OMA.pair_eq _ (hc i) hx hy.2 (Ne.symm hy.1)
  obtain ⟨z0, hz0⟩ := hi i i0
  obtain ⟨z1, hz1⟩ := hi i j
  obtain ⟨z2, hz2⟩ := hi i k
  rw [hEi, h0] at hz0
  rw [hEi, hEj] at hz1
  rw [hEi, hEk] at hz2
  simp at hz0 hz1 hz2
  rcases hn with ⟨n1, n2, n3⟩
  rcases hz0 with ⟨r0 | r0, s0 | s0⟩ <;> rcases hz1 with ⟨r1 | r1, s1 | s1⟩ <;>
    rcases hz2 with ⟨r2 | r2, s2 | s2⟩ <;> subst_vars <;> simp_all
