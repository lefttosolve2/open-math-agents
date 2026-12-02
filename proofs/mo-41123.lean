import OMAStatements.S_mo_41123
import Mathlib

namespace OMA.S_mo_41123

theorem w_main : ∀ (α ι : Type) [DecidableEq α] (E : ι → Finset α), Nonempty ι →
    (∀ i, (E i).card = 2) → (∀ i j, (E i ∩ E j).Nonempty) →
    (∃ v : α, ∀ i, v ∈ E i) ∨ (∃ a b c : α, ∀ i, E i ⊆ {a, b, c}) := by
  intro α ι _ E ⟨i₀⟩ hcard hinter
  obtain ⟨a, b, hab, hi₀⟩ := Finset.card_eq_two.mp (hcard i₀)
  by_cases ha : ∀ i, a ∈ E i
  · exact Or.inl ⟨a, ha⟩
  by_cases hb : ∀ i, b ∈ E i
  · exact Or.inl ⟨b, hb⟩
  push Not at ha hb
  obtain ⟨i₁, hi₁⟩ := ha
  obtain ⟨i₂, hi₂⟩ := hb
  have hb1 : b ∈ E i₁ := by
    obtain ⟨x, hx⟩ := hinter i₁ i₀
    rw [Finset.mem_inter, hi₀, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with ⟨hx1, rfl | rfl⟩
    · exact (hi₁ hx1).elim
    · exact hx1
  have hcard1 : ((E i₁).erase b).card = 1 := by
    rw [Finset.card_erase_of_mem hb1, hcard i₁]
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard1
  have hE1 : E i₁ = {b, c} := by
    rw [← Finset.insert_erase hb1, hc]
  have hcb : c ≠ b := by
    have : c ∈ (E i₁).erase b := by rw [hc]; exact Finset.mem_singleton_self c
    exact (Finset.mem_erase.mp this).1
  have hca : c ≠ a := by
    intro h
    apply hi₁
    rw [hE1, ← h]
    simp
  have ha2 : a ∈ E i₂ := by
    obtain ⟨x, hx⟩ := hinter i₂ i₀
    rw [Finset.mem_inter, hi₀, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with ⟨hx2, rfl | rfl⟩
    · exact hx2
    · exact (hi₂ hx2).elim
  have hc2 : c ∈ E i₂ := by
    obtain ⟨x, hx⟩ := hinter i₂ i₁
    rw [Finset.mem_inter, hE1, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with ⟨hx2, rfl | rfl⟩
    · exact (hi₂ hx2).elim
    · exact hx2
  have hE2 : E i₂ = {a, c} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · rw [hcard i₂, Finset.card_pair hca.symm]
  refine Or.inr ⟨a, b, c, fun i => ?_⟩
  obtain ⟨x, y, hxy, hEi⟩ := Finset.card_eq_two.mp (hcard i)
  have hmem : ∀ u v : α, E i = {u, v} → u ∈ ({a, b, c} : Finset α) := by
    intro u v huv
    by_contra hu
    have h0 := hinter i i₀
    have h1 := hinter i i₁
    have h2 := hinter i i₂
    rw [huv, hi₀] at h0
    rw [huv, hE1] at h1
    rw [huv, hE2] at h2
    obtain ⟨z0, hz0⟩ := h0
    obtain ⟨z1, hz1⟩ := h1
    obtain ⟨z2, hz2⟩ := h2
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hu hz0 hz1 hz2
    push Not at hu
    have hv0 : v = a ∨ v = b := by
      rcases hz0 with ⟨rfl | rfl, h | h⟩
      · exact absurd h hu.1
      · exact absurd h hu.2.1
      · exact Or.inl h
      · exact Or.inr h
    have hv1 : v = b ∨ v = c := by
      rcases hz1 with ⟨rfl | rfl, h | h⟩
      · exact absurd h hu.2.1
      · exact absurd h hu.2.2
      · exact Or.inl h
      · exact Or.inr h
    have hv2 : v = a ∨ v = c := by
      rcases hz2 with ⟨rfl | rfl, h | h⟩
      · exact absurd h hu.1
      · exact absurd h hu.2.2
      · exact Or.inl h
      · exact Or.inr h
    rcases hv0 with rfl | rfl
    · rcases hv1 with h | h
      · exact hab h
      · exact hca h.symm
    · rcases hv2 with h | h
      · exact hab h.symm
      · exact hcb h.symm
  have hx : x ∈ ({a, b, c} : Finset α) := hmem x y hEi
  have hy : y ∈ ({a, b, c} : Finset α) := hmem y x (by rw [hEi, Finset.pair_comm])
  intro z hz
  rw [hEi, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl <;> assumption

end OMA.S_mo_41123

theorem OMA.solution : type_of% @OMA.S_mo_41123.main := @OMA.S_mo_41123.w_main
