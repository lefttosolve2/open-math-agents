import OMAStatements.S_mo_194345

open OMA.S_mo_194345

namespace OMA.X_mo_194345

theorem pair_iff {n : ℕ} (G : SimpleGraph (Fin n)) (e : Finset (Fin n)) (he : e.card = 2) :
    (∀ a ∈ e, ∀ b ∈ e, a ≠ b → Gᶜ.Adj a b) ↔ ¬ (∀ a ∈ e, ∀ b ∈ e, a ≠ b → G.Adj a b) := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp he
  simp only [Finset.mem_insert, Finset.mem_singleton, SimpleGraph.compl_adj]
  constructor
  · intro h h'
    exact (h x (Or.inl rfl) y (Or.inr rfl) hxy).2 (h' x (Or.inl rfl) y (Or.inr rfl) hxy)
  · intro h a ha b hb hab
    refine ⟨hab, fun hG => h ?_⟩
    intro a' ha' b' hb' hab'
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases ha' with rfl | rfl <;>
      rcases hb' with rfl | rfl <;> simp_all [G.adj_comm]

theorem inner_compl {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) :
    S_mo_194345.inner Gᶜ s + S_mo_194345.inner G s = s.card.choose 2 := by
  classical
  unfold S_mo_194345.inner
  rw [← Finset.card_powersetCard 2 s, ← Finset.card_filter_add_card_filter_not
    (s := s.powersetCard 2) (fun e => ∀ a ∈ e, ∀ b ∈ e, a ≠ b → G.Adj a b)]
  refine Eq.trans (add_comm _ _) ?_
  congr 1
  apply congrArg Finset.card
  ext e
  simp only [Finset.mem_filter]
  exact and_congr_right fun he => pair_iff G e (Finset.mem_powersetCard.mp he).2

theorem edges_compl {n : ℕ} (G : SimpleGraph (Fin n)) :
    numEdges Gᶜ + numEdges G = n.choose 2 := by
  unfold numEdges
  rw [inner_compl, Finset.card_univ, Fintype.card_fin]

theorem odd_compl {n : ℕ} (G : SimpleGraph (Fin n)) :
    oddTriples Gᶜ + oddTriples G = n.choose 3 := by
  classical
  unfold oddTriples
  have e3 : n.choose 3 = ((Finset.univ : Finset (Fin n)).powersetCard 3).card := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [e3, ← Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n)).powersetCard 3) (fun s => Odd (S_mo_194345.inner G s))]
  refine Eq.trans (add_comm _ _) ?_
  congr 1
  apply congrArg Finset.card
  ext s
  simp only [Finset.mem_filter]
  refine and_congr_right fun hs => ?_
  have hc := (Finset.mem_powersetCard.mp hs).2
  have h3 := inner_compl G s
  rw [hc] at h3
  have h4 : (3 : ℕ).choose 2 = 3 := by decide
  rw [h4] at h3
  generalize S_mo_194345.inner G s = k at *
  generalize S_mo_194345.inner Gᶜ s = l at *
  have hk : k ≤ 3 := by omega
  obtain rfl : l = 3 - k := by omega
  interval_cases k <;> decide

end OMA.X_mo_194345

open OMA.X_mo_194345 in
theorem OMA.solution : type_of% @OMA.S_mo_194345.main := by
  intro n e t he ht
  unfold count
  apply Finset.card_nbij' (fun G => Gᶜ) (fun G => Gᶜ)
  · intro G hG
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe] at hG ⊢
    have h1 := edges_compl G
    have h2 := odd_compl G
    omega
  · intro G hG
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe] at hG ⊢
    have h1 := edges_compl G
    have h2 := odd_compl G
    omega
  · intro G _
    exact compl_compl G
  · intro G _
    exact compl_compl G
