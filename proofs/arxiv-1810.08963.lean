import OMAStatements.S_arxiv_1810_08963

open OMA.S_arxiv_1810_08963

namespace OMA.P_arxiv_1810_08963

theorem op_mem : ∀ a ∈ S, ∀ b ∈ S, op a b ∈ S := by decide

theorem op_assoc : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, op (op a b) c = op a (op b c) := by decide

theorem times_one : ∀ n, 1 ≤ n → times n 1 = 1 := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rcases n with _ | n
    · rfl
    · show op (times (n + 1) 1) 1 = 1
      rw [ih (by omega)]
      decide

theorem times_three : ∀ a ∈ ({3, 4, 6, 7} : Finset ℕ), times 3 a = 7 := by decide

theorem S_le : ∀ x ∈ S, 1 ≤ x ∧ x ≤ 7 := by decide

theorem arch_one (B : Finset ℕ) (hB : IsArchSubsemigroup B) (h1 : 1 ∈ B) : B ⊆ {1} := by
  intro b hb
  obtain ⟨n, hn, hle⟩ := hB.2.2 1 h1 b hb
  rw [times_one n hn] at hle
  have := (S_le b (hB.1 hb)).1
  simp
  omega

theorem arch_not_one (B : Finset ℕ) (hB : IsArchSubsemigroup B) (h1 : 1 ∉ B) :
    B ⊆ {3, 4, 6, 7} := by
  intro b hb
  have hbS := hB.1 hb
  have : b ≠ 1 := fun h => h1 (h ▸ hb)
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hbS
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

theorem arch_single : IsArchSubsemigroup {1} := by
  refine ⟨by decide, by decide, ?_⟩
  intro a ha b hb
  simp only [Finset.mem_singleton] at ha hb
  subst ha; subst hb
  exact ⟨1, le_refl _, le_refl _⟩

theorem arch_rest : IsArchSubsemigroup {3, 4, 6, 7} := by
  refine ⟨by decide, by decide, ?_⟩
  intro a ha b hb
  refine ⟨3, by norm_num, ?_⟩
  rw [times_three a ha]
  have : b ∈ S := (by decide : ({3, 4, 6, 7} : Finset ℕ) ⊆ S) hb
  exact (S_le b this).2

theorem blocks (B : Finset ℕ) : IsBlock B ↔ (B = {1} ∨ B = {3, 4, 6, 7}) := by
  constructor
  · rintro ⟨hB, hmax⟩
    by_cases h1 : 1 ∈ B
    · left
      exact Finset.Subset.antisymm (arch_one B hB h1) (Finset.singleton_subset_iff.mpr h1)
    · right
      exact (hmax _ arch_rest (arch_not_one B hB h1)).symm
  · rintro (rfl | rfl)
    · refine ⟨arch_single, fun B' hB' hsub => ?_⟩
      have h1 : 1 ∈ B' := hsub (Finset.mem_singleton_self 1)
      exact Finset.Subset.antisymm (arch_one B' hB' h1) hsub
    · refine ⟨arch_rest, fun B' hB' hsub => ?_⟩
      have h3 : 3 ∈ B' := hsub (by decide)
      have h1 : 1 ∉ B' := by
        intro h1
        have := arch_one B' hB' h1 h3
        simp at this
      exact Finset.Subset.antisymm (arch_not_one B' hB' h1) hsub

theorem key_fin : ∀ p ∈ S, ∀ q ∈ S, 1 < p → q ≤ op 1 p → p ≤ op 1 q →
    (1 < q ∧ (p ≤ 4 ↔ q ≤ 4)) := by decide

theorem fin_one : ∀ p ∈ S, p ≤ 1 → p = 1 := by decide

theorem sim_symm {A : Type} (d : A → A → ℕ) (hd : IsSMetric d) (a b : A) (h : sim1 d a b) :
    sim1 d b a := by
  rcases h with h | h
  · exact Or.inl h.symm
  · right; rw [hd.2.1]; exact h

theorem sim_trans {A : Type} (d : A → A → ℕ) (hd : IsSMetric d) (a b c : A) (h1 : sim1 d a b)
    (h2 : sim1 d b c) : sim1 d a c := by
  rcases h1 with rfl | h1
  · exact h2
  rcases h2 with rfl | h2
  · exact Or.inr h1
  by_cases hab : a = b
  · subst hab; exact Or.inr h2
  by_cases hbc : b = c
  · subst hbc; exact Or.inr h1
  by_cases hac : a = c
  · exact Or.inl hac
  right
  have e1 := fin_one _ (hd.1 a b hab) h1
  have e2 := fin_one _ (hd.1 b c hbc) h2
  have := hd.2.2 a b c hab hbc hac
  rw [e1, e2] at this
  exact le_trans this (by decide)

theorem step {A : Type} (d : A → A → ℕ) (hd : IsSMetric d) (x x' y : A) (hxx : sim1 d x x')
    (hxy : ¬ sim1 d x y) : ¬ sim1 d x' y ∧ (d x y ≤ 4 ↔ d x' y ≤ 4) := by
  rcases hxx with rfl | hxx
  · exact ⟨hxy, Iff.rfl⟩
  have hxy' : x ≠ y := fun h => hxy (Or.inl h)
  have hgt : 1 < d x y := by
    by_contra hc
    exact hxy (Or.inr (by omega))
  by_cases hx : x = x'
  · subst hx; exact ⟨hxy, Iff.rfl⟩
  have hx'y : x' ≠ y := by
    intro h; subst h; exact hxy (Or.inr hxx)
  have e1 := fin_one _ (hd.1 x x' hx) hxx
  have t1 := hd.2.2 x' x y (Ne.symm hx) hxy' hx'y
  have t2 := hd.2.2 x x' y hx hx'y hxy'
  rw [hd.2.1 x' x, e1] at t1
  rw [e1] at t2
  obtain ⟨hq, hiff⟩ := key_fin _ (hd.1 x y hxy') _ (hd.1 x' y hx'y) hgt t1 t2
  refine ⟨?_, hiff⟩
  rintro (h | h)
  · exact hx'y h
  · omega

theorem fin_cls : ∀ p ∈ S, 1 < p → (p ≤ 4 → p = 3 ∨ p = 4) ∧ (¬ p ≤ 4 → p = 6 ∨ p = 7) := by
  decide

theorem balls (A : Type) (d : A → A → ℕ) (hd : IsSMetric d) (u0 v0 : A)
    (hne : ball d u0 ≠ ball d v0) :
    (∀ u ∈ ball d u0, ∀ v ∈ ball d v0, d u v = 3 ∨ d u v = 4) ∨
    (∀ u ∈ ball d u0, ∀ v ∈ ball d v0, d u v = 6 ∨ d u v = 7) := by
  have hn : ¬ sim1 d u0 v0 := by
    intro h
    apply hne
    ext w
    simp only [ball, Set.mem_ofPred_eq]
    exact ⟨fun hw => sim_trans d hd _ _ _ (sim_symm d hd _ _ h) hw,
      fun hw => sim_trans d hd _ _ _ h hw⟩
  have main : ∀ u ∈ ball d u0, ∀ v ∈ ball d v0,
      1 < d u v ∧ d u v ∈ S ∧ (d u v ≤ 4 ↔ d u0 v0 ≤ 4) := by
    intro u hu v hv
    obtain ⟨h1, i1⟩ := step d hd u0 u v0 hu hn
    obtain ⟨h2, i2⟩ := step d hd v0 v u (hv) (fun h => h1 (sim_symm d hd _ _ h))
    have huv : u ≠ v := fun h => h2 (Or.inl h.symm)
    have hgt : 1 < d u v := by
      by_contra hc
      exact h2 (Or.inr (by rw [hd.2.1]; omega))
    refine ⟨hgt, hd.1 u v huv, ?_⟩
    rw [hd.2.1 u v, ← i2, hd.2.1 v0 u, ← i1]
  by_cases h4 : d u0 v0 ≤ 4
  · left
    intro u hu v hv
    obtain ⟨hgt, hS, hiff⟩ := main u hu v hv
    exact (fin_cls _ hS hgt).1 (hiff.mpr h4)
  · right
    intro u hu v hv
    obtain ⟨hgt, hS, hiff⟩ := main u hu v hv
    exact (fin_cls _ hS hgt).2 (fun h => h4 (hiff.mp h))

end OMA.P_arxiv_1810_08963

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_08963.main :=
  ⟨OMA.P_arxiv_1810_08963.op_mem, OMA.P_arxiv_1810_08963.op_assoc, OMA.P_arxiv_1810_08963.blocks,
    fun A d hd u0 v0 hne => OMA.P_arxiv_1810_08963.balls A d hd u0 v0 hne⟩
