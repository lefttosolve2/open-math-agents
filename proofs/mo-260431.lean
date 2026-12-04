import OMAStatements.S_mo_260431
import Mathlib

open OMA.S_mo_260431

theorem OMA.shatter260431 : Shatters D (({0, 1 / 2, 1} : Finset ℝ) : Set ℝ) := by
  intro Q hQ
  classical
  have hQ' : ∀ x ∈ Q, x = 0 ∨ x = 1 / 2 ∨ x = 1 := by
    intro x hx
    have h := hQ hx
    simpa using h
  by_cases hm : (1 / 2 : ℝ) ∈ Q
  · refine ⟨Set.Icc (if (0 : ℝ) ∈ Q then 0 else 1 / 2) (if (1 : ℝ) ∈ Q then 1 else 1 / 2),
      ⟨?_, Or.inl Set.ordConnected_Icc⟩, ?_⟩
    · refine Set.Icc_subset_Icc ?_ ?_
      · split_ifs <;> norm_num
      · split_ifs <;> norm_num
    · ext x
      constructor
      · rintro ⟨⟨hx1, hx2⟩, hxP⟩
        have hxP' : x = 0 ∨ x = 1 / 2 ∨ x = 1 := by simpa using hxP
        rcases hxP' with rfl | rfl | rfl
        · by_contra h0
          rw [if_neg h0] at hx1
          norm_num at hx1
        · exact hm
        · by_contra h1
          rw [if_neg h1] at hx2
          norm_num at hx2
      · intro hx
        refine ⟨?_, hQ hx⟩
        rcases hQ' x hx with rfl | rfl | rfl
        · rw [if_pos hx]
          constructor
          · exact le_refl _
          · split_ifs <;> norm_num
        · constructor
          · split_ifs <;> norm_num
          · split_ifs <;> norm_num
        · rw [if_pos hx]
          constructor
          · split_ifs <;> norm_num
          · exact le_refl _
  · have hQ2 : ∀ x ∈ Q, x = 0 ∨ x = 1 := by
      intro x hx
      rcases hQ' x hx with h | h | h
      · exact Or.inl h
      · exact absurd (h ▸ hx) hm
      · exact Or.inr h
    refine ⟨Q, ⟨?_, Or.inr ?_⟩, Set.inter_eq_left.2 hQ⟩
    · intro x hx
      rcases hQ2 x hx with rfl | rfl <;> constructor <;> norm_num
    · refine ⟨?_⟩
      rintro x ⟨hx, hxQ⟩ y ⟨hy, hyQ⟩ z ⟨hxz, hzy⟩
      refine ⟨⟨hx.1.trans hxz, hzy.trans hy.2⟩, fun hzQ => ?_⟩
      rcases hQ2 z hzQ with rfl | rfl
      · have hx0 : x = 0 := le_antisymm hxz hx.1
        exact hxQ (hx0 ▸ hzQ)
      · have hy1 : y = 1 := le_antisymm hy.2 hzy
        exact hyQ (hy1 ▸ hzQ)

theorem OMA.solution : type_of% @OMA.S_mo_260431.main := by
  constructor
  · refine ⟨{0, 1 / 2, 1}, ?_, ?_, OMA.shatter260431⟩
    · rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_insert_of_notMem (by norm_num),
        Finset.card_singleton]
    · intro x hx
      have hx' : x = 0 ∨ x = 1 / 2 ∨ x = 1 := by simpa using hx
      rcases hx' with rfl | rfl | rfl <;> constructor <;> norm_num
  · intro P hcard hP hsh
    obtain ⟨t, htP, ht⟩ := Finset.exists_subset_card_eq hcard
    have hmem : ∀ i : Fin 4, t.orderEmbOfFin ht i ∈ (P : Set ℝ) := fun i =>
      htP (Finset.orderEmbOfFin_mem t ht i)
    have h01 : t.orderEmbOfFin ht 0 < t.orderEmbOfFin ht 1 :=
      (t.orderEmbOfFin ht).lt_iff_lt.2 (by decide)
    have h12 : t.orderEmbOfFin ht 1 < t.orderEmbOfFin ht 2 :=
      (t.orderEmbOfFin ht).lt_iff_lt.2 (by decide)
    have h23 : t.orderEmbOfFin ht 2 < t.orderEmbOfFin ht 3 :=
      (t.orderEmbOfFin ht).lt_iff_lt.2 (by decide)
    obtain ⟨s, ⟨hs01, hsD⟩, hsQ⟩ := hsh {t.orderEmbOfFin ht 0, t.orderEmbOfFin ht 2} (by
      intro x hx
      rcases hx with rfl | rfl
      · exact hmem 0
      · exact hmem 2)
    have hin : ∀ x, x ∈ s ∩ (P : Set ℝ) ↔ x = t.orderEmbOfFin ht 0 ∨ x = t.orderEmbOfFin ht 2 := by
      intro x
      rw [hsQ]
      rfl
    have h0s : t.orderEmbOfFin ht 0 ∈ s := ((hin _).2 (Or.inl rfl)).1
    have h2s : t.orderEmbOfFin ht 2 ∈ s := ((hin _).2 (Or.inr rfl)).1
    have h1s : t.orderEmbOfFin ht 1 ∉ s := fun h => by
      rcases (hin _).1 ⟨h, hmem 1⟩ with e | e
      · exact h01.ne' e
      · exact h12.ne e
    have h3s : t.orderEmbOfFin ht 3 ∉ s := fun h => by
      rcases (hin _).1 ⟨h, hmem 3⟩ with e | e
      · exact (h01.trans (h12.trans h23)).ne' e
      · exact h23.ne' e
    rcases hsD with hc | hc
    · exact h1s (hc.out h0s h2s ⟨h01.le, h12.le⟩)
    · have h2c := hc.out (⟨hP (hmem 1), h1s⟩ : t.orderEmbOfFin ht 1 ∈ Set.Icc (0 : ℝ) 1 \ s)
        (⟨hP (hmem 3), h3s⟩ : t.orderEmbOfFin ht 3 ∈ Set.Icc (0 : ℝ) 1 \ s) ⟨h12.le, h23.le⟩
      exact h2c.2 h2s
