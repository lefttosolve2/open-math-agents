import OMAStatements.S_mo_260431
import Mathlib
open OMA.S_mo_260431
namespace OMAAux_S_mo_260431

theorem main_aux :
    (∃ P : Finset ℝ, P.card = 3 ∧ (P : Set ℝ) ⊆ Set.Icc 0 1 ∧ Shatters D P) ∧
    (∀ P : Finset ℝ, 4 ≤ P.card → (P : Set ℝ) ⊆ Set.Icc 0 1 → ¬ Shatters D P)  := by
  constructor
  · classical
    refine ⟨{1/4, 1/2, 3/4}, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_insert_of_notMem (by norm_num),
        Finset.card_singleton]
    · intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> constructor <;> norm_num
    · intro Q hQ
      simp only [Finset.coe_insert, Finset.coe_singleton] at hQ ⊢
      have iv : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → Set.Icc a b ∈ D := fun a b ha hb =>
        ⟨Set.Icc_subset_Icc ha hb, Or.inl Set.ordConnected_Icc⟩
      have fin : ∀ s ∈ D, (∀ x ∈ ({1/4, 1/2, 3/4} : Set ℝ), x ∈ s ↔ x ∈ Q) →
          ∃ s ∈ D, s ∩ {1/4, 1/2, 3/4} = Q := by
        intro s hs h
        refine ⟨s, hs, ?_⟩
        ext x
        constructor
        · rintro ⟨h1, h2⟩; exact (h x h2).mp h1
        · intro hx; exact ⟨(h x (hQ hx)).mpr hx, hQ hx⟩
      have pts : ∀ s : Set ℝ, ((1/4:ℝ) ∈ s ↔ (1/4:ℝ) ∈ Q) → ((1/2:ℝ) ∈ s ↔ (1/2:ℝ) ∈ Q) →
          ((3/4:ℝ) ∈ s ↔ (3/4:ℝ) ∈ Q) → ∀ x ∈ ({1/4, 1/2, 3/4} : Set ℝ), x ∈ s ↔ x ∈ Q := by
        rintro s h1 h2 h3 x (rfl | rfl | rfl)
        exacts [h1, h2, h3]
      by_cases h1 : (1/4:ℝ) ∈ Q <;> by_cases h2 : (1/2:ℝ) ∈ Q <;> by_cases h3 : (3/4:ℝ) ∈ Q
      · refine fin _ (iv 0 1 le_rfl le_rfl) (pts _ ?_ ?_ ?_) <;> simp only [h1, h2, h3, Set.mem_Icc] <;> norm_num
      · refine fin _ (iv (1/4) (1/2) (by norm_num) (by norm_num)) (pts _ ?_ ?_ ?_) <;>
          simp only [h1, h2, h3, Set.mem_Icc] <;> norm_num
      · refine fin (Set.Icc 0 1 \ Set.Icc (1/2) (1/2)) ⟨Set.sdiff_subset, Or.inr ?_⟩ (pts _ ?_ ?_ ?_)
        · rw [Set.sdiff_sdiff_cancel_left (Set.Icc_subset_Icc (by norm_num) (by norm_num))]
          exact Set.ordConnected_Icc
        all_goals simp only [h1, h2, h3, Set.mem_sdiff, Set.mem_Icc] <;> norm_num
      · refine fin _ (iv (1/4) (1/4) (by norm_num) (by norm_num)) (pts _ ?_ ?_ ?_) <;>
          simp only [h1, h2, h3, Set.mem_Icc] <;> norm_num
      · refine fin _ (iv (1/2) (3/4) (by norm_num) (by norm_num)) (pts _ ?_ ?_ ?_) <;>
          simp only [h1, h2, h3, Set.mem_Icc] <;> norm_num
      · refine fin _ (iv (1/2) (1/2) (by norm_num) (by norm_num)) (pts _ ?_ ?_ ?_) <;>
          simp only [h1, h2, h3, Set.mem_Icc] <;> norm_num
      · refine fin _ (iv (3/4) (3/4) (by norm_num) (by norm_num)) (pts _ ?_ ?_ ?_) <;>
          simp only [h1, h2, h3, Set.mem_Icc] <;> norm_num
      · refine fin _ (iv (7/8) (7/8) (by norm_num) (by norm_num)) (pts _ ?_ ?_ ?_) <;>
          simp only [h1, h2, h3, Set.mem_Icc] <;> norm_num
  · intro P hP hsub hsh
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hP
    obtain ⟨e, he⟩ : ∃ e : Fin 4 ↪o ℝ, e = T.orderEmbOfFin hTc := ⟨_, rfl⟩
    have heP : ∀ i, e i ∈ P := fun i => hT (he ▸ T.orderEmbOfFin_mem hTc i)
    have h01 : e 0 < e 1 := e.strictMono (by decide)
    have h12 : e 1 < e 2 := e.strictMono (by decide)
    have h23 : e 2 < e 3 := e.strictMono (by decide)
    have hQ : ({e 0, e 2} : Set ℝ) ⊆ (P : Set ℝ) := by
      rintro x (rfl | rfl)
      exacts [heP 0, heP 2]
    obtain ⟨s, hs, hsQ⟩ := hsh _ hQ
    have hmem : ∀ i, e i ∈ s ↔ e i = e 0 ∨ e i = e 2 := by
      intro i
      have := Set.ext_iff.mp hsQ (e i)
      simpa [heP i] using this
    have m0 : e 0 ∈ s := (hmem 0).mpr (Or.inl rfl)
    have m2 : e 2 ∈ s := (hmem 2).mpr (Or.inr rfl)
    have m1 : e 1 ∉ s := fun h => by
      rcases (hmem 1).mp h with h | h
      · exact h01.ne' h
      · exact h12.ne h
    have m3 : e 3 ∉ s := fun h => by
      rcases (hmem 3).mp h with h | h
      · exact (h01.trans (h12.trans h23)).ne' h
      · exact h23.ne' h
    rcases hs.2 with h | h
    · exact m1 (h.out m0 m2 ⟨h01.le, h12.le⟩)
    · have a1 : e 1 ∈ Set.Icc 0 1 \ s := ⟨hsub (heP 1), m1⟩
      have a3 : e 3 ∈ Set.Icc 0 1 \ s := ⟨hsub (heP 3), m3⟩
      exact (h.out a1 a3 ⟨h12.le, h23.le⟩).2 m2
end OMAAux_S_mo_260431

theorem OMA.solution : type_of% @OMA.S_mo_260431.main := by exact @OMAAux_S_mo_260431.main_aux
