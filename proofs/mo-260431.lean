import OMAStatements.S_mo_260431
import Mathlib

namespace OMA.P260431

open OMA.S_mo_260431

theorem trace (Q s : Set ℝ) (a b c : ℝ) (hQ : Q ⊆ {a, b, c}) (h1 : a ∈ s ↔ a ∈ Q)
    (h2 : b ∈ s ↔ b ∈ Q) (h3 : c ∈ s ↔ c ∈ Q) : s ∩ {a, b, c} = Q := by
  ext x
  constructor
  · rintro ⟨hs, hx⟩
    rcases hx with rfl | rfl | rfl
    · exact h1.1 hs
    · exact h2.1 hs
    · exact h3.1 hs
  · intro hx
    refine ⟨?_, hQ hx⟩
    rcases hQ hx with rfl | rfl | rfl
    · exact h1.2 hx
    · exact h2.2 hx
    · exact h3.2 hx

theorem Icc_mem (x y : ℝ) (hx : 0 ≤ x) (hy : y ≤ 1) : Set.Icc x y ∈ D :=
  ⟨Set.Icc_subset_Icc hx hy, Or.inl Set.ordConnected_Icc⟩

theorem empty_mem : (∅ : Set ℝ) ∈ D := ⟨Set.empty_subset _, Or.inl Set.ordConnected_empty⟩

theorem compl_mem (b : ℝ) (hb : b ∈ Set.Icc (0 : ℝ) 1) : Set.Icc 0 1 \ {b} ∈ D := by
  refine ⟨Set.sdiff_subset, Or.inr ?_⟩
  rw [Set.sdiff_sdiff_cancel_left (Set.singleton_subset_iff.2 hb)]
  exact Set.ordConnected_singleton

theorem restrict (H : Set (Set ℝ)) (P T : Set ℝ) (hT : T ⊆ P) (h : Shatters H P) :
    Shatters H T := by
  intro Q hQ
  obtain ⟨s, hs, hsQ⟩ := h Q (hQ.trans hT)
  refine ⟨s, hs, ?_⟩
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    have : x ∈ s ∩ P := ⟨h1, hT h2⟩
    rwa [hsQ] at this
  · intro hx
    have : x ∈ s ∩ P := by rw [hsQ]; exact hx
    exact ⟨this.1, hQ hx⟩

theorem no4 (P : Finset ℝ) (h4 : P.card = 4) (hP : (P : Set ℝ) ⊆ Set.Icc 0 1) :
    ¬ Shatters D P := by
  intro hS
  set f := P.orderEmbOfFin h4
  have hmem : ∀ i, f i ∈ P := fun i => P.orderEmbOfFin_mem h4 i
  have h01 : f 0 < f 1 := f.strictMono (by decide)
  have h12 : f 1 < f 2 := f.strictMono (by decide)
  have h23 : f 2 < f 3 := f.strictMono (by decide)
  have hQ : ({f 0, f 2} : Set ℝ) ⊆ P := by
    intro x hx
    rcases hx with rfl | rfl
    · exact Finset.mem_coe.2 (hmem 0)
    · exact Finset.mem_coe.2 (hmem 2)
  obtain ⟨s, ⟨_, hconn⟩, hsQ⟩ := hS {f 0, f 2} hQ
  have inQ : ∀ x, x ∈ s → x ∈ P → x = f 0 ∨ x = f 2 := by
    intro x hx hp
    have : x ∈ s ∩ (P : Set ℝ) := ⟨hx, Finset.mem_coe.2 hp⟩
    rw [hsQ] at this
    exact this
  have f0s : f 0 ∈ s := by
    have : f 0 ∈ s ∩ (P : Set ℝ) := by rw [hsQ]; exact Or.inl rfl
    exact this.1
  have f2s : f 2 ∈ s := by
    have : f 2 ∈ s ∩ (P : Set ℝ) := by rw [hsQ]; exact Or.inr rfl
    exact this.1
  have f1ns : f 1 ∉ s := by
    intro h
    rcases inQ _ h (hmem 1) with e | e
    · exact absurd e h01.ne'
    · exact absurd e h12.ne
  have f3ns : f 3 ∉ s := by
    intro h
    rcases inQ _ h (hmem 3) with e | e
    · exact absurd e (h01.trans (h12.trans h23)).ne'
    · exact absurd e h23.ne'
  rcases hconn with hc | hc
  · exact f1ns (hc.out f0s f2s ⟨h01.le, h12.le⟩)
  · have t1 : f 1 ∈ Set.Icc 0 1 \ s := ⟨hP (Finset.mem_coe.2 (hmem 1)), f1ns⟩
    have t3 : f 3 ∈ Set.Icc 0 1 \ s := ⟨hP (Finset.mem_coe.2 (hmem 3)), f3ns⟩
    exact (hc.out t1 t3 ⟨h12.le, h23.le⟩).2 f2s

end OMA.P260431

open OMA.S_mo_260431 OMA.P260431 in
theorem OMA.solution : type_of% @OMA.S_mo_260431.main := by
  refine ⟨⟨{1 / 4, 1 / 2, 3 / 4}, ?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.card_eq_three]
    exact ⟨1 / 4, 1 / 2, 3 / 4, by norm_num, by norm_num, by norm_num, rfl⟩
  · intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> constructor <;> norm_num
  · intro Q hQ
    simp only [Finset.coe_insert, Finset.coe_singleton] at hQ ⊢
    by_cases ha : (1 / 4 : ℝ) ∈ Q <;> by_cases hb : (1 / 2 : ℝ) ∈ Q <;>
      by_cases hc : (3 / 4 : ℝ) ∈ Q
    · refine ⟨Set.Icc (1 / 4) (3 / 4), Icc_mem _ _ (by norm_num) (by norm_num), trace _ _ _ _ _ hQ ?_ ?_ ?_⟩ <;>
        first
        | exact iff_of_true (by norm_num) ‹_›
        | exact iff_of_false (by norm_num) ‹_›
        | exact iff_of_false (Set.notMem_empty _) ‹_›
    · refine ⟨Set.Icc (1 / 4) (1 / 2), Icc_mem _ _ (by norm_num) (by norm_num), trace _ _ _ _ _ hQ ?_ ?_ ?_⟩ <;>
        first
        | exact iff_of_true (by norm_num) ‹_›
        | exact iff_of_false (by norm_num) ‹_›
        | exact iff_of_false (Set.notMem_empty _) ‹_›
    · refine ⟨Set.Icc 0 1 \ {1 / 2}, compl_mem _ (by constructor <;> norm_num), trace _ _ _ _ _ hQ ?_ ?_ ?_⟩ <;>
        first
        | exact iff_of_true (by norm_num) ‹_›
        | exact iff_of_false (by norm_num) ‹_›
        | exact iff_of_false (Set.notMem_empty _) ‹_›
    · refine ⟨Set.Icc (1 / 4) (1 / 4), Icc_mem _ _ (by norm_num) (by norm_num), trace _ _ _ _ _ hQ ?_ ?_ ?_⟩ <;>
        first
        | exact iff_of_true (by norm_num) ‹_›
        | exact iff_of_false (by norm_num) ‹_›
        | exact iff_of_false (Set.notMem_empty _) ‹_›
    · refine ⟨Set.Icc (1 / 2) (3 / 4), Icc_mem _ _ (by norm_num) (by norm_num), trace _ _ _ _ _ hQ ?_ ?_ ?_⟩ <;>
        first
        | exact iff_of_true (by norm_num) ‹_›
        | exact iff_of_false (by norm_num) ‹_›
        | exact iff_of_false (Set.notMem_empty _) ‹_›
    · refine ⟨Set.Icc (1 / 2) (1 / 2), Icc_mem _ _ (by norm_num) (by norm_num), trace _ _ _ _ _ hQ ?_ ?_ ?_⟩ <;>
        first
        | exact iff_of_true (by norm_num) ‹_›
        | exact iff_of_false (by norm_num) ‹_›
        | exact iff_of_false (Set.notMem_empty _) ‹_›
    · refine ⟨Set.Icc (3 / 4) (3 / 4), Icc_mem _ _ (by norm_num) (by norm_num), trace _ _ _ _ _ hQ ?_ ?_ ?_⟩ <;>
        first
        | exact iff_of_true (by norm_num) ‹_›
        | exact iff_of_false (by norm_num) ‹_›
        | exact iff_of_false (Set.notMem_empty _) ‹_›
    · refine ⟨∅, empty_mem, trace _ _ _ _ _ hQ ?_ ?_ ?_⟩ <;>
        first
        | exact iff_of_true (by norm_num) ‹_›
        | exact iff_of_false (by norm_num) ‹_›
        | exact iff_of_false (Set.notMem_empty _) ‹_›
  · intro P hP hsub hS
    obtain ⟨T, hT, hT4⟩ := Finset.exists_subset_card_eq hP
    exact no4 T hT4 ((Finset.coe_subset.2 hT).trans hsub)
      (restrict D P T (Finset.coe_subset.2 hT) hS)
