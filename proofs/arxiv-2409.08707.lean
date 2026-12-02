import OMAStatements.S_arxiv_2409_08707
import Mathlib
open OMA.S_arxiv_2409_08707 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2409_08707.main := by
  intro X _ m hm
  have mem_pairs : ∀ i j : Fin m, i < j → (i, j) ∈ pairs m := fun i j h => by
    simp [pairs, h]
  have hmin : ∀ (y : Fin m → X) (i j : Fin m), i ≠ j → Dmin hm y ≤ dist (y i) (y j) := by
    intro y i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact Finset.inf'_le (fun p : Fin m × Fin m => dist (y p.1) (y p.2)) (mem_pairs i j h)
    · rw [dist_comm]
      exact Finset.inf'_le (fun p : Fin m × Fin m => dist (y p.1) (y p.2)) (mem_pairs j i h)
  have hmax : ∀ (y : Fin m → X) (i j : Fin m), i ≠ j → dist (y i) (y j) ≤ Dmax hm y := by
    intro y i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact Finset.le_sup' (fun p : Fin m × Fin m => dist (y p.1) (y p.2)) (mem_pairs i j h)
    · rw [dist_comm]
      exact Finset.le_sup' (fun p : Fin m × Fin m => dist (y p.1) (y p.2)) (mem_pairs j i h)
  have hne : (pairs m).Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), mem_pairs _ _ (by
    rw [Fin.lt_def]; simp)⟩
  have amin : ∀ y : Fin m → X, ∃ i j : Fin m, i < j ∧ Dmin hm y = dist (y i) (y j) := by
    intro y
    obtain ⟨p, hp, he⟩ := Finset.exists_mem_eq_inf' hne
      (fun p : Fin m × Fin m => dist (y p.1) (y p.2))
    exact ⟨p.1, p.2, by simpa [pairs] using hp, he⟩
  have amax : ∀ y : Fin m → X, ∃ i j : Fin m, i < j ∧ Dmax hm y = dist (y i) (y j) := by
    intro y
    obtain ⟨p, hp, he⟩ := Finset.exists_mem_eq_sup' hne
      (fun p : Fin m × Fin m => dist (y p.1) (y p.2))
    exact ⟨p.1, p.2, by simpa [pairs] using hp, he⟩
  have hDmin0 : ∀ y, 0 ≤ Dmin hm y := fun y => by
    obtain ⟨i, j, -, h⟩ := amin y
    rw [h]; exact dist_nonneg
  have hDmax0 : ∀ y, 0 ≤ Dmax hm y := fun y => by
    obtain ⟨i, j, -, h⟩ := amax y
    rw [h]; exact dist_nonneg
  have hpair : ∀ (F : Fin m → ℝ) (a b : Fin m), a ≠ b → (∀ i, 0 ≤ F i) →
      F a + F b ≤ ∑ i, F i := by
    intro F a b hab hF
    rw [← Finset.sum_pair hab]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hF i)
  refine ⟨⟨hDmin0, ?_, ?_, ?_⟩, ⟨hDmax0, ?_, ?_, ?_⟩⟩
  · intro σ x
    apply le_antisymm
    · obtain ⟨i, j, hij, h⟩ := amin x
      rw [h]
      have := hmin (x ∘ σ) (σ.symm i) (σ.symm j) (by simpa using hij.ne)
      simpa using this
    · obtain ⟨i, j, hij, h⟩ := amin (x ∘ σ)
      rw [h]
      exact hmin x (σ i) (σ j) (σ.injective.ne hij.ne)
  · intro a
    obtain ⟨i, j, -, h⟩ := amin (fun _ => a)
    rw [h]; simp
  · intro x z
    obtain ⟨j1, -, hj1⟩ := Finset.exists_min_image Finset.univ (fun k => dist z (x k))
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hne2 : (Finset.univ.erase j1).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega)
    obtain ⟨j2, hj2m, hj2⟩ := Finset.exists_min_image (Finset.univ.erase j1)
      (fun k => dist z (x k)) hne2
    have hj21 : j2 ≠ j1 := Finset.ne_of_mem_erase hj2m
    have T1 : min (Dmin hm x) (dist z (x j2)) ≤ Dmin hm (Function.update x j1 z) := by
      obtain ⟨p, q, hpq, h⟩ := amin (Function.update x j1 z)
      rw [h]
      by_cases hp : p = j1
      · rw [hp] at hpq ⊢
        have hq : q ≠ j1 := hpq.ne'
        simp only [Function.update_apply, hq, if_true, if_false]
        exact min_le_of_right_le (hj2 q (Finset.mem_erase.2 ⟨hq, Finset.mem_univ _⟩))
      · by_cases hq : q = j1
        · rw [hq] at hpq ⊢
          simp only [Function.update_apply, hp, if_true, if_false]
          rw [dist_comm (x p) z]
          exact min_le_of_right_le (hj2 p (Finset.mem_erase.2 ⟨hp, Finset.mem_univ _⟩))
        · simp only [Function.update_apply, hp, hq, if_false]
          exact min_le_of_left_le (hmin x p q hpq.ne)
    have T2 : min (Dmin hm x) (dist z (x j1)) ≤ Dmin hm (Function.update x j2 z) := by
      obtain ⟨p, q, hpq, h⟩ := amin (Function.update x j2 z)
      rw [h]
      by_cases hp : p = j2
      · rw [hp] at hpq ⊢
        have hq : q ≠ j2 := hpq.ne'
        simp only [Function.update_apply, hq, if_true, if_false]
        exact min_le_of_right_le (hj1 q (Finset.mem_univ _))
      · by_cases hq : q = j2
        · rw [hq] at hpq ⊢
          simp only [Function.update_apply, hp, if_true, if_false]
          rw [dist_comm (x p) z]
          exact min_le_of_right_le (hj1 p (Finset.mem_univ _))
        · simp only [Function.update_apply, hp, hq, if_false]
          exact min_le_of_left_le (hmin x p q hpq.ne)
    have hD12 : Dmin hm x ≤ dist z (x j1) + dist z (x j2) :=
      (hmin x j1 j2 hj21.symm).trans (dist_triangle_left (x j1) (x j2) z)
    have hS := hpair (fun i => Dmin hm (Function.update x i z)) j1 j2 hj21.symm
      (fun i => hDmin0 _)
    have h1 := hDmin0 (Function.update x j1 z)
    have h2 := hDmin0 (Function.update x j2 z)
    rcases le_total (Dmin hm x) (dist z (x j2)) with c1 | c1 <;>
      rcases le_total (Dmin hm x) (dist z (x j1)) with c2 | c2
    · rw [min_eq_left c1] at T1; linarith
    · rw [min_eq_left c1] at T1; linarith
    · rw [min_eq_left c2] at T2; linarith
    · rw [min_eq_right c1] at T1; rw [min_eq_right c2] at T2; linarith
  · intro σ x
    apply le_antisymm
    · obtain ⟨i, j, hij, h⟩ := amax (x ∘ σ)
      rw [h]
      exact hmax x (σ i) (σ j) (σ.injective.ne hij.ne)
    · obtain ⟨i, j, hij, h⟩ := amax x
      rw [h]
      have := hmax (x ∘ σ) (σ.symm i) (σ.symm j) (by simpa using hij.ne)
      simpa using this
  · intro a
    obtain ⟨i, j, -, h⟩ := amax (fun _ => a)
    rw [h]; simp
  · intro x z
    obtain ⟨a, b, hab, h⟩ := amax x
    rw [h]
    have h1 : dist (x a) z ≤ Dmax hm (Function.update x b z) := by
      have := hmax (Function.update x b z) a b hab.ne
      simpa [Function.update_apply, hab.ne] using this
    have h2 : dist z (x b) ≤ Dmax hm (Function.update x a z) := by
      have := hmax (Function.update x a z) a b hab.ne
      simpa [Function.update_apply, hab.ne'] using this
    have hS := hpair (fun i => Dmax hm (Function.update x i z)) a b hab.ne (fun i => hDmax0 _)
    linarith [dist_triangle (x a) z (x b)]
