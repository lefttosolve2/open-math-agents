import OMAStatements.S_arxiv_2409_08707
import Mathlib

/-!
Proof of arxiv-2409.08707. Symmetry and vanishing are immediate from the description of
`D_m` and `D_m^max` as the least and largest distance over unordered pairs. For the polygon
inequality only two summands are used. For `D^max`, with `(p, q)` a farthest pair,
`D^max(x[p ↦ z]) + D^max(x[q ↦ z]) ≥ d(z, x_q) + d(x_p, z) ≥ d(x_p, x_q)`. For `D_m`, let `x_p` be
a point closest to `z` (at distance `r`) and `q ≠ p`: every pair of `x[q ↦ z]` has distance at
least `min(r, δ)`, and every pair of `x[p ↦ z]` at least `min(δ, max(r, δ - r))` by the triangle
inequality, where `δ = D_m(x)`; the two bounds add up to at least `δ`.
-/

open OMA.S_arxiv_2409_08707

namespace OMA.P_arxiv_2409_08707

variable {X : Type*} [MetricSpace X] {m : ℕ} (hm : 2 ≤ m)

theorem mem_pairs {i j : Fin m} (h : i < j) : (i, j) ∈ pairs m := by
  simp [pairs, h]

theorem Dmin_le (x : Fin m → X) {i j : Fin m} (hij : i ≠ j) :
    Dmin hm x ≤ dist (x i) (x j) := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact Finset.inf'_le _ (mem_pairs h)
  · rw [dist_comm]; exact Finset.inf'_le _ (mem_pairs h)

theorem le_Dmin (x : Fin m → X) {c : ℝ} (h : ∀ i j, i ≠ j → c ≤ dist (x i) (x j)) :
    c ≤ Dmin hm x := by
  apply Finset.le_inf'
  intro p hp
  simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  exact h _ _ hp.ne

theorem Dmin_attain (x : Fin m → X) : ∃ i j, i ≠ j ∧ Dmin hm x = dist (x i) (x j) := by
  obtain ⟨p, hp, he⟩ := Finset.exists_mem_eq_inf' (s := pairs m)
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [pairs]⟩ (fun p => dist (x p.1) (x p.2))
  simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  exact ⟨p.1, p.2, hp.ne, he⟩

theorem le_Dmax (x : Fin m → X) {i j : Fin m} (hij : i ≠ j) :
    dist (x i) (x j) ≤ Dmax hm x := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact Finset.le_sup' (fun p : Fin m × Fin m => dist (x p.1) (x p.2)) (mem_pairs h)
  · rw [dist_comm]
    exact Finset.le_sup' (fun p : Fin m × Fin m => dist (x p.1) (x p.2)) (mem_pairs h)

theorem Dmax_attain (x : Fin m → X) : ∃ i j, i ≠ j ∧ Dmax hm x = dist (x i) (x j) := by
  obtain ⟨p, hp, he⟩ := Finset.exists_mem_eq_sup' (s := pairs m)
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [pairs]⟩ (fun p => dist (x p.1) (x p.2))
  simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  exact ⟨p.1, p.2, hp.ne, he⟩

theorem Dmin_nonneg (x : Fin m → X) : 0 ≤ Dmin hm x :=
  le_Dmin hm x fun _ _ _ => dist_nonneg

theorem Dmax_nonneg (x : Fin m → X) : 0 ≤ Dmax hm x := by
  have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  exact dist_nonneg.trans (le_Dmax hm x h01)

theorem two_le_sum (f : Fin m → ℝ) (hf : ∀ i, 0 ≤ f i) {p q : Fin m} (hpq : p ≠ q) :
    f p + f q ≤ ∑ i, f i := by
  rw [← Finset.sum_pair hpq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hf i)

end OMA.P_arxiv_2409_08707

open OMA.P_arxiv_2409_08707 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2409_08707.main := by
  intro X _ m hm
  refine ⟨⟨Dmin_nonneg hm, ?_, ?_, ?_⟩, ⟨Dmax_nonneg hm, ?_, ?_, ?_⟩⟩
  · intro σ x
    apply le_antisymm
    · obtain ⟨i, j, hij, he⟩ := Dmin_attain hm x
      rw [he]
      have := Dmin_le hm (x ∘ σ) (i := σ.symm i) (j := σ.symm j) (by simpa using hij)
      simpa using this
    · obtain ⟨i, j, hij, he⟩ := Dmin_attain hm (x ∘ σ)
      rw [he]
      exact Dmin_le hm x (fun h => hij (σ.injective h))
  · intro a
    apply le_antisymm
    · have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      simpa using Dmin_le hm (fun _ : Fin m => a) h01
    · exact Dmin_nonneg hm _
  · intro x z
    set δ := Dmin hm x with hδ
    haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    obtain ⟨p, -, hp⟩ := Finset.exists_min_image Finset.univ (fun j => dist z (x j))
      Finset.univ_nonempty
    set r := dist z (x p) with hr
    obtain ⟨q, hq⟩ : ∃ q : Fin m, q ≠ p := by
      by_cases h : p = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [h]; simp [Fin.ext_iff]⟩
      · exact ⟨⟨0, by omega⟩, fun h' => h h'.symm⟩
    have hr0 : 0 ≤ r := dist_nonneg
    have hδp : ∀ i j, i ≠ j → δ ≤ dist (x i) (x j) := fun i j h => Dmin_le hm x h
    have hzr : ∀ k, r ≤ dist z (x k) := fun k => hp k (Finset.mem_univ _)
    -- the update at `q`
    have hQ : min r δ ≤ Dmin hm (Function.update x q z) := by
      apply le_Dmin
      intro i j hij
      by_cases hi : i = q
      · subst hi
        rw [Function.update_self, Function.update_of_ne (Ne.symm hij)]
        exact (min_le_left _ _).trans (hzr j)
      · by_cases hj : j = q
        · subst hj
          rw [Function.update_self, Function.update_of_ne hi, dist_comm]
          exact (min_le_left _ _).trans (hzr i)
        · rw [Function.update_of_ne hi, Function.update_of_ne hj]
          exact (min_le_right _ _).trans (hδp i j hij)
    -- the update at `p`
    have hP : min δ (max r (δ - r)) ≤ Dmin hm (Function.update x p z) := by
      apply le_Dmin
      have key : ∀ k, k ≠ p → max r (δ - r) ≤ dist z (x k) := by
        intro k hk
        refine max_le (hzr k) ?_
        have h1 := hδp p k (Ne.symm hk)
        have h2 := dist_triangle (x p) z (x k)
        rw [dist_comm (x p) z] at h2
        linarith
      intro i j hij
      by_cases hi : i = p
      · subst hi
        rw [Function.update_self, Function.update_of_ne (Ne.symm hij)]
        exact (min_le_right _ _).trans (key j (Ne.symm hij))
      · by_cases hj : j = p
        · subst hj
          rw [Function.update_self, Function.update_of_ne hi, dist_comm]
          exact (min_le_right _ _).trans (key i hij)
        · rw [Function.update_of_ne hi, Function.update_of_ne hj]
          exact (min_le_left _ _).trans (hδp i j hij)
    have hsum := two_le_sum (fun i => Dmin hm (Function.update x i z))
      (fun i => Dmin_nonneg hm _) (Ne.symm hq)
    have : δ ≤ min r δ + min δ (max r (δ - r)) := by
      rcases le_total r δ with h | h
      · rw [min_eq_left h]
        have : min δ (max r (δ - r)) ≥ δ - r := le_min (by linarith) (le_max_right _ _)
        linarith
      · rw [min_eq_right h]
        have : min δ (max r (δ - r)) = δ := min_eq_left (le_max_of_le_left h)
        rw [this]; linarith [Dmin_nonneg hm x]
    linarith
  · intro σ x
    apply le_antisymm
    · obtain ⟨i, j, hij, he⟩ := Dmax_attain hm (x ∘ σ)
      rw [he]
      exact le_Dmax hm x (fun h => hij (σ.injective h))
    · obtain ⟨i, j, hij, he⟩ := Dmax_attain hm x
      rw [he]
      have := le_Dmax hm (x ∘ σ) (i := σ.symm i) (j := σ.symm j) (by simpa using hij)
      simpa using this
  · intro a
    obtain ⟨i, j, -, he⟩ := Dmax_attain hm (fun _ : Fin m => a)
    rw [he, dist_self]
  · intro x z
    obtain ⟨p, q, hpq, he⟩ := Dmax_attain hm x
    have h1 : dist z (x q) ≤ Dmax hm (Function.update x p z) := by
      have := le_Dmax hm (Function.update x p z) hpq
      rwa [Function.update_self, Function.update_of_ne (Ne.symm hpq)] at this
    have h2 : dist (x p) z ≤ Dmax hm (Function.update x q z) := by
      have := le_Dmax hm (Function.update x q z) hpq
      rwa [Function.update_self, Function.update_of_ne hpq] at this
    have hsum := two_le_sum (fun i => Dmax hm (Function.update x i z))
      (fun i => Dmax_nonneg hm _) hpq
    have := dist_triangle (x p) z (x q)
    rw [he]
    linarith
