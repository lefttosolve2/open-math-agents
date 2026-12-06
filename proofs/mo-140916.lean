import OMAStatements.S_mo_140916
import Mathlib

/-!
# Proof of mo-140916: L₁ and L∞ Voronoi diagrams and tropical geometry

Expresses both the L₁ and L∞ planar distances as `max4` of four linear forms, deduces the
bisector and Voronoi-cell intersections by attainment of `Fin 4` maxima, and verifies the
45-degree rotation isometry between `L₁` and `L∞`.
-/

namespace OMA.P_mo_140916

open OMA.S_mo_140916

private lemma max4_eq_of_attain {f : Fin 4 → ℝ} {i : Fin 4} (hi : ∀ k, f k ≤ f i) :
    max4 f = f i := by
  dsimp [max4]
  have h01 : max (f 0) (f 1) ≤ f i := max_le (hi 0) (hi 1)
  have h23 : max (f 2) (f 3) ≤ f i := max_le (hi 2) (hi 3)
  have hle : max (max (f 0) (f 1)) (max (f 2) (f 3)) ≤ f i := max_le h01 h23
  have hge : f i ≤ max (max (f 0) (f 1)) (max (f 2) (f 3)) := by
    fin_cases i <;> simp
  exact le_antisymm hle hge

private lemma exists_max4 (f : Fin 4 → ℝ) :
    ∃ i : Fin 4, (∀ k, f k ≤ f i) ∧ max4 f = f i := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨i, fun k => hi k (Finset.mem_univ k), max4_eq_of_attain fun k => hi k (Finset.mem_univ k)⟩

private lemma le_max4_iff (u : ℝ) (f : Fin 4 → ℝ) :
    u ≤ max4 f ↔ ∃ k : Fin 4, u ≤ f k := by
  constructor
  · intro hu
    obtain ⟨k, -, hk⟩ := exists_max4 f
    exact ⟨k, hk ▸ hu⟩
  · rintro ⟨k, hk⟩
    obtain ⟨i, hi, hmax⟩ := exists_max4 f
    exact hk.trans ((hi k).trans hmax.symm.le)

private lemma dist_eq_max4 (one : Bool) (x p : Point) :
    dist one x p = max4 (forms one x p) := by
  cases one
  · dsimp [OMA.S_mo_140916.dist, forms, max4]
    simp only [abs_eq_max_neg]
  · dsimp [OMA.S_mo_140916.dist, forms, max4]
    rcases abs_cases (x.1 - p.1) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases (x.2 - p.2) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
      rcases max_cases ((x.1 - p.1) + (x.2 - p.2)) ((x.1 - p.1) - (x.2 - p.2)) with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
      rcases max_cases (-(x.1 - p.1) + (x.2 - p.2)) (-(x.1 - p.1) - (x.2 - p.2)) with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
      rcases max_cases (max ((x.1 - p.1) + (x.2 - p.2)) ((x.1 - p.1) - (x.2 - p.2)))
        (max (-(x.1 - p.1) + (x.2 - p.2)) (-(x.1 - p.1) - (x.2 - p.2))) with ⟨hc, _⟩ | ⟨hc, _⟩ <;>
      linarith

theorem main_proof :
    (∀ (one : Bool) (x p : Point), dist one x p = max4 (forms one x p)) ∧
    (∀ (one : Bool) (p q x : Point),
      dist one x p = dist one x q ↔
      ∃ i j : Fin 4,
        (∀ k, forms one x p k ≤ forms one x p i) ∧
        (∀ k, forms one x q k ≤ forms one x q j) ∧
        forms one x p i = forms one x q j) ∧
    (∀ (one : Bool) (S : Finset Point) (p q : Point), p ∈ S → q ∈ S →
      ∀ x : Point, x ∈ cell one S p ∩ cell one S q ↔
      ∃ i j : Fin 4,
        (∀ k, forms one x p k ≤ forms one x p i) ∧
        (∀ k, forms one x q k ≤ forms one x q j) ∧
        forms one x p i = forms one x q j ∧
        ∀ r ∈ S, ∃ k : Fin 4, forms one x p i ≤ forms one x r k) ∧
    (∀ x p : Point, dist true x p = dist false (rotate x) (rotate p)) := by
  refine ⟨dist_eq_max4, ?_, ?_, ?_⟩
  · intro one p q x
    rw [dist_eq_max4 one x p, dist_eq_max4 one x q]
    constructor
    · intro heq
      obtain ⟨i, hi, hmi⟩ := exists_max4 (forms one x p)
      obtain ⟨j, hj, hmj⟩ := exists_max4 (forms one x q)
      exact ⟨i, j, hi, hj, by linarith⟩
    · rintro ⟨i, j, hi, hj, hij⟩
      rw [max4_eq_of_attain hi, max4_eq_of_attain hj, hij]
  · intro one S p q hp hq x
    simp only [Set.mem_inter_iff, cell, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxp, hxq⟩
      have heq : dist one x p = dist one x q := le_antisymm (hxp q hq) (hxq p hp)
      rw [dist_eq_max4 one x p, dist_eq_max4 one x q] at heq
      obtain ⟨i, hi, hmi⟩ := exists_max4 (forms one x p)
      obtain ⟨j, hj, hmj⟩ := exists_max4 (forms one x q)
      refine ⟨i, j, hi, hj, by linarith, fun r hr => ?_⟩
      have hle : forms one x p i ≤ max4 (forms one x r) := by
        rw [← hmi, ← dist_eq_max4 one x p, ← dist_eq_max4 one x r]
        exact hxp r hr
      exact (le_max4_iff _ _).mp hle
    · rintro ⟨i, j, hi, hj, hij, hmin⟩
      have hpi : dist one x p = forms one x p i := by
        rw [dist_eq_max4, max4_eq_of_attain hi]
      have hqj : dist one x q = forms one x q j := by
        rw [dist_eq_max4, max4_eq_of_attain hj]
      have heq : dist one x p = dist one x q := by linarith
      have hall : ∀ r ∈ S, dist one x p ≤ dist one x r := by
        intro r hr
        rw [hpi, dist_eq_max4 one x r, le_max4_iff]
        exact hmin r hr
      exact ⟨hall, fun r hr => heq ▸ hall r hr⟩
  · intro x p
    dsimp [OMA.S_mo_140916.dist, rotate]
    have h1 : (x.1 + x.2) - (p.1 + p.2) = (x.1 - p.1) + (x.2 - p.2) := by ring
    have h2 : (x.1 - x.2) - (p.1 - p.2) = (x.1 - p.1) - (x.2 - p.2) := by ring
    rw [h1, h2]
    rcases abs_cases (x.1 - p.1) with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
      rcases abs_cases (x.2 - p.2) with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
      rcases abs_cases ((x.1 - p.1) + (x.2 - p.2)) with ⟨hc, _⟩ | ⟨hc, _⟩ <;>
      rcases abs_cases ((x.1 - p.1) - (x.2 - p.2)) with ⟨hd, _⟩ | ⟨hd, _⟩ <;>
      rcases max_cases (|((x.1 - p.1) + (x.2 - p.2))|) (|((x.1 - p.1) - (x.2 - p.2))|) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
      linarith

end OMA.P_mo_140916

theorem OMA.solution : type_of% @OMA.S_mo_140916.main := OMA.P_mo_140916.main_proof
