import OMAStatements.S_mo_349626
import Mathlib

namespace OMA.X_mo_349626
open OMA.S_mo_349626

noncomputable def rad (n : ℕ) : ℝ := (n : ℝ) + 1

lemma mono (n : ℕ) : circleDisk (rad n) (rad n) ⊆ circleDisk (rad (n + 1)) (rad (n + 1)) := by
  intro p hp
  simp only [circleDisk, rad, Set.mem_ofPred_eq] at hp ⊢
  push_cast
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hx : 0 ≤ p.1 := by
    by_contra hneg
    push Not at hneg
    nlinarith [sq_nonneg p.1, sq_nonneg p.2, mul_pos hn (neg_pos.mpr hneg)]
  nlinarith

lemma mem_of_pos (x y : ℝ) (hx : 0 < x) : (x, y) ∈ ⋃ n, circleDisk (rad n) (rad n) := by
  obtain ⟨n, hn⟩ := exists_nat_ge ((x ^ 2 + y ^ 2) / (2 * x))
  refine Set.mem_iUnion.mpr ⟨n, ?_⟩
  simp only [circleDisk, rad, Set.mem_ofPred_eq]
  rw [div_le_iff₀ (by positivity)] at hn
  nlinarith

lemma not_mem (y : ℝ) (hy : y ≠ 0) : (0, y) ∉ ⋃ n, circleDisk (rad n) (rad n) := by
  intro h
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h
  simp only [circleDisk, Set.mem_ofPred_eq] at hn
  have : 0 < y ^ 2 := by positivity
  nlinarith

lemma zero_mem : ((0 : ℝ), (0 : ℝ)) ∈ ⋃ n, circleDisk (rad n) (rad n) :=
  Set.mem_iUnion.mpr ⟨0, by simp [circleDisk]⟩

end OMA.X_mo_349626

open OMA.S_mo_349626 OMA.X_mo_349626 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_349626.main) := by
  intro h
  have hW := h rad rad (fun n => by unfold rad; positivity) mono
  obtain ⟨K, hK, hKn⟩ := hW.exists_compact_mem_nhds ⟨((0 : ℝ), (0 : ℝ)), zero_mem⟩
  obtain ⟨u, hu, hus⟩ := mem_nhds_subtype _ _ _ |>.mp hKn
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hu
  have hC : IsClosed (Subtype.val '' K) := (hK.image continuous_subtype_val).isClosed
  have hq : ((0 : ℝ), ε / 2) ∈ closure (Subtype.val '' K) := by
    rw [Metric.mem_closure_iff]
    intro e he
    set τ := min e ε / 4 with hτ
    have hτ0 : 0 < τ := by positivity
    have hτe : τ < e := by
      have := min_le_left e ε; rw [hτ]; linarith
    have hτε : τ < ε := by
      have := min_le_right e ε; rw [hτ]; linarith
    refine ⟨(τ, ε / 2), ⟨⟨(τ, ε / 2), mem_of_pos τ _ hτ0⟩, hus (hball ?_), rfl⟩, ?_⟩
    · rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp only [sub_zero]
      rw [abs_of_pos hτ0, abs_of_pos (by positivity)]
      exact max_lt hτε (by linarith)
    · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp only [zero_sub, sub_self, abs_zero, abs_neg]
      rw [abs_of_pos hτ0]
      exact lt_of_le_of_lt (max_le le_rfl hτ0.le) hτe
  rw [hC.closure_eq] at hq
  obtain ⟨⟨p, hp⟩, -, rfl⟩ := hq
  exact not_mem (ε / 2) (by positivity) hp
