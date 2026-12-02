import OMAStatements.S_arxiv_2503_01537
import Mathlib

open OMA.S_arxiv_2503_01537

theorem OMA.part1 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (T : Finset E) (r : ℝ)
    (h : ∀ x ∈ T, ‖x‖ = r) (hc : T.card = 1 ∨ T.card = 2) :
    ∑ x ∈ T, (inner ℝ (bar T) (x - bar T)) • (x - bar T) = 0 := by
  classical
  rcases hc with hc | hc
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
    simp [bar]
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
    have ha := h a (by simp)
    have hb := h b (by simp)
    have hbar : bar ({a, b} : Finset E) = (2:ℝ)⁻¹ • (a + b) := by
      simp [bar, Finset.sum_pair hab, Finset.card_pair hab]
    have h1 : a - bar ({a, b} : Finset E) = (2:ℝ)⁻¹ • (a - b) := by
      rw [hbar]; module
    have h2 : b - bar ({a, b} : Finset E) = (2:ℝ)⁻¹ • (b - a) := by
      rw [hbar]; module
    have i1 : inner ℝ (a + b) (a - b) = 0 := (real_inner_add_sub_eq_zero_iff a b).mpr (by rw [ha, hb])
    have i2 : inner ℝ (a + b) (b - a) = 0 := by
      rw [add_comm]; exact (real_inner_add_sub_eq_zero_iff b a).mpr (by rw [ha, hb])
    rw [Finset.sum_pair hab, h1, h2, hbar]
    rw [real_inner_smul_left, real_inner_smul_right, i1, real_inner_smul_left, real_inner_smul_right, i2]
    simp

theorem OMA.part2 : (∃ (S : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ) (y : EuclideanSpace ℝ (Fin 2)),
      (∀ x ∈ S, ‖x‖ = r) ∧ nstar S y = 3 ∧ Astar S y ≠ 0) := by
  classical
  set e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 with he1
  set e2 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1 with he2
  have n1 : ‖e1‖ = 1 := by simp [he1]
  have n2 : ‖e2‖ = 1 := by simp [he2]
  have n3 : ‖-e1‖ = 1 := by rw [norm_neg, n1]
  have d12 : e1 ≠ e2 := by
    intro h; have := congrArg (fun v => v 0) h; simp [he1, he2] at this
  have d13 : e1 ≠ -e1 := by
    intro h; have := congrArg (fun v => v 0) h; simp [he1] at this; norm_num at this
  have d23 : e2 ≠ -e1 := by
    intro h; have := congrArg (fun v => v 0) h; simp [he1, he2] at this
  have hnorm : ∀ x ∈ ({e1, e2, -e1} : Finset _), ‖x‖ = 1 := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcl : closest ({e1, e2, -e1} : Finset _) 0 = {e1, e2, -e1} := by
    unfold closest
    apply Finset.filter_true_of_mem
    intro x hx x' hx'
    simp [hnorm x hx, hnorm x' hx']
  have hcard : ({e1, e2, -e1} : Finset (EuclideanSpace ℝ (Fin 2))).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair d23]
    simp [d12, d13]
  refine ⟨{e1, e2, -e1}, 1, 0, hnorm, ?_, ?_⟩
  · unfold nstar; rw [hcl, hcard]
  · intro h
    have := congrArg (fun v => v 1) h
    unfold Astar bar at this
    rw [hcl, hcard] at this
    rw [Finset.sum_insert (by simp [d12, d13]), Finset.sum_pair d23] at this
    rw [Finset.sum_insert (by simp [d12, d13]), Finset.sum_pair d23] at this
    simp [he1, he2, PiLp.inner_apply] at this
    norm_num at this

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_01537.main := by
  refine ⟨?_, OMA.part2⟩
  intro E _ _ S r y hS hn
  unfold Astar
  rw [OMA.part1 (closest S y) r (fun x hx => hS x (Finset.filter_subset _ _ hx)) hn, smul_zero]
