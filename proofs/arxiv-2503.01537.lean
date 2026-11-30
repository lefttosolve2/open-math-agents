import OMAStatements.S_arxiv_2503_01537

open OMA.S_arxiv_2503_01537

namespace OMA.P_arxiv_2503_01537

theorem part1 (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S : Finset E) (r : ℝ) (y : E)
    (hS : ∀ x ∈ S, ‖x‖ = r) (h : nstar S y = 1 ∨ nstar S y = 2) : Astar S y = 0 := by
  classical
  unfold nstar at h
  unfold Astar
  set T := closest S y with hT
  have hTS : T ⊆ S := Finset.filter_subset _ _
  rcases h with h | h
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
    have hb : bar T = a := by
      simp [bar, ha]
    rw [hb, ha]
    simp
  · obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp h
    have hna : ‖a‖ = r := hS a (hTS (by rw [he]; simp))
    have hnb : ‖b‖ = r := hS b (hTS (by rw [he]; simp))
    have hb : bar T = (1/2 : ℝ) • (a + b) := by
      simp only [bar, he, Finset.sum_pair hab, Finset.card_pair hab]
      norm_num
    rw [hb, he, Finset.sum_pair hab]
    have k1 : inner ℝ ((1/2 : ℝ) • (a + b)) (a - (1/2 : ℝ) • (a + b)) = 0 := by
      have : a - (1/2 : ℝ) • (a + b) = (1/2 : ℝ) • (a - b) := by
        rw [smul_sub, smul_add]; abel_nf; module
      rw [this, real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_right,
        inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hna, hnb,
        real_inner_comm a b]
      ring
    have k2 : inner ℝ ((1/2 : ℝ) • (a + b)) (b - (1/2 : ℝ) • (a + b)) = 0 := by
      have : b - (1/2 : ℝ) • (a + b) = (1/2 : ℝ) • (b - a) := by
        module
      rw [this, real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_right,
        inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hna, hnb,
        real_inner_comm a b]
      ring
    rw [k1, k2]
    simp

theorem part2 : ∃ (S : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ) (y : EuclideanSpace ℝ (Fin 2)),
      (∀ x ∈ S, ‖x‖ = r) ∧ nstar S y = 3 ∧ Astar S y ≠ 0 := by
  set a : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 with ha
  set b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1 with hb
  have hab : a ≠ b := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    simp [ha, hb] at this
  have ha' : a ≠ -a := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    simp [ha] at this
    norm_num at this
  have hb' : b ≠ -a := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    simp [ha, hb] at this
  have hnorm : ∀ x ∈ ({a, b, -a} : Finset (EuclideanSpace ℝ (Fin 2))), ‖x‖ = 1 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [ha, hb]
  have hcl : closest ({a, b, -a} : Finset (EuclideanSpace ℝ (Fin 2))) 0 = {a, b, -a} := by
    unfold closest
    apply Finset.filter_true_of_mem
    intro x hx x' hx'
    simp only [zero_sub, norm_neg]
    rw [hnorm x hx, hnorm x' hx']
  refine ⟨{a, b, -a}, 1, 0, hnorm, ?_, ?_⟩
  · unfold nstar
    rw [hcl]
    rw [Finset.card_insert_of_notMem, Finset.card_pair hb']
    simp [hab, ha']
  · unfold Astar
    rw [hcl]
    have hcard : ({a, b, -a} : Finset (EuclideanSpace ℝ (Fin 2))).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hb']
      simp [hab, ha']
    have hbar : bar ({a, b, -a} : Finset (EuclideanSpace ℝ (Fin 2))) = (1/3 : ℝ) • b := by
      unfold bar
      rw [hcard, Finset.sum_insert (by simp [hab, ha']), Finset.sum_pair hb']
      norm_num
    rw [hbar, hcard, Finset.sum_insert (by simp [hab, ha']), Finset.sum_pair hb']
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    simp [ha, hb, real_inner_smul_left, EuclideanSpace.inner_single_left] at this
    norm_num at this

end OMA.P_arxiv_2503_01537

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_01537.main :=
  ⟨fun E _ _ S r y hS h => OMA.P_arxiv_2503_01537.part1 E S r y hS h, OMA.P_arxiv_2503_01537.part2⟩
