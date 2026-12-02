import OMAStatements.S_arxiv_2503_01537
import Mathlib

/-!
With one closest point, `x - x̄ = 0`. With two, `a, b` of equal norm,
`⟨x̄, a - x̄⟩ = (‖a‖² - ‖b‖²)/4 = 0`, and likewise for `b`. For three points: `(1,0), (0,1), (-1,0)`
on the unit circle and `y = 0`, all three are closest and `A_*(0) = (0, 2/27) ≠ 0`.
-/

open OMA.S_arxiv_2503_01537

private lemma part1 (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S : Finset E) (r : ℝ) (y : E)
    (hS : ∀ x ∈ S, ‖x‖ = r) (hn : nstar S y = 1 ∨ nstar S y = 2) : Astar S y = 0 := by
  classical
  unfold nstar at hn
  have hsub : closest S y ⊆ S := Finset.filter_subset _ _
  unfold Astar
  rcases hn with h1 | h2
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
    rw [ha]; simp [bar]
  · obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 h2
    have hna := hS a (hsub (by rw [he]; simp))
    have hnb := hS b (hsub (by rw [he]; simp))
    rw [he, Finset.sum_pair hab]
    have hbar : bar ({a, b} : Finset E) = (1 / 2 : ℝ) • (a + b) := by
      simp [bar, Finset.sum_pair hab, Finset.card_pair hab]
    rw [hbar]
    have hab2 : ‖a‖ ^ 2 = ‖b‖ ^ 2 := by rw [hna, hnb]
    have c1 : inner ℝ ((1 / 2 : ℝ) • (a + b)) (a - (1 / 2 : ℝ) • (a + b)) = 0 := by
      have : a - (1 / 2 : ℝ) • (a + b) = (1 / 2 : ℝ) • (a - b) := by module
      rw [this, real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_right,
        inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm a b,
        hab2]; ring
    have c2 : inner ℝ ((1 / 2 : ℝ) • (a + b)) (b - (1 / 2 : ℝ) • (a + b)) = 0 := by
      have : b - (1 / 2 : ℝ) • (a + b) = (1 / 2 : ℝ) • (b - a) := by module
      rw [this, real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_right,
        inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm a b,
        hab2]; ring
    rw [c1, c2]; simp

abbrev V2 := EuclideanSpace ℝ (Fin 2)

noncomputable def pa : V2 := !₂[1, 0]
noncomputable def pb : V2 := !₂[0, 1]
noncomputable def pc : V2 := !₂[-1, 0]

private lemma norm_pa : ‖pa‖ = 1 := by simp [pa, EuclideanSpace.norm_eq, Fin.sum_univ_two]
private lemma norm_pb : ‖pb‖ = 1 := by simp [pb, EuclideanSpace.norm_eq, Fin.sum_univ_two]
private lemma norm_pc : ‖pc‖ = 1 := by simp [pc, EuclideanSpace.norm_eq, Fin.sum_univ_two]

private lemma part2 : ∃ (S : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ) (y : EuclideanSpace ℝ (Fin 2)),
      (∀ x ∈ S, ‖x‖ = r) ∧ nstar S y = 3 ∧ Astar S y ≠ 0 := by
  classical
  have hab : pa ≠ pb := fun h => by have := congrArg (fun v : V2 => v 0) h; simp [pa, pb] at this
  have hac : pa ≠ pc := fun h => by have := congrArg (fun v : V2 => v 0) h; simp [pa, pc] at this; norm_num at this
  have hbc : pb ≠ pc := fun h => by have := congrArg (fun v : V2 => v 1) h; simp [pb, pc] at this
  set S : Finset V2 := {pa, pb, pc}
  have hS : ∀ x ∈ S, ‖x‖ = 1 := by
    intro x hx; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    exacts [norm_pa, norm_pb, norm_pc]
  have hcl : closest S 0 = S := by
    unfold closest
    apply Finset.filter_true_of_mem
    intro x hx x' hx'
    rw [zero_sub, zero_sub, norm_neg, norm_neg, hS x hx, hS x' hx']
  have hcard : S.card = 3 := by
    simp only [S]
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  refine ⟨S, 1, 0, hS, by rw [nstar, hcl, hcard], ?_⟩
  intro h
  have h1 := congrArg (fun v : V2 => v 1) h
  simp only [Astar, hcl, hcard, bar, S] at h1
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc,
    Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc] at h1
  simp [pa, pb, pc, PiLp.inner_apply, Fin.sum_univ_two] at h1
  norm_num at h1

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_01537.main := by
  exact ⟨part1, part2⟩
