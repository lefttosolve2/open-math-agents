import OMAStatements.S_mo_378391
import Mathlib

noncomputable def P (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, b]

theorem D (a b c d : ℝ) :
    dist (P a b) (P c d) = Real.sqrt ((a - c)^2 + (b - d)^2) := by
  rw [EuclideanSpace.dist_eq]
  simp [P, Fin.sum_univ_two, Real.dist_eq, sq_abs]

theorem OMA.key (p : Fin 4 → EuclideanSpace ℝ (Fin 2)) (S : Finset (Fin 4 × Fin 4))
    (hS1 : ∀ e ∈ S, e.1 < e.2)
    (hS3 : ∀ q : Fin 4 → EuclideanSpace ℝ (Fin 2),
        (∀ e ∈ S, dist (q e.1) (q e.2) = dist (p e.1) (p e.2)) →
        ∀ i j, dist (q i) (q j) = dist (p i) (p j))
    (a b : Fin 4) (habS : (a, b) ∉ S) (q : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (hq : ∀ i j : Fin 4, i < j → (i, j) ≠ (a, b) → dist (q i) (q j) = dist (p i) (p j))
    (hne : dist (q a) (q b) ≠ dist (p a) (p b)) : False := by
  apply hne
  apply hS3 q _ a b
  intro e he
  apply hq e.1 e.2 (hS1 e he)
  intro h
  apply habS
  rw [← h]
  exact he

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_378391.main) := by
  intro h
  obtain ⟨S, hS1, hS2, hS3⟩ := h 4 (by norm_num)
    ![P 0 0, P 1 0, P 0 1, P 1 1]
  have hT : ∃ a b : Fin 4, a < b ∧ (a, b) ∉ S := by
    by_contra hc
    push Not at hc
    have hsub : (Finset.univ.filter (fun e : Fin 4 × Fin 4 => e.1 < e.2)) ⊆ S := by
      intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact hc e.1 e.2 he
    have h1 := Finset.card_le_card hsub
    have h6 : (Finset.univ.filter (fun e : Fin 4 × Fin 4 => e.1 < e.2)).card = 6 := by decide
    omega
  obtain ⟨a, b, hab, habS⟩ := hT
  have K := OMA.key _ S hS1 hS3
  fin_cases a <;> fin_cases b <;> simp at hab <;> [refine K _ _ habS ![P 0 2, P 1 0, P 0 1, P 1 1] ?_ ?_; refine K _ _ habS ![P 2 0, P 1 0, P 0 1, P 1 1] ?_ ?_; refine K _ _ habS ![P 1 1, P 1 0, P 0 1, P 1 1] ?_ ?_; refine K _ _ habS ![P 0 0, P 0 1, P 0 1, P 1 1] ?_ ?_; refine K _ _ habS ![P 0 0, P (-1) 0, P 0 1, P 1 1] ?_ ?_; refine K _ _ habS ![P 0 0, P 1 0, P 0 (-1), P 1 1] ?_ ?_]
  all_goals first
    | (intro i j hij hne; fin_cases i <;> fin_cases j <;> first
        | exact absurd hij (by decide) | exact absurd rfl hne | (simp [D]; done) | (simp [D]; norm_num))
    | (simp [D]; done) | (simp [D]; exact (Real.sqrt_pos.mpr (by norm_num)).ne) | (simp [D]; norm_num; done)
