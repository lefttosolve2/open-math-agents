import OMAStatements.S_mo_366285

-- Problem: Minimizing an f-divergence and Jeffrey's Rule
-- Upstream: formal-conjectures statements/mo-366285.lean:0 (declaration OMA.S_mo_366285.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Refutation with `n = 2` and the discrete divergence `D q p = 0` if `q = p`, else `1`.
It is nonnegative and vanishes on the diagonal. It agrees with Jeffrey's rule: on `Fin 2` a
partition is either a single cell (then the Jeffrey posterior is `p` itself, the unique zero of
`D · p`) or two singletons (then the constraint already pins `q` to the posterior).
It is not an f-divergence: with `p = (1/2, 1/2)` and `q = (a, 1 - a)`, `a ≠ 1/2`, the form
would give `f (2a) + f (2 - 2a) = 2`, so `f (5/4) + f (3/4) = 2` and `f (3/2) + f (1/2) = 2`,
while convexity with `f 1 = 0` gives `f (5/4) ≤ f (3/2) / 2` and `f (3/4) ≤ f (1/2) / 2`,
forcing `2 ≤ 1`.
-/

open Finset OMA.S_mo_366285 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366285.main) := by
  classical
  intro H
  let D : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun q p => if q = p then 0 else 1
  have hD0 : ∀ p q, IsProb p → (∀ x, 0 < p x) → IsProb q → 0 ≤ D q p := by
    intro p q _ _ _
    simp only [D]
    split_ifs <;> norm_num
  have hD1 : ∀ p, IsProb p → (∀ x, 0 < p x) → D p p = 0 := by
    intro p _ _
    simp [D]
  have hJ : AgreesWithJeffrey 2 D := by
    intro m cell hcell p k hp hpos hk q hq hqk
    by_cases hc : cell 0 = cell 1
    · have hall : ∀ i, i = cell 0 := by
        intro i
        obtain ⟨x, rfl⟩ := hcell i
        fin_cases x
        · rfl
        · exact hc.symm
      have hk1 : k (cell 0) = 1 := by
        have h := hk.2
        rw [Finset.sum_eq_single (cell 0) (fun b _ hb => absurd (hall b) hb) (by simp)] at h
        exact h
      have hjp : jeffrey cell p k = p := by
        funext x
        have hfil : univ.filter (fun y => cell y = cell x) = univ := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          rw [hall (cell y), hall (cell x)]
        simp only [jeffrey, hfil, hp.2, div_one]
        rw [hall (cell x), hk1, mul_one]
      rw [hjp]
      refine ⟨hD0 p q hp hpos hq |>.trans' (by simp [D]), fun h => ?_⟩
      by_contra hne
      simp only [D, if_neg hne, if_pos rfl] at h
      norm_num at h
    · have hq_eq : q = jeffrey cell p k := by
        funext x
        have hfil : univ.filter (fun y => cell y = cell x) = {x} := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro h
            by_contra hyx
            apply hc
            fin_cases x <;> fin_cases y <;> simp_all
          · rintro rfl
            rfl
        have h1 := hqk (cell x)
        rw [hfil, Finset.sum_singleton] at h1
        simp only [jeffrey, hfil, Finset.sum_singleton]
        rw [← h1]
        field_simp [(hpos x).ne']
      rw [← hq_eq]
      exact ⟨le_refl _, fun _ => rfl⟩
  obtain ⟨f, hconv, hf1, hfD⟩ := H 2 D hD0 hD1 hJ
  let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hp : IsProb p := by
    refine ⟨?_, ?_⟩
    · intro x; fin_cases x <;> simp [p]
    · simp [p, Fin.sum_univ_two]; norm_num
  have hppos : ∀ x, 0 < p x := by
    intro x; fin_cases x <;> simp [p]
  have key : ∀ a : ℝ, 0 < a → a < 1 → a ≠ 1 / 2 → f (2 * a) + f (2 * (1 - a)) = 2 := by
    intro a ha0 ha1 hne
    let q : Fin 2 → ℝ := ![a, 1 - a]
    have hq : IsProb q := by
      refine ⟨?_, ?_⟩
      · intro x; fin_cases x <;> simp [q] <;> linarith
      · simp [q, Fin.sum_univ_two]
    have hqpos : ∀ x, 0 < q x := by
      intro x; fin_cases x <;> simp [q] <;> linarith
    have hqp : q ≠ p := by
      intro h
      have := congrFun h 0
      simp [q, p] at this
      exact hne (by rw [this]; norm_num)
    have h := hfD p q hp hppos hq hqpos
    simp only [D, if_neg hqp, Fin.sum_univ_two, p, q, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] at h
    have e1 : a / (1 / 2) = 2 * a := by field_simp
    have e2 : (1 - a) / (1 / 2) = 2 * (1 - a) := by field_simp
    rw [e1, e2] at h
    linarith
  have k1 := key (5 / 8) (by norm_num) (by norm_num) (by norm_num)
  have k2 := key (3 / 4) (by norm_num) (by norm_num) (by norm_num)
  norm_num at k1 k2
  have c1 := hconv.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (3 / 2 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have c2 := hconv.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (1 / 2 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at c1 c2
  norm_num at c1 c2
  rw [hf1] at c1 c2
  linarith
