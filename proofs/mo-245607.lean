import OMAStatements.S_mo_245607

-- Problem: The function space defined by deep neural nets
-- Upstream: formal-conjectures statements/mo-245607.lean:0 (declaration OMA.S_mo_245607.main)
-- Credit: @meat-daemon-404 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_245607

private lemma natDegree_sum_le_of_forall {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ)
    (d : ℕ) (h : ∀ i ∈ s, (f i).natDegree ≤ d) :
    (∑ i ∈ s, f i).natDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (h a (Finset.mem_insert_self a s))
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))))

private lemma output_is_poly : ∀ {n : ℕ} (w : Weights n),
    ∃ p : Polynomial ℝ, p.natDegree ≤ 2 ^ n ∧ ∀ x, output w x = p.eval x
  | 0, .base a b => by
    refine ⟨Polynomial.C a * Polynomial.X + Polynomial.C b, ?_, ?_⟩
    · calc (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree
          ≤ max (Polynomial.C a * Polynomial.X).natDegree (Polynomial.C b).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ ≤ max 1 0 := by
            apply max_le_max
            · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
            · simp
        _ = 2 ^ 0 := by norm_num
    · intro x; simp [output]
  | n + 1, .layer sub w b c d => by
    choose ps hdeg heval using fun j : Fin 3 => output_is_poly (sub j)
    let q : Fin 4 → Polynomial ℝ := fun i =>
      Polynomial.C (b i) + ∑ j : Fin 3, Polynomial.C (w i j) * ps j
    let P : Polynomial ℝ := Polynomial.C d + ∑ i : Fin 4, Polynomial.C (c i) * (q i) ^ 2
    refine ⟨P, ?_, ?_⟩
    · have hq_deg : ∀ i : Fin 4, (q i).natDegree ≤ 2 ^ n := by
        intro i
        refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
        refine natDegree_sum_le_of_forall _ _ _ ?_
        intro j _
        exact (Polynomial.natDegree_C_mul_le _ _).trans (hdeg j)
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      refine natDegree_sum_le_of_forall _ _ _ ?_
      intro i _
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      calc ((q i) ^ 2).natDegree ≤ 2 * (q i).natDegree := Polynomial.natDegree_pow_le
        _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 (hq_deg i)
        _ = 2 ^ (n + 1) := by ring
    · intro x
      simp only [P, q, output, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_pow, heval]

private lemma eval_eq_sum_range (p : Polynomial ℝ) (N : ℕ) (hN : p.natDegree < N) (x : ℝ) :
    p.eval x = ∑ k ∈ Finset.range N, p.coeff k * x ^ k := by
  rw [Polynomial.eval_eq_sum_range' hN]

private lemma poly_is_output : ∀ (n : ℕ) (p : Polynomial ℝ),
    p.natDegree ≤ 2 ^ n → ∃ w : Weights n, ∀ x, output w x = p.eval x
  | 0, p, hdeg => by
    refine ⟨.base (p.coeff 1) (p.coeff 0), ?_⟩
    intro x
    have h1 : p.natDegree < 2 := by
      have : p.natDegree ≤ 1 := by simpa using hdeg
      omega
    rw [eval_eq_sum_range p 2 h1 x]
    simp [Finset.sum_range_succ, output, add_comm]
  | n + 1, p, hdeg => by
    let m := 2 ^ n
    let q : Polynomial ℝ := ∑ k ∈ Finset.range (m + 1), Polynomial.C (p.coeff (k + m)) * Polynomial.X ^ k
    let r : Polynomial ℝ := ∑ k ∈ Finset.range m, Polynomial.C (p.coeff k) * Polynomial.X ^ k
    have hxm_deg : (Polynomial.X ^ m : Polynomial ℝ).natDegree ≤ m := by
      exact Polynomial.natDegree_X_pow_le m
    have hq_deg : q.natDegree ≤ m := by
      refine natDegree_sum_le_of_forall _ _ _ ?_
      intro k hk
      exact (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_X_pow_le k).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    have hr_deg : r.natDegree ≤ m := by
      refine natDegree_sum_le_of_forall _ _ _ ?_
      intro k hk
      exact (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_X_pow_le k).trans (Nat.le_of_lt (Finset.mem_range.mp hk)))
    obtain ⟨wX, hwX⟩ := poly_is_output n (Polynomial.X ^ m) hxm_deg
    obtain ⟨wq, hwq⟩ := poly_is_output n q hq_deg
    obtain ⟨wr, hwr⟩ := poly_is_output n r hr_deg
    let sub : Fin 3 → Weights n := fun j =>
      match j with
      | ⟨0, _⟩ => wX
      | ⟨1, _⟩ => wq
      | ⟨2, _⟩ => wr
    let w : Fin 4 → Fin 3 → ℝ := fun i j =>
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨1, _⟩ => 1  | ⟨0, _⟩, ⟨2, _⟩ => 0
      | ⟨1, _⟩, ⟨0, _⟩ => 1 | ⟨1, _⟩, ⟨1, _⟩ => -1 | ⟨1, _⟩, ⟨2, _⟩ => 0
      | ⟨2, _⟩, ⟨0, _⟩ => 0 | ⟨2, _⟩, ⟨1, _⟩ => 0  | ⟨2, _⟩, ⟨2, _⟩ => 1
      | ⟨3, _⟩, ⟨0, _⟩ => 0 | ⟨3, _⟩, ⟨1, _⟩ => 0  | ⟨3, _⟩, ⟨2, _⟩ => -1
    let b : Fin 4 → ℝ := fun i =>
      match i with
      | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 1
    let c : Fin 4 → ℝ := fun i =>
      match i with
      | ⟨0, _⟩ => 1 / 4 | ⟨1, _⟩ => -1 / 4 | ⟨2, _⟩ => 1 / 4 | ⟨3, _⟩ => -1 / 4
    refine ⟨.layer sub w b c 0, ?_⟩
    intro x
    have hp_lt : p.natDegree < m + (m + 1) := by
      have : 2 ^ (n + 1) = m + m := by dsimp [m]; ring
      omega
    have hp_split : p.eval x = q.eval x * x ^ m + r.eval x := by
      rw [eval_eq_sum_range p (m + (m + 1)) hp_lt x, Finset.sum_range_add]
      have hr_eval : r.eval x = ∑ k ∈ Finset.range m, p.coeff k * x ^ k := by
        simp [r, Polynomial.eval_finsetSum]
      have hq_eval : q.eval x * x ^ m = ∑ k ∈ Finset.range (m + 1), p.coeff (m + k) * x ^ (m + k) := by
        simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro k _
        rw [add_comm m k, pow_add]
        ring
      rw [hr_eval, hq_eval, add_comm]
    rw [hp_split]
    simp only [output, Fin.sum_univ_four, Fin.sum_univ_three, Fin.isValue]
    change 0 +
      ((1 / 4 : ℝ) * (0 + (1 * output wX x + 1 * output wq x + 0 * output wr x)) ^ 2 +
       (-1 / 4 : ℝ) * (0 + (1 * output wX x + -1 * output wq x + 0 * output wr x)) ^ 2 +
       (1 / 4 : ℝ) * (1 + (0 * output wX x + 0 * output wq x + 1 * output wr x)) ^ 2 +
       (-1 / 4 : ℝ) * (1 + (0 * output wX x + 0 * output wq x + -1 * output wr x)) ^ 2) =
      q.eval x * x ^ m + r.eval x
    rw [hwX x, hwq x, hwr x]
    simp only [Polynomial.eval_pow, Polynomial.eval_X]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_245607.main := by
  intro n f
  constructor
  · rintro ⟨w, rfl⟩
    exact output_is_poly w
  · rintro ⟨p, hdeg, hf⟩
    obtain ⟨w, hw⟩ := poly_is_output n p hdeg
    exact ⟨w, funext fun x => (hw x).trans (hf x).symm⟩
