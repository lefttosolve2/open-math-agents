import OMAStatements.S_mo_159561

open OMA.S_mo_159561 Finset

theorem OMA.solution : type_of% @OMA.S_mo_159561.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro m n A b
    constructor
    · rintro ⟨z, hz⟩
      let v : Fin n → Bool := fun i => decide (z i = 1)
      refine ⟨v, ?_⟩
      have h (i : Fin n) : vertex v i = (z i : ℝ) := by
        have h0 : 0 ≤ z i := by
          have h : (0 : ℝ) ≤ z i := (hz.1 i).1
          exact_mod_cast h
        have h1 : z i ≤ 1 := by
          have h : (z i : ℝ) ≤ 1 := (hz.1 i).2
          exact_mod_cast h
        have hz' : z i = 0 ∨ z i = 1 := by omega
        rcases hz' with hz' | hz' <;> simp [vertex, v, hz']
      rwa [show vertex v = (fun i => (z i : ℝ)) from funext h]
    · rintro ⟨v, hv⟩
      refine ⟨fun i => if v i then 1 else 0, ?_⟩
      convert hv using 1
      funext i
      cases hv : v i <;> norm_num [vertex, hv]
  · intro m n clauses
    let coef (j : Fin m) (i : Fin n) : ℤ :=
      (if (i, true) ∈ clauses j then 1 else 0) -
        (if (i, false) ∈ clauses j then 1 else 0)
    let rhs (j : Fin m) : ℤ := 1 - ∑ i : Fin n, if (i, false) ∈ clauses j then 1 else 0
    refine ⟨coef, rhs, ?_⟩
    intro v
    have hcube : ∀ i, vertex v i ∈ Set.Icc 0 1 := by
      intro i
      cases hv : v i <;> norm_num [vertex, hv]
    simp only [feasible, hcube, implies_true, true_and]
    refine forall_congr' fun j => ?_
    let score (i : Fin n) : ℝ := if (i, v i) ∈ clauses j then 1 else 0
    have hp (i : Fin n) : score i =
        (coef j i : ℝ) * vertex v i + (if (i, false) ∈ clauses j then 1 else 0) := by
      cases hv : v i <;> simp [score, coef, vertex, hv, Int.cast_ite]
    have he : (1 : ℝ) ≤ ∑ i, score i ↔ (rhs j : ℝ) ≤ ∑ i, (coef j i : ℝ) * vertex v i := by
      simp only [hp, sum_add_distrib, rhs, Int.cast_sub, Int.cast_one, Int.cast_sum, Int.cast_ite,
        Int.cast_zero]
      constructor <;> intro h <;> linarith
    rw [← he]
    constructor
    · intro hh
      by_contra! hn
      have hz : ∀ i, score i = 0 := fun i => if_neg fun hi => hn (i, v i) hi rfl
      have : (1 : ℝ) ≤ 0 := by simpa only [hz, sum_const_zero] using hh
      norm_num at this
    · rintro ⟨⟨i, e⟩, hcl, heq⟩
      change v i = e at heq
      subst e
      have hi : score i = 1 := if_pos hcl
      rw [← hi]
      exact single_le_sum (f := score) (fun k _ => by dsimp [score]; split <;> norm_num) (mem_univ i)
  · let A : Matrix (Fin 2) (Fin 1) ℤ := !![2; -2]
    let b : Fin 2 → ℤ := ![1, -1]
    refine ⟨A, b, ⟨0, 0, rfl⟩, ⟨fun _ => 1 / 2, ?_⟩, ?_⟩
    · constructor
      · intro i
        norm_num
      · intro j
        fin_cases j <;> norm_num [A, b, Fin.sum_univ_one]
    · rintro ⟨z, hz⟩
      have hp := hz.2 0
      have hm := hz.2 1
      norm_num [A, b, Fin.sum_univ_one] at hp hm
      have he : 2 * (z 0 : ℝ) = 1 := by linarith
      have hi : 2 * z 0 = 1 := by exact_mod_cast he
      omega
