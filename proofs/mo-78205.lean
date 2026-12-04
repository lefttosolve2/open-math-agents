import OMAStatements.S_mo_78205

-- Problem: mo-78205
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_78205.main := by
  intro n x u hx hu
  have key : ∀ (a c : Fin (n+1) → ℝ) (i : Fin (n+1)),
      ∑ j, a j * (OMA.S_mo_78205.axis x i j - c j)^2
        = a i * x i^2 - 2 * (a i * c i) * x i + ∑ j, a j * c j^2 := by
    intro a c i
    have e : ∀ j, a j * (OMA.S_mo_78205.axis x i j - c j)^2
        = (if j = i then a i * x i^2 - 2*(a i * c i) * x i else 0) + a j * c j^2 := by
      intro j
      unfold OMA.S_mo_78205.axis
      split_ifs with h
      · subst h
        ring
      · ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  constructor
  · rintro ⟨a, c, t, r, hr, ha, h⟩
    refine ⟨a, fun j => -(a j * c j), t, r - ∑ j, a j * c j^2, ha,
      fun i => ⟨(h i).1, ?_, fun j => ?_⟩⟩
    · have h1 := (h i).2.1
      rw [key] at h1
      show a i * x i ^ 2 + 2 * (-(a i * c i)) * x i = _
      linarith
    · have h1 := (h i).2.2 j
      show a j * OMA.S_mo_78205.axis x i j + -(a j * c j) = t i * u i j
      linarith
  · rintro ⟨a, b, t, s, ha, h⟩
    obtain ⟨c, hac⟩ : ∃ c : Fin (n+1) → ℝ, ∀ j, a j * c j = -b j :=
      ⟨fun j => -(b j / a j), fun j => by
        have := (ha j).ne'
        field_simp⟩
    have hsum : ∀ i, ∑ j, a j * (OMA.S_mo_78205.axis x i j - c j)^2 = s + ∑ j, a j * c j^2 := by
      intro i
      rw [key, hac]
      have h1 := (h i).2.1
      linarith
    have hcomp : ∀ i j, a j * (OMA.S_mo_78205.axis x i j - c j) = t i * u i j := by
      intro i j
      have h1 := (h i).2.2 j
      rw [mul_sub, hac]
      linarith
    refine ⟨a, c, t, s + ∑ j, a j * c j^2, ?_, ha, fun i => ⟨(h i).1, hsum i, hcomp i⟩⟩
    rw [← hsum 0]
    have hnn : ∀ j, 0 ≤ a j * (OMA.S_mo_78205.axis x 0 j - c j)^2 :=
      fun j => mul_nonneg (ha j).le (sq_nonneg _)
    rcases (Finset.sum_nonneg (fun j _ => hnn j)).lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).1 h1.symm
      have hu0 : ∀ j, u 0 j = 0 := by
        intro j
        have h2 := hz j (Finset.mem_univ j)
        have h3 : OMA.S_mo_78205.axis x 0 j - c j = 0 := by
          rcases mul_eq_zero.1 h2 with h4 | h4
          · exact absurd h4 (ha j).ne'
          · exact pow_eq_zero_iff (two_ne_zero) |>.1 h4
        have h5 := hcomp 0 j
        rw [h3, mul_zero] at h5
        rcases mul_eq_zero.1 h5.symm with h6 | h6
        · exact absurd h6 (h 0).1.ne'
        · exact h6
      have h7 := hu 0
      simp [hu0] at h7
