import OMAStatements.S_mo_141027

open Polynomial

open OMA.S_mo_141027

private lemma df_some (a b : ℂ) :
    (fibre a (some b)).derivative = C 3 * (X ^ 2 - C a) := by
  simp [fibre, derivative_sub, derivative_mul, derivative_pow]
  ring

private lemma df_none (a : ℂ) : (fibre a none).derivative = C 3 * X ^ 2 := by
  simp [fibre, derivative_pow]

private lemma df_ne (a : ℂ) (b : Option ℂ) : (fibre a b).derivative ≠ 0 := by
  cases b with
  | none => rw [df_none]; simp
  | some b =>
    rw [df_some]
    have h : (X ^ 2 - C a : ℂ[X]) ≠ 0 := by
      intro e
      have hc := congrArg (fun p : ℂ[X] => p.coeff 2) e
      norm_num [coeff_X_pow] at hc
    exact mul_ne_zero (by simp) h

private lemma fibre_ne (a : ℂ) (b : Option ℂ) : fibre a b ≠ 0 := by
  intro e
  exact df_ne a b (by simp [e])

private lemma bound_one (a : ℂ) (b : Option ℂ) : conductorBound a b 1 := by
  intro x hx
  have hm := (rootMultiplicity_pos (fibre_ne a b)).2 hx
  rw [derivative_rootMultiplicity_of_root_of_mem_nonZeroDivisors hx
    (mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr hm.ne'))]
  simp

private lemma not_bound_zero (a : ℂ) (b : Option ℂ) :
    ¬ conductorBound a b 0 ↔
      ∃ x : ℂ, (fibre a b).IsRoot x ∧ (fibre a b).derivative.IsRoot x := by
  simp only [conductorBound, zero_mul, Nat.le_zero, not_forall]
  simp only [← Nat.pos_iff_ne_zero, rootMultiplicity_pos (df_ne a b), exists_prop]

private lemma none_bad (a : ℂ) : ¬ conductorBound a none 0 := by
  rw [not_bound_zero]
  exact ⟨0, by simp [fibre, IsRoot], by simp [df_none, IsRoot]⟩

private lemma some_bad (a b : ℂ) :
    ¬ conductorBound a (some b) 0 ↔ ∃ x : ℂ, x ^ 2 = a ∧ b = -2 * x ^ 3 := by
  rw [not_bound_zero]
  constructor
  · rintro ⟨x, hx, hd⟩
    simp [df_some, IsRoot, sub_eq_zero] at hd
    refine ⟨x, hd, ?_⟩
    simp [fibre, IsRoot] at hx
    rw [← hd] at hx
    linear_combination -hx
  · rintro ⟨x, ha, rfl⟩
    refine ⟨x, ?_, ?_⟩
    · simp [fibre, IsRoot, ← ha]
      ring
    · simp [df_some, IsRoot, ha]


private lemma zero_total : conductorTotal 0 = 2 := by
  classical
  have hs : {b : Option ℂ | ¬ conductorBound 0 b 0} = {none, some 0} := by
    ext b
    cases b with
    | none => simp [none_bad]
    | some b =>
      simp only [Set.mem_ofPred_eq, some_bad, Set.mem_insert_iff, Set.mem_singleton_iff,
        reduceCtorEq, false_or, Option.some.injEq]
      constructor
      · rintro ⟨x, hx, rfl⟩
        simp [(pow_eq_zero_iff (by decide : 2 ≠ 0)).1 hx]
      · rintro rfl
        exact ⟨0, by norm_num, by norm_num⟩
  rw [conductorTotal, hs]
  exact Set.encard_pair (by simp)

private lemma nonzero_total (a : ℂ) (ha : a ≠ 0) : conductorTotal a = 3 := by
  classical
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 2)
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz; exact ha hz.symm
  have hvalues (b : ℂ) : (¬ conductorBound a (some b) 0) ↔
      b = -2 * z ^ 3 ∨ b = 2 * z ^ 3 := by
    rw [some_bad]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h : (x - z) * (x + z) = 0 := by linear_combination hx - hz
      rcases mul_eq_zero.mp h with h | h
      · left
        rw [sub_eq_zero.mp h]
      · right
        have hxz : x = -z := eq_neg_of_add_eq_zero_left h
        rw [hxz]
        ring
    · rintro (rfl | rfl)
      · exact ⟨z, hz, rfl⟩
      · exact ⟨-z, by simpa using hz, by ring⟩
  have hs : {b : Option ℂ | ¬ conductorBound a b 0} =
      {none, some (-2 * z ^ 3), some (2 * z ^ 3)} := by
    ext b
    cases b with
    | none => simp [none_bad]
    | some b => simp [hvalues]
  have hne : some (-2 * z ^ 3) ≠ some (2 * z ^ 3) := by
    intro h
    have hdiff : (-4 : ℂ) * z ^ 3 = 0 := by linear_combination Option.some.inj h
    exact (mul_ne_zero (by norm_num) (pow_ne_zero 3 hz0)) hdiff
  rw [conductorTotal, hs, Set.encard_insert_of_notMem (by simp), Set.encard_pair hne]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_141027.main := by
  refine ⟨bound_one, zero_total, nonzero_total, ?_⟩
  intro p hp
  have hp' : p ≠ 0 := by intro h; simp [h] at hp
  obtain ⟨a, ha⟩ := ((finite_setOfPred_isRoot hp').insert 0).exists_notMem
  have ha' : a ≠ 0 ∧ ¬ p.IsRoot a := by simpa using ha
  exact ⟨a, ha'.2, by rw [nonzero_total a ha'.1]; decide⟩

