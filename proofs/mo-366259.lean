import OMAStatements.S_mo_366259

open OMA.S_mo_366259

lemma mo366259_int_step {n : ℕ} (u : (Fin n → ℝ) → ℝ)
    (hper : ∀ x k, u (x + Pi.single k 1) = u x) (i : Fin n) (x : Fin n → ℝ) (k : ℤ) :
    u (x + (k : ℝ) • Pi.single i 1) = u x := by
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ m ih =>
    have h1 : x + ((m + 1 : ℤ) : ℝ) • (Pi.single i 1 : Fin n → ℝ)
        = (x + (m : ℝ) • Pi.single i 1) + Pi.single i 1 := by
      push_cast; module
    have := ih x
    push_cast at this
    rw [h1, hper]
    exact this
  | pred m ih =>
    have h1 : x + ((-(m : ℤ) - 1 : ℤ) : ℝ) • (Pi.single i 1 : Fin n → ℝ)
        = (x + ((-(m : ℤ) : ℤ) : ℝ) • Pi.single i 1) + (-1 : ℝ) • Pi.single i 1 := by
      push_cast; module
    have h2 := hper ((x + ((-(m : ℤ) : ℤ) : ℝ) • Pi.single i 1) + (-1 : ℝ) • Pi.single i 1) i
    have h3 : (x + ((-(m : ℤ) : ℤ) : ℝ) • Pi.single i 1) + (-1 : ℝ) • Pi.single i 1
        + Pi.single i 1 = x + ((-(m : ℤ) : ℤ) : ℝ) • Pi.single i 1 := by
      module
    rw [h3] at h2
    rw [h1, ← h2]
    exact ih x

lemma mo366259_int_vec {n : ℕ} (u : (Fin n → ℝ) → ℝ)
    (hper : ∀ x k, u (x + Pi.single k 1) = u x) (m : Fin n → ℤ) (s : Finset (Fin n))
    (y : Fin n → ℝ) :
    u (y + ∑ i ∈ s, (m i : ℝ) • (Pi.single i 1 : Fin n → ℝ)) = u y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, ← add_assoc, add_comm y, add_assoc, ← ih]
    have := mo366259_int_step u hper j (y + ∑ i ∈ s, (m i : ℝ) • (Pi.single i 1 : Fin n → ℝ)) (m j)
    rw [← this]
    congr 1
    abel

lemma mo366259_max {n : ℕ} (u : (Fin n → ℝ) → ℝ) (hu : Continuous u)
    (hper : ∀ x k, u (x + Pi.single k 1) = u x) :
    ∃ x0, ∀ x, u x ≤ u x0 := by
  have hK : IsCompact (Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have hne : (Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1)).Nonempty :=
    ⟨0, fun i _ => ⟨le_refl _, zero_le_one⟩⟩
  obtain ⟨x0, hx0, hmax⟩ := hK.exists_isMaxOn hne hu.continuousOn
  refine ⟨x0, fun x => ?_⟩
  have hfr : (fun i => Int.fract (x i)) ∈ Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1) :=
    fun i _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hx : x = (fun i => Int.fract (x i)) +
      ∑ i, ((⌊x i⌋ : ℤ) : ℝ) • (Pi.single i 1 : Fin n → ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, Int.fract_add_floor]
  have hux : u x = u (fun i => Int.fract (x i)) := by
    conv_lhs => rw [hx]
    exact mo366259_int_vec u hper (fun i => ⌊x i⌋) Finset.univ _
  rw [hux]
  exact hmax hfr

theorem OMA.solution : type_of% @OMA.S_mo_366259.main := by
  intro n lam Lam _ _ a b c f _ _ _ _ _ _ _ _ _ _ hfpos hc0 ⟨u, hu, hper, hsol⟩
  obtain ⟨x0, hx0⟩ := mo366259_max u hu.continuous hper
  have hlm : IsLocalMax u x0 := Filter.Eventually.of_forall hx0
  have hd : fderiv ℝ u x0 = 0 := hlm.fderiv_eq_zero
  have := hsol x0
  rw [hd, hc0 x0] at this
  simp at this
  exact absurd this.symm (hfpos x0).ne'
