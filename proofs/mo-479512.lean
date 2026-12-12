import OMAStatements.S_mo_479512

open OMA.S_mo_479512
open scoped Distributions BoundedContinuousFunction

namespace CurrentIncidence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

private theorem attained_le {T : Current E k} (hT : FiniteMass T)
    (ω : TestForm E k) (hω : ∀ x, ‖ω x‖ ≤ 1) : |T ω| ≤ mass T :=
  le_csSup hT ⟨⟨ω, hω⟩, rfl⟩

private theorem zero_mem (T : Current E k) : 0 ∈ unitValues T :=
  ⟨⟨0, by simp⟩, by simp⟩

private theorem bounds_mass {T : Current E k} {c : ℝ}
    (h : ∀ ω : TestForm E k, (∀ x, ‖ω x‖ ≤ 1) → |T ω| ≤ c) :
    FiniteMass T ∧ mass T ≤ c := by
  have hu : c ∈ upperBounds (unitValues T) := by
    rintro _ ⟨⟨ω, hω⟩, rfl⟩
    exact h ω hω
  exact ⟨⟨c, hu⟩, csSup_le ⟨0, zero_mem T⟩ hu⟩

private theorem finite_add {S T : Current E k} (hS : FiniteMass S) (hT : FiniteMass T) :
    FiniteMass (S + T) :=
  (bounds_mass (c := mass S + mass T) (fun ω hω => by
    change |S ω + T ω| ≤ mass S + mass T
    exact (abs_add_le _ _).trans (add_le_add (attained_le hS ω hω) (attained_le hT ω hω)))).1

private theorem finite_neg {T : Current E k} (hT : FiniteMass T) : FiniteMass (-T) :=
  (bounds_mass (c := mass T) (fun ω hω => by
    simpa only [neg_apply, abs_neg] using attained_le hT ω hω)).1

private theorem mass_neg (T : Current E k) : mass (-T) = mass T := by
  simp [mass, unitValues]

private theorem sign_reversal (σ : Current E (k + 1)) (τ : Current E k) :
    incidence σ (-τ) = -incidence σ τ ∧ incidence (-σ) τ = -incidence σ τ := by
  have hb : boundary (-σ) = -boundary σ := by
    ext ω
    rfl
  constructor
  · simp only [incidence, ← sub_eq_add_neg, sub_neg_eq_add]
    rw [← neg_sub, Real.sign_neg]
  · rw [incidence, hb, show -boundary σ + τ = -(boundary σ - τ) by abel,
      show -boundary σ - τ = -(boundary σ + τ) by abel, mass_neg, mass_neg,
      ← neg_sub, Real.sign_neg, incidence]

private theorem sign_scalar (c m : ℝ) (hm : 0 < m) :
    Real.sign ((|c+1| - |c-1|) * m) = Real.sign c := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [Real.sign_of_neg hc]
    apply Real.sign_of_neg (mul_neg_of_neg_of_pos ?_ hm)
    rw [abs_of_neg (show c - 1 < 0 by linarith)]
    by_cases h : c + 1 < 0
    · rw [abs_of_neg h]; linarith
    · rw [abs_of_nonneg (le_of_not_gt h)]; linarith
  · simp
  · rw [Real.sign_of_pos hc]
    apply Real.sign_of_pos (mul_pos ?_ hm)
    rw [abs_of_pos (show 0 < c + 1 by linarith)]
    by_cases h : c - 1 < 0
    · rw [abs_of_neg h]; linarith
    · rw [abs_of_nonneg (le_of_not_gt h)]; linarith

private theorem recover (σ : Current E (k+1)) (τ ρ : Current E k) (c : ℝ)
    (hm : 0 < mass τ) (h : boundary σ = c • τ + ρ)
    (orth : ∀ a : ℝ, mass (ρ + a • τ) = mass ρ + |a| * mass τ) :
    incidence σ τ = Real.sign c := by
  have hp : boundary σ + τ = ρ + (c + 1) • τ := by rw [h, add_smul, one_smul]; abel
  have hn : boundary σ - τ = ρ + (c - 1) • τ := by rw [h]; module
  rw [incidence, hp, hn, orth, orth]
  convert sign_scalar c (mass τ) hm using 2; ring

private noncomputable abbrev scalarForm :=
  ContinuousAlternatingMap.constOfIsEmptyLIE ℝ ℝ ℝ (Fin 0)

private theorem point_apply (x : ℝ) (ω : TestForm ℝ 0) :
    point x ω = scalarForm.symm (ω x) := rfl

private theorem point_bound {x : ℝ} {ω : TestForm ℝ 0} (hw : ∀ y, ‖ω y‖ ≤ 1) :
    |point x ω| ≤ 1 := by
  rw [point_apply, ← Real.norm_eq_abs, scalarForm.symm.norm_map]
  exact hw x

private theorem interval_apply (ω : TestForm ℝ 1) :
    intervalCurrent ω = ∫ x in (0 : ℝ)..1, ω x (fun _ => 1) := rfl

private theorem finite_interval : FiniteMass intervalCurrent :=
  (bounds_mass (c := 1) (fun ω hω => by
    rw [interval_apply, ← Real.norm_eq_abs]
    have h : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ‖ω x (fun _ => (1 : ℝ))‖ ≤ 1 := by
      intro x _
      have hop := (ω x).le_opNorm (fun _ => (1 : ℝ))
      exact (by simpa using hop : ‖ω x (fun _ => (1 : ℝ))‖ ≤ ‖ω x‖).trans (hω x)
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const h)).1

private theorem interval_boundary : boundary intervalCurrent = point 1 - point 0 := by
  ext ω
  let f : ℝ → ℝ := fun x => scalarForm.symm (ω x)
  have hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f :=
    scalarForm.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp ω.contDiff
  have of_scalar : (⇑ω : ℝ → FormValue ℝ 0) =
      fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ ℝ (Fin 0) (f x) := by
    funext x
    change ω x = scalarForm (scalarForm.symm (ω x))
    exact (scalarForm.apply_symm_apply (ω x)).symm
  have eval (x : ℝ) : exterior ω x = extDeriv (⇑ω) x := by
    simp [exterior, extDeriv, TestFunction.postcompCLM_apply]
  have eval' (x : ℝ) : exterior ω x (fun _ => 1) = deriv f x := by
    rw [eval, of_scalar, extDeriv_constOfIsEmpty]
    rfl
  change intervalCurrent (exterior ω) = point 1 ω - point 0 ω
  rw [interval_apply, point_apply, point_apply]
  simp_rw [eval']
  exact intervalIntegral.integral_deriv_eq_sub (fun x _ => hf.differentiable (by simp) x)
    ((hf.continuous_deriv (by simp)).intervalIntegrable 0 1)

private noncomputable def atoms (c : Fin 3 → ℝ) : Current ℝ 0 :=
  ∑ i : Fin 3, c i • point i.val

private theorem atoms_apply (c : Fin 3 → ℝ) (ω : TestForm ℝ 0) :
    atoms c ω = ∑ i : Fin 3, c i * point i.val ω := by simp [atoms, smul_eq_mul]

private noncomputable def bump (i : Fin 3) : ContDiffBump (i.val : ℝ) :=
  ⟨1/8, 1/4, by norm_num, by norm_num⟩

private noncomputable def bumpForm (i : Fin 3) : TestForm ℝ 0 :=
  ⟨fun x => scalarForm (bump i x), scalarForm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
      (bump i).contDiff, (bump i).hasCompactSupport.comp_left (map_zero _),
    Set.subset_univ _⟩

private theorem bumpForm_apply (i : Fin 3) (x : ℝ) :
    bumpForm i x = scalarForm (bump i x) := rfl

private theorem distance_centres (i j : Fin 3) (h : i ≠ j) : 1 ≤ dist (i.val : ℝ) j.val := by
  fin_cases i <;> fin_cases j <;> norm_num [Real.dist_eq] at *

private theorem bump_nonzero_near {i : Fin 3} {x : ℝ} (h : bump i x ≠ 0) :
    dist x i.val < 1 / 4 := by
  have hs : x ∈ Function.support (bump i) := h
  rw [ContDiffBump.support_eq] at hs
  exact hs

private theorem bump_at (i j : Fin 3) :
    bump i j.val = if i = j then 1 else 0 := by
  split_ifs with h
  · subst j
    exact (bump i).one_of_mem_closedBall (by simp [bump])
  · by_contra hn
    have hp := bump_nonzero_near hn
    have hd := distance_centres j i (Ne.symm h)
    linarith

private theorem abs_sign_le (a : ℝ) : |Real.sign a| ≤ 1 := by
  rcases Real.sign_apply_eq a with h | h | h <;> rw [h] <;> norm_num

private theorem mul_sign (a : ℝ) : a * Real.sign a = |a| := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [Real.sign_of_neg ha, abs_of_neg ha]; ring
  · simp
  · rw [Real.sign_of_pos ha, abs_of_pos ha, mul_one]

private theorem atoms_mass (c : Fin 3 → ℝ) :
    FiniteMass (atoms c) ∧ mass (atoms c) = ∑ i : Fin 3, |c i| := by
  have hb := bounds_mass (T := atoms c) (c := ∑ i : Fin 3, |c i|) fun ω hω => by
    rw [atoms_apply]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (point_bound hω) (abs_nonneg (c i))
  refine ⟨hb.1, le_antisymm hb.2 ?_⟩
  let ω : TestForm ℝ 0 := ∑ i : Fin 3, Real.sign (c i) • bumpForm i
  have apply (x : ℝ) : ω x = ∑ i : Fin 3, Real.sign (c i) • scalarForm (bump i x) := by
    simp only [ω, Fin.sum_univ_three]
    rfl
  have hw (x : ℝ) : ‖ω x‖ ≤ 1 := by
    rw [apply]
    by_cases h : ∃ i : Fin 3, bump i x ≠ 0
    · obtain ⟨i, hi⟩ := h
      rw [Finset.sum_eq_single i]
      · rw [norm_smul, scalarForm.norm_map, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (bump i).nonneg]
        exact mul_le_one₀ (abs_sign_le _) (bump i).nonneg (bump i).le_one
      · intro j _ hji
        have hj : bump j x = 0 := by
          by_contra hj
          have hx := bump_nonzero_near hi
          have hy := bump_nonzero_near hj
          have ht := dist_triangle (i.val : ℝ) x j.val
          rw [dist_comm (i.val : ℝ) x] at ht
          linarith [distance_centres i j (Ne.symm hji)]
        simp only [hj, map_zero, smul_zero]
      · simp
    · push Not at h
      simp only [h, map_zero, smul_zero, Finset.sum_const_zero, norm_zero, zero_le_one]
  have hw_eval (i : Fin 3) : point i.val ω = Real.sign (c i) := by
    rw [point_apply, apply, map_sum, Finset.sum_eq_single i]
    · simp [bump_at]
    · intro j _ hji
      simp [bump_at j i, hji]
    · simp
  have bound := attained_le hb.1 ω hw
  rw [atoms_apply, Finset.sum_congr rfl (fun i _ => by rw [hw_eval, mul_sign]),
    abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at bound
  exact bound

private theorem mk_atoms (a b c : ℝ) :
    atoms ![a, b, c] = a • point 0 + b • point 1 + c • point 2 := by
  norm_num [atoms, Fin.sum_univ_three]
  rfl

private theorem mass_mk (a b c : ℝ) :
    mass (atoms ![a, b, c]) = |a| + |b| + |c| := by
  rw [(atoms_mass ![a,b,c]).2, Fin.sum_univ_three]
  rfl

private theorem examples : Normal intervalCurrent ∧ (∀ x : ℝ, FiniteMass (point x)) ∧
    incidence intervalCurrent (point 0) = -1 ∧ incidence intervalCurrent (point 1) = 1 ∧
    incidence intervalCurrent (point 2) = 0 := by
  have finite_point (x : ℝ) : FiniteMass (point x) :=
    (bounds_mass (c := 1) (fun _ h => point_bound h)).1
  refine ⟨⟨finite_interval, ?_⟩, finite_point, ?_, ?_, ?_⟩
  · rw [interval_boundary, sub_eq_add_neg]
    exact finite_add (finite_point 1) (finite_neg (finite_point 0))
  · unfold incidence
    rw [interval_boundary,
      show point 1 - point 0 + point 0 = atoms ![0, 1, 0] by rw [mk_atoms]; simp,
      show point 1 - point 0 - point 0 = atoms ![-2, 1, 0] by
        rw [mk_atoms]; module,
      mass_mk, mass_mk]
    norm_num [Real.sign]
  · unfold incidence
    rw [interval_boundary,
      show point 1 - point 0 + point 1 = atoms ![-1, 2, 0] by
        rw [mk_atoms]; module,
      show point 1 - point 0 - point 1 = atoms ![-1, 0, 0] by
        rw [mk_atoms]; module,
      mass_mk, mass_mk]
    norm_num [Real.sign]
  · unfold incidence
    rw [interval_boundary,
      show point 1 - point 0 + point 2 = atoms ![-1, 1, 1] by
        rw [mk_atoms]; module,
      show point 1 - point 0 - point 2 = atoms ![-1, 1, -1] by
        rw [mk_atoms]; module,
      mass_mk, mass_mk]
    norm_num [Real.sign]

end CurrentIncidence

open CurrentIncidence in
theorem OMA.solution : type_of% @OMA.S_mo_479512.main := by
  refine ⟨?_, ?_, examples⟩
  · intro E _ _ _ k σ τ hn ht
    refine ⟨finite_add hn.2 ht, ?_, ?_, (sign_reversal σ τ).1, (sign_reversal σ τ).2⟩
    · rw [sub_eq_add_neg]
      exact finite_add hn.2 (finite_neg ht)
    · simpa [incidence] using Real.sign_apply_eq (mass (boundary σ + τ) - mass (boundary σ - τ))
  · intro E _ _ _ k σ τ ρ c _ _ _ hm h orth
    exact recover σ τ ρ c hm h orth

