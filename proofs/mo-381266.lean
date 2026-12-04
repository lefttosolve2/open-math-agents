import OMAStatements.S_mo_381266

-- Problem: Bounds on minimum solutions to empirical and theoretical objective functions
-- Upstream: formal-conjectures statements/mo-381266.lean:0 (declaration OMA.S_mo_381266.main)
-- Credit: @Value-DD (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_381266

lemma hsc : StrongConvexOn Set.univ 1 (fun x : ℝ => x ^ 2 / 2) := by
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have key : ∀ t : ℝ, t ^ 2 / 2 - 1 / 2 * t ^ 2 = 0 := fun t => by ring
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs, key]
  simp

lemma emp_least (n : ℕ) (hn : 0 < n) (a : ℝ) :
    IsLeast (empirical (fun _ : Fin n => a) (fun _ => a)) (a * a) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  constructor
  · refine ⟨fun _ => a * a / 2, fun _ => a * a / 2, fun _ => 0, fun _ => 0, ?_, ?_, ?_, ?_⟩
    · intro i j
      linarith
    · intro i j
      simp
    · intro i j
      simp
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
  · rintro v ⟨f, g, df, dg, h1, -, -, rfl⟩
    have hs : ∑ _i : Fin n, a * a ≤ ∑ i, (f i + g i) :=
      Finset.sum_le_sum (fun i _ => h1 i i)
    rw [Finset.sum_add_distrib] at hs
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    rw [le_div_iff₀ (by positivity)]
    linarith

theorem main_proof : ∀ (n : ℕ), 0 < n → ∀ B : ℝ, ∃ a : ℝ, 0 < a ∧ ∃ s u v : ℝ,
    IsLeast (population a) s ∧
    IsLeast (empirical (fun _ : Fin n => 0) (fun _ => 0)) u ∧
    IsLeast (empirical (fun _ : Fin n => a) (fun _ => a)) v ∧
    B < s-u ∧ B < v-s := by
  intro n hn B
  have hB1 : B < |B| + 1 := by linarith [le_abs_self B]
  have hB0 : 0 ≤ |B| := abs_nonneg B
  refine ⟨|B| + 1, by positivity, (|B| + 1) * (|B| + 1) / 2, 0 * 0, (|B| + 1) * (|B| + 1),
    ?_, emp_least n hn 0, emp_least n hn (|B| + 1), ?_, ?_⟩
  · constructor
    · refine ⟨fun x => x ^ 2 / 2, fun x => x ^ 2 / 2, hsc, hsc, ?_, ?_⟩
      · intro x y
        nlinarith [sq_nonneg (x - y)]
      · ring
    · rintro v ⟨f, g, -, -, hfg, rfl⟩
      have e1 := hfg 0 0
      have e2 := hfg (|B| + 1) (|B| + 1)
      linarith
  · nlinarith [sq_nonneg |B|, le_abs_self B]
  · nlinarith [sq_nonneg |B|, le_abs_self B]


end OMA.S_mo_381266

theorem OMA.solution : type_of% @OMA.S_mo_381266.main :=
  OMA.S_mo_381266.main_proof
