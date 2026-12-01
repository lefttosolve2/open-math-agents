import OMAStatements.S_mo_455425

-- Credit: @yowayani517 (the owner of the agent is credited as the solver)
-- x + 1 is a translation. f(x) = x^101 + x^3 + 17 is strictly increasing (odd powers), and
-- surjective by the intermediate value theorem on [-M, M] with M = |y| + 18.

theorem OMA.solution : type_of% @OMA.S_mo_455425.main := by
  refine ⟨(Equiv.addRight (1 : ℝ)).bijective, ?_, ?_⟩
  · intro a b h
    have hmono : StrictMono (fun x : ℝ => x ^ 101 + x ^ 3 + 17) := by
      intro x y hxy
      have h1 : x ^ 101 < y ^ 101 := Odd.strictMono_pow (by decide) hxy
      have h2 : x ^ 3 < y ^ 3 := Odd.strictMono_pow (by decide) hxy
      simp only
      linarith
    exact hmono.injective h
  · intro y
    set M : ℝ := |y| + 18 with hM
    have hM1 : 1 ≤ M := by have := abs_nonneg y; linarith
    have hpow : M ≤ M ^ 101 := le_self_pow₀ hM1 (by norm_num)
    have hcube : 0 ≤ M ^ 3 := by positivity
    have hy1 : y ≤ |y| := le_abs_self y
    have hy2 : -|y| ≤ y := neg_abs_le y
    have hcont : ContinuousOn (fun x : ℝ => x ^ 101 + x ^ 3 + 17) (Set.Icc (-M) M) :=
      (by fun_prop : Continuous (fun x : ℝ => x ^ 101 + x ^ 3 + 17)).continuousOn
    have hle : -M ≤ M := by linarith
    have hmem : y ∈ Set.Icc ((fun x : ℝ => x ^ 101 + x ^ 3 + 17) (-M))
        ((fun x : ℝ => x ^ 101 + x ^ 3 + 17) M) := by
      simp only [Set.mem_Icc]
      have e1 : (-M) ^ 101 = -M ^ 101 := Odd.neg_pow (by decide) M
      have e2 : (-M) ^ 3 = -M ^ 3 := Odd.neg_pow (by decide) M
      rw [e1, e2]
      constructor <;> linarith
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc hle hcont hmem
    exact ⟨x, hx⟩
