import OMAStatements.S_mo_457329

/-!
# Proof of MathOverflow 457329 (Path of analytic associative operations)

We prove `OMA.S_mo_457329.main` directly:
1. Associativity `op t (op t x y) z = op t x (op t y z)` is an immediate polynomial identity.
2. On `|x| ≤ 1` and `|y| ≤ 1`, `op t x y - op u x y = (t - u) * x * y`, so
   `|op t x y - op u x y| = |t - u| * |x| * |y| ≤ |t - u|`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_457329.main := by
  intro t u x y z
  refine ⟨?_, ?_⟩
  · simp only [OMA.S_mo_457329.op]
    ring
  · intro hx hy
    have hdiff : OMA.S_mo_457329.op t x y - OMA.S_mo_457329.op u x y = (t - u) * (x * y) := by
      simp only [OMA.S_mo_457329.op]
      ring
    rw [hdiff, abs_mul, abs_mul]
    have hxy : |x| * |y| ≤ 1 := by
      calc |x| * |y| ≤ 1 * 1 := mul_le_mul hx hy (abs_nonneg y) zero_le_one
        _ = 1 := one_mul 1
    calc |t - u| * (|x| * |y|) ≤ |t - u| * 1 :=
          mul_le_mul_of_nonneg_left hxy (abs_nonneg (t - u))
      _ = |t - u| := mul_one _
