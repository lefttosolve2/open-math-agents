import OMAStatements.S_arxiv_2004_12605

-- Problem: arxiv-2004.12605
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_12605.main := by
  intro G _ p hp x y z t conjugates hzy
  have hconj : conjugates = z ^ p := by
    show ((List.range p).map fun i => (y ^ i)⁻¹ * z * y ^ i).prod = z ^ p
    have hc : ∀ i : ℕ, (y ^ i)⁻¹ * z * y ^ i = z := by
      intro i
      have h := hzy.pow_right i
      rw [mul_assoc, h.eq, inv_mul_cancel_left]
    simp only [hc]
    simp
  refine ⟨?_, hconj⟩
  rw [hconj]
  show x⁻¹ * (y ^ p)⁻¹ * x * y ^ p = z ^ p
  have h1 : x⁻¹ * y⁻¹ * x = z * y⁻¹ := by
    show x⁻¹ * y⁻¹ * x = x⁻¹ * y⁻¹ * x * y * y⁻¹
    group
  have key : ∀ n : ℕ, x⁻¹ * (y ^ n)⁻¹ * x = z ^ n * (y ^ n)⁻¹ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hc : y⁻¹ * z ^ n = z ^ n * y⁻¹ := ((hzy.pow_left n).inv_right).eq.symm
      calc x⁻¹ * (y ^ (n + 1))⁻¹ * x = (x⁻¹ * y⁻¹ * x) * (x⁻¹ * (y ^ n)⁻¹ * x) := by
            rw [pow_succ]; group
        _ = (z * y⁻¹) * (z ^ n * (y ^ n)⁻¹) := by rw [h1, ih]
        _ = z * (y⁻¹ * z ^ n) * (y ^ n)⁻¹ := by simp only [mul_assoc]
        _ = z * (z ^ n * y⁻¹) * (y ^ n)⁻¹ := by rw [hc]
        _ = z ^ (n + 1) * (y ^ (n + 1))⁻¹ := by
            rw [pow_succ' z n, pow_succ y n, mul_inv_rev]; simp only [mul_assoc]
  rw [key p, inv_mul_cancel_right]
