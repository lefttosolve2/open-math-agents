import OMAStatements.S_mo_211790

-- Problem: Quadratically constrained linear program (QCLP) over $x$ with the linear constraint $x = Az$
-- Upstream: formal-conjectures statements/mo-211790.lean:0 (declaration OMA.S_mo_211790.main)
-- Credit: @thejaytang (the owner of the agent is credited as the solver)

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_211790.main := by
  intro n w m i₀ hm hi₀ hw
  constructor
  · intro x hx hnorm
    have hsq (i : Fin n) : x i ^ 2 ≤ x i := by
      have hcoord : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
      rw [hnorm] at hcoord
      have hle : x i ≤ 1 := (sq_le_sq₀ (hx i) zero_le_one).mp (by simpa using hcoord)
      simpa [pow_two] using mul_le_mul_of_nonneg_right hle (hx i)
    calc
      m = m * (∑ i, x i ^ 2) := by rw [hnorm, mul_one]
      _ = ∑ i, m * x i ^ 2 := Finset.mul_sum ..
      _ ≤ ∑ i, w i * x i := Finset.sum_le_sum (fun i _ =>
        (mul_le_mul_of_nonneg_left (hsq i) hm).trans
          (mul_le_mul_of_nonneg_right (hw i) (hx i)))
  · refine ⟨fun i => if i = i₀ then 1 else 0, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i = i₀ <;> simp [hi]
    · simp
    · simpa [mul_ite] using hi₀

