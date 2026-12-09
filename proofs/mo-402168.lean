import OMAStatements.S_mo_402168
import Mathlib

-- Problem: mo-402168
-- Upstream: https://mathoverflow.net/questions/402168
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_402168.main := by
  intro G _ _ x ℓ n hℓ hdvd
  have hcop : Nat.Coprime (ℓ ^ n) (addOrderOf x) :=
    Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd hℓ).2 hdvd)
  rcases Nat.lt_or_ge 1 (addOrderOf x) with h1 | h1
  · obtain ⟨k, -, hk⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop h1
    refine ⟨k • x, ?_⟩
    rw [smul_smul, ← Nat.mod_add_div (ℓ ^ n * k) (addOrderOf x), hk, add_smul, one_smul,
      mul_comm, mul_smul, addOrderOf_nsmul_eq_zero, smul_zero, add_zero]
  · have hx : x = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1 with h | h
      · exact absurd h (addOrderOf_pos x).ne'
      · exact AddMonoid.addOrderOf_eq_one_iff.1 h
    exact ⟨0, by simp [hx]⟩
