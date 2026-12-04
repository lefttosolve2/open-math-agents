import OMAStatements.S_mo_346997

open OMA.S_mo_346997
open ArithmeticFunction

lemma mo346997_leibniz (f g : ArithmeticFunction ℝ) :
    D (f * g) = D f * g + f * D g := by
  ext n
  have hD (h : ArithmeticFunction ℝ) (k : ℕ) : D h k = Real.log k * h k := rfl
  simp only [ArithmeticFunction.add_apply, hD, ArithmeticFunction.mul_apply]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hm, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hp
  have hp₁ : p.1 ≠ 0 := by
    intro hz
    exact hn (by simpa [hz] using hm.symm)
  have hp₂ : p.2 ≠ 0 := by
    intro hz
    exact hn (by simpa [hz] using hm.symm)
  rw [← hm, Nat.cast_mul, Real.log_mul (by exact_mod_cast hp₁) (by exact_mod_cast hp₂)]
  ring

lemma mo346997_log : vonMangoldt * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) = log := by
  exact vonMangoldt_mul_zeta

lemma mo346997_inv : (moebius : ArithmeticFunction ℝ) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) = 1 := by
  exact coe_moebius_mul_coe_zeta

lemma mo346997_zeta : D (ArithmeticFunction.zeta : ArithmeticFunction ℝ) = log := by
  ext n
  by_cases hn : n = 0
  · subst n
    simp
  · simp [D, hn]

theorem OMA.solution : type_of% @OMA.S_mo_346997.main := by
  refine ⟨mo346997_leibniz, ?_⟩
  have hlog : D log =
      (D vonMangoldt + vonMangoldt * vonMangoldt) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) := by
    rw [← mo346997_log, mo346997_leibniz, mo346997_zeta, ← mo346997_log, add_mul, mul_assoc]
  symm
  rw [hlog, mul_left_comm, mo346997_inv, mul_one]
