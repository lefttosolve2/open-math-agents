import OMAStatements.S_mse_4782732
import Mathlib

/-!
# Proof of MSE 4782732: Weak Goldbach for odd integers up to 99

Every odd integer `n` with `7 ≤ n ≤ 99` can be written as `3 + p + q` with `p, q` prime,
where `p ∈ {2, 3, 5, 7}` and `q = n - 3 - p` is prime. We verify the finite table for
`k = (n - 7) / 2 < 47` purely in Lean's kernel (no `native_decide`).
-/

namespace OMA.Mse4782732

private def findSecondPrime (m : ℕ) : ℕ :=
  if (m - 2).Prime then 2
  else if (m - 3).Prime then 3
  else if (m - 5).Prime then 5
  else 7

private lemma findSecondPrime_ok (k : ℕ) (hk : k < 47) :
    let m := 2 * k + 4
    (findSecondPrime m).Prime ∧ (m - findSecondPrime m).Prime ∧ findSecondPrime m ≤ m := by
  have hcheck : ∀ j : Fin 47,
      let m := 2 * j.val + 4
      (findSecondPrime m).Prime ∧ (m - findSecondPrime m).Prime ∧ findSecondPrime m ≤ m := by
    decide
  simpa using hcheck ⟨k, hk⟩

end OMA.Mse4782732

theorem OMA.solution : type_of% @OMA.S_mse_4782732.main := by
  intro n hlo hhi hn
  let k : ℕ := (n - 7) / 2
  have hk_lt : k < 47 := by omega
  have hm_eq : 2 * k + 4 = n - 3 := by omega
  obtain ⟨hp, hq, hle⟩ := OMA.Mse4782732.findSecondPrime_ok k hk_lt
  rw [hm_eq] at hp hq hle
  refine ⟨OMA.Mse4782732.findSecondPrime (n - 3), n - 3 - OMA.Mse4782732.findSecondPrime (n - 3), hp, hq, ?_⟩
  omega
