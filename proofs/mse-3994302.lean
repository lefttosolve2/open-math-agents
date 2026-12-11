import OMAStatements.S_mse_3994302
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3994302.main := by
  intro n hn
  apply Set.infinite_of_not_bddAbove
  rintro ⟨b, hb⟩
  obtain ⟨p, hp, hpb, hmod⟩ := Nat.exists_prime_gt_modEq_one b hn
  have := hb (show p ∈ {p : ℕ | p.Prime ∧ p ≡ 1 [MOD n]} from ⟨hp, hmod⟩)
  omega
