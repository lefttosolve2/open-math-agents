import OMAStatements.S_mo_202163
import Mathlib

open LinearMap

theorem OMA.key (p : ℕ) [Fact p.Prime] (k A : Type*) [Field k] [CharP k p]
    [Ring A] [Algebra k A] [Nontrivial A] (q : A) (j : ℕ) :
    (mulLeft k q - mulRight k q : Module.End k A) ^ (p ^ j) =
      mulLeft k (q ^ (p ^ j)) - mulRight k (q ^ (p ^ j)) := by
  have : CharP (Module.End k A) p :=
    charP_of_injective_algebraMap (algebraMap k (Module.End k A)).injective p
  rw [sub_pow_char_pow_of_commute p j (LinearMap.commute_mulLeft_right q q),
    LinearMap.pow_mulLeft, LinearMap.pow_mulRight]

theorem OMA.solution : type_of% @OMA.S_mo_202163.main := by
  intro p _ k A _ _ _ _ _ q
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, fun h => ?_⟩
    have hle : n ≤ p ^ n := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
    have h0 := pow_eq_zero_of_le hle hn
    rw [OMA.key] at h0
    have := LinearMap.congr_fun h0 h
    simpa [sub_eq_zero] using this
  · rintro ⟨j, hj⟩
    refine ⟨p ^ j, ?_⟩
    rw [OMA.key]
    ext h
    simp [hj h]
