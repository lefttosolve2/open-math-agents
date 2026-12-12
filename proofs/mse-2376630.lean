import OMAStatements.S_mse_2376630
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2376630.main := by
  intro G _ _ ⟨a, b, hab⟩
  by_contra hlt
  push_neg at hlt
  have hpos : 0 < Fintype.card G := Fintype.card_pos
  have hc : Nat.card G = Fintype.card G := Nat.card_eq_fintype_card
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card G = n := ⟨_, rfl⟩
  rw [hn] at hpos hlt hc
  apply hab
  interval_cases n
  · have : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp hn.le
    exact Subsingleton.elim _ _
  · haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    haveI := isCyclic_of_prime_card (p := 2) hc
    letI := IsCyclic.commGroup (α := G)
    exact mul_comm a b
  · haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    haveI := isCyclic_of_prime_card (p := 3) hc
    letI := IsCyclic.commGroup (α := G)
    exact mul_comm a b
  · haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (by rw [hc]; norm_num)).is_comm.comm a b
  · haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    haveI := isCyclic_of_prime_card (p := 5) hc
    letI := IsCyclic.commGroup (α := G)
    exact mul_comm a b
