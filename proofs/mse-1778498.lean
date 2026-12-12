import OMAStatements.S_mse_1778498
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1778498.main := by
  intro G _ H K hH hK
  have h1 : Nat.card (H ⊓ K : Subgroup G) ∣ 33 := by
    rw [← hH]
    exact Subgroup.card_dvd_of_le inf_le_left
  have h2 : Nat.card (H ⊓ K : Subgroup G) ∣ 77 := by
    rw [← hK]
    exact Subgroup.card_dvd_of_le inf_le_right
  have h3 : Nat.card (H ⊓ K : Subgroup G) ∣ 11 := by
    have := Nat.dvd_gcd h1 h2
    have e : Nat.gcd 33 77 = 11 := by norm_num
    rwa [e] at this
  have hp : Nat.Prime 11 := by norm_num
  rcases (Nat.dvd_prime hp).mp h3 with h | h
  · intro a ha b hb
    rw [Subgroup.card_eq_one.mp h, Subgroup.mem_bot] at ha hb
    rw [ha, hb]
  · haveI : Fact (Nat.Prime 11) := ⟨hp⟩
    haveI : IsCyclic (H ⊓ K : Subgroup G) := isCyclic_of_prime_card h
    intro a ha b hb
    have hc := (IsMulCommutative.is_comm (M := (H ⊓ K : Subgroup G))).comm ⟨a, ha⟩ ⟨b, hb⟩
    exact congrArg Subtype.val hc
