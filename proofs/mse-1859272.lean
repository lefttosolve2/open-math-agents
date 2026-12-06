import OMAStatements.S_mse_1859272
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1859272.main := by
  intro G _ p q hp hq hG
  have hdvd : Nat.card (Subgroup.center G) ∣ p * q := by
    rw [← hG]
    exact Subgroup.card_subgroup_dvd_card _
  have hcard := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center G)
  have hab : ∀ r : ℕ, r.Prime → Nat.card (G ⧸ Subgroup.center G) = r →
      Nat.card (Subgroup.center G) = p * q := by
    intro r hr hq'
    haveI : Fact r.Prime := ⟨hr⟩
    haveI : IsCyclic (G ⧸ Subgroup.center G) := isCyclic_of_prime_card hq'
    have hcomm : ∀ a b : G, a * b = b * a :=
      commutative_of_cyclic_center_quotient (QuotientGroup.mk' (Subgroup.center G))
        (by rw [QuotientGroup.ker_mk'])
    have htop : Subgroup.center G = ⊤ := by
      rw [eq_top_iff]
      intro g _
      rw [Subgroup.mem_center_iff]
      intro h
      exact hcomm h g
    rw [htop, Subgroup.card_top, hG]
  obtain ⟨d1, d2, hd1, hd2, he⟩ := dvd_mul.mp hdvd
  rcases (Nat.dvd_prime hp).mp hd1 with h1 | h1 <;> rcases (Nat.dvd_prime hq).mp hd2 with h2 | h2 <;>
    rw [h1, h2] at he
  · left
    simpa using he
  · right
    apply hab p hp
    rw [he, one_mul, hG] at hcard
    exact Nat.eq_of_mul_eq_mul_right hq.pos hcard.symm
  · right
    apply hab q hq
    rw [he, mul_one, hG] at hcard
    exact Nat.eq_of_mul_eq_mul_right hp.pos (hcard.symm.trans (mul_comm p q))
  · right
    exact he
