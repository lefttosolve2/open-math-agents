import OMAStatements.S_mo_164983
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_164983.main := by
  intro G _ _ h
  refine ⟨?_, fun ⟨h1, h2⟩ => IsKleinFour.not_isCyclic h1⟩
  by_cases hc : IsCyclic G
  · exact Or.inl hc
  right
  have hcomm : ∀ a b : G, a * b = b * a :=
    IsPGroup.commutative_of_card_eq_prime_sq (p := 2) (by rw [h]; norm_num)
  letI : CommGroup G := { ‹Group G› with mul_comm := hcomm }
  have hdvd : Monoid.exponent G ∣ 4 := h ▸ Group.exponent_dvd_nat_card
  have hne4 : Monoid.exponent G ≠ 4 := by
    intro he; exact hc (IsCyclic.of_exponent_eq_card (by rw [he, h]))
  have hne1 : Monoid.exponent G ≠ 1 := by
    intro he
    rw [Monoid.exp_eq_one_iff] at he
    have := Nat.card_unique (α := G); omega
  have h2 : Monoid.exponent G = 2 := by
    have : Monoid.exponent G ∈ Nat.divisors 4 := by simp [hdvd]
    have hd : Nat.divisors 4 = {1, 2, 4} := by decide
    rw [hd] at this; simp at this; omega
  exact ⟨h, h2⟩
