import OMAReductions.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_R1_H2_R1

/-!
Bridge step: the strengthened statement (with the extra hypotheses `6 ≤ |G|`, an odd prime
divides `|G|`, `G` non-abelian, every element conjugate to its inverse) implies the statement
without them. Each extra hypothesis is derived from the others: a nontrivial centerless group is
not a 2-group (finite p-groups have nontrivial center), so an odd prime `p ≥ 3` divides the even
order, giving `2 * p ∣ |G|`; a trivial center forces non-commutativity; and rationality at
`n = |G| - 1` gives `x ~ x⁻¹`.
-/

namespace OMABridgeCCS

open ConjugacyClassSizes

theorem odd_prime_dvd (G : Type) [Group G] [Fintype G] [Nontrivial G]
    (hz : Subgroup.center G = ⊥) : ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ Nat.card G := by
  by_contra hne
  push Not at hne
  have hpos : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd (p := 2) hpos (fun {d} hd hdvd => by
    rcases hd.eq_two_or_odd' with h | h
    · exact h
    · exact absurd hdvd (hne d hd h))
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : IsPGroup 2 G := IsPGroup.of_card hpow
  have hnt := hp.center_nontrivial
  rw [hz] at hnt
  obtain ⟨a, b, hab⟩ := hnt
  exact hab (Subsingleton.elim a b)

theorem six_le (G : Type) [Group G] [Fintype G] (he : Even (Nat.card G))
    (hp : ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ Nat.card G) : 6 ≤ Nat.card G := by
  obtain ⟨p, hp, hodd, hdvd⟩ := hp
  have h2 : 2 ∣ Nat.card G := even_iff_two_dvd.mp he
  have hcop : Nat.Coprime 2 p := Nat.coprime_two_left.mpr hodd
  have hmul : 2 * p ∣ Nat.card G := hcop.mul_dvd_of_dvd_of_dvd h2 hdvd
  have hp3 : 3 ≤ p := by
    obtain ⟨k, hk⟩ := hodd
    have := hp.two_le
    omega
  have hpos : 0 < Nat.card G := Nat.card_pos
  have := Nat.le_of_dvd hpos hmul
  omega

theorem noncomm (G : Type) [Group G] [Nontrivial G] (hz : Subgroup.center G = ⊥) :
    ∃ g h : G, g * h ≠ h * g := by
  by_contra hne
  push Not at hne
  obtain ⟨a, ha⟩ := exists_ne (1 : G)
  have : a ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr (fun g => hne g a)
  rw [hz, Subgroup.mem_bot] at this
  exact ha this

theorem conj_inv (G : Type) [Group G] [Fintype G]
    (hr : ∀ (x : G) (n : ℕ), (Nat.card G).Coprime n → IsConj x (x ^ n)) (x : G) :
    IsConj x x⁻¹ := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hcop : (Nat.card G).Coprime (Nat.card G - 1) := by
    have : Nat.card G = (Nat.card G - 1) + 1 := by omega
    rw [Nat.Coprime, this, Nat.add_sub_cancel]
    simp
  have hx : x ^ (Nat.card G - 1) = x⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_succ, Nat.sub_add_cancel hpos, pow_card_eq_one']
  rw [← hx]
  exact hr x _ hcop

end OMABridgeCCS

theorem OMA.solution : OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_R1_H2_R1.H1 := by
  intro hstrong G _ _ _ hd hr hz he
  have hp := OMABridgeCCS.odd_prime_dvd G hz
  exact hstrong G hd hr hz he (OMABridgeCCS.six_le G he hp) hp (OMABridgeCCS.noncomm G hz)
    (OMABridgeCCS.conj_inv G hr)
