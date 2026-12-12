import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1_H3_R2_H2_R1

-- Credit: @NathanNT
open Finset

namespace CubeLayers

-- At the higher levels x is at least eight, excluding x = 2,
-- where the entire cyclotomic factor could be three.
private theorem witness {x : ℕ} (hx : 8 ≤ x) :
    ∃ q : ℕ, q.Prime ∧ q ∣ x ^ 3 + 1 ∧ ¬ q ∣ x + 1 := by
  obtain ⟨m, hm⟩ : x + 1 ∣ x^3 + 1 := by
    simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow x 1 (by decide : Odd 3)
  have shape : m + 3 * (x+1) = (x+1)^2 + 3 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < x+1 by omega)
    rw [mul_add, ← hm]
    ring
  have large : 3 < m := by nlinarith
  by_contra fail
  have common (q : ℕ) (pr : q.Prime) (dv : q ∣ m) : q ∣ x + 1 ∧ q = 3 := by
    have old : q ∣ x+1 := by
      by_contra h
      exact fail ⟨q, pr, by rw [hm]; exact dvd_mul_of_dvd_right dv _, h⟩
    have h := dvd_add dv (dvd_mul_of_dvd_right old 3)
    rw [shape, Nat.dvd_add_right (dvd_pow old (by decide : 2 ≠ 0))] at h
    exact ⟨old, (Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp h⟩
  obtain ⟨q, pr, dv⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  obtain ⟨old, rfl⟩ := common q pr dv
  obtain ⟨b, hb⟩ := dv
  obtain ⟨r, hr, dr⟩ := Nat.exists_prime_and_dvd (show b ≠ 1 by omega)
  have eq := (common r hr (dr.trans (by rw [hb]; exact dvd_mul_left _ _))).2
  subst r
  obtain ⟨s, hs⟩ := old
  obtain ⟨t, ht⟩ := dr
  rw [hb, ht, hs, mul_pow] at shape
  omega

end CubeLayers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1_H3_R2_H2_R1.H1 := by
  intro p a pp odd
  let k := a.factorization 3
  let T := (1+p^a).primeFactors.filter (fun q => q % 9 = 1)
  have layer (i : ↥(range (k-1))) : ∃ q : T,
      orderOf (-(p : ZMod q.val)) = 3^(i.val+1+1) := by
    have hi := mem_range.mp i.property
    have lower : 8 ≤ p ^ (3 ^ (i.val+1)) := by
      have ex : 3 ≤ 3 ^ (i.val+1) := by
        simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 3)
          (show 1 ≤ i.val+1 by omega)
      exact (show 8 ≤ p^3 from Nat.pow_le_pow_left pp.two_le 3).trans
        (Nat.pow_le_pow_right pp.pos ex)
    obtain ⟨q, pq, fresh, prev⟩ := CubeLayers.witness lower
    rw [← pow_mul, ← pow_succ] at fresh
    let _ : Fact q.Prime := ⟨pq⟩
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have test (b : ℕ) (ob : Odd b) : (-(p : ZMod q)) ^ b = 1 ↔ q ∣ p^b+1 := by
      rw [← ZMod.natCast_eq_zero_iff, ob.neg_pow]
      simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one]
      exact neg_eq_iff_eq_neg.trans eq_neg_iff_add_eq_zero
    have otr : Odd 3 := by decide
    have pos := (test _ otr.pow).mpr fresh
    have ord : orderOf (-(p : ZMod q)) = 3 ^ (i.val+1+1) :=
      orderOf_eq_prime_pow (mt (test _ otr.pow).mp prev) pos
    have nz : -(p : ZMod q) ≠ 0 := by
      intro h
      rw [h, zero_pow (by positivity)] at pos
      exact zero_ne_one pos
    have rem := ZMod.orderOf_dvd_card_sub_one nz
    rw [ord] at rem
    have nine : 9 ∣ q-1 := (pow_dvd_pow 3 (show 2 ≤ i.val+1+1 by omega)).trans rem
    have endDiv : q ∣ 1 + p^a := by
      rw [add_comm, ← test _ odd, ← orderOf_dvd_iff_pow_eq_one, ord]
      exact (pow_dvd_pow 3 (show i.val+1+1 ≤ k by omega)).trans (Nat.ordProj_dvd a 3)
    have low := pq.two_le
    exact ⟨⟨q, mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pq, endDiv, by positivity⟩, by omega⟩⟩, ord⟩
  choose f hf using layer
  have inj : Function.Injective f := by
    intro i j h
    have orders := hf i
    rw [h, hf j] at orders
    have eq := (pow_right_strictMono₀ (by decide : (1:ℕ) < 3)).injective orders
    exact Subtype.ext (by omega)
  have count : k-1 ≤ T.card := by simpa only [card_range] using card_le_card_of_injective inj
  exact Nat.sub_le_iff_le_add.mp count
