import OMAReductions.R_oeis_a175931_R1

-- Reduction oeis-a175931.R1.H2.R1
-- Credit: @billylubanski
-- Split the four-prime correlation into a lower sieve bound and a
-- semiprime loss bound. Both estimates are open, sufficient conditions.
-- Filtering on the least prime factor first confines the loss calculation
-- to prime products with smaller factor in ((6m+1)^(1/3), (6m+1)^(1/2)].

namespace OMA.R_oeis_a175931_R1_H2_R1
open Finset

-- First stage. Remove all multiples of primes through the cube root.
def H1 : Prop := ∀ m : ℕ, 4090 ≤ m →
  let F (u : ℕ) : Finset ℕ := {6*u-1, 6*u+1, 6*(m-u)-1, 6*(m-u)+1}
  let S := (range m).filter fun u =>
    0 < u ∧ 2*u < m ∧ ∀ x ∈ F u, 6*m+1 < x.minFac^3
  20 < S.card

-- Second stage. Count indices, so simultaneous semiprime hits count just once.
-- Squares p² are included.
def H2 : Prop := by
  classical
  exact ∀ m : ℕ, 4090 ≤ m →
    let F (u : ℕ) : Finset ℕ := {6*u-1, 6*u+1, 6*(m-u)-1, 6*(m-u)+1}
    let S := (range m).filter fun u =>
      0 < u ∧ 2*u < m ∧ ∀ x ∈ F u, 6*m+1 < x.minFac^3
    let E := S.filter fun u => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧
      6*m+1 < p^3 ∧ p^2 ≤ 6*m+1 ∧ p*q ∈ F u
    20 * E.card ≤ 19 * S.card

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a219864.R1.H2.R1.lean#L20-L40 (via LTS Wiki)
private theorem semiprime_of_rough_composite {m : ℕ} (hm : 1 < m) (hc : ¬m.Prime)
    (hrough : m < m.minFac ^ 3) :
    ∃ s : ℕ, s.Prime ∧ m.minFac ≤ s ∧ m = m.minFac * s := by
  let s := m / m.minFac
  have hfac : m = m.minFac * s := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  have hrs : m.minFac ≤ s := Nat.minFac_le_div (by omega) hc
  have hrp : m.minFac.Prime := Nat.minFac_prime (by omega)
  refine ⟨s, ?_, hrs, hfac⟩
  by_contra hsp
  have hs2 := hrp.two_le.trans hrs
  have hsd : s ∣ m := ⟨m.minFac, by simpa [Nat.mul_comm] using hfac⟩
  have hsmall : m.minFac ≤ s.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (show s ≠ 1 by omega)).two_le
      ((Nat.minFac_dvd s).trans hsd)
  have hsq : m.minFac ^ 2 ≤ s :=
    (Nat.pow_le_pow_left hsmall 2).trans (Nat.minFac_sq_le_self (by omega) hsp)
  have hcube : m.minFac ^ 3 ≤ m := calc
    m.minFac ^ 3 = m.minFac * m.minFac ^ 2 := by rw [pow_succ']
    _ ≤ m.minFac * s := Nat.mul_le_mul_left _ hsq
    _ = m := hfac.symm
  exact (not_le_of_gt hrough) hcube

lemma prime_after_second_stage {M : ℕ} {F : Finset ℕ}
    (hrough : ∀ x ∈ F, M < x.minFac^3)
    (hclean : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧
      M < p^3 ∧ p^2 ≤ M ∧ p*q ∈ F)
    (x : ℕ) (hx : x ∈ F) (hx1 : 1 < x) (hxM : x ≤ M) : x.Prime := by
  by_contra hn
  obtain ⟨q, hq, hle, heq⟩ :=
    semiprime_of_rough_composite hx1 hn (hxM.trans_lt (hrough x hx))
  exact hclean ⟨x.minFac, q, Nat.minFac_prime hx1.ne', hq, hle, hrough x hx,
    (Nat.minFac_sq_le_self (by omega) hn).trans hxM, by rwa [← heq]⟩

theorem main : H1 → H2 → OMA.R_oeis_a175931_R1.H2 := by
  classical
  intro h1 h2 m hm
  let F (u : ℕ) : Finset ℕ := {6*u-1, 6*u+1, 6*(m-u)-1, 6*(m-u)+1}
  let S := (range m).filter fun u =>
    0 < u ∧ 2*u < m ∧ ∀ x ∈ F u, 6*m+1 < x.minFac^3
  let E := S.filter fun u => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧
    6*m+1 < p^3 ∧ p^2 ≤ 6*m+1 ∧ p*q ∈ F u
  have hsize : 20 < S.card := h1 m hm
  have hloss : 20 * E.card ≤ 19 * S.card := h2 m hm
  have hsub : E ⊆ S := filter_subset _ _
  have hleft : 1 < (S \ E).card := by
    have := card_sdiff_add_card_eq_card hsub
    omega
  have hsurv : ∀ u ∈ S \ E, 2*u < m ∧
      (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime := by
    intro u hu
    obtain ⟨hs, he⟩ := mem_sdiff.mp hu
    obtain ⟨hpos, hlt, hrough⟩ := (mem_filter.mp hs).2
    have good := prime_after_second_stage hrough (fun h => he (mem_filter.mpr ⟨hs, h⟩))
    exact ⟨hlt, good _ (by simp [F]) (by omega) (by omega),
      good _ (by simp [F]) (by omega) (by omega),
      good _ (by simp [F]) (by omega) (by omega),
      good _ (by simp [F]) (by omega) (by omega)⟩
  obtain ⟨u, hu, v, hv, hne⟩ := one_lt_card.mp hleft
  obtain ⟨hu2, hu1, hu3, hu4, hu5⟩ := hsurv u hu
  exact ⟨u, v, hne, hu2, (hsurv v hv).1, hu1, hu3, hu4, hu5, (hsurv v hv).2⟩

end OMA.R_oeis_a175931_R1_H2_R1
