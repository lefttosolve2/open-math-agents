import OMAReductions.R_oeis_a362527_R3
-- Credit: @billylubanski

/- Sieve at the cube root of the upper endpoint. Every remaining composite
   has a prime factor on each side of n. A surplus gives a quantitative
   lower bound for the number of primes strictly between the two squares. -/
open Finset
namespace OMA.R_oeis_a362527_R3_H1_R1

lemma split {n m : ℕ} (hn : 178 ≤ n) (hl : n^2 < m) (hu : m < (n+1)^2)
    (rough : (n+1)^2 ≤ m.minFac^3) (hc : ¬m.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ n ∧ n < q ∧ (n+1)^2 ≤ p^3 ∧ m = p*q := by
  have m1 : 1 < m := lt_trans (by nlinarith : 1 < n^2) hl
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have ps : p^2 ≤ m := Nat.minFac_sq_le_self (by omega) hc
  have pn : p ≤ n := by
    by_contra! h
    exact (hu.not_ge ((Nat.pow_le_pow_left h 2).trans ps))
  obtain ⟨q,eq⟩ : p ∣ m := Nat.minFac_dvd _
  have nq : n < q := by
    by_contra! h
    exact hl.not_ge (by rw [sq,eq]; exact Nat.mul_le_mul pn h)
  have hq : q.Prime := by
    by_contra h
    have small := Nat.minFac_sq_le_self (by omega : 0 < q) h
    have div : q.minFac ∣ m := (Nat.minFac_dvd _).trans (by rw [eq]; exact dvd_mul_left _ _)
    have cmp : p ≤ q.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : q ≠ 1)).two_le div
    have : p^3 ≤ m := by
      rw [pow_succ,eq,mul_comm p q]
      exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left cmp 2).trans small)
    exact hu.not_ge (rough.trans this)
  exact ⟨p,q,hp,hq,pn,nq,rough,eq⟩

/-- Lower sieve for integers with no prime divisor below the cube root. -/
def H1 : Prop := ∀ n : ℕ, 178 ≤ n →
  let S := (Ioo (n^2) ((n+1)^2)).filter fun m => (n+1)^2 ≤ m.minFac^3
  2*n ≤ (Nat.log 2 n + 1)*S.card

/-- Upper bound for a bilinear sum over prime pairs in a hyperbolic strip. -/
def H2 : Prop := ∀ n : ℕ, 178 ≤ n →
  let A := (Icc 2 n).filter fun p => p.Prime ∧ (n+1)^2 ≤ p^3
  let B := (Ioo n ((n+1)^2)).filter Nat.Prime
  let E := (A ×ˢ B).filter fun z => n^2 < z.1*z.2 ∧ z.1*z.2 < (n+1)^2
  2*(Nat.log 2 n + 1)*E.card ≤ 3*n

theorem lower_bound (lower : H1) (upper : H2) (n : ℕ) (hn : 178 ≤ n) :
    n ≤ 2*(Nat.log 2 n + 1)*((Ioo (n^2) ((n+1)^2)).filter Nat.Prime).card := by
  let S := (Ioo (n^2) ((n+1)^2)).filter fun m => (n+1)^2 ≤ m.minFac^3
  let P := (Ioo (n^2) ((n+1)^2)).filter Nat.Prime
  let A := (Icc 2 n).filter fun p => p.Prime ∧ (n+1)^2 ≤ p^3
  let B := (Ioo n ((n+1)^2)).filter Nat.Prime
  let E := (A ×ˢ B).filter fun z => n^2 < z.1*z.2 ∧ z.1*z.2 < (n+1)^2
  have sub : S ⊆ P ∪ E.image (fun z => z.1*z.2) := by
    intro m hm
    obtain ⟨hI,hr⟩ := mem_filter.mp hm
    obtain ⟨hl,hu⟩ := mem_Ioo.mp hI
    by_cases prime : m.Prime
    · exact mem_union_left _ (mem_filter.mpr ⟨hI,prime⟩)
    obtain ⟨p,q,hp,hq,pn,nq,hp3,rfl⟩ := split hn hl hu hr prime
    have qu := lt_of_le_of_lt (Nat.le_mul_of_pos_left q hp.pos) hu
    apply mem_union_right
    refine mem_image.mpr ⟨(p,q),mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩, hl,hu⟩,rfl⟩
    · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,pn⟩,hp,hp3⟩
    · exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨nq,qu⟩,hq⟩
  have le : S.card ≤ P.card + E.card :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  let L := Nat.log 2 n + 1
  have sl : 2*n ≤ L*S.card := lower n hn
  have eu : 2*L*E.card ≤ 3*n := upper n hn
  have bound := Nat.mul_le_mul_left L le
  rw [Nat.mul_add] at bound
  change n ≤ 2*L*P.card
  rw [Nat.mul_assoc] at eu ⊢
  omega

theorem main : H1 → H2 → OMA.R_oeis_a362527_R3.H1 := by
  intro lower upper n hn
  have h := lower_bound lower upper n hn
  let P := (Ioo (n^2) ((n+1)^2)).filter Nat.Prime
  have pos : 0 < P.card := by
    by_contra! zero
    change n ≤ 2*(Nat.log 2 n+1)*P.card at h
    rw [show P.card = 0 by omega, mul_zero] at h
    omega
  obtain ⟨p,hp⟩ := card_pos.mp pos
  exact ⟨p,(mem_filter.mp hp).2,mem_Ioo.mp (mem_filter.mp hp).1⟩

end OMA.R_oeis_a362527_R3_H1_R1
