import OMAReductions.R_oeis_a243403_R1

-- Reduction oeis-a243403.R1.H2.R1 of step oeis-a243403.R1.H2
-- Credit: @connoranderson
--
-- Let m = q - 1 with q the nth prime. The d-th subgroup count C(d)
-- should be close to |P| / d. Test the two signed errors separately,
-- splitting on the parity of d. No primitive-root predicate occurs
-- in either estimate. The even divisors apply the square exclusion.
--
-- Both inequalities hold asymptotically on paper. See Fouvry, Kowalski
-- and Michel, Algebraic trace functions over the primes, Cor. 1.12
-- (arXiv:1211.6043). X(n-X) has a simple root at n nonzero modulo q,
-- so the estimate applies uniformly to all nontrivial characters.
-- Orthogonality and the divisor bound yield o(phi(m) |P|) per sum.
-- An effective threshold joined to a finite check is still needed.

namespace OMA.R_oeis_a243403_R1_H2_R1

open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- One-sided error bound on the odd squarefree divisor terms. -/
def H1 : Prop := ∀ n : ℕ, 2000 < n →
  let q := Nat.nth Nat.Prime (n - 1)
  let m := q - 1
  let P := (range n).filter Nat.Prime
  let C := fun d : ℕ =>
    (P.filter fun p => ((p * (n - p) : ℕ) : ZMod q) ^ (m / d) = 1).card
  2 * (∑ d ∈ m.divisors with d % 2 = 1,
    μ d * (((m / d : ℕ) : ℤ) * P.card - (m : ℤ) * C d)) < (m.totient : ℤ) * P.card

/-- One-sided error bound on the even squarefree divisor terms. -/
def H2 : Prop := ∀ n : ℕ, 2000 < n →
  let q := Nat.nth Nat.Prime (n - 1)
  let m := q - 1
  let P := (range n).filter Nat.Prime
  let C := fun d : ℕ =>
    (P.filter fun p => ((p * (n - p) : ℕ) : ZMod q) ^ (m / d) = 1).card
  2 * (∑ d ∈ m.divisors with ¬ d % 2 = 1,
    μ d * (((m / d : ℕ) : ℤ) * P.card - (m : ℤ) * C d)) < (m.totient : ℤ) * P.card

theorem mobius_main_term (m : ℕ) (hm : 0 < m) :
    ∑ d ∈ m.divisors, μ d * ((m / d : ℕ) : ℤ) = m.totient := by
  have h : ∀ k : ℕ, 0 < k → (∑ d ∈ k.divisors, (d.totient : ℤ)) = (k : ℤ) := by
    intro k _
    exact_mod_cast Nat.sum_totient k
  have h' := (sum_eq_iff_sum_mul_moebius_eq (f := fun k => (k.totient : ℤ))
    (g := fun k => (k : ℤ))).mp h m hm
  rw [← Nat.sum_divisorsAntidiagonal (fun a b => μ a * (b : ℤ))]
  simpa only [Int.cast_id] using h'

theorem detect_order {G : Type} [CommMonoid G] [DecidableEq G]
    (x : G) (m : ℕ) (hm : 0 < m) (hx : x ^ m = 1) :
    (∑ d ∈ m.divisors, if x ^ (m / d) = 1 then μ d else 0) =
      (if orderOf x = m then (1 : ℤ) else 0) := by
  have hr : orderOf x ∣ m := orderOf_dvd_iff_pow_eq_one.mpr hx
  have hrp : 0 < orderOf x := Nat.pos_of_dvd_of_pos hr hm
  have hmp : 0 < m / orderOf x := Nat.div_pos (Nat.le_of_dvd hm hr) hrp
  have he : m.divisors.filter (fun d => x ^ (m / d) = 1) =
      (m / orderOf x).divisors := by
    ext d
    rw [mem_filter]
    by_cases hd : d ∈ m.divisors
    · rw [and_iff_right hd, ← orderOf_dvd_iff_pow_eq_one,
        Nat.dvd_div_iff_mul_dvd (Nat.dvd_of_mem_divisors hd),
        Nat.mem_divisors, and_iff_left hmp.ne', Nat.dvd_div_iff_mul_dvd hr, mul_comm]
    · exact iff_of_false (fun h => hd h.1)
        (fun h => hd (Nat.divisors_subset_of_dvd hm.ne' (Nat.div_dvd_of_dvd hr) h))
  have heq : m / orderOf x = 1 ↔ orderOf x = m := by
    rw [Nat.div_eq_iff_eq_mul_left hrp hr, one_mul, eq_comm]
  rw [← sum_filter, he, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]
  simp only [heq]

theorem count_roots {G : Type} [CommMonoid G] [DecidableEq G]
    (P : Finset ℕ) (f : ℕ → G) (m : ℕ) (hm : 0 < m) (hf : ∀ p ∈ P, f p ^ m = 1) :
    (∑ d ∈ m.divisors, μ d * ((P.filter (fun p => f p ^ (m / d) = 1)).card : ℤ)) =
      ((P.filter fun p => orderOf (f p) = m).card : ℤ) := by
  simp_rw [← sum_boole, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun p hp => detect_order (f p) m hm (hf p hp)

theorem fermat_products (n : ℕ) :
    let q := Nat.nth Nat.Prime (n - 1)
    ∀ p ∈ (range n).filter Nat.Prime, ((p * (n - p) : ℕ) : ZMod q) ^ (q - 1) = 1 := by
  intro q p hp
  have hq : Nat.Prime q := Nat.prime_nth_prime _
  let _ : Fact q.Prime := ⟨hq⟩
  have hlt : n < q := by
    have := Nat.add_two_le_nth_prime (n - 1)
    unfold q
    omega
  obtain ⟨hltp, hp'⟩ := mem_filter.mp hp
  have hp0 := hp'.pos
  have hpn := mem_range.mp hltp
  apply ZMod.pow_card_sub_one_eq_one
  rw [Ne, ZMod.natCast_eq_zero_iff, hq.dvd_mul]
  exact not_or.mpr ⟨fun hd => (Nat.not_le.mpr (hpn.trans hlt)) (Nat.le_of_dvd hp0 hd),
    fun hd => (Nat.not_le.mpr (show n - p < q by omega)) (Nat.le_of_dvd (by omega) hd)⟩

theorem discrepancy {G : Type} [CommMonoid G] [DecidableEq G]
    (P : Finset ℕ) (f : ℕ → G) (m : ℕ) (hm : 0 < m) (hf : ∀ p ∈ P, f p ^ m = 1) :
    let C := fun d : ℕ => (P.filter fun p => f p ^ (m / d) = 1).card
    (∑ d ∈ m.divisors, μ d * (((m / d : ℕ) : ℤ) * P.card - (m : ℤ) * C d)) =
      (m.totient : ℤ) * P.card - (m : ℤ) * (P.filter fun p => orderOf (f p) = m).card := by
  intro C
  rw [← mobius_main_term m hm, ← count_roots P f m hm hf, sum_mul, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  unfold C
  ring

theorem main : H1 → H2 → OMA.R_oeis_a243403_R1.H2 := by
  intro h₁ h₂ n hn
  let q := Nat.nth Nat.Prime (n - 1)
  let m := q - 1
  let P := (range n).filter Nat.Prime
  let f : ℕ → ZMod q := fun p => ((p * (n - p) : ℕ) : ZMod q)
  let C := fun d : ℕ => (P.filter fun p => f p ^ (m / d) = 1).card
  let L := fun d : ℕ => μ d * (((m / d : ℕ) : ℤ) * P.card - (m : ℤ) * C d)
  have hm : 0 < m := Nat.sub_pos_of_lt (Nat.prime_nth_prime (n - 1)).one_lt
  have ht : 2 * (∑ d ∈ m.divisors, L d) < 2 * ((m.totient : ℤ) * P.card) := by
    rw [← sum_filter_add_sum_filter_not _ (fun d => d % 2 = 1) L, mul_add, two_mul ((m.totient : ℤ) * P.card)]
    exact add_lt_add (h₁ n hn) (h₂ n hn)
  have hd : (∑ d ∈ m.divisors, L d) = (m.totient : ℤ) * P.card -
      (m : ℤ) * (P.filter fun p => orderOf (f p) = m).card :=
    discrepancy P f m hm (fermat_products n)
  rw [hd] at ht
  have hpos : 0 < (P.filter fun p => orderOf (f p) = m).card := by
    by_contra! hc
    rw [Nat.eq_zero_of_le_zero hc, Nat.cast_zero, mul_zero, sub_zero] at ht
    exact lt_irrefl _ ht
  obtain ⟨p, hp⟩ := card_pos.mp hpos
  obtain ⟨hpP, hord⟩ := mem_filter.mp hp
  obtain ⟨hpn, hpr⟩ := mem_filter.mp hpP
  exact ⟨p, hpr, mem_range.mp hpn, IsPrimitiveRoot.iff_orderOf.mpr hord⟩

end OMA.R_oeis_a243403_R1_H2_R1
