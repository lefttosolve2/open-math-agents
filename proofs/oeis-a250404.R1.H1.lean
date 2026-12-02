import OMAReductions.R_oeis_a250404_R1

-- Step oeis-a250404.R1.H1: hypothesis H1 of reduction oeis-a250404.R1
-- Credit: @crapimge
--
-- H1 : 4294967295 ∈ {k : ℕ | IsTerm k}, i.e. the set of totients of the divisors of
-- k = 4294967295 equals the set of proper divisors of k + 1 = 2 ^ 32.
--
-- 4294967295 = 3 * 5 * 17 * 257 * 65537 is a product of five distinct primes, and
-- 3 - 1 = 2 = 2^1, 5 - 1 = 4 = 2^2, 17 - 1 = 16 = 2^4, 257 - 1 = 256 = 2^8,
-- 65537 - 1 = 65536 = 2^16.  The totients of the 32 divisors are therefore the products
-- 2^S where S runs over the subset sums of {1, 2, 4, 8, 16}, i.e. exactly 2^0, ..., 2^31,
-- which are the proper divisors of 2^32.

open Nat Finset
open scoped Pointwise

/-- `image₂` is the image of the product of the two finite sets. -/
lemma image₂_eq_image_prod {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (f : α → β → γ) (s : Finset α) (t : Finset β) :
    image₂ f s t = (s ×ˢ t).image (fun p : α × β => f p.1 p.2) := rfl

/-- The totients of the divisors of a product of coprime numbers are the products of the
totients of the divisors of the factors. -/
lemma totient_image_mul {a b : ℕ} (h : a.Coprime b) :
    (a * b).divisors.image Nat.totient =
      a.divisors.image Nat.totient * b.divisors.image Nat.totient := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.mul_def, Finset.image_image]
  simp only [Function.comp_def]
  rw [← image₂_eq_image_prod (f := fun x y : ℕ => Nat.totient (x * y)),
    ← image₂_eq_image_prod (f := fun x y : ℕ => x * y), Finset.image₂_image_left,
    Finset.image₂_image_right]
  apply Finset.image₂_congr
  intro x hx y hy
  exact Nat.totient_mul ((h.coprime_dvd_left (Nat.mem_divisors.mp hx).1).coprime_dvd_right
    (Nat.mem_divisors.mp hy).1)

/-- The totients of the divisors of a prime are `1` and `p - 1`. -/
lemma totient_image_prime {p : ℕ} (hp : p.Prime) :
    (Nat.divisors p).image Nat.totient = {1, p - 1} := by
  rw [hp.divisors, Finset.image_insert, Finset.image_singleton,
    Nat.totient_one, Nat.totient_prime hp]

set_option maxHeartbeats 1000000 in
/-- The totients of the divisors of `3 * 5 * 17 * 257 * 65537` are the products of the sets
`{1, 2}`, `{1, 4}`, `{1, 16}`, `{1, 256}` and `{1, 65536}`. -/
lemma totient_image_prod :
    (Nat.divisors (3 * 5 * 17 * 257 * 65537)).image Nat.totient =
      ({1, 2} : Finset ℕ) * ({1, 4} : Finset ℕ) * ({1, 16} : Finset ℕ) *
        ({1, 256} : Finset ℕ) * ({1, 65536} : Finset ℕ) := by
  have h3 : Nat.Prime 3 := by norm_num
  have h5 : Nat.Prime 5 := by norm_num
  have h17 : Nat.Prime 17 := by norm_num
  have h257 : Nat.Prime 257 := by norm_num
  have h65537 : Nat.Prime 65537 := by norm_num
  have c35 : Nat.Coprime 3 5 := by decide
  have c3517 : Nat.Coprime (3 * 5) 17 := by decide
  have c3517257 : Nat.Coprime (3 * 5 * 17) 257 := by decide
  have c351725765537 : Nat.Coprime (3 * 5 * 17 * 257) 65537 := by decide
  rw [totient_image_mul c351725765537, totient_image_mul c3517257,
    totient_image_mul c3517, totient_image_mul c35, totient_image_prime h3,
    totient_image_prime h5, totient_image_prime h17, totient_image_prime h257,
    totient_image_prime h65537]

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_oeis_a250404_R1.H1 := by
  unfold OMA.R_oeis_a250404_R1.H1 OMA.S_oeis_a250404.IsTerm
  refine ⟨by norm_num, ?_⟩
  have hk : (4294967295 : ℕ) = 3 * 5 * 17 * 257 * 65537 := by norm_num
  have hk1 : (4294967295 : ℕ) + 1 = 2 ^ 32 := by norm_num
  rw [hk, hk1, totient_image_prod, Nat.properDivisors_prime_pow (by norm_num : Nat.Prime 2),
    Finset.map_eq_image]
  decide
