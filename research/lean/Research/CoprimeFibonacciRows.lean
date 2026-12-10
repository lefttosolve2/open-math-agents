import Research.SharedFibonacciDonorCertificate
import Research.SharedDonorDirections

namespace FibonacciPairReservations

open FibonacciRecipientPacking FibonacciDonorRanks

namespace MaxPairFamily

variable {n x y : ℕ} {I J S : Finset ℕ} (C : MaxPairFamily n x y I J S)

private theorem list_product_mod {l : List ℕ} (one : ∀ q ∈ l, q % 64 = 1) :
    l.prod % 64 = 1 := by
  induction l with
  | nil => decide
  | cons a l ih =>
    rw [List.prod_cons, Nat.mul_mod, one a (by simp), ih (fun q h => one q (by simp [h]))]

include C

/-- Two different square rows in a maximal family cannot share a large prime
in their reduced indices. The binary row is used only for its residue modulo 64. -/
theorem not_shares_reduced_prime {a p : ℕ} (sixteen : 16 ∣ a) (binary : BinaryWitness S a)
    (pp : p.Prime) (gt : 5 < p) : ¬ SharesReducedRows I p := by
  intro share
  obtain ⟨z, slot, zp, _, _, sixty⟩ := C.binary_occupies_slot sixteen binary
  have zpos := zp.pos
  have zmod : z % 64 = 1 := by omega
  have lookup {q : ℕ} (hq : BoundedDonor q) (four : q % 4 = 1) : q ∈ candidates :=
    mem_candidates hq.prime hq.child hq.low hq.high hq.residue four
  have witness : ∃ w : ℕ, 0 < w ∧ w % 2 = 1 ∧ w ∣ (3*p).fib ∧
      w.Coprime candidates.prod ∧ w % 64 ≠ 1 := by
    rcases C.shared_prime_donor_mod_four pp gt share with ⟨four, rank⟩ | ⟨four, rank⟩
    · exact missing_fibonacci_factor (lookup C.donorX four) pp gt rank
    · exact missing_fibonacci_factor (lookup C.donorY four) pp gt rank
  obtain ⟨w, wp, odd, div, cop, residue⟩ := witness
  apply residue
  rw [← Nat.prod_primeFactorsList wp.ne']
  apply list_product_mod
  intro q hq
  have qp := Nat.prime_of_mem_primeFactorsList hq
  have qw := Nat.dvd_of_mem_primeFactorsList hq
  have big : 2 < q := by
    have := qp.two_le
    by_contra! bad
    have eq : q = 2 := by omega
    subst q
    have := Nat.mod_eq_zero_of_dvd qw
    omega
  have inFib := qw.trans div
  have four := shared_factor_mod_four pp gt qp big inFib
  have no (mem : q ∈ candidates) : False :=
    qp.ne_one (Nat.eq_one_of_dvd_coprimes cop qw (List.dvd_prod mem))
  rcases C.shared_factor_support pp gt share slot qp big inFib with hx | hy | hz
  · subst q
    exact (no (lookup C.donorX four)).elim
  · subst q
    exact (no (lookup C.donorY four)).elim
  · simpa [hz] using zmod

/-- The reduced indices belonging to distinct actual square-row bases are pairwise
coprime in a maximal 27-pair family with the H1 binary witness. -/
theorem coprime_reduced_rows {a b c u v : ℕ} (sixteen : 16 ∣ a) (binary : BinaryWitness S a)
    (distinct : b ≠ c) (left : ReducedSource I b u) (right : ReducedSource I c v) :
    u.Coprime v := by
  exact C.coprime_of_no_shared_large (fun p pp gt => C.not_shares_reduced_prime sixteen binary pp gt)
    distinct left right

/-- Two distinct paired residual Fibonacci cofactors share exactly their single
factor of two. In particular an odd exterior prime can occur in at most one. -/
theorem residual_fibonacci_gcd {a b c u v : ℕ} (sixteen : 16 ∣ a) (binary : BinaryWitness S a)
    (distinct : b ≠ c) (left : ReducedSource I b u) (right : ReducedSource I c v) :
    (3*u).fib.gcd (3*v).fib = 2 := by
  rw [← Nat.fib_gcd, Nat.gcd_mul_left, (C.coprime_reduced_rows sixteen binary distinct left right).gcd_eq_one]
  decide

/-- Every divisor greater than two of a paired residual Fibonacci cofactor
identifies its square-row base uniquely. -/
theorem residual_divisor_unique {a b c u v q : ℕ} (sixteen : 16 ∣ a) (binary : BinaryWitness S a)
    (big : 2 < q) (left : ReducedSource I b u) (right : ReducedSource I c v)
    (du : q ∣ (3*u).fib) (dv : q ∣ (3*v).fib) : b = c := by
  by_contra ne
  have divisor := Nat.dvd_gcd du dv
  rw [C.residual_fibonacci_gcd sixteen binary ne left right] at divisor
  have := Nat.le_of_dvd (by decide : 0 < 2) divisor
  omega

private theorem exterior_payment {q b : ℕ} (qp : q.Prime) (exterior : q ∉ pairPool I)
    (mem : b ∈ pairPool I) (pay : q ∣ b^2+1) :
    ∃ u, ReducedSource I b u ∧ q ∣ (3*u).fib := by
  have other {d : ℕ} (hd : d ∈ pairPool I) : ¬ q ∣ d := by
    have pf : d ∈ n.primeFactors := Finsupp.mem_support_iff.mpr (by rw [C.exactTwo d hd]; decide)
    intro divides
    have eq := (Nat.prime_dvd_prime_iff_eq qp (Nat.prime_of_mem_primeFactors pf)).mp divides
    exact exterior (eq ▸ hd)
  rcases Finset.mem_union.mp mem with first | second
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp first
    have br := C.branch i hi
    have rows := odd_fibonacci_pair_rows (i:=i) (Nat.odd_iff.mpr (by omega)) (by omega)
    rw [rows.1] at pay
    refine ⟨(i-2)/3, ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
    rw [show 3*((i-2)/3)=i-2 by omega]
    exact (qp.dvd_mul.mp pay).resolve_right (other (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)))
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp second
    have br := C.branch i hi
    have rows := odd_fibonacci_pair_rows (i:=i) (Nat.odd_iff.mpr (by omega)) (by omega)
    rw [rows.2] at pay
    refine ⟨(i+4)/3, ⟨i, hi, Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
    rw [show 3*((i+4)/3)=i+4 by omega]
    exact (qp.dvd_mul.mp pay).resolve_left (other (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)))

/-- A fixed odd prime outside the 54 paired bases receives a contribution
from at most one of their complete square-plus-one rows. -/
theorem exterior_square_row_count {a q : ℕ} (sixteen : 16 ∣ a) (binary : BinaryWitness S a)
    (qp : q.Prime) (big : 2 < q) (exterior : q ∉ pairPool I) :
    ((pairPool I).filter (fun b => q ∣ b^2+1)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro b hb c hc
  obtain ⟨bm, bp⟩ := Finset.mem_filter.mp hb
  obtain ⟨cm, cp⟩ := Finset.mem_filter.mp hc
  obtain ⟨u, left, du⟩ := C.exterior_payment qp exterior bm bp
  obtain ⟨v, right, dv⟩ := C.exterior_payment qp exterior cm cp
  exact C.residual_divisor_unique sixteen binary big left right du dv

end MaxPairFamily
end FibonacciPairReservations
