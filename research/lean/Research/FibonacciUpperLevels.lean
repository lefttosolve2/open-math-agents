import Research.FibonacciPairReservations

namespace FibonacciPairReservations

open FibonacciInertPayments FibonacciQuarticDirections FibonacciRecipientPacking

/-- Every active prime-power level above both one and the candidate valuation
requires a repeated recipient outside the reserved set. The sum uses natural
subtraction so a prime with no such level contributes zero. -/
theorem upper_levels_above_exponent {n : ℕ} (hn : 0<n) (J : Finset ℕ) (pos : ∀ u∈J, 0<u)
    (balance : (∏ b ∈ n.primeFactors, (b^(n.factorization b)+1)) = 2*n)
    (rows : ∀ b : ℕ, b.Prime → (∃ u∈J, b∣u.fib) → b∈n.primeFactors)
    (saturated : ∀ b : ℕ, b.Prime → 2<b → (∃u∈J, b∣u.fib) →
      (b%3=2 ∨ b%5=4) → Even (n.factorization b))
    (S B : Finset ℕ) (cap : S.card≤57) (sub : B⊆S)
    (repeated : ∀ b : ℕ, b.Prime → 2<b → 2≤n.factorization b → b∈S)
    (blocked : ∀ b∈B, ∀ l j : ℕ, l.Prime → (∃u∈J, b∣u.fib) → ¬PrimitiveAt b (l^(j+2))) :
    let M := J.lcm id
    let L := activeIndexPrimes M
    (∑ l∈L, (M.factorization l - max 1 (n.factorization l))) + B.card ≤ 57 := by
  classical
  let M := J.lcm id
  let L := activeIndexPrimes M
  let A := L.sigma (fun l => Finset.range (M.factorization l - max 1 (n.factorization l)))
  have mp : 0 < M := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun u hu => (pos u hu).ne'))
  let signal (b : ℕ) := ∃ u∈J, b∣u.fib
  have data (a : A) : a.val.1.Prime ∧ 5<a.val.1 ∧ a.val.1%40≠1 ∧ a.val.1%40≠39 ∧
      a.val.1^(a.val.2+(max 1 (n.factorization a.val.1))+1) ∣ M := by
    obtain ⟨hl,hj⟩ := Finset.mem_sigma.mp a.property
    obtain ⟨pf,big,lo,hi⟩ := Finset.mem_filter.mp hl
    have lp := Nat.prime_of_mem_primeFactors pf
    have lim := Finset.mem_range.mp hj
    exact ⟨lp,big,lo,hi,(lp.pow_dvd_iff_le_factorization mp.ne').mpr (by omega)⟩
  have wit (a : A) : ∃ b∈S \ B, PrimitiveAt b (a.val.1^(a.val.2+(max 1 (n.factorization a.val.1))+1)) := by
    obtain ⟨lp,big,lo,hi,power⟩ := data a
    obtain ⟨b,qp,large,_,pr,pay⟩ := active_witness lp big lo hi signal saturated (a.val.2+max 1 (n.factorization a.val.1))
    obtain ⟨u,hu,hp⟩ := lcm_level pos lp power
    have sig : signal b := ⟨u,hu,pr.2.1.trans (Nat.fib_dvd _ _ hp)⟩
    have mem := rows b qp sig
    have even : Even (n.factorization b) := by
      by_contra h
      have odd := Nat.not_even_iff_odd.mp h
      have div := pay sig odd
      have bill := paid_valuation hn lp (by omega) balance {a.val.2+max 1 (n.factorization a.val.1)} (fun _ => b)
        (by simpa only [Finset.coe_singleton] using (Set.injOn_singleton (fun _ : ℕ => b) (a.val.2+max 1 (n.factorization a.val.1)))) (fun _ _ => mem) (fun _ _ => odd) (by
          intro j hj
          rw [Finset.mem_singleton.mp hj]
          exact div)
      simp at bill
      omega
    have expo := qp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors mem)
    exact ⟨b,Finset.mem_sdiff.mpr ⟨repeated b qp large (by rcases even with ⟨z,eq⟩; omega),
      fun hb => blocked b hb _ (a.val.2+max 1 (n.factorization a.val.1)-1) lp sig (by convert pr using 1; congr 1; omega)⟩,pr⟩
  let f (a : A) : ↥(S \ B) := ⟨(wit a).choose,(wit a).choose_spec.1⟩
  have inj : Function.Injective f := by
    intro a b same
    have eq := congrArg Subtype.val same
    change (wit a).choose=(wit b).choose at eq
    have pr := (wit a).choose_spec.2
    rw [eq] at pr
    have both := (data a).1.pow_inj (data b).1 (pr.unique (wit b).choose_spec.2)
    have beq := both.2
    rw [both.1] at beq
    exact Subtype.ext (Sigma.ext both.1 (heq_of_eq (by omega)))
  have count := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_coe, A, Finset.card_sigma, Finset.card_range] at count
  have remaining := Finset.card_sdiff_add_card_eq_card sub
  change (∑ l ∈ L, (M.factorization l - max 1 (n.factorization l))) + B.card ≤ 57
  omega


/-- Restriction of the surplus to the active primes absent or simple in the
candidate. -/
theorem small_exponent_sum_le (n M : ℕ) :
    (∑ l∈(activeIndexPrimes M).filter (fun l => n.factorization l≤1), (M.factorization l-1)) ≤
      ∑ l∈activeIndexPrimes M, (M.factorization l - max 1 (n.factorization l)) := by
  classical
  let L := (activeIndexPrimes M).filter (fun l => n.factorization l≤1)
  calc
    _ = ∑ l∈L, (M.factorization l - max 1 (n.factorization l)) := by
      apply Finset.sum_congr rfl
      intro l hl
      have bound := (Finset.mem_filter.mp hl).2
      rw [max_eq_left bound]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; omega)

/-- Index primes occurring at most once in the candidate cannot be paid by an
odd-exponent row at any level above one. The exact-rank recipients inject into
the repeated bases after the specified reservations. -/
theorem upper_level_count {n : ℕ} (hn : 0<n) (J : Finset ℕ) (pos : ∀ u∈J, 0<u)
    (balance : (∏ b ∈ n.primeFactors, (b^(n.factorization b)+1)) = 2*n)
    (rows : ∀ b : ℕ, b.Prime → (∃ u∈J, b∣u.fib) → b∈n.primeFactors)
    (saturated : ∀ b : ℕ, b.Prime → 2<b → (∃u∈J, b∣u.fib) →
      (b%3=2 ∨ b%5=4) → Even (n.factorization b))
    (S B : Finset ℕ) (cap : S.card≤57) (sub : B⊆S)
    (repeated : ∀ b : ℕ, b.Prime → 2<b → 2≤n.factorization b → b∈S)
    (blocked : ∀ b∈B, ∀ l j : ℕ, l.Prime → (∃u∈J, b∣u.fib) → ¬PrimitiveAt b (l^(j+2))) :
    let M := J.lcm id
    let L := (activeIndexPrimes M).filter (fun l => n.factorization l≤1)
    (∑ l∈L, (M.factorization l-1)) + B.card ≤ 57 := by
  have global := upper_levels_above_exponent hn J pos balance rows saturated S B cap sub repeated blocked
  dsimp only at global ⊢
  exact (Nat.add_le_add_right (small_exponent_sum_le n (J.lcm id)) B.card).trans global

/-- A reciprocal Fibonacci prime has a prime Fibonacci rank, so it is never an
upper-level recipient, with no comparison between the sizes of the pairs. -/
theorem paired_not_upper {I : Finset ℕ} (branch : ∀ i∈I,i%90=89)
    (primes : ∀ i∈I,i.Prime ∧ (i+2).Prime) {b : ℕ} (hb : b∈pairPool I)
    {l j : ℕ} (lp : l.Prime) : ¬PrimitiveAt b (l^(j+2)) := by
  have rank (r : ℕ) (rp : r.Prime) (big : 5 ≤ r) : ¬PrimitiveAt r.fib (l^(j+2)) := by
    intro pr
    have eq := pr.unique (fibonacci_own_rank big)
    have single : l∣r := by rw [←eq]; exact dvd_pow_self l (by omega)
    have id := (Nat.prime_dvd_prime_iff_eq lp rp).mp single
    subst r
    have less : l^2 ≤ l^(j+2) := Nat.pow_le_pow_right lp.pos (by omega)
    have two := lp.two_le
    rw [pow_two] at less
    nlinarith
  rcases Finset.mem_union.mp hb with left|right
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp left
    exact rank i (primes i hi).1 (by have := branch i hi; omega)
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp right
    exact rank (i+2) (primes i hi).2 (by have := branch i hi; omega)

end FibonacciPairReservations
#print axioms FibonacciPairReservations.upper_level_count
#print axioms FibonacciPairReservations.paired_not_upper
