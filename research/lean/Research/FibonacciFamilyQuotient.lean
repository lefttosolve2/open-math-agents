import Research.FibonacciQuarticDirections

/-! A single budget for the least common multiple of all the reduced indices
arising from reciprocal-square pairs in one unitary-perfect candidate. -/

namespace FibonacciQuarticDirections

open FibonacciInertPayments FibonacciRecipientPacking

theorem lcm_level {J : Finset ℕ} (pos : ∀ u ∈ J, 0<u) {l j : ℕ}
    (lp : l.Prime) (power : l^(j+1) ∣ J.lcm id) : ∃ u ∈ J, l^(j+1) ∣ u := by
  have nz : J.lcm id ≠ 0 := Finset.lcm_ne_zero_iff.mpr (fun u hu => (pos u hu).ne')
  have ht := (lp.pow_dvd_iff_le_factorization nz).mp power
  rw [Finset.factorization_lcm (f:=id) (fun u hu => (pos u hu).ne') l] at ht
  have hs : j < J.sup (fun u : ℕ => u.factorization l) := ht
  obtain ⟨u,hu,lt⟩ := Finset.lt_sup_iff.mp hs
  exact ⟨u,hu,(lp.pow_dvd_iff_le_factorization (pos _ hu).ne').mpr lt⟩

theorem fibonacci_own_rank {i : ℕ} (big : 5 ≤ i) : PrimitiveAt i.fib i := by
  refine ⟨by omega,dvd_refl _,?_⟩
  intro u pos lt div
  have bound := Nat.le_of_dvd (Nat.fib_pos.mpr pos) div
  by_cases h : 2≤u
  · exact (not_le_of_gt ((Nat.fib_lt_fib h).mpr lt)) bound
  · have eq : u=1 := by omega
    have size := Nat.le_fib_self big
    simp [eq] at bound
    omega

/-- For a finite family of reduced indices, all their prime-power directions
share one budget. The two largest-pair Fibonacci bases are reserved by rank. -/
theorem family_quotient_bound {n I : ℕ} (hn : 0<n) (bigI : 5≤I) (J : Finset ℕ)
    (pos : ∀ u ∈ J, 0<u) (odd : ∀ u ∈ J, u%2=1) (no5 : ∀ u ∈ J, u%5≠0)
    (below : ∀ u ∈ J, u<I)
    (small3 : n.factorization 3=1) (small5 : n.factorization 5=1)
    (small19 : n.factorization 19=1)
    (balance : (∏ b ∈ n.primeFactors, (b^(n.factorization b)+1)) = 2*n)
    (rows : ∀ b : ℕ, b.Prime → (∃ u ∈ J, b∣u.fib) → b∈n.primeFactors)
    (S : Finset ℕ) (cap : S.card ≤ 57) (pm : I.fib∈S) (tm : (I+2).fib∈S)
    (repeated : ∀ b : ℕ, b.Prime → 2<b → 2≤n.factorization b → b∈S) :
    let M := J.lcm id
    (∃ deficit : ℕ → ℕ, (∑ l ∈ activeIndexPrimes M, deficit l) ≤ 55 ∧
      ∀ l ∈ activeIndexPrimes M, deficit l ≤ M.factorization l ∧
      (M.factorization l-deficit l)*(M.factorization l-deficit l+1) ≤ 2*n.factorization l) ∧
    (∑ l ∈ activeIndexPrimes M, (M/M.gcd n).factorization l) ≤ 55 ∧
    ((activeIndexPrimes M).filter (fun l => 2 ≤ M.factorization l)).card ≤ 110 := by
  classical
  let p := I.fib
  let t := (I+2).fib
  have pRank : PrimitiveAt p I := fibonacci_own_rank bigI
  have tRank : PrimitiveAt t (I+2) := fibonacci_own_rank (i:=I+2) (by omega)
  have pSize : I ≤ p := Nat.le_fib_self bigI
  have tSize : I ≤ t := (show I ≤ I+2 by omega).trans (Nat.le_fib_self (n:=I+2) (by omega))
  have distinct : p≠t := ((Nat.fib_lt_fib (show 2≤I by omega)).mpr (show I<I+2 by omega)).ne
  let M := J.lcm id
  have mpos : 0 < M := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun u hu => (pos u hu).ne'))
  let signal (b : ℕ) := ∃ u ∈ J, b∣u.fib
  let R := S \ {p,t}
  have reserved : ({p,t} : Finset ℕ) ⊆ S := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact pm
    · simpa [Finset.mem_singleton.mp hw] using tm
  have slots : R.card ≤ 55 := by
    have eq := Finset.card_sdiff_add_card_eq_card reserved
    simp [distinct] at eq
    dsimp [R]; omega
  have data {l : ℕ} (hl : l∈activeIndexPrimes M) : l.Prime ∧ 5<l ∧ l%40≠1 ∧ l%40≠39 := by
    obtain ⟨mem,res⟩ := Finset.mem_filter.mp hl
    exact ⟨Nat.prime_of_mem_primeFactors mem,res⟩
  have saturation (b : ℕ) (bp : b.Prime) (_ : 2<b) (sig : signal b) (res : b%3=2 ∨ b%5=4) :
      Even (n.factorization b) := by
    obtain ⟨u,hu,div⟩ := sig
    exact saturated_rows hn (odd u hu) (odd u hu) (no5 u hu) (no5 u hu) small3 small5 small19
      balance (fun q qp hd => rows q qp ⟨u,hu,hd.elim id id⟩) bp (Or.inl div) res
  obtain ⟨d,budget,cost⟩ := joint_index_budget hn mpos signal balance rows
    (activeIndexPrimes M) R (fun _ => True) (fun l hl => ⟨(data hl).1,by have := (data hl).2.1; omega⟩)
    (by
      intro l hl j b power pr
      obtain ⟨u,hu,du⟩ := lcm_level pos (data hl).1 power
      exact ⟨u,hu,pr.2.1.trans (Nat.fib_dvd _ _ du)⟩)
    (fun _ hl j => active_witness (data hl).1 (data hl).2.1 (data hl).2.2.1 (data hl).2.2.2
      signal saturation j)
    (by
      intro b bp big _ sig even
      have mem := rows b bp sig
      have expo := bp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors mem)
      obtain ⟨u,hu,div⟩ := sig
      have pit := below u hu
      have np : b≠p := by rintro rfl; exact pRank.2.2 u (pos u hu) pit div
      have nt : b≠t := by rintro rfl; exact tRank.2.2 u (pos u hu) (by omega) div
      exact Finset.mem_sdiff.mpr ⟨repeated b bp big (by rcases even with ⟨z,eq⟩; omega),by simp [np,nt]⟩)
  refine ⟨⟨d,budget.trans slots,cost⟩,active_quotient_and_squares mpos hn d (budget.trans slots)
    (fun l hl => (cost l hl).2) R slots ?_⟩
  intro l hl twice
  have ⟨lp,big,_⟩ := data hl
  have divides := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hl).1
  obtain ⟨u,hu,du⟩ := lcm_level (j:=0) pos lp (by simpa using divides)
  have le := Nat.le_of_dvd (pos u hu) (by simpa using du : l∣u)
  have lt := below u hu
  exact Finset.mem_sdiff.mpr ⟨repeated l lp (by omega) twice,by simp [show l≠p by omega,show l≠t by omega]⟩

end FibonacciQuarticDirections

#print axioms FibonacciQuarticDirections.family_quotient_bound
