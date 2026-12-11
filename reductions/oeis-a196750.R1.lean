import OMAStatements.S_oeis_a196750

/-! A196750 and the middle binomial coefficient. The cutoff 3^65536 exceeds
the finite check to 10^25000 discussed in section 8.5 of Ronald Graham,
Some of My Favorite Problems (I), https://mathweb.ucsd.edu/~ronspubs/20_02_favorite.pdf .
The residual hypothesis only concerns ternary scales surviving leading
base-five, base-seven and base-eleven carry tests. -/

namespace OMA.A196750Arithmetic
open OMA.S_oeis_a196750

-- uses note #996387
theorem even_eq (n : ℕ) : swing (2*n) = n.centralBinom := by
  rw [swing,Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.centralBinom_eq_two_mul_choose,
    two_mul, Nat.add_choose, sq]

theorem odd_eq (n : ℕ) : swing (2*n+1) = (2*n+1)*n.centralBinom := by
  rw [swing,show (2*n+1)/2 = n by omega, Nat.factorial_succ, sq,
    Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.mul_div_assoc _ (Nat.factorial_mul_factorial_dvd_factorial_add n n), Nat.add_choose]

-- uses note #1001547
theorem carries (p n : ℕ) (hp : p.Prime) :
    ¬ p ∣ n.centralBinom ↔ ∀ e : ℕ, 2*(n%p^e) < p^e := by
  classical
  have card (b : ℕ) (hb : Nat.log p (n+n) < b) :
      n.centralBinom.factorization p =
        ((Finset.Ico 1 b).filter (fun i => p^i ≤ n%p^i+n%p^i)).card := by
    simpa only [Nat.centralBinom_eq_two_mul_choose,two_mul] using Nat.factorization_choose' hp hb
  rw [hp.dvd_iff_one_le_factorization (Nat.centralBinom_pos n).ne']
  constructor
  · intro h e
    cases e with
    | zero => simp [Nat.mod_one]
    | succ e =>
      let b := Nat.log p (n+n)+e+2
      have z := card b (by dsimp [b];omega)
      by_contra! large
      have mem : e+1 ∈ (Finset.Ico 1 b).filter (fun i => p^i ≤ n%p^i+n%p^i) := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,by dsimp [b];omega⟩,by omega⟩
      have pos := Finset.card_pos.mpr ⟨_,mem⟩
      omega
  · intro h
    let b := Nat.log p (n+n)+1
    have eq := card b (Nat.lt_succ_self _)
    have empty : (Finset.Ico 1 b).filter (fun i => p^i ≤ n%p^i+n%p^i) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      have h₁ := (Finset.mem_filter.mp he).2
      have h₂ := h e
      omega
    simp [empty] at eq
    omega

/-- If two consecutive halves pass the four-prime test, their odd lift also
passes it. Conversely any odd term forces both of its even neighbors. -/
theorem odd_neighbors (p n : ℕ) (hp : p.Prime) (odd : Odd p) :
    (¬ p ∣ swing (2*n+1)) ↔ (¬ p ∣ swing (2*n)) ∧ ¬ p ∣ swing (2*(n+1)) := by
  rw [odd_eq,even_eq,even_eq,hp.dvd_mul]
  have rel : (n+1)*(n+1).centralBinom = 2*(2*n+1)*n.centralBinom := by
    simpa [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using Nat.succ_mul_centralBinom_succ n
  have p2 : ¬ p ∣ 2 := by
    intro h
    have two := Nat.prime_dvd_prime_iff_eq hp Nat.prime_two |>.mp h
    subst p
    norm_num at odd
  constructor
  · rintro h
    refine ⟨fun d => h (Or.inr d),?_⟩
    intro d
    have dv : p ∣ (n+1)*(n+1).centralBinom := dvd_mul_of_dvd_right d _
    rw [rel,hp.dvd_mul,hp.dvd_mul] at dv
    tauto
  · rintro ⟨a,b⟩ (d|d)
    · have dv : p ∣ 2*(2*n+1)*n.centralBinom := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d 2) _
      rw [←rel,hp.dvd_mul] at dv
      rcases dv with d' | d'
      · have both := Nat.dvd_sub (dvd_mul_of_dvd_right d' 2) d
        have eq : 2*(n+1)-(2*n+1)=1 := by omega
        rw [eq] at both
        exact hp.not_dvd_one both
      · exact b d'
    · exact a d

end OMA.A196750Arithmetic

namespace OMA.R_oeis_a196750_R1
open OMA.A196750Arithmetic OMA.S_oeis_a196750

def H1 : Prop := ∀ n : ℕ, n < 3^128 →
  ((∀ p ∈ ([3,5,7,11] : List ℕ), ∀ e : ℕ, 2*(n%p^e) < p^e) ↔ n=0 ∨ n=1 ∨ n=3160)

def H2 : Prop := ∀ n : ℕ, 3^128 ≤ n → n < 3^65536 →
  ¬ (∀ p ∈ ([3,5,7,11] : List ℕ), ∀ e : ℕ, 2*(n%p^e) < p^e)

/-- Only scales whose leading ranges in all three other bases survive
are relevant. The complete ternary carry conditions are given as input. -/
def H3 : Prop := ∀ s : ℕ, 65536 ≤ s →
  (∀ p ∈ ([5,7,11] : List ℕ), ∀ j : ℕ, ¬(p^j ≤ 2*3^s ∧ 3^(s+1) ≤ 2*p^j)) →
  ∀ n : ℕ, 3^s ≤ n → 2*n < 3^(s+1) →
    (∀ e : ℕ, 2*(n%3^e) < 3^e) →
    ∃ p ∈ ([5,7,11] : List ℕ), ∃ e : ℕ, p^e ≤ 2*(n%p^e)

theorem four_primes {p : ℕ} (h : p ∈ ([3,5,7,11] : List ℕ)) : p.Prime := by
  simp at h
  rcases h with rfl | rfl | rfl | rfl <;> decide

theorem swing_four (k : ℕ) : (¬3 ∣ swing k ∧ ¬5 ∣ swing k ∧ ¬7 ∣ swing k ∧ ¬11 ∣ swing k) ↔
    ∀ p ∈ ([3,5,7,11] : List ℕ), ¬p ∣ swing k := by simp

theorem even_four (n : ℕ) : (∀ p ∈ ([3,5,7,11] : List ℕ), ¬p ∣ swing (2*n)) ↔
    (∀ p ∈ ([3,5,7,11] : List ℕ), ∀ e : ℕ, 2*(n%p^e) < p^e) := by
  simp only [even_eq]
  exact forall_congr' fun p => forall_congr' fun hp => carries p n (four_primes hp)

theorem odd_four (n : ℕ) : (∀ p ∈ ([3,5,7,11] : List ℕ), ¬p ∣ swing (2*n+1)) ↔
    (∀ p ∈ ([3,5,7,11] : List ℕ), ¬p ∣ swing (2*n)) ∧
    (∀ p ∈ ([3,5,7,11] : List ℕ), ¬p ∣ swing (2*(n+1))) := by
  have rel (p : ℕ) (hp : p ∈ ([3,5,7,11] : List ℕ)) := odd_neighbors p n (four_primes hp)
    (show Odd p by simp at hp; rcases hp with rfl|rfl|rfl|rfl <;> decide)
  constructor
  · intro h
    exact ⟨fun p hp => ((rel p hp).mp (h p hp)).1,fun p hp => ((rel p hp).mp (h p hp)).2⟩
  · exact fun h p hp => (rel p hp).mpr ⟨h.1 p hp,h.2 p hp⟩

theorem tail_empty (tail : H3) (n : ℕ) (large : 3^65536 ≤ n)
    (allGood : ∀ p ∈ ([3,5,7,11] : List ℕ), ∀ e : ℕ, 2*(n%p^e) < p^e) : False := by
  let s := Nat.log 3 n
  have pos : 0 < n := lt_of_lt_of_le (pow_pos (by decide : 0 < 3) _) large
  have lo : 3^s ≤ n := Nat.pow_log_le_self _ pos.ne'
  have hi : n < 3^(s+1) := Nat.lt_pow_succ_log_self (by decide) _
  have sl : 65536 ≤ s := by
    by_contra! hs
    have cmp := Nat.pow_le_pow_right (by decide : 0 < 3) (show s+1 ≤ 65536 by omega)
    omega
  have good3 := allGood 3 (by decide)
  have limit := good3 (s+1)
  rw [Nat.mod_eq_of_lt hi] at limit
  have survives (p : ℕ) (hp : p ∈ ([5,7,11] : List ℕ)) (j : ℕ) :
      ¬(p^j ≤ 2*3^s ∧ 3^(s+1) ≤ 2*p^j) := by
    rintro ⟨a,b⟩
    have h := allGood p (List.mem_cons_of_mem _ hp) j
    rw [Nat.mod_eq_of_lt (by omega : n < p^j)] at h
    omega
  obtain ⟨p,hp,e,h⟩ := tail s sl survives n lo limit good3
  exact (not_lt_of_ge h) (allGood p (List.mem_cons_of_mem _ hp) e)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a196750.main := by
  intro small middle tail
  have tab (n : ℕ) : (∀ p ∈ ([3,5,7,11] : List ℕ), ¬p ∣ swing (2*n)) ↔ n=0 ∨ n=1 ∨ n=3160 := by
    rw [even_four]
    by_cases early : n < 3^128
    · exact small n early
    · have unsat : ¬ (∀ p ∈ ([3,5,7,11] : List ℕ), ∀ e : ℕ, 2*(n%p^e) < p^e) := by
        by_cases mid : n < 3^65536
        · exact middle n (by omega) mid
        · exact tail_empty tail n (by omega)
      have lb : 3160 < 3^128 := by decide
      constructor <;> intro h
      · exact (unsat h).elim
      · omega
  ext k
  change (¬3 ∣ swing k ∧ ¬5 ∣ swing k ∧ ¬7 ∣ swing k ∧ ¬11 ∣ swing k) ↔ _
  rw [swing_four]
  let n := k/2
  rcases (show k=2*n ∨ k=2*n+1 by dsimp [n]; omega) with e|e
  · rw [e,tab]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    omega
  · rw [e,odd_four,tab,tab]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    omega

/-- The tail is necessary as well as sufficient once the two finite
checks have been supplied. -/
theorem tail_necessary (original : type_of% @OMA.S_oeis_a196750.main) : H3 := by
  intro s hs _ n lo _ ternary
  by_contra! none
  have good : ∀ p ∈ ([3,5,7,11] : List ℕ), ∀ e : ℕ, 2*(n%p^e) < p^e := by
    intro p hp
    rcases List.mem_cons.mp hp with eq | mem
    · simpa [eq] using ternary
    · exact none p mem
  have yes := (swing_four (2*n)).mpr ((even_four n).mpr good)
  have hit : 2*n ∈ ({0,1,2,6320} : Set ℕ) := by
    rw [←original]
    exact yes
  have big : 3160 < 3^s := (by decide : 3160 < 3^8).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hit
  omega

theorem original_iff_tail (early : H1) (finite : H2) :
    (type_of% @OMA.S_oeis_a196750.main) ↔ H3 := ⟨tail_necessary,main early finite⟩

end OMA.R_oeis_a196750_R1

