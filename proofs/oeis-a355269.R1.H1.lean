import OMAReductions.R_oeis_a355269_R1

-- Credit: @para1lel
/-!
Let r² be the largest square seen up to and including the current square.
Each prime up through r² has forced a distinct odd successor, so the next
unused odd number must exceed 2(π(r²)+1). Fewer than r even numbers have
been used, since each requires a distinct earlier square. We show that at
least r even numbers up through this bound are coprime to the divisor count.

The elementary divisor count and parity arguments below are adapted from
proofs/oeis-a355269.lean. We use no assumption on consecutive squares.
-/

open Finset OMA.S_oeis_a355269 OMA.R_oeis_a355269_R1

namespace SquareSuccessor

-- For odd d, Euler's product formula gives d³ ≤ 2 φ(d)⁴. Only the prime
-- 3 needs an extra factor, and it occurs at most once in the radical.
lemma totient_bound {d : ℕ} (hd : Odd d) : d ^ 3 ≤ 2 * d.totient ^ 4 := by
  have factors (s : Finset ℕ) (hs : s ⊆ d.primeFactors) (h3 : 3 ∉ s) :
      (∏ p ∈ s, p) ^ 3 ≤ (∏ p ∈ s, (p - 1)) ^ 4 := by
    rw [← prod_pow, ← prod_pow]
    apply prod_le_prod'
    intro p hp
    obtain ⟨hpr, hdv, _⟩ := Nat.mem_primeFactors.mp (hs hp)
    have h2 : p ≠ 2 := by
      rintro rfl
      exact Nat.not_even_iff_odd.mpr hd (even_iff_two_dvd.mpr hdv)
    have hne : p ≠ 3 := by rintro rfl; exact h3 hp
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 4 ≤ p by have := hpr.two_le; omega)
    rw [hk, show 4+k-1 = 3+k by omega]
    ring_nf
    omega
  have hp : (∏ p ∈ d.primeFactors, p)^3 ≤ 2 * (∏ p ∈ d.primeFactors, (p-1))^4 := by
    by_cases h : 3 ∈ d.primeFactors
    · have hle := factors _ (erase_subset 3 d.primeFactors) (notMem_erase _ _)
      rw [← mul_prod_erase _ (fun p => p) h, ← mul_prod_erase _ (fun p => p - 1) h,
        mul_pow, mul_pow]
      norm_num
      omega
    · exact (factors _ (Subset.refl _) h).trans (by omega)
  let P := ∏ p ∈ d.primeFactors, p
  let t := d / P
  have ht : d = t * P := (Nat.div_mul_cancel (Nat.prod_primeFactors_dvd d)).symm
  have ht0 : 0 < t := by
    by_contra! hh
    have hz : t = 0 := Nat.eq_zero_of_le_zero hh
    rw [hz, zero_mul] at ht
    exact hd.pos.ne' ht
  have ht' : t^3 ≤ t^4 := Nat.pow_le_pow_right ht0 (by decide)
  rw [Nat.totient_eq_div_primeFactors_mul d]
  change d^3 ≤ 2 * (t * (∏ p ∈ d.primeFactors, (p-1)))^4
  calc
    d^3 = t^3 * P^3 := by rw [← mul_pow, ← ht]
    _ ≤ t^4 * (2 * (∏ p ∈ d.primeFactors, (p-1))^4) := Nat.mul_le_mul ht' hp
    _ = _ := by ring

-- Count whole periods among the first B positive integers.
lemma whole_periods (d B : ℕ) :
    d.totient * (B / d) ≤ ((Icc 1 B).filter d.Coprime).card := by
  have count (k : ℕ) : ((Ico 1 (1+d*k)).filter d.Coprime).card = d.totient * k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h : Disjoint ((Ico 1 (1+d*k)).filter d.Coprime)
          ((Ico (1+d*k) (1+d*k+d)).filter d.Coprime) := by
        rw [disjoint_left]
        intro x hx hy
        exact not_lt_of_ge (mem_Ico.mp (mem_filter.mp hy).1).1 (mem_Ico.mp (mem_filter.mp hx).1).2
      rw [Nat.mul_succ, ← add_assoc, ← Ico_union_Ico_eq_Ico (by omega : 1 ≤ 1+d*k) (by omega),
        filter_union, card_union_of_disjoint h, ih, Nat.filter_coprime_Ico_eq_totient, Nat.mul_succ]
  rw [← count]
  apply card_le_card (filter_subset_filter _ _)
  intro x hx
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hx
  exact mem_Icc.mpr ⟨h₁, by have := Nat.mul_div_le B d; omega⟩

-- The central binomial sum yields 2^N ≤ (N+1) lcm(1,...,N).
lemma primes_bound {r k : ℕ} (hr : 0 < r) (hk : r < 2^k) :
    r^2 ≤ (2*k) * ((r^2).primesLE.card + 1) := by
  have h : r^2 + 1 ≤ 2^(2*k) := by
    rw [mul_comm 2 k, pow_mul]
    exact Nat.pow_lt_pow_left hk (by decide)
  have hL : (r^2).lcmUpto ≤ (2^(2*k))^((r^2).primesLE.card) := by
    rw [Nat.lcmUpto_eq_prod_pow_log, ← prod_const]
    exact prod_le_prod' fun p _ => (Nat.pow_log_le_self p (by positivity : r^2 ≠ 0)).trans (by omega)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_mul, pow_succ' (2^(2*k))]
  exact (Chebyshev.two_pow_le_mul_lcmUpto (r^2)).trans (Nat.mul_le_mul h hL)

lemma dyadic_bound {k : ℕ} (hk : 7 ≤ k) :
    8 * (2*(k+1)) ≤ 2^k ∧ 16 * (2*(k+1))^4 ≤ (2^k)^3 := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k]
    constructor
    · omega
    · have h := Nat.pow_le_pow_left (by omega : 2 * (2*(k+1+1)) ≤ 3 * (2*(k+1))) 4
      rw [mul_pow 2 (2*(k+1+1)), mul_pow 3 (2*(k+1))] at h
      rw [mul_pow (2^k) 2]
      norm_num at h ⊢
      omega

lemma large_bound {r d : ℕ} (hr : 128 ≤ r) (hd : Odd d) (hdr : d ≤ 2*r) :
    r ≤ ((Icc 1 ((r^2).primesLE.card + 1)).filter d.Coprime).card := by
  let k := Nat.log 2 r
  let L := 2 * (k+1)
  let B := (r^2).primesLE.card + 1
  have hr0 : 0 < r := by omega
  have hp : 0 < d.totient := Nat.totient_pos.mpr hd.pos
  have hB : r^2 ≤ L * B := primes_bound hr0 (Nat.lt_pow_succ_log_self (by decide) _)
  have hk : 7 ≤ k := (by decide : 7 ≤ Nat.log 2 128).trans (Nat.log_mono_right hr)
  have hpow : 2^k ≤ r := Nat.pow_log_le_self _ hr0.ne'
  have hL : 8 * L ≤ r := (dyadic_bound hk).1.trans hpow
  have hL' : 16 * L^4 ≤ r^3 := (dyadic_bound hk).2.trans (Nat.pow_le_pow_left hpow 3)
  apply le_trans _ (whole_periods d B)
  by_contra! hf
  have hmod : B * d.totient < d * r + d * d.totient := by
    have he := Nat.mod_add_div B d
    have hs := Nat.mod_lt B hd.pos
    nlinarith only [congrArg (· * d.totient) he, Nat.mul_lt_mul_of_pos_right hs hp,
      Nat.mul_le_mul_left d hf.le]
  have hsmall : 4 * (L*d) ≤ r^2 := by nlinarith [Nat.mul_le_mul hL hdr]
  have hmain : 3*r*d.totient < 4*L*d := by
    apply Nat.lt_of_mul_lt_mul_right (a := r)
    nlinarith only [Nat.mul_le_mul_right d.totient hB,
      Nat.mul_lt_mul_of_pos_left hmod (show 0 < L by unfold L; omega),
      Nat.mul_le_mul_right d.totient hsmall]
  have hstrict := Nat.pow_lt_pow_left hmain (by decide : 4 ≠ 0)
  apply not_lt_of_ge _ hstrict
  calc
    (4*L*d)^4 = 256 * L^4 * d * d^3 := by ring
    _ ≤ 16 * r^3 * (2*r) * (2*d.totient^4) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by nlinarith only [hL']) hdr) (totient_bound hd)
    _ ≤ (3*r*d.totient)^4 := by ring_nf; omega

-- A small sieve for the remaining ranges. The modulus is the primorial of 41.
lemma sieve (t : ℕ) (ht : 41 ≤ t) (hu : t ≤ 1783) :
    13 + ((Icc 42 t).filter (Nat.Coprime 304250263527210)).card ≤ t.primesLE.card := by
  have h : (41).primesLE ∪ ((Icc 42 t).filter (Nat.Coprime 304250263527210)) ⊆ t.primesLE := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · exact Nat.primesLE_mono ht h
    obtain ⟨hpc, hc⟩ := mem_filter.mp h
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hpc
    refine Nat.mem_primesLE.mpr ⟨hhi, ?_⟩
    by_contra hnp
    have hm := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
    have hl : p.minFac < 43 := by nlinarith
    have hall : ∀ q ∈ range 43, Nat.Prime q → q ∣ 304250263527210 := by decide +kernel
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p.minFac, Nat.minFac_prime (by omega),
      hall _ (mem_range.mpr hl) (Nat.minFac_prime (by omega)), Nat.minFac_dvd _⟩) hc
  have hs := card_le_card h
  rw [card_union_of_disjoint, show (41 : ℕ).primesLE.card = 13 by decide +kernel] at hs
  · exact hs
  · rw [disjoint_left]
    intro p hp hq
    have := (Nat.mem_primesLE.mp hp).1
    have := (mem_Icc.mp (mem_filter.mp hq).1).1
    omega

lemma small_interval {r d lo hi C : ℕ} (hr : lo ≤ r) (hs : r ≤ hi)
    (hd : Odd d) (hdr : d ≤ 2*r) (hp : C ≤ (lo^2).primesLE.card + 1)
    (hc : ∀ j ∈ range hi, hi ≤ ((Icc 1 C).filter (Nat.Coprime (2*j+1))).card) :
    r ≤ ((Icc 1 ((r^2).primesLE.card + 1)).filter d.Coprime).card := by
  obtain ⟨j,rfl⟩ := hd
  have hn := Nat.primesLE_mono (Nat.pow_le_pow_left hr 2)
  have hle : C ≤ (r^2).primesLE.card+1 := by have := card_le_card hn; omega
  exact (hs.trans (hc j (mem_range.mpr (by omega)))).trans
    (card_le_card (filter_subset_filter _ (Icc_subset_Icc_right hle)))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
lemma enough {r d : ℕ} (hr : 0 < r) (hd : Odd d) (hdr : d ≤ 2*r) :
    r ≤ ((Icc 1 ((r^2).primesLE.card + 1)).filter d.Coprime).card := by
  have low {a t C : ℕ} (hl : 41 ≤ t) (hu : t ≤ 1783) (hv : t ≤ a^2)
      (hc : C ≤ 14 + ((Icc 42 t).filter (Nat.Coprime 304250263527210)).card) :
      C ≤ (a^2).primesLE.card + 1 := by
    have := (sieve t hl hu).trans (card_le_card (Nat.primesLE_mono hv))
    omega
  by_cases h1 : r ≤ 1
  · exact small_interval (lo := 1) (C := 1) hr h1 hd hdr (by decide) (by decide)
  by_cases h2 : r ≤ 2
  · exact small_interval (lo := 2) (C := 2) (by omega) h2 hd hdr (by decide) (by decide)
  by_cases h4 : r ≤ 4
  · exact small_interval (lo := 3) (C := 5) (by omega) h4 hd hdr (by decide) (by decide)
  by_cases h7 : r ≤ 7
  · exact small_interval (lo := 5) (C := 10) (by omega) h7 hd hdr (by decide) (by decide)
  by_cases h11 : r ≤ 11
  · apply small_interval (lo := 8) (C := 19) (by omega) h11 hd hdr
    · apply low (t := 61) <;> decide +kernel
    · decide +kernel
  by_cases h19 : r ≤ 19
  · apply small_interval (lo := 12) (C := 34) (by omega) h19 hd hdr
    · apply low (t := 137) <;> decide +kernel
    · decide +kernel
  by_cases h43 : r ≤ 43
  · apply small_interval (lo := 20) (C := 79) (by omega) h43 hd hdr
    · apply low (t := 397) <;> decide +kernel
    · decide +kernel
  by_cases h127 : r ≤ 127
  · apply small_interval (lo := 44) (C := 277) (by omega) h127 hd hdr
    · apply low (t := 1783) <;> decide +kernel
    · decide +kernel
  exact large_bound (by omega) hd hdr

lemma divisor_count {n r : ℕ} (h : n ≤ r^2) : n.divisors.card ≤ 2*r := by
  let small := Icc 1 r
  have sub : n.divisors ⊆ small ∪ small.image (n / ·) := by
    intro x hx
    obtain ⟨⟨k,hk⟩, hn⟩ := Nat.mem_divisors.mp hx
    have hx' := Nat.pos_of_mem_divisors hx
    by_cases hh : x ≤ r
    · exact mem_union_left _ (mem_Icc.mpr ⟨hx', hh⟩)
    · have hsmall : k ≤ r := by nlinarith
      have hk' : k ≠ 0 := by rintro rfl; simp [hk] at hn
      refine mem_union_right _ (mem_image.mpr ⟨k, mem_Icc.mpr ⟨by omega,hsmall⟩, ?_⟩)
      rw [hk, Nat.mul_div_cancel _ (by omega)]
  calc
    n.divisors.card ≤ _ := card_le_card sub
    _ ≤ small.card + (small.image (n / ·)).card := card_union_le ..
    _ ≤ small.card + small.card := Nat.add_le_add_left card_image_le _
    _ = 2*r := by simp [small, Nat.card_Icc]; omega

lemma divisor_parity {n : ℕ} (hn : n ≠ 0) : Odd n.divisors.card ↔ IsSquare n := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd, Nat.card_divisors hn,
    Nat.prime_two.prime.dvd_finsetProd_iff]
  constructor
  · intro hh
    have he (p : ℕ) (hp : p ∈ n.primeFactors) : Even (n.factorization p) := by
      have h : ¬ 2 ∣ n.factorization p + 1 := fun hx => hh ⟨p,hp,hx⟩
      rw [even_iff_two_dvd]
      omega
    rw [← Nat.prod_factorization_pow_eq_self hn]
    exact Finset.isSquare_prod _ fun p hp => (he p (by simpa using hp)).isSquare_pow _
  · rintro ⟨x,rfl⟩ ⟨p,_,hp⟩
    have hx : x ≠ 0 := by rintro rfl; simp at hn
    rw [Nat.factorization_mul hx hx, Finsupp.add_apply] at hp
    omega

noncomputable abbrev b (i : ℕ) := a (i+1)

lemma successor_coprime (i : ℕ) : (b (i+1)).Coprime (b i).divisors.card :=
  (next_spec (terms i) (s_pos i)).2.2

lemma needs_square {i : ℕ} (hv : Even (b (i+1))) : IsSquare (b i) := by
  apply (divisor_parity (s_pos i).ne').mp
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro h
  have hd := Nat.dvd_gcd hv.two_dvd h
  rw [(successor_coprime i).gcd_eq_one] at hd
  exact Nat.prime_two.not_dvd_one hd

-- As long as an odd term is missing, each prime forces the selection of a
-- different smaller odd number, since the divisor count of a prime is two.
lemma missing_odd {t j r : ℕ} (hj : j ≤ t) (hjr : b j = r^2)
    (ho : Odd (b (t+1))) : 2 * ((r^2).primesLE.card + 1) < b (t+1) := by
  let P := (range t).filter fun i => (b i).Prime
  have hcover : (r^2).primesLE.card ≤ P.card := by
    apply card_le_card_of_surjOn b
    intro p hp
    obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp hp
    obtain ⟨i,hi⟩ := prime_covered hpr
    have hbi : (b i).Prime := by rw [show b i = p from hi]; exact hpr
    have hlt : b i < b j := by
      rw [hjr, show b i = p from hi]
      exact lt_of_le_of_ne hle (fun he => Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (he ▸ hpr))
    exact ⟨i, mem_filter.mpr ⟨mem_range.mpr ((prime_order_s hbi hlt).trans_le hj), hbi⟩, hi⟩
  have h1 (i : ℕ) : b (i+1) ≠ 1 := by
    intro he
    have := s_inj (show b (i+1) = b 0 from he.trans s_zero.symm)
    omega
  have htwo (i : ℕ) (hi : i ∈ P) : (b i).divisors.card = 2 := by
    have hp := (mem_filter.mp hi).2
    rw [hp.divisors, card_insert_of_notMem (by simp [hp.ne_one.symm]), card_singleton]
  have hodd (i : ℕ) (hi : i ∈ P) : Odd (b (i+1)) := by
    have hc := successor_coprime i
    rw [htwo i hi] at hc
    exact Nat.coprime_two_right.mp hc
  have hcount : P.card ≤ (Ico 1 (b (t+1)/2)).card := by
    apply card_le_card_of_injOn (fun i => b (i+1) / 2)
    · intro i hi
      have hit := mem_range.mp (mem_filter.mp hi).1
      have hfree : b (t+1) ∉ terms i := by
        intro h
        obtain ⟨k,hk,he⟩ := mem_terms.mp h
        have := s_inj (show b k = b (t+1) from he)
        omega
      have hle : b (i+1) ≤ b (t+1) := s_le (s_pos _) hfree (by
        change (b (t+1)).Coprime (b i).divisors.card
        rw [htwo i hi]; exact Nat.coprime_two_right.mpr ho)
      have hne : b (i+1) ≠ b (t+1) := fun h => by have := s_inj h; omega
      have := Nat.odd_iff.mp (hodd i hi)
      have := Nat.odd_iff.mp ho
      have := h1 i
      change b (i+1) / 2 ∈ Ico 1 (b (t+1) / 2)
      exact mem_Ico.mpr (by omega)
    · intro i hi k hk he
      change b (i+1) / 2 = b (k+1) / 2 at he
      have := Nat.odd_iff.mp (hodd i hi)
      have := Nat.odd_iff.mp (hodd k hk)
      exact Nat.succ.inj (s_inj (show b (i+1) = b (k+1) by omega))
  rw [Nat.card_Ico] at hcount
  have := Nat.odd_iff.mp ho
  have := h1 t
  omega

lemma square_root {m : ℕ} (h : IsSquare m) : m.sqrt * m.sqrt = m := by
  obtain ⟨r,rfl⟩ := h
  rw [Nat.sqrt_eq]

lemma next_even {t : ℕ} (hs : IsSquare (b t)) : Even (b (t+1)) := by
  classical
  by_contra hn
  have ho := Nat.not_even_iff_odd.mp hn
  let S := (range (t+1)).filter fun i => IsSquare (b i)
  have ht : t ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), hs⟩
  obtain ⟨j,hj,hmax⟩ := exists_max_image S b ⟨t,ht⟩
  let r := (b j).sqrt
  have hr : 0 < r := Nat.sqrt_pos.mpr (s_pos j)
  have hjr : b j = r^2 := by rw [pow_two]; exact (square_root (mem_filter.mp hj).2).symm
  have hbound : S.card ≤ r := by
    have hh : S.card ≤ (Icc 1 r).card := by
      apply card_le_card_of_injOn (fun i => (b i).sqrt)
      · intro i hi
        exact mem_Icc.mpr ⟨Nat.sqrt_pos.mpr (s_pos i), Nat.sqrt_le_sqrt (hmax i hi)⟩
      · intro i hi k hk he
        change (b i).sqrt = (b k).sqrt at he
        exact s_inj (show b i = b k by
          rw [← square_root (mem_filter.mp hi).2, he, square_root (mem_filter.mp hk).2])
    simpa using hh
  have hb := missing_odd (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hj).1)) hjr ho
  let d := (b t).divisors.card
  have hd : Odd d := (divisor_parity (s_pos t).ne').mpr hs
  have hdr : d ≤ 2*r := divisor_count (by rw [← hjr]; exact hmax t ht)
  let E := (Icc 1 ((r^2).primesLE.card+1)).filter d.Coprime
  have hused : E.card ≤ (S.erase t).card := by
    apply card_le_card_of_surjOn (fun i => b (i+1) / 2)
    intro k hk
    obtain ⟨hk',hcop⟩ := mem_filter.mp hk
    obtain ⟨hpos,hle⟩ := mem_Icc.mp hk'
    have hmem : 2*k ∈ terms t := by
      by_contra hf
      have hle' : b (t+1) ≤ 2*k := s_le (by omega) hf
        ((Nat.coprime_two_left.mpr hd).mul_left hcop.symm)
      omega
    obtain ⟨i,hi,he⟩ := mem_terms.mp hmem
    cases i with
    | zero => rw [s_zero] at he; omega
    | succ i =>
      change b (i+1) = 2*k at he
      refine ⟨i, mem_erase.mpr ⟨by omega, mem_filter.mpr ⟨mem_range.mpr (by omega),
        needs_square (he.symm ▸ even_two_mul k)⟩⟩, ?_⟩
      change b (i+1) / 2 = k
      rw [he, Nat.mul_div_cancel_left _ (by decide)]
  rw [card_erase_of_mem ht] at hused
  have hcard : r ≤ E.card := enough hr hd hdr
  omega

end SquareSuccessor

theorem OMA.solution : OMA.R_oeis_a355269_R1.H1 := by
  intro n hn hs
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact SquareSuccessor.next_even (t := i) hs
