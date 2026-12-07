import OMAReductions.R_oeis_a067843_R1_H1_R2

/-!
A solution cannot have both 5 and 11 as factors. Among primes congruent to 2
modulo 3 and at least 5, deleting either one leaves exactly 88 below 1049.
Their Euler product exceeds 1/2 even when the deleted prime is 11.
-/
namespace A067843PrimeFactors

private def factor (p : ℕ) : ℚ := 1 - (p : ℚ)⁻¹

private def small : List ℕ :=
  [5,11,17,23,29,41,47,53,59,71,83,89,101,107,113,131,137,149,167,173,179,191,197,227,233,239,251,257,263,269,281,293,311,317,347,353,359,383,389,401,419,431,443,449,461,467,479,491,503,509,521,557,563,569,587,593,599,617,641,647,653,659,677,683,701,719,743,761,773,797,809,821,827,839,857,863,881,887,911,929,941,947,953,971,977,983,1013,1019,1031]

private def allSmall : Finset ℕ := ⟨(small : Multiset ℕ), by decide⟩

private def pool (skipped : ℕ) : Finset ℕ := allSmall.erase skipped

private lemma small_bounds : ∀ p ∈ small, 5 ≤ p ∧ p < 1049 := by
  have h : small.all (fun p => decide (5 ≤ p ∧ p < 1049)) = true := by decide
  simpa using List.all_eq_true.mp h

private def Block (b : ℕ) : Prop := ∀ i : Fin 50,
  let n := 50*b+i.val
  n < 1049 → n.Prime → n%3=2 → 5 ≤ n → n ∈ small

private instance (b : ℕ) : Decidable (Block b) := by unfold Block; infer_instance

private lemma b0 : Block 0 := by decide +kernel
private lemma b1 : Block 1 := by decide +kernel
private lemma b2 : Block 2 := by decide +kernel
private lemma b3 : Block 3 := by decide +kernel
private lemma b4 : Block 4 := by decide +kernel
private lemma b5 : Block 5 := by decide +kernel
private lemma b6 : Block 6 := by decide +kernel
private lemma b7 : Block 7 := by decide +kernel
private lemma b8 : Block 8 := by decide +kernel
private lemma b9 : Block 9 := by decide +kernel
private lemma b10 : Block 10 := by decide +kernel
private lemma b11 : Block 11 := by decide +kernel
private lemma b12 : Block 12 := by decide +kernel
private lemma b13 : Block 13 := by decide +kernel
private lemma b14 : Block 14 := by decide +kernel
private lemma b15 : Block 15 := by decide +kernel
private lemma b16 : Block 16 := by decide +kernel
private lemma b17 : Block 17 := by decide +kernel
private lemma b18 : Block 18 := by decide +kernel
private lemma b19 : Block 19 := by decide +kernel
private lemma b20 : Block 20 := by decide +kernel

private lemma complete_pool {n : ℕ} (bound : n < 1049) (hp : n.Prime) (hm : n%3=2)
    (lo : 5 ≤ n) : n ∈ small := by
  have cap : n/50 ≤ 20 := by omega
  have b : Block (n/50) := by
    interval_cases h : n/50 <;> first | exact b0 | exact b1 | exact b2 | exact b3 | exact b4 | exact b5 | exact b6 | exact b7 | exact b8 | exact b9 | exact b10 | exact b11 | exact b12 | exact b13 | exact b14 | exact b15 | exact b16 | exact b17 | exact b18 | exact b19 | exact b20
  have w := b ⟨n%50,by omega⟩
  change 50*(n/50)+n%50 < 1049 → _ at w
  have eqn : 50*(n/50)+n%50=n := by omega
  simp only [eqn] at w
  exact w bound hp hm lo

private lemma certificate {t : Finset ℕ} (pos : ∀ p ∈ t, 1 ≤ p)
    (h : (∏ p ∈ t, p) < 2 * ∏ p ∈ t, (p-1)) : (1/2 : ℚ) < ∏ p ∈ t, factor p := by
  have eq (p : ℕ) (hp : p ∈ t) : factor p = (↑(p-1 : ℕ) : ℚ)/p := by
    have hp' := pos p hp
    have nz : (p:ℚ) ≠ 0 := by positivity
    rw [Nat.cast_sub hp']; unfold factor; push_cast; field_simp
  rw [Finset.prod_congr rfl eq, Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod]
  have positive : 0 < ∏ p ∈ t, p := Finset.prod_pos (fun p hp => pos p hp)
  apply (lt_div_iff₀ (by exact_mod_cast positive)).mpr
  have hh : (↑(∏ p ∈ t, p) : ℚ) < 2 * ↑(∏ p ∈ t, (p-1)) := by exact_mod_cast h
  linarith

set_option maxRecDepth 12000 in
private lemma certificates :
    ((pool 5).card = 88 ∧ (1/2 : ℚ) < ∏ p ∈ pool 5, factor p) ∧
    ((pool 11).card = 88 ∧ (1/2 : ℚ) < ∏ p ∈ pool 11, factor p) := by
  have pos (x p : ℕ) (hp : p ∈ pool x) : 1 ≤ p := by
    have h := (small_bounds p ((Finset.mem_erase.mp hp).2)).1
    omega
  exact ⟨⟨by decide, certificate (pos 5) (by decide +kernel)⟩,
    ⟨by decide, certificate (pos 11) (by decide +kernel)⟩⟩

private lemma factor_mono {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) : factor a ≤ factor b := by
  have pos : (0:ℚ) < a := by exact_mod_cast ha
  have le : (a:ℚ) ≤ b := by exact_mod_cast hab
  unfold factor
  simp only [inv_eq_one_div]
  linarith [one_div_le_one_div_of_le pos le]

private lemma factor_nonneg {p : ℕ} (hp : 1 ≤ p) : 0 ≤ factor p := by
  simpa [factor] using factor_mono (by decide : 0 < 1) hp

private lemma lower_product {s : Finset ℕ} {skipped : ℕ}
    (missing : skipped ∉ s) (choice : skipped = 5 ∨ skipped = 11) (card : s.card ≤ 88)
    (allowed : ∀ p ∈ s, p.Prime ∧ p%3 = 2 ∧ 5 ≤ p) :
    (1/2 : ℚ) < ∏ p ∈ s, factor p := by
  classical
  let t := pool skipped
  have info : t.card = 88 ∧ (1/2 : ℚ)<∏ p ∈ t, factor p := by
    rcases choice with rfl | rfl
    · exact certificates.1
    · exact certificates.2
  have low (i : ℕ) (hi : i∈t) : i < 1049 ∧ 5 ≤ i := by
    exact (small_bounds i ((Finset.mem_erase.mp hi).2)).symm
  have high (i : ℕ) (hi : i∈s \ t) : 1049 ≤ i := by
    obtain ⟨hs,ht⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨prime,res,bound⟩ := allowed i hs
    by_contra! lt
    exact ht (Finset.mem_erase.mpr ⟨fun eq => missing (eq ▸ hs), complete_pool lt prime res bound⟩)
  have nonneg : 0 ≤ factor 1049 := factor_nonneg (by decide)
  have leOne : factor 1049 ≤ 1 := by norm_num [factor]
  have count : (s \ t).card ≤ (t \ s).card :=
    Finset.card_sdiff_le_card_sdiff_iff.mpr (by omega)
  have left : (∏ p ∈ t \ s, factor p) ≤ factor 1049 ^ (t \ s).card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro i hi; exact factor_nonneg ((by decide : 1 ≤ 5).trans (low i (Finset.mem_sdiff.mp hi).1).2)
    · intro i hi
      obtain ⟨small,bound⟩ := low i (Finset.mem_sdiff.mp hi).1
      exact factor_mono (by omega) small.le
  have right : factor 1049 ^ (s \ t).card ≤ ∏ p ∈ s \ t, factor p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => nonneg) (fun i hi => factor_mono (by decide) (high i hi))
  have diff := left.trans ((pow_le_pow_of_le_one nonneg leOne count).trans right)
  have common : 0 ≤ ∏ p ∈ t ∩ s, factor p := by
    apply Finset.prod_nonneg
    intro p hp
    exact factor_nonneg ((by decide : 1 ≤ 5).trans (low p (Finset.mem_inter.mp hp).1).2)
  apply info.2.trans_le
  rw [← t.prod_inter_mul_prod_sdiff s factor,← s.prod_inter_mul_prod_sdiff t factor,
    Finset.inter_comm s t]
  exact mul_le_mul_of_nonneg_left diff common

/-- The argument applies to every possible solution in this residue class with at most 88 factors. -/
theorem exclude_up_to_88 {N : ℕ} (hn : N ≠ 0) (odd : ¬2 ∣ N)
    (res : ∀ p ∈ N.primeFactors, p%3 = 2) (card : N.primeFactors.card ≤ 88) :
    N ≠ 2 * Nat.totient N + 3 := by
  intro eq
  have drop : 5 ∉ N.primeFactors ∨ 11 ∉ N.primeFactors := by
    by_contra! both
    have five := Nat.dvd_of_mem_primeFactors both.1
    have phi := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors both.2)
    rw [Nat.totient_prime (by decide : Nat.Prime 11)] at phi
    omega
  have allowed (p : ℕ) (h : p ∈ N.primeFactors) : p.Prime ∧ p%3 = 2 ∧ 5 ≤ p := by
    have prime := Nat.prime_of_mem_primeFactors h
    have ne : p ≠ 2 := fun e => odd (e ▸ Nat.dvd_of_mem_primeFactors h)
    have mod := res p h
    exact ⟨prime,mod,by have := prime.two_le; omega⟩
  have gt : (1/2 : ℚ) < ∏ p ∈ N.primeFactors, factor p := by
    rcases drop with h | h
    · exact lower_product h (Or.inl rfl) card allowed
    · exact lower_product h (Or.inr rfl) card allowed
  have phi : (N.totient : ℚ) = (N : ℚ) * ∏ p ∈ N.primeFactors, factor p := by
    rw [Nat.totient_eq_mul_prod_factors]; rfl
  have npos : (0:ℚ) < N := by exact_mod_cast Nat.pos_of_ne_zero hn
  have lt : (N:ℚ) < 2*N.totient := by linarith [mul_lt_mul_of_pos_left gt npos]
  have nlt : N < 2*N.totient := by exact_mod_cast lt
  omega

end A067843PrimeFactors

theorem OMA.solution : OMA.R_oeis_a067843_R1_H1_R2.H1 := by
  intro N sq _ res modN _ card
  exact A067843PrimeFactors.exclude_up_to_88 sq.ne_zero (by omega) res (by omega)
