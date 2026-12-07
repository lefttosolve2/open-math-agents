import OMAStatements.S_oeis_a363097

/-!
# A363097 reduced to the first possible lower-bound failure

Credit: @sunidhiashtekar

The upper bound is Robert Israel's argument, formalized in the first
reduction by @kelanok. Strong induction gives a stronger lower bound on
the predecessor of a first failure. Euler's totient product then rules
out predecessors with at most five prime factors at odd indices, or at
most 53 prime factors at even indices. Here all prime-factor counts are
counts of distinct prime factors.
-/

namespace OMA.R_oeis_a363097_R2

open OMA.S_oeis_a363097 (a)

private lemma term_pos (k : ℕ) : 0 < a k := by
  cases k with
  | zero => decide
  | succ k => rw [a]; omega

private lemma index_lt_term (k : ℕ) : k < a k := by
  cases k with
  | zero => decide
  | succ k =>
    have h := Nat.totient_pos.mpr (term_pos k)
    rw [a]
    omega

private lemma even_totient_bound (m : ℕ) (hm : Even m) : 2 * m.totient ≤ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hz : m = 0
    · simp [hz]
    obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp hm
    rcases Nat.even_or_odd k with he | ho
    · rw [Nat.totient_two_mul_of_even he]
      have hh := ih k (by omega) he
      omega
    · rw [Nat.totient_two_mul_of_odd ho]
      have hh := Nat.totient_le k
      omega

private lemma upper_pair (k : ℕ) :
    a (2*k+2) < 4 * (2*k+2) ∧ a (2*k+3) < 3 * (2*k+3) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hprev := Nat.totient_le (a (2*k+3))
    have nextEven : a (2*k+4) = 2*k+4 + (a (2*k+3)).totient := rfl
    have hEvenBound : a (2*k+4) < 4 * (2*k+4) := by omega
    have he : Even (a (2*k+4)) := by
      rw [nextEven]
      obtain ⟨r, hr⟩ := Nat.totient_even (show 2 < a (2*k+3) by
        have h := index_lt_term (2*k+3)
        omega)
      exact ⟨k+2+r, by omega⟩
    have hhalf := even_totient_bound _ he
    have nextOdd : a (2*k+5) = 2*k+5 + (a (2*k+4)).totient := rfl
    have hOddBound : a (2*k+5) < 3 * (2*k+5) := by omega
    simpa only [Nat.mul_succ, Nat.add_assoc] using And.intro hEvenBound hOddBound

private lemma upper (n : ℕ) (hn : 0 < n) : a n < 4*n := by
  by_cases hs : n < 2
  · interval_cases n
    decide
  let k := (n-2)/2
  have h := upper_pair k
  have hh : n = 2*k+2 ∨ n = 2*k+3 := by dsimp [k]; omega
  rcases hh with hEven | hOdd
  · rw [hEven]; exact h.1
  · rw [hOdd]; omega

private theorem a_mod_two {n : ℕ} (hn : 3 ≤ n) : a n % 2 = n % 2 := by
  cases n with
  | zero => omega
  | succ k =>
    have h : 2 < a k := (show 2 ≤ k by omega).trans_lt (index_lt_term k)
    have hdiv : 2 ∣ (a k).totient := even_iff_two_dvd.mp (Nat.totient_even h)
    change (k + 1 + (a k).totient) % 2 = (k + 1) % 2
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, add_zero, Nat.mod_mod]

private theorem compareProducts {A B : Finset ℕ} {f : ℕ → ℚ} {c : ℚ}
    (hA : ∀ p ∈ A \ B, 0 ≤ f p ∧ f p ≤ c)
    (hB : ∀ p ∈ B \ A, c ≤ f p) (hc : 0 ≤ c)
    (hcommon : ∀ p ∈ A ∩ B, 0 ≤ f p)
    (hpower : c ^ (A \ B).card ≤ c ^ (B \ A).card) :
    (∏ p ∈ A, f p) ≤ ∏ p ∈ B, f p := by
  have hleft : (∏ p ∈ A \ B, f p) ≤ c ^ (A \ B).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun p hp => (hA p hp).1) (fun p hp => (hA p hp).2)
  have hright : c ^ (B \ A).card ≤ ∏ p ∈ B \ A, f p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => hc) hB
  have hdiffA : A \ (A ∩ B) = A \ B := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hdiffB : B \ (A ∩ B) = B \ A := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have ha := Finset.prod_sdiff (f := f) (Finset.inter_subset_left : A ∩ B ⊆ A)
  have hb := Finset.prod_sdiff (f := f) (Finset.inter_subset_right : A ∩ B ⊆ B)
  rw [hdiffA] at ha
  rw [hdiffB] at hb
  rw [← ha, ← hb]
  exact mul_le_mul_of_nonneg_right (hleft.trans (hpower.trans hright)) (Finset.prod_nonneg hcommon)

/-- A set of the smallest permitted primes gives the worst totient ratio
among integers with no more distinct prime factors. -/
private theorem prefix_totient_bound {m bound numerator denominator : ℕ} {A : Finset ℕ}
    (hbound : 2 ≤ bound) (hden : 0 < denominator)
    (hcard : m.primeFactors.card ≤ A.card)
    (hsmall : ∀ p ∈ A, p.Prime ∧ p < bound)
    (hin : ∀ p ∈ m.primeFactors, p < bound → p ∈ A)
    (hcross : numerator * (∏ p ∈ A, p) ≤ denominator * (∏ p ∈ A, (p - 1))) :
    numerator * m ≤ denominator * m.totient := by
  let B := m.primeFactors
  let f (p : ℕ) : ℚ := 1 - (p : ℚ)⁻¹
  have hf_mono {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) : f p ≤ f q := by
    dsimp [f]
    exact sub_le_sub_left (inv_anti₀ (by exact_mod_cast hp) (by exact_mod_cast hpq)) 1
  have hf_nonneg {p : ℕ} (hp : 1 ≤ p) : 0 ≤ f p := by
    simpa [f] using hf_mono (by decide : 0 < (1 : ℕ)) hp
  have hbpos : (0 : ℚ) < bound := by exact_mod_cast (show 0 < bound by omega)
  have hc : 0 ≤ f bound := hf_nonneg (by omega)
  have hcomp : (∏ p ∈ A, f p) ≤ ∏ p ∈ B, f p := by
    apply compareProducts (c := f bound)
    · intro p hp
      obtain ⟨hprime, hlt⟩ := hsmall p (Finset.mem_sdiff.mp hp).1
      exact ⟨hf_nonneg hprime.one_lt.le, hf_mono hprime.pos hlt.le⟩
    · intro p hp
      obtain ⟨hpB, hpA⟩ := Finset.mem_sdiff.mp hp
      have hpge : bound ≤ p := le_of_not_gt (fun hlt => hpA (hin p hpB hlt))
      exact hf_mono (by omega) hpge
    · exact hc
    · intro p hp
      exact hf_nonneg ((hsmall p (Finset.mem_inter.mp hp).1).1.one_lt.le)
    · have hfone : f bound ≤ 1 := sub_le_self _ (inv_nonneg.mpr hbpos.le)
      exact pow_le_pow_of_le_one hc hfone (Finset.card_sdiff_le_card_sdiff_iff.mpr hcard)
  have hquot : (∏ p ∈ A, f p) = (∏ p ∈ A, ((p - 1 : ℕ) : ℚ)) / (∏ p ∈ A, (p : ℚ)) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hpPrime := (hsmall p hp).1
    have hne : (p : ℚ) ≠ 0 := by exact_mod_cast hpPrime.ne_zero
    rw [Nat.cast_sub hpPrime.one_lt.le, Nat.cast_one, sub_div, div_self hne, one_div]
  have hrealDen : (0 : ℚ) < denominator := by exact_mod_cast hden
  have hP : 0 < ∏ p ∈ A, (p : ℚ) := by
    apply Finset.prod_pos
    intro p hp
    exact_mod_cast (hsmall p hp).1.pos
  have hratio : (numerator : ℚ) / denominator ≤ ∏ p ∈ A, f p := by
    rw [hquot]
    apply (div_le_div_iff₀ hrealDen hP).mpr
    rw [← Nat.cast_prod, ← Nat.cast_prod, mul_comm _ (denominator : ℚ)]
    exact_mod_cast hcross
  have hscaled : (m : ℚ) * ((numerator : ℚ) / denominator) ≤ m.totient := by
    rw [Nat.totient_eq_mul_prod_factors]
    exact mul_le_mul_of_nonneg_left (hratio.trans hcomp) (by positivity)
  have hresult := (div_le_iff₀ hrealDen).mp (by
    simpa only [mul_div_assoc] using hscaled :
      (m : ℚ) * numerator / denominator ≤ m.totient)
  have hresult' : (numerator : ℚ) * m ≤ denominator * m.totient := by
    simpa only [mul_comm] using hresult
  exact_mod_cast hresult'

private theorem five_prime_totient_bound {m : ℕ} (hcard : m.primeFactors.card ≤ 5) :
    m ≤ 5 * m.totient := by
  let A := (Finset.range 12).filter Nat.Prime
  have ha : A.card = 5 := by decide
  simpa only [one_mul] using
    (prefix_totient_bound (m := m) (bound := 12) (numerator := 1) (denominator := 5) (A := A)
      (by decide) (by decide) (ha.symm ▸ hcard)
      (fun _ hp => ⟨(Finset.mem_filter.mp hp).2, Finset.mem_range.mp (Finset.mem_filter.mp hp).1⟩)
      (fun p hp hlt => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, Nat.prime_of_mem_primeFactors hp⟩)
      (by decide))

private theorem odd_prime_totient_bound {m bound count numerator denominator : ℕ}
    (hbound : 2 ≤ bound) (hden : 0 < denominator) (hodd : ¬ 2 ∣ m)
    (hcard : m.primeFactors.card ≤ count)
    (ha : ((Finset.range bound).filter (fun p => p.Prime ∧ p ≠ 2)).card = count)
    (hcross : numerator * (∏ p ∈ (Finset.range bound).filter (fun p => p.Prime ∧ p ≠ 2), p) ≤
      denominator * (∏ p ∈ (Finset.range bound).filter (fun p => p.Prime ∧ p ≠ 2), (p - 1))) :
    numerator * m ≤ denominator * m.totient := by
  apply prefix_totient_bound (A := (Finset.range bound).filter (fun p => p.Prime ∧ p ≠ 2))
    hbound hden (ha.symm ▸ hcard) _ _ hcross
  · intro p hp
    obtain ⟨hlt, hprime, _⟩ := Finset.mem_filter.mp hp
    exact ⟨hprime, Finset.mem_range.mp hlt⟩
  · intro p hp hlt
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, Nat.prime_of_mem_primeFactors hp, ?_⟩
    rintro rfl
    exact hodd (Nat.dvd_of_mem_primeFactors hp)

private theorem small_odd_index_safe {k : ℕ} (hk : 3 ≤ k) (hsize : k < 286)
    (hodd : ¬ 2 ∣ a k) : k + 1 < 4 * (a k).totient := by
  have hcard : (a k).primeFactors.card ≤ 20 := by
    by_contra! hm
    have hp : 3 ^ (a k).primeFactors.card ≤ ∏ p ∈ (a k).primeFactors, p := by
      rw [← Finset.prod_const]
      apply Finset.prod_le_prod'
      intro p hp
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hne : p ≠ 2 := fun h => hodd (h ▸ Nat.dvd_of_mem_primeFactors hp)
      have ht := hprime.two_le
      omega
    have hle := (Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (show 21 ≤ (a k).primeFactors.card by omega)).trans
      (hp.trans (Nat.le_of_dvd (term_pos k) (Nat.prod_primeFactors_dvd (a k))))
    have hau := upper k (by omega)
    norm_num at hle
    omega
  have h := odd_prime_totient_bound (bound := 74) (numerator := 1) (denominator := 4)
    (by decide) (by decide) hodd hcard (by decide) (by decide)
  have hterm : k + 1 < a k := by
    cases k with
    | zero => omega
    | succ j =>
      have hj := index_lt_term j
      obtain ⟨r, hr⟩ := Nat.totient_even (show 2 < a j by omega)
      have hpos := Nat.totient_pos.mpr (term_pos j)
      change j + 1 + 1 < j + 1 + (a j).totient
      omega
  omega

set_option maxRecDepth 4096 in
private theorem odd_fifty_three_prime_totient_bound {m : ℕ} (hodd : ¬ 2 ∣ m)
    (hcard : m.primeFactors.card ≤ 53) : 2007 * m ≤ 10000 * m.totient :=
  odd_prime_totient_bound (bound := 252) (by decide) (by decide) hodd hcard (by decide) (by decide)

/-- A possible first failure at an odd index has an even predecessor index
and a predecessor totient ratio below one fifth. -/
def H1 : Prop := ∀ k : ℕ, 2 ≤ k → Even k → 6 ≤ (a k).primeFactors.card →
  5 * (a k).totient < a k → k + 1 < 4 * (a k).totient

/-- A possible first failure at an even index has an odd predecessor with
at least 54 distinct prime factors and totient ratio below 2007/10000. -/
def H2 : Prop := ∀ k : ℕ, 286 ≤ k → Odd k → 54 ≤ (a k).primeFactors.card →
  10000 * (a k).totient < 2007 * a k → k + 1 < 4 * (a k).totient

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a363097.main := by
  intro oddStep evenStep n hn
  constructor
  · suffices lower : ∀ t : ℕ, 0 < t → 5 * t < 4 * a t by
      have h := lower n hn
      have h' : (5 : ℝ) * n < 4 * (a n : ℝ) := by exact_mod_cast h
      linarith
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht
      cases t with
      | zero => omega
      | succ k =>
        by_cases hk : 3 ≤ k
        · have hprev := ih k (Nat.lt_succ_self k) (by omega)
          by_contra! hfail
          change 4 * (k + 1 + (a k).totient) ≤ 5 * (k + 1) at hfail
          rcases Nat.even_or_odd k with heven | hodd
          · have hthin : 5 * (a k).totient < a k := by
              obtain ⟨j, hj⟩ := heven
              have hle : 4 * (a k).totient ≤ k := by omega
              omega
            have hcard : 6 ≤ (a k).primeFactors.card := by
              by_contra! hsmall
              have h := five_prime_totient_bound (m := a k) (by omega)
              omega
            have h := oddStep k (by omega) heven hcard hthin
            omega
          · have haodd : ¬ 2 ∣ a k := by
              intro hd
              have ha := a_mod_two hk
              rw [Nat.mod_eq_zero_of_dvd hd] at ha
              exact ((Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero ha.symm)))
            by_cases hsize : 286 ≤ k
            · have hthin : 10000 * (a k).totient < 2007 * a k := by omega
              have hcard : 54 ≤ (a k).primeFactors.card := by
                by_contra! hsmall
                have h := odd_fifty_three_prime_totient_bound haodd (by omega)
                omega
              have h := evenStep k hsize hodd hcard hthin
              omega
            · have h := small_odd_index_safe hk (by omega) haodd
              omega
        · have hk' : k ≤ 2 := by omega
          interval_cases k <;> decide
  · exact_mod_cast (upper n hn)

end OMA.R_oeis_a363097_R2

