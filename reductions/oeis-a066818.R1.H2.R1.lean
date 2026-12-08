import OMAReductions.R_oeis_a066818_R1

/-!
A finite list of partial sums cannot cover the tail: a translate of a factorial
makes every one of the shifts composite. Infinitely many Sophie Germain primes
are therefore necessary. At each such prime cutoff the remaining condition has
a finite certificate, using ordinary primality and sums over finite intervals.
-/

namespace OMA.R_oeis_a066818_R1_H2_R1

open OMA.S_oeis_a066818

private theorem sum_prefix (P : ℕ → Prop) [DecidablePred P] (t : ℕ) :
    (∑ i ∈ Finset.range (Nat.count P t), Nat.nth P i) =
      ∑ p ∈ (Finset.range t).filter P, p := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases h : P t
    · simp [Nat.count_succ, h, Finset.range_add_one,
        Finset.filter_insert, Finset.sum_insert, ih, Nat.nth_count h]
    · simp [Nat.count_succ, h, Finset.range_add_one, Finset.filter_insert, ih]

private theorem prime_classes {p : ℕ} (hp : p.Prime) (h : 3 < p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ 2 ∣ p := fun d => (by omega : 2 ≠ p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp d)
  have h3 : ¬ 3 ∣ p := fun d => (by omega : 3 ≠ p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp d)
  omega

private theorem prefix_mod_six (t : ℕ) (ht : 4 ≤ t) :
    ((∑ p ∈ (Finset.range t).filter (fun p : ℕ => p.Prime ∧ (2*p+1).Prime), p) +
      Nat.count (fun p : ℕ => p.Prime ∧ (2*p+1).Prime) t) % 6 = 1 := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    let P := fun p : ℕ => p.Prime ∧ (2*p+1).Prime
    change ((∑ p ∈ (Finset.range (t+1)).filter P, p) + Nat.count P (t+1)) % 6 = 1
    change ((∑ p ∈ (Finset.range t).filter P, p) + Nat.count P t) % 6 = 1 at ih
    by_cases h : P t
    · have ht5 : t % 6 = 5 := by
        have := prime_classes h.1 (by omega)
        have := prime_classes h.2 (by omega)
        omega
      simp [Nat.count_succ, h, Finset.range_add_one, Finset.filter_insert, Finset.sum_insert]
      omega
    · simpa [Nat.count_succ, h, Finset.range_add_one, Finset.filter_insert] using ih

private theorem infinite_of_tail (cover : OMA.R_oeis_a066818_R1.H2) :
    {p : ℕ | p.Prime ∧ (2*p+1).Prime}.Infinite := by
  classical
  intro h
  let S := fun k : ℕ => ∑ i ∈ Finset.range k, sg i
  have mono : Monotone S := by
    apply monotone_nat_of_le_succ
    intro k
    simp [S, Finset.sum_range_succ]
  let K := h.toFinset.card
  have stable (k : ℕ) (hk : K ≤ k) : S k = S K := by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have hz : sg k = 0 := Nat.nth_of_card_le h hk
      simpa [S, Finset.sum_range_succ, hz] using ih
  let M := (2+S K).factorial
  have hM : 0 < M := Nat.factorial_pos _
  obtain ⟨k,_,hp⟩ := cover (2001*M+2) (by omega)
  have bound : S k ≤ S K := by
    rcases le_total k K with hk | hk
    · exact mono hk
    · exact (stable k hk).le
  have hd : 2+S k ∣ M := Nat.dvd_factorial (by omega) (by omega)
  have hc : 2+S k ∣ 2001*M+2+S k := by
    rw [Nat.add_assoc]
    exact dvd_add (dvd_mul_of_dvd_right hd _) (dvd_refl _)
  exact (Nat.not_prime_of_dvd_of_lt hc (by omega) (by omega)) hp

/-- The infinitude required by the original covering assertion. -/
def H1 : Prop := {p : ℕ | p.Prime ∧ (2*p+1).Prime}.Infinite

/-- Each Sophie Germain prime cutoff admits one finite search bound for all its starts. -/
def H2 : Prop := ∀ q : ℕ, q.Prime → (2*q+1).Prime → ∃ T : ℕ,
  ∀ n : ℕ, 2000 < n → n ≤ q → ¬ (n+2).Prime →
    ∃ t ≤ T, 3 < t ∧
      (let k := Nat.count (fun p : ℕ => p.Prime ∧ (2*p+1).Prime) t
       k % 6 = n % 6 ∨ k % 6 = (n+2) % 6) ∧ (n + ∑ p ∈ (Finset.range t).filter
      (fun p : ℕ => p.Prime ∧ (2*p+1).Prime), p).Prime

theorem main : H1 → H2 → OMA.R_oeis_a066818_R1.H2 := by
  intro hi hcert n hn
  let P := fun p : ℕ => p.Prime ∧ (2*p+1).Prime
  have two : P 2 := by decide
  by_cases h2 : (n+2).Prime
  · refine ⟨1, by decide, ?_⟩
    have h0 := Nat.nth_count two
    have hc : Nat.count P 2 = 0 := by decide
    rw [hc] at h0
    simpa [Finset.sum_range_one, sg, P] using (show (n+Nat.nth P 0).Prime by rwa [h0])
  obtain ⟨q,hq,hnq⟩ := Set.Infinite.exists_gt (s := {p : ℕ | P p}) hi n
  obtain ⟨T, all⟩ := hcert q hq.1 hq.2
  obtain ⟨t,_,ht,_,hp⟩ := all n hn hnq.le h2
  have hpos := Nat.count_monotone P (by omega : 3 ≤ t)
  have h3 : Nat.count P 3 = 1 := by decide
  refine ⟨Nat.count P t, by omega, ?_⟩
  simpa only [sg, P, sum_prefix] using hp

/-- Both hypotheses follow from the tail conjecture, including the uniform finite bound. -/
theorem necessary (cover : OMA.R_oeis_a066818_R1.H2) : H1 ∧ H2 := by
  classical
  have hi := infinite_of_tail cover
  refine ⟨hi, ?_⟩
  intro q _ _
  let P := fun p : ℕ => p.Prime ∧ (2*p+1).Prime
  have witness (n : ℕ) (hn : 2000 < n) (h2 : ¬ (n+2).Prime) : ∃ t : ℕ, 3 < t ∧
      (Nat.count P t % 6 = n % 6 ∨ Nat.count P t % 6 = (n+2) % 6) ∧
      (n + ∑ p ∈ (Finset.range t).filter P, p).Prime := by
    obtain ⟨k,hk,hp⟩ := cover n hn
    let t := Nat.nth P k
    have hct : Nat.count P t = k := Nat.count_nth_of_infinite hi k
    have hsp : (n + ∑ p ∈ (Finset.range t).filter P, p).Prime := by
      rw [← sum_prefix, hct]
      exact hp
    have ht : 3 < t := by
      by_contra! hh
      have hz : Nat.count P 2 = 0 := by decide
      have hl : 2 < t := by
        by_contra! he
        have := Nat.count_monotone P he
        omega
      have he : t = 3 := by omega
      rw [he, show (∑ p ∈ (Finset.range 3).filter P, p) = 2 by decide] at hsp
      exact h2 hsp
    have hm := prefix_mod_six t (by omega)
    change ((∑ p ∈ (Finset.range t).filter P, p) + Nat.count P t) % 6 = 1 at hm
    have hc := prime_classes hsp (by omega)
    exact ⟨t,ht, by omega, hsp⟩
  let t (n : ℕ) := if h : 2000 < n ∧ ¬ (n+2).Prime then (witness n h.1 h.2).choose else 0
  refine ⟨(Finset.range (q+1)).sup t, ?_⟩
  intro n hn hnq h2
  refine ⟨t n, Finset.le_sup (f := t) (Finset.mem_range.mpr (by omega)), ?_⟩
  simpa only [t, dif_pos (And.intro hn h2)] using (witness n hn h2).choose_spec

end OMA.R_oeis_a066818_R1_H2_R1
