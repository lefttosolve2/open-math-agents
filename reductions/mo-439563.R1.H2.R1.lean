import OMAReductions.R_mo_439563_R1

-- Reduction mo-439563.R1.H2.R1 of step mo-439563.R1.H2
-- Credit: @theopavlove

/-!
For each prime choose a block p^(e(p)+1) dividing n. A deletion removes
a prime whose local exponent does not divide the product of the remaining
divisor sums (including its own). Deletion is irreversible: shrinking the
set can never restore that divisibility. Thus a complete pruning is certified
by a rank function, with earlier deletions given lower ranks. Ties are allowed.

The two remaining problems need only consider supports where the schedule
of all first powers can be completely pruned. In the first regime every
prime is 1 modulo 3, so already the very first deletion test fails the
divisibility for every prime (each local exponent requires a factor of 3).
In the other regime a first-power obstruction is a substantive restriction.
Neither step needs to identify a proper divisor or calculate a Carmichael value.
-/

namespace OMA.R_mo_439563_R1_H2_R1

open ArithmeticFunction

/-- No prime in the support supplies a factor of three at exponent one. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → sigma 1 n = 2*n → ¬ 3 ∣ n → ¬ 5 ∣ n → ¬ 119 ∣ n → ¬ 377 ∣ n →
    (∀ p ∈ n.primeFactors, p % 3 = 1) →
    ∃ e : ℕ → ℕ, (∀ p ∈ n.primeFactors, e p < n.factorization p) ∧
      ∀ r : ℕ → ℕ, ∃ p ∈ n.primeFactors, p ^ e p * (p-1) ∣
        ∏ q ∈ n.primeFactors.filter (fun q => r p ≤ r q),
          ∑ j ∈ Finset.range (e q + 2), q ^ j

/-- Mixed support, and a deletion certificate for all squarefree candidates. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → sigma 1 n = 2*n → ¬ 3 ∣ n → ¬ 5 ∣ n → ¬ 119 ∣ n → ¬ 377 ∣ n →
    (∃ p ∈ n.primeFactors, p % 3 ≠ 1) →
    (∃ u : ℕ → ℕ, ∀ p ∈ n.primeFactors,
      ¬ (p-1) ∣ ∏ q ∈ n.primeFactors.filter (fun q => u p ≤ u q), (q+1)) →
    ∃ e : ℕ → ℕ, (∀ p ∈ n.primeFactors, e p < n.factorization p) ∧
      ∀ r : ℕ → ℕ, ∃ p ∈ n.primeFactors, p ^ e p * (p-1) ∣
        ∏ q ∈ n.primeFactors.filter (fun q => r p ≤ r q),
          ∑ j ∈ Finset.range (e q + 2), q ^ j

/-- Complete peeling has a short certificate, even if the local tests
use arbitrary positive-integer weights. -/
lemma ranked (s : Finset ℕ) (l w : ℕ → ℕ)
    (bad : ∀ t ⊆ s, t.Nonempty → ∃ p ∈ t, ¬ l p ∣ ∏ q ∈ t, w q) :
    ∃ r : ℕ → ℕ, ∀ p ∈ s, ¬ l p ∣ ∏ q ∈ s.filter (fun q => r p ≤ r q), w q := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · exact ⟨fun _ => 0, by simp [h]⟩
    obtain ⟨x,hx,fail⟩ := bad s (Finset.Subset.refl _) h
    obtain ⟨r,hr⟩ := ih (s.erase x) (Finset.erase_ssubset hx)
      (fun t ht => bad t (ht.trans (Finset.erase_subset _ _)))
    let u (p : ℕ) := if p = x then 0 else r p + 1
    refine ⟨u, ?_⟩
    intro p hp hd
    by_cases e : p = x
    · subst p
      exact fail (hd.trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)))
    apply hr p (Finset.mem_erase.mpr ⟨e,hp⟩)
    refine hd.trans (Finset.prod_dvd_prod_of_subset _ _ _ ?_)
    intro q hq
    obtain ⟨hq,hpq⟩ := Finset.mem_filter.mp hq
    have hne : q ≠ x := by
      rintro rfl
      simp [u,e] at hpq
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne,hq⟩, by
      simpa [u,e,hne] using hpq⟩

lemma core (s : Finset ℕ) (l w : ℕ → ℕ) :
    (∀ r : ℕ → ℕ, ∃ p ∈ s, l p ∣ ∏ q ∈ s.filter (fun q => r p ≤ r q), w q) ↔
    ∃ t ⊆ s, t.Nonempty ∧ ∀ p ∈ t, l p ∣ ∏ q ∈ t, w q := by
  constructor
  · intro hr
    by_contra! bad
    obtain ⟨r,h⟩ := ranked s l w bad
    obtain ⟨p,hp,hd⟩ := hr r
    exact h p hp hd
  · rintro ⟨t,ht,hn,h⟩ r
    obtain ⟨p,hp,hmin⟩ := t.exists_min_image r hn
    refine ⟨p,ht hp,(h p hp).trans (Finset.prod_dvd_prod_of_subset _ _ _ ?_)⟩
    exact fun q hq => Finset.mem_filter.mpr ⟨ht hq,hmin q hq⟩

lemma improper {n : ℕ} (ho : Odd n) (h3 : ¬ 3 ∣ n) (hn : 1 < n) :
    ¬ carmichael n ∣ 2*n := by
  intro hd
  have hp := Nat.minFac_prime hn.ne'
  have hdn := Nat.minFac_dvd n
  have h2 : n.minFac ≠ 2 := by
    intro h
    exact ho.not_two_dvd_nat (h ▸ hdn)
  have hgt : 3 < n.minFac := by
    have hne : n.minFac ≠ 3 := by
      intro h
      exact h3 (h ▸ hdn)
    have := hp.two_le
    omega
  have h : n.minFac-1 ∣ 2*n := by
    have hh := (carmichael_dvd hdn).trans hd
    have he : carmichael n.minFac = n.minFac - 1 := by
      simpa [Nat.totient_prime hp] using carmichael_pow_of_prime_ne_two 1 hp h2
    exact he ▸ hh
  have hc := Nat.coprime_of_lt_minFac (m := n.minFac-1) (n := n) (by omega) (by omega)
  have := Nat.le_of_dvd (by decide : 0 < 2) (hc.symm.dvd_of_dvd_mul_right h)
  omega

lemma realize {n : ℕ} (ho : Odd n) (e : ℕ → ℕ)
    (he : ∀ p ∈ n.primeFactors, e p < n.factorization p)
    (hr : ∀ r : ℕ → ℕ, ∃ p ∈ n.primeFactors, p ^ e p * (p-1) ∣
        ∏ q ∈ n.primeFactors.filter (fun q => r p ≤ r q),
          ∑ j ∈ Finset.range (e q + 2), q ^ j) :
    ∃ m : ℕ, m ∣ n ∧ 1 < m ∧ carmichael m ∣ sigma 1 m := by
  let f (p : ℕ) := p ^ (e p+1)
  obtain ⟨t,ht,⟨p,hp⟩,h⟩ := (core n.primeFactors (fun p => p ^ e p * (p-1))
    (fun q => ∑ j ∈ Finset.range (e q + 2), q ^ j)).mp hr
  have prime (q : ℕ) (hq : q ∈ t) := Nat.prime_of_mem_primeFactors (ht hq)
  have pair : (↑t : Set ℕ).Pairwise (Function.onFun Nat.Coprime f) := by
    intro a ha b hb hab
    exact ((Nat.coprime_primes (prime a ha) (prime b hb)).mpr hab).pow _ _
  refine ⟨∏ q ∈ t, f q, ?_, ?_, ?_⟩
  · have hn : n ≠ 0 := by intro h; subst n; simp at ho
    refine (Finset.prod_dvd_prod_of_dvd f (fun p => p ^ n.factorization p)
      (s := t) (fun q hq => pow_dvd_pow q (he q (ht hq)))).trans ?_
    exact (Finset.prod_dvd_prod_of_subset _ _ _ ht).trans
      (Nat.prod_primeFactors_pow_factorization hn).symm.dvd
  · have hpos : 0 < ∏ q ∈ t, f q := Finset.prod_pos fun q hq => pow_pos (prime q hq).pos _
    have hdiv : p ∣ f p := by rw [show f p = p ^ e p * p from pow_succ _ _]; exact dvd_mul_left _ _
    exact (prime p hp).one_lt.trans_le (Nat.le_of_dvd hpos
      (hdiv.trans (Finset.dvd_prod_of_mem f hp)))
  · rw [carmichael_finsetProd pair, (isMultiplicative_sigma (k := 1)).map_prod f t pair]
    apply Finset.lcm_dvd
    intro q hq
    have h2 : q ≠ 2 := by
      rintro rfl
      exact ho.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors (ht hq))
    rw [Function.comp_apply, show f q = q ^ (e q+1) from rfl,
      carmichael_pow_of_prime_ne_two _ (prime q hq) h2,
      Nat.totient_prime_pow (prime q hq) (by omega), Nat.add_sub_cancel]
    have heq : (∏ j ∈ t, sigma 1 (f j)) =
        ∏ j ∈ t, ∑ i ∈ Finset.range (e j + 2), j ^ i :=
      Finset.prod_congr rfl (fun j hj => sigma_one_apply_prime_pow (i := e j+1) (prime j hj))
    rw [heq]
    exact h q hq

theorem main : H1 → H2 → OMA.R_mo_439563_R1.H2 := by
  intro h₁ h₂ n ho hs hb h5
  have h3 : ¬ 3 ∣ n := hb.1
  have h119 : ¬ 119 ∣ n := hb.2.2.2.1
  have h377 : ¬ 377 ∣ n := hb.2.2.2.2
  suffices hw : ∃ m : ℕ, m ∣ n ∧ 1 < m ∧ carmichael m ∣ sigma 1 m by
    obtain ⟨m,hm,h1,hg⟩ := hw
    have hlt : m < n := by
      have hn : 0 < n := by have := Nat.odd_iff.mp ho; omega
      refine lt_of_le_of_ne (Nat.le_of_dvd hn hm) ?_
      rintro rfl
      rw [hs] at hg
      exact improper ho h3 h1 hg
    exact ⟨m,hm,h1,hlt,hg,OMA.R_mo_439563_R1.no_simple_witness ho hb hm hg⟩
  by_cases ha : ∀ p ∈ n.primeFactors, p % 3 = 1
  · obtain ⟨e,he,hr⟩ := h₁ n ho hs h3 h5 h119 h377 ha
    exact realize ho e he hr
  push Not at ha
  by_cases hu : ∃ u : ℕ → ℕ, ∀ p ∈ n.primeFactors,
      ¬ (p-1) ∣ ∏ q ∈ n.primeFactors.filter (fun q => u p ≤ u q), (q+1)
  · obtain ⟨e,he,hr⟩ := h₂ n ho hs h3 h5 h119 h377 ha hu
    exact realize ho e he hr
  push Not at hu
  refine realize ho (fun _ => 0) ?_ ?_
  · intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
      (by intro h; subst n; simp at ho) (Nat.dvd_of_mem_primeFactors hp)
  · intro r
    obtain ⟨p,hp,hd⟩ := hu r
    refine ⟨p,hp,?_⟩
    simpa [Finset.sum_range_succ, Nat.add_comm] using hd

end OMA.R_mo_439563_R1_H2_R1
