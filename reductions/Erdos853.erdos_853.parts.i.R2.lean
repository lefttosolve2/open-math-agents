import FormalConjectures.ErdosProblems.«853»

/-!
An ordinary prime-pair count can certify a prescribed consecutive gap by
exceeding a finite upper bound for triples. The bound uses only trial divisors
up to a chosen level. The two counts may be compared on any finite interval.
-/

namespace OMA.R_Erdos853_erdos_853_parts_i_R2

open Finset

/-- The finite prefix for which explicit endpoint witnesses are available. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 5000 →
    ∃ p : ℕ, p.Prime ∧ (p + 2*k).Prime ∧
      ∀ m : ℕ, p < m → m < p + 2*k → ¬ m.Prime

/-- Above the verified prefix, a finite interval where the number of prime
pairs exceeds the count of all triples surviving a finite divisor test. -/
def H2 : Prop :=
  ∀ k : ℕ, 5000 < k → ∃ a b z : ℕ,
    let clean := fun n : ℕ => ((Icc 2 z).filter fun d => d < n ∧ d ∣ n) = ∅
    (∑ p ∈ Icc a b, if clean p ∧ clean (p + 2*k)
      then ((Ioo p (p + 2*k)).filter clean).card else 0) <
    (∑ p ∈ Icc a b, if p.Prime ∧ (p + 2*k).Prime then (1 : ℕ) else 0)

theorem prime_survives {n : ℕ} (hn : n.Prime) (z : ℕ) :
    ((Icc 2 z).filter fun d => d < n ∧ d ∣ n) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro d hd
  obtain ⟨hz, hlt, hdiv⟩ := Finset.mem_filter.mp hd
  have hd2 := (Finset.mem_Icc.mp hz).1
  rcases (Nat.dvd_prime hn).mp hdiv with h | h <;> omega

theorem prime_of_full_sieve {n z : ℕ} (hn : 2 ≤ n) (hz : n ≤ z)
    (h : ((Icc 2 z).filter fun d => d < n ∧ d ∣ n) = ∅) : n.Prime := by
  refine Nat.prime_def_lt'.mpr ⟨hn, ?_⟩
  intro d hd hlt hdvd
  have hm : d ∈ ((Icc 2 z).filter fun d => d < n ∧ d ∣ n) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd, by omega⟩, hlt, hdvd⟩
  simpa [h] using hm

theorem occurrences (hfinite : H1) (hcount : H2) :
    ∀ k : ℕ, 1 ≤ k → ∃ p : ℕ, p.Prime ∧ (p + 2*k).Prime ∧
      ∀ m : ℕ, p < m → m < p + 2*k → ¬ m.Prime := by
  classical
  intro k hk
  by_cases hsmall : k ≤ 5000
  · exact hfinite k hk hsmall
  obtain ⟨a,b,z,hwin⟩ := hcount k (by omega)
  let clean := fun n : ℕ => ((Icc 2 z).filter fun d => d < n ∧ d ∣ n) = ∅
  change (∑ p ∈ Icc a b, if clean p ∧ clean (p + 2*k)
    then ((Ioo p (p + 2*k)).filter clean).card else 0) <
    (∑ p ∈ Icc a b, if p.Prime ∧ (p + 2*k).Prime then (1 : ℕ) else 0) at hwin
  by_contra hnone
  apply (not_lt_of_ge ?_) hwin
  apply Finset.sum_le_sum
  intro p _
  by_cases hp : p.Prime ∧ (p + 2*k).Prime
  · have hc : clean p ∧ clean (p + 2*k) :=
      ⟨prime_survives hp.1 z, prime_survives hp.2 z⟩
    have hmid : ∃ m : ℕ, p < m ∧ m < p + 2*k ∧ m.Prime := by
      by_contra hno
      exact hnone ⟨p, hp.1, hp.2, fun m hl hr hm => hno ⟨m, hl, hr, hm⟩⟩
    obtain ⟨m, hl, hr, hm⟩ := hmid
    have hpos : 0 < ((Ioo p (p + 2*k)).filter clean).card :=
      Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr
        ⟨Finset.mem_Ioo.mpr ⟨hl, hr⟩, prime_survives hm z⟩⟩
    simpa only [if_pos hp, if_pos hc] using hpos
  · simp [hp]

/-- A single occurrence provides a counting witness, even when no further
occurrence is available. Use only its left endpoint and test all divisors. -/
theorem counts_of_occurrences
    (h : ∀ k : ℕ, 1 ≤ k → ∃ p : ℕ, p.Prime ∧ (p + 2*k).Prime ∧
      ∀ m : ℕ, p < m → m < p + 2*k → ¬ m.Prime) : H2 := by
  classical
  intro k hk
  obtain ⟨p, hp, hq, hgap⟩ := h k (by omega)
  let clean := fun n : ℕ => ((Icc 2 (p + 2*k)).filter fun d => d < n ∧ d ∣ n) = ∅
  refine ⟨p, p, p + 2*k, ?_⟩
  change (∑ t ∈ Icc p p, if clean t ∧ clean (t + 2*k)
    then ((Ioo t (t + 2*k)).filter clean).card else 0) <
    (∑ t ∈ Icc p p, if t.Prime ∧ (t + 2*k).Prime then (1 : ℕ) else 0)
  have hc : clean p ∧ clean (p + 2*k) :=
    ⟨prime_survives hp _, prime_survives hq _⟩
  have he : ((Ioo p (p + 2*k)).filter clean) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro m hm
    obtain ⟨hi, hm⟩ := Finset.mem_filter.mp hm
    obtain ⟨hl, hr⟩ := Finset.mem_Ioo.mp hi
    exact hgap m hl hr (prime_of_full_sieve (hp.two_le.trans hl.le) hr.le hm)
  simp [hc, hp, hq, he]

/- The passage from prime endpoints to the indexed limit follows the project's
merged proof of the first implication in reduction 1, pull request 106379. -/
theorem main : H1 → H2 → type_of% @Erdos853.erdos_853.parts.i := by
  intro hf hc
  have h := occurrences hf hc
  have hinf : (setOf Nat.Prime).Infinite := Nat.infinite_setOf_prime
  have hgap : ∀ k : ℕ, ∃ n : ℕ, 1 ≤ k → primeGap n = 2 * k := by
    intro k
    by_cases hk : 1 ≤ k
    · obtain ⟨p, hp, hq, hno⟩ := h k hk
      refine ⟨Nat.count Nat.Prime p, fun _ => ?_⟩
      have h1 : Nat.nth Nat.Prime (Nat.count Nat.Prime p) = p := Nat.nth_count hp
      have hlt : Nat.count Nat.Prime p < Nat.count Nat.Prime (p + 2 * k) :=
        Nat.count_strict_mono hp (by omega)
      have hle : Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) ≤ p + 2 * k := by
        have := Nat.nth_monotone hinf (Nat.succ_le_of_lt hlt)
        rwa [Nat.nth_count hq] at this
      have hgt : p < Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) := by
        have := Nat.nth_strictMono hinf (Nat.lt_succ_self (Nat.count Nat.Prime p))
        rwa [h1] at this
      have hpr : (Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)).Prime :=
        Nat.nth_mem_of_infinite hinf _
      have h2 : Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) = p + 2 * k := by
        rcases Nat.lt_or_ge (Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)) (p + 2 * k) with hlt2 | hge
        · exact absurd hpr (hno _ hgt hlt2)
        · exact le_antisymm hle hge
      unfold primeGap
      rw [h2, h1]
      omega
    · exact ⟨0, fun h1 => absurd h1 hk⟩
  choose n hn using hgap
  rw [Filter.tendsto_atTop]
  intro b
  refine Filter.eventually_atTop.mpr ⟨(Finset.range b).sup n, fun x hx => ?_⟩
  unfold Erdos853.r
  refine le_csInf ?_ ?_
  · refine ⟨2 * ((Finset.range (x + 1)).sup primeGap + 1), by omega, by omega, ?_⟩
    rintro ⟨m, hm, hmt⟩
    have : primeGap m ≤ (Finset.range (x + 1)).sup primeGap :=
      Finset.le_sup (f := primeGap) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    omega
  · rintro t ⟨ht0, ht2, htn⟩
    by_contra hbt
    have hk1 : 1 ≤ t / 2 := by omega
    have hkb : t / 2 < b := by omega
    apply htn
    refine ⟨n (t / 2), ?_, ?_⟩
    · exact le_trans (Finset.le_sup (f := n) (Finset.mem_range.mpr hkb)) hx
    · rw [hn (t / 2) hk1]
      omega

end OMA.R_Erdos853_erdos_853_parts_i_R2
