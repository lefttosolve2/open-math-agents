import OMAStatements.S_oeis_a375563
import Mathlib

/-!
Proof of the A375563 permutation conjecture.

There are arbitrarily large prime terms: otherwise a sufficiently large missing
prime divides every late term, contradicting coprimality of consecutive composite
terms. If an odd m is missing, every late composite term must fail to be coprime
to m. A sufficiently large prime term q then forces the unused composite 2q,
which is coprime to m, a contradiction. Finally, arbitrarily large odd prime squares
are composite terms coprime to any fixed m, so no positive m is missing.

Existence is constructed separately, using a finite set containing exactly the
previous terms and the actual minimum rule at every step.
Source: https://oeis.org/A375563.
-/

namespace OMA.P_oeis_a375563

open OMA.S_oeis_a375563

variable (a : ℕ → ℕ)

lemma positive (ha : IsA375563 a) (n : ℕ) : 0 < a n := by
  cases n with
  | zero => rw [ha.1]; omega
  | succ n => exact (ha.2 n).1.1

lemma injective (ha : IsA375563 a) : Function.Injective a := by
  have hne : ∀ i j, i < j → a i ≠ a j := by
    intro i j hij he
    cases j with
    | zero => omega
    | succ j => exact (ha.2 j).1.2.1 i (by omega) he
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (hne i j h he)
  · exact h
  · exact False.elim (hne j i h he.symm)

lemma eventually_large (ha : IsA375563 a) (B : ℕ) : ∃ N, ∀ n ≥ N, B < a n := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    ((injective a ha).nat_tendsto_atTop.eventually (Filter.eventually_ge_atTop (B + 1)))
  exact ⟨N, fun n hn => by have := hN n hn; omega⟩

lemma choose_le (ha : IsA375563 a) (n m : ℕ) (hm : 0 < m)
    (hu : ∀ i ≤ n, a i ≠ m) (hc : Compatible (a n) m) : a (n + 1) ≤ m :=
  (ha.2 n).2 ⟨hm, hu, hc⟩

lemma composite_avoids_missing (ha : IsA375563 a) {m : ℕ} (hm : 0 < m)
    (hmiss : ∀ i, a i ≠ m) :
    ∃ N, ∀ n ≥ N, ¬ (a n).Prime → ¬ Nat.Coprime m (a n) := by
  obtain ⟨N, hN⟩ := eventually_large a ha m
  refine ⟨N, fun n hn hnp hcop => ?_⟩
  have hle := choose_le a ha n m hm (fun i _ => hmiss i)
    (by simpa only [Compatible, if_neg hnp] using hcop.symm)
  have := hN (n + 1) (by omega)
  omega

lemma arbitrarily_large_prime (ha : IsA375563 a) (B : ℕ) :
    ∃ n, B < a n ∧ (a n).Prime := by
  by_contra h
  push Not at h
  have hbound : ∀ n, (a n).Prime → a n ≤ B := by
    intro n hp
    by_contra hn
    exact h n (by omega) hp
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (B + 2)
  have hmiss : ∀ i, a i ≠ p := by
    intro i he
    have := hbound i (by simpa only [he] using hp)
    omega
  obtain ⟨N, hN⟩ := eventually_large a ha p
  have hcomp : ∀ n ≥ N, ¬ (a n).Prime := by
    intro n hn hprime
    have := hbound n hprime
    have := hN n hn
    omega
  have hdiv : ∀ n ≥ N, p ∣ a n := by
    intro n hn
    by_contra hnd
    have hcop : Nat.Coprime (a n) p := (hp.coprime_iff_not_dvd.mpr hnd).symm
    have hle := choose_le a ha n p hp.pos (fun i _ => hmiss i)
      (by simpa only [Compatible, if_neg (hcomp n hn)] using hcop)
    have := hN (n + 1) (by omega)
    omega
  have hc : Nat.Coprime (a N) (a (N + 1)) := by
    have hrel := (ha.2 N).1.2.2
    simpa only [Compatible, if_neg (hcomp N le_rfl)] using hrel
  have hp_cop : Nat.Coprime p (a (N + 1)) := hc.of_dvd_left (hdiv N le_rfl)
  exact (hp.coprime_iff_not_dvd.mp hp_cop) (hdiv (N + 1) (by omega))

lemma odd_occurs (ha : IsA375563 a) {m : ℕ} (hm : 0 < m) (hodd : Odd m) :
    ∃ n, a n = m := by
  by_contra hmiss
  push Not at hmiss
  obtain ⟨N, hN⟩ := composite_avoids_missing a ha hm hmiss
  let B := (Finset.range N).sup a + m + 2
  obtain ⟨j, hjB, hq⟩ := arbitrarily_large_prime a ha B
  have hjN : N ≤ j := by
    by_contra hlt
    have hle : a j ≤ (Finset.range N).sup a := Finset.le_sup (Finset.mem_range.mpr (by omega))
    dsimp [B] at hjB
    omega
  have hqm : m < a j := by dsimp [B] at hjB; omega
  have hcopq : Nat.Coprime m (a j) := by
    apply Nat.Coprime.symm
    apply hq.coprime_iff_not_dvd.mpr
    intro hd
    have := Nat.le_of_dvd hm hd
    omega
  have hcop2q : Nat.Coprime m (2 * a j) := hodd.coprime_two_right.mul_right hcopq
  have hnp2q : ¬ (2 * a j).Prime := Nat.not_prime_mul (by decide) hq.ne_one
  have hu : ∀ i, a i ≠ 2 * a j := by
    intro i he
    by_cases hi : i < N
    · have hle : a i ≤ (Finset.range N).sup a := Finset.le_sup (Finset.mem_range.mpr hi)
      have := hq.two_le
      dsimp [B] at hjB
      omega
    · have hn := hN i (by omega) (by simpa only [he] using hnp2q)
      exact hn (by simpa only [he] using hcop2q)
  have hc : Compatible (a j) (2 * a j) := by
    simp only [Compatible, if_pos hq]
    intro hcop
    have := hq.coprime_iff_not_dvd.mp hcop
    exact this (dvd_mul_left _ _)
  have hle := choose_le a ha j (2 * a j) (by have := hq.pos; omega) (fun i _ => hu i) hc
  have hdiv : a j ∣ a (j + 1) := by
    have hrel := (ha.2 j).1.2.2
    simp only [Compatible, if_pos hq] at hrel
    by_contra hnd
    exact hrel (hq.coprime_iff_not_dvd.mpr hnd)
  obtain ⟨k, hk⟩ := hdiv
  have hkpos : 0 < k := by
    have := positive a ha (j + 1)
    by_contra hz
    have : k = 0 := by omega
    simp [this] at hk
    omega
  have hkne : k ≠ 1 := by
    intro he
    have heq : a (j + 1) = a j := by simpa only [he, mul_one] using hk
    have := injective a ha heq
    omega
  have heq : a (j + 1) = 2 * a j := by
    have hk2 : 2 ≤ k := by omega
    have hlo : 2 * a j ≤ a (j + 1) := by rw [hk]; nlinarith
    omega
  exact (hN (j + 1) (by omega) (by simpa only [heq] using hnp2q))
    (by simpa only [heq] using hcop2q)

lemma every_positive_occurs (ha : IsA375563 a) {m : ℕ} (hm : 0 < m) :
    ∃ n, a n = m := by
  by_contra hmiss
  push Not at hmiss
  obtain ⟨N, hN⟩ := composite_avoids_missing a ha hm hmiss
  let B := (Finset.range N).sup a + m + 2
  obtain ⟨q, hqB, hq⟩ := Nat.exists_infinite_primes (B + 1)
  have hq2 : 2 < q := by dsimp [B] at hqB; omega
  have hqm : m < q := by dsimp [B] at hqB; omega
  have hqo : Odd q := hq.odd_of_ne_two (by omega)
  obtain ⟨j, hj⟩ := odd_occurs a ha (by positivity : 0 < q ^ 2) hqo.pow
  have hjN : N ≤ j := by
    by_contra hlt
    have hle : a j ≤ (Finset.range N).sup a := Finset.le_sup (Finset.mem_range.mpr (by omega))
    dsimp [B] at hqB
    nlinarith [sq_nonneg (q : ℤ)]
  have hnp : ¬ (a j).Prime := by
    rw [hj, pow_two]
    exact Nat.not_prime_mul hq.ne_one hq.ne_one
  have hcop : Nat.Coprime m (a j) := by
    rw [hj]
    apply Nat.Coprime.symm
    apply Nat.Coprime.pow_left 2
    apply hq.coprime_iff_not_dvd.mpr
    intro hd
    have := Nat.le_of_dvd hm hd
    omega
  exact hN j hjN hnp hcop

lemma range_eq (ha : IsA375563 a) : Set.range a = Set.Ioi 0 := by
  ext m
  constructor
  · rintro ⟨n, rfl⟩
    exact positive a ha n
  · intro hm
    exact every_positive_occurs a ha hm

lemma candidate_exists (prev : ℕ) (hprev : 0 < prev) (used : Finset ℕ) :
    ∃ m : ℕ, 0 < m ∧ m ∉ used ∧ Compatible prev m := by
  let B := used.sup id + 1
  have hsmall : ∀ x ∈ used, x < B := by
    intro x hx
    have : x ≤ used.sup id := Finset.le_sup (f := id) hx
    dsimp only [B]
    omega
  by_cases hp : prev.Prime
  · refine ⟨prev * (B + 1), by positivity, ?_, ?_⟩
    · intro hm
      have := hsmall _ hm
      have := hp.two_le
      nlinarith
    · simp only [Compatible, if_pos hp]
      intro hc
      exact (hp.coprime_iff_not_dvd.mp hc) (dvd_mul_right _ _)
  · refine ⟨prev * (B + 1) + 1, by positivity, ?_, ?_⟩
    · intro hm
      have := hsmall _ hm
      nlinarith
    · simp only [Compatible, if_neg hp]
      simpa only [add_comm] using
        (Nat.coprime_add_mul_left_right prev 1 (B + 1)).mpr (by simp)

structure State where
  current : ℕ
  current_pos : 0 < current
  used : Finset ℕ

noncomputable def pick (s : State) : ℕ :=
  Nat.find (candidate_exists s.current s.current_pos s.used)

lemma pick_spec (s : State) :
    0 < pick s ∧ pick s ∉ s.used ∧ Compatible s.current (pick s) :=
  Nat.find_spec (candidate_exists s.current s.current_pos s.used)

lemma pick_le (s : State) (m : ℕ)
    (hm : 0 < m ∧ m ∉ s.used ∧ Compatible s.current m) : pick s ≤ m :=
  Nat.find_min' (candidate_exists s.current s.current_pos s.used) hm

noncomputable def next (s : State) : State :=
  ⟨pick s, (pick_spec s).1, insert (pick s) s.used⟩

noncomputable def run : ℕ → State
  | 0 => ⟨1, by omega, {1}⟩
  | n + 1 => next (run n)

noncomputable def constructed (n : ℕ) : ℕ := (run n).current

lemma used_iff (n m : ℕ) : m ∈ (run n).used ↔ ∃ i ≤ n, constructed i = m := by
  induction n with
  | zero => simp [run, constructed, eq_comm]
  | succ n ih =>
    change m ∈ insert (pick (run n)) (run n).used ↔ ∃ i ≤ n + 1, constructed i = m
    have he : constructed (n + 1) = pick (run n) := rfl
    rw [← he, Finset.mem_insert, ih]
    constructor
    · rintro (h | ⟨i, hi, him⟩)
      · exact ⟨n + 1, le_rfl, h.symm⟩
      · exact ⟨i, by omega, him⟩
    · rintro ⟨i, hi, him⟩
      by_cases hin : i ≤ n
      · exact Or.inr ⟨i, hin, him⟩
      · have : i = n + 1 := by omega
        subst i
        exact Or.inl him.symm

lemma constructed_spec : IsA375563 constructed := by
  constructor
  · rfl
  · intro n
    have hs := pick_spec (run n)
    constructor
    · refine ⟨hs.1, ?_, hs.2.2⟩
      intro i hi he
      exact hs.2.1 ((used_iff n _).mpr ⟨i, hi, he⟩)
    · intro m hm
      apply pick_le
      refine ⟨hm.1, ?_, hm.2.2⟩
      intro hmem
      obtain ⟨i, hi, he⟩ := (used_iff n m).mp hmem
      exact hm.2.1 i hi he

end OMA.P_oeis_a375563

theorem OMA.solution : type_of% @OMA.S_oeis_a375563.main := by
  refine ⟨⟨OMA.P_oeis_a375563.constructed, OMA.P_oeis_a375563.constructed_spec⟩, ?_⟩
  intro a ha
  exact ⟨OMA.P_oeis_a375563.injective a ha, OMA.P_oeis_a375563.range_eq a ha⟩
