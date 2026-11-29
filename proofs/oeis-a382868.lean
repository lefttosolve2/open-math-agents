import OMAStatements.S_oeis_a382868
import Mathlib

/-!
# Proof of Sycamore's greedy permutation and its ordered primes (OEIS A382868)

We prove that the sequence `a` defined in `OMA.S_oeis_a382868`:
1. Is injective and has range equal to the positive integers (`∀ m, (∃ i, a i = m) ↔ 0 < m`).
2. Lists prime numbers in strictly increasing order (`i < j → (a i).Prime → (a j).Prime → a i < a j`).

The proof proceeds in three parts:
- Well-definedness of `pick` at every step, exact tracking of `(state n).1 = {a 0, ..., a (n + 1)}`,
  and injectivity of `a`.
- Surjectivity: we first show that any prime allowed infinitely often has all of its multiples
  (> 1) in the range of `a`. Using a parity dichotomy and pigeonhole, we show that `2` is allowed
  infinitely often, so all positive even numbers appear. For every odd prime `p`, considering
  `2 * p ^ r` for large `r` shows `p` is allowed infinitely often, so all multiples of `p` appear.
- Prime ordering: for any odd prime `p`, the first index `k` with `p ∣ a k` satisfies `a k = r * p`
  for an allowed prime `r ∣ a (k - 1)`, which forces `p` to be the unique allowed prime at step
  `k - 1` and hence `a (k + 1) = p`. If `q < p` are odd primes, then `r * q < r * p = a k` must
  already have appeared before `k`, giving `k_q < k_p` and hence `k_q + 1 < k_p + 1`.
-/

namespace OMA.A382868Proof

open OMA.S_oeis_a382868 Finset

/-! ### Part 1: Basic properties of `allowed`, `candidate`, `pick`, `state`, and `a` -/

private lemma exists_allowed {y x : ℕ} (hx : 1 < x) : ∃ p, allowed y x p := by
  classical
  by_cases h : ∃ p, newPrime y x p
  · refine ⟨Nat.find h, ?_⟩
    have hspec := Nat.find_spec h
    refine ⟨hspec.1, hspec.2.1, fun q hq => ⟨hspec, Nat.find_min' h hq⟩⟩
  · obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd (by omega : x ≠ 1)
    exact ⟨p, hp, hpx, fun q hq => (h ⟨q, hq⟩).elim⟩

private lemma exists_candidate (s : Finset ℕ) {y x : ℕ} (hx : 1 < x) :
    ∃ m, candidate s y x m := by
  obtain ⟨p, hp⟩ := exists_allowed (y := y) hx
  let M := s.sup id + 2
  refine ⟨p * M, ?_, ?_, p, hp, dvd_mul_right p M⟩
  · have hp2 : 2 ≤ p := hp.1.two_le
    have hM : 2 ≤ M := by omega
    nlinarith
  · intro hmem
    have hle : p * M ≤ s.sup id := Finset.le_sup (f := id) hmem
    have hp2 : 2 ≤ p := hp.1.two_le
    dsimp only [M] at hle
    nlinarith

private lemma pick_spec (s : Finset ℕ) {y x : ℕ} (hx : 1 < x) :
    candidate s y x (pick s y x) := by
  classical
  have h := exists_candidate s (y := y) hx
  unfold pick
  rw [dif_pos h]
  exact Nat.find_spec h

private lemma pick_le (s : Finset ℕ) {y x m : ℕ} (hm : candidate s y x m) :
    pick s y x ≤ m := by
  classical
  have h : ∃ m, candidate s y x m := ⟨m, hm⟩
  unfold pick
  rw [dif_pos h]
  exact Nat.find_min' h hm

private lemma state_snd_fst (n : ℕ) : (state n).2.1 = a n := by
  cases n with
  | zero => rfl
  | succ n => rfl

private lemma state_snd_snd (n : ℕ) : (state n).2.2 = a (n + 1) := rfl

private lemma a_succ_gt_one : ∀ n, 1 < a (n + 1)
  | 0 => by simp [a, state]
  | n + 1 => by
    have ih := a_succ_gt_one n
    have h := pick_spec (state n).1 (y := (state n).2.1) (x := (state n).2.2) ih
    exact h.1

private lemma a_pos : ∀ i, 0 < a i
  | 0 => by simp [a]
  | n + 1 => by have := a_succ_gt_one n; omega

private lemma a_add_two_eq_pick (n : ℕ) :
    a (n + 2) = pick (state n).1 (a n) (a (n + 1)) := by
  show (state (n + 1)).2.2 = pick (state n).1 (a n) (a (n + 1))
  simp only [state, state_snd_fst, state_snd_snd]

private lemma a_add_two_candidate (n : ℕ) :
    candidate (state n).1 (a n) (a (n + 1)) (a (n + 2)) := by
  rw [a_add_two_eq_pick]
  exact pick_spec (state n).1 (a_succ_gt_one n)

private lemma a_add_two_le (n m : ℕ) (hm : candidate (state n).1 (a n) (a (n + 1)) m) :
    a (n + 2) ≤ m := by
  rw [a_add_two_eq_pick]
  exact pick_le (state n).1 hm

private lemma mem_state_iff : ∀ (n m : ℕ), m ∈ (state n).1 ↔ ∃ i ≤ n + 1, a i = m
  | 0, m => by
    simp only [state, mem_insert, mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      interval_cases i
      · left; rfl
      · right; rfl
  | n + 1, m => by
    have hst : (state (n + 1)).1 = insert (a (n + 2)) (state n).1 := by
      simp [state, a_add_two_eq_pick, state_snd_fst, state_snd_snd]
    rw [hst, mem_insert, mem_state_iff n m]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨n + 2, le_rfl, rfl⟩
      · exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      by_cases h : i = n + 2
      · left; rw [h]
      · right; exact ⟨i, by omega, rfl⟩

private lemma a_injective : Function.Injective a := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · have hle : j ≤ i := le_of_not_gt hlt
    rcases eq_or_lt_of_le hle with rfl | hji
    · rfl
    · exact (this hij.symm hji).symm
  cases j with
  | zero => omega
  | succ j =>
    cases j with
    | zero =>
      have hi : i = 0 := by omega
      subst hi
      simp [a, state] at hij
    | succ n =>
      have hnotmem : a (n + 2) ∉ (state n).1 := (a_add_two_candidate n).2.1
      have hmem : a (n + 2) ∈ (state n).1 := by
        rw [mem_state_iff]
        exact ⟨i, by omega, hij⟩
      exact (hnotmem hmem).elim

private lemma allowed_unique_of_newPrime {y x p q : ℕ}
    (hp : allowed y x p) (hq : allowed y x q) (hne : ∃ r, newPrime y x r) : p = q := by
  obtain ⟨r, hr⟩ := hne
  have hp' := hp.2.2 r hr
  have hq' := hq.2.2 r hr
  have hpq := (hp.2.2 q hq'.1).2
  have hqp := (hq.2.2 p hp'.1).2
  omega

private lemma allowed_two_of_newPrime {y x : ℕ} (h : newPrime y x 2) : allowed y x 2 :=
  ⟨h.1, h.2.1, fun _ hq => ⟨h, hq.1.two_le⟩⟩

/-! ### Part 2: Surjectivity -/

private lemma all_multiples_of_inf_allowed {p : ℕ}
    (hinf : ∀ N, ∃ n ≥ N, allowed (a n) (a (n + 1)) p)
    {m : ℕ} (hm1 : 1 < m) (hpm : p ∣ m) : ∃ i, a i = m := by
  by_contra hno
  have hfin : {n : ℕ | a (n + 2) ≤ m}.Finite := by
    refine (Set.finite_le_nat m).preimage ?_
    intro x _ y _ hxy
    exact Nat.add_right_cancel (a_injective hxy)
  obtain ⟨N, hN⟩ := hfin.bddAbove
  obtain ⟨n, hn, hall⟩ := hinf (N + 1)
  have hnotmem : m ∉ (state n).1 := by
    rw [mem_state_iff]
    rintro ⟨i, _, hi⟩
    exact hno ⟨i, hi⟩
  have hcand : candidate (state n).1 (a n) (a (n + 1)) m := ⟨hm1, hnotmem, p, hall, hpm⟩
  have hle : a (n + 2) ≤ m := a_add_two_le n m hcand
  have hnN : n ≤ N := hN hle
  omega

private lemma pigeonhole_inf {P : ℕ → ℕ → Prop} {N M : ℕ}
    (hbound : ∀ n ≥ N, ∃ p ≤ M, P n p) :
    ∃ p ≤ M, ∀ K, ∃ n ≥ K, P n p := by
  by_contra hall
  push Not at hall
  choose f hf using hall
  let K := max N ((Finset.range (M + 1)).sup (fun p => if hp : p ≤ M then f p hp else 0))
  obtain ⟨p, hpM, hP⟩ := hbound K (le_max_left _ _)
  have hKf : f p hpM ≤ K := by
    refine le_trans ?_ (le_max_right _ _)
    have hmem : p ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.le_sup (f := fun p => if hp : p ≤ M then f p hp else 0) hmem
    simpa [hpM] using hle
  exact hf p hpM K hKf hP

private lemma two_allowed_inf : ∀ N, ∃ n ≥ N, allowed (a n) (a (n + 1)) 2 := by
  by_contra h
  push Not at h
  obtain ⟨N, hN⟩ := h
  -- Once a term at or after N is odd, all subsequent terms are odd.
  have hodd_prop : ∀ k ≥ N, ¬ (2 ∣ a k) → ∀ n ≥ k, ¬ (2 ∣ a n) := by
    intro k hk hko n hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction d with
    | zero => simpa using hko
    | succ d ih =>
      intro hdvd
      have hprev : ¬ (2 ∣ a (k + d)) := ih (by omega)
      have hnew : newPrime (a (k + d)) (a (k + d + 1)) 2 :=
        ⟨Nat.prime_two, hdvd, hprev⟩
      exact hN (k + d) (by omega) (allowed_two_of_newPrime hnew)
  by_cases hsome_odd : ∃ k ≥ N, ¬ (2 ∣ a (k + 1))
  · -- Case A: eventually all terms are odd.
    obtain ⟨N', hN'N, hN'odd⟩ := hsome_odd
    have hall_odd : ∀ n ≥ N' + 1, ¬ (2 ∣ a n) := hodd_prop (N' + 1) (by omega) hN'odd
    let M := (state N').1.sup id
    have hbound : ∀ n ≥ N', ∃ p ≤ M, allowed (a n) (a (n + 1)) p := by
      intro n hn
      obtain ⟨_, _, p, hp, hpa⟩ := a_add_two_candidate n
      refine ⟨p, ?_, hp⟩
      by_contra hgt
      push Not at hgt
      have h2p_notmem : ∀ k, 2 * p ∉ (state k).1 := by
        intro k hmem
        rw [mem_state_iff] at hmem
        obtain ⟨i, _, hi⟩ := hmem
        by_cases hiN : i ≤ N' + 1
        · have hmem' : 2 * p ∈ (state N').1 := (mem_state_iff N' (2 * p)).mpr ⟨i, hiN, hi⟩
          have hle : 2 * p ≤ M := Finset.le_sup (f := id) hmem'
          omega
        · exact hall_odd i (by omega) ⟨p, hi⟩
      have hcand : candidate (state n).1 (a n) (a (n + 1)) (2 * p) :=
        ⟨by have := hp.1.two_le; omega, h2p_notmem n, p, hp, dvd_mul_left p 2⟩
      have hle : a (n + 2) ≤ 2 * p := a_add_two_le n (2 * p) hcand
      obtain ⟨c, hc⟩ := hpa
      have hcpos : 0 < c := by
        have := a_pos (n + 2); nlinarith
      have hcle : c ≤ 2 := by
        have hppos : 0 < p := hp.1.pos
        nlinarith
      have hcne2 : c ≠ 2 := by
        rintro rfl
        exact hall_odd (n + 2) (by omega) ⟨p, by rw [hc]; ring⟩
      have hceq1 : c = 1 := by omega
      have ha_eq : a (n + 2) = p := by rw [hc, hceq1, mul_one]
      -- At step n + 1, a (n + 2) = p divides a (n + 1), so p is the unique allowed prime.
      have hallow_next : ∀ q, allowed (a (n + 1)) (a (n + 2)) q ↔ q = p := by
        intro q
        rw [ha_eq]
        constructor
        · intro hq
          exact (Nat.prime_dvd_prime_iff_eq hq.1 hp.1).mp hq.2.1
        · intro hqp
          rw [hqp]
          refine ⟨hp.1, dvd_refl p, fun r hr => ?_⟩
          have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hr.1 hp.1).mp hr.2.1
          exact (hr.2.2 (hrp ▸ hp.2.1)).elim
      have hcand2 : candidate (state (n + 1)).1 (a (n + 1)) (a (n + 2)) (2 * p) :=
        ⟨by have := hp.1.two_le; omega, h2p_notmem (n + 1), p,
          (hallow_next p).mpr rfl, dvd_mul_left p 2⟩
      have hle2 : a (n + 3) ≤ 2 * p := a_add_two_le (n + 1) (2 * p) hcand2
      obtain ⟨_, hnotmem3, q, hq, hqa3⟩ := a_add_two_candidate (n + 1)
      have hqp : q = p := (hallow_next q).mp hq
      rw [hqp] at hqa3
      obtain ⟨c2, hc2⟩ := hqa3
      have hc2pos : 0 < c2 := by have := a_pos (n + 3); nlinarith
      have hc2le : c2 ≤ 2 := by have := hp.1.pos; nlinarith
      have hc2ne1 : c2 ≠ 1 := by
        rintro rfl
        have hmem_p : p ∈ (state (n + 1)).1 := by
          rw [mem_state_iff]
          exact ⟨n + 2, le_rfl, ha_eq⟩
        rw [hc2, mul_one] at hnotmem3
        exact hnotmem3 hmem_p
      have hc2eq2 : c2 = 2 := by omega
      exact hall_odd (n + 3) (by omega) ⟨p, by rw [hc2, hc2eq2]; ring⟩
    obtain ⟨p, _, hp_inf⟩ := pigeonhole_inf hbound
    obtain ⟨n0, _, hall0⟩ := hp_inf 0
    have hp_prime : p.Prime := hall0.1
    let m := 2 * (M + 1) * p
    have hm1 : 1 < m := by
      have := hp_prime.two_le
      dsimp only [m]
      nlinarith
    obtain ⟨i, hi⟩ := all_multiples_of_inf_allowed hp_inf hm1 (dvd_mul_left p _)
    by_cases hiN : i ≤ N' + 1
    · have hmem : m ∈ (state N').1 := (mem_state_iff N' m).mpr ⟨i, hiN, hi⟩
      have hle : m ≤ M := Finset.le_sup (f := id) hmem
      have := hp_prime.two_le
      dsimp only [m] at hle
      nlinarith
    · exact hall_odd i (by omega) ⟨(M + 1) * p, by rw [hi]; dsimp only [m]; ring⟩
  · -- Case B: all terms from N + 1 onwards are even.
    push Not at hsome_odd
    let M := (state N).1.sup id
    have hbound : ∀ n ≥ N, ∃ p ≤ M, allowed (a n) (a (n + 1)) p := by
      intro n hn
      obtain ⟨_, _, p, hp, _⟩ := a_add_two_candidate n
      refine ⟨p, ?_, hp⟩
      by_contra hgt
      push Not at hgt
      have h2dvd : 2 ∣ a (n + 1) := hsome_odd n hn
      have hnot2 : ¬ allowed (a n) (a (n + 1)) 2 := hN n hn
      have hne_new : ∃ r, newPrime (a n) (a (n + 1)) r := by
        by_contra hnone
        push Not at hnone
        exact hnot2 ⟨Nat.prime_two, h2dvd, fun q hq => (hnone q hq).elim⟩
      have hp_ne_2 : p ≠ 2 := by
        rintro rfl; exact hnot2 hp
      have hp_odd : ¬ (2 ∣ p) := by
        intro h2p
        exact hp_ne_2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.1).mp h2p).symm
      have hp_notmem : p ∉ (state n).1 := by
        rw [mem_state_iff]
        rintro ⟨i, _, hi⟩
        by_cases hiN : i ≤ N + 1
        · have hmem' : p ∈ (state N).1 := (mem_state_iff N p).mpr ⟨i, hiN, hi⟩
          have hle : p ≤ M := Finset.le_sup (f := id) hmem'
          omega
        · have h2ai : 2 ∣ a i := by
            have := hsome_odd (i - 1) (by omega)
            rwa [show i - 1 + 1 = i by omega] at this
          rw [hi] at h2ai
          exact hp_odd h2ai
      have hcand : candidate (state n).1 (a n) (a (n + 1)) p :=
        ⟨hp.1.one_lt, hp_notmem, p, hp, dvd_refl p⟩
      have hle : a (n + 2) ≤ p := a_add_two_le n p hcand
      obtain ⟨_, _, q, hq, hqa⟩ := a_add_two_candidate n
      have hqp : q = p := allowed_unique_of_newPrime hq hp hne_new
      rw [hqp] at hqa
      have hge : p ≤ a (n + 2) := Nat.le_of_dvd (a_pos (n + 2)) hqa
      have heq : a (n + 2) = p := le_antisymm hle hge
      have h2a2 : 2 ∣ a (n + 2) := hsome_odd (n + 1) (by omega)
      rw [heq] at h2a2
      exact hp_odd h2a2
    obtain ⟨p, _, hp_inf⟩ := pigeonhole_inf hbound
    obtain ⟨n0, hn0, hall0⟩ := hp_inf N
    have hp_prime : p.Prime := hall0.1
    have hp_ne_2 : p ≠ 2 := by
      rintro rfl; exact hN n0 hn0 hall0
    have hp_odd : ¬ (2 ∣ p) := by
      intro h2p
      exact hp_ne_2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_prime).mp h2p).symm
    let m := (2 * M + 1) * p
    have hm1 : 1 < m := by
      have := hp_prime.two_le
      dsimp only [m]
      nlinarith
    obtain ⟨i, hi⟩ := all_multiples_of_inf_allowed hp_inf hm1 (dvd_mul_left p _)
    by_cases hiN : i ≤ N + 1
    · have hmem : m ∈ (state N).1 := (mem_state_iff N m).mpr ⟨i, hiN, hi⟩
      have hle : m ≤ M := Finset.le_sup (f := id) hmem
      have := hp_prime.two_le
      dsimp only [m] at hle
      nlinarith
    · have h2ai : 2 ∣ a i := by
        have := hsome_odd (i - 1) (by omega)
        rwa [show i - 1 + 1 = i by omega] at this
      rw [hi] at h2ai
      have h2or := Nat.prime_two.dvd_mul.mp h2ai
      rcases h2or with h2odd | h2p
      · omega
      · exact hp_odd h2p

private lemma even_mem_range {k : ℕ} (hk : 0 < k) : ∃ i, a i = 2 * k := by
  by_cases hk1 : k = 1
  · subst hk1; exact ⟨1, by simp [a, state]⟩
  · exact all_multiples_of_inf_allowed two_allowed_inf (by omega) (dvd_mul_right 2 k)

private lemma prime_allowed_inf {p : ℕ} (hp : p.Prime) :
    ∀ N, ∃ n ≥ N, allowed (a n) (a (n + 1)) p := by
  by_cases hp2 : p = 2
  · subst hp2; exact two_allowed_inf
  intro N
  let M := (state (N + 1)).1.sup id
  let r := M + 1
  have hpow_gt : M < p ^ r := lt_of_lt_of_le (by omega : M < r) (Nat.le_of_lt (Nat.lt_pow_self hp.one_lt))
  have h2pow_gt : M < 2 * p ^ r := by omega
  have hpr_pos : 0 < p ^ r := pow_pos hp.pos r
  obtain ⟨i, hi⟩ := even_mem_range hpr_pos
  have hi_ge : N + 3 ≤ i := by
    by_contra hlt
    push Not at hlt
    have hmem : 2 * p ^ r ∈ (state (N + 1)).1 :=
      (mem_state_iff (N + 1) (2 * p ^ r)).mpr ⟨i, by omega, hi⟩
    have hle : 2 * p ^ r ≤ M := Finset.le_sup (f := id) hmem
    omega
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩
  have hnN : N ≤ n := by omega
  have hdvd_2pr : ∀ q, q.Prime → q ∣ 2 * p ^ r → q = 2 ∨ q = p := by
    intro q hq hdvd
    rcases hq.dvd_mul.mp hdvd with hq2 | hqpr
    · left; exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2
    · right; exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqpr)
  by_cases h2prev : 2 ∣ a (n + 1)
  · -- 2 divides a (n + 1), so 2 is not a newPrime of a (n + 2) = 2 * p ^ r; hence p is allowed at n + 1.
    refine ⟨n + 1, by omega, hp, ?_, ?_⟩
    · rw [hi]
      exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega : r ≠ 0)) 2
    · intro q hq
      have hq2p := hdvd_2pr q hq.1 (hi ▸ hq.2.1)
      have hqne2 : q ≠ 2 := by
        rintro rfl; exact hq.2.2 h2prev
      have hqp : q = p := hq2p.resolve_left hqne2
      subst hqp
      exact ⟨hq, le_rfl⟩
  · -- 2 does not divide a (n + 1), so the allowed prime at step n dividing a (n + 2) = 2 * p ^ r must be p.
    obtain ⟨_, _, q, hq, hqdvd⟩ := a_add_two_candidate n
    have hq2p := hdvd_2pr q hq.1 (hi ▸ hqdvd)
    have hqne2 : q ≠ 2 := by
      rintro rfl; exact h2prev hq.2.1
    have hqp : q = p := hq2p.resolve_left hqne2
    subst hqp
    exact ⟨n, hnN, hq⟩

private lemma a_surjective : ∀ m, (∃ i, a i = m) ↔ 0 < m := by
  intro m
  constructor
  · rintro ⟨i, rfl⟩
    exact a_pos i
  · intro hm
    by_cases hm1 : m = 1
    · subst hm1; exact ⟨0, rfl⟩
    · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
      exact all_multiples_of_inf_allowed (prime_allowed_inf hp) (by omega) hpm

/-! ### Part 3: Primes appear in strictly increasing order -/

private lemma first_multiple_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (k : ℕ) (hk : p ∣ a k) (hmin : ∀ t < k, ¬ (p ∣ a t)) :
    ∃ m r, k = m + 2 ∧ allowed (a m) (a (m + 1)) r ∧ a k = r * p ∧ a (k + 1) = p := by
  have hk2 : 2 ≤ k := by
    by_contra hlt
    push Not at hlt
    interval_cases k
    · simp [a] at hk
      exact hp.ne_one hk
    · simp [a, state] at hk
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hk)
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  obtain ⟨_, _, r, hr, hr_dvd⟩ := a_add_two_candidate m
  have hr_ne_p : r ≠ p := by
    rintro rfl
    exact hmin (m + 1) (by omega) hr.2.1
  have hrp_dvd : r * p ∣ a (m + 2) :=
    (Nat.coprime_primes hr.1 hp |>.mpr hr_ne_p).mul_dvd_of_dvd_of_dvd hr_dvd hk
  have hrp_le : r * p ≤ a (m + 2) := Nat.le_of_dvd (a_pos (m + 2)) hrp_dvd
  have hnotmem_mult : ∀ c, c * p ∉ (state m).1 := by
    intro c hmem
    rw [mem_state_iff] at hmem
    obtain ⟨t, ht, hta⟩ := hmem
    exact hmin t (by omega) ⟨c, by rw [hta]; ring⟩
  have hcand_rp : candidate (state m).1 (a m) (a (m + 1)) (r * p) :=
    ⟨by have := hr.1.two_le; have := hp.two_le; nlinarith,
      hnotmem_mult r, r, hr, dvd_mul_right r p⟩
  have ha_le : a (m + 2) ≤ r * p := a_add_two_le m (r * p) hcand_rp
  have ha_eq : a (m + 2) = r * p := le_antisymm ha_le hrp_le
  -- Now at step m + 1, p is the unique newPrime (hence unique allowed prime) of a (m + 2) = r * p.
  have hnew_p : newPrime (a (m + 1)) (a (m + 2)) p :=
    ⟨hp, hk, hmin (m + 1) (by omega)⟩
  have hall_next : ∀ s, allowed (a (m + 1)) (a (m + 2)) s ↔ s = p := by
    intro s
    constructor
    · intro hs
      have hsp := (hs.2.2 p hnew_p).1
      rw [ha_eq] at hsp
      rcases hsp.1.dvd_mul.mp hsp.2.1 with hsr | hsp'
      · have heq : s = r := (Nat.prime_dvd_prime_iff_eq hsp.1 hr.1).mp hsr
        exact (hsp.2.2 (heq ▸ hr.2.1)).elim
      · exact (Nat.prime_dvd_prime_iff_eq hsp.1 hp).mp hsp'
    · intro hsp
      rw [hsp]
      refine ⟨hp, hk, fun q hq => ?_⟩
      rw [ha_eq] at hq
      rcases hq.1.dvd_mul.mp hq.2.1 with hqr | hqp
      · have heq : q = r := (Nat.prime_dvd_prime_iff_eq hq.1 hr.1).mp hqr
        exact (hq.2.2 (heq ▸ hr.2.1)).elim
      · have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq.1 hp).mp hqp
        rw [heq]
        exact ⟨hnew_p, le_rfl⟩
  have hp_notmem_next : p ∉ (state (m + 1)).1 := by
    have hst : (state (m + 1)).1 = insert (a (m + 2)) (state m).1 := by
      simp [state, a_add_two_eq_pick, state_snd_fst, state_snd_snd]
    rw [hst, mem_insert]
    rintro (hpeq | hpmem)
    · rw [ha_eq] at hpeq
      have := hr.1.two_le
      have := hp.pos
      nlinarith
    · have := hnotmem_mult 1
      rw [one_mul] at this
      exact this hpmem
  have hcand_p : candidate (state (m + 1)).1 (a (m + 1)) (a (m + 2)) p :=
    ⟨hp.one_lt, hp_notmem_next, p, (hall_next p).mpr rfl, dvd_refl p⟩
  have ha3_le : a (m + 3) ≤ p := a_add_two_le (m + 1) p hcand_p
  obtain ⟨_, _, s, hs, hsa3⟩ := a_add_two_candidate (m + 1)
  have hsp : s = p := (hall_next s).mp hs
  rw [hsp] at hsa3
  have ha3_ge : p ≤ a (m + 3) := Nat.le_of_dvd (a_pos (m + 3)) hsa3
  exact ⟨m, r, rfl, hr, ha_eq, le_antisymm ha3_le ha3_ge⟩

private lemma primes_increasing :
    ∀ i j, i < j → (a i).Prime → (a j).Prime → a i < a j := by
  classical
  intro i j hij hpi hpj
  by_contra hnotlt
  push Not at hnotlt
  have hne : a i ≠ a j := fun h => absurd (a_injective h) (by omega)
  have hqp : a j < a i := lt_of_le_of_ne hnotlt hne.symm
  set p := a i
  set q := a j
  have hq_ne_2 : q ≠ 2 := by
    intro hq2
    have hj1 : j = 1 := a_injective (by rw [show a 1 = 2 from rfl]; exact hq2)
    have hi0 : i = 0 := by omega
    have : p = 1 := by simp [p, hi0, a]
    exact hpi.ne_one this
  have hp_ne_2 : p ≠ 2 := by
    have := hpj.two_le
    omega
  have hex_p : ∃ k, p ∣ a k := ⟨i, dvd_refl p⟩
  let kp := Nat.find hex_p
  have hkp_dvd : p ∣ a kp := Nat.find_spec hex_p
  have hkp_min : ∀ t < kp, ¬ (p ∣ a t) := fun t ht => Nat.find_min hex_p ht
  obtain ⟨m, r, hkp_eq, hr, hakp, hakp1⟩ := first_multiple_odd_prime hpi hp_ne_2 kp hkp_dvd hkp_min
  have hi_eq : i = kp + 1 := a_injective (hakp1.symm)
  -- Show q divides some term at index < kp.
  have hq_before : ∃ t < kp, q ∣ a t := by
    by_cases hqr : q = r
    · exact ⟨m + 1, by omega, hqr ▸ hr.2.1⟩
    · have hrq_lt : r * q < a kp := by
        rw [hakp]
        exact Nat.mul_lt_mul_of_pos_left hqp hr.1.pos
      have hrq_mem : r * q ∈ (state m).1 := by
        by_contra hnotmem
        have hcand : candidate (state m).1 (a m) (a (m + 1)) (r * q) :=
          ⟨by have := hr.1.two_le; have := hpj.two_le; nlinarith,
            hnotmem, r, hr, dvd_mul_right r q⟩
        have hle : a (m + 2) ≤ r * q := a_add_two_le m (r * q) hcand
        rw [← hkp_eq] at hle
        omega
      rw [mem_state_iff] at hrq_mem
      obtain ⟨t, ht, hta⟩ := hrq_mem
      exact ⟨t, by omega, ⟨r, by rw [hta]; ring⟩⟩
  have hex_q : ∃ k, q ∣ a k := ⟨j, dvd_refl q⟩
  let kq := Nat.find hex_q
  have hkq_dvd : q ∣ a kq := Nat.find_spec hex_q
  have hkq_min : ∀ t < kq, ¬ (q ∣ a t) := fun t ht => Nat.find_min hex_q ht
  obtain ⟨t, htkp, hqt⟩ := hq_before
  have hkq_lt_kp : kq < kp := lt_of_le_of_lt (Nat.find_min' hex_q hqt) htkp
  obtain ⟨_, _, _, _, _, hakq1⟩ := first_multiple_odd_prime hpj hq_ne_2 kq hkq_dvd hkq_min
  have hj_eq : j = kq + 1 := a_injective (hakq1.symm)
  omega

end OMA.A382868Proof

open OMA.A382868Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a382868.main :=
  ⟨⟨a_injective, a_surjective⟩, primes_increasing⟩
