import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3

/-!
# Directed chain decomposition and mod-96 odd-valuation reduction for high jumps

Reduction of `Erdos1052.erdos_1052.R2.H2.R3.H2` (bounding the number of high-jump
simple primes `q ∈ S` with `ordCompl[2] (1 + q) ∈ S` and `32 ∣ 1 + q` uniformly in
the 2-adic exponent `a` for a fixed odd powerful core `c`).

In any unitary-perfect completion `2^a * c * ∏_{p ∈ S} p`, the odd-part shift map
`d(q) = ordCompl[2] (1 + q)` is injective (`demand_inj`) and strictly decreasing
(`d(q) < q`) on `{q ∈ S | d(q) ∈ S}`. Consequently:

1. The directed predecessor graph on `S` decomposes into disjoint finite maximal
   chains, each rooted at a prime `f 0 ∈ S` with `d(f 0) ∉ S` and ending at a sink
   `f L ∈ S` with `∀ q ∈ S, d(q) ≠ f L`. The number of sinks equals the number of
   chain roots (`sink_card_eq_root_card`).
2. Every high-jump prime `q ∈ S` (`d(q) ∈ S` and `32 ∣ 1 + q`) outside at most
   `c.factorization 3 + 2` exceptions satisfies `q ≡ 31 (mod 96)` and has odd
   2-adic valuation `Odd ((1 + q).factorization 2)` (`high_jump_mod96_odd_val`).
3. Covering all remaining high-jump primes by the maximal chains of the sinks of `S`
   reduces `R3.H2` to:
   - `H1`: a uniform bound on the width (the number of sinks / maximal chains in `S`),
   - `H2`: a uniform bound on the depth (the number of odd-valuation `≡ 31 (mod 96)`
     high jumps along any single maximal directed chain in `S`).

Credit: @edwardmcmurray
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1

open scoped BigOperators

/-- Uniform bound on the width of the odd-shift graph: the number of sinks (equivalently
maximal directed chains) in `S`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => ∀ q ∈ S, ordCompl[2] (1 + q) ≠ p)).card ≤ K

/-- Uniform bound on the depth along a single maximal directed prime chain in `S`:
the number of odd-valuation high jumps congruent to `31 (mod 96)`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ L : ℕ, ∀ f : ℕ → ℕ,
        (∀ i ≤ L, f i ∈ S) →
        (∀ i < L, ordCompl[2] (1 + f (i + 1)) = f i) →
        ordCompl[2] (1 + f 0) ∉ S →
        (∀ q ∈ S, ordCompl[2] (1 + q) ≠ f L) →
        ((Finset.range L).filter (fun i =>
          Odd ((1 + f (i + 1)).factorization 2) ∧ f (i + 1) % 96 = 31)).card ≤ K

lemma odd_demands_divide {a c : ℕ} {S : Finset ℕ}
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * (∏ q ∈ S, q)) :
    (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ c * ∏ q ∈ S, q := by
  have hd := Finset.prod_dvd_prod_of_dvd (s := S) (fun q : ℕ => ordCompl[2] (1 + q))
    (fun q => 1 + q) (fun q _ => Nat.ordCompl_dvd (1 + q) 2)
  have hm := hd.trans (dvd_mul_left (∏ q ∈ S, (1 + q))
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)))
  rw [hbal, show 2 * (2 ^ a * c) * (∏ q ∈ S, q) = 2 ^ (a + 1) * (c * ∏ q ∈ S, q) by
    rw [pow_succ]; ac_rfl] at hm
  have hcop : (∏ q ∈ S, ordCompl[2] (1 + q)).Coprime 2 :=
    Nat.coprime_prod_left_iff.mpr fun q _ =>
      (Nat.prime_two.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + q ≠ 0))).symm
  exact (hcop.pow_right (a + 1)).dvd_of_dvd_mul_left hm

private lemma two_pow_even_mod_three (k : ℕ) : (2 ^ (2 * k)) % 3 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.mul_succ, pow_add]
    omega

private lemma odd_of_two_pow_mul_mod_three {v r q : ℕ}
    (hv : 2 ^ v * r = 1 + q) (hq : q % 3 = 1) (hr : r % 3 = 1) : Odd v := by
  by_contra h
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp h
  have hv2 : v = 2 * k := by omega
  have hpow := two_pow_even_mod_three k
  rw [hv2] at hv
  have hmod : (2 ^ (2 * k) * r) % 3 = (1 + q) % 3 := congrArg (· % 3) hv
  rw [Nat.mul_mod, hpow, hr] at hmod
  omega

private lemma ordCompl_lt_self {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hr : 2 ≤ ordCompl[2] (1 + q)) : ordCompl[2] (1 + q) < q := by
  have hodd : Odd q := hq.odd_of_ne_two hq2
  have h2dvd : 2 ∣ 1 + q := by obtain ⟨k, hk⟩ := hodd; exact ⟨k + 1, by omega⟩
  have hvpos : 0 < (1 + q).factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd (by omega) h2dvd
  have hpow : 2 ≤ 2 ^ (1 + q).factorization 2 := Nat.le_pow hvpos
  have hsplit : 2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q) = 1 + q :=
    Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  have hmul : 2 * ordCompl[2] (1 + q) ≤ 2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q) :=
    Nat.mul_le_mul_right _ hpow
  omega

/-- Because `ordCompl[2] (1 + ·)` is injective on `{q ∈ S | ordCompl[2] (1 + q) ∈ S}`,
the number of sinks in `S` equals the number of chain roots in `S`. -/
theorem sink_card_eq_root_card {c : ℕ} {S : Finset ℕ} (hc : c ≠ 0)
    (hp : ∀ q ∈ S, q.Prime) (hout : ∀ q ∈ S, ¬ q ∣ c)
    (balance : (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ c * ∏ q ∈ S, q) :
    (S.filter (fun p => ∀ q ∈ S, ordCompl[2] (1 + q) ≠ p)).card =
      (S.filter (fun q => ordCompl[2] (1 + q) ∉ S)).card := by
  classical
  let d (q : ℕ) := ordCompl[2] (1 + q)
  have hd : ∀ q ∈ S, d q ≠ 0 := fun q _ => (Nat.ordCompl_pos 2 (by omega : 1 + q ≠ 0)).ne'
  let Sin := S.filter (fun q => d q ∈ S)
  let R := S.filter (fun q => d q ∉ S)
  let Sinks := S.filter (fun p => ∀ q ∈ S, d q ≠ p)
  have hinj : Set.InjOn d (↑Sin : Set ℕ) := by
    intro q hq r hr he
    have hq' := Finset.mem_filter.mp hq
    have hr' := Finset.mem_filter.mp hr
    exact OMA.R_Erdos1052_erdos_1052_R2_H2_R3.demand_inj hc hp hout hd balance
      hq'.1 hr'.1 hq'.2 he
  have himg_sub : Sin.image d ⊆ S := by
    intro p hp'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp'
    exact (Finset.mem_filter.mp hq).2
  have hdisj_sinks : Disjoint Sinks (Sin.image d) := by
    rw [Finset.disjoint_left]
    intro p hpS hpI
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hpI
    exact (Finset.mem_filter.mp hpS).2 q (Finset.mem_filter.mp hq).1 rfl
  have hunion_sinks : Sinks ∪ Sin.image d = S := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, Sinks, Sin]
    constructor
    · rintro (⟨hpS, _⟩ | ⟨q, ⟨_, hqS⟩, rfl⟩)
      · exact hpS
      · exact hqS
    · intro hpS
      by_cases h : ∃ q ∈ S, d q = p
      · obtain ⟨q, hqS, rfl⟩ := h
        exact Or.inr ⟨q, ⟨hqS, hpS⟩, rfl⟩
      · push Not at h
        exact Or.inl ⟨hpS, h⟩
  have hcard_sinks : Sinks.card + (Sin.image d).card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj_sinks, hunion_sinks]
  have hcard_roots : R.card + Sin.card = S.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
    congr 1
    ext q
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  rw [Finset.card_image_of_injOn hinj] at hcard_sinks
  change Sinks.card = R.card
  omega

/-- All but at most `c.factorization 3 + 2` high-jump primes in `S` satisfy
`q ≡ 31 (mod 96)` and have odd 2-adic valuation `v_2(1 + q)`. -/
theorem high_jump_mod96_odd_val {c : ℕ} {S : Finset ℕ} (hc : c ≠ 0)
    (hp : ∀ q ∈ S, q.Prime) (hout : ∀ q ∈ S, ¬ q ∣ c)
    (balance : (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ c * ∏ q ∈ S, q) :
    (S.filter (fun q => ordCompl[2] (1 + q) ∈ S ∧ 32 ∣ 1 + q)).card ≤
      (S.filter (fun q => ordCompl[2] (1 + q) ∈ S ∧
        Odd ((1 + q).factorization 2) ∧ q % 96 = 31)).card +
      (c.factorization 3 + 2) := by
  classical
  let d (q : ℕ) := ordCompl[2] (1 + q)
  have hd : ∀ q ∈ S, d q ≠ 0 := fun q _ => (Nat.ordCompl_pos 2 (by omega : 1 + q ≠ 0)).ne'
  let O := S.filter (fun q => d q ∈ S ∧ 32 ∣ 1 + q)
  let Ogood := S.filter (fun q => d q ∈ S ∧ Odd ((1 + q).factorization 2) ∧ q % 96 = 31)
  let E1 := O.filter (fun q => d q = 3)
  let E2 := O.filter (fun q => 3 ∣ d (d q))
  have hinjO : Set.InjOn d (↑O : Set ℕ) := by
    intro q hq r hr he
    have hq' := Finset.mem_filter.mp hq
    have hr' := Finset.mem_filter.mp hr
    exact OMA.R_Erdos1052_erdos_1052_R2_H2_R3.demand_inj hc hp hout hd balance
      hq'.1 hr'.1 hq'.2.1 he
  have hE1 : E1.card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro q hq r hr
    have hq' := Finset.mem_filter.mp hq
    have hr' := Finset.mem_filter.mp hr
    exact hinjO hq'.1 hr'.1 (hq'.2.trans hr'.2.symm)
  have hE2 : E2.card ≤ c.factorization 3 + 1 := by
    have hbudget := OMA.R_Erdos1052_erdos_1052_R2_H2_R3.demand_budget hc hp hd balance Nat.prime_three
    have hcard : E2.card ≤ (S.filter (fun r => 3 ∣ d r)).card := by
      apply Finset.card_le_card_of_injOn d
      · intro q hq
        have hq' := Finset.mem_filter.mp hq
        have hqO := Finset.mem_filter.mp hq'.1
        exact Finset.mem_filter.mpr ⟨hqO.2.1, hq'.2⟩
      · intro q hq r hr he
        exact hinjO (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hr).1 he
    split_ifs at hbudget <;> omega
  have hsub : O ⊆ Ogood ∪ E1 ∪ E2 := by
    intro q hqO
    have hqO' := Finset.mem_filter.mp hqO
    obtain ⟨hqS, hrS, h32⟩ := hqO'
    by_cases hr3 : d q = 3
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqO, hr3⟩))
    · by_cases hdd3 : 3 ∣ d (d q)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqO, hdd3⟩)
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqS, hrS, ?_, ?_⟩))
        · have hrp : (d q).Prime := hp (d q) hrS
          have hqp : q.Prime := hp q hqS
          have hqge : 31 ≤ q := by
            obtain ⟨m, hm⟩ := h32
            have hqpos : 0 < q := hqp.pos
            omega
          have h3nd_r : ¬ 3 ∣ d q := fun h => hr3 ((hrp.dvd_iff_eq (by decide : 3 ≠ 1)).mp h)
          have hsplit_q : 2 ^ (1 + q).factorization 2 * d q = 1 + q :=
            Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
          have h3nd_q1 : ¬ 3 ∣ 1 + q := by
            rw [← hsplit_q]
            intro h
            rcases Nat.prime_three.dvd_mul.mp h with h2 | hr'
            · have := Nat.prime_three.dvd_of_dvd_pow h2
              omega
            · exact h3nd_r hr'
          have hqmod3 : q % 3 = 1 := by
            have h3nd_q : ¬ 3 ∣ q := fun h => by
              have := (hqp.dvd_iff_eq (by decide : 3 ≠ 1)).mp h
              omega
            omega
          have hsplit_r : 2 ^ (1 + d q).factorization 2 * d (d q) = 1 + d q :=
            Nat.ordProj_mul_ordCompl_eq_self (1 + d q) 2
          have h3nd_r1 : ¬ 3 ∣ 1 + d q := by
            rw [← hsplit_r]
            intro h
            rcases Nat.prime_three.dvd_mul.mp h with h2 | hdd'
            · have := Nat.prime_three.dvd_of_dvd_pow h2
              omega
            · exact hdd3 hdd'
          have hrmod3 : d q % 3 = 1 := by omega
          exact odd_of_two_pow_mul_mod_three hsplit_q hqmod3 hrmod3
        · have hrp : (d q).Prime := hp (d q) hrS
          have hqp : q.Prime := hp q hqS
          have hqge : 31 ≤ q := by
            obtain ⟨m, hm⟩ := h32
            have hqpos : 0 < q := hqp.pos
            omega
          have h3nd_r : ¬ 3 ∣ d q := fun h => hr3 ((hrp.dvd_iff_eq (by decide : 3 ≠ 1)).mp h)
          have hsplit_q : 2 ^ (1 + q).factorization 2 * d q = 1 + q :=
            Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
          have h3nd_q1 : ¬ 3 ∣ 1 + q := by
            rw [← hsplit_q]
            intro h
            rcases Nat.prime_three.dvd_mul.mp h with h2 | hr'
            · have := Nat.prime_three.dvd_of_dvd_pow h2
              omega
            · exact h3nd_r hr'
          have h3nd_q : ¬ 3 ∣ q := fun h => by
            have := (hqp.dvd_iff_eq (by decide : 3 ≠ 1)).mp h
            omega
          have hq1_mod : (1 + q) % 3 ≠ 0 := fun h => h3nd_q1 (Nat.dvd_iff_mod_eq_zero.mpr h)
          have hq_mod : q % 3 ≠ 0 := fun h => h3nd_q (Nat.dvd_iff_mod_eq_zero.mpr h)
          have hq3 : q % 3 = 1 := by omega
          obtain ⟨m, hm⟩ := h32
          have hm3 : m % 3 = 1 := by omega
          omega
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (Ogood ∪ E1) E2
  have h3 := Finset.card_union_le Ogood E1
  change O.card ≤ Ogood.card + (c.factorization 3 + 2)
  omega

/-- Every prime in `S` is reached by iterating `ordCompl[2] (1 + ·)` backward from some sink
of `S`, staying inside `S` at every step. -/
theorem exists_sink_iterate {S : Finset ℕ} (hp : ∀ q ∈ S, q.Prime ∧ q ≠ 2) :
    ∀ q ∈ S, ∃ s ∈ S.filter (fun p => ∀ r ∈ S, ordCompl[2] (1 + r) ≠ p),
      ∃ j : ℕ, (fun x => ordCompl[2] (1 + x))^[j] s = q ∧
        ∀ t ≤ j, (fun x => ordCompl[2] (1 + x))^[t] s ∈ S := by
  classical
  let d (x : ℕ) := ordCompl[2] (1 + x)
  let M : ℕ := if h : S.Nonempty then S.max' h else 0
  have hleM : ∀ x ∈ S, x ≤ M := fun x hx => by
    have hne : S.Nonempty := ⟨x, hx⟩
    simp only [M, dif_pos hne]
    exact Finset.le_max' S x hx
  have haux : ∀ n : ℕ, ∀ q ∈ S, M - q ≤ n →
      ∃ s ∈ S.filter (fun p => ∀ r ∈ S, d r ≠ p),
        ∃ j : ℕ, d^[j] s = q ∧ ∀ t ≤ j, d^[t] s ∈ S := by
    intro n
    induction n with
    | zero =>
      intro q hqS hmq
      have hqeq : q = M := by have := hleM q hqS; omega
      refine ⟨q, Finset.mem_filter.mpr ⟨hqS, ?_⟩, 0, rfl, fun t ht => by
        have ht0 : t = 0 := by omega
        subst ht0; exact hqS⟩
      intro r hrS hdr
      have hdr2 : 2 ≤ ordCompl[2] (1 + r) := by change 2 ≤ d r; rw [hdr]; exact (hp q hqS).1.two_le
      have hlt : d r < r := ordCompl_lt_self (hp r hrS).1 (hp r hrS).2 hdr2
      have := hleM r hrS
      omega
    | succ n ih =>
      intro q hqS hmq
      by_cases hsink : ∀ r ∈ S, d r ≠ q
      · exact ⟨q, Finset.mem_filter.mpr ⟨hqS, hsink⟩, 0, rfl, fun t ht => by
          have ht0 : t = 0 := by omega
          subst ht0; exact hqS⟩
      · push Not at hsink
        obtain ⟨r, hrS, hdr⟩ := hsink
        have hdr2 : 2 ≤ ordCompl[2] (1 + r) := by change 2 ≤ d r; rw [hdr]; exact (hp q hqS).1.two_le
        have hlt : q < r := hdr ▸ ordCompl_lt_self (hp r hrS).1 (hp r hrS).2 hdr2
        have hrm : M - r ≤ n := by have := hleM r hrS; omega
        obtain ⟨s, hs, j, hj, hstay⟩ := ih r hrS hrm
        refine ⟨s, hs, j + 1, ?_, ?_⟩
        · rw [Function.iterate_succ_apply', hj, hdr]
        · intro t ht
          rcases Nat.lt_or_eq_of_le ht with htl | rfl
          · exact hstay t (by omega)
          · rw [Function.iterate_succ_apply', hj, hdr]
            exact hqS
  intro q hqS
  exact haux (M - q) q hqS le_rfl

/-- Iterating `ordCompl[2] (1 + ·)` backward from any `s ∈ S` must exit `S` in at most `s + 1` steps. -/
private lemma exists_iterate_exit {S : Finset ℕ} (hp : ∀ q ∈ S, q.Prime ∧ q ≠ 2)
    {s : ℕ} (hs : s ∈ S) :
    ∃ n : ℕ, (fun x => ordCompl[2] (1 + x))^[n + 1] s ∉ S := by
  let d (x : ℕ) := ordCompl[2] (1 + x)
  by_contra h
  push Not at h
  have hdec : ∀ k : ℕ, d^[k] s + k ≤ s := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hkS : d^[k] s ∈ S := by
        cases k with
        | zero => exact hs
        | succ m => exact h m
      have hk1S : d^[k + 1] s ∈ S := h k
      have hlt : d (d^[k] s) < d^[k] s :=
        ordCompl_lt_self (hp _ hkS).1 (hp _ hkS).2
          (by change 2 ≤ d (d^[k] s); rw [← Function.iterate_succ_apply' d k s]; exact (hp _ hk1S).1.two_le)
      rw [Function.iterate_succ_apply']
      omega
  have := hdec (s + 1)
  omega

/-- Covering `Ogood` by the maximal directed chains ending at the sinks of `S` bounds `Ogood.card`
by `|Sinks(S)| * K_chain`. -/
theorem maximal_chain_cover {S : Finset ℕ} {Kchain : ℕ}
    (hp : ∀ q ∈ S, q.Prime ∧ q ≠ 2)
    (hchain : ∀ L : ℕ, ∀ f : ℕ → ℕ,
      (∀ i ≤ L, f i ∈ S) →
      (∀ i < L, ordCompl[2] (1 + f (i + 1)) = f i) →
      ordCompl[2] (1 + f 0) ∉ S →
      (∀ q ∈ S, ordCompl[2] (1 + q) ≠ f L) →
      ((Finset.range L).filter (fun i =>
        Odd ((1 + f (i + 1)).factorization 2) ∧ f (i + 1) % 96 = 31)).card ≤ Kchain) :
    (S.filter (fun q => ordCompl[2] (1 + q) ∈ S ∧
      Odd ((1 + q).factorization 2) ∧ q % 96 = 31)).card ≤
    (S.filter (fun p => ∀ q ∈ S, ordCompl[2] (1 + q) ≠ p)).card * Kchain := by
  classical
  let d (x : ℕ) := ordCompl[2] (1 + x)
  let Sinks := S.filter (fun p => ∀ q ∈ S, d q ≠ p)
  let Ogood := S.filter (fun q => d q ∈ S ∧ Odd ((1 + q).factorization 2) ∧ q % 96 = 31)
  let len (s : ℕ) : ℕ :=
    if h : ∃ n, d^[n + 1] s ∉ S then Nat.find h else 0
  let chain (s : ℕ) (i : ℕ) : ℕ := d^[len s - i] s
  let goodOn (s : ℕ) : Finset ℕ :=
    ((Finset.range (len s)).filter (fun i =>
      Odd ((1 + chain s (i + 1)).factorization 2) ∧ chain s (i + 1) % 96 = 31)).image
        (fun i => chain s (i + 1))
  have hcov : Ogood ⊆ Sinks.biUnion goodOn := by
    intro q hqO
    obtain ⟨hqS, hdqS, hodd, h96⟩ := Finset.mem_filter.mp hqO
    obtain ⟨s, hsSink, j, hj, hstay⟩ := exists_sink_iterate hp q hqS
    have hsS : s ∈ S := (Finset.mem_filter.mp hsSink).1
    have hex : ∃ n, d^[n + 1] s ∉ S := exists_iterate_exit hp hsS
    have hlen_def : len s = Nat.find hex := dif_pos hex
    have hnot : d^[len s + 1] s ∉ S := hlen_def ▸ Nat.find_spec hex
    have hjlt : j < len s := by
      by_contra! hge
      have hmem : d^[len s + 1] s ∈ S := by
        rcases Nat.lt_or_eq_of_le hge with hlt | heq
        · exact hstay (len s + 1) (by omega)
        · rw [heq, Function.iterate_succ_apply', hj]
          exact hdqS
      exact hnot hmem
    refine Finset.mem_biUnion.mpr ⟨s, hsSink, Finset.mem_image.mpr ⟨len s - 1 - j, ?_, ?_⟩⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_, ?_⟩
      · have heq : chain s (len s - 1 - j + 1) = q := by
          dsimp only [chain]
          rw [show len s - (len s - 1 - j + 1) = j by omega, hj]
        rw [heq]
        exact hodd
      · have heq : chain s (len s - 1 - j + 1) = q := by
          dsimp only [chain]
          rw [show len s - (len s - 1 - j + 1) = j by omega, hj]
        rw [heq]
        exact h96
    · dsimp only [chain]
      rw [show len s - (len s - 1 - j + 1) = j by omega, hj]
  have hcard_each : ∀ s ∈ Sinks, (goodOn s).card ≤ Kchain := by
    intro s hsSink
    have hsS : s ∈ S := (Finset.mem_filter.mp hsSink).1
    have hsProp : ∀ q ∈ S, d q ≠ s := (Finset.mem_filter.mp hsSink).2
    have hex : ∃ n, d^[n + 1] s ∉ S := exists_iterate_exit hp hsS
    have hlen_def : len s = Nat.find hex := dif_pos hex
    have hstay_len : ∀ t ≤ len s, d^[t] s ∈ S := by
      intro t ht
      cases t with
      | zero => exact hsS
      | succ m =>
        by_contra hnout
        have hmin : Nat.find hex ≤ m := Nat.find_min' hex hnout
        omega
    have hnot : d^[len s + 1] s ∉ S := hlen_def ▸ Nat.find_spec hex
    refine Finset.card_image_le.trans ?_
    refine hchain (len s) (chain s) ?_ ?_ ?_ ?_
    · intro i hi
      exact hstay_len (len s - i) (by omega)
    · intro i hi
      change d (d^[len s - (i + 1)] s) = d^[len s - i] s
      rw [← Function.iterate_succ_apply' d (len s - (i + 1)) s]
      congr 1
      omega
    · change d (d^[len s - 0] s) ∉ S
      rw [Nat.sub_zero, ← Function.iterate_succ_apply' d (len s) s]
      exact hnot
    · dsimp only [chain]
      rw [Nat.sub_self, Function.iterate_zero_apply]
      exact hsProp
  calc Ogood.card
      ≤ (Sinks.biUnion goodOn).card := Finset.card_le_card hcov
    _ ≤ ∑ s ∈ Sinks, (goodOn s).card := Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ Sinks, Kchain := Finset.sum_le_sum hcard_each
    _ = Sinks.card * Kchain := by simp

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3.H2 := by
  intro h1 h2 c hc powerful
  obtain ⟨K1, hK1⟩ := h1 c hc powerful
  obtain ⟨K2, hK2⟩ := h2 c hc powerful
  refine ⟨K1 * K2 + (c.factorization 3 + 2), ?_⟩
  intro a S b u ha hS hsub hp hbal
  have hp_prime : ∀ q ∈ S, q.Prime := fun q hq => (hp q hq).1
  have hout_c : ∀ q ∈ S, ¬ q ∣ c := fun q hq h =>
    (hp q hq).2 (dvd_mul_of_dvd_right h (2 ^ a))
  have hp_ne2 : ∀ q ∈ S, q.Prime ∧ q ≠ 2 := fun q hq =>
    ⟨(hp q hq).1, fun h2 =>
      (hp q hq).2 (h2 ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a ≠ 0)) c)⟩
  have hodd_div := odd_demands_divide hbal
  have hmod96 := high_jump_mod96_odd_val hc.pos.ne' hp_prime hout_c hodd_div
  have hwidth := hK1 a S ha hS hsub hp hbal
  have hdepth := maximal_chain_cover hp_ne2 (hK2 a S ha hS hsub hp hbal)
  have hmul : (S.filter (fun p => ∀ q ∈ S, ordCompl[2] (1 + q) ≠ p)).card * K2 ≤ K1 * K2 :=
    Nat.mul_le_mul_right K2 hwidth
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1
