import OMAStatements.S_mo_416579

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.P_mo_416579

open OMA.S_mo_416579
open scoped BigOperators

/-! ### Part 1: Basic arithmetic lemmas on `A`, `E`, and `maxPrime` -/

private lemma two_le_of_mem_E {n : ℕ} (hn : n ∈ E) : 2 ≤ n := by
  obtain ⟨hpos, hdvd, _⟩ := hn
  by_contra h
  have hn1 : n = 1 := by omega
  subst hn1
  simp [A] at hdvd

private lemma A_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : A (a * b) = A a + A b := by
  unfold A
  rw [(Nat.perm_primeFactorsList_mul ha hb).sum_eq, List.sum_append]

private lemma A_prime {p : ℕ} (hp : p.Prime) : A p = p := by
  simp [A, Nat.primeFactorsList_prime hp]

private lemma list_sum_le_prod :
    ∀ l : List ℕ, (∀ p ∈ l, 2 ≤ p) → (l = [] ∨ 2 ≤ l.prod) ∧ l.sum ≤ l.prod
  | [], _ => ⟨Or.inl rfl, by simp⟩
  | p :: t, h => by
    have hp : 2 ≤ p := h p (by simp)
    have ht := list_sum_le_prod t (fun q hq => h q (by simp [hq]))
    rcases ht.1 with rfl | htp
    · exact ⟨Or.inr (by simpa using hp), by simp⟩
    · refine ⟨Or.inr ?_, ?_⟩
      · simp only [List.prod_cons]; nlinarith
      · simp only [List.sum_cons, List.prod_cons]; nlinarith [ht.2]

private lemma A_le_self (m : ℕ) : A m ≤ m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [A]
  · have h := (list_sum_le_prod m.primeFactorsList (fun p hp =>
      (Nat.prime_of_mem_primeFactorsList hp).two_le)).2
    rwa [Nat.prod_primeFactorsList hm] at h

private lemma A_pos {m : ℕ} (hm : 2 ≤ m) : 0 < A m := by
  have hm0 : m ≠ 0 := by omega
  have hne : m.primeFactorsList ≠ [] := by
    intro h
    have hp := Nat.prod_primeFactorsList hm0
    rw [h] at hp
    simp at hp
    omega
  obtain ⟨p, t, hpt⟩ := List.exists_cons_of_ne_nil hne
  have hp : 2 ≤ p := (Nat.prime_of_mem_primeFactorsList (by rw [hpt]; simp)).two_le
  unfold A
  rw [hpt, List.sum_cons]
  omega

private lemma two_pow_card_primeFactors_le {k : ℕ} (hk : 1 ≤ k) :
    2 ^ k.primeFactors.card ≤ k := by
  have hk0 : k ≠ 0 := by omega
  calc
    2 ^ k.primeFactors.card = ∏ _p ∈ k.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ k.primeFactors, p ^ k.factorization p := by
      refine Finset.prod_le_prod' fun p hp => ?_
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpos : 1 ≤ k.factorization p := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
        omega
      calc
        2 ≤ p := hpr.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ k.factorization p := Nat.pow_le_pow_right hpr.pos hpos
    _ = k.factorization.prod (· ^ ·) := by
      rw [Finsupp.prod, Nat.support_factorization]
    _ = k := Nat.prod_factorization_pow_eq_self hk0

private lemma primeFactorsList_length_pow_prime {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p ^ e).primeFactorsList.length = e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, (Nat.perm_primeFactorsList_mul (pow_ne_zero e hp.ne_zero) hp.ne_zero).length_eq,
      List.length_append, ih, Nat.primeFactorsList_prime hp]
    simp

private lemma card_divisors_pow_prime {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p ^ e).divisors.card = e + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

private lemma length_primeFactorsList_le_card_divisors :
    ∀ r : ℕ, 1 ≤ r → r.primeFactorsList.length ≤ r.divisors.card := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr
    rcases eq_or_lt_of_le hr with rfl | hr2
    · simp
    · let p := r.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hr0 : r ≠ 0 := by omega
      let e := r.factorization p
      let s := ordCompl[p] r
      have he : 1 ≤ e := by
        have hdvd : p ∣ r := Nat.minFac_dvd r
        have hmem : p ∈ r.factorization.support := by
          rw [Nat.support_factorization, Nat.mem_primeFactors]
          exact ⟨hp, hdvd, hr0⟩
        have := Finsupp.mem_support_iff.mp hmem
        omega
      have hmul : p ^ e * s = r := Nat.ordProj_mul_ordCompl_eq_self r p
      have hs0 : s ≠ 0 := by
        intro h; rw [h, mul_zero] at hmul; exact hr0 hmul.symm
      have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
      have hpe : 2 ≤ p ^ e := by
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
      have hslt : s < r := by
        calc s = 1 * s := (one_mul s).symm
          _ < p ^ e * s := Nat.mul_lt_mul_of_pos_right (by omega) hs1
          _ = r := hmul
      have hcop : Nat.Coprime (p ^ e) s := (Nat.coprime_ordCompl hp hr0).pow_left e
      have hlen : r.primeFactorsList.length = e + s.primeFactorsList.length := by
        rw [← hmul, (Nat.perm_primeFactorsList_mul (pow_ne_zero e hp.ne_zero) hs0).length_eq,
          List.length_append, primeFactorsList_length_pow_prime hp e]
      have hdiv : r.divisors.card = (e + 1) * s.divisors.card := by
        rw [← hmul, hcop.card_divisors_mul, card_divisors_pow_prime hp e]
      have hsdiv : 1 ≤ s.divisors.card :=
        Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hs0⟩
      have hih := ih s hslt hs1
      rw [hlen, hdiv]
      nlinarith

private noncomputable def maxPrime (n : ℕ) : ℕ :=
  if h : n.primeFactors.Nonempty then n.primeFactors.max' h else 0

private lemma primeFactors_nonempty {n : ℕ} (hn : 2 ≤ n) : n.primeFactors.Nonempty :=
  ⟨n.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n, by omega⟩⟩

private lemma maxPrime_mem_primeFactors {n : ℕ} (hn : 2 ≤ n) :
    maxPrime n ∈ n.primeFactors := by
  unfold maxPrime
  rw [dif_pos (primeFactors_nonempty hn)]
  exact Finset.max'_mem _ _

private lemma maxPrime_prime {n : ℕ} (hn : 2 ≤ n) : (maxPrime n).Prime :=
  Nat.prime_of_mem_primeFactors (maxPrime_mem_primeFactors hn)

private lemma maxPrime_dvd {n : ℕ} (hn : 2 ≤ n) : maxPrime n ∣ n :=
  Nat.dvd_of_mem_primeFactors (maxPrime_mem_primeFactors hn)

private lemma le_maxPrime_of_mem_primeFactors {n q : ℕ} (hq : q ∈ n.primeFactors) :
    q ≤ maxPrime n := by
  have hne : n.primeFactors.Nonempty := ⟨q, hq⟩
  unfold maxPrime
  rw [dif_pos hne]
  exact Finset.le_max' _ _ hq

private lemma one_le_factorization_maxPrime {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ n.factorization (maxPrime n) := by
  have hmem := maxPrime_mem_primeFactors hn
  rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hmem
  omega

private lemma ordCompl_maxPrime_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < ordCompl[maxPrime n] n :=
  Nat.ordCompl_pos (maxPrime n) (by omega)

private lemma ordCompl_maxPrime_smooth {n q : ℕ} (hn : 2 ≤ n)
    (hq : q ∈ (ordCompl[maxPrime n] n).primeFactors) :
    q < maxPrime n := by
  have hpr : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hdvd : q ∣ ordCompl[maxPrime n] n := Nat.dvd_of_mem_primeFactors hq
  have hdvdn : q ∣ n := dvd_trans hdvd (Nat.ordCompl_dvd n (maxPrime n))
  have hqmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr, hdvdn, by omega⟩
  have hle : q ≤ maxPrime n := le_maxPrime_of_mem_primeFactors hqmem
  have hne : q ≠ maxPrime n := by
    intro heq
    rw [heq] at hdvd
    exact Nat.not_dvd_ordCompl (maxPrime_prime hn) (by omega) hdvd
  omega

private lemma list_prod_le_pow_length (B : ℕ) :
    ∀ l : List ℕ, (∀ p ∈ l, p ≤ B) → l.prod ≤ B ^ l.length
  | [], _ => by simp
  | p :: t, h => by
    simp only [List.prod_cons, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (h p (by simp)) (list_prod_le_pow_length B t (fun q hq => h q (by simp [hq])))

private lemma self_le_maxPrime_pow_card_divisors {m : ℕ} (hm : 2 ≤ m) :
    m ≤ (maxPrime m) ^ m.divisors.card := by
  have hm0 : m ≠ 0 := by omega
  have h1 : m ≤ (maxPrime m) ^ m.primeFactorsList.length := by
    conv_lhs => rw [← Nat.prod_primeFactorsList hm0]
    refine list_prod_le_pow_length (maxPrime m) m.primeFactorsList fun p hp => ?_
    exact le_maxPrime_of_mem_primeFactors (Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactorsList hp, Nat.dvd_of_mem_primeFactorsList hp, hm0⟩)
  exact h1.trans (Nat.pow_le_pow_right (maxPrime_prime hm).pos
    (length_primeFactorsList_le_card_divisors m (by omega)))

/-! ### Part 2: Mod-6 elementary Euler product bound -/

private lemma harmonic_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / k ≤ 1 + Real.log N := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases eq_or_lt_of_le (Nat.zero_le N) with rfl | hNpos
    · simp
    · have hN1 : 1 ≤ N := hNpos
      have hih := ih hN1
      have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : N + 1 ∉ Finset.Icc 1 N := by simp
      rw [hsplit, Finset.sum_insert hnotmem]
      have hNposR : (0 : ℝ) < N := by positivity
      have hN1posR : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hlog : Real.log ((N : ℝ) / ((N : ℝ) + 1)) ≤ (N : ℝ) / ((N : ℝ) + 1) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hNposR hN1posR)
      rw [Real.log_div hNposR.ne' hN1posR.ne'] at hlog
      have hstep : (1 : ℝ) / ((N : ℝ) + 1) ≤ Real.log ((N : ℝ) + 1) - Real.log (N : ℝ) := by
        have : (N : ℝ) / ((N : ℝ) + 1) - 1 = -(1 / ((N : ℝ) + 1)) := by
          field_simp; ring
        linarith
      push_cast
      linarith

private lemma prime_mod_six {q : ℕ} (hq : q.Prime) (h7 : 7 ≤ q) :
    q % 6 = 1 ∨ q % 6 = 5 := by
  have h2 : ¬ (2 ∣ q) := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h; omega
  have h3 : ¬ (3 ∣ q) := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h; omega
  omega

private lemma sum_inv_sub_one_mod_six_le (N : ℕ) (r : ℕ) (hr : r = 1 ∨ r = 5)
    (S : Finset ℕ) (hS : ∀ q ∈ S, 7 ≤ q ∧ q < N ∧ q % 6 = r) :
    ∑ q ∈ S, (1 : ℝ) / ((q : ℝ) - 1) ≤ (1 / 6 : ℝ) * ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / k := by
  have hinj : Set.InjOn (fun q => q / 6) S := by
    intro a ha b hb hab
    dsimp only at hab
    have ha' := (hS a ha).2.2
    have hb' := (hS b hb).2.2
    omega
  have hsub : S.image (fun q => q / 6) ⊆ Finset.Icc 1 N := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨q, hq, rfl⟩
    have hq' := hS q hq
    simp only [Finset.mem_Icc]
    omega
  calc
    ∑ q ∈ S, (1 : ℝ) / ((q : ℝ) - 1)
      ≤ ∑ q ∈ S, (1 / 6 : ℝ) * ((1 : ℝ) / (q / 6 : ℕ)) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hq' := hS q hq
        have hkpos : 1 ≤ q / 6 := by omega
        have hkposR : (0 : ℝ) < (q / 6 : ℕ) := by positivity
        have hle : 6 * (q / 6 : ℕ) ≤ q - 1 := by omega
        have hleR : (6 : ℝ) * (q / 6 : ℕ) ≤ (q : ℝ) - 1 := by
          have : ((6 * (q / 6) : ℕ) : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hle
          rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q)] at this
          simpa using this
        rw [one_div_mul_one_div]
        exact one_div_le_one_div_of_le (by positivity) hleR
    _ = (1 / 6 : ℝ) * ∑ q ∈ S, (1 : ℝ) / ((q / 6 : ℕ) : ℝ) := by
        rw [Finset.mul_sum]
    _ = (1 / 6 : ℝ) * ∑ k ∈ S.image (fun q : ℕ => (q / 6 : ℕ)), (1 : ℝ) / (k : ℝ) := by
        rw [Finset.sum_image hinj]
    _ ≤ (1 / 6 : ℝ) * ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) := by
        gcongr

private lemma sum_log_inv_one_sub_prime_le (N : ℕ) (hN : 2 ≤ N) :
    ∑ q ∈ (Finset.range N).filter Nat.Prime, Real.log ((1 - 1 / (q : ℝ))⁻¹) ≤
      3 + (1 / 3 : ℝ) * Real.log N := by
  let Pset := (Finset.range N).filter Nat.Prime
  have hlog_le : ∑ q ∈ Pset, Real.log ((1 - 1 / (q : ℝ))⁻¹) ≤
      ∑ q ∈ Pset, (1 : ℝ) / ((q : ℝ) - 1) := by
    refine Finset.sum_le_sum fun q hq => ?_
    have hpr : q.Prime := (Finset.mem_filter.mp hq).2
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hpr.two_le
    have hpos : 0 < (1 - 1 / (q : ℝ))⁻¹ := by
      rw [inv_pos]
      have : 1 / (q : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
    have heq : (1 - 1 / (q : ℝ))⁻¹ - 1 = 1 / ((q : ℝ) - 1) := by
      have hq0 : (q : ℝ) ≠ 0 := by linarith
      have hqm1 : (q : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    linarith [Real.log_le_sub_one_of_pos hpos]
  let S_small := Pset.filter (· < 7)
  let S_big := Pset.filter (fun q => ¬ (q < 7))
  have hsplit : ∑ q ∈ Pset, (1 : ℝ) / ((q : ℝ) - 1) =
      ∑ q ∈ S_small, (1 : ℝ) / ((q : ℝ) - 1) + ∑ q ∈ S_big, (1 : ℝ) / ((q : ℝ) - 1) := by
    exact (Finset.sum_filter_add_sum_filter_not Pset (· < 7) _).symm
  have hsmall_sub : S_small ⊆ ({2, 3, 5} : Finset ℕ) := by
    intro q hq
    simp only [S_small, Pset, Finset.mem_filter, Finset.mem_range] at hq
    have hpr := hq.1.2
    have hlt := hq.2
    interval_cases q <;> (try norm_num at hpr) <;> norm_num
  have hsmall : ∑ q ∈ S_small, (1 : ℝ) / ((q : ℝ) - 1) ≤ 7 / 4 := by
    calc
      ∑ q ∈ S_small, (1 : ℝ) / ((q : ℝ) - 1)
        ≤ ∑ q ∈ ({2, 3, 5} : Finset ℕ), (1 : ℝ) / ((q : ℝ) - 1) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsmall_sub fun q hq _ => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl <;> norm_num
      _ = 7 / 4 := by norm_num
  let S1 := S_big.filter (fun q => q % 6 = 1)
  let S5 := S_big.filter (fun q => q % 6 = 5)
  have hbig_eq : S_big = S1 ∪ S5 := by
    ext q
    simp only [S1, S5, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hq
      have hq' : (q < N ∧ q.Prime) ∧ ¬ (q < 7) := by
        simpa [S_big, Pset] using hq
      rcases prime_mod_six hq'.1.2 (by omega) with h1 | h5
      · exact Or.inl ⟨hq, h1⟩
      · exact Or.inr ⟨hq, h5⟩
    · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
  have hdisj : Disjoint S1 S5 := by
    rw [Finset.disjoint_left]
    intro q h1 h5
    simp only [S1, S5, Finset.mem_filter] at h1 h5
    omega
  have hbig : ∑ q ∈ S_big, (1 : ℝ) / ((q : ℝ) - 1) ≤
      (1 / 3 : ℝ) * (1 + Real.log N) := by
    rw [hbig_eq, Finset.sum_union hdisj]
    have h1 := sum_inv_sub_one_mod_six_le N 1 (Or.inl rfl) S1 (fun q hq => by
      simp only [S1, S_big, Pset, Finset.mem_filter, Finset.mem_range] at hq
      omega)
    have h5 := sum_inv_sub_one_mod_six_le N 5 (Or.inr rfl) S5 (fun q hq => by
      simp only [S5, S_big, Pset, Finset.mem_filter, Finset.mem_range] at hq
      omega)
    have hH := harmonic_le_one_add_log N (by omega)
    linarith
  linarith

private lemma prod_inv_one_sub_prime_le (N : ℕ) (hN : 2 ≤ N) :
    ∏ q ∈ (Finset.range N).filter Nat.Prime, (1 - 1 / (q : ℝ))⁻¹ ≤
      Real.exp 3 * (N : ℝ) ^ ((1 : ℝ) / 3) := by
  let Pset := (Finset.range N).filter Nat.Prime
  have hpos : ∀ q ∈ Pset, 0 < (1 - 1 / (q : ℝ))⁻¹ := fun q hq => by
    have hpr : q.Prime := (Finset.mem_filter.mp hq).2
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hpr.two_le
    rw [inv_pos]
    have : 1 / (q : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hprod : ∏ q ∈ Pset, (1 - 1 / (q : ℝ))⁻¹ =
      Real.exp (∑ q ∈ Pset, Real.log ((1 - 1 / (q : ℝ))⁻¹)) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun q hq => (Real.exp_log (hpos q hq)).symm
  rw [hprod]
  have hNpos : (0 : ℝ) < N := by positivity
  calc
    Real.exp (∑ q ∈ Pset, Real.log ((1 - 1 / (q : ℝ))⁻¹))
      ≤ Real.exp (3 + (1 / 3 : ℝ) * Real.log N) :=
        Real.exp_le_exp.mpr (sum_log_inv_one_sub_prime_le N hN)
    _ = Real.exp 3 * Real.exp (Real.log N * ((1 : ℝ) / 3)) := by
        rw [Real.exp_add, mul_comm ((1 : ℝ) / 3)]
    _ = Real.exp 3 * (N : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_def_of_pos hNpos]

private lemma prod_inv_one_sub_prime_sq_le (N : ℕ) (hN : 2 ≤ N) :
    ∏ q ∈ (Finset.range N).filter Nat.Prime, ((1 - 1 / (q : ℝ))⁻¹) ^ 2 ≤
      Real.exp 6 * (N : ℝ) ^ ((2 : ℝ) / 3) := by
  rw [Finset.prod_pow]
  have hnonneg : 0 ≤ ∏ q ∈ (Finset.range N).filter Nat.Prime, (1 - 1 / (q : ℝ))⁻¹ := by
    refine Finset.prod_nonneg fun q hq => ?_
    have hpr : q.Prime := (Finset.mem_filter.mp hq).2
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hpr.two_le
    rw [inv_nonneg]
    have : 1 / (q : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  calc
    (∏ q ∈ (Finset.range N).filter Nat.Prime, (1 - 1 / (q : ℝ))⁻¹) ^ 2
      ≤ (Real.exp 3 * (N : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 :=
        pow_le_pow_left₀ hnonneg (prod_inv_one_sub_prime_le N hN) 2
    _ = Real.exp 3 ^ 2 * ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by ring
    _ = Real.exp 6 * (N : ℝ) ^ ((2 : ℝ) / 3) := by
        have h1 : Real.exp 3 ^ 2 = Real.exp 6 := by
          rw [sq, ← Real.exp_add]; norm_num
        have h2 : ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 = (N : ℝ) ^ ((2 : ℝ) / 3) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ N)]
          norm_num
        rw [h1, h2]

/-! ### Part 3: Finite smooth sum upper bounds -/

private lemma geom_sum_le_inv {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (K : ℕ) :
    ∑ e ∈ Finset.range K, x ^ e ≤ (1 - x)⁻¹ := by
  have h1mx : 0 < 1 - x := by linarith
  have hid : (1 - x) * ∑ e ∈ Finset.range K, x ^ e = 1 - x ^ K := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hle : (1 - x) * ∑ e ∈ Finset.range K, x ^ e ≤ 1 := by
    rw [hid]
    have : 0 ≤ x ^ K := pow_nonneg hx0 K
    linarith
  rwa [inv_eq_one_div, le_div_iff₀' h1mx]

private lemma weighted_geom_sum_le_inv_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (K : ℕ) :
    ∑ e ∈ Finset.range K, ((e + 1 : ℕ) : ℝ) * x ^ e ≤ ((1 - x)⁻¹) ^ 2 := by
  have h1mx : 0 < 1 - x := by linarith
  have hid : (1 - x) ^ 2 * ∑ e ∈ Finset.range K, ((e + 1 : ℕ) : ℝ) * x ^ e =
      1 - ((K + 1 : ℕ) : ℝ) * x ^ K + (K : ℝ) * x ^ (K + 1) := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  have hle : (1 - x) ^ 2 * ∑ e ∈ Finset.range K, ((e + 1 : ℕ) : ℝ) * x ^ e ≤ 1 := by
    rw [hid]
    have hK : (0 : ℝ) ≤ (K : ℝ) * x ^ K * (1 - x) := by positivity
    have hxK : 0 ≤ x ^ K := pow_nonneg hx0 K
    have : 1 - ((K + 1 : ℕ) : ℝ) * x ^ K + (K : ℝ) * x ^ (K + 1) =
        1 - x ^ K - (K : ℝ) * x ^ K * (1 - x) := by push_cast; ring
    linarith
  rw [inv_pow, inv_eq_one_div, le_div_iff₀' (pow_pos h1mx 2)]
  exact hle

private lemma smooth_sum_le_prod_aux (Pset : Finset ℕ) (hP : ∀ p ∈ Pset, p.Prime)
    (K : ℕ) (f : ℕ → ℕ → ℝ) (hf0 : ∀ q e, 0 ≤ f q e) (hf1 : ∀ q, f q 0 = 1) :
    ∀ S : Finset ℕ,
      (∀ r ∈ S, 0 < r ∧ r.primeFactors ⊆ Pset ∧ ∀ q, r.factorization q < K + 1) →
      ∑ r ∈ S, ∏ q ∈ r.primeFactors, f q (r.factorization q) ≤
        ∏ q ∈ Pset, ∑ e ∈ Finset.range (K + 1), f q e := by
  induction Pset using Finset.induction_on with
  | empty =>
    intro S hS
    have hsub1 : S ⊆ ({1} : Finset ℕ) := by
      intro r hr
      simp only [Finset.mem_singleton]
      have hemp : r.primeFactors = ∅ := Finset.subset_empty.mp (hS r hr).2.1
      have hfac0 : r.factorization = 0 := by
        ext q
        have hq : q ∉ r.primeFactors := by rw [hemp]; simp
        rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hq
        simpa using hq
      have hprod := Nat.prod_factorization_pow_eq_self (hS r hr).1.ne'
      rw [hfac0, Finsupp.prod_zero_index] at hprod
      exact hprod.symm
    calc
      ∑ r ∈ S, ∏ q ∈ r.primeFactors, f q (r.factorization q)
        = ∑ r ∈ S, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun r hr => ?_
          rw [Finset.subset_empty.mp (hS r hr).2.1, Finset.prod_empty]
      _ ≤ ∑ _r ∈ ({1} : Finset ℕ), (1 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun _ _ _ => by norm_num)
      _ = ∏ q ∈ (∅ : Finset ℕ), ∑ e ∈ Finset.range (K + 1), f q e := by simp
  | @insert p Pset hp_not ih =>
    intro S hS
    have hp : p.Prime := hP p (Finset.mem_insert_self p Pset)
    have hP' : ∀ q ∈ Pset, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hgrp : ∑ r ∈ S, ∏ q ∈ r.primeFactors, f q (r.factorization q) =
        ∑ e ∈ S.image (fun r => r.factorization p),
          ∑ r ∈ S.filter (fun r => r.factorization p = e),
            ∏ q ∈ r.primeFactors, f q (r.factorization q) := by
      rw [Finset.sum_fiberwise_of_maps_to (fun r hr => Finset.mem_image_of_mem _ hr)]
    rw [hgrp, Finset.prod_insert hp_not]
    have hebound : ∀ e ∈ S.image (fun r => r.factorization p),
        ∑ r ∈ S.filter (fun r => r.factorization p = e),
            ∏ q ∈ r.primeFactors, f q (r.factorization q) ≤
          f p e * ∏ q ∈ Pset, ∑ j ∈ Finset.range (K + 1), f q j := by
      intro e _he
      let Se := S.filter (fun r => r.factorization p = e)
      have hinj : Set.InjOn (fun r => ordCompl[p] r) Se := by
        intro x hx y hy hxy
        dsimp only at hxy
        have hxf : x.factorization p = e := (Finset.mem_filter.mp hx).2
        have hyf : y.factorization p = e := (Finset.mem_filter.mp hy).2
        have hmx : p ^ e * ordCompl[p] x = x := by
          rw [← hxf]; exact Nat.ordProj_mul_ordCompl_eq_self x p
        have hmy : p ^ e * ordCompl[p] y = y := by
          rw [← hyf]; exact Nat.ordProj_mul_ordCompl_eq_self y p
        rw [← hmx, ← hmy, hxy]
      have hpf_erase : ∀ r ∈ Se, (ordCompl[p] r).primeFactors = r.primeFactors.erase p := by
        intro r _hr
        ext q
        rw [← Nat.support_factorization, Nat.factorization_ordCompl r p,
          Finsupp.support_erase, Finset.mem_erase, Finset.mem_erase, Nat.support_factorization]
      have hterm : ∀ r ∈ Se,
          ∏ q ∈ r.primeFactors, f q (r.factorization q) =
            f p e * ∏ q ∈ (ordCompl[p] r).primeFactors, f q ((ordCompl[p] r).factorization q) := by
        intro r hr
        have hrf : r.factorization p = e := (Finset.mem_filter.mp hr).2
        have hpf := hpf_erase r hr
        have hcongr : ∏ q ∈ (ordCompl[p] r).primeFactors, f q ((ordCompl[p] r).factorization q) =
            ∏ q ∈ r.primeFactors.erase p, f q (r.factorization q) := by
          rw [hpf]
          refine Finset.prod_congr rfl fun q hq => ?_
          have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
          rw [Nat.factorization_ordCompl r p, Finsupp.erase_ne hqp]
        rw [hcongr]
        by_cases hmem : p ∈ r.primeFactors
        · rw [← hrf, Finset.mul_prod_erase r.primeFactors (fun q => f q (r.factorization q)) hmem]
        · have he0 : e = 0 := by
            rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hmem
            omega
          rw [he0, hf1, one_mul, Finset.erase_eq_of_notMem hmem]
      have hSe' : ∀ r' ∈ Se.image (fun r => ordCompl[p] r),
          0 < r' ∧ r'.primeFactors ⊆ Pset ∧ ∀ q, r'.factorization q < K + 1 := by
        intro r' hr'
        rcases Finset.mem_image.mp hr' with ⟨r, hr, rfl⟩
        have hrS : r ∈ S := (Finset.mem_filter.mp hr).1
        refine ⟨Nat.ordCompl_pos p (hS r hrS).1.ne', ?_, ?_⟩
        · rw [hpf_erase r hr]
          intro q hq
          have hqne : q ≠ p := (Finset.mem_erase.mp hq).1
          have hqmem : q ∈ insert p Pset := (hS r hrS).2.1 (Finset.mem_erase.mp hq).2
          exact (Finset.mem_insert.mp hqmem).resolve_left hqne
        · intro q
          rw [Nat.factorization_ordCompl r p]
          by_cases hqp : q = p
          · subst hqp; simp
          · rw [Finsupp.erase_ne hqp]; exact (hS r hrS).2.2 q
      calc
        ∑ r ∈ Se, ∏ q ∈ r.primeFactors, f q (r.factorization q)
          = ∑ r ∈ Se, f p e * ∏ q ∈ (ordCompl[p] r).primeFactors,
              f q ((ordCompl[p] r).factorization q) := Finset.sum_congr rfl hterm
        _ = f p e * ∑ r ∈ Se, ∏ q ∈ (ordCompl[p] r).primeFactors,
              f q ((ordCompl[p] r).factorization q) := by rw [Finset.mul_sum]
        _ = f p e * ∑ r' ∈ Se.image (fun r => ordCompl[p] r),
              ∏ q ∈ r'.primeFactors, f q (r'.factorization q) := by rw [Finset.sum_image hinj]
        _ ≤ f p e * ∏ q ∈ Pset, ∑ j ∈ Finset.range (K + 1), f q j := by
            gcongr
            · exact hf0 p e
            · exact ih hP' _ hSe'
    have hsubK : S.image (fun r => r.factorization p) ⊆ Finset.range (K + 1) := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨r, hr, rfl⟩
      exact Finset.mem_range.mpr ((hS r hr).2.2 p)
    calc
      ∑ e ∈ S.image (fun r => r.factorization p),
          ∑ r ∈ S.filter (fun r => r.factorization p = e),
            ∏ q ∈ r.primeFactors, f q (r.factorization q)
        ≤ ∑ e ∈ S.image (fun r => r.factorization p),
            f p e * ∏ q ∈ Pset, ∑ j ∈ Finset.range (K + 1), f q j :=
          Finset.sum_le_sum hebound
      _ = (∑ e ∈ S.image (fun r => r.factorization p), f p e) *
            ∏ q ∈ Pset, ∑ j ∈ Finset.range (K + 1), f q j := by rw [Finset.sum_mul]
      _ ≤ (∑ e ∈ Finset.range (K + 1), f p e) *
            ∏ q ∈ Pset, ∑ j ∈ Finset.range (K + 1), f q j := by
          gcongr
          · exact Finset.prod_nonneg fun q _ => Finset.sum_nonneg fun j _ => hf0 q j
          · exact fun e _ _ => hf0 p e

private lemma smooth_sum_le_prod (N : ℕ) (S : Finset ℕ)
    (hS : ∀ r ∈ S, 0 < r ∧ ∀ q ∈ r.primeFactors, q < N)
    (f : ℕ → ℕ → ℝ) (hf0 : ∀ q e, 0 ≤ f q e) (hf1 : ∀ q, f q 0 = 1) :
    ∑ r ∈ S, ∏ q ∈ r.primeFactors, f q (r.factorization q) ≤
      ∏ q ∈ (Finset.range N).filter Nat.Prime,
        ∑ e ∈ Finset.range (S.sup id + 1), f q e := by
  refine smooth_sum_le_prod_aux ((Finset.range N).filter Nat.Prime)
    (fun p hp => (Finset.mem_filter.mp hp).2) (S.sup id) f hf0 hf1 S ?_
  intro r hr
  refine ⟨(hS r hr).1, ?_, ?_⟩
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨(hS r hr).2 q hq, Nat.prime_of_mem_primeFactors hq⟩
  · intro q
    have hrle : r ≤ S.sup id := Finset.le_sup (f := id) hr
    have hqle : r.factorization q ≤ r := by
      by_cases hq : q ∈ r.primeFactors
      · have hpr : q.Prime := Nat.prime_of_mem_primeFactors hq
        have hdvd : q ^ r.factorization q ∣ r := Nat.ordProj_dvd r q
        have hle1 : q ^ r.factorization q ≤ r := Nat.le_of_dvd (hS r hr).1 hdvd
        have hle2 : r.factorization q < 2 ^ r.factorization q := Nat.lt_two_pow_self
        have hle3 : 2 ^ r.factorization q ≤ q ^ r.factorization q :=
          Nat.pow_le_pow_left hpr.two_le _
        omega
      · rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hq
        omega
    omega

private lemma smooth_sum_inv_le (N : ℕ) (hN : 2 ≤ N) (S : Finset ℕ)
    (hS : ∀ r ∈ S, 0 < r ∧ ∀ q ∈ r.primeFactors, q < N) :
    ∑ r ∈ S, (1 : ℝ) / r ≤ Real.exp 3 * (N : ℝ) ^ ((1 : ℝ) / 3) := by
  have h1 : ∀ r ∈ S, (1 : ℝ) / r =
      ∏ q ∈ r.primeFactors, ((1 : ℝ) / q) ^ r.factorization q := by
    intro r hr
    have hr0 : r ≠ 0 := (hS r hr).1.ne'
    have hprod : (∏ q ∈ r.primeFactors, ((q : ℝ) ^ r.factorization q)) = (r : ℝ) := by
      have := Nat.prod_factorization_pow_eq_self hr0
      rw [Finsupp.prod, Nat.support_factorization] at this
      exact_mod_cast this
    rw [← hprod, one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [one_div, inv_pow]
  calc
    ∑ r ∈ S, (1 : ℝ) / r
      = ∑ r ∈ S, ∏ q ∈ r.primeFactors, ((1 : ℝ) / q) ^ r.factorization q :=
        Finset.sum_congr rfl h1
    _ ≤ ∏ q ∈ (Finset.range N).filter Nat.Prime,
          ∑ e ∈ Finset.range (S.sup id + 1), ((1 : ℝ) / q) ^ e :=
        smooth_sum_le_prod N S hS (fun q e => ((1 : ℝ) / q) ^ e)
          (fun _ _ => by positivity) (fun _ => by simp)
    _ ≤ ∏ q ∈ (Finset.range N).filter Nat.Prime, (1 - 1 / (q : ℝ))⁻¹ := by
        refine Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
          fun q hq => ?_
        have hpr : q.Prime := (Finset.mem_filter.mp hq).2
        have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hpr.two_le
        exact geom_sum_le_inv (by positivity) (by rw [div_lt_one (by linarith)]; linarith) _
    _ ≤ Real.exp 3 * (N : ℝ) ^ ((1 : ℝ) / 3) := prod_inv_one_sub_prime_le N hN

private lemma smooth_sum_divisors_div_le (N : ℕ) (hN : 2 ≤ N) (S : Finset ℕ)
    (hS : ∀ r ∈ S, 0 < r ∧ ∀ q ∈ r.primeFactors, q < N) :
    ∑ r ∈ S, (r.divisors.card : ℝ) / r ≤ Real.exp 6 * (N : ℝ) ^ ((2 : ℝ) / 3) := by
  have h1 : ∀ r ∈ S, (r.divisors.card : ℝ) / r =
      ∏ q ∈ r.primeFactors, ((r.factorization q + 1 : ℕ) : ℝ) * ((1 : ℝ) / q) ^ r.factorization q := by
    intro r hr
    have hr0 : r ≠ 0 := (hS r hr).1.ne'
    rw [Finset.prod_mul_distrib]
    have hdiv : (∏ q ∈ r.primeFactors, ((r.factorization q + 1 : ℕ) : ℝ)) = (r.divisors.card : ℝ) := by
      have := Nat.card_divisors hr0
      exact_mod_cast this.symm
    have hinv : (∏ q ∈ r.primeFactors, ((1 : ℝ) / q) ^ r.factorization q) = (1 : ℝ) / r := by
      have hprod : (∏ q ∈ r.primeFactors, ((q : ℝ) ^ r.factorization q)) = (r : ℝ) := by
        have := Nat.prod_factorization_pow_eq_self hr0
        rw [Finsupp.prod, Nat.support_factorization] at this
        exact_mod_cast this
      rw [← hprod, one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun q _ => ?_
      rw [one_div, inv_pow]
    rw [hdiv, hinv, mul_one_div]
  calc
    ∑ r ∈ S, (r.divisors.card : ℝ) / r
      = ∑ r ∈ S, ∏ q ∈ r.primeFactors,
          ((r.factorization q + 1 : ℕ) : ℝ) * ((1 : ℝ) / q) ^ r.factorization q :=
        Finset.sum_congr rfl h1
    _ ≤ ∏ q ∈ (Finset.range N).filter Nat.Prime,
          ∑ e ∈ Finset.range (S.sup id + 1), ((e + 1 : ℕ) : ℝ) * ((1 : ℝ) / q) ^ e :=
        smooth_sum_le_prod N S hS (fun q e => ((e + 1 : ℕ) : ℝ) * ((1 : ℝ) / q) ^ e)
          (fun _ _ => by positivity) (fun _ => by simp)
    _ ≤ ∏ q ∈ (Finset.range N).filter Nat.Prime, ((1 - 1 / (q : ℝ))⁻¹) ^ 2 := by
        refine Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
          fun q hq => ?_
        have hpr : q.Prime := (Finset.mem_filter.mp hq).2
        have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hpr.two_le
        exact weighted_geom_sum_le_inv_sq (by positivity)
          (by rw [div_lt_one (by linarith)]; linarith) _
    _ ≤ Real.exp 6 * (N : ℝ) ^ ((2 : ℝ) / 3) := prod_inv_one_sub_prime_sq_le N hN

/-! ### Part 4: Bounding partial sums over `F₁`, `F₂`, `F₃` -/

private lemma sum_pow_ge_two_le {P : ℕ} (hP : 2 ≤ P) (Aset : Finset ℕ)
    (hA : ∀ a ∈ Aset, 2 ≤ a) :
    ∑ a ∈ Aset, (1 : ℝ) / (P : ℝ) ^ a ≤ 2 / (P : ℝ) ^ 2 := by
  let K := Aset.sup id + 1
  have hsub : Aset ⊆ Finset.Ico 2 (K + 2) := by
    intro a ha
    simp only [Finset.mem_Ico]
    exact ⟨hA a ha, by have hle : a ≤ Aset.sup id := Finset.le_sup (f := id) ha; omega⟩
  have hPpos : (0 : ℝ) < P := by positivity
  have hP2 : (2 : ℝ) ≤ P := by exact_mod_cast hP
  have hx1 : (1 : ℝ) / P < 1 := by rw [div_lt_one hPpos]; linarith
  have hinv_le : (1 - (1 : ℝ) / P)⁻¹ ≤ 2 := by
    have h1mx : (1 : ℝ) / 2 ≤ 1 - (1 : ℝ) / P := by
      have : (1 : ℝ) / P ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hP2
      linarith
    calc
      (1 - (1 : ℝ) / P)⁻¹ ≤ ((1 : ℝ) / 2)⁻¹ :=
        inv_anti₀ (by norm_num) h1mx
      _ = 2 := by norm_num
  calc
    ∑ a ∈ Aset, (1 : ℝ) / (P : ℝ) ^ a
      ≤ ∑ a ∈ Finset.Ico 2 (K + 2), (1 : ℝ) / (P : ℝ) ^ a :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ e ∈ Finset.range K, (1 : ℝ) / (P : ℝ) ^ (e + 2) := by
        rw [Finset.sum_Ico_eq_sum_range]
        have hK : K + 2 - 2 = K := by omega
        rw [hK]
        refine Finset.sum_congr rfl fun e _ => by ring_nf
    _ = (1 / (P : ℝ) ^ 2) * ∑ e ∈ Finset.range K, ((1 : ℝ) / P) ^ e := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => by
          rw [pow_add, one_div_pow]
          ring
    _ ≤ (1 / (P : ℝ) ^ 2) * (1 - (1 : ℝ) / P)⁻¹ := by
        gcongr
        exact geom_sum_le_inv (by positivity) hx1 K
    _ ≤ (1 / (P : ℝ) ^ 2) * 2 := by gcongr
    _ = 2 / (P : ℝ) ^ 2 := by ring

private lemma sum_F1_le (F₁ : Finset ℕ)
    (hF₁ : ∀ n ∈ F₁, 2 ≤ n ∧ 2 ≤ n.factorization (maxPrime n)) :
    ∑ n ∈ F₁, (1 : ℝ) / n ≤
      (2 * Real.exp 3) * ∑' P : ℕ, ((P : ℝ) ^ ((5 : ℝ) / 3))⁻¹ := by
  have hgrp : ∑ n ∈ F₁, (1 : ℝ) / n =
      ∑ P ∈ F₁.image maxPrime, ∑ n ∈ F₁.filter (fun n => maxPrime n = P), (1 : ℝ) / n := by
    rw [Finset.sum_fiberwise_of_maps_to (fun n hn => Finset.mem_image_of_mem maxPrime hn)]
  rw [hgrp]
  have hPbound : ∀ P ∈ F₁.image maxPrime,
      ∑ n ∈ F₁.filter (fun n => maxPrime n = P), (1 : ℝ) / n ≤
        (2 * Real.exp 3) * ((P : ℝ) ^ ((5 : ℝ) / 3))⁻¹ := by
    intro P hP
    rcases Finset.mem_image.mp hP with ⟨n₀, hn₀, rfl⟩
    set P := maxPrime n₀
    have hPprime : P.Prime := maxPrime_prime (hF₁ n₀ hn₀).1
    have hP2 : 2 ≤ P := hPprime.two_le
    let G := F₁.filter (fun n => maxPrime n = P)
    have hgrp2 : ∑ n ∈ G, (1 : ℝ) / n =
        ∑ a ∈ G.image (fun n => n.factorization P),
          ∑ n ∈ G.filter (fun n => n.factorization P = a), (1 : ℝ) / n := by
      rw [Finset.sum_fiberwise_of_maps_to (fun n hn => Finset.mem_image_of_mem _ hn)]
    rw [hgrp2]
    have habound : ∀ a ∈ G.image (fun n => n.factorization P),
        ∑ n ∈ G.filter (fun n => n.factorization P = a), (1 : ℝ) / n ≤
          ((1 : ℝ) / (P : ℝ) ^ a) * (Real.exp 3 * (P : ℝ) ^ ((1 : ℝ) / 3)) := by
      intro a ha
      let Ga := G.filter (fun n => n.factorization P = a)
      have hinj : Set.InjOn (fun n => ordCompl[P] n) Ga := by
        intro x hx y hy hxy
        dsimp only at hxy
        have hxf : x.factorization P = a := (Finset.mem_filter.mp hx).2
        have hyf : y.factorization P = a := (Finset.mem_filter.mp hy).2
        have hmx : P ^ a * ordCompl[P] x = x := by
          rw [← hxf]; exact Nat.ordProj_mul_ordCompl_eq_self x P
        have hmy : P ^ a * ordCompl[P] y = y := by
          rw [← hyf]; exact Nat.ordProj_mul_ordCompl_eq_self y P
        rw [← hmx, ← hmy, hxy]
      have hterm : ∀ n ∈ Ga, (1 : ℝ) / n =
          ((1 : ℝ) / (P : ℝ) ^ a) * ((1 : ℝ) / ((ordCompl[P] n : ℕ) : ℝ)) := by
        intro n hn
        have hnf : n.factorization P = a := (Finset.mem_filter.mp hn).2
        have hmul : P ^ a * ordCompl[P] n = n := by
          rw [← hnf]; exact Nat.ordProj_mul_ordCompl_eq_self n P
        have hmulR : (n : ℝ) = (P : ℝ) ^ a * ((ordCompl[P] n : ℕ) : ℝ) := by
          exact_mod_cast hmul.symm
        conv_lhs => rw [hmulR]
        rw [one_div_mul_one_div]
      calc
        ∑ n ∈ Ga, (1 : ℝ) / n
          = ∑ n ∈ Ga, ((1 : ℝ) / (P : ℝ) ^ a) * ((1 : ℝ) / ((ordCompl[P] n : ℕ) : ℝ)) :=
            Finset.sum_congr rfl hterm
        _ = ((1 : ℝ) / (P : ℝ) ^ a) * ∑ n ∈ Ga, (1 : ℝ) / ((ordCompl[P] n : ℕ) : ℝ) := by
            rw [Finset.mul_sum]
        _ = ((1 : ℝ) / (P : ℝ) ^ a) * ∑ m ∈ Ga.image (fun n => ordCompl[P] n), (1 : ℝ) / (m : ℝ) := by
            rw [Finset.sum_image hinj]
        _ ≤ ((1 : ℝ) / (P : ℝ) ^ a) * (Real.exp 3 * (P : ℝ) ^ ((1 : ℝ) / 3)) := by
            gcongr
            refine smooth_sum_inv_le P hP2 _ fun m hm => ?_
            rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
            have hnG : n ∈ G := (Finset.mem_filter.mp hn).1
            have hnF : n ∈ F₁ := (Finset.mem_filter.mp hnG).1
            have hmax : maxPrime n = P := (Finset.mem_filter.mp hnG).2
            rw [← hmax]
            exact ⟨ordCompl_maxPrime_pos (hF₁ n hnF).1,
              fun q hq => ordCompl_maxPrime_smooth (hF₁ n hnF).1 hq⟩
    calc
      ∑ a ∈ G.image (fun n => n.factorization P),
          ∑ n ∈ G.filter (fun n => n.factorization P = a), (1 : ℝ) / n
        ≤ ∑ a ∈ G.image (fun n => n.factorization P),
            ((1 : ℝ) / (P : ℝ) ^ a) * (Real.exp 3 * (P : ℝ) ^ ((1 : ℝ) / 3)) :=
          Finset.sum_le_sum habound
      _ = (∑ a ∈ G.image (fun n => n.factorization P), (1 : ℝ) / (P : ℝ) ^ a) *
            (Real.exp 3 * (P : ℝ) ^ ((1 : ℝ) / 3)) := by
          rw [Finset.sum_mul]
      _ ≤ (2 / (P : ℝ) ^ 2) * (Real.exp 3 * (P : ℝ) ^ ((1 : ℝ) / 3)) := by
          gcongr
          refine sum_pow_ge_two_le hP2 _ fun a ha => ?_
          rcases Finset.mem_image.mp ha with ⟨n, hn, rfl⟩
          have hnF : n ∈ F₁ := (Finset.mem_filter.mp hn).1
          have hmax : maxPrime n = P := (Finset.mem_filter.mp hn).2
          rw [← hmax]
          exact (hF₁ n hnF).2
      _ = (2 * Real.exp 3) * ((P : ℝ) ^ ((5 : ℝ) / 3))⁻¹ := by
          have hPpos : (0 : ℝ) < P := by positivity
          have hexp : (P : ℝ) ^ ((1 : ℝ) / 3) / (P : ℝ) ^ 2 = ((P : ℝ) ^ ((5 : ℝ) / 3))⁻¹ := by
            rw [← Real.rpow_natCast (P : ℝ) 2, ← Real.rpow_sub hPpos, ← Real.rpow_neg hPpos.le]
            norm_num
          calc
            (2 / (P : ℝ) ^ 2) * (Real.exp 3 * (P : ℝ) ^ ((1 : ℝ) / 3))
              = (2 * Real.exp 3) * ((P : ℝ) ^ ((1 : ℝ) / 3) / (P : ℝ) ^ 2) := by ring
            _ = (2 * Real.exp 3) * ((P : ℝ) ^ ((5 : ℝ) / 3))⁻¹ := by rw [hexp]
  calc
    ∑ P ∈ F₁.image maxPrime, ∑ n ∈ F₁.filter (fun n => maxPrime n = P), (1 : ℝ) / n
      ≤ ∑ P ∈ F₁.image maxPrime, (2 * Real.exp 3) * ((P : ℝ) ^ ((5 : ℝ) / 3))⁻¹ :=
        Finset.sum_le_sum hPbound
    _ = (2 * Real.exp 3) * ∑ P ∈ F₁.image maxPrime, ((P : ℝ) ^ ((5 : ℝ) / 3))⁻¹ := by
        rw [Finset.mul_sum]
    _ ≤ (2 * Real.exp 3) * ∑' P : ℕ, ((P : ℝ) ^ ((5 : ℝ) / 3))⁻¹ := by
        gcongr
        exact (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 5 / 3)).sum_le_tsum
          _ (fun _ _ => by positivity)

private lemma log_factor_le {Q : ℕ} (hQ : 2 ≤ Q) :
    Real.log (Q : ℝ) / Real.log 2 + 1 ≤ 13 * (Q : ℝ) ^ ((1 : ℝ) / 6) := by
  have hQpos : (0 : ℝ) < Q := by positivity
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast (by omega : 1 ≤ Q)
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at h
    linarith
  have hlogQ_nonneg : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg hQ1
  have hdiv : Real.log (Q : ℝ) / Real.log 2 ≤ 2 * Real.log (Q : ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hlogQ_le : Real.log (Q : ℝ) ≤ 6 * (Q : ℝ) ^ ((1 : ℝ) / 6) := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hQpos ((1 : ℝ) / 6))
    rw [Real.log_rpow hQpos] at h
    linarith
  have hone : (1 : ℝ) ≤ (Q : ℝ) ^ ((1 : ℝ) / 6) := Real.one_le_rpow hQ1 (by norm_num)
  linarith

private lemma sum_weighted_pow_ge_one_le {Q : ℕ} (hQ : 2 ≤ Q) (Bset : Finset ℕ)
    (hB : ∀ b ∈ Bset, 1 ≤ b) :
    ∑ b ∈ Bset, ((b + 1 : ℕ) : ℝ) / (Q : ℝ) ^ b ≤ 8 / (Q : ℝ) := by
  let K := Bset.sup id + 1
  have hsub : Bset ⊆ Finset.Ico 1 (K + 1) := by
    intro b hb
    simp only [Finset.mem_Ico]
    exact ⟨hB b hb, by have hle : b ≤ Bset.sup id := Finset.le_sup (f := id) hb; omega⟩
  have hQpos : (0 : ℝ) < Q := by positivity
  have hQ2 : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hx1 : (1 : ℝ) / Q < 1 := by rw [div_lt_one hQpos]; linarith
  have hinv_le : (1 - (1 : ℝ) / Q)⁻¹ ≤ 2 := by
    have h1mx : (1 : ℝ) / 2 ≤ 1 - (1 : ℝ) / Q := by
      have : (1 : ℝ) / Q ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hQ2
      linarith
    calc
      (1 - (1 : ℝ) / Q)⁻¹ ≤ ((1 : ℝ) / 2)⁻¹ := inv_anti₀ (by norm_num) h1mx
      _ = 2 := by norm_num
  calc
    ∑ b ∈ Bset, ((b + 1 : ℕ) : ℝ) / (Q : ℝ) ^ b
      ≤ ∑ b ∈ Finset.Ico 1 (K + 1), ((b + 1 : ℕ) : ℝ) / (Q : ℝ) ^ b :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ e ∈ Finset.range K, ((e + 2 : ℕ) : ℝ) / (Q : ℝ) ^ (e + 1) := by
        rw [Finset.sum_Ico_eq_sum_range]
        have hK : K + 1 - 1 = K := by omega
        rw [hK]
        refine Finset.sum_congr rfl fun e _ => by
          have : 1 + e + 1 = e + 2 := by omega
          have h2 : 1 + e = e + 1 := by omega
          rw [this, h2]
    _ ≤ ∑ e ∈ Finset.range K, (2 / (Q : ℝ)) * (((e + 1 : ℕ) : ℝ) * ((1 : ℝ) / Q) ^ e) := by
        refine Finset.sum_le_sum fun e _ => ?_
        have he2 : ((e + 2 : ℕ) : ℝ) ≤ 2 * ((e + 1 : ℕ) : ℝ) := by
          push_cast; linarith
        rw [pow_succ, one_div_pow]
        calc
          ((e + 2 : ℕ) : ℝ) / ((Q : ℝ) ^ e * (Q : ℝ))
            ≤ (2 * ((e + 1 : ℕ) : ℝ)) / ((Q : ℝ) ^ e * (Q : ℝ)) := by gcongr
          _ = (2 / (Q : ℝ)) * (((e + 1 : ℕ) : ℝ) * (1 / (Q : ℝ) ^ e)) := by ring
    _ = (2 / (Q : ℝ)) * ∑ e ∈ Finset.range K, ((e + 1 : ℕ) : ℝ) * ((1 : ℝ) / Q) ^ e := by
        rw [Finset.mul_sum]
    _ ≤ (2 / (Q : ℝ)) * ((1 - (1 : ℝ) / Q)⁻¹) ^ 2 := by
        gcongr
        exact weighted_geom_sum_le_inv_sq (by positivity) hx1 K
    _ ≤ (2 / (Q : ℝ)) * 2 ^ 2 := by
        gcongr
    _ = 8 / (Q : ℝ) := by ring

private lemma sum_Mset_le (Mset : Finset ℕ) (hM : ∀ m ∈ Mset, 2 ≤ m) :
    ∑ m ∈ Mset, (Real.log (maxPrime m) / Real.log 2 + 1) * (m.divisors.card : ℝ) /
        ((m : ℝ) * (maxPrime m : ℝ)) ≤
      (104 * Real.exp 6) * ∑' Q : ℕ, ((Q : ℝ) ^ ((7 : ℝ) / 6))⁻¹ := by
  have hgrp : ∑ m ∈ Mset, (Real.log (maxPrime m) / Real.log 2 + 1) * (m.divisors.card : ℝ) /
        ((m : ℝ) * (maxPrime m : ℝ)) =
      ∑ Q ∈ Mset.image maxPrime,
        ∑ m ∈ Mset.filter (fun m => maxPrime m = Q),
          (Real.log (maxPrime m) / Real.log 2 + 1) * (m.divisors.card : ℝ) /
            ((m : ℝ) * (maxPrime m : ℝ)) := by
    rw [Finset.sum_fiberwise_of_maps_to (fun m hm => Finset.mem_image_of_mem maxPrime hm)]
  rw [hgrp]
  have hQbound : ∀ Q ∈ Mset.image maxPrime,
      ∑ m ∈ Mset.filter (fun m => maxPrime m = Q),
          (Real.log (maxPrime m) / Real.log 2 + 1) * (m.divisors.card : ℝ) /
            ((m : ℝ) * (maxPrime m : ℝ)) ≤
        (104 * Real.exp 6) * ((Q : ℝ) ^ ((7 : ℝ) / 6))⁻¹ := by
    intro Q hQ
    rcases Finset.mem_image.mp hQ with ⟨m₀, hm₀, rfl⟩
    set Q := maxPrime m₀
    have hQprime : Q.Prime := maxPrime_prime (hM m₀ hm₀)
    have hQ2 : 2 ≤ Q := hQprime.two_le
    let G := Mset.filter (fun m => maxPrime m = Q)
    have hfactor : ∑ m ∈ G, (Real.log (maxPrime m) / Real.log 2 + 1) * (m.divisors.card : ℝ) /
          ((m : ℝ) * (maxPrime m : ℝ)) =
        ((Real.log (Q : ℝ) / Real.log 2 + 1) / (Q : ℝ)) *
          ∑ m ∈ G, (m.divisors.card : ℝ) / m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmax : maxPrime m = Q := (Finset.mem_filter.mp hm).2
      rw [hmax]
      ring
    rw [hfactor]
    have hGsum : ∑ m ∈ G, (m.divisors.card : ℝ) / m ≤
        (8 / (Q : ℝ)) * (Real.exp 6 * (Q : ℝ) ^ ((2 : ℝ) / 3)) := by
      have hgrp2 : ∑ m ∈ G, (m.divisors.card : ℝ) / m =
          ∑ b ∈ G.image (fun m => m.factorization Q),
            ∑ m ∈ G.filter (fun m => m.factorization Q = b), (m.divisors.card : ℝ) / m := by
        rw [Finset.sum_fiberwise_of_maps_to (fun m hm => Finset.mem_image_of_mem _ hm)]
      rw [hgrp2]
      have hbbound : ∀ b ∈ G.image (fun m => m.factorization Q),
          ∑ m ∈ G.filter (fun m => m.factorization Q = b), (m.divisors.card : ℝ) / m ≤
            (((b + 1 : ℕ) : ℝ) / (Q : ℝ) ^ b) * (Real.exp 6 * (Q : ℝ) ^ ((2 : ℝ) / 3)) := by
        intro b hb
        let Gb := G.filter (fun m => m.factorization Q = b)
        have hinj : Set.InjOn (fun m => ordCompl[Q] m) Gb := by
          intro x hx y hy hxy
          dsimp only at hxy
          have hxf : x.factorization Q = b := (Finset.mem_filter.mp hx).2
          have hyf : y.factorization Q = b := (Finset.mem_filter.mp hy).2
          have hmx : Q ^ b * ordCompl[Q] x = x := by
            rw [← hxf]; exact Nat.ordProj_mul_ordCompl_eq_self x Q
          have hmy : Q ^ b * ordCompl[Q] y = y := by
            rw [← hyf]; exact Nat.ordProj_mul_ordCompl_eq_self y Q
          rw [← hmx, ← hmy, hxy]
        have hterm : ∀ m ∈ Gb, (m.divisors.card : ℝ) / m =
            (((b + 1 : ℕ) : ℝ) / (Q : ℝ) ^ b) *
              (((ordCompl[Q] m).divisors.card : ℝ) / ((ordCompl[Q] m : ℕ) : ℝ)) := by
          intro m hm
          have hmG : m ∈ G := (Finset.mem_filter.mp hm).1
          have hmM : m ∈ Mset := (Finset.mem_filter.mp hmG).1
          have hmf : m.factorization Q = b := (Finset.mem_filter.mp hm).2
          have hm0 : m ≠ 0 := by have := hM m hmM; omega
          have hmul : Q ^ b * ordCompl[Q] m = m := by
            rw [← hmf]; exact Nat.ordProj_mul_ordCompl_eq_self m Q
          have hcop : Nat.Coprime (Q ^ b) (ordCompl[Q] m) :=
            (Nat.coprime_ordCompl hQprime hm0).pow_left b
          have hdiv : m.divisors.card = (b + 1) * (ordCompl[Q] m).divisors.card := by
            conv_lhs => rw [← hmul]
            rw [hcop.card_divisors_mul, card_divisors_pow_prime hQprime b]
          have hmulR : (m : ℝ) = (Q : ℝ) ^ b * ((ordCompl[Q] m : ℕ) : ℝ) := by
            exact_mod_cast hmul.symm
          have hdivR : (m.divisors.card : ℝ) =
              ((b + 1 : ℕ) : ℝ) * ((ordCompl[Q] m).divisors.card : ℝ) := by
            exact_mod_cast hdiv
          conv_lhs => rw [hmulR, hdivR]
          ring
        calc
          ∑ m ∈ Gb, (m.divisors.card : ℝ) / m
            = ∑ m ∈ Gb, (((b + 1 : ℕ) : ℝ) / (Q : ℝ) ^ b) *
                (((ordCompl[Q] m).divisors.card : ℝ) / ((ordCompl[Q] m : ℕ) : ℝ)) :=
              Finset.sum_congr rfl hterm
          _ = (((b + 1 : ℕ) : ℝ) / (Q : ℝ) ^ b) *
                ∑ m ∈ Gb, ((ordCompl[Q] m).divisors.card : ℝ) / ((ordCompl[Q] m : ℕ) : ℝ) := by
              rw [Finset.mul_sum]
          _ = (((b + 1 : ℕ) : ℝ) / (Q : ℝ) ^ b) *
                ∑ r ∈ Gb.image (fun m => ordCompl[Q] m), (r.divisors.card : ℝ) / (r : ℝ) := by
              rw [Finset.sum_image hinj]
          _ ≤ (((b + 1 : ℕ) : ℝ) / (Q : ℝ) ^ b) * (Real.exp 6 * (Q : ℝ) ^ ((2 : ℝ) / 3)) := by
              gcongr
              refine smooth_sum_divisors_div_le Q hQ2 _ fun r hr => ?_
              rcases Finset.mem_image.mp hr with ⟨m, hm, rfl⟩
              have hmG : m ∈ G := (Finset.mem_filter.mp hm).1
              have hmM : m ∈ Mset := (Finset.mem_filter.mp hmG).1
              have hmax : maxPrime m = Q := (Finset.mem_filter.mp hmG).2
              rw [← hmax]
              exact ⟨ordCompl_maxPrime_pos (hM m hmM),
                fun q hq => ordCompl_maxPrime_smooth (hM m hmM) hq⟩
      calc
        ∑ b ∈ G.image (fun m => m.factorization Q),
            ∑ m ∈ G.filter (fun m => m.factorization Q = b), (m.divisors.card : ℝ) / m
          ≤ ∑ b ∈ G.image (fun m => m.factorization Q),
              (((b + 1 : ℕ) : ℝ) / (Q : ℝ) ^ b) * (Real.exp 6 * (Q : ℝ) ^ ((2 : ℝ) / 3)) :=
            Finset.sum_le_sum hbbound
        _ = (∑ b ∈ G.image (fun m => m.factorization Q), ((b + 1 : ℕ) : ℝ) / (Q : ℝ) ^ b) *
              (Real.exp 6 * (Q : ℝ) ^ ((2 : ℝ) / 3)) := by
            rw [Finset.sum_mul]
        _ ≤ (8 / (Q : ℝ)) * (Real.exp 6 * (Q : ℝ) ^ ((2 : ℝ) / 3)) := by
            gcongr
            refine sum_weighted_pow_ge_one_le hQ2 _ fun b hb => ?_
            rcases Finset.mem_image.mp hb with ⟨m, hm, rfl⟩
            have hmM : m ∈ Mset := (Finset.mem_filter.mp hm).1
            have hmax : maxPrime m = Q := (Finset.mem_filter.mp hm).2
            rw [← hmax]
            exact one_le_factorization_maxPrime (hM m hmM)
    have hQpos : (0 : ℝ) < Q := by positivity
    have hlog_nonneg : 0 ≤ Real.log (Q : ℝ) / Real.log 2 + 1 := by
      have h1 : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Q))
      have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      positivity
    calc
      ((Real.log (Q : ℝ) / Real.log 2 + 1) / (Q : ℝ)) * ∑ m ∈ G, (m.divisors.card : ℝ) / m
        ≤ ((13 * (Q : ℝ) ^ ((1 : ℝ) / 6)) / (Q : ℝ)) *
            ((8 / (Q : ℝ)) * (Real.exp 6 * (Q : ℝ) ^ ((2 : ℝ) / 3))) := by
          refine mul_le_mul ?_ hGsum (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          exact div_le_div_of_nonneg_right (log_factor_le hQ2) hQpos.le
      _ = (104 * Real.exp 6) * ((Q : ℝ) ^ ((7 : ℝ) / 6))⁻¹ := by
          have hexp : ((Q : ℝ) ^ ((1 : ℝ) / 6) * (Q : ℝ) ^ ((2 : ℝ) / 3)) / ((Q : ℝ) * (Q : ℝ)) =
              ((Q : ℝ) ^ ((7 : ℝ) / 6))⁻¹ := by
            rw [← Real.rpow_add hQpos, ← sq, ← Real.rpow_natCast (Q : ℝ) 2,
              ← Real.rpow_sub hQpos, ← Real.rpow_neg hQpos.le]
            norm_num
          calc
            ((13 * (Q : ℝ) ^ ((1 : ℝ) / 6)) / (Q : ℝ)) *
                ((8 / (Q : ℝ)) * (Real.exp 6 * (Q : ℝ) ^ ((2 : ℝ) / 3)))
              = (104 * Real.exp 6) *
                  (((Q : ℝ) ^ ((1 : ℝ) / 6) * (Q : ℝ) ^ ((2 : ℝ) / 3)) / ((Q : ℝ) * (Q : ℝ))) := by
                ring
            _ = (104 * Real.exp 6) * ((Q : ℝ) ^ ((7 : ℝ) / 6))⁻¹ := by rw [hexp]
  calc
    ∑ Q ∈ Mset.image maxPrime,
        ∑ m ∈ Mset.filter (fun m => maxPrime m = Q),
          (Real.log (maxPrime m) / Real.log 2 + 1) * (m.divisors.card : ℝ) /
            ((m : ℝ) * (maxPrime m : ℝ))
      ≤ ∑ Q ∈ Mset.image maxPrime, (104 * Real.exp 6) * ((Q : ℝ) ^ ((7 : ℝ) / 6))⁻¹ :=
        Finset.sum_le_sum hQbound
    _ = (104 * Real.exp 6) * ∑ Q ∈ Mset.image maxPrime, ((Q : ℝ) ^ ((7 : ℝ) / 6))⁻¹ := by
        rw [Finset.mul_sum]
    _ ≤ (104 * Real.exp 6) * ∑' Q : ℕ, ((Q : ℝ) ^ ((7 : ℝ) / 6))⁻¹ := by
        gcongr
        exact (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 7 / 6)).sum_le_tsum
          _ (fun _ _ => by positivity)

private noncomputable def rest (n : ℕ) : ℕ := ordCompl[maxPrime n] n

private lemma rest_props_of_fac_one {n : ℕ} (hn : n ∈ E)
    (hfac : n.factorization (maxPrime n) = 1) :
    maxPrime n * rest n = n ∧ 2 ≤ rest n ∧ maxPrime (rest n) < maxPrime n := by
  have hn2 : 2 ≤ n := two_le_of_mem_E hn
  have hmul : maxPrime n * rest n = n := by
    unfold rest
    conv_lhs => arg 1; rw [← pow_one (maxPrime n), ← hfac]
    exact Nat.ordProj_mul_ordCompl_eq_self n (maxPrime n)
  have hrpos : 0 < rest n := ordCompl_maxPrime_pos hn2
  have hr2 : 2 ≤ rest n := by
    by_contra h
    have hr1 : rest n = 1 := by omega
    rw [hr1, mul_one] at hmul
    have hpr : n.Prime := hmul ▸ maxPrime_prime hn2
    have hAn : A n = n := A_prime hpr
    exact (hn.2.2.ne hAn)
  have hlt : maxPrime (rest n) < maxPrime n :=
    ordCompl_maxPrime_smooth hn2 (maxPrime_mem_primeFactors hr2)
  exact ⟨hmul, hr2, hlt⟩

private lemma card_primeFactors_A_le {m : ℕ} (hm : 2 ≤ m) :
    ((A m).primeFactors.card : ℝ) ≤
      (Real.log (maxPrime m : ℝ) / Real.log 2) * (m.divisors.card : ℝ) := by
  have hnat : 2 ^ (A m).primeFactors.card ≤ (maxPrime m) ^ m.divisors.card := by
    calc
      2 ^ (A m).primeFactors.card ≤ A m := two_pow_card_primeFactors_le (A_pos hm)
      _ ≤ m := A_le_self m
      _ ≤ (maxPrime m) ^ m.divisors.card := self_le_maxPrime_pow_card_divisors hm
  have hreal : ((2 : ℝ) ^ (A m).primeFactors.card) ≤ ((maxPrime m : ℝ) ^ m.divisors.card) := by
    exact_mod_cast hnat
  have hlog := Real.log_le_log (by positivity) hreal
  rw [Real.log_pow, Real.log_pow] at hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
  linarith

private lemma sum_F2_le (F₂ : Finset ℕ)
    (hF₂ : ∀ n ∈ F₂, n ∈ E ∧ n.factorization (maxPrime n) = 1 ∧ maxPrime n ∣ A n) :
    ∑ n ∈ F₂, (1 : ℝ) / n ≤
      (104 * Real.exp 6) * ∑' Q : ℕ, ((Q : ℝ) ^ ((7 : ℝ) / 6))⁻¹ := by
  have hgrp : ∑ n ∈ F₂, (1 : ℝ) / n =
      ∑ m ∈ F₂.image rest, ∑ n ∈ F₂.filter (fun n => rest n = m), (1 : ℝ) / n := by
    rw [Finset.sum_fiberwise_of_maps_to (fun n hn => Finset.mem_image_of_mem rest hn)]
  rw [hgrp]
  have hM : ∀ m ∈ F₂.image rest, 2 ≤ m := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
    exact (rest_props_of_fac_one (hF₂ n hn).1 (hF₂ n hn).2.1).2.1
  have hmbound : ∀ m ∈ F₂.image rest,
      ∑ n ∈ F₂.filter (fun n => rest n = m), (1 : ℝ) / n ≤
        (Real.log (maxPrime m) / Real.log 2 + 1) * (m.divisors.card : ℝ) /
          ((m : ℝ) * (maxPrime m : ℝ)) := by
    intro m hm
    have hm2 : 2 ≤ m := hM m hm
    let G := F₂.filter (fun n => rest n = m)
    have hinj : Set.InjOn maxPrime G := by
      intro x hx y hy hxy
      have hxF : x ∈ F₂ := (Finset.mem_filter.mp hx).1
      have hyF : y ∈ F₂ := (Finset.mem_filter.mp hy).1
      have hxr : rest x = m := (Finset.mem_filter.mp hx).2
      have hyr : rest y = m := (Finset.mem_filter.mp hy).2
      have hmx := (rest_props_of_fac_one (hF₂ x hxF).1 (hF₂ x hxF).2.1).1
      have hmy := (rest_props_of_fac_one (hF₂ y hyF).1 (hF₂ y hyF).2.1).1
      rw [← hmx, ← hmy, hxr, hyr, hxy]
    have hsub : G.image maxPrime ⊆ (A m).primeFactors := by
      intro P hP
      rcases Finset.mem_image.mp hP with ⟨n, hn, rfl⟩
      have hnF : n ∈ F₂ := (Finset.mem_filter.mp hn).1
      have hnr : rest n = m := (Finset.mem_filter.mp hn).2
      have hprops := rest_props_of_fac_one (hF₂ n hnF).1 (hF₂ n hnF).2.1
      have hn2 : 2 ≤ n := two_le_of_mem_E (hF₂ n hnF).1
      have hPprime : (maxPrime n).Prime := maxPrime_prime hn2
      have hAn : A n = maxPrime n + A m := by
        have hmul : maxPrime n * m = n := hnr ▸ hprops.1
        conv_lhs => rw [← hmul]
        rw [A_mul hPprime.ne_zero (by omega), A_prime hPprime]
      have hdvd : maxPrime n ∣ A m := by
        have h1 : maxPrime n ∣ maxPrime n + A m := hAn ▸ (hF₂ n hnF).2.2
        exact (Nat.dvd_add_right dvd_rfl).mp h1
      exact Nat.mem_primeFactors.mpr ⟨hPprime, hdvd, (A_pos hm2).ne'⟩
    have hcard : G.card ≤ (A m).primeFactors.card := by
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card hsub
    have hQpos : (0 : ℝ) < maxPrime m := by exact_mod_cast (maxPrime_prime hm2).pos
    have hmpos : (0 : ℝ) < m := by positivity
    calc
      ∑ n ∈ G, (1 : ℝ) / n
        ≤ ∑ _n ∈ G, (1 : ℝ) / ((m : ℝ) * (maxPrime m : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnF : n ∈ F₂ := (Finset.mem_filter.mp hn).1
          have hnr : rest n = m := (Finset.mem_filter.mp hn).2
          have hprops := rest_props_of_fac_one (hF₂ n hnF).1 (hF₂ n hnF).2.1
          have hle : m * maxPrime m ≤ n := by
            calc m * maxPrime m = maxPrime (rest n) * m := by rw [hnr, mul_comm]
              _ ≤ maxPrime n * m := Nat.mul_le_mul_right m hprops.2.2.le
              _ = n := by rw [← hnr, hprops.1]
          have hleR : (m : ℝ) * (maxPrime m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
          exact one_div_le_one_div_of_le (by positivity) hleR
      _ = (G.card : ℝ) / ((m : ℝ) * (maxPrime m : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ ((A m).primeFactors.card : ℝ) / ((m : ℝ) * (maxPrime m : ℝ)) := by
          gcongr
      _ ≤ ((Real.log (maxPrime m : ℝ) / Real.log 2) * (m.divisors.card : ℝ)) /
            ((m : ℝ) * (maxPrime m : ℝ)) := by
          gcongr
          exact card_primeFactors_A_le hm2
      _ ≤ (Real.log (maxPrime m) / Real.log 2 + 1) * (m.divisors.card : ℝ) /
            ((m : ℝ) * (maxPrime m : ℝ)) := by
          gcongr
          linarith
  exact (Finset.sum_le_sum hmbound).trans (sum_Mset_le _ hM)

private lemma sum_F3_le (F₃ : Finset ℕ)
    (hF₃ : ∀ n ∈ F₃, n ∈ E ∧ n.factorization (maxPrime n) = 1 ∧ ¬ (maxPrime n ∣ A n)) :
    ∑ n ∈ F₃, (1 : ℝ) / n ≤
      (104 * Real.exp 6) * ∑' Q : ℕ, ((Q : ℝ) ^ ((7 : ℝ) / 6))⁻¹ := by
  have hgrp : ∑ n ∈ F₃, (1 : ℝ) / n =
      ∑ m ∈ F₃.image rest, ∑ n ∈ F₃.filter (fun n => rest n = m), (1 : ℝ) / n := by
    rw [Finset.sum_fiberwise_of_maps_to (fun n hn => Finset.mem_image_of_mem rest hn)]
  rw [hgrp]
  have hM : ∀ m ∈ F₃.image rest, 2 ≤ m := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
    exact (rest_props_of_fac_one (hF₃ n hn).1 (hF₃ n hn).2.1).2.1
  have hmbound : ∀ m ∈ F₃.image rest,
      ∑ n ∈ F₃.filter (fun n => rest n = m), (1 : ℝ) / n ≤
        (Real.log (maxPrime m) / Real.log 2 + 1) * (m.divisors.card : ℝ) /
          ((m : ℝ) * (maxPrime m : ℝ)) := by
    intro m hm
    have hm2 : 2 ≤ m := hM m hm
    let G := F₃.filter (fun n => rest n = m)
    have hinj : Set.InjOn A G := by
      intro x hx y hy hxy
      have hxF : x ∈ F₃ := (Finset.mem_filter.mp hx).1
      have hyF : y ∈ F₃ := (Finset.mem_filter.mp hy).1
      have hxr : rest x = m := (Finset.mem_filter.mp hx).2
      have hyr : rest y = m := (Finset.mem_filter.mp hy).2
      have hpx := rest_props_of_fac_one (hF₃ x hxF).1 (hF₃ x hxF).2.1
      have hpy := rest_props_of_fac_one (hF₃ y hyF).1 (hF₃ y hyF).2.1
      have hPx : (maxPrime x).Prime := maxPrime_prime (two_le_of_mem_E (hF₃ x hxF).1)
      have hPy : (maxPrime y).Prime := maxPrime_prime (two_le_of_mem_E (hF₃ y hyF).1)
      have hAx : A x = maxPrime x + A m := by
        have hmul : maxPrime x * m = x := hxr ▸ hpx.1
        conv_lhs => rw [← hmul]
        rw [A_mul hPx.ne_zero (by omega), A_prime hPx]
      have hAy : A y = maxPrime y + A m := by
        have hmul : maxPrime y * m = y := hyr ▸ hpy.1
        conv_lhs => rw [← hmul]
        rw [A_mul hPy.ne_zero (by omega), A_prime hPy]
      have hPeq : maxPrime x = maxPrime y := by omega
      rw [← hpx.1, ← hpy.1, hxr, hyr, hPeq]
    have hsub : G.image A ⊆ m.divisors := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨n, hn, rfl⟩
      have hnF : n ∈ F₃ := (Finset.mem_filter.mp hn).1
      have hnr : rest n = m := (Finset.mem_filter.mp hn).2
      have hprops := rest_props_of_fac_one (hF₃ n hnF).1 (hF₃ n hnF).2.1
      have hPprime : (maxPrime n).Prime := maxPrime_prime (two_le_of_mem_E (hF₃ n hnF).1)
      have hcop : Nat.Coprime (A n) (maxPrime n) :=
        (hPprime.coprime_iff_not_dvd.mpr (hF₃ n hnF).2.2).symm
      have hdvd : A n ∣ maxPrime n * m := by
        rw [← hnr, hprops.1]
        exact (hF₃ n hnF).1.2.1
      exact Nat.mem_divisors.mpr ⟨hcop.dvd_of_dvd_mul_left hdvd, by omega⟩
    have hcard : G.card ≤ m.divisors.card := by
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card hsub
    have hQpos : (0 : ℝ) < maxPrime m := by exact_mod_cast (maxPrime_prime hm2).pos
    have hmpos : (0 : ℝ) < m := by positivity
    have hlog_nonneg : 0 ≤ Real.log (maxPrime m : ℝ) / Real.log 2 := by
      have h1 : 0 ≤ Real.log (maxPrime m : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (maxPrime_prime hm2).one_lt.le)
      have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      positivity
    calc
      ∑ n ∈ G, (1 : ℝ) / n
        ≤ ∑ _n ∈ G, (1 : ℝ) / ((m : ℝ) * (maxPrime m : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnF : n ∈ F₃ := (Finset.mem_filter.mp hn).1
          have hnr : rest n = m := (Finset.mem_filter.mp hn).2
          have hprops := rest_props_of_fac_one (hF₃ n hnF).1 (hF₃ n hnF).2.1
          have hle : m * maxPrime m ≤ n := by
            calc m * maxPrime m = maxPrime (rest n) * m := by rw [hnr, mul_comm]
              _ ≤ maxPrime n * m := Nat.mul_le_mul_right m hprops.2.2.le
              _ = n := by rw [← hnr, hprops.1]
          have hleR : (m : ℝ) * (maxPrime m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
          exact one_div_le_one_div_of_le (by positivity) hleR
      _ = (G.card : ℝ) / ((m : ℝ) * (maxPrime m : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ (m.divisors.card : ℝ) / ((m : ℝ) * (maxPrime m : ℝ)) := by gcongr
      _ = 1 * (m.divisors.card : ℝ) / ((m : ℝ) * (maxPrime m : ℝ)) := by ring
      _ ≤ (Real.log (maxPrime m) / Real.log 2 + 1) * (m.divisors.card : ℝ) /
            ((m : ℝ) * (maxPrime m : ℝ)) := by
          gcongr
          linarith
  exact (Finset.sum_le_sum hmbound).trans (sum_Mset_le _ hM)

end OMA.P_mo_416579

open OMA.P_mo_416579 OMA.S_mo_416579 in
theorem OMA.solution : type_of% @OMA.S_mo_416579.main := by
  classical
  refine summable_of_sum_le
    (c := (2 * Real.exp 3) * ∑' P : ℕ, ((P : ℝ) ^ ((5 : ℝ) / 3))⁻¹ +
          2 * ((104 * Real.exp 6) * ∑' Q : ℕ, ((Q : ℝ) ^ ((7 : ℝ) / 6))⁻¹))
    (fun n => Set.indicator_nonneg (fun m _ => by positivity) n) ?_
  intro u
  let F := u.filter (· ∈ E)
  have hFu : ∑ n ∈ u, E.indicator (fun m : ℕ => (1 : ℝ) / m) n = ∑ n ∈ F, (1 : ℝ) / n := by
    rw [← Finset.sum_filter_add_sum_filter_not u (· ∈ E)]
    have h0 : ∑ n ∈ u.filter (· ∉ E), E.indicator (fun m : ℕ => (1 : ℝ) / m) n = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      simp [(Finset.mem_filter.mp hn).2]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp [(Finset.mem_filter.mp hn).2]
  rw [hFu]
  let F₁ := F.filter (fun n => 2 ≤ n.factorization (maxPrime n))
  let F₂₃ := F.filter (fun n => ¬ (2 ≤ n.factorization (maxPrime n)))
  let F₂ := F₂₃.filter (fun n => maxPrime n ∣ A n)
  let F₃ := F₂₃.filter (fun n => ¬ (maxPrime n ∣ A n))
  have hpart : ∑ n ∈ F, (1 : ℝ) / n =
      ∑ n ∈ F₁, (1 : ℝ) / n + ∑ n ∈ F₂, (1 : ℝ) / n + ∑ n ∈ F₃, (1 : ℝ) / n := by
    rw [← Finset.sum_filter_add_sum_filter_not F (fun n => 2 ≤ n.factorization (maxPrime n)),
      ← Finset.sum_filter_add_sum_filter_not F₂₃ (fun n => maxPrime n ∣ A n)]
    ring
  rw [hpart]
  have h1 := sum_F1_le F₁ fun n hn => by
    have hnE : n ∈ E := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2
    exact ⟨two_le_of_mem_E hnE, (Finset.mem_filter.mp hn).2⟩
  have h2 := sum_F2_le F₂ fun n hn => by
    have hn23 : n ∈ F₂₃ := (Finset.mem_filter.mp hn).1
    have hnF : n ∈ F := (Finset.mem_filter.mp hn23).1
    have hnE : n ∈ E := (Finset.mem_filter.mp hnF).2
    have hnot2 : ¬ (2 ≤ n.factorization (maxPrime n)) := (Finset.mem_filter.mp hn23).2
    have hge1 : 1 ≤ n.factorization (maxPrime n) := one_le_factorization_maxPrime (two_le_of_mem_E hnE)
    exact ⟨hnE, by omega, (Finset.mem_filter.mp hn).2⟩
  have h3 := sum_F3_le F₃ fun n hn => by
    have hn23 : n ∈ F₂₃ := (Finset.mem_filter.mp hn).1
    have hnF : n ∈ F := (Finset.mem_filter.mp hn23).1
    have hnE : n ∈ E := (Finset.mem_filter.mp hnF).2
    have hnot2 : ¬ (2 ≤ n.factorization (maxPrime n)) := (Finset.mem_filter.mp hn23).2
    have hge1 : 1 ≤ n.factorization (maxPrime n) := one_le_factorization_maxPrime (two_le_of_mem_E hnE)
    exact ⟨hnE, by omega, (Finset.mem_filter.mp hn).2⟩
  linarith
