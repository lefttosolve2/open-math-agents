import OMAStatements.S_oeis_a000705

-- Reduction oeis-a000705.R2
-- Credit: @zainhash

/-!
The two remaining hypotheses concern exact coincidences of local divisor-score thresholds.
H1 tests a three-logarithm identity among explicit multiplicatively independent rationals.
For fixed neighbor multiplicities the integer bounds leave finitely many pairs of bases.
H2 asks for a single differing binary digit when two independent rows of prime valuations
certify that the four input rationals are multiplicatively independent. Both directions
of the reduction hold for the weak maximizer convention in the problem.

Unconditionally, the proportion of nonprime consecutive ratios up to an integer cutoff
tends to zero. Every prime occurs in consecutive ratios infinitely often. At fixed prime p,
every sufficiently late window of any prescribed length has at most p missing valuations.
At fixed positive valuation, the missing primes satisfy an explicit power-saving bound.
At the canonical cutoff ε = 1/12 there are exactly 633 transitions in the initial segment,
and all 633 have prime ratio. Any failure anywhere gives a consecutive quotient q/p of two
distinct primes.
-/


namespace OMA.R_oeis_a000705_R2

/-! ## Maximizers and transitions -/



-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-281938.R1.H1.lean



namespace A705
open OMA.S_oeis_a000705


theorem score_pos {x : ℕ} (hx : 0 < x) (ε : ℝ) : 0 < ((x.divisors.card : ℝ) / (x : ℝ)^ε) :=
  div_pos (by exact_mod_cast Finset.card_pos.mpr (Nat.nonempty_divisors.mpr hx.ne'))
    (Real.rpow_pos_of_pos (by exact_mod_cast hx) ε)

-- Local divisor-count decomposition, as in the accepted proof by DPS0340.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a000705.R1.H1.lean
theorem card_step {p x : ℕ} (hp : p.Prime) (hx : 0 < x) :
    (p*x).divisors.card * (x.factorization p + 1) =
    x.divisors.card * (x.factorization p + 2) := by
  let a := x.factorization p
  let u := x / p^a
  have hu : p^a * u = x := Nat.mul_div_cancel' (Nat.ordProj_dvd x p)
  have hc : p.Coprime u := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hx.ne')
  have hu' : p^(a+1) * u = p*x := by rw [pow_succ', mul_assoc, hu]
  have hd : x.divisors.card = (a+1)*u.divisors.card := by
    conv_lhs => rw [← hu, (hc.pow_left a).card_divisors_mul, Nat.divisors_prime_pow hp,
      Finset.card_map, Finset.card_range]
  have hd' : (p*x).divisors.card = (a+2)*u.divisors.card := by
    conv_lhs => rw [← hu', (hc.pow_left (a+1)).card_divisors_mul, Nat.divisors_prime_pow hp,
      Finset.card_map, Finset.card_range]
  change (p*x).divisors.card * (a+1) = x.divisors.card * (a+2)
  rw [hd,hd']; ring

theorem score_step {p x : ℕ} (hp : p.Prime) (hx : 0 < x) (ε : ℝ) :
    (((p*x).divisors.card : ℝ) / (((p*x) : ℕ) : ℝ)^ε) / ((x.divisors.card : ℝ) / (x : ℝ)^ε) =
    (((x.factorization p : ℝ) + 2) / ((x.factorization p : ℝ) + 1)) / (p : ℝ)^ε := by
  have h := card_step hp hx
  have hc : ((p*x).divisors.card : ℝ) * ((x.factorization p : ℝ) + 1) =
    (x.divisors.card : ℝ) * ((x.factorization p : ℝ) + 2) := by exact_mod_cast h
  have hd : (0 : ℝ) < x.divisors.card := by
    exact_mod_cast Finset.card_pos.mpr (Nat.nonempty_divisors.mpr hx.ne')
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  simp only [Nat.cast_mul, Real.mul_rpow hp'.le hx'.le]
  field_simp [hd.ne', (Real.rpow_pos_of_pos hp' ε).ne', (Real.rpow_pos_of_pos hx' ε).ne']
  nlinarith

theorem exchange {m u p : ℕ} (hm : 0 < m) (hu : 0 < u) (hp : p.Prime)
    (hv : m.factorization p ≤ u.factorization p) {ε : ℝ}
    (hmε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((m.divisors.card : ℝ) / (m : ℝ)^ε))) (hnε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ (((p*u).divisors.card : ℝ) / (((p*u) : ℕ) : ℝ)^ε))) :
    (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ (((p*m).divisors.card : ℝ) / (((p*m) : ℕ) : ℝ)^ε)) ∧ (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((u.divisors.card : ℝ) / (u : ℝ)^ε)) := by
  have hrat : ((u.factorization p : ℝ)+2)/((u.factorization p : ℝ)+1) ≤
      ((m.factorization p : ℝ)+2)/((m.factorization p : ℝ)+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hv' : (m.factorization p : ℝ) ≤ (u.factorization p : ℝ) := by exact_mod_cast hv
    linarith
  have hc : (((p*u).divisors.card : ℝ) / (((p*u) : ℕ) : ℝ)^ε) / ((u.divisors.card : ℝ) / (u : ℝ)^ε) ≤ (((p*m).divisors.card : ℝ) / (((p*m) : ℕ) : ℝ)^ε) / ((m.divisors.card : ℝ) / (m : ℝ)^ε) := by
    rw [score_step hp hu, score_step hp hm]
    exact div_le_div_of_nonneg_right hrat (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hlo : 1 ≤ (((p*u).divisors.card : ℝ) / (((p*u) : ℕ) : ℝ)^ε) / ((u.divisors.card : ℝ) / (u : ℝ)^ε) := (one_le_div (score_pos hu ε)).mpr (hnε _ hu)
  have hhi : (((p*m).divisors.card : ℝ) / (((p*m) : ℕ) : ℝ)^ε) / ((m.divisors.card : ℝ) / (m : ℝ)^ε) ≤ 1 :=
    (div_le_one (score_pos hm ε)).mpr (hmε _ (Nat.mul_pos hp.pos hm))
  exact ⟨fun k hk => (hmε k hk).trans ((one_le_div (score_pos hm ε)).mp (hlo.trans hc)),
    fun k hk => (hnε k hk).trans ((div_le_one (score_pos hu ε)).mp (hc.trans hhi))⟩

theorem adjacent_of_dvd {m n : ℕ} (hm : 0 < m) (hmn : m < n) (hdvd : m ∣ n)
    {ε : ℝ} (he : 0 < ε) (hmε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((m.divisors.card : ℝ) / (m : ℝ)^ε))) (hnε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((n.divisors.card : ℝ) / (n : ℝ)^ε)))
    (hgap : ∀ k, m < k → k < n → ¬ IsSHC k) : ∃ p : ℕ, p.Prime ∧ n = p*m := by
  obtain ⟨d, hd⟩ := hdvd
  have hd1 : d ≠ 1 := by rintro rfl; simp_all
  obtain ⟨p, hp, c, hc⟩ := Nat.exists_prime_and_dvd hd1
  have hn : n = p*(m*c) := by rw [hd,hc]; ring
  have hmc : 0 < m*c := by
    by_contra h
    have hz : m*c = 0 := Nat.eq_zero_of_not_pos h
    simp [hz] at hn
    omega
  have hv : m.factorization p ≤ (m*c).factorization p :=
    (Nat.factorization_le_iff_dvd hm.ne' hmc.ne').mpr (dvd_mul_right m c) p
  have hbest := (exchange hm hmc hp hv hmε (hn ▸ hnε)).1
  have hpm : m < p*m := lt_mul_of_one_lt_left hm hp.one_lt
  have hle : p*m ≤ n := Nat.le_of_dvd (by omega) ⟨c, by rw [hn]; ring⟩
  refine ⟨p, hp, le_antisymm ?_ hle⟩
  by_contra! h
  exact hgap _ hpm h ⟨by omega, ε, he, hbest⟩

theorem chain_of_adjacent {P : ℕ → Prop}
    (h : ∀ m n : ℕ, P m → P n → m < n → (∀ k, m < k → k < n → ¬ P k) → m ∣ n)
    {m n : ℕ} (hm : P m) (hn : P n) (hmn : m ≤ n) : m ∣ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases heq : m = n
    · simpa [heq]
    have hlt : m < n := by omega
    classical
    let s := (Finset.Ico m n).filter P
    have hm' : m ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl,hlt⟩,hm⟩
    let t := s.max' ⟨m,hm'⟩
    have ht : t ∈ s := s.max'_mem _
    obtain ⟨hti, htP⟩ := Finset.mem_filter.mp ht
    obtain ⟨hmt, htn⟩ := Finset.mem_Ico.mp hti
    apply (ih t htn htP hmt).trans
    apply h t n htP hn htn
    intro k htk hkn hk
    have hk' : k ∈ s := Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨hmt.trans htk.le,hkn⟩,hk⟩
    exact htk.not_ge (s.le_max' k hk')

theorem divisibility_of_solution (h : type_of% @OMA.S_oeis_a000705.main)
    {m n : ℕ} (hm : IsSHC m) (hn : IsSHC n) (hmn : m ≤ n) : m ∣ n := by
  apply chain_of_adjacent (P := IsSHC) _ hm hn hmn
  intro x y hx hy hxy hgap
  obtain ⟨p, _, h⟩ := h x y hx hy hxy hgap
  exact ⟨p, by rw [h, Nat.mul_comm]⟩


open Finset
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-281938.R1.H1.lean (Julian Ibarz; via LTS Wiki)
/-- Local prime factor score f_p(j) = (j + 1) / p^(j * ε) is maximized at e = ⌊1/(p^ε - 1)⌋,
    and strictly smaller for all j > e. -/
lemma local_score_max {p : ℕ} (hp : p.Prime) {ε : ℝ} (hε : 0 < ε) :
    let e := Nat.floor (1 / ((p : ℝ) ^ ε - 1))
    (∀ j : ℕ, ((j : ℝ) + 1) / (p : ℝ) ^ ((j : ℝ) * ε) ≤
      ((e : ℝ) + 1) / (p : ℝ) ^ ((e : ℝ) * ε)) ∧
    (∀ j : ℕ, e < j → ((j : ℝ) + 1) / (p : ℝ) ^ ((j : ℝ) * ε) <
      ((e : ℝ) + 1) / (p : ℝ) ^ ((e : ℝ) * ε)) := by
  intro e
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hpε_gt1 : (1 : ℝ) < (p : ℝ) ^ ε := Real.one_lt_rpow hp1 hε
  have hpε_pos : (0 : ℝ) < (p : ℝ) ^ ε := by linarith
  have hpε_sub : 0 < (p : ℝ) ^ ε - 1 := sub_pos.mpr hpε_gt1
  have hstep_le : ∀ j : ℕ, j < e →
      ((j : ℝ) + 1) / (p : ℝ) ^ ((j : ℝ) * ε) ≤
        (((j + 1 : ℕ) : ℝ) + 1) / (p : ℝ) ^ (((j + 1 : ℕ) : ℝ) * ε) := by
    intro j hj
    have hpow_pos : (0 : ℝ) < (p : ℝ) ^ ((j : ℝ) * ε) := Real.rpow_pos_of_pos hp_pos _
    have hpow_succ : (p : ℝ) ^ (((j + 1 : ℕ) : ℝ) * ε) = (p : ℝ) ^ ((j : ℝ) * ε) * (p : ℝ) ^ ε := by
      push_cast
      rw [add_mul, one_mul, Real.rpow_add hp_pos]
    rw [hpow_succ, div_le_div_iff₀ hpow_pos (mul_pos hpow_pos hpε_pos)]
    have hje : ((j + 1 : ℕ) : ℝ) ≤ 1 / ((p : ℝ) ^ ε - 1) := by
      have h1 : (j + 1 : ℕ) ≤ e := hj
      have h2 : (e : ℝ) ≤ 1 / ((p : ℝ) ^ ε - 1) := Nat.floor_le (by positivity)
      exact le_trans (by exact_mod_cast h1) h2
    rw [le_div_iff₀ hpε_sub] at hje
    push_cast at hje ⊢
    nlinarith
  have hstep_gt : ∀ j : ℕ, e ≤ j →
      (((j + 1 : ℕ) : ℝ) + 1) / (p : ℝ) ^ (((j + 1 : ℕ) : ℝ) * ε) <
        ((j : ℝ) + 1) / (p : ℝ) ^ ((j : ℝ) * ε) := by
    intro j hj
    have hpow_pos : (0 : ℝ) < (p : ℝ) ^ ((j : ℝ) * ε) := Real.rpow_pos_of_pos hp_pos _
    have hpow_succ : (p : ℝ) ^ (((j + 1 : ℕ) : ℝ) * ε) = (p : ℝ) ^ ((j : ℝ) * ε) * (p : ℝ) ^ ε := by
      push_cast
      rw [add_mul, one_mul, Real.rpow_add hp_pos]
    rw [hpow_succ, div_lt_div_iff₀ (mul_pos hpow_pos hpε_pos) hpow_pos]
    have hje : 1 / ((p : ℝ) ^ ε - 1) < ((j + 1 : ℕ) : ℝ) := by
      have h1 : 1 / ((p : ℝ) ^ ε - 1) < (e : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (e : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      push_cast
      linarith
    rw [div_lt_iff₀ hpε_sub] at hje
    push_cast at hje ⊢
    nlinarith
  have hgt_all : ∀ j : ℕ, e < j →
      ((j : ℝ) + 1) / (p : ℝ) ^ ((j : ℝ) * ε) <
        ((e : ℝ) + 1) / (p : ℝ) ^ ((e : ℝ) * ε) := by
    intro j hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hj
    induction d with
    | zero => exact hstep_gt e le_rfl
    | succ d ih =>
      have h1 := hstep_gt (e + d + 1) (by omega)
      have h2 := ih (by omega)
      have heq : e + (d + 1) + 1 = (e + d + 1) + 1 := by omega
      rw [heq]
      exact lt_trans h1 h2
  have hle_all : ∀ j : ℕ, j ≤ e →
      ((j : ℝ) + 1) / (p : ℝ) ^ ((j : ℝ) * ε) ≤
        ((e : ℝ) + 1) / (p : ℝ) ^ ((e : ℝ) * ε) := by
    intro j hj
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
    induction d generalizing j with
    | zero => simp at hd; rw [hd]
    | succ d ih =>
      have hjlt : j < e := by omega
      exact le_trans (hstep_le j hjlt) (ih (j + 1) (by omega) (by omega))
  refine ⟨fun j => ?_, hgt_all⟩
  by_cases h : j ≤ e
  · exact hle_all j h
  · exact le_of_lt (hgt_all j (by omega))

/-- Multiplicative expansion of d(k) / k^ε over any finite set of primes containing k.primeFactors. -/
lemma div_rpow_eq_prod {k : ℕ} (hk : k ≠ 0) {S : Finset ℕ}
    (hS : k.primeFactors ⊆ S) (ε : ℝ) :
    (k.divisors.card : ℝ) / (k : ℝ) ^ ε =
      ∏ p ∈ S, ((k.factorization p : ℝ) + 1) / (p : ℝ) ^ ((k.factorization p : ℝ) * ε) := by
  have hk_prod : k = ∏ p ∈ S, p ^ k.factorization p := by
    have h1 : ∏ p ∈ k.primeFactors, p ^ k.factorization p = k := by
      have h := Nat.prod_factorization_pow_eq_self hk
      rwa [Finsupp.prod, Nat.support_factorization] at h
    conv_lhs => rw [← h1]
    exact Finset.prod_subset hS (fun p _ hp => by
      have : k.factorization p = 0 := by
        by_contra hne
        exact hp (Nat.support_factorization k ▸ Finsupp.mem_support_iff.mpr hne)
      simp [this])
  have hd_prod : k.divisors.card = ∏ p ∈ S, (k.factorization p + 1) := by
    rw [Nat.card_divisors hk]
    exact Finset.prod_subset hS (fun p _ hp => by
      have : k.factorization p = 0 := by
        by_contra hne
        exact hp (Nat.support_factorization k ▸ Finsupp.mem_support_iff.mpr hne)
      simp [this])
  have hnum : (k.divisors.card : ℝ) = ∏ p ∈ S, ((k.factorization p : ℝ) + 1) := by
    rw [hd_prod, Nat.cast_prod]
    congr 1; ext p; push_cast; rfl
  have hden : (k : ℝ) ^ ε = ∏ p ∈ S, (p : ℝ) ^ ((k.factorization p : ℝ) * ε) := by
    conv_lhs => rw [hk_prod]
    rw [Nat.cast_prod, ← Real.finsetProd_rpow S (fun i => ((i ^ k.factorization i : ℕ) : ℝ))
      (fun p _ => Nat.cast_nonneg _)]
    apply Finset.prod_congr rfl
    intro p _
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  rw [hnum, hden, Finset.prod_div_distrib]


theorem canonical_maximizer (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((n.divisors.card : ℝ) / (n : ℝ)^ε)) ∧ ∀ p : ℕ, p.Prime →
      n.factorization p = ⌊1 / ((p : ℝ)^ε - 1)⌋₊ := by
  let B : ℕ := Nat.floor ((2 : ℝ) ^ (1 / ε)) + 1
  let P : Finset ℕ := (Finset.range (B + 1)).filter Nat.Prime
  let e : ℕ → ℕ := fun p => Nat.floor (1 / ((p : ℝ) ^ ε - 1))
  let n : ℕ := ∏ p ∈ P, p ^ e p
  have hn_pos : 0 < n := by
    apply Finset.prod_pos
    intro p hp
    exact Nat.pow_pos (Finset.mem_filter.mp hp).2.pos
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn_pos
  have he_zero_outside : ∀ p : ℕ, p.Prime → p ∉ P → e p = 0 := by
    intro p hp hpP
    have hge : B + 1 ≤ p := by
      by_contra hlt
      push Not at hlt
      exact hpP (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hp⟩)
    have hp_gt : (2 : ℝ) ^ (1 / ε) < (p : ℝ) := by
      have h1 : (2 : ℝ) ^ (1 / ε) < (B : ℝ) := by
        dsimp [B]; push_cast; exact Nat.lt_floor_add_one _
      have h2 : (B : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show B ≤ p by omega)
      linarith
    have hpε_gt2 : (2 : ℝ) < (p : ℝ) ^ ε := by
      have h1 : ((2 : ℝ) ^ (1 / ε)) ^ ε < (p : ℝ) ^ ε :=
        Real.rpow_lt_rpow (by positivity) hp_gt hε
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hε.ne',
        Real.rpow_one] at h1
      exact h1
    dsimp [e]
    rw [Nat.floor_eq_zero]
    rw [div_lt_one (by linarith)]
    linarith
  have hnfac : ∀ p : ℕ, p.Prime → n.factorization p = e p := by
    intro p hp
    have hfac_prod : n.factorization = ∑ q ∈ P, (q ^ e q).factorization := by
      apply Nat.factorization_prod
      intro q hq
      exact Nat.ne_of_gt (Nat.pow_pos (Finset.mem_filter.mp hq).2.pos)
    rw [hfac_prod, Finsupp.finsetSum_apply]
    have hterm : ∀ q ∈ P, (q ^ e q).factorization p = if q = p then e p else 0 := by
      intro q hq
      have hqP : q.Prime := (Finset.mem_filter.mp hq).2
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hqP.factorization]
      by_cases hqp : q = p
      · subst hqp; simp
      · simp [hqp, Finsupp.single_eq_of_ne (Ne.symm hqp)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases hpP : p ∈ P
    · simp [hpP]
    · simp [hpP, he_zero_outside p hp hpP]
  refine ⟨n, hn_pos, (fun k hk1 => ?_), hnfac⟩
  have hk0 : k ≠ 0 := by omega
  let S : Finset ℕ := k.primeFactors ∪ n.primeFactors
  have hS_prime : ∀ p ∈ S, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact (Nat.mem_primeFactors.mp h).1
    · exact (Nat.mem_primeFactors.mp h).1
  have hk_eq := div_rpow_eq_prod hk0 (S := S) Finset.subset_union_left ε
  have hn_eq := div_rpow_eq_prod hn0 (S := S) Finset.subset_union_right ε
  have hterm_pos : ∀ p ∈ S, ∀ j : ℕ, 0 < ((j : ℝ) + 1) / (p : ℝ) ^ ((j : ℝ) * ε) := by
    intro p hp j
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hS_prime p hp).pos
    exact div_pos (by positivity) (Real.rpow_pos_of_pos hp_pos _)
  have hterm_le : ∀ p ∈ S,
      ((k.factorization p : ℝ) + 1) / (p : ℝ) ^ ((k.factorization p : ℝ) * ε) ≤
        ((n.factorization p : ℝ) + 1) / (p : ℝ) ^ ((n.factorization p : ℝ) * ε) := by
    intro p hp
    have hp' := hS_prime p hp
    rw [hnfac p hp']
    exact (local_score_max hp' hε).1 (k.factorization p)
  change (k.divisors.card : ℝ) / (k : ℝ)^ε ≤ (n.divisors.card : ℝ) / (n : ℝ)^ε
  rw [hk_eq, hn_eq]
  exact Finset.prod_le_prod (fun p hp => le_of_lt (hterm_pos p hp _)) hterm_le

theorem lower_at_tie {n p a : ℕ} {ε : ℝ} (hn : 0 < n) (hp : p.Prime)
    (ha : 0 < a) (hnε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((n.divisors.card : ℝ) / (n : ℝ)^ε))) (hval : n.factorization p = a)
    (htie : (p : ℝ)^ε = ((a : ℝ)+1)/(a : ℝ)) :
    ∃ u : ℕ, 0 < u ∧ n = p*u ∧ (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((u.divisors.card : ℝ) / (u : ℝ)^ε)) := by
  have hd : p ∣ n := (hp.dvd_iff_one_le_factorization hn.ne').mpr (by omega)
  obtain ⟨u, rfl⟩ := hd
  have hu : 0 < u := Nat.pos_of_mul_pos_left hn
  have hv := hval
  rw [Nat.factorization_mul hp.ne_zero hu.ne', Finsupp.add_apply, hp.factorization_self] at hv
  have hv' : (a : ℝ) = (u.factorization p : ℝ) + 1 := by exact_mod_cast (by omega : a = u.factorization p + 1)
  have ht : ((u.factorization p : ℝ)+2)/((u.factorization p : ℝ)+1) = (p : ℝ)^ε := by
    rw [htie, hv']; ring
  have hs := score_step hp hu ε
  rw [ht, div_self (Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) ε).ne'] at hs
  have heq := (div_eq_one_iff_eq (score_pos hu ε).ne').mp hs
  exact ⟨u, hu, rfl, fun k hk => (hnε k hk).trans heq.le⟩

theorem factors_incomparable {p q u v : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hu : 0 < u) (heq : p*u = q*v) : ¬ u ∣ v := by
  rintro ⟨k, rfl⟩
  have hf : p = q*k := Nat.eq_of_mul_eq_mul_right hu (by rw [heq]; ring)
  exact hpq ((Nat.dvd_prime hp).mp (show q ∣ p from ⟨k,hf⟩) |>.resolve_left hq.ne_one).symm

theorem floor_at_tie {p a : ℕ} {ε : ℝ} (ha : 0 < a)
    (ht : (p : ℝ)^ε = ((a : ℝ)+1)/(a : ℝ)) :
    ⌊1 / ((p : ℝ)^ε - 1)⌋₊ = a := by
  have ha' : (a : ℝ) ≠ 0 := by positivity
  rw [ht, show (1 : ℝ) / (((a : ℝ)+1)/a - 1) = a by field_simp; ring, Nat.floor_natCast]

/-- Two simultaneous ties give incomparable maximizers, contradicting divisibility. -/
theorem no_collision_of_solution (hroot : type_of% @OMA.S_oeis_a000705.main)
    {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 0 < a) (hb : 0 < b) {ε : ℝ} (he : 0 < ε)
    (hpa : (p : ℝ)^ε = ((a : ℝ)+1)/(a : ℝ))
    (hqb : (q : ℝ)^ε = ((b : ℝ)+1)/(b : ℝ)) : False := by
  obtain ⟨n, hn, hnε, hv⟩ := canonical_maximizer ε he
  obtain ⟨u, hu, hnu, huε⟩ := lower_at_tie hn hp ha hnε ((hv p hp).trans (floor_at_tie ha hpa)) hpa
  obtain ⟨v, hv', hnv, hvε⟩ := lower_at_tie hn hq hb hnε ((hv q hq).trans (floor_at_tie hb hqb)) hqb
  have hus : IsSHC u := ⟨hu, ε, he, huε⟩
  have hvs : IsSHC v := ⟨hv', ε, he, hvε⟩
  rcases le_total u v with huv | hvu
  · exact factors_incomparable hp hq hpq hu (hnu.symm.trans hnv)
      (divisibility_of_solution hroot hus hvs huv)
  · exact factors_incomparable hq hp hpq.symm hv' (hnv.symm.trans hnu)
      (divisibility_of_solution hroot hvs hus hvu)


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a000705.R1.lean (via LTS Wiki)
theorem log_score_le_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (ε : ℝ) :
    Real.log (m.divisors.card : ℝ) - ε * Real.log (m : ℝ) ≤
      Real.log (n.divisors.card : ℝ) - ε * Real.log (n : ℝ) ↔
    (m.divisors.card : ℝ) / (m : ℝ) ^ ε ≤
      (n.divisors.card : ℝ) / (n : ℝ) ^ ε := by
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hmd : 0 < (m.divisors.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr (Nat.nonempty_divisors.mpr (by omega : m ≠ 0)))
  have hnd : 0 < (n.divisors.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr (Nat.nonempty_divisors.mpr (by omega : n ≠ 0)))
  have hmp := Real.rpow_pos_of_pos hm0 ε
  have hnp := Real.rpow_pos_of_pos hn0 ε
  rw [← Real.log_le_log_iff (div_pos hmd hmp) (div_pos hnd hnp),
    Real.log_div (ne_of_gt hmd) (ne_of_gt hmp),
    Real.log_div (ne_of_gt hnd) (ne_of_gt hnp),
    Real.log_rpow hm0, Real.log_rpow hn0]


theorem valuation_le_floor {p x : ℕ} {ε : ℝ} (hp : p.Prime) (hx : 0 < x)
    (he : 0 < ε) (hxε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((x.divisors.card : ℝ) / (x : ℝ)^ε))) :
    x.factorization p ≤ ⌊1 / ((p : ℝ)^ε-1)⌋₊ := by
  by_cases hd : p ∣ x
  · obtain ⟨v,rfl⟩ := hd
    have hv : 0 < v := Nat.pos_of_mul_pos_left hx
    have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hpε : 1 < (p : ℝ)^ε := Real.one_lt_rpow hpR he
    have h := (one_le_div (score_pos hv ε)).mpr (hxε v hv)
    rw [score_step hp hv, one_le_div (by positivity)] at h
    rw [le_div_iff₀ (by positivity)] at h
    have hvle : ((v.factorization p : ℝ)+1) ≤ 1 / ((p : ℝ)^ε-1) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    rw [Nat.factorization_mul hp.ne_zero hv.ne', Finsupp.add_apply, hp.factorization_self]
    apply Nat.le_floor
    push_cast
    linarith
  · simp [Nat.factorization_eq_zero_of_not_dvd hd]

theorem best_dvd_canonical {n k : ℕ} {ε : ℝ} (hn : 0 < n) (hk : 0 < k)
    (he : 0 < ε) (hkε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((k.divisors.card : ℝ) / (k : ℝ)^ε)))
    (hfac : ∀ p : ℕ, p.Prime → n.factorization p = ⌊1/((p : ℝ)^ε-1)⌋₊) :
    k ∣ n := by
  apply (Nat.factorization_le_iff_dvd hk.ne' hn.ne').mp
  intro p
  by_cases hp : p.Prime
  · rw [hfac p hp]
    exact valuation_le_floor hp hk he hkε
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem between_best {m k n : ℕ} {ε : ℝ} (hm : 0 < m) (hmk : m < k) (hkn : k < n)
    (hmε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((m.divisors.card : ℝ) / (m : ℝ)^ε))) (hnε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((n.divisors.card : ℝ) / (n : ℝ)^ε))) (hk : IsSHC k) : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((k.divisors.card : ℝ) / (k : ℝ)^ε)) := by
  obtain ⟨hkpos, δ, _, hkδ⟩ := hk
  have hnk : 0 < n := by omega
  have hx := (log_score_le_iff hkpos hm ε).mpr (hmε k hkpos)
  have hy := (log_score_le_iff hkpos hnk ε).mpr (hnε k hkpos)
  have hu := (log_score_le_iff hm hkpos δ).mpr (hkδ m hm)
  have hv := (log_score_le_iff hnk hkpos δ).mpr (hkδ n hnk)
  have hkm : Real.log (m : ℝ) < Real.log (k : ℝ) :=
    Real.log_lt_log (by exact_mod_cast hm) (by exact_mod_cast hmk)
  have hnk' : Real.log (k : ℝ) < Real.log (n : ℝ) :=
    Real.log_lt_log (by exact_mod_cast hkpos) (by exact_mod_cast hkn)
  have hεδ : ε = δ := by
    rcases lt_trichotomy ε δ with h | h | h
    · nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hkm)]
    · exact h
    · nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hnk')]
  exact hεδ ▸ hkδ

theorem exists_consecutive_double (a : ℕ) (ha : 0 < a) :
    ∃ m : ℕ, IsSHC m ∧ IsSHC (2*m) ∧ (2*m).factorization 2 = a ∧
      ∀ k, m < k → k < 2*m → ¬ IsSHC k := by
  let r := ((a : ℝ)+1)/(a : ℝ)
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hr : 1 < r := (lt_div_iff₀ haR).mpr (by linarith)
  let ε := Real.log r / Real.log 2
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : 0 < ε := div_pos (Real.log_pos hr) hl2
  have h2 : (2 : ℝ)^ε = r := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    change Real.exp (Real.log 2 * (Real.log r / Real.log 2)) = r
    rw [show Real.log 2 * (Real.log r / Real.log 2) = Real.log r by field_simp, Real.exp_log (by linarith)]
  obtain ⟨n, hn, hnε, hfac⟩ := canonical_maximizer ε he
  have hval := (hfac 2 Nat.prime_two).trans (floor_at_tie (p:=2) ha (by simpa [r] using h2))
  obtain ⟨m, hm, hnm, hmε⟩ := lower_at_tie hn Nat.prime_two ha hnε hval (by simpa [r] using h2)
  refine ⟨m, ⟨hm,ε,he,hmε⟩, hnm ▸ ⟨hn,ε,he,hnε⟩, hnm ▸ hval, ?_⟩
  intro k hmk hkn hks
  have hb := between_best hm hmk hkn hmε (hnm ▸ hnε) hks
  have hd := best_dvd_canonical hn hks.1 he hb hfac
  have hkn' : k < n := hnm ▸ hkn
  obtain ⟨d, hd⟩ := hd
  have hd2 : 2 ≤ d := by
    by_contra! h
    interval_cases d <;> simp_all <;> omega
  have h : 2*k ≤ n := by rw [hd]; simpa [Nat.mul_comm] using Nat.mul_le_mul_left k hd2
  omega

end A705


namespace A705
open OMA.S_oeis_a000705

theorem rise {p m n : ℕ} (hp : p.Prime) (hm : 0 < m) (hn : 0 < n)
    {ε : ℝ} (he : 0 < ε) (hmε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((m.divisors.card : ℝ) / (m : ℝ)^ε))) (hnε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((n.divisors.card : ℝ) / (n : ℝ)^ε)))
    (h : m.factorization p < n.factorization p) :
    n.factorization p = m.factorization p + 1 ∧
    (p : ℝ)^ε = ((m.factorization p : ℝ)+2)/((m.factorization p : ℝ)+1) := by
  have hp1 : 1 < (p : ℝ)^ε := Real.one_lt_rpow (by exact_mod_cast hp.one_lt) he
  have hu := (div_le_one (score_pos hm ε)).mpr (hmε (p*m) (Nat.mul_pos hp.pos hm))
  rw [score_step hp hm, div_le_one (by positivity), div_le_iff₀ (by positivity)] at hu
  have hlo := (Nat.le_floor_iff (by positivity : 0 ≤ 1/((p : ℝ)^ε-1))).mp
    (valuation_le_floor hp hn he hnε)
  rw [le_div_iff₀ (by linarith)] at hlo
  have hstep : ((m.factorization p : ℝ)+1) ≤ (n.factorization p : ℝ) := by exact_mod_cast h
  have h1 : ((m.factorization p : ℝ)+1)*((p : ℝ)^ε-1) ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hstep (sub_nonneg.mpr hp1.le)]
  have h2 : ((m.factorization p : ℝ)+1)*((p : ℝ)^ε-1) = 1 := by linarith
  have heq : (n.factorization p : ℝ) = (m.factorization p : ℝ)+1 := by
    by_contra! hne
    have hlt : (m.factorization p : ℝ)+1 < n.factorization p := lt_of_le_of_ne hstep (Ne.symm hne)
    nlinarith [mul_lt_mul_of_pos_right hlt (sub_pos.mpr hp1)]
  refine ⟨by exact_mod_cast heq, (eq_div_iff (by positivity)).mpr (by linarith)⟩

theorem prime_of_rise {p m n : ℕ} (h : m.factorization p < n.factorization p) : p.Prime := by
  by_contra hp
  simp [Nat.factorization_eq_zero_of_not_prime _ hp] at h

theorem ratio_of_unique_threshold {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : m < n)
    {ε : ℝ} (he : 0 < ε) (hmε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((m.divisors.card : ℝ) / (m : ℝ)^ε))) (hnε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((n.divisors.card : ℝ) / (n : ℝ)^ε)))
    (huniq : ∀ p q a b : ℕ, p.Prime → q.Prime → p ≠ q →
      0 < a → 0 < b → (p : ℝ)^ε = ((a:ℝ)+1)/a →
      (q : ℝ)^ε ≠ ((b:ℝ)+1)/b) : ∃ p : ℕ, p.Prime ∧ n = p*m := by
  obtain ⟨p, hlt⟩ := Nat.exists_factorization_lt_of_lt hm.ne' hmn
  have hp := prime_of_rise hlt
  obtain ⟨hinc, hpt⟩ := rise hp hm hn he hmε hnε hlt
  have hpt' : (p : ℝ)^ε = (((m.factorization p + 1 : ℕ):ℝ)+1)/((m.factorization p + 1 : ℕ):ℝ) := by
    push_cast; convert hpt using 2 <;> ring
  refine ⟨p, hp, Nat.factorization_inj hn.ne' (Nat.mul_ne_zero hp.ne_zero hm.ne') ?_⟩
  ext q
  rw [Nat.factorization_mul hp.ne_zero hm.ne', Finsupp.add_apply, hp.factorization]
  by_cases hqp : q = p
  · subst q; simp [hinc, Nat.add_comm]
  rw [Finsupp.single_eq_of_ne hqp, zero_add]
  have rule {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (huε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((u.divisors.card : ℝ) / (u : ℝ)^ε))) (hvε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((v.divisors.card : ℝ) / (v : ℝ)^ε)))
      (h : u.factorization q < v.factorization q) : False := by
    have hq := prime_of_rise h
    apply huniq p q (m.factorization p+1) (u.factorization q+1) hp hq (Ne.symm hqp) (by omega) (by omega) hpt'
    push_cast; convert (rise hq hu hv he huε hvε h).2 using 2 <;> ring
  exact le_antisymm (le_of_not_gt (rule hm hn hmε hnε)) (le_of_not_gt (rule hn hm hnε hmε))

theorem predecessor_of_least_tie {n p a : ℕ} {ε : ℝ} (hn : 0 < n)
    (hp : p.Prime) (ha : 0 < a) (he : 0 < ε) (hnε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((n.divisors.card : ℝ) / (n : ℝ)^ε)))
    (hfac : ∀ r : ℕ, r.Prime → n.factorization r = ⌊1/((r:ℝ)^ε-1)⌋₊)
    (hpt : (p:ℝ)^ε = ((a:ℝ)+1)/a)
    (hsmall : ∀ q : ℕ, q.Prime → q < p → ∀ b : ℕ, 0 < b → (q:ℝ)^ε ≠ ((b:ℝ)+1)/b) :
    ∃ m : ℕ, n = p*m ∧ IsSHC m ∧ IsSHC n ∧
      ∀ k, m < k → k < n → ¬ IsSHC k := by
  have hval := (hfac p hp).trans (floor_at_tie ha hpt)
  obtain ⟨m, hm, hnm, hmε⟩ := lower_at_tie hn hp ha hnε hval hpt
  refine ⟨m,hnm,⟨hm,ε,he,hmε⟩,⟨hn,ε,he,hnε⟩,?_⟩
  intro k hmk hkn hks
  have hb := between_best hm hmk hkn hmε hnε hks
  obtain ⟨d, hkd⟩ := best_dvd_canonical hn hks.1 he hb hfac
  have hd1 : d ≠ 1 := by rintro rfl; simp_all
  have hd0 : 0 < d := Nat.pos_of_mul_pos_left (hkd ▸ hn)
  obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd hd1
  have hdp : d < p := by
    by_contra! hpd
    have h1 := Nat.mul_le_mul_left k hpd
    have h2 := Nat.mul_lt_mul_of_pos_right hmk hp.pos
    nlinarith
  have hqf := hq.factorization_pos_of_dvd hd0.ne' hqd
  have hrise : k.factorization q < n.factorization q := by
    rw [hkd, Nat.factorization_mul (by omega : k ≠ 0) hd0.ne', Finsupp.add_apply]; omega
  apply hsmall q hq ((Nat.le_of_dvd hd0 hqd).trans_lt hdp) (k.factorization q+1) (by omega)
  push_cast; convert (rise hq hks.1 hn he hb hnε hrise).2 using 2 <;> ring

end A705


namespace A705
open OMA.S_oeis_a000705

/-- A smaller tying prime always inserts an SHC strictly inside any ratio-p pair
at the common threshold. -/
theorem smaller_tie_inserts {m p q b : ℕ} {ε : ℝ} (hm : 0 < m)
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) (hb : 0 < b) (he : 0 < ε)
    (hmε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((m.divisors.card : ℝ) / (m : ℝ)^ε))) (hnε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ (((p*m).divisors.card : ℝ) / (((p*m) : ℕ) : ℝ)^ε)))
    (hqt : (q:ℝ)^ε=((b:ℝ)+1)/b) :
    ∃ k : ℕ, m < k ∧ k < p*m ∧ IsSHC k := by
  obtain ⟨N,hN,hNε,hfac⟩ := canonical_maximizer ε he
  have hNq := (hfac q hq).trans (floor_at_tie hb hqt)
  have hmle := valuation_le_floor hq hm he hmε
  rw [floor_at_tie hb hqt] at hmle
  have hn := Nat.mul_pos hp.pos hm
  rcases lt_or_eq_of_le hmle with hlow | htop
  · obtain ⟨u,hu,huN,-⟩ := lower_at_tie hN hq hb hNε hNq hqt
    rw [huN,Nat.factorization_mul hq.ne_zero hu.ne',Finsupp.add_apply,hq.factorization_self] at hNq
    have hbest := (exchange hm hu hq (by omega) hmε (huN ▸ hNε)).1
    exact ⟨q*m,lt_mul_of_one_lt_left hm hq.one_lt,Nat.mul_lt_mul_of_pos_right hqp hm,
      ⟨Nat.mul_pos hq.pos hm,ε,he,hbest⟩⟩
  · have hnq : (p*m).factorization q=b := by
      rw [Nat.factorization_mul hp.ne_zero hm.ne', Finsupp.add_apply,hp.factorization,
        Finsupp.single_eq_of_ne hqp.ne,zero_add,htop]
    obtain ⟨k,hk,heq,hkε⟩ := lower_at_tie hn hq hb hnε hnq hqt
    have hkm : m < k := by
      have h := Nat.mul_lt_mul_of_pos_right hqp hm
      rw [heq] at h
      exact Nat.lt_of_mul_lt_mul_left h
    exact ⟨k,hkm,heq ▸ lt_mul_of_one_lt_left hk hq.one_lt,⟨hk,ε,he,hkε⟩⟩

theorem exponent_at_ratio {m p a : ℕ} {ε : ℝ} (hp : p.Prime) (hm : 0 < m) (he : 0 < ε)
    (hmε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((m.divisors.card : ℝ) / (m : ℝ)^ε))) (hnε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ (((p*m).divisors.card : ℝ) / (((p*m) : ℕ) : ℝ)^ε))) (hval : (p*m).factorization p=a) :
    (p:ℝ)^ε=((a:ℝ)+1)/a := by
  have inc := hval
  rw [Nat.factorization_mul hp.ne_zero hm.ne',Finsupp.add_apply,hp.factorization_self] at inc
  have ht := (rise hp hm (Nat.mul_pos hp.pos hm) he hmε hnε (by omega)).2
  rw [←inc]
  push_cast
  convert ht using 2 <;> ring

end A705


/-! ## Spacing of ties at a fixed prime -/



open Filter Set
open scoped Topology
namespace Spacing

theorem secants {f : ℝ → ℝ} {u v : ℕ → ℝ} {c x : ℝ}
    (h : HasStrictDerivAt f c x)
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 x))
    (hne : ∀ n, u n ≠ v n) :
    Tendsto (fun n => (f (u n)-f (v n))/(u n-v n)) atTop (𝓝 c) := by
  have h0 := (hasDerivAtFilter_iff_isLittleO.mp h).tendsto_div_nhds_zero
  have h1 := h0.comp (hu.prodMk_nhds hv)
  have h2 := h1.add (tendsto_const_nhds (x:=c))
  rw [zero_add] at h2
  apply h2.congr
  intro n
  change (f (u n) - f (v n) - (u n-v n)*c)/(u n-v n) + c = _
  field_simp [sub_ne_zero.mpr (hne n)] <;> ring


theorem level_diff_limit {c : ℝ} (hc : 0 < c) {d : ℕ} (hd : 0 < d) :
    Tendsto (fun n => (1 / ((1 + 1 / ((((n+d) : ℕ) : ℝ) + 1)) ^ c - 1))-(1 / ((1 + 1 / (((n : ℕ) : ℝ) + 1)) ^ c - 1))) atTop (𝓝 ((d:ℝ)/c)) := by
  let u (n : ℕ) : ℝ := 1+1/((n:ℝ)+1)
  let v (n : ℕ) : ℝ := 1+1/((n:ℝ)+1+d)
  have hN : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hu : Tendsto u atTop (𝓝 1) := by
    simpa [u, one_div] using (tendsto_const_nhds (x:=(1:ℝ))).add (tendsto_inv_atTop_zero.comp hN)
  have hNd : Tendsto (fun n : ℕ => (n:ℝ)+1+d) atTop atTop := by
    exact hN.atTop_add tendsto_const_nhds
  have hv : Tendsto v atTop (𝓝 1) := by
    simpa [v, one_div] using (tendsto_const_nhds (x:=(1:ℝ))).add (tendsto_inv_atTop_zero.comp hNd)
  have hf : HasStrictDerivAt (fun x : ℝ => x ^ c) c 1 := by
    simpa using Real.hasStrictDerivAt_rpow_const_of_ne (by norm_num : (1:ℝ)≠0) c
  have hu1 (n : ℕ) : 1 < u n := by dsimp [u]; exact lt_add_of_pos_right _ (by positivity)
  have hv1 (n : ℕ) : 1 < v n := by dsimp [v]; exact lt_add_of_pos_right _ (by positivity)
  have huv (n : ℕ) : v n < u n := by
    dsimp [u,v]
    apply add_lt_add_right
    apply one_div_lt_one_div_of_lt (by positivity)
    exact lt_add_of_pos_right _ (by exact_mod_cast hd)
  have hUV := secants hf hu hv (fun n => (huv n).ne')
  have hU := secants hf hu (tendsto_const_nhds (x:=(1:ℝ))) (fun n => (hu1 n).ne')
  have hV := secants hf hv (tendsto_const_nhds (x:=(1:ℝ))) (fun n => (hv1 n).ne')
  simp only [Real.one_rpow] at hU hV
  have hL := (((tendsto_const_nhds (x:=(d:ℝ))).mul hUV).div hU hc.ne').div hV hc.ne'
  rw [mul_div_cancel_right₀ _ hc.ne'] at hL
  apply hL.congr
  intro n
  have hu0 := (Real.one_lt_rpow (hu1 n) hc).ne'
  have hv0 := (Real.one_lt_rpow (hv1 n) hc).ne'
  have hdif : u n-v n = (d:ℝ)*(u n-1)*(v n-1) := by
    dsimp [u,v]
    field_simp
    ring
  have hs : (1 + 1 / (((n + d : ℕ) : ℝ) + 1)) = v n := by
    dsimp [v]; push_cast; ring
  simp only [hs]
  change ((d:ℝ)*((u n ^ c-v n ^ c)/(u n-v n))/((u n^c-1)/(u n-1)))/((v n^c-1)/(v n-1)) =
    1/(v n^c-1) - 1/(u n^c-1)
  field_simp [sub_ne_zero.mpr (huv n).ne', sub_ne_zero.mpr (hu1 n).ne',
    sub_ne_zero.mpr (hv1 n).ne', sub_ne_zero.mpr hu0, sub_ne_zero.mpr hv0]
  linear_combination (norm := ring_nf) -(u n ^ c - v n ^ c) * hdif

theorem eventually_no_pair {c : ℝ} (hc : 0 < c) {d : ℕ} (hd : 0 < d)
    (hnon : (d:ℝ)/c ∉ Set.range ((↑) : ℤ → ℝ)) :
    ∀ᶠ n : ℕ in atTop, ¬ ((1 / ((1 + 1 / (((n : ℕ) : ℝ) + 1)) ^ c - 1)) ∈ Set.range ((↑) : ℤ → ℝ) ∧
      (1 / ((1 + 1 / ((((n+d) : ℕ) : ℝ) + 1)) ^ c - 1)) ∈ Set.range ((↑) : ℤ → ℝ)) := by
  have hev := (level_diff_limit hc hd).eventually
    (Real.isClosed_range_intCast.isOpen_compl.mem_nhds hnon)
  filter_upwards [hev] with n hn
  rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
  exact hn ⟨j-i, by rw [Int.cast_sub,hi,hj]⟩

end Spacing



open Filter Set
open scoped Topology
namespace A705
open OMA.S_oeis_a000705 Spacing

theorem prime_log_nonintegral {p q d : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hd : 0 < d) : (d:ℝ)/(Real.log q / Real.log p) ∉ Set.range ((↑) : ℤ → ℝ) := by
  rintro ⟨i,hi⟩
  have hP : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hQ : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hi0 : (0:ℝ) < i := hi ▸ div_pos (by exact_mod_cast hd) (div_pos hQ hP)
  have hi' : 0 ≤ i := by exact_mod_cast hi0.le
  lift i to ℕ using hi' with t
  push_cast at hi
  have hlogs : (t:ℝ) * Real.log q = (d:ℝ)*Real.log p := by
    field_simp at hi
    linarith
  have hr : (q:ℝ)^t = (p:ℝ)^d := by
    apply Real.log_injOn_pos (pow_pos (by exact_mod_cast hq.pos : 0 < (q:ℝ)) t) (pow_pos (by exact_mod_cast hp.pos : 0 < (p:ℝ)) d)
    simpa only [Real.log_pow] using hlogs
  have hn : q^t = p^d := by exact_mod_cast hr
  have hv : p ∣ q := hp.dvd_of_dvd_pow (hn ▸ dvd_pow_self p hd.ne')
  exact hpq (((Nat.dvd_prime hq).mp hv).resolve_left hp.ne_one)

end A705


open Filter Set
open scoped Topology
namespace A705
open OMA.S_oeis_a000705 Spacing
/-- In each sufficiently late window of any prescribed width, at most one index can be
excluded for each of the finitely many smaller bases. -/
theorem sparse_exceptions {p : ℕ} (w : ℕ) (marked : Fin p → ℕ → Prop) (good : ℕ → Prop)
    (realize : ∀ n, (∀ q, ¬marked q n) → good n)
    (sep : ∀ q, ∀ d : Fin (w+1), 0 < (d:ℕ) →
      ∀ᶠ n : ℕ in atTop, ¬(marked q n ∧ marked q (n+d))) :
    ∀ᶠ n : ℕ in atTop, Nat.card {j : Fin w // ¬good (n+j)} ≤ p := by
  classical
  have hsep : ∀ᶠ n : ℕ in atTop, ∀ q, ∀ d : Fin (w+1),
      0 < (d:ℕ) → ¬(marked q n ∧ marked q (n+d)) := by
    apply eventually_all.mpr
    intro q
    apply eventually_all.mpr
    intro d
    by_cases hd : 0 < (d:ℕ)
    · exact (sep q d hd).mono (fun n hn _ => hn)
    · exact .of_forall (fun n hd' => (hd hd').elim)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hsep
  apply eventually_atTop.mpr
  refine ⟨N, ?_⟩
  intro n hn
  have pick (j : {j : Fin w // ¬good (n+j)}) : ∃ q, marked q (n+(j.val:ℕ)) := by
    by_contra! hall
    exact j.property (realize _ hall)
  choose f hf using pick
  have unequal (u v : {j : Fin w // ¬good (n+j)}) (huv : u.val < v.val) : f u ≠ f v := by
    let d : Fin (w+1) := ⟨(v.val:ℕ)-(u.val:ℕ),by omega⟩
    intro h
    apply hN (n+(u.val:ℕ)) (by omega) (f u) d (by dsimp [d]; omega)
    refine ⟨hf u,?_⟩
    rw [h,show n+(u.val:ℕ)+(d:ℕ)=n+(v.val:ℕ) by dsimp [d]; omega]
    exact hf v
  have inj : Function.Injective f := by
    intro u v he
    rcases lt_trichotomy u.val v.val with h | h | h
    · exact (unequal u v h he).elim
    · exact Subtype.ext h
    · exact (unequal v u h he.symm).elim
  simpa using Nat.card_le_card_of_injective f inj

/-- For a fixed prime p, in any sufficiently late window of w consecutive valuations,
at most p valuations fail to occur in consecutive SHC pairs with ratio p. -/
theorem prime_ratio_exceptions {p : ℕ} (hp : p.Prime) (w : ℕ) :
    ∀ᶠ n : ℕ in atTop, Nat.card {j : Fin w //
      ¬∃ m : ℕ, IsSHC m ∧ IsSHC (p*m) ∧ (p*m).factorization p = n+j+1 ∧
        ∀ k, m < k → k < p*m → ¬IsSHC k} ≤ p := by
  let c (q : ℕ) := Real.log q/Real.log p
  let marked (q : Fin p) (n : ℕ) := (q:ℕ).Prime ∧
    (1 / ((1 + 1 / (((n : ℕ) : ℝ) + 1)) ^ (c q) - 1)) ∈ Set.range ((↑) : ℤ → ℝ)
  have hP : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  apply sparse_exceptions w marked (fun n => ∃ m : ℕ, IsSHC m ∧ IsSHC (p*m) ∧
    (p*m).factorization p = n+1 ∧ ∀ k, m < k → k < p*m → ¬IsSHC k)
  · intro n hj
    let a := n+1
    let r := ((a:ℝ)+1)/a
    have ha : 0<a := by dsimp [a]; omega
    have haR : 0 < (a:ℝ) := by exact_mod_cast ha
    have hr : 1 < r := (lt_div_iff₀ haR).mpr (by linarith)
    let ε := Real.log r / Real.log p
    have he : 0 < ε := div_pos (Real.log_pos hr) hP
    have hpt : (p:ℝ)^ε = r := by
      rw [Real.rpow_def_of_pos (by exact_mod_cast hp.pos)]
      change Real.exp (Real.log p * (Real.log r / Real.log p)) = _
      rw [show Real.log p * (Real.log r / Real.log p) = Real.log r by field_simp, Real.exp_log (by linarith)]
    have hsmall (q : ℕ) (hq : q.Prime) (hqp : q < p) (b : ℕ) (hb : 0 < b)
        (hqt : (q:ℝ)^ε = ((b:ℝ)+1)/b) : False := by
      apply hj ⟨q,hqp⟩
      refine ⟨hq, (b:ℤ), ?_⟩
      have hr2 : 1+1/((n:ℝ)+1) = r := by
        change 1+1/((n:ℝ)+1) = (((n+1:ℕ):ℝ)+1)/((n+1:ℕ):ℝ)
        push_cast; field_simp <;> ring
      have hpow : r ^ c q = (q:ℝ)^ε := by
        rw [Real.rpow_def_of_pos (by linarith : 0 < r), Real.rpow_def_of_pos (by exact_mod_cast hq.pos)]
        dsimp [c,ε]; ring_nf
      rw [hr2,hpow,hqt]
      push_cast; field_simp <;> ring
    obtain ⟨N,hN,hNε,hfac⟩ := canonical_maximizer ε he
    obtain ⟨m,hm,hms,hNs,hgap⟩ := predecessor_of_least_tie hN hp ha he hNε hfac hpt hsmall
    have hval := (hfac p hp).trans (floor_at_tie ha hpt)
    exact ⟨m,hms,hm ▸ hNs,hm ▸ hval,hm ▸ hgap⟩
  · intro q d hd
    by_cases hq : (q:ℕ).Prime
    · have hc : 0 < c q := div_pos (Real.log_pos (by exact_mod_cast hq.one_lt)) hP
      have hdiff := eventually_no_pair hc hd (prime_log_nonintegral hp hq q.isLt.ne' hd)
      exact hdiff.mono (fun n hn x => hn ⟨x.1.2,x.2.2⟩)
    · exact .of_forall (fun n x => hq x.1.1)
/-- Every sufficiently late block of p+1 valuations contains a consecutive ratio p. -/
theorem many_prime_ratios {p : ℕ} (hp : p.Prime) :
    ∀ᶠ n : ℕ in atTop, ∃ a : ℕ, n < a ∧ a ≤ n+p+1 ∧
      ∃ m : ℕ, IsSHC m ∧ IsSHC (p*m) ∧ (p*m).factorization p=a ∧
        ∀ k : ℕ, m < k → k < p*m → ¬IsSHC k := by
  filter_upwards [prime_ratio_exceptions hp (p+1)] with n hn
  by_contra h
  let good (j : Fin (p+1)) := ∃ m : ℕ, IsSHC m ∧ IsSHC (p*m) ∧
    (p*m).factorization p=n+j+1 ∧ ∀ k : ℕ, m < k → k < p*m → ¬IsSHC k
  have none (j : Fin (p+1)) : ¬good j :=
    fun hj => h ⟨n+j+1,by omega,by omega,hj⟩
  let f (j : Fin (p+1)) : {j : Fin (p+1) // ¬good j} := ⟨j,none j⟩
  have le := Nat.card_le_card_of_injective f (fun x y eq => congrArg Subtype.val eq)
  change Nat.card {j : Fin (p+1) // ¬good j}≤p at hn
  simp only [Nat.card_fin] at le
  omega

end A705


/-! ## An outside prime in the residual range -/



namespace SmoothNeighbors

theorem odd_dvd_two_power_eq_one {w i : ℕ} (hw : Odd w) (h : w ∣ 2^i) : w = 1 := by
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h
  cases j with
  | zero => simpa using hj
  | succ j =>
    exfalso
    obtain ⟨t, ht⟩ := hw
    rw [pow_succ] at hj
    omega

theorem four_dvd_two_power {i : ℕ} (h : 2 < 2^i) : 4 ∣ 2^i := by
  cases i with
  | zero => norm_num at h
  | succ i =>
    cases i with
    | zero => norm_num at h
    | succ i => exact ⟨2^i, by rw [pow_succ,pow_succ]; ring⟩

theorem neighboring_even_powers {i j x : ℕ} (h₁ : x = 2^i) (h₂ : x+2 = 2^j) : x ≤ 2 := by
  by_contra! h
  obtain ⟨u,hu⟩ := four_dvd_two_power (h₁ ▸ h)
  have hy : 2 < x+2 := by omega
  obtain ⟨v,hv⟩ := four_dvd_two_power (h₂ ▸ hy)
  omega

theorem odd_power_difference (x k : ℕ) (hx : 0 < x) :
    ∃ r : ℕ, x^(2*k+1) = x + (x^2-1)*r := by
  have h : 1 ≤ x^2 := Nat.one_le_pow _ _ hx
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨r,hr⟩ := ih
    refine ⟨x + x^2*r,?_⟩
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, pow_add, hr]
    have hs : x^2-1+1=x^2 := Nat.sub_add_cancel h
    nlinarith [congrArg (fun z : ℕ => x*z) hs]

/-- A nontrivial odd power of an odd base cannot be adjacent to a power of two. -/
theorem odd_neighbor {q k i : ℕ} (hq : 2 < q) (ho : Odd q)
    (h : q^(2*k+1) = 2^i+1 ∨ q^(2*k+1)+1 = 2^i) : q^(2*k+1) = q := by
  obtain ⟨r,hr⟩ := odd_power_difference q k (by omega)
  obtain ⟨m,hm⟩ := ho
  have hmpos : 0 < m := by omega
  have hid : q^2-1 = (2*m)*(2*m+2) := by
    have hp : 1 ≤ q^2 := Nat.one_le_pow _ _ (by omega)
    have hs := Nat.sub_add_cancel hp
    nlinarith
  rcases h with h | h
  · let w := 1+(2*m+2)*r
    have hf : (2*m)*w=2^i := by dsimp [w]; rw [hid] at hr; nlinarith
    have how : Odd w := ⟨(m+1)*r,by dsimp [w]; ring⟩
    have hw := odd_dvd_two_power_eq_one how (show w ∣ 2^i from ⟨2*m, by rw [← hf, Nat.mul_comm]⟩)
    dsimp [w] at hw
    have hzero : r=0 := by by_contra! hne; have : 0 < (2*m+2)*r := Nat.mul_pos (by omega) (by omega); omega
    simpa [hzero] using hr
  · let w := 1+(2*m)*r
    have hf : (2*m+2)*w=2^i := by dsimp [w]; rw [hid] at hr; nlinarith
    have how : Odd w := ⟨m*r,by dsimp [w]; ring⟩
    have hw := odd_dvd_two_power_eq_one how (show w ∣ 2^i from ⟨2*m+2, by rw [← hf, Nat.mul_comm]⟩)
    dsimp [w] at hw
    have hzero : r=0 := by by_contra! hne; have : 0 < (2*m)*r := Nat.mul_pos (by omega) (by omega); omega
    simpa [hzero] using hr

theorem square_neighbor {u i : ℕ} (hu : 1 < u) (ho : Odd u)
    (h : u^2 = 2^i+1 ∨ u^2+1 = 2^i) : u = 3 ∧ u^2 = 2^i+1 := by
  obtain ⟨t,ht⟩ := ho
  rcases h with h | h
  · have hf : (2*t)*(2*t+2) = 2^i := by nlinarith
    obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (show 2*t ∣ 2^i from ⟨2*t+2,hf.symm⟩)
    obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (show 2*t+2 ∣ 2^i from ⟨2*t,by rw [← hf,Nat.mul_comm]⟩)
    have hx := neighboring_even_powers hj hk
    exact ⟨by omega,h⟩
  · have h2 : 2 < 2^i := by nlinarith
    obtain ⟨v,hv⟩ := four_dvd_two_power h2
    have hz : u^2+1 = 4*(t^2+t)+2 := by rw [ht]; ring
    omega

theorem prime_power_neighbor {q j i : ℕ} (hq : q.Prime) (hqo : 2 < q)
    (hj : 0 < j) (h : q^j = 2^i+1 ∨ q^j+1 = 2^i) :
    q^j = q ∨ (q=3 ∧ q^j=9 ∧ 2^i=8) := by
  have ho := hq.odd_of_ne_two (by omega)
  rcases Nat.even_or_odd j with he | hodd
  · obtain ⟨k,hk⟩ := he
    have hk' : j=2*k := by omega
    have hkpos : 0 < k := by omega
    have hu : q^j = (q^k)^2 := by rw [hk',Nat.mul_comm 2 k,pow_mul]
    rw [hu] at h
    obtain ⟨hu3,hs⟩ := square_neighbor (Nat.one_lt_pow hkpos.ne' hq.one_lt) ho.pow h
    have hq3 : q ∣ 3 := hu3 ▸ dvd_pow_self q hkpos.ne'
    have heq : q=3 := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hq3).resolve_left hq.ne_one
    exact Or.inr ⟨heq,by rw [hu,hu3]; norm_num,by rw [hu3] at hs; omega⟩
  · obtain ⟨k,hk⟩ := hodd
    rw [hk] at h ⊢
    exact Or.inl (odd_neighbor hqo ho h)

end SmoothNeighbors


namespace SmoothNeighbors

theorem neighbors_factors {q x y : ℕ} (hq : q.Prime) (hqo : 2 < q)
    (hx : 1 < x) (hy : 1 < y) (hcop : x.Coprime y)
    (hodd : ¬ 2 ∣ x)
    (hxsm : ∀ r : ℕ, r.Prime → r ∣ x → r=2 ∨ r=q)
    (hysm : ∀ r : ℕ, r.Prime → r ∣ y → r=2 ∨ r=q) :
    ∃ j i : ℕ, 0 < j ∧ x=q^j ∧ y=2^i := by
  obtain ⟨r,hr,hrx⟩ := Nat.exists_prime_and_dvd hx.ne'
  have hrq : r=q := (hxsm r hr hrx).resolve_left (by rintro rfl; exact hodd hrx)
  have hqx : q ∣ x := hrq ▸ hrx
  have hnqy : ¬ q ∣ y := fun h => hq.ne_one (Nat.eq_one_of_dvd_coprimes hcop hqx h)
  have ex := Nat.eq_prime_pow_of_unique_prime_dvd (ne_of_gt (by omega : 0<x))
    (p:=q) (fun {r} hr hd => (hxsm r hr hd).resolve_left (by rintro rfl; exact hodd hd))
  have ey := Nat.eq_prime_pow_of_unique_prime_dvd (ne_of_gt (by omega : 0<y))
    (p:=2) (fun {r} hr hd => (hysm r hr hd).resolve_right (by rintro rfl; exact hnqy hd))
  refine ⟨_,_,?_,ex,ey⟩
  by_contra! h
  have hz : x.primeFactorsList.length=0 := by omega
  simp [hz] at ex
  omega

theorem smooth_pair {q a : ℕ} (hq : q.Prime) (hqo : 2 < q) (ha : 2 ≤ a)
    (hs : ∀ r : ℕ, r.Prime → r ∣ a*(a+1) → r=2 ∨ r=q) :
    (a=q ∧ ∃ i : ℕ, a+1=2^i) ∨ (a+1=q ∧ ∃ i : ℕ, a=2^i) ∨ (q=3 ∧ a=8) := by
  have h1 (r : ℕ) (hr : r.Prime) (hd : r ∣ a) := hs r hr (hd.trans (dvd_mul_right a (a+1)))
  have h2 (r : ℕ) (hr : r.Prime) (hd : r ∣ a+1) := hs r hr (hd.trans (dvd_mul_left (a+1) a))
  have hcop : a.Coprime (a+1) := by simp
  by_cases he : 2 ∣ a
  · have hodd : ¬ 2 ∣ a+1 := by omega
    obtain ⟨j,i,hj,hqj,h2i⟩ := neighbors_factors hq hqo (by omega) ha hcop.symm hodd h2 h1
    have hd : q^j=2^i+1 := by omega
    rcases prime_power_neighbor hq hqo hj (Or.inl hd) with h | ⟨rfl,h,_⟩
    · exact Or.inr (Or.inl ⟨by omega,_,h2i⟩)
    · exact Or.inr (Or.inr ⟨rfl,by omega⟩)
  · obtain ⟨j,i,hj,hqj,h2i⟩ := neighbors_factors hq hqo ha (by omega) hcop he h1 h2
    have hd : q^j+1=2^i := by omega
    rcases prime_power_neighbor hq hqo hj (Or.inr hd) with h | ⟨_,h,h'⟩
    · exact Or.inl ⟨by omega,_,h2i⟩
    · omega

theorem two_smooth_pairs {q a b : ℕ} (hq : q.Prime) (hqo : 2 < q)
    (hb : 2 ≤ b) (hba : b < a)
    (haS : ∀ r : ℕ, r.Prime → r ∣ a*(a+1) → r=2 ∨ r=q)
    (hbS : ∀ r : ℕ, r.Prime → r ∣ b*(b+1) → r=2 ∨ r=q) : q=3 ∧ a≤8 := by
  rcases smooth_pair hq hqo (by omega : 2≤a) haS with ⟨ha,i,hi⟩ | ⟨ha,i,hi⟩ | h
  · rcases smooth_pair hq hqo hb hbS with ⟨hb',j,hj⟩ | ⟨hb',j,hj⟩ | h
    · omega
    · have hgap : b+2=2^i := by omega
      have hble := neighboring_even_powers hj hgap
      omega
    · omega
  · rcases smooth_pair hq hqo hb hbS with ⟨hb',j,hj⟩ | ⟨hb',j,hj⟩ | h <;> omega
  · omega

end SmoothNeighbors



namespace Residual
theorem cube_bound (a : ℕ) (ha : 0 < a) : (a+1)^3 ≤ 2^(2*a+1) := by
  induction a with
  | zero => omega
  | succ a ih =>
    cases a with
    | zero => decide
    | succ k =>
      have h := ih (by omega)
      have he : 2*(k+2)+1 = (2*(k+1)+1)+2 := by omega
      change (k+2+1)^3 ≤ 2^(2*(k+2)+1)
      rw [he,pow_add]
      calc
        (k+2+1)^3 ≤ (k+1+1)^3*4 := by ring_nf; omega
        _ ≤ 2^(2*(k+1)+1)*2^2 := Nat.mul_le_mul_right 4 h

/-- In the tail, the neighbor products cannot both be supported only at p and q. -/
theorem outside_support {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hb : 0 < b) (hba : b < a)
    (hi : p^(2*a+1) < q^(2*b+1)) (htail : (a+1)^12 < p*a^12) :
    ∃ r : ℕ, r.Prime ∧ r ≠ p ∧ r ≠ q ∧ r ∣ (a*(a+1))*(b*(b+1)) := by
  have ha : 2 ≤ a := by omega
  have hq2 : 2 < q := hp.two_le.trans_lt hpq
  have da : a*(a+1) ∣ (a*(a+1))*(b*(b+1)) := dvd_mul_right _ _
  have db : b*(b+1) ∣ (a*(a+1))*(b*(b+1)) := dvd_mul_left _ _
  by_cases hp2 : p=2
  · subst p
    by_cases hb1 : b=1
    · subst b
      have hqa : a+1 < q := by
        have hc := (cube_bound a (by omega)).trans_lt hi
        by_contra! h
        exact hc.not_ge (Nat.pow_le_pow_left h 3)
      have odd_factor (u : ℕ) (hu : 2 ≤ u) (hub : u ≤ a+1) (huo : ¬ 2 ∣ u)
          (huD : u ∣ a*(a+1)) : ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ q ∧ r ∣ (a*(a+1))*(1*(1+1)) := by
        obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (by omega : u≠1)
        exact ⟨r,hr,(by rintro rfl; exact huo hd),
          ((Nat.le_of_dvd (by omega) hd).trans_lt (hub.trans_lt hqa)).ne, hd.trans (huD.trans da)⟩
      by_cases had : 2 ∣ a
      · exact odd_factor (a+1) (by omega) le_rfl (by omega) (dvd_mul_left _ _)
      · exact odd_factor a ha (by omega) had (dvd_mul_right _ _)
    · by_contra! no
      have only (r : ℕ) (hr : r.Prime) (hd : r ∣ (a*(a+1))*(b*(b+1))) : r=2 ∨ r=q := by
        by_contra! h
        exact no r hr h.1 h.2 hd
      obtain ⟨_,ha8⟩ := SmoothNeighbors.two_smooth_pairs hq hq2 (by omega) hba
        (fun r hr hd => only r hr (hd.trans da)) (fun r hr hd => only r hr (hd.trans db))
      interval_cases a <;> norm_num at htail
  · refine ⟨2,Nat.prime_two,Ne.symm hp2,hq2.ne,?_⟩
    exact (Nat.two_dvd_mul_add_one a).trans da

end Residual


/-! ## Exact certificates for exponents at least 1/12 -/



namespace FiniteCheck

theorem slope_comparison {p a : ℕ} (hp : 1 < p) (ha : 0 < a) {ε : ℝ}
    (ht : (p:ℝ)^ε = ((a:ℝ)+1)/a) (s t : ℕ) :
    (p^s*a^t < (a+1)^t ↔ (s:ℝ) < ε*t) ∧
    (p^s*a^t > (a+1)^t ↔ (s:ℝ) > ε*t) := by
  have hpR : 1 < (p:ℝ) := by exact_mod_cast hp
  have haR : 0 < (a:ℝ)^t := pow_pos (by exact_mod_cast ha) _
  constructor
  · rw [← Real.rpow_lt_rpow_left_iff hpR, Real.rpow_natCast,
        Real.rpow_mul_natCast (Nat.cast_nonneg _) ε t, ht, div_pow, lt_div_iff₀ haR]
    exact_mod_cast Iff.rfl
  · change (a+1)^t < p^s*a^t ↔ ε*(t:ℝ) < (s:ℝ)
    rw [← Real.rpow_lt_rpow_left_iff hpR, Real.rpow_natCast,
        Real.rpow_mul_natCast (Nat.cast_nonneg _) ε t, ht, div_pow, div_lt_iff₀ haR]
    exact_mod_cast Iff.rfl

theorem exclude_window {p q a b z l t h s : ℕ} {ε : ℝ}
    (hp : 1 < p) (hq : 1 < q) (ha : 0 < a) (hb : 0 < b)
    (hpε : (p:ℝ)^ε = ((a:ℝ)+1)/a) (hqε : (q:ℝ)^ε = ((b:ℝ)+1)/b)
    (h1 : p^l*a^t < (a+1)^t) (h2 : (b+1)^t < (z+1)^l*b^t)
    (h3 : (a+1)^s < p^h*a^s) (h4 : z^h*b^s < (b+1)^s) : False := by
  rcases le_or_gt q z with hqz | hqz
  · have hc := (slope_comparison hp ha hpε h s).2.mp h3
    have hq' := (slope_comparison hq hb hqε h s).2.mpr hc
    exact h4.not_ge (hq'.le.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hqz _)))
  · have hc := (slope_comparison hp ha hpε l t).1.mp h1
    have hq' := (slope_comparison hq hb hqε l t).1.mpr hc
    exact hq'.not_ge (h2.le.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hqz _)))

/-- Each row (z,l,t,h,s) excludes both q ≤ z and q ≥ z+1 by comparing rational slopes. -/
theorem checked_table (n k : ℕ) (rows : List (ℕ × ℕ × ℕ × ℕ × ℕ))
    (verified : ∀ i : Fin n, ∀ j : Fin k,
      let (z,l,t,h,s) := rows[(i:ℕ)*k+(j:ℕ)]!
      let p := (i:ℕ)+2
      let a := k+1
      let b := (j:ℕ)+1
      p^l*a^t < (a+1)^t ∧ (b+1)^t < (z+1)^l*b^t ∧
      (a+1)^s < p^h*a^s ∧ z^h*b^s < (b+1)^s)
    {p q b : ℕ} {ε : ℝ} (hp : 2 ≤ p) (hq : 1 < q)
    (hpi : p < n+2) (hb : 0 < b) (hbi : b ≤ k)
    (hpε : (p:ℝ)^ε = (((k+1:ℕ):ℝ)+1)/((k+1:ℕ):ℝ))
    (hqε : (q:ℝ)^ε = ((b:ℝ)+1)/b) : False := by
  let i : Fin n := ⟨p-2,by omega⟩
  let j : Fin k := ⟨b-1,by omega⟩
  have hi : (i:ℕ)+2=p := by dsimp [i]; omega
  have hj : (j:ℕ)+1=b := by dsimp [j]; omega
  have H := verified i j
  generalize hz : rows[(i:ℕ)*k+(j:ℕ)]! = row at H
  rcases row with ⟨z,l,t,h,s⟩
  dsimp only at H
  rw [hi,hj] at H
  exact exclude_window hp hq (by omega) hb hpε hqε H.1 H.2.1 H.2.2.1 H.2.2.2

end FiniteCheck



namespace FiniteCheck

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem block_2 {p q b : ℕ} {ε : ℝ} (hp : 2 ≤ p) (hq : 1 < q)
    (hpi : p < 130) (hb : 0 < b) (hbi : b ≤ 1)
    (hpε : (p:ℝ)^ε = ((2:ℝ)+1)/2) (hqε : (q:ℝ)^ε = ((b:ℝ)+1)/b) : False := by
  apply checked_table 128 1
    [(3, 4, 7, 3, 5), (6, 4, 11, 3, 8), (10, 7, 24, 3, 10), (15, 33, 131, 11, 43),
      (21, 7, 31, 5, 22), (27, 5, 24, 9, 43), (34, 31, 159, 8, 41), (42, 19, 103, 5, 27),
      (51, 10, 57, 28, 159), (60, 12, 71, 11, 65), (69, 31, 190, 8, 49), (80, 3, 19, 31, 196),
      (91, 23, 150, 59, 384), (102, 19, 127, 28, 187), (114, 19, 130, 6, 41), (126, 81, 566, 45, 314),
      (139, 31, 221, 8, 57), (153, 15, 109, 23, 167), (167, 18, 133, 13, 96), (182, 33, 248, 59, 443),
      (197, 8, 61, 45, 343), (212, 15, 116, 26, 201), (228, 31, 243, 6, 47), (245, 17, 135, 16, 127),
      (262, 26, 209, 29, 233), (279, 31, 252, 8, 65), (297, 32, 263, 23, 189), (316, 13, 108, 23, 191),
      (335, 18, 151, 67, 562), (354, 17, 144, 32, 271), (374, 20, 171, 53, 453), (394, 8, 69, 45, 388),
      (415, 10, 87, 33, 287), (436, 13, 114, 82, 719), (457, 31, 274, 37, 327), (479, 32, 285, 21, 187),
      (501, 35, 314, 32, 287), (524, 28, 253, 29, 262), (547, 143, 1301, 31, 282), (571, 44, 403, 19, 174),
      (595, 32, 295, 23, 212), (620, 18, 167, 105, 974), (644, 895, 8353, 139, 1297), (670, 18, 169, 67, 629),
      (695, 61, 576, 34, 321), (721, 115, 1092, 83, 788), (748, 31, 296, 53, 506), (775, 127, 1219, 107, 1027),
      (802, 37, 357, 54, 521), (830, 43, 417, 33, 320), (858, 51, 497, 98, 955), (886, 53, 519, 24, 235),
      (915, 31, 305, 37, 364), (944, 43, 425, 77, 761), (973, 180, 1787, 41, 407), (1003, 35, 349, 34, 339),
      (1034, 65, 651, 71, 711), (1064, 53, 533, 18, 181), (1095, 143, 1444, 31, 313), (1127, 36, 365, 65, 659),
      (1159, 39, 397, 207, 2107), (1191, 32, 327, 55, 562), (1223, 35, 359, 39, 400), (1256, 44, 453, 61, 628),
      (1289, 895, 9248, 259, 2676), (1323, 27, 280, 73, 757), (1357, 59, 614, 32, 333), (1391, 61, 637, 52, 543),
      (1426, 23, 241, 90, 943), (1461, 37, 389, 39, 410), (1496, 42, 443, 53, 559), (1532, 55, 582, 43, 455),
      (1568, 13, 138, 122, 1295), (1604, 91, 969, 54, 575), (1641, 69, 737, 47, 502), (1678, 129, 1382, 87, 932),
      (1716, 51, 548, 98, 1053), (1753, 161, 1735, 58, 625), (1792, 26, 281, 135, 1459), (1830, 68, 737, 37, 401),
      (1869, 38, 413, 91, 989), (1908, 59, 643, 49, 534), (1947, 180, 1967, 55, 601), (1987, 93, 1019, 23, 252),
      (2027, 141, 1549, 68, 747), (2068, 68, 749, 71, 782), (2109, 47, 519, 118, 1303), (2150, 71, 786, 57, 631),
      (2191, 143, 1587, 41, 455), (2233, 303, 3371, 8, 89), (2275, 46, 513, 79, 881), (2318, 67, 749, 207, 2314),
      (2360, 502, 5625, 39, 437), (2404, 82, 921, 333, 3740), (2447, 35, 394, 109, 1227), (2491, 53, 598, 46, 519),
      (2535, 120, 1357, 341, 3856), (2579, 895, 10143, 454, 5145), (2624, 81, 920, 123, 1397), (2669, 34, 387, 123, 1400),
      (2714, 91, 1038, 32, 365), (2760, 65, 743, 72, 823), (2806, 11, 126, 372, 4261), (2852, 23, 264, 90, 1033),
      (2899, 273, 3140, 345, 3968), (2946, 40, 461, 61, 703), (2993, 42, 485, 137, 1582), (3040, 128, 1481, 93, 1076),
      (3088, 113, 1310, 27, 313), (3136, 304, 3531, 122, 1417), (3185, 80, 931, 113, 1315), (3234, 91, 1061, 311, 3626),
      (3283, 69, 806, 47, 549), (3332, 121, 1416, 84, 983), (3382, 105, 1231, 76, 891), (3432, 51, 599, 98, 1151),
      (3482, 47, 553, 111, 1306), (3533, 61, 719, 136, 1603), (3584, 26, 307, 135, 1594), (3635, 64, 757, 122, 1443),
      (3686, 112, 1327, 79, 936), (3738, 38, 451, 91, 1080), (3790, 188, 2235, 125, 1486), (3843, 98, 1167, 87, 1036),
      (3895, 180, 2147, 69, 823), (3948, 398, 4755, 132, 1577), (4002, 30, 359, 209, 2501), (4055, 141, 1690, 69, 827)]
    _ hp hq hpi hb hbi hpε hqε
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem block_3 {p q b : ℕ} {ε : ℝ} (hp : 2 ≤ p) (hq : 1 < q)
    (hpi : p < 32) (hb : 0 < b) (hbi : b ≤ 2)
    (hpε : (p:ℝ)^ε = ((3:ℝ)+1)/3) (hqε : (q:ℝ)^ε = ((b:ℝ)+1)/b) : False := by
  apply checked_table 30 2
    [(5, 2, 5, 3, 7), (2, 2, 5, 1, 2), (14, 6, 23, 11, 42), (4, 6, 23, 2, 7),
      (28, 6, 29, 11, 53), (7, 1, 5, 5, 24), (48, 5, 28, 17, 95), (9, 3, 17, 2, 11),
      (74, 35, 218, 9, 56), (12, 4, 25, 5, 31), (108, 17, 115, 21, 142), (15, 5, 34, 4, 27),
      (149, 35, 253, 9, 65), (18, 4, 29, 5, 36), (199, 14, 107, 69, 527), (22, 3, 23, 8, 61),
      (256, 178, 1425, 255, 2041), (25, 29, 233, 1, 8), (322, 164, 1367, 3, 25), (29, 8, 67, 3, 25),
      (398, 25, 216, 69, 596), (33, 3, 26, 8, 69), (483, 12, 107, 107, 954), (37, 12, 107, 11, 98),
      (577, 23, 211, 52, 477), (41, 5, 46, 6, 55), (681, 104, 979, 17, 160), (45, 7, 66, 5, 47),
      (796, 47, 453, 69, 665), (49, 14, 135, 5, 48), (921, 33, 325, 46, 453), (54, 7, 69, 13, 128),
      (1057, 191, 1919, 43, 432), (58, 18, 181, 22, 221), (1205, 17, 174, 132, 1351), (63, 4, 41, 9, 92),
      (1363, 104, 1083, 46, 479), (68, 7, 73, 17, 177), (1533, 223, 2360, 79, 836), (73, 5, 53, 55, 582),
      (1715, 47, 505, 43, 462), (77, 47, 505, 7, 75), (1909, 129, 1406, 79, 861), (83, 10, 109, 59, 643),
      (2115, 191, 2110, 43, 475), (88, 15, 166, 22, 243), (2334, 37, 414, 53, 593), (93, 5, 56, 11, 123),
      (2566, 43, 487, 375, 4247), (98, 43, 487, 16, 181), (2810, 81, 928, 46, 527), (104, 13, 149, 11, 126),
      (3067, 223, 2583, 127, 1471), (109, 12, 139, 7, 81), (3338, 78, 913, 61, 714), (115, 7, 82, 27, 316),
      (3622, 79, 934, 62, 733), (120, 17, 201, 11, 130), (3920, 95, 1134, 79, 943), (126, 16, 191, 14, 167)]
    _ hp hq hpi hb hbi hpε hqε
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem block_4 {p q b : ℕ} {ε : ℝ} (hp : 2 ≤ p) (hq : 1 < q)
    (hpi : p < 15) (hb : 0 < b) (hbi : b ≤ 3)
    (hpε : (p:ℝ)^ε = ((4:ℝ)+1)/4) (hqε : (q:ℝ)^ε = ((b:ℝ)+1)/b) : False := by
  apply checked_table 13 3
    [(8, 6, 19, 10, 31), (3, 3, 10, 1, 3), (2, 2, 7, 1, 3), (30, 14, 69, 11, 54),
      (7, 1, 5, 5, 24), (4, 1, 5, 6, 29), (74, 9, 56, 19, 118), (12, 4, 25, 5, 31),
      (5, 9, 56, 1, 6), (148, 14, 101, 19, 137), (18, 4, 29, 5, 36), (7, 9, 65, 1, 7),
      (261, 30, 241, 34, 273), (25, 29, 233, 1, 8), (10, 3, 25, 34, 273), (421, 43, 375, 25, 218),
      (34, 4, 35, 7, 61), (12, 4, 35, 3, 26), (638, 47, 438, 22, 205), (43, 25, 233, 7, 65),
      (14, 3, 28, 4, 37), (920, 98, 965, 13, 128), (54, 7, 69, 13, 128), (16, 46, 453, 3, 29),
      (1277, 47, 485, 69, 712), (65, 25, 258, 10, 103), (19, 3, 31, 4, 41), (1717, 63, 677, 59, 634),
      (78, 4, 43, 51, 548), (22, 4, 43, 47, 505), (2250, 103, 1147, 81, 902), (91, 7, 78, 15, 167),
      (24, 6, 67, 8, 89), (2885, 93, 1069, 89, 1023), (105, 2, 23, 23, 264), (27, 2, 23, 13, 149),
      (3632, 52, 615, 75, 887), (120, 29, 343, 11, 130), (30, 6, 71, 17, 201)]
    _ hp hq hpi hb hbi hpε hqε
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem block_5 {p q b : ℕ} {ε : ℝ} (hp : 2 ≤ p) (hq : 1 < q)
    (hpi : p < 9) (hb : 0 < b) (hbi : b ≤ 4)
    (hpε : (p:ℝ)^ε = ((5:ℝ)+1)/5) (hqε : (q:ℝ)^ε = ((b:ℝ)+1)/b) : False := by
  apply checked_table 7 4
    [(13, 31, 118, 4, 15), (4, 6, 23, 2, 7), (2, 11, 42, 1, 3), (2, 1, 4, 2, 7),
      (65, 23, 139, 39, 235), (11, 8, 49, 1, 6), (5, 5, 31, 1, 6), (3, 5, 31, 1, 5),
      (194, 28, 213, 5, 38), (21, 13, 99, 5, 38), (8, 8, 61, 2, 15), (5, 1, 8, 2, 15),
      (454, 29, 256, 52, 459), (35, 6, 53, 5, 44), (12, 6, 53, 3, 26), (7, 1, 9, 4, 35),
      (908, 29, 285, 52, 511), (53, 6, 59, 5, 49), (16, 6, 59, 3, 29), (8, 6, 59, 2, 19),
      (1632, 52, 555, 55, 587), (75, 25, 267, 3, 32), (21, 7, 75, 3, 32), (10, 7, 75, 2, 21),
      (2712, 37, 422, 116, 1323), (101, 32, 365, 5, 57), (26, 7, 80, 3, 34), (12, 7, 80, 3, 34)]
    _ hp hq hpi hb hbi hpε hqε
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem block_6 {p q b : ℕ} {ε : ℝ} (hp : 2 ≤ p) (hq : 1 < q)
    (hpi : p < 7) (hb : 0 < b) (hbi : b ≤ 5)
    (hpε : (p:ℝ)^ε = ((6:ℝ)+1)/6) (hqε : (q:ℝ)^ε = ((b:ℝ)+1)/b) : False := by
  apply checked_table 5 5
    [(22, 2, 9, 13, 58), (6, 2, 9, 7, 31), (3, 2, 9, 1, 4), (2, 2, 9, 1, 4),
      (2, 1, 5, 1, 4), (139, 31, 221, 8, 57), (17, 39, 278, 1, 7), (7, 5, 36, 1, 7),
      (4, 5, 36, 1, 7), (3, 2, 15, 1, 7), (509, 146, 1313, 118, 1061), (38, 1, 9, 35, 314),
      (13, 1, 9, 12, 107), (7, 1, 9, 4, 35), (5, 1, 9, 6, 53), (1389, 93, 971, 25, 261),
      (68, 34, 355, 7, 73), (20, 2, 21, 7, 73), (10, 2, 21, 3, 31), (6, 2, 21, 1, 10),
      (3155, 85, 988, 794, 9229), (111, 8, 93, 13, 151), (28, 3, 35, 5, 58), (13, 3, 35, 2, 23),
      (8, 1, 12, 2, 23)]
    _ hp hq hpi hb hbi hpε hqε
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem block_7 {p q b : ℕ} {ε : ℝ} (hp : 2 ≤ p) (hq : 1 < q)
    (hpi : p < 5) (hb : 0 < b) (hbi : b ≤ 6)
    (hpε : (p:ℝ)^ε = ((7:ℝ)+1)/7) (hqε : (q:ℝ)^ε = ((b:ℝ)+1)/b) : False := by
  apply checked_table 3 6
    [(36, 5, 26, 11, 57), (8, 3, 16, 6, 31), (4, 2, 11, 1, 5), (3, 1, 6, 1, 5),
      (2, 1, 6, 1, 4), (2, 1, 6, 1, 5), (299, 35, 288, 22, 181), (28, 4, 33, 9, 74),
      (10, 3, 25, 5, 41), (6, 2, 17, 5, 41), (4, 2, 17, 1, 8), (3, 2, 17, 1, 8),
      (1334, 34, 353, 76, 789), (67, 5, 52, 8, 83), (19, 5, 52, 3, 31), (10, 2, 21, 3, 31),
      (6, 2, 21, 1, 10), (4, 5, 52, 1, 9)]
    _ hp hq hpi hb hbi hpε hqε
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem block_8 {p q b : ℕ} {ε : ℝ} (hp : 2 ≤ p) (hq : 1 < q)
    (hpi : p < 5) (hb : 0 < b) (hbi : b ≤ 7)
    (hpε : (p:ℝ)^ε = ((8:ℝ)+1)/8) (hqε : (q:ℝ)^ε = ((b:ℝ)+1)/b) : False := by
  apply checked_table 3 7
    [(59, 9, 53, 26, 153), (10, 9, 53, 4, 23), (5, 1, 6, 3, 17), (3, 1, 6, 1, 5),
      (2, 1, 6, 1, 4), (2, 1, 6, 1, 5), (2, 1, 6, 2, 11), (642, 58, 541, 49, 457),
      (43, 58, 541, 7, 65), (14, 3, 28, 4, 37), (8, 2, 19, 25, 233), (5, 2, 19, 1, 9),
      (4, 1, 10, 1, 9), (3, 1, 10, 1, 9), (3492, 87, 1024, 126, 1483), (118, 9, 106, 13, 153),
      (29, 5, 59, 4, 47), (13, 5, 59, 2, 23), (8, 1, 12, 2, 23), (6, 1, 12, 3, 35),
      (4, 1, 12, 1, 11)]
    _ hp hq hpi hb hbi hpε hqε
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem block_9 {p q b : ℕ} {ε : ℝ} (hp : 2 ≤ p) (hq : 1 < q)
    (hpi : p < 4) (hb : 0 < b) (hbi : b ≤ 8)
    (hpε : (p:ℝ)^ε = ((9:ℝ)+1)/9) (hqε : (q:ℝ)^ε = ((b:ℝ)+1)/b) : False := by
  apply checked_table 2 8
    [(95, 12, 79, 7, 46), (14, 3, 20, 7, 46), (6, 3, 20, 2, 13), (4, 1, 7, 2, 13),
      (3, 1, 7, 2, 13), (2, 1, 7, 1, 5), (2, 1, 7, 1, 6), (2, 1, 7, 1, 6),
      (1376, 103, 1074, 68, 709), (68, 7, 73, 12, 125), (20, 2, 21, 12, 125), (10, 2, 21, 3, 31),
      (6, 2, 21, 1, 10), (4, 7, 73, 1, 9), (4, 1, 11, 5, 52), (3, 1, 11, 1, 10)]
    _ hp hq hpi hb hbi hpε hqε
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem block_10 {p q b : ℕ} {ε : ℝ} (hp : 2 ≤ p) (hq : 1 < q)
    (hpi : p < 4) (hb : 0 < b) (hbi : b ≤ 9)
    (hpε : (p:ℝ)^ε = ((10:ℝ)+1)/10) (hqε : (q:ℝ)^ε = ((b:ℝ)+1)/b) : False := by
  apply checked_table 2 9
    [(154, 11, 80, 26, 189), (19, 3, 22, 15, 109), (8, 2, 15, 4, 29), (5, 1, 8, 4, 29),
      (3, 2, 15, 1, 7), (3, 1, 8, 4, 29), (2, 1, 8, 1, 6), (2, 1, 8, 1, 6),
      (2, 1, 8, 1, 7), (2950, 93, 1072, 150, 1729), (107, 11, 127, 19, 219), (27, 7, 81, 2, 23),
      (13, 3, 35, 2, 23), (8, 1, 12, 2, 23), (5, 5, 58, 1, 11), (4, 1, 12, 1, 11),
      (3, 3, 35, 1, 10), (3, 1, 12, 1, 11)]
    _ hp hq hpi hb hbi hpε hqε
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem block_11 {p q b : ℕ} {ε : ℝ} (hp : 2 ≤ p) (hq : 1 < q)
    (hpi : p < 3) (hb : 0 < b) (hbi : b ≤ 10)
    (hpε : (p:ℝ)^ε = ((11:ℝ)+1)/11) (hqε : (q:ℝ)^ε = ((b:ℝ)+1)/b) : False := by
  apply checked_table 1 10
    [(250, 30, 239, 59, 470), (25, 1, 8, 17, 135), (9, 1, 8, 3, 23), (5, 1, 8, 2, 15),
      (4, 1, 8, 3, 23), (3, 1, 8, 2, 15), (2, 1, 8, 1, 6), (2, 1, 8, 1, 6),
      (2, 1, 8, 1, 7), (2, 1, 8, 2, 15)]
    _ hp hq hpi hb hbi hpε hqε
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem block_12 {p q b : ℕ} {ε : ℝ} (hp : 2 ≤ p) (hq : 1 < q)
    (hpi : p < 3) (hb : 0 < b) (hbi : b ≤ 11)
    (hpε : (p:ℝ)^ε = ((12:ℝ)+1)/12) (hqε : (q:ℝ)^ε = ((b:ℝ)+1)/b) : False := by
  apply checked_table 1 11
    [(404, 50, 433, 41, 355), (33, 3, 26, 8, 69), (12, 3, 26, 14, 121), (6, 3, 26, 2, 17),
      (4, 3, 26, 1, 8), (3, 3, 26, 1, 8), (3, 1, 9, 2, 17), (2, 1, 9, 1, 6),
      (2, 1, 9, 1, 7), (2, 1, 9, 1, 8), (2, 1, 9, 1, 8)]
    _ hp hq hpi hb hbi hpε hqε
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem block_13 {p q b : ℕ} {ε : ℝ} (hp : 2 ≤ p) (hq : 1 < q)
    (hpi : p < 3) (hb : 0 < b) (hbi : b ≤ 12)
    (hpε : (p:ℝ)^ε = ((13:ℝ)+1)/13) (hqε : (q:ℝ)^ε = ((b:ℝ)+1)/b) : False := by
  apply checked_table 1 12
    [(654, 31, 290, 235, 2198), (44, 8, 75, 3, 28), (14, 5, 47, 3, 28), (8, 2, 19, 3, 28),
      (5, 2, 19, 1, 9), (4, 1, 10, 1, 9), (3, 1, 10, 1, 9), (3, 1, 10, 3, 28),
      (2, 1, 10, 1, 7), (2, 1, 10, 1, 8), (2, 1, 10, 1, 8), (2, 1, 10, 1, 9)]
    _ hp hq hpi hb hbi hpε hqε
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem block_14 {p q b : ℕ} {ε : ℝ} (hp : 2 ≤ p) (hq : 1 < q)
    (hpi : p < 3) (hb : 0 < b) (hbi : b ≤ 13)
    (hpε : (p:ℝ)^ε = ((14:ℝ)+1)/14) (hqε : (q:ℝ)^ε = ((b:ℝ)+1)/b) : False := by
  apply checked_table 1 13
    [(1057, 64, 643, 43, 432), (58, 18, 181, 22, 221), (17, 64, 643, 1, 10), (9, 4, 41, 1, 10),
      (6, 2, 21, 1, 10), (4, 3, 31, 1, 9), (3, 3, 31, 1, 9), (3, 1, 11, 1, 10),
      (2, 3, 31, 1, 7), (2, 1, 11, 1, 8), (2, 1, 11, 1, 8), (2, 1, 11, 1, 9),
      (2, 1, 11, 1, 10)]
    _ hp hq hpi hb hbi hpε hqε
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem block_15 {p q b : ℕ} {ε : ℝ} (hp : 2 ≤ p) (hq : 1 < q)
    (hpi : p < 3) (hb : 0 < b) (hbi : b ≤ 14)
    (hpε : (p:ℝ)^ε = ((15:ℝ)+1)/15) (hqε : (q:ℝ)^ε = ((b:ℝ)+1)/b) : False := by
  apply checked_table 1 14
    [(1710, 77, 827, 50, 537), (77, 27, 290, 7, 75), (21, 27, 290, 3, 32), (10, 27, 290, 2, 21),
      (7, 1, 11, 7, 75), (5, 1, 11, 2, 21), (4, 1, 11, 2, 21), (3, 1, 11, 1, 10),
      (3, 1, 11, 2, 21), (2, 1, 11, 1, 8), (2, 1, 11, 1, 8), (2, 1, 11, 1, 9),
      (2, 1, 11, 1, 10), (2, 1, 11, 2, 21)]
    _ hp hq hpi hb hbi hpε hqε
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem block_16 {p q b : ℕ} {ε : ℝ} (hp : 2 ≤ p) (hq : 1 < q)
    (hpi : p < 3) (hb : 0 < b) (hbi : b ≤ 15)
    (hpε : (p:ℝ)^ε = ((16:ℝ)+1)/16) (hqε : (q:ℝ)^ε = ((b:ℝ)+1)/b) : False := by
  apply checked_table 1 15
    [(2765, 143, 1635, 30, 343), (103, 9, 103, 30, 343), (26, 9, 103, 3, 34), (12, 9, 103, 3, 34),
      (8, 1, 12, 7, 80), (5, 2, 23, 1, 11), (4, 1, 12, 1, 11), (3, 2, 23, 1, 10),
      (3, 1, 12, 1, 11), (2, 2, 23, 1, 8), (2, 1, 12, 1, 8), (2, 1, 12, 1, 9),
      (2, 1, 12, 1, 10), (2, 1, 12, 1, 11), (2, 1, 12, 1, 11)]
    _ hp hq hpi hb hbi hpε hqε
  decide +kernel

/-- Group the exact integer certificates by the lower base multiplicity a. -/
theorem finite_range {p q a b : ℕ} {ε : ℝ} (hp : 2 ≤ p) (hq : 1 < q)
    (hb : 0 < b) (hba : b < a) (hwin : p*a^12 ≤ (a+1)^12)
    (hpε : (p:ℝ)^ε = ((a:ℝ)+1)/a) (hqε : (q:ℝ)^ε = ((b:ℝ)+1)/b) : False := by
  have ha : 2 ≤ a := by omega
  have haR : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hsize : a ≤ 16 := by
    by_contra! hlarge
    have hc : ((a:ℝ)+1)/a ≤ 18/17 := by
      rw [div_le_div_iff₀ haR (by norm_num)]
      have ha17 : (17:ℝ) ≤ a := by exact_mod_cast hlarge
      linarith
    have hpow := pow_le_pow_left₀ (by positivity) hc 12
    rw [div_pow] at hpow
    have hwin' : (p:ℝ)*(a:ℝ)^12 ≤ ((a:ℝ)+1)^12 := by exact_mod_cast hwin
    have hp' : (p:ℝ) ≤ ((a:ℝ)+1)^12/(a:ℝ)^12 :=
      (le_div_iff₀ (pow_pos haR _)).mpr hwin'
    have hc' : (18/17:ℝ)^12 < 2 := by norm_num
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hub := (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < a) 12)).mpr hwin
  interval_cases a
  · norm_num at hub
    exact block_2 hp hq (by omega) hb (by omega) hpε hqε
  · norm_num at hub
    exact block_3 hp hq (by omega) hb (by omega) hpε hqε
  · norm_num at hub
    exact block_4 hp hq (by omega) hb (by omega) hpε hqε
  · norm_num at hub
    exact block_5 hp hq (by omega) hb (by omega) hpε hqε
  · norm_num at hub
    exact block_6 hp hq (by omega) hb (by omega) hpε hqε
  · norm_num at hub
    exact block_7 hp hq (by omega) hb (by omega) hpε hqε
  · norm_num at hub
    exact block_8 hp hq (by omega) hb (by omega) hpε hqε
  · norm_num at hub
    exact block_9 hp hq (by omega) hb (by omega) hpε hqε
  · norm_num at hub
    exact block_10 hp hq (by omega) hb (by omega) hpε hqε
  · norm_num at hub
    exact block_11 hp hq (by omega) hb (by omega) hpε hqε
  · norm_num at hub
    exact block_12 hp hq (by omega) hb (by omega) hpε hqε
  · norm_num at hub
    exact block_13 hp hq (by omega) hb (by omega) hpε hqε
  · norm_num at hub
    exact block_14 hp hq (by omega) hb (by omega) hpε hqε
  · norm_num at hub
    exact block_15 hp hq (by omega) hb (by omega) hpε hqε
  · norm_num at hub
    exact block_16 hp hq (by omega) hb (by omega) hpε hqε

end FiniteCheck


/-! ## Integer digits and rational multiplicative relations -/



namespace Digits

theorem floor_threshold {p a : ℕ} (hp : 1 < p) (ha : 0 < a) {ε : ℝ} (he : 0 ≤ ε)
    (hpa : (p : ℝ)^ε = ((a : ℝ)+1)/(a : ℝ)) (t : ℕ) :
    Nat.log p ((a+1)^t / a^t) = ⌊ε * (t : ℝ)⌋₊ := by
  have ha' : 0 < a^t := pow_pos ha _
  have hnon : (a+1)^t/a^t ≠ 0 := by
    apply Nat.ne_of_gt
    apply (Nat.div_pos ?_ ha')
    exact Nat.pow_le_pow_left (by omega) _
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp
  have hr (j : ℕ) : j ≤ Nat.log p ((a+1)^t/a^t) ↔ j ≤ ⌊ε*(t : ℝ)⌋₊ := by
    rw [Nat.le_log_iff_pow_le hp hnon, Nat.le_div_iff_mul_le ha',
      Nat.le_floor_iff (mul_nonneg he (Nat.cast_nonneg _)),
      ← Real.rpow_le_rpow_left_iff hpR, Real.rpow_natCast,
      Real.rpow_mul_natCast (Nat.cast_nonneg _) ε t, hpa, div_pow,
      le_div_iff₀ (pow_pos (by exact_mod_cast ha : 0 < (a : ℝ)) _)]
    exact_mod_cast Iff.rfl
  exact le_antisymm ((hr _).mp le_rfl) ((hr _).mpr le_rfl)

theorem dyadic_floor_injective {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ k : ℕ, ⌊x * (2 : ℝ)^k⌋₊ = ⌊y * (2 : ℝ)^k⌋₊) : x = y := by
  have hle (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
      (eq : ∀ k : ℕ, ⌊u * (2 : ℝ)^k⌋₊ = ⌊v * (2 : ℝ)^k⌋₊) : u ≤ v := by
    by_contra! hlt
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/(u-v)) (by norm_num : (1:ℝ)<2)
    have hd : 1 < (2:ℝ)^k*(u-v) := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hk
    have h1 := Nat.lt_floor_add_one (u*(2:ℝ)^k)
    rw [eq k] at h1
    have h2 := Nat.floor_le (mul_nonneg hv (by positivity : (0:ℝ) ≤ 2^k))
    linarith
  exact le_antisymm (hle x y hx hy h) (hle y x hy hx (fun k => (h k).symm))

end Digits



namespace RankCheck
open A705

theorem prime_log_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {i j : ℤ} (hnon : i ≠ 0 ∨ j ≠ 0) :
    (i:ℝ)*Real.log p + (j:ℝ)*Real.log q ≠ 0 := by
  intro h
  have hP : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hQ : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have exclude (d : ℕ) (hd : 0 < d) (v : ℤ)
      (hl : (d:ℝ)*Real.log p = (v:ℝ)*Real.log q) : False := by
    apply prime_log_nonintegral hp hq hpq hd
    refine ⟨v, ?_⟩
    field_simp
    linarith
  by_cases hi : i = 0
  · subst i
    have hj := hnon.resolve_left (by simp)
    simp [Int.cast_ne_zero.mpr hj, hQ.ne'] at h
  · rcases lt_or_gt_of_ne hi with hi | hi
    · apply exclude (-i).toNat (by omega) j
      have heq : (((-i).toNat:ℕ):ℝ) = -(i:ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_neg]
      rw [heq]; linarith
    · apply exclude i.toNat (by omega) (-j)
      have heq : ((i.toNat:ℕ):ℝ) = (i:ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      rw [heq,Int.cast_neg]; linarith

theorem log_linear_form (x y : ℚ) (hx : 0 < x) (hy : 0 < y) (i j : ℤ) :
    Real.log ((↑(x^i*y^j) : ℝ)) = (i:ℝ)*Real.log (x:ℝ) + (j:ℝ)*Real.log (y:ℝ) := by
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have hy' : (0:ℝ) < y := by exact_mod_cast hy
  push_cast
  rw [Real.log_mul (zpow_ne_zero _ hx'.ne') (zpow_ne_zero _ hy'.ne'), Real.log_zpow, Real.log_zpow]

theorem det_ne_of_collision {x y ε : ℝ} {i j k l : ℤ}
    (hi : i ≠ 0 ∨ j ≠ 0) (hX : (i:ℝ)*x+(j:ℝ)*y ≠ 0)
    (hirr : Irrational ε)
    (hY : ε*((i:ℝ)*x+(j:ℝ)*y)=(k:ℝ)*x+(l:ℝ)*y) :
    i*l ≠ j*k := by
  intro heq
  have det : (i:ℝ)*(l:ℝ)=(j:ℝ)*(k:ℝ) := by exact_mod_cast heq
  have lin (v w : ℤ) (hv : v ≠ 0)
      (h : ((v:ℝ)*ε - (w:ℝ))*((i:ℝ)*x+(j:ℝ)*y)=0) : False := by
    have hz := (mul_eq_zero.mp h).resolve_right hX
    apply hirr
    refine ⟨(w:ℚ)/(v:ℚ), ?_⟩
    push_cast
    apply (div_eq_iff (by exact_mod_cast hv : (v:ℝ)≠0)).mpr
    linarith
  rcases hi with hi | hj
  · apply lin i k hi
    linear_combination (i:ℝ)*hY + y*det
  · apply lin j l hj
    linear_combination (j:ℝ)*hY - x*det

theorem symmetric_obstruction {p q a b : ℕ} {ε : ℝ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 0 < a) (hb : 0 < b) (hirr : Irrational ε)
    (hpa : (p:ℝ)^ε = ((a:ℝ)+1)/a) (hqb : (q:ℝ)^ε = ((b:ℝ)+1)/b)
    {i j k l : ℤ} (hi : i≠0 ∨ j≠0)
    (hr : (((a:ℚ)+1)/a)^i * (((b:ℚ)+1)/b)^j = (p:ℚ)^k*(q:ℚ)^l) :
    i*l ≠ j*k ∧
    (Real.log (↑((p:ℚ)^k*(q:ℚ)^l) : ℝ))^2 =
      Real.log (↑((p:ℚ)^i*(q:ℚ)^j) : ℝ) *
      Real.log (↑((((a:ℚ)+1)/a)^k * (((b:ℚ)+1)/b)^l) : ℝ) := by
  let A := ((a:ℚ)+1)/a
  let B := ((b:ℚ)+1)/b
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hp' : (0:ℚ) < p := by exact_mod_cast hp.pos
  have hq' : (0:ℚ) < q := by exact_mod_cast hq.pos
  have hLA : Real.log (A:ℝ) = ε * Real.log p := by
    dsimp [A]; push_cast
    rw [← hpa, Real.log_rpow (by exact_mod_cast hp.pos)]
  have hLB : Real.log (B:ℝ) = ε * Real.log q := by
    dsimp [B]; push_cast
    rw [← hqb, Real.log_rpow (by exact_mod_cast hq.pos)]
  have hrel := congrArg (fun z : ℚ => Real.log (z:ℝ)) hr
  change Real.log (↑(A^i*B^j) : ℝ) = Real.log (↑((p:ℚ)^k*(q:ℚ)^l) : ℝ) at hrel
  rw [log_linear_form A B hA hB, log_linear_form _ _ hp' hq', hLA, hLB] at hrel
  push_cast at hrel
  have hY : ε*((i:ℝ)*Real.log p+(j:ℝ)*Real.log q) =
      (k:ℝ)*Real.log p+(l:ℝ)*Real.log q := by linarith
  refine ⟨det_ne_of_collision hi (prime_log_pair hp hq hpq hi) hirr hY, ?_⟩
  change (Real.log (↑((p:ℚ)^k*(q:ℚ)^l) : ℝ))^2 =
    Real.log (↑((p:ℚ)^i*(q:ℚ)^j) : ℝ)*Real.log (↑(A^k*B^l):ℝ)
  rw [log_linear_form _ _ hp' hq', log_linear_form _ _ hp' hq', log_linear_form A B hA hB, hLA,hLB]
  push_cast
  set X := (i:ℝ)*Real.log p + (j:ℝ)*Real.log q
  set Y := (k:ℝ)*Real.log p + (l:ℝ)*Real.log q
  have hZ : (k:ℝ)*(ε*Real.log p)+(l:ℝ)*(ε*Real.log q)=ε*Y := by dsimp [Y]; ring
  rw [hZ, ← hY]; ring

end RankCheck


namespace RankCheck
theorem twelfth_gap {A B : ℚ} {ε : ℝ} (hA : 1 < A) (hB : 0 < B)
    (he : 0<ε) (ht : ε*12<1) (h : Real.log (B:ℝ) = ε*Real.log (A:ℝ)) :
    1 < B ∧ B^12 < A := by
  have hA' : 1 < (A:ℝ) := by exact_mod_cast hA
  have hB' : 0 < (B:ℝ) := by exact_mod_cast hB
  have hl := Real.log_pos hA'
  have hb1 := (Real.log_pos_iff hB'.le).mp (h ▸ mul_pos he hl)
  refine ⟨by exact_mod_cast hb1, ?_⟩
  have hl' : Real.log ((B:ℝ)^12) < Real.log (A:ℝ) := by
    rw [Real.log_pow,h]
    norm_num only [Nat.cast_ofNat]
    linarith only [mul_lt_mul_of_pos_right ht hl]
  have hb' := (Real.log_lt_log_iff (pow_pos hB' _) (by linarith : 0 < (A:ℝ))).mp hl'
  exact_mod_cast hb'

theorem actual_chain {p q a b : ℕ} {ε : ℝ} (hp : p.Prime) (hq : q.Prime)
    (ha : 0<a) (hb : 0<b) (he : 0<ε) (ht : ε*12<1)
    (hpa : (p:ℝ)^ε = ((a:ℝ)+1)/a) (hqb : (q:ℝ)^ε = ((b:ℝ)+1)/b)
    {i j k l : ℤ} (hr : (((a:ℚ)+1)/a)^i * (((b:ℚ)+1)/b)^j = (p:ℚ)^k*(q:ℚ)^l)
    (hX : 1 < (p:ℚ)^i*(q:ℚ)^j) :
    let A := ((a:ℚ)+1)/a
    let B := ((b:ℚ)+1)/b
    let X := (p:ℚ)^i*(q:ℚ)^j
    let Y := (p:ℚ)^k*(q:ℚ)^l
    let Z := A^k*B^l
    1<Z ∧ Z^12<Y ∧ Y^12<X := by
  intro A B X Y Z
  have hA : 0<A := by dsimp [A]; positivity
  have hB : 0<B := by dsimp [B]; positivity
  have hp' : 0<(p:ℚ) := by exact_mod_cast hp.pos
  have hq' : 0<(q:ℚ) := by exact_mod_cast hq.pos
  have hY : 0<Y := mul_pos (zpow_pos hp' _) (zpow_pos hq' _)
  have hZ : 0<Z := mul_pos (zpow_pos hA _) (zpow_pos hB _)
  have hLA : Real.log (A:ℝ)=ε*Real.log p := by
    dsimp [A]; push_cast; rw [← hpa,Real.log_rpow (by exact_mod_cast hp.pos)]
  have hLB : Real.log (B:ℝ)=ε*Real.log q := by
    dsimp [B]; push_cast; rw [← hqb,Real.log_rpow (by exact_mod_cast hq.pos)]
  have pair (u v : ℤ) :
      Real.log (↑(A^u*B^v):ℝ)=ε*Real.log (↑((p:ℚ)^u*(q:ℚ)^v):ℝ) := by
    rw [log_linear_form _ _ hA hB, log_linear_form _ _ hp' hq',hLA,hLB]
    push_cast; ring
  have hXY := pair i j
  change A^i*B^j=Y at hr
  rw [hr] at hXY
  obtain ⟨hY1,hYX⟩ := twelfth_gap hX hY he ht hXY
  obtain ⟨hZ1,hZY⟩ := twelfth_gap hY1 hZ he ht (pair k l)
  exact ⟨hZ1,hZY,hYX⟩

theorem transformed_det_iff {P Q A B : ℚ} (hP : 0<P) (hQ : 0<Q) (hA : 0<A) (hB : 0<B)
    {i j k l : ℤ} (hd : i*l ≠ j*k) (hr : A^i*B^j = P^k*Q^l) :
    (Real.log (↑(P^k*Q^l):ℝ))^2 = Real.log (↑(P^i*Q^j):ℝ)*Real.log (↑(A^k*B^l):ℝ) ↔
    Real.log (P:ℝ)*Real.log (B:ℝ) = Real.log (Q:ℝ)*Real.log (A:ℝ) := by
  have hh := congrArg (fun x : ℚ => Real.log (x:ℝ)) hr
  change Real.log (↑(A^i*B^j):ℝ)=Real.log (↑(P^k*Q^l):ℝ) at hh
  rw [log_linear_form A B hA hB,log_linear_form P Q hP hQ] at hh
  rw [log_linear_form P Q hP hQ,log_linear_form P Q hP hQ,log_linear_form A B hA hB]
  have det : (i:ℝ)*(l:ℝ)-(j:ℝ)*(k:ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hd)
  set x := Real.log (P:ℝ)
  set y := Real.log (Q:ℝ)
  set u := Real.log (A:ℝ)
  set v := Real.log (B:ℝ)
  have ident : ((i:ℝ)*x+j*y)*(k*u+l*v) - ((k:ℝ)*x+l*y)^2 =
      ((i:ℝ)*l-j*k)*(x*v-y*u) := by
    linear_combination ((k:ℝ)*x+l*y)*hh
  constructor
  · intro eq
    have hz : ((i:ℝ)*l-j*k)*(x*v-y*u)=0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left det)
  · intro eq
    rw [eq,sub_self,mul_zero] at ident
    linarith
end RankCheck



namespace RankCheck

theorem neighbor_nonzero {r a : ℕ} (hr : r.Prime) (ha : 0<a) (hd : r ∣ a*(a+1)) :
    padicValRat r (((a:ℚ)+1)/a) ≠ 0 := by
  let : Fact r.Prime := ⟨hr⟩
  have hadd := Nat.add_pos_right a Nat.zero_lt_one
  have h1 : 0<(a:ℚ)+1 := by positivity
  have h2 : 0<(a:ℚ) := by exact_mod_cast ha
  rw [padicValRat.div h1.ne' h2.ne', ← Nat.cast_add_one, padicValRat.of_nat, padicValRat.of_nat]
  apply sub_ne_zero.mpr
  rcases hr.dvd_mul.mp hd with h | h
  · have hs : ¬r ∣ a+1 := fun hs => hr.not_dvd_one (by simpa using Nat.dvd_sub hs h)
    rw [padicValNat.eq_zero_of_not_dvd hs]
    exact Ne.symm (by exact_mod_cast (dvd_iff_padicValNat_ne_zero ha.ne').mp h)
  · have hs : ¬r ∣ a := fun hs => hr.not_dvd_one (by simpa using Nat.dvd_sub h hs)
    rw [padicValNat.eq_zero_of_not_dvd hs]
    exact_mod_cast (dvd_iff_padicValNat_ne_zero hadd.ne').mp h

theorem oriented_row {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (u v : ℤ) (hn : u ≠ 0 ∨ v ≠ 0) :
    let s : ℤ := if (p:ℚ)^u*(q:ℚ)^v < 1 then -1 else 1
    (s*u≠0 ∨ s*v≠0) ∧ 1 < (p:ℚ)^(s*u)*(q:ℚ)^(s*v) := by
  intro s
  have hp' : 0<(p:ℚ) := by exact_mod_cast hp.pos
  have hq' : 0<(q:ℚ) := by exact_mod_cast hq.pos
  have hpos := mul_pos (zpow_pos hp' u) (zpow_pos hq' v)
  have hne : (p:ℚ)^u*(q:ℚ)^v ≠ 1 := by
    intro h
    apply prime_log_pair hp hq hpq hn
    have eq := log_linear_form _ _ hp' hq' u v
    rw [h] at eq
    simpa using eq.symm
  by_cases h : (p:ℚ)^u*(q:ℚ)^v < 1
  · simpa only [s,if_pos h,neg_one_mul,ne_eq,neg_eq_zero,zpow_neg,←mul_inv] using
      And.intro hn ((one_lt_inv₀ hpos).mpr h)
  · simpa [s,h] using And.intro hn (lt_of_le_of_ne (le_of_not_gt h) hne.symm)

theorem vlinear {r : ℕ} (hr : r.Prime) {A B : ℚ} (hA : A≠0) (hB : B≠0) (i j : ℤ) :
    padicValRat r (A^i*B^j) = i*padicValRat r A+j*padicValRat r B := by
  let : Fact r.Prime := ⟨hr⟩
  rw [padicValRat.mul (zpow_ne_zero _ hA) (zpow_ne_zero _ hB),padicValRat.zpow,padicValRat.zpow]

theorem vprime_other {r p : ℕ} (hr : r.Prime) (hp : p.Prime) (hne : r≠p) :
    padicValRat r (p:ℚ)=0 := by
  let : Fact r.Prime := ⟨hr⟩
  let : Fact p.Prime := ⟨hp⟩
  simp [padicValNat_primes hne]

/-- The outside-prime row gives a finite, exact test for multiplicative dependence
modulo the two base primes. -/
theorem rank_test {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p≠q)
    (hr : r.Prime) (hrp : r≠p) (hrq : r≠q)
    {A B : ℚ} (hA : 0<A) (hB : 0<B)
    (row : padicValRat r B ≠ 0 ∨ -padicValRat r A ≠ 0)
    (s : ℤ) (hs : s≠0) :
    let i := s*padicValRat r B
    let j := s*(-padicValRat r A)
    let k := i*padicValRat p A + j*padicValRat p B
    let l := i*padicValRat q A + j*padicValRat q B
    A^i*B^j = (p:ℚ)^k*(q:ℚ)^l ↔ ∃ u v t w : ℤ, (u≠0 ∨ v≠0) ∧
      A^u*B^v = (p:ℚ)^t*(q:ℚ)^w := by
  intro i j k l
  constructor
  · intro eq
    exact ⟨i,j,k,l,row.imp (mul_ne_zero hs) (mul_ne_zero hs),eq⟩
  rintro ⟨u,v,t,w,huv,eq⟩
  have hP : 0<(p:ℚ) := by exact_mod_cast hp.pos
  have hQ : 0<(q:ℚ) := by exact_mod_cast hq.pos
  have calcval (x : ℕ) (hx : x.Prime) :
      u*padicValRat x A+v*padicValRat x B = t*padicValRat x p+w*padicValRat x q := by
    rw [←vlinear hx hA.ne' hB.ne',←vlinear hx hP.ne' hQ.ne',eq]
  have va := calcval r hr
  rw [vprime_other hr hp hrp,vprime_other hr hq hrq] at va
  have kt := calcval p hp
  have lw := calcval q hq
  rw [padicValRat.self hp.one_lt,vprime_other hp hq hpq] at kt
  rw [padicValRat.self hq.one_lt,vprime_other hq hp hpq.symm] at lw
  simp only [mul_one,mul_zero,add_zero,zero_add] at va kt lw
  have cross : u*j=v*i := by dsimp [i,j]; linear_combination -s*va
  have logeq := congrArg (fun x : ℚ => Real.log (x:ℝ)) eq
  change Real.log (↑(A^u*B^v):ℝ)=Real.log (↑((p:ℚ)^t*(q:ℚ)^w):ℝ) at logeq
  rw [log_linear_form _ _ hA hB,log_linear_form _ _ hP hQ] at logeq
  apply Rat.cast_injective (α:=ℝ)
  apply Real.log_injOn_pos (by change 0 < (↑(A^i*B^j):ℝ); exact_mod_cast mul_pos (zpow_pos hA i) (zpow_pos hB j))
    (by change 0 < (↑((p:ℚ)^k*(q:ℚ)^l):ℝ); exact_mod_cast mul_pos (zpow_pos hP k) (zpow_pos hQ l))
  rw [log_linear_form _ _ hA hB,log_linear_form _ _ hP hQ]
  have transfer (c z : ℤ) (hc : c≠0)
      (hu : c*i=z*u) (hv : c*j=z*v) :
      (i:ℝ)*Real.log (A:ℝ)+(j:ℝ)*Real.log (B:ℝ)=
        (k:ℝ)*Real.log (↑(p:ℚ):ℝ)+(l:ℝ)*Real.log (↑(q:ℚ):ℝ) := by
    have hck : c*k=z*t := by
      change c*(i*padicValRat p A+j*padicValRat p B)=_
      linear_combination (padicValRat p A)*hu + (padicValRat p B)*hv + z*kt
    have hcl : c*l=z*w := by
      change c*(i*padicValRat q A+j*padicValRat q B)=_
      linear_combination (padicValRat q A)*hu + (padicValRat q B)*hv + z*lw
    have cr (x y : ℤ) (h : c*x=z*y) : (c:ℝ)*x=(z:ℝ)*y := by exact_mod_cast h
    apply mul_left_cancel₀ (by exact_mod_cast hc : (c:ℝ)≠0)
    rw [mul_add,mul_add,←mul_assoc,←mul_assoc,←mul_assoc,←mul_assoc,cr _ _ hu,cr _ _ hv,cr _ _ hck,cr _ _ hcl]
    linear_combination (z:ℝ)*logeq
  rcases huv with h | h
  · exact transfer u i h (mul_comm ..) (cross.trans (mul_comm ..))
  · exact transfer v j h (cross.symm.trans (mul_comm ..)) (mul_comm ..)

end RankCheck


namespace RankCheck

theorem rational_detected {R : ℚ} (hR : 0 < R) (hne : R≠1) :
    ∃ s : ℕ, s.Prime ∧ padicValRat s R≠0 := by
  have positive := Rat.num_pos.mpr hR
  have hnum : R.num.natAbs≠0 := Int.natAbs_ne_zero.mpr positive.ne'
  have total : R.num.natAbs*R.den≠1 := by
    intro h
    have hx := Nat.eq_one_of_mul_eq_one_left h
    have hy := Nat.eq_one_of_mul_eq_one_right h
    have hnum1 : R.num=1 := by omega
    apply hne
    have hden1 : R.den=1 := by omega
    have eq := R.num_divInt_den.symm
    rw [hnum1,hden1] at eq
    simpa using eq
  obtain ⟨s,hs,hd⟩ := Nat.exists_prime_and_dvd total
  let : Fact s.Prime := ⟨hs⟩
  refine ⟨s,hs,?_⟩
  change (padicValNat s R.num.natAbs : ℤ)-padicValNat s R.den≠0
  apply sub_ne_zero.mpr
  rcases hs.dvd_mul.mp hd with hn | hd
  · have no : ¬s ∣ R.den := fun h => hs.ne_one (Nat.eq_one_of_dvd_coprimes R.reduced hn h)
    rw [padicValNat.eq_zero_of_not_dvd no]
    exact_mod_cast (dvd_iff_padicValNat_ne_zero hnum).mp hn
  · have no : ¬s ∣ R.num.natAbs := fun h => hs.ne_one (Nat.eq_one_of_dvd_coprimes R.reduced h hd)
    rw [padicValNat.eq_zero_of_not_dvd no]
    exact Ne.symm (by exact_mod_cast (dvd_iff_padicValNat_ne_zero R.den_ne_zero).mp hd)

/-- A failed candidate relation supplies a second outside prime and a nonzero
two-by-two integer determinant of valuations. -/
theorem second_row {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p≠q)
    (hr : r.Prime) (hrp : r≠p) (hrq : r≠q)
    {A B : ℚ} (hA : 0 < A) (hB : 0 < B) (s : ℤ) :
    let i := s*padicValRat r B
    let j := s*(-padicValRat r A)
    let k := i*padicValRat p A + j*padicValRat p B
    let l := i*padicValRat q A + j*padicValRat q B
    A^i*B^j ≠ (p:ℚ)^k*(q:ℚ)^l →
      ∃ w : ℕ, w.Prime ∧ w≠p ∧ w≠q ∧ w≠r ∧
        padicValRat r A*padicValRat w B ≠ padicValRat r B*padicValRat w A := by
  intro i j k l h
  have hP : 0 < (p:ℚ) := by exact_mod_cast hp.pos
  have hQ : 0 < (q:ℚ) := by exact_mod_cast hq.pos
  let R := (A^i*B^j)/((p:ℚ)^k*(q:ℚ)^l)
  have hL := mul_pos (zpow_pos hA i) (zpow_pos hB j)
  have hY := mul_pos (zpow_pos hP k) (zpow_pos hQ l)
  obtain ⟨w,hw,hv⟩ := rational_detected (div_pos hL hY) (mt (div_eq_one_iff_eq hY.ne').mp h)
  have diff (w : ℕ) (hw : w.Prime) :
      padicValRat w R = i*padicValRat w A+j*padicValRat w B -
        (k*padicValRat w p+l*padicValRat w q) := by
    let : Fact w.Prime := ⟨hw⟩
    rw [show R=(A^i*B^j)/((p:ℚ)^k*(q:ℚ)^l) from rfl,padicValRat.div hL.ne' hY.ne',
      vlinear hw hA.ne' hB.ne',vlinear hw hP.ne' hQ.ne']
  change padicValRat w R≠0 at hv
  have hwp : w≠p := by
    rintro rfl
    rw [diff,padicValRat.self hw.one_lt,vprime_other hw hq hpq] at hv
    simp [k] at hv
    exact hw
  have hwq : w≠q := by
    rintro rfl
    rw [diff,padicValRat.self hw.one_lt,vprime_other hw hp hpq.symm] at hv
    simp [l] at hv
    exact hw
  rw [diff w hw,vprime_other hw hp hwp,vprime_other hw hq hwq] at hv
  simp only [mul_zero,add_zero,sub_zero] at hv
  have det : padicValRat r A*padicValRat w B ≠ padicValRat r B*padicValRat w A := by
    intro e
    apply hv
    dsimp [i,j]
    linear_combination -s*e
  exact ⟨w,hw,hwp,hwq,(by rintro rfl; exact det (mul_comm ..)),det⟩

/-- Under the nonzero determinant, the three rational bases X,Y,Z in the
symmetric obstruction are multiplicatively independent. -/
theorem three_independent {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p≠q)
    (hr : r.Prime) (hrp : r≠p) (hrq : r≠q) {A B : ℚ} (hA : 0 < A) (hB : 0 < B)
    (s k l : ℤ) :
    let i := s*padicValRat r B
    let j := s*(-padicValRat r A)
    let X := (p:ℚ)^i*(q:ℚ)^j
    let Y := (p:ℚ)^k*(q:ℚ)^l
    let Z := A^k*B^l
    i*l≠j*k → ∀ u v w : ℤ, X^u*Y^v*Z^w=1 → u=0 ∧ v=0 ∧ w=0 := by
  intro i j X Y Z hd u v w h
  have hP : 0 < (p:ℚ) := by exact_mod_cast hp.pos
  have hQ : 0 < (q:ℚ) := by exact_mod_cast hq.pos
  have hX := mul_pos (zpow_pos hP i) (zpow_pos hQ j)
  have hY := mul_pos (zpow_pos hP k) (zpow_pos hQ l)
  have hZ := mul_pos (zpow_pos hA k) (zpow_pos hB l)
  have val (f : ℕ) (hf : f.Prime) :
      u*(i*padicValRat f p+j*padicValRat f q)+v*(k*padicValRat f p+l*padicValRat f q)+
        w*(k*padicValRat f A+l*padicValRat f B)=0 := by
    let : Fact f.Prime := ⟨hf⟩
    have hh := congrArg (padicValRat f) h
    change padicValRat f (X^u*Y^v*Z^w)=padicValRat f 1 at hh
    rw [padicValRat.mul (mul_pos (zpow_pos hX u) (zpow_pos hY v)).ne' (zpow_pos hZ w).ne',
      vlinear hf hX.ne' hY.ne',padicValRat.zpow,padicValRat.one] at hh
    simpa only [vlinear hf hP.ne' hQ.ne',vlinear hf hA.ne' hB.ne'] using hh
  have er := val r hr
  rw [vprime_other hr hp hrp,vprime_other hr hq hrq] at er
  simp only [mul_zero,add_zero,zero_add] at er
  have nonzero : k*padicValRat r A+l*padicValRat r B≠0 := by
    intro hbad
    apply hd
    dsimp [i,j]
    linear_combination s*hbad
  have wz := (mul_eq_zero.mp er).resolve_right nonzero
  have ep := val p hp
  have eq := val q hq
  rw [padicValRat.self hp.one_lt,vprime_other hp hq hpq] at ep
  rw [padicValRat.self hq.one_lt,vprime_other hq hp hpq.symm] at eq
  simp only [wz,zero_mul,mul_one,mul_zero,add_zero,zero_add] at ep eq
  have d : i*l-j*k≠0 := sub_ne_zero.mpr hd
  have eu : u*(i*l-j*k)=0 := by linear_combination l*ep-k*eq
  have ev : v*(i*l-j*k)=0 := by linear_combination i*eq-j*ep
  exact ⟨(mul_eq_zero.mp eu).resolve_right d,(mul_eq_zero.mp ev).resolve_right d,wz⟩

end RankCheck


namespace RankCheck
/-- A prime larger than both consecutive neighbors has zero valuation on their ratio. -/
theorem vneighbor_large {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (hl : a+1 < p) :
    padicValRat p (((a:ℚ)+1)/a)=0 := by
  let : Fact p.Prime := ⟨hp⟩
  have pos : 0 < (a:ℚ) := by exact_mod_cast ha
  rw [padicValRat.div (by positivity) pos.ne', ← Nat.cast_add_one,padicValRat.of_nat,padicValRat.of_nat]
  rw [padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by omega) hl),
    padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt ha (by omega : a < p))]
  simp

/-- For fixed a,b the dependent case has finite base ranges: p≤a+1 and q^b < (a+1)^a. -/
theorem dependent_height {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hb : 0 < b) (hba : b < a) (win : q^b < p^a) (i j : ℤ) :
    let A := ((a:ℚ)+1)/a
    let B := ((b:ℚ)+1)/b
    let k := i*padicValRat p A+j*padicValRat p B
    let l := i*padicValRat q A+j*padicValRat q B
    i*l≠j*k → p≤a+1 ∧ q^b < (a+1)^a := by
  intro A B k l hd
  have hP : p≤a+1 := by
    by_contra! hh
    have ha : 0 < a := by omega
    have h1 := vneighbor_large hp ha hh
    have h2 := vneighbor_large hp hb (by omega)
    have h3 := vneighbor_large hq ha (by omega)
    have h4 := vneighbor_large hq hb (by omega)
    apply hd
    dsimp [k,l,A,B]
    simp [h1,h2,h3,h4]
  exact ⟨hP,win.trans_le (Nat.pow_le_pow_left hP _)⟩

end RankCheck

/-! ## Counting exceptional transitions -/


namespace A705
open OMA.S_oeis_a000705

/-- Size bounds for any local threshold in the range ε(8t) ≥ 1. -/
theorem tie_sizes {p a t : ℕ} {ε : ℝ} (hp : p.Prime) (ha : 0 < a) (he : 0 < ε)
    (cut : 1 ≤ ε*(8*(t:ℝ))) (ht : (p:ℝ)^ε=((a:ℝ)+1)/a) :
    a < 16*t ∧ (256 ≤ p → a < 2*t) ∧ (2 ≤ a → p < 2^(5*t)) := by
  have hP : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hA : 0 < (a:ℝ) := by exact_mod_cast ha
  have ratio : 1 < ((a:ℝ)+1)/a := (lt_div_iff₀ hA).mpr (by linarith)
  have logeq := congrArg Real.log ht
  rw [Real.log_rpow (by exact_mod_cast hp.pos)] at logeq
  have loglt := Real.log_lt_sub_one_of_pos (by linarith : 0 < ((a:ℝ)+1)/a) ratio.ne'
  rw [←logeq] at loglt
  have small : ε*((a:ℝ)*Real.log p) < 1 := by
    have hh := mul_lt_mul_of_pos_right loglt hA
    have hr : (((a:ℝ)+1)/a-1)*a=1 := by field_simp; ring
    rw [hr] at hh
    linarith
  have budget : (a:ℝ)*Real.log p < 8*t := by
    by_contra! h
    exact small.not_ge (cut.trans (mul_le_mul_of_nonneg_left h he.le))
  have logtwo : (1/2:ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have lp2 : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
  refine ⟨?_,?_,?_⟩
  · have hh := mul_lt_mul_of_pos_left (logtwo.trans_le lp2) hA
    exact_mod_cast (by linarith : (a:ℝ) < 16*t)
  · intro h
    have h0 : (2:ℝ)^8 ≤ p := by norm_num; exact_mod_cast h
    have hl := Real.log_le_log (by positivity : 0 < (2:ℝ)^8) h0
    rw [Real.log_pow] at hl
    norm_num at hl
    have h4 : (4:ℝ) < Real.log p := by linarith
    have hh := mul_lt_mul_of_pos_left h4 hA
    exact_mod_cast (by linarith : (a:ℝ) < 2*t)
  · intro ha2
    by_contra! h
    have h0 : (2:ℝ)^(5*t) ≤ p := by exact_mod_cast h
    have hl := Real.log_le_log (by positivity : 0 < (2:ℝ)^(5*t)) h0
    rw [Real.log_pow] at hl
    push_cast at hl
    have h1 := mul_le_mul_of_nonneg_left hl he.le
    have h2 := mul_le_mul_of_nonneg_right cut (le_of_lt (Real.log_pos (by norm_num : (1:ℝ)<2)))
    have ha2R : (2:ℝ)≤a := by exact_mod_cast ha2
    have hra : ((a:ℝ)+1)/a ≤ (3/2:ℝ) := (div_le_iff₀ hA).mpr (by linarith)
    have h3 := Real.log_le_log (lt_trans zero_lt_one ratio) hra
    have h4 : Real.log ((3/2:ℝ)^8) < Real.log ((2:ℝ)^5) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow,Real.log_pow] at h4
    norm_num only [Nat.cast_ofNat] at h4
    rw [←logeq] at h3
    nlinarith only [h1,h2,h3,h4]

theorem key_injective_at_exponent {p q a b : ℕ} {ε : ℝ} (he : 0 < ε)
    (ha : 0 < a) (hb : 0 < b) (hpa : (p:ℝ)^ε = ((a:ℝ)+1)/a)
    (hqb : (q:ℝ)^ε = ((b:ℝ)+1)/b)
    (hk : (if p < 256 then p else 256+a)=(if q < 256 then q else 256+b)) :
    p=q ∧ a=b := by
  have ab (h : p=q) : a=b := by
    subst q
    exact (floor_at_tie ha hpa).symm.trans (floor_at_tie hb hqb)
  have pq (h : a=b) : p=q := by
    subst b
    have e := (Real.rpow_left_inj (Nat.cast_nonneg p) (Nat.cast_nonneg q) he.ne').mp (hpa.trans hqb.symm)
    exact_mod_cast e
  split_ifs at hk with h1 h2 h3
  · exact ⟨hk,ab hk⟩
  · omega
  · omega
  · have h : a=b := by omega
    exact ⟨pq h,h⟩

end A705


namespace A705
open OMA.S_oeis_a000705

theorem equality_from_flags {m n t : ℕ} {ε : ℝ} (hm : 0 < m) (hn : 0 < n)
    (he : 0 < ε) (cut : 1 ≤ ε*(8*(t:ℝ))) (hmε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((m.divisors.card : ℝ) / (m : ℝ)^ε))) (hnε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((n.divisors.card : ℝ) / (n : ℝ)^ε)))
    (flag : ∀ z : Fin (256+2*t),
      (∃ q a : ℕ, q.Prime ∧ 0 < a ∧ (q:ℝ)^ε=((a:ℝ)+1)/a ∧
        (if q < 256 then q else 256+a)=(z:ℕ) ∧ m.factorization q=a) ↔
      (∃ q a : ℕ, q.Prime ∧ 0 < a ∧ (q:ℝ)^ε=((a:ℝ)+1)/a ∧
        (if q < 256 then q else 256+a)=(z:ℕ) ∧ n.factorization q=a)) : m=n := by
  have one_side {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((x.divisors.card : ℝ) / (x : ℝ)^ε))) (hyε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((y.divisors.card : ℝ) / (y : ℝ)^ε)))
      (dir : ∀ z : Fin (256+2*t),
        (∃ q a : ℕ, q.Prime ∧ 0 < a ∧ (q:ℝ)^ε=((a:ℝ)+1)/a ∧
          (if q < 256 then q else 256+a)=(z:ℕ) ∧ y.factorization q=a) →
        (∃ q a : ℕ, q.Prime ∧ 0 < a ∧ (q:ℝ)^ε=((a:ℝ)+1)/a ∧
          (if q < 256 then q else 256+a)=(z:ℕ) ∧ x.factorization q=a)) :
      ∀ r : ℕ, ¬x.factorization r < y.factorization r := by
    intro r h
    have hr := prime_of_rise h
    let a := x.factorization r+1
    have ha : 0 < a := by dsimp [a]; omega
    obtain ⟨hyval,ht⟩ := rise hr hx hy he hxε hyε h
    have hrt : (r:ℝ)^ε=((a:ℝ)+1)/a := by
      dsimp [a]; push_cast; convert ht using 2 <;> ring
    have zi : (if r < 256 then r else 256+a) < 256+2*t := by
      split_ifs with hsm
      · omega
      · exact Nat.add_lt_add_left ((tie_sizes hr ha he cut hrt).2.1 (by omega)) 256
    let z : Fin (256+2*t) := ⟨_,zi⟩
    obtain ⟨q,b,-,hb,hqt,hkey,hxv⟩ := dir z ⟨r,a,hr,ha,hrt,rfl,hyval⟩
    obtain ⟨rfl,rfl⟩ := key_injective_at_exponent he hb ha hqt hrt hkey
    omega
  apply Nat.factorization_inj hm.ne' hn.ne'
  ext r
  exact le_antisymm (le_of_not_gt (one_side hn hm hnε hmε (fun z => (flag z).mp) r))
    (le_of_not_gt (one_side hm hn hmε hnε (fun z => (flag z).mpr) r))

/-- A nonprime adjacent ratio at a slope ε has a local threshold of multiplicity ≥2. -/
theorem bad_has_high_tie {m n : ℕ} {ε : ℝ} (hm : 0 < m) (hn : 0 < n) (hmn : m < n)
    (he : 0 < ε) (hmε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((m.divisors.card : ℝ) / (m : ℝ)^ε))) (hnε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((n.divisors.card : ℝ) / (n : ℝ)^ε)))
    (bad : ¬∃ p : ℕ, p.Prime ∧ n=p*m) :
    ∃ p a : ℕ, p.Prime ∧ 2≤a ∧ (p:ℝ)^ε=((a:ℝ)+1)/a := by
  have h := mt (ratio_of_unique_threshold hm hn hmn he hmε hnε) bad
  push Not at h
  obtain ⟨p,q,a,b,hp,hq,hne,ha,hb,hpt,hqt⟩ := h
  rcases eq_or_ne a 1 with rfl | h
  · refine ⟨q,b,hq,?_,hqt⟩
    by_contra! low
    have eq : b=1 := by omega
    subst b
    exact hne (by
      exact_mod_cast (Real.rpow_left_inj (Nat.cast_nonneg p) (Nat.cast_nonneg q) he.ne').mp (hpt.trans hqt.symm))
  · exact ⟨p,a,hp,by omega,hpt⟩

/-- A power-saving upper bound for nonprime transitions with common maximizing exponent
ε ≥ 1/(8t). The endpoint cutoff N is arbitrary. -/
theorem exceptional_transitions (N t : ℕ) :
    Nat.card {n : Fin (N+1) // ∃ m : ℕ, 0 < m ∧ m < n.val ∧
      (¬∃ p : ℕ, p.Prime ∧ n.val=p*m) ∧ ∃ ε : ℝ, 0 < ε ∧ 1 ≤ ε*(8*(t:ℝ)) ∧
      (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((m.divisors.card : ℝ) / (m : ℝ)^ε)) ∧ (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((n.val.divisors.card : ℝ) / (n.val : ℝ)^ε))} ≤ 2^(5*t)*(16*t)*2^(256+2*t) := by
  classical
  let S := {n : Fin (N+1) // ∃ m : ℕ, 0 < m ∧ m < n.val ∧
      (¬∃ p : ℕ, p.Prime ∧ n.val=p*m) ∧ ∃ ε : ℝ, 0 < ε ∧ 1 ≤ ε*(8*(t:ℝ)) ∧
      (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((m.divisors.card : ℝ) / (m : ℝ)^ε)) ∧ (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((n.val.divisors.card : ℝ) / (n.val : ℝ)^ε))}
  have w (x : S) : ∃ p : Fin (2^(5*t)), ∃ a : Fin (16*t), ∃ ε : ℝ, 0 < ε ∧
      1 ≤ ε*(8*(t:ℝ)) ∧ p.val.Prime ∧ (p.val:ℝ)^ε=((a.val:ℝ)+1)/a.val ∧
      0 < x.val.val ∧ (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((x.val.val.divisors.card : ℝ) / (x.val.val : ℝ)^ε)) := by
    obtain ⟨m,hm,hmn,hbad,ε,he,cut,hmε,hnε⟩ := x.property
    have hn := hm.trans hmn
    obtain ⟨p,a,hp,ha,hpt⟩ := bad_has_high_tie hm hn hmn he hmε hnε hbad
    have sizes := tie_sizes hp (by omega) he cut hpt
    exact ⟨⟨p,sizes.2.2 ha⟩,⟨a,sizes.1⟩,ε,he,cut,hp,hpt,hn,hnε⟩
  choose p a ε he cut hp hpt hn hnε using w
  let flags (x : S) : Set (Fin (256+2*t)) := {z | ∃ r b : ℕ, r.Prime ∧ 0 < b ∧
    (r:ℝ)^(ε x)=((b:ℝ)+1)/b ∧ (if r < 256 then r else 256+b)=(z:ℕ) ∧
    x.val.val.factorization r=b}
  let encode (x : S) := ((p x,a x),flags x)
  have hinj : Function.Injective encode := by
    intro x y hh
    have pp : p x=p y := congrArg (fun v => v.1.1) hh
    have aa : a x=a y := congrArg (fun v => v.1.2) hh
    have ff : flags x=flags y := congrArg Prod.snd hh
    have h1 := hpt x
    rw [pp,aa] at h1
    have ee := (Real.rpow_right_inj (by exact_mod_cast (hp y).pos)
      (by exact_mod_cast (hp y).ne_one)).mp (h1.trans (hpt y).symm)
    apply Subtype.ext
    apply Fin.ext
    apply equality_from_flags (hn x) (hn y) (he y) (cut y) (ee ▸ hnε x) (hnε y)
    intro z
    have h : z∈flags x ↔ z∈flags y := ff ▸ Iff.rfl
    change (∃ r b : ℕ, r.Prime ∧ 0 < b ∧ (r:ℝ)^(ε x)=((b:ℝ)+1)/b ∧
      (if r < 256 then r else 256+b)=(z:ℕ) ∧ x.val.val.factorization r=b) ↔ _ at h
    rw [ee] at h
    exact h
  simpa [S,Nat.card_prod] using Nat.card_le_card_of_injective encode hinj

end A705



namespace A705
open OMA.S_oeis_a000705
open Finset

theorem supports_order {m n : ℕ} {ε δ : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hmn : m < n) (hmε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((m.divisors.card : ℝ) / (m : ℝ)^ε))) (hnδ : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^δ) ≤ ((n.divisors.card : ℝ) / (n : ℝ)^δ))) : δ≤ε := by
  have h1 := (log_score_le_iff hn hm ε).mpr (hmε n hn)
  have h2 := (log_score_le_iff hm hn δ).mpr (hnδ m hm)
  have hlog := Real.log_lt_log (by exact_mod_cast hm : 0 < (m:ℝ)) (by exact_mod_cast hmn : (m:ℝ) < n)
  by_contra! e
  nlinarith only [h1,h2,mul_pos (sub_pos.mpr e) (sub_pos.mpr hlog)]

/-- At the first threshold for q, the largest maximizing integer has largest prime divisor q. -/
theorem prime_endpoint (q : ℕ) (hq : q.Prime) :
    ∃ ε : ℝ, ∃ n : ℕ, 0 < ε ∧ (q:ℝ)^ε=2 ∧ 0 < n ∧ (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((n.divisors.card : ℝ) / (n : ℝ)^ε)) ∧
      n.factorization q=1 ∧ ∀ r : ℕ, r.Prime → q < r → n.factorization r=0 := by
  let ε := Real.log 2/Real.log q
  have hL := Real.log_pos (by exact_mod_cast hq.one_lt : 1 < (q:ℝ))
  have he : 0 < ε := div_pos (Real.log_pos (by norm_num)) hL
  have ht : (q:ℝ)^ε=2 := by
    rw [Real.rpow_def_of_pos (by exact_mod_cast hq.pos)]
    change Real.exp (Real.log q*(Real.log 2/Real.log q))=2
    rw [show Real.log q*(Real.log 2/Real.log q)=Real.log 2 by field_simp,Real.exp_log (by norm_num)]
  obtain ⟨n,hn,hnε,hfac⟩ := canonical_maximizer ε he
  have hf := floor_at_tie (p:=q) (a:=1) (ε:=ε) (by decide) (by norm_num; exact ht)
  refine ⟨ε,n,he,ht,hn,hnε,(hfac q hq).trans hf,?_⟩
  intro r hr hqr
  have hpow := Real.rpow_lt_rpow (Nat.cast_nonneg q) (by exact_mod_cast hqr : (q:ℝ) < r) he
  rw [ht] at hpow
  rw [hfac r hr,Nat.floor_eq_zero]
  exact (div_lt_one (by linarith)).mpr (by linarith)

theorem first_threshold_cut {q t : ℕ} {ε : ℝ} (hq : q.Prime)
    (he : 0 < ε) (hqt : (q:ℝ)^ε=2) (hbound : q ≤ 2^(8*t)) :
    1 ≤ ε*(8*(t:ℝ)) := by
  have lp := Real.log_le_log (by exact_mod_cast hq.pos)
    (by exact_mod_cast hbound : (q:ℝ) ≤ 2^(8*t))
  rw [Real.log_pow] at lp
  push_cast at lp
  have eq := congrArg Real.log hqt
  rw [Real.log_rpow (by exact_mod_cast hq.pos)] at eq
  have h := mul_le_mul_of_nonneg_left lp he.le
  by_contra! hlt
  nlinarith only [h,eq,mul_lt_mul_of_pos_right hlt (Real.log_pos (by norm_num : (1:ℝ)<2))]

/-- A canonical maximizer at the cutoff 1/(8t) already contains at least π(2^(8t))
distinct weak superior highly composite integers in its prefix. -/
theorem prefix_population {U N t : ℕ} {δ : ℝ} (hU : 0 < U) (hδ : 0 < δ)
    (hcut : δ*(8*(t:ℝ))=1) (hUδ : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^δ) ≤ ((U.divisors.card : ℝ) / (U : ℝ)^δ)))
    (hfac : ∀ r : ℕ, r.Prime → U.factorization r=⌊1/((r:ℝ)^δ-1)⌋₊)
    (hUN : U≤N) :
    Nat.primeCounting (2^(8*t)) ≤ Nat.card {x : Fin (N+1) // IsSHC x.val} := by
  classical
  let S := ↥(Nat.primesLE (2^(8*t)))
  have conditions (q : S) : q.val ≤ 2^(8*t) ∧ q.val.Prime := by
    exact Nat.mem_primesLE.mp q.property
  have pick (q : S) := prime_endpoint q.val (conditions q).2
  choose ε n he hqt hn hnε hval hmax using pick
  have hde (q : S) : δ≤ε q := by
    have cc := first_threshold_cut (conditions q).2 (he q) (hqt q) (conditions q).1
    have hT : 0 < 8*(t:ℝ) := by
      by_contra! hh
      have := mul_nonpos_of_nonneg_of_nonpos hδ.le hh
      linarith
    exact le_of_mul_le_mul_right (hcut ▸ cc) hT
  have bound (q : S) : n q≤U := by
    rcases lt_or_eq_of_le (hde q) with h | h
    · by_contra! larger
      exact h.not_ge (supports_order hU (hn q) larger hUδ (hnε q))
    · have hh : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^δ) ≤ (((n q).divisors.card : ℝ) / (((n q) : ℕ) : ℝ)^δ)) := h ▸ hnε q
      exact Nat.le_of_dvd hU (best_dvd_canonical hU (hn q) hδ hh hfac)
  let f (q : S) : {x : Fin (N+1) // IsSHC x.val} :=
    ⟨⟨n q,by have := bound q; omega⟩,hn q, ε q, he q, hnε q⟩
  have inj : Function.Injective f := by
    intro x y eq
    have e : n x=n y := congrArg (fun z => z.val.val) eq
    have no (u v : S) (hlt : u.val < v.val) (e : n u=n v) : False := by
      have zz := hmax u v.val (conditions v).2 hlt
      rw [e,hval v] at zz
      contradiction
    rcases lt_trichotomy x.val y.val with h | h | h
    · exact (no x y h e).elim
    · exact Subtype.ext h
    · exact (no y x h e.symm).elim
  simpa [S,Nat.primesLE_card_eq_primeCounting] using Nat.card_le_card_of_injective f inj

end A705


namespace CountingLimits
open Filter Real
open scoped Topology

theorem dyadic_prime_lower {k : ℕ} (hk : 3≤k) :
    (2:ℝ)^k ≤ (2*k)*(Nat.primeCounting (2^k):ℝ) := by
  have bin : ∀ j : ℕ, 2*(j+3+1)≤2^(j+3) := by
    intro j
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show j+1+3=(j+3)+1 by omega,pow_succ]
      omega
  have hnat : 2*(k+1)≤2^k := by simpa [Nat.sub_add_cancel hk] using bin (k-3)
  have h1 : (1:ℝ)≤2^k := one_le_pow₀ (by norm_num)
  have h2 : (2:ℝ)^k+1 ≤ 2^(k+1) := by rw [pow_succ]; linarith
  have hlog := Real.log_le_log (by positivity : 0 < (2:ℝ)^k+1) h2
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have hh := Chebyshev.pi_ge (2^k)
  push_cast at hh
  rw [Real.log_pow,div_le_iff₀ (mul_pos (by exact_mod_cast (show 0 < k by omega)) (Real.log_pos (by norm_num)))] at hh
  have hnR : 2*((k:ℝ)+1)≤(2:ℝ)^k := by exact_mod_cast hnat
  have hL := Real.log_pos (by norm_num : (1:ℝ)<2)
  by_contra! contra
  nlinarith only [hh,hlog,mul_le_mul_of_nonneg_right hnR hL.le,mul_lt_mul_of_pos_right contra hL]

/-- The uniform exceptional bound divided by the prime count in the previous cutoff tends to zero. -/
theorem bound_tends_to_zero :
    Tendsto (fun t : ℕ =>
      (2:ℝ)^(5*(t+1))*(16*(t+1:ℝ))*2^(256+2*(t+1)) /
        (Nat.primeCounting (2^(8*t)):ℝ)) atTop (𝓝 0) := by
  let C : ℝ := 2^256*2^7*512
  have hz := (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ)<2)).const_mul C
  rw [mul_zero] at hz
  apply squeeze_zero' _ _ hz
  · exact .of_forall (fun _ => by positivity)
  filter_upwards [eventually_ge_atTop 1] with t ht
  have tR : (1:ℝ)≤t := by exact_mod_cast ht
  have low := dyadic_prime_lower (k:=8*t) (by omega)
  push_cast at low
  have ppos : 0 < (Nat.primeCounting (2^(8*t)):ℝ) := by
    by_contra! hp
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤2*(8*(t:ℝ))) hp
    linarith [pow_pos (by norm_num : (0:ℝ)<2) (8*t)]
  change _ ≤ C*((t:ℝ)^2/2^t)
  rw [div_le_iff₀ ppos]
  have hbound : (2:ℝ)^(8*t) ≤ (2*(8*(t:ℝ)))*(Nat.primeCounting (2^(8*t)):ℝ) := low
  have hpowers : (2:ℝ)^(5*(t+1))*2^(256+2*(t+1))*2^t = 2^256*2^7*2^(8*t) := by
    rw [←pow_add,←pow_add,←pow_add,←pow_add]
    congr 1
    omega
  have hmult := mul_le_mul_of_nonneg_left hbound (by positivity : 0≤16*((t:ℝ)+1)*2^256*2^7)
  have simple : 256*((t:ℝ)+1)*t ≤ 512*(t:ℝ)^2 := by nlinarith only [mul_le_mul_of_nonneg_right tR (by positivity : 0≤(t:ℝ))]
  have hs := mul_le_mul_of_nonneg_right simple (by positivity : 0≤2^256*2^7*(Nat.primeCounting (2^(8*t)):ℝ))
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (2:ℝ)^t)).mp
  calc
    _ = (16*((t:ℝ)+1))*((2:ℝ)^(5*(t+1))*2^(256+2*(t+1))*2^t) := by ring
    _ = 16*((t:ℝ)+1)*2^256*2^7*2^(8*t) := by rw [hpowers]; ring
    _ ≤ _ := hmult
    _ = 256*((t:ℝ)+1)*t*(2^256*2^7*(Nat.primeCounting (2^(8*t)):ℝ)) := by ring
    _ ≤ _ := hs
    _ = _ := by dsimp [C]; field_simp

end CountingLimits


/-! ## Common exponents and the strict integer-power window -/



-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a000705.R1.lean
/-- Adjacent supported points with increasing horizontal coordinates share a support line. -/
theorem adjacent_common_support (A B : ℕ → ℝ)
    (hB : ∀ i j : ℕ, 1 ≤ i → i < j → B i < B j)
    {m n : ℕ} (hmpos : 1 ≤ m) (hnpos : 1 ≤ n) (hmn : m < n)
    (hm : ∃ α : ℝ, 0 < α ∧ ∀ k : ℕ, 1 ≤ k →
      A k - α * B k ≤ A m - α * B m)
    (hn : ∃ β : ℝ, 0 < β ∧ ∀ k : ℕ, 1 ≤ k →
      A k - β * B k ≤ A n - β * B n)
    (hnext : ∀ j : ℕ, m < j → j < n →
      ¬ (∃ t : ℝ, 0 < t ∧ ∀ k : ℕ, 1 ≤ k →
        A k - t * B k ≤ A j - t * B j)) :
    ∃ t : ℝ, 0 < t ∧
      (∀ k : ℕ, 1 ≤ k → A k - t * B k ≤ A m - t * B m) ∧
      (∀ k : ℕ, 1 ≤ k → A k - t * B k ≤ A n - t * B n) := by
  classical
  obtain ⟨α, hαpos, hα⟩ := hm
  obtain ⟨β, hβpos, hβ⟩ := hn
  have hD : 0 < B n - B m := sub_pos.mpr (hB m n hmpos hmn)
  let t := (A n - A m) / (B n - B m)
  have hβt : β ≤ t := by
    apply (le_div_iff₀ hD).mpr
    have := hβ m hmpos
    nlinarith
  have htα : t ≤ α := by
    apply (div_le_iff₀ hD).mpr
    have := hα n hnpos
    nlinarith
  have htpos : 0 < t := lt_of_lt_of_le hβpos hβt
  have heq : A m - t * B m = A n - t * B n := by
    have hx : t * (B n - B m) = A n - A m :=
      div_mul_cancel₀ _ (ne_of_gt hD)
    nlinarith
  have hleft (k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
      A k - t * B k ≤ A m - t * B m := by
    have hBk : B k ≤ B m := by
      rcases lt_or_eq_of_le hkm with hlt | rfl
      · exact le_of_lt (hB k m hk hlt)
      · exact le_rfl
    have := hα k hk
    nlinarith [mul_nonneg (sub_nonneg.mpr htα) (sub_nonneg.mpr hBk)]
  have hright (k : ℕ) (hnk : n ≤ k) :
      A k - t * B k ≤ A n - t * B n := by
    have hBk : B n ≤ B k := by
      rcases lt_or_eq_of_le hnk with hlt | rfl
      · exact le_of_lt (hB n k hnpos hlt)
      · exact le_rfl
    have := hβ k (hnpos.trans hnk)
    nlinarith [mul_nonneg (sub_nonneg.mpr hβt) (sub_nonneg.mpr hBk)]
  obtain ⟨j, hj, hmax⟩ := (Finset.Icc 1 n).exists_max_image
    (fun k => A k - t * B k) ⟨n, Finset.mem_Icc.mpr ⟨hnpos, le_rfl⟩⟩
  have hjpos : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
  have hnj := hmax n (Finset.mem_Icc.mpr ⟨hnpos, le_rfl⟩)
  have hjmax (k : ℕ) (hk : 1 ≤ k) :
      A k - t * B k ≤ A j - t * B j := by
    by_cases hkn : k ≤ n
    · exact hmax k (Finset.mem_Icc.mpr ⟨hk, hkn⟩)
    · exact (hright k (by omega)).trans hnj
  have hjm : A j - t * B j ≤ A m - t * B m := by
    by_cases h : j ≤ m
    · exact hleft j hjpos h
    · have hj_eq : j = n := by
        by_contra hne
        exact hnext j (by omega) (by omega) ⟨t, htpos, hjmax⟩
      simpa [hj_eq] using le_of_eq heq.symm
  refine ⟨t, htpos, ?_, ?_⟩
  · intro k hk
    exact (hjmax k hk).trans hjm
  · intro k hk
    exact ((hjmax k hk).trans hjm).trans (le_of_eq heq)


open A705
open OMA.S_oeis_a000705

/-- Consecutive SHC integers share a positive maximizing exponent. -/
theorem shc_common_exponent (m n : ℕ) (hm : IsSHC m) (hn : IsSHC n)
    (hmn : m < n) (hnext : ∀ k, m < k → k < n → ¬ IsSHC k) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ k : ℕ, 1 ≤ k →
        (k.divisors.card : ℝ) / (k : ℝ) ^ ε ≤
          (m.divisors.card : ℝ) / (m : ℝ) ^ ε) ∧
      (∀ k : ℕ, 1 ≤ k →
        (k.divisors.card : ℝ) / (k : ℝ) ^ ε ≤
          (n.divisors.card : ℝ) / (n : ℝ) ^ ε) := by
  have hB (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) :
      Real.log (i : ℝ) < Real.log (j : ℝ) :=
    Real.log_lt_log (by exact_mod_cast (show 0 < i by omega)) (by exact_mod_cast hij)
  have hm' : ∃ α : ℝ, 0 < α ∧ ∀ k : ℕ, 1 ≤ k →
      Real.log (k.divisors.card : ℝ) - α * Real.log (k : ℝ) ≤
        Real.log (m.divisors.card : ℝ) - α * Real.log (m : ℝ) := by
    obtain ⟨α, hα, hmax⟩ := hm.2
    exact ⟨α, hα, fun k hk => (log_score_le_iff hk hm.1 α).mpr (hmax k hk)⟩
  have hn' : ∃ β : ℝ, 0 < β ∧ ∀ k : ℕ, 1 ≤ k →
      Real.log (k.divisors.card : ℝ) - β * Real.log (k : ℝ) ≤
        Real.log (n.divisors.card : ℝ) - β * Real.log (n : ℝ) := by
    obtain ⟨β, hβ, hmax⟩ := hn.2
    exact ⟨β, hβ, fun k hk => (log_score_le_iff hk hn.1 β).mpr (hmax k hk)⟩
  have hnext' (j : ℕ) (hmj : m < j) (hjn : j < n) :
      ¬ (∃ t : ℝ, 0 < t ∧ ∀ k : ℕ, 1 ≤ k →
        Real.log (k.divisors.card : ℝ) - t * Real.log (k : ℝ) ≤
          Real.log (j.divisors.card : ℝ) - t * Real.log (j : ℝ)) := by
    rintro ⟨t, ht, hmax⟩
    apply hnext j hmj hjn
    have hj : 1 ≤ j := by omega
    exact ⟨hj, t, ht, fun k hk => (log_score_le_iff hk hj t).mp (hmax k hk)⟩
  obtain ⟨t, ht, hmt, hnt⟩ := adjacent_common_support
    (fun k => Real.log (k.divisors.card : ℝ)) (fun k => Real.log (k : ℝ))
    hB hm.1 hn.1 hmn hm' hn' hnext'
  exact ⟨t, ht, fun k hk => (log_score_le_iff hk hm.1 t).mp (hmt k hk),
    fun k hk => (log_score_le_iff hk hn.1 t).mp (hnt k hk)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-281938.R1.lean
/-- The integer equation obtained by clearing a positive rational exponent is rigid. -/
private lemma threshold_power_equation {p a r s : ℕ} (hp : p.Prime)
    (hr : 0 < r) (hs : 0 < s)
    (h : p ^ r * a ^ s = (a + 1) ^ s) :
    p = 2 ∧ a = 1 ∧ r = s := by
  have hcop : Nat.Coprime a (a + 1) := by simp
  have had : a ^ s ∣ (a + 1) ^ s :=
    ⟨p ^ r, by simpa [Nat.mul_comm] using h.symm⟩
  have ha : a = 1 := Nat.eq_one_of_dvd_coprimes (hcop.pow_right s)
    dvd_rfl ((dvd_pow_self a (Nat.ne_of_gt hs)).trans had)
  have heq : p ^ r = 2 ^ s := by simpa [ha] using h
  have hpdiv : p ∣ 2 := hp.dvd_of_dvd_pow
    (heq ▸ dvd_pow_self p (Nat.ne_of_gt hr))
  have hp2 : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp hpdiv).resolve_left hp.ne_one
  refine ⟨hp2, ha, ?_⟩
  exact Nat.pow_right_injective le_rfl (hp2 ▸ heq)

/-- At a positive rational exponent the only threshold is p = 2, a = 1, ε = 1. -/
private lemma rational_threshold_unique {p a r s : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hr : 0 < r) (hs : 0 < s)
    (h : (p : ℝ) ^ ((r : ℝ) / (s : ℝ)) = ((a : ℝ) + 1) / (a : ℝ)) :
    p = 2 ∧ a = 1 ∧ r = s := by
  have hs0 : (s : ℝ) ≠ 0 := by positivity
  have ha0 : (a : ℝ) ≠ 0 := by positivity
  have hpow := congrArg (fun x : ℝ => x ^ s) h
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg p), div_mul_cancel₀ _ hs0,
    Real.rpow_natCast, div_pow] at hpow
  have hreal : (p : ℝ) ^ r * (a : ℝ) ^ s = ((a : ℝ) + 1) ^ s :=
    (eq_div_iff (pow_ne_zero s ha0)).mp hpow
  have hnat : p ^ r * a ^ s = (a + 1) ^ s := by exact_mod_cast hreal
  exact threshold_power_equation hp hr hs hnat

/-- Distinct primes cannot have simultaneous threshold ties at a positive rational exponent. -/
private lemma no_rational_threshold_collision {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 0 < a) (hb : 0 < b) {ε : ℝ} (hε : 0 < ε) (hrat : ¬ Irrational ε)
    (hpa : (p : ℝ) ^ ε = ((a : ℝ) + 1) / (a : ℝ))
    (hqb : (q : ℝ) ^ ε = ((b : ℝ) + 1) / (b : ℝ)) : False := by
  rw [Irrational, Set.mem_range, not_not] at hrat
  obtain ⟨x, hx⟩ := hrat
  have hxpos : (0 : ℚ) < x := by exact_mod_cast (hx.symm ▸ hε)
  have hnum_pos : (0 : ℤ) < x.num := Rat.num_pos.mpr hxpos
  let r : ℕ := x.num.toNat
  let s : ℕ := x.den
  have hr : 0 < r := by omega
  have hs : 0 < s := x.pos
  have hε_eq : ε = (r : ℝ) / (s : ℝ) := by
    rw [← hx, Rat.cast_def]
    congr 1
    have : (r : ℤ) = x.num := Int.toNat_of_nonneg (le_of_lt hnum_pos)
    exact_mod_cast this.symm
  rw [hε_eq] at hpa hqb
  have hp2 := (rational_threshold_unique hp ha hr hs hpa).1
  have hq2 := (rational_threshold_unique hq hb hr hs hqb).1
  exact hpq (hp2.trans hq2.symm)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-281938.R1.H3.R2.lean
open Real Set

private theorem log_jump_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => log (t + 1) - log t) ((x + 1)⁻¹ - x⁻¹) x := by
  have hx1 : x + 1 ≠ 0 := by linarith
  have h₁ : HasDerivAt (fun t : ℝ => log (t + 1)) (x + 1)⁻¹ x := by
    simpa [one_div] using ((hasDerivAt_id x).add_const 1).log hx1
  have h₂ : HasDerivAt (fun t : ℝ => log t) x⁻¹ x := Real.hasDerivAt_log hx.ne'
  exact h₁.sub h₂

private theorem jump_lower {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) < log (x + 1) - log x := by
  have hx1 : 0 < x + 1 := by linarith
  have ht : x / (x + 1) < 1 := (div_lt_one hx1).2 (by linarith)
  have h := log_lt_sub_one_of_pos (div_pos hx hx1) ht.ne
  rw [log_div hx.ne' hx1.ne'] at h
  have he : x / (x + 1) - 1 = -(1 / (x + 1)) := by field_simp; ring
  linarith

private theorem jump_upper {x : ℝ} (hx : 0 < x) :
    2 * (log (x + 1) - log x) < (2*x + 1) / (x*(x + 1)) := by
  have hx1 : 0 < x + 1 := by linarith
  have ht : 1 < (x + 1) / x := (one_lt_div hx).2 (by linarith)
  have h := Real.self_lt_sinh_iff.mpr (Real.log_pos ht)
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log (by linarith : 0 < (x+1)/x)] at h
  rw [log_div hx1.ne' hx.ne'] at h
  have he : (x+1)/x - ((x+1)/x)⁻¹ = (2*x+1)/(x*(x+1)) := by
    field_simp
    ring
  linarith

theorem exponent_log_increasing :
    StrictMonoOn (fun x : ℝ => x*(log (x + 1) - log x)) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · intro x hx
    exact ((hasDerivAt_id x).mul (log_jump_deriv hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [isOpen_Ioi.interior_eq] at hx
    have hx0 : 0 < x := hx
    change 0 < deriv (id * (fun t : ℝ => log (t + 1) - log t)) x
    rw [((hasDerivAt_id x).mul (log_jump_deriv hx0)).deriv]
    have he : x * ((x+1)⁻¹ - x⁻¹) = -(1/(x+1)) := by
      field_simp [ne_of_gt hx0, show x+1 ≠ 0 by linarith]
      ring
    simp only [id_eq, one_mul] at *
    linarith [jump_lower hx0]

theorem centered_exponent_log_decreasing :
    StrictAntiOn (fun x : ℝ => (2*x+1)*(log (x + 1) - log x)) (Ioi 0) := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => 2*t+1) 2 x := by
    simpa using (((hasDerivAt_id x).const_mul 2).add_const 1)
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · intro x hx
    exact ((hd x).mul (log_jump_deriv hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [isOpen_Ioi.interior_eq] at hx
    have hx0 : 0 < x := hx
    change deriv ((fun t : ℝ => 2*t+1) * (fun t : ℝ => log (t + 1) - log t)) x < 0
    rw [((hd x).mul (log_jump_deriv hx0)).deriv]
    have he : (2*x+1) * ((x+1)⁻¹ - x⁻¹) = -((2*x+1)/(x*(x+1))) := by
      field_simp [ne_of_gt hx0, show x+1 ≠ 0 by linarith]
      ring
    linarith [jump_upper hx0]

private theorem log_at_threshold {p a : ℕ} {ε : ℝ} (hp : 0 < p) (ha : 0 < a)
    (h : (p : ℝ) ^ ε = ((a : ℝ) + 1) / a) :
    ε * log p = log ((a : ℝ)+1) - log a := by
  have h' := congrArg Real.log h
  rw [Real.log_rpow (by exact_mod_cast hp),
    Real.log_div (by positivity) (by exact_mod_cast ha.ne')] at h'
  exact h'

private theorem nat_pow_lt_of_log_lt {p q i j : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : (i : ℝ) * log p < (j : ℝ) * log q) : p^i < q^j := by
  have hlog : log ((p : ℝ)^i) < log ((q : ℝ)^j) := by simpa only [log_pow] using h
  have hpq : (p : ℝ)^i < (q : ℝ)^j := (log_lt_log_iff (by positivity) (by positivity)).1 hlog
  exact_mod_cast hpq

/-- Strict integer-power tests for a collision at two ordered bases. -/
theorem necessary_power_window {p q a b : ℕ} {ε : ℝ}
    (hp : 0 < p) (hpq : p < q) (ha : 0 < a) (hb : 0 < b) (he : 0 < ε)
    (hpa : (p : ℝ)^ε = ((a : ℝ)+1)/a) (hqb : (q : ℝ)^ε = ((b : ℝ)+1)/b) :
    b < a ∧ q^b < p^a ∧ p^(2*a+1) < q^(2*b+1) := by
  have hq := hp.trans hpq
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hba : b < a := by
    by_contra! hab
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    have hlt := Real.rpow_lt_rpow (show (0 : ℝ) ≤ p by positivity)
      (show (p : ℝ) < q by exact_mod_cast hpq) he
    rw [hpa, hqb, div_lt_div_iff₀ haR hbR] at hlt
    nlinarith
  have hbaR : (b : ℝ) < a := by exact_mod_cast hba
  have la := log_at_threshold hp ha hpa
  have lb := log_at_threshold hq hb hqb
  have h₁ := exponent_log_increasing hbR haR hbaR
  have h₂ := centered_exponent_log_decreasing hbR haR hbaR
  change (b:ℝ)*(log ((b:ℝ)+1)-log b) < (a:ℝ)*(log ((a:ℝ)+1)-log a) at h₁
  change (2*(a:ℝ)+1)*(log ((a:ℝ)+1)-log a) < (2*(b:ℝ)+1)*(log ((b:ℝ)+1)-log b) at h₂
  rw [← la, ← lb] at h₁ h₂
  refine ⟨hba, nat_pow_lt_of_log_lt hq hp ?_, nat_pow_lt_of_log_lt hp hq ?_⟩
  · apply (mul_lt_mul_iff_right₀ he).mp
    linarith only [h₁]
  · push_cast
    apply (mul_lt_mul_iff_right₀ he).mp
    linarith only [h₂]


open A705 RankCheck Residual FiniteCheck Digits OMA.S_oeis_a000705


/-! ## The reduction and its converse -/


/-- A prime outside {p,q} determines a single candidate multiplicative relation.
When it holds, exclude a geometric progression of logarithms of three explicit rationals. -/
def H1 : Prop :=
  ∀ p q a b r : ℕ, p.Prime → q.Prime → p < q → 0 < b → b < a →
    q^b < p^a → p^(2*a+1) < q^(2*b+1) → (a+1)^12 < p*a^12 →
    r.Prime → r ≠ p → r ≠ q → r ∣ (a*(a+1))*(b*(b+1)) → p≤a+1 →
    let A := ((a:ℚ)+1)/a
    let B := ((b:ℚ)+1)/b
    let u := padicValRat r B
    let v := -padicValRat r A
    let s : ℤ := if (p:ℚ)^u*(q:ℚ)^v < 1 then -1 else 1
    let i := s*u
    let j := s*v
    let k := i*padicValRat p A+j*padicValRat p B
    let l := i*padicValRat q A+j*padicValRat q B
    let X := (p:ℚ)^i*(q:ℚ)^j
    let Y := (p:ℚ)^k*(q:ℚ)^l
    let Z := A^k*B^l
    A^i*B^j = Y → i*l ≠ j*k → (∀ u v w : ℤ, X^u*Y^v*Z^w=1 → u=0 ∧ v=0 ∧ w=0) →
      1 < Z → Z^12 < Y → Y^12 < X →
      (Real.log (Y:ℝ))^2 ≠ Real.log (X:ℝ)*Real.log (Z:ℝ)

/-- Two independent rows of integer prime valuations certify the rank-four case. A single
differing dyadic digit of the critical exponents suffices. All divisions inside the
base-p and base-q integer logarithms are natural-number quotients. -/
def H2 : Prop :=
  ∀ p q a b r w : ℕ, p.Prime → q.Prime → p < q → 0 < b → b < a →
    q^b < p^a → p^(2*a+1) < q^(2*b+1) → (a+1)^12 < p*a^12 →
    r.Prime → w.Prime → r≠p → r≠q → w≠p → w≠q → w≠r →
    let A := ((a:ℚ)+1)/a
    let B := ((b:ℚ)+1)/b
    padicValRat r A*padicValRat w B ≠ padicValRat r B*padicValRat w A →
    ∃ n : ℕ, Nat.log p ((a+1)^(2^n) / a^(2^n)) ≠
      Nat.log q ((b+1)^(2^n) / b^(2^n))


theorem ordered_exclusion (h1 : H1) (h2 : H2) {p q a b : ℕ} {ε : ℝ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (ha : 0<a) (hb : 0<b) (he : 0<ε)
    (hpa : (p:ℝ)^ε = ((a:ℝ)+1)/a) (hqb : (q:ℝ)^ε = ((b:ℝ)+1)/b) : False := by
  obtain ⟨hba, hlo, hhi⟩ := necessary_power_window hp.pos hpq ha hb he hpa hqb
  have htail : (a+1)^12 < p*a^12 := by
    by_contra! h
    exact finite_range hp.two_le hq.one_lt hb hba h hpa hqb
  obtain ⟨r,hr,hrp,hrq,hdiv⟩ := outside_support hp hq hpq hb hba hhi htail
  let A := ((a:ℚ)+1)/a
  let B := ((b:ℚ)+1)/b
  let u := padicValRat r B
  let v := -padicValRat r A
  let s : ℤ := if (p:ℚ)^u*(q:ℚ)^v < 1 then -1 else 1
  let i := s*u
  let j := s*v
  let k := i*padicValRat p A+j*padicValRat p B
  let l := i*padicValRat q A+j*padicValRat q B
  have row : u≠0 ∨ v≠0 := by
    rcases hr.dvd_mul.mp hdiv with hd | hd
    · exact Or.inr (neg_ne_zero.mpr (neighbor_nonzero hr ha hd))
    · exact Or.inl (neighbor_nonzero hr hb hd)
  obtain ⟨hIJ,hX⟩ := oriented_row hp hq hpq.ne u v row
  by_cases hrel : A^i*B^j = (p:ℚ)^k*(q:ℚ)^l
  · have hirr : Irrational ε := by
      by_contra h
      exact no_rational_threshold_collision hp hq hpq.ne ha hb he h hpa hqb
    have small := (slope_comparison hp.one_lt ha hpa 1 12).2.mp (by simpa using htail)
    have ht : ε*12<1 := by exact_mod_cast small
    obtain ⟨hdet,heq⟩ := symmetric_obstruction hp hq hpq.ne ha hb hirr hpa hqb hIJ hrel
    obtain ⟨hZ,hZY,hYX⟩ := actual_chain hp hq ha hb he ht hpa hqb hrel hX
    have hA : 0 < A := by dsimp [A]; positivity
    have hB : 0 < B := by dsimp [B]; positivity
    have indep := three_independent hp hq hpq.ne hr hrp hrq hA hB s k l hdet
    have hbound := (dependent_height hp hq hpq hb hba hlo i j hdet).1
    exact h1 p q a b r hp hq hpq hb hba hlo hhi htail hr hrp hrq hdiv hbound hrel hdet indep hZ hZY hYX heq
  · have hA : 0 < A := by dsimp [A]; positivity
    have hB : 0 < B := by dsimp [B]; positivity
    obtain ⟨w,hw,hwp,hwq,hwr,hdet⟩ := second_row hp hq hpq.ne hr hrp hrq hA hB s hrel
    obtain ⟨n,hn⟩ := h2 p q a b r w hp hq hpq hb hba hlo hhi htail hr hw hrp hrq hwp hwq hwr hdet
    exact hn ((floor_threshold hp.one_lt ha he.le hpa (2^n)).trans
      (floor_threshold hq.one_lt hb he.le hqb (2^n)).symm)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a000705.main := by
  intro h1 h2 m n hm hn hmn hgap
  obtain ⟨ε,he,hmε,hnε⟩ := shc_common_exponent m n hm hn hmn hgap
  apply ratio_of_unique_threshold hm.1 hn.1 hmn he hmε hnε
  intro p q a b hp hq hpq ha hb hpa hqb
  rcases lt_or_gt_of_ne hpq with hpq | hqp
  · exact ordered_exclusion h1 h2 hp hq hpq ha hb he hpa hqb
  · exact ordered_exclusion h1 h2 hq hp hqp hb ha he hqb hpa

theorem critical_exponent {p a : ℕ} (hp : 1 < p) (ha : 0 < a) :
    ∃ ε : ℝ, 0 < ε ∧ (p:ℝ)^ε=((a:ℝ)+1)/a := by
  let A := ((a:ℝ)+1)/a
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hA : 1<A := (lt_div_iff₀ ha').mpr (by linarith)
  have hP : 0<Real.log p := Real.log_pos (by exact_mod_cast hp)
  refine ⟨Real.log A/Real.log p, div_pos (Real.log_pos hA) hP, ?_⟩
  rw [Real.rpow_def_of_pos (by exact_mod_cast (show 0<p by omega))]
  have hcancel : Real.log p*(Real.log A/Real.log p)=Real.log A := by field_simp
  rw [hcancel,Real.exp_log (by linarith : 0<A)]

/-- For the weak maximizer convention, both arithmetic hypotheses are necessary as well. -/
theorem hypotheses_of_prime_ratios (root : type_of% @OMA.S_oeis_a000705.main) : H1 ∧ H2 := by
  constructor
  · intro p q a b r hp hq hpq hb hba hlo hhi htail hr hrp hrq hdiv hbound
    intro A B u v s i j k l X Y Z hrel hd hind hZ hZY hYX heq
    have ha : 0<a := by omega
    have hp' : 0<(p:ℚ) := by exact_mod_cast hp.pos
    have hq' : 0<(q:ℚ) := by exact_mod_cast hq.pos
    have hA : 0<((a:ℚ)+1)/a := by positivity
    have hB : 0<((b:ℚ)+1)/b := by positivity
    have hdet := (transformed_det_iff hp' hq' hA hB hd hrel).mp heq
    push_cast at hdet
    obtain ⟨ε,hε,hpε⟩ := critical_exponent hp.one_lt ha
    obtain ⟨η,hη,hqη⟩ := critical_exponent hq.one_lt hb
    have h1 := congrArg Real.log hpε
    have h2 := congrArg Real.log hqη
    rw [Real.log_rpow (by exact_mod_cast hp.pos)] at h1
    rw [Real.log_rpow (by exact_mod_cast hq.pos)] at h2
    rw [← h1,← h2] at hdet
    have hP := Real.log_pos (by exact_mod_cast hp.one_lt : 1 < (p:ℝ))
    have hQ := Real.log_pos (by exact_mod_cast hq.one_lt : 1 < (q:ℝ))
    have e : ε=η := by
      apply (mul_left_cancel₀ (mul_ne_zero hP.ne' hQ.ne') : _*(ε:ℝ)=_*η → _)
      linarith
    exact no_collision_of_solution root hp hq hpq.ne ha hb hε hpε (e ▸ hqη)
  · intro p q a b r w hp hq hpq hb hba hlo hhi htail hr hw hrp hrq hwp hwq hwr A B hfree
    have ha : 0<a := by omega
    obtain ⟨ε,hε,hpε⟩ := critical_exponent hp.one_lt ha
    obtain ⟨η,hη,hqη⟩ := critical_exponent hq.one_lt hb
    by_contra! hall
    have e : ε=η := dyadic_floor_injective hε.le hη.le (by
      intro n
      have h := (floor_threshold hp.one_lt ha hε.le hpε (2^n)).symm.trans
        ((hall n).trans (floor_threshold hq.one_lt hb hη.le hqη (2^n)))
      exact_mod_cast h)
    exact no_collision_of_solution root hp hq hpq.ne ha hb hε hpε (e ▸ hqη)


/-! ## Missing valuations and the initial segment -/


/-- At a given p-valuation a, the consecutive ratio p occurs exactly when p is the
smallest tying prime at its threshold. This uses the weak maximizer definition. -/
theorem ratio_at_valuation_iff {p a : ℕ} {ε : ℝ} (hp : p.Prime) (ha : 0 < a) (he : 0 < ε)
    (hpt : (p:ℝ)^ε=((a:ℝ)+1)/a) :
    (∃ m : ℕ, IsSHC m ∧ IsSHC (p*m) ∧ (p*m).factorization p=a ∧
      ∀ k, m < k → k < p*m → ¬IsSHC k) ↔
    ∀ q : ℕ, q.Prime → q < p → ∀ b : ℕ, 0 < b → (q:ℝ)^ε≠((b:ℝ)+1)/b := by
  constructor
  · rintro ⟨m,hm,hn,hval,hgap⟩ q hq hqp b hb hqt
    obtain ⟨δ,hδ,hmδ,hnδ⟩ := shc_common_exponent m (p*m) hm hn
      (lt_mul_of_one_lt_left hm.1 hp.one_lt) hgap
    have heq := (Real.rpow_right_inj (by exact_mod_cast hp.pos)
      (by exact_mod_cast hp.ne_one)).mp ((exponent_at_ratio hp hm.1 hδ hmδ hnδ hval).trans hpt.symm)
    subst δ
    obtain ⟨k,hkm,hkn,hks⟩ := smaller_tie_inserts hm.1 hp hq hqp hb he hmδ hnδ hqt
    exact hgap k hkm hkn hks
  · intro hsmall
    obtain ⟨N,hN,hNε,hfac⟩ := canonical_maximizer ε he
    obtain ⟨m,hm,hms,hNs,hgap⟩ := predecessor_of_least_tie hN hp ha he hNε hfac hpt hsmall
    have hval := (hfac p hp).trans (floor_at_tie ha hpt)
    exact ⟨m,hms,hm ▸ hNs,hm ▸ hval,hm ▸ hgap⟩

/-- The global assertion is equivalent to every valuation occurring for every prime ratio. -/
theorem prime_ratios_iff_all_valuations : (type_of% @OMA.S_oeis_a000705.main) ↔
    ∀ p a : ℕ, p.Prime → 0 < a → ∃ m : ℕ, IsSHC m ∧ IsSHC (p*m) ∧
      (p*m).factorization p=a ∧ ∀ k, m < k → k < p*m → ¬IsSHC k := by
  constructor
  · intro root p a hp ha
    obtain ⟨ε,he,hpt⟩ := critical_exponent hp.one_lt ha
    apply (ratio_at_valuation_iff hp ha he hpt).mpr
    intro q hq hqp b hb hqt
    exact no_collision_of_solution root hp hq hqp.ne' ha hb he hpt hqt
  · intro hall m n hm hn hmn hgap
    obtain ⟨ε,he,hmε,hnε⟩ := shc_common_exponent m n hm hn hmn hgap
    apply ratio_of_unique_threshold hm.1 hn.1 hmn he hmε hnε
    intro p q a b hp hq hpq ha hb hpt hqt
    rcases lt_or_gt_of_ne hpq with h | h
    · exact (ratio_at_valuation_iff hq hb he hqt).mp (hall q b hq hb) p hp h a ha hpt
    · exact (ratio_at_valuation_iff hp ha he hpt).mp (hall p a hp ha) q hq h b hb hqt


/-- A missed valuation b for a prime q bounded by 2^((2b+3)t) has a witness (p,a)
in a strictly smaller rectangle. -/
theorem missed_witness {q b t : ℕ} (hq : q.Prime) (hb : 0 < b) (hqle : q≤2^((2*b+3)*t))
    (hmiss : ¬∃ m : ℕ, IsSHC m ∧ IsSHC (q*m) ∧ (q*m).factorization q=b ∧
      ∀ k, m < k → k < q*m → ¬IsSHC k) :
    ∃ p : Fin (2^((2*b+1)*t)), ∃ a : Fin ((2*b+3)*(2*b+1)*t),
      ∃ ε : ℝ, 0 < ε ∧ p.val.Prime ∧ (p.val:ℝ)^ε=((a.val:ℝ)+1)/a.val ∧
        (q:ℝ)^ε=((b:ℝ)+1)/b := by
  obtain ⟨ε,he,hqt⟩ := critical_exponent hq.one_lt hb
  have no := mt (ratio_at_valuation_iff hq hb he hqt).mpr hmiss
  push Not at no
  obtain ⟨p,hp,hpq,a,ha,hpt⟩ := no
  obtain ⟨hba,-,hwin⟩ := necessary_power_window hp.pos hpq ha hb he hpt hqt
  have hright : q^(2*b+1) ≤ 2^((2*b+3)*(2*b+1)*t) := by
    calc q^(2*b+1) ≤ (2^((2*b+3)*t))^(2*b+1) := Nat.pow_le_pow_left hqle _
         _ = _ := by rw [←pow_mul]; congr 1; ring
  have hpa : 2^(2*a+1) < 2^((2*b+3)*(2*b+1)*t) :=
    (Nat.pow_le_pow_left hp.two_le _).trans_lt (hwin.trans_le hright)
  have hA : a < (2*b+3)*(2*b+1)*t := by
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpa
    omega
  have hP : p < 2^((2*b+1)*t) := by
    by_contra! hlow
    have hh := Nat.pow_le_pow_left hlow (2*b+3)
    rw [←pow_mul] at hh
    have hpow : p^(2*b+3) ≤ p^(2*a+1) :=
      Nat.pow_le_pow_right hp.pos (by omega)
    have same : ((2*b+1)*t)*(2*b+3)=(2*b+3)*(2*b+1)*t := by ring
    rw [same] at hh
    exact (hwin.trans_le hright).not_ge (hh.trans hpow)
  exact ⟨⟨p,hP⟩, ⟨a,hA⟩, ε, he, hp, hpt, hqt⟩

/-- For each fixed positive valuation b, the count of missing prime ratios up to
2^((2b+3)t) admits a power saving, with an explicit linear factor in t. -/
theorem missed_primes_count (b t : ℕ) (hb : 0 < b) :
    Nat.card {q : Fin (2^((2*b+3)*t)+1) // q.val.Prime ∧
      ¬∃ m : ℕ, IsSHC m ∧ IsSHC (q.val*m) ∧ (q.val*m).factorization q.val=b ∧
        ∀ k, m < k → k < q.val*m → ¬IsSHC k} ≤
      2^((2*b+1)*t)*((2*b+3)*(2*b+1)*t) := by
  classical
  let S := {q : Fin (2^((2*b+3)*t)+1) // q.val.Prime ∧
      ¬∃ m : ℕ, IsSHC m ∧ IsSHC (q.val*m) ∧ (q.val*m).factorization q.val=b ∧
        ∀ k, m < k → k < q.val*m → ¬IsSHC k}
  have w (q : S) := missed_witness (t:=t) q.property.1 hb (by have := q.val.isLt; omega) q.property.2
  choose p a ε hε hp hpt hqt using w
  let f (q : S) := (p q,a q)
  have inj : Function.Injective f := by
    intro x y h
    have hP : p x=p y := congrArg Prod.fst h
    have hA : a x=a y := congrArg Prod.snd h
    have h1 := hpt x
    rw [hP,hA] at h1
    have e := (Real.rpow_right_inj (by exact_mod_cast (hp y).pos)
      (by exact_mod_cast (hp y).ne_one)).mp (h1.trans (hpt y).symm)
    have h2 := hqt x
    rw [e] at h2
    have hxy : (x.val.val:ℝ)=(y.val.val:ℝ) := (Real.rpow_left_inj (Nat.cast_nonneg _) (Nat.cast_nonneg _) (hε y).ne').mp (h2.trans (hqt y).symm)
    apply Subtype.ext
    apply Fin.ext
    exact_mod_cast hxy
  simpa [S] using Nat.card_le_card_of_injective f inj


/-- Primality up to 4096 can be certified with one gcd above 64. -/
theorem primesLE_threshold_sieve (N : ℕ) (hN : N≤4096) :
    Nat.primesLE N = (Finset.range (N+1)).filter (fun p =>
      if p≤64 then p.Prime else Nat.gcd p 117288381359406970983270=1) := by
  have wheel : primorial 64=117288381359406970983270 := by decide +kernel
  ext p
  simp only [Nat.mem_primesLE,Finset.mem_filter,Finset.mem_range]
  by_cases hsmall : p≤64
  · simp [hsmall,Nat.lt_succ_iff]
  rw [if_neg hsmall,←wheel]
  have iff' (hpN : p≤N) : p.Prime ↔ p.Coprime (primorial 64) := by
    constructor
    · intro hp
      apply hp.coprime_iff_not_dvd.mpr
      intro hd
      have hmem := Nat.mem_primeFactors.mpr ⟨hp,hd,primorial_ne_zero _⟩
      rw [primeFactors_primorial] at hmem
      exact hsmall (Nat.mem_primesLE.mp hmem).1
    · intro cop
      by_contra hp
      have hmin := Nat.minFac_prime (show p≠1 by omega)
      have sq := Nat.minFac_sq_le_self (show 0 < p by omega) hp
      have hi : p.minFac≤64 := by nlinarith only [sq,hpN,hN]
      have hmem : p.minFac ∈ (primorial 64).primeFactors := by
        rw [primeFactors_primorial]
        exact Nat.mem_primesLE.mpr ⟨hi,hmin⟩
      exact hmin.ne_one (Nat.eq_one_of_dvd_coprimes cop (Nat.minFac_dvd _) (Nat.mem_primeFactors.mp hmem).2.1)
  simpa only [Nat.lt_succ_iff] using and_congr_right iff'

theorem threshold_sum_exact :
    (Finset.univ.sum (fun i : Fin 16 =>
      (Nat.primesLE (((i.val+2)^12)/((i.val+1)^12))).card))=633 := by
  have bounds : ∀ i : Fin 16, ((i.val+2)^12)/((i.val+1)^12)≤4096 := by decide +kernel
  calc
    _ = Finset.univ.sum (fun i : Fin 16 =>
      ((Finset.range ((((i.val+2)^12)/((i.val+1)^12))+1)).filter (fun p =>
        if p≤64 then p.Prime else Nat.gcd p 117288381359406970983270=1)).card) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [primesLE_threshold_sieve _ (bounds i)]
    _ = 633 := by decide +kernel


/-- Thresholds at exponents at least 1/12 are unique, with arbitrary second prime. -/
theorem unique_above_cut {ε : ℝ} (he : 0 < ε) (hcut : 1≤ε*12) :
    ∀ p q a b : ℕ, p.Prime → q.Prime → p≠q → 0 < a → 0 < b →
      (p:ℝ)^ε=((a:ℝ)+1)/a → (q:ℝ)^ε≠((b:ℝ)+1)/b := by
  have ordered {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
      (ha : 0 < a) (hb : 0 < b) (hpt : (p:ℝ)^ε=((a:ℝ)+1)/a)
      (hqt : (q:ℝ)^ε=((b:ℝ)+1)/b) : False := by
    have hba := (necessary_power_window hp.pos hpq ha hb he hpt hqt).1
    apply finite_range hp.two_le hq.one_lt hb hba _ hpt hqt
    by_contra! h
    have hh := (slope_comparison hp.one_lt ha hpt 1 12).2.mp (by simpa using h)
    exact (not_lt_of_ge hcut) (by exact_mod_cast hh)
  intro p q a b hp hq hpq ha hb hpt hqt
  rcases lt_or_gt_of_ne hpq with h | h
  · exact ordered hp hq h ha hb hpt hqt
  · exact ordered hq hp h hb ha hqt hpt

theorem threshold_valuation_bound {p a : ℕ} (hp : 2≤p) (ha : 0 < a) (hwin : p*a^12 ≤ (a+1)^12) : a≤16 := by
  have haR : 0 < (a:ℝ) := by exact_mod_cast ha
  by_contra! hlarge
  have hc : ((a:ℝ)+1)/a ≤ 18/17 := by
    rw [div_le_div_iff₀ haR (by norm_num)]
    have ha17 : (17:ℝ) ≤ a := by exact_mod_cast hlarge
    linarith
  have hpow := pow_le_pow_left₀ (by positivity) hc 12
  rw [div_pow] at hpow
  have hwin' : (p:ℝ)*(a:ℝ)^12 ≤ ((a:ℝ)+1)^12 := by exact_mod_cast hwin
  have hp' : (p:ℝ) ≤ ((a:ℝ)+1)^12/(a:ℝ)^12 :=
    (le_div_iff₀ (pow_pos haR _)).mpr hwin'
  have hc' : (18/17:ℝ)^12 < 2 := by norm_num
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp
  linarith

/-- There is an initial segment containing exactly 633 distinct consecutive SHC
transitions, and every transition in that segment has prime ratio. -/
theorem first_633_prime_ratios :
    ∃ U : ℕ, IsSHC U ∧
      Nat.card {n : Fin (U+1) // IsSHC n.val ∧
        ∃ m : ℕ, IsSHC m ∧ m < n.val ∧ ∀ k : ℕ, m < k → k < n.val → ¬IsSHC k} = 633 ∧
      ∀ m n : ℕ, IsSHC m → IsSHC n → m < n → m < U →
        (∀ k : ℕ, m < k → k < n → ¬IsSHC k) → ∃ p : ℕ, p.Prime ∧ n=p*m := by
  classical
  let δ : ℝ := 1/12
  have hδ : 0 < δ := by norm_num [δ]
  obtain ⟨U,hU,hUδ,hUf⟩ := canonical_maximizer δ hδ
  refine ⟨U,⟨hU,δ,hδ,hUδ⟩,?_,?_⟩
  · let F (i : Fin 16) := Nat.primesLE (((i.val+2)^12)/((i.val+1)^12))
    let S := (i : Fin 16) × ↥(F i)
    have card : Nat.card S=633 := by
      change Nat.card ((i : Fin 16) × ↥(F i))=633
      rw [Nat.card_sigma]
      simp only [Nat.card_eq_fintype_card,Fintype.card_coe]
      change (Finset.univ.sum (fun i : Fin 16 => (Nat.primesLE (((i.val+2)^12)/((i.val+1)^12))).card))=633
      exact threshold_sum_exact
    have endpoints (x : S) : ∃ m n : ℕ, IsSHC m ∧ IsSHC n ∧ m < n ∧ n ≤ U ∧
        n=x.2.val*m ∧ n.factorization x.2.val=x.1.val+1 ∧
          ∀ k : ℕ, m < k → k < n → ¬IsSHC k := by
      let p := x.2.val
      let a := x.1.val+1
      have cond := Nat.mem_primesLE.mp x.2.property
      have hp : p.Prime := cond.2
      have ha : 0 < a := by dsimp [a]; omega
      have guard : p*a^12 ≤ (a+1)^12 := by
        apply (Nat.le_div_iff_mul_le (pow_pos ha 12)).mp
        exact cond.1
      obtain ⟨ε,he,hpt⟩ := critical_exponent hp.one_lt ha
      have cut : 1≤ε*12 := by
        by_contra! small
        have h := (slope_comparison hp.one_lt ha hpt 1 12).2.mpr (by exact_mod_cast small)
        simpa using (not_lt_of_ge guard) (by simpa using h)
      have hδε : δ≤ε := by dsimp [δ]; linarith
      obtain ⟨n,hn,hnε,hnf⟩ := canonical_maximizer ε he
      have hbound : n≤U := by
        rcases lt_or_eq_of_le hδε with h | h
        · by_contra! larger
          exact h.not_ge (supports_order hU hn larger hUδ hnε)
        · exact Nat.le_of_dvd hU (best_dvd_canonical hU hn hδ (h ▸ hnε) hUf)
      have unique := unique_above_cut he cut
      obtain ⟨m,hm,hms,hns,hgap⟩ := predecessor_of_least_tie hn hp ha he hnε hnf hpt
        (fun q hq hqp b hb => unique p q a b hp hq hqp.ne' ha hb hpt)
      exact ⟨m,n,hms,hns,hm ▸ lt_mul_of_one_lt_left hms.1 hp.one_lt,hbound,hm,
        (hnf p hp).trans (floor_at_tie ha hpt),hgap⟩
    choose m n hm hn hmn hle heq hval hgap using endpoints
    let f (x : S) : {n : Fin (U+1) // IsSHC n.val ∧
      ∃ m : ℕ, IsSHC m ∧ m < n.val ∧ ∀ k : ℕ, m < k → k < n.val → ¬IsSHC k} :=
      ⟨⟨n x,by have := hle x; omega⟩,hn x,m x,hm x,hmn x,hgap x⟩
    have inj : Function.Injective f := by
      intro x y e
      have eq : n x=n y := congrArg (fun z => z.val.val) e
      have meq : m x=m y := by
        rcases lt_trichotomy (m x) (m y) with h | h | h
        · exact (hgap x _ h (eq ▸ hmn y) (hm y)).elim
        · exact h
        · exact (hgap y _ h (eq ▸ hmn x) (hm x)).elim
      have pxeq := heq x
      rw [eq,meq,heq y] at pxeq
      have peq : x.2.val=y.2.val := Nat.eq_of_mul_eq_mul_right (hm y).1 pxeq.symm
      have v := hval x
      rw [eq,peq,hval y] at v
      have ieq : x.1=y.1 := Fin.ext (by omega)
      obtain ⟨i,p⟩ := x
      obtain ⟨j,q⟩ := y
      change i=j at ieq
      subst j
      exact congrArg (Sigma.mk i) (Subtype.ext peq)
    have surj : Function.Surjective f := by
      intro y
      obtain ⟨hyn,m₀,hm₀,hmn₀,hgap₀⟩ := y.property
      obtain ⟨ε,he,hmε,hyε⟩ := shc_common_exponent m₀ y.val.val hm₀ hyn hmn₀ hgap₀
      have mu : m₀ < U := hmn₀.trans_le (by have := y.val.isLt; omega)
      have hδε := supports_order hm₀.1 hU mu hmε hUδ
      have ce : 1≤ε*12 := by dsimp [δ] at hδε; linarith
      have uniq := unique_above_cut he ce
      obtain ⟨p,hp,hy⟩ := ratio_of_unique_threshold hm₀.1 hyn.1 hmn₀ he hmε hyε uniq
      let a := y.val.val.factorization p
      have ha : 0 < a := hp.factorization_pos_of_dvd (Nat.ne_of_gt (show 0 < y.val.val from hyn.1)) ⟨m₀,hy⟩
      have hpt := exponent_at_ratio hp hm₀.1 he hmε (hy ▸ hyε) (show (p*m₀).factorization p=a from hy ▸ rfl)
      have guard : p*a^12 ≤ (a+1)^12 := by
        by_contra! h
        have hh := (slope_comparison hp.one_lt ha hpt 1 12).2.mp (by simpa using h)
        exact ce.not_gt (by exact_mod_cast hh)
      have size : a ≤ 16 := threshold_valuation_bound hp.two_le ha guard
      let i : Fin 16 := ⟨a-1,by omega⟩
      have hi : i.val+1=a := by dsimp [i]; omega
      have hi2 : i.val+2=a+1 := by omega
      have mem : p∈F i := by
        apply Nat.mem_primesLE.mpr
        refine ⟨?_,hp⟩
        rw [hi2,hi]
        exact (Nat.le_div_iff_mul_le (pow_pos ha 12)).mpr guard
      let x : S := ⟨i,⟨p,mem⟩⟩
      have xv : (n x).factorization p=a := (hval x).trans hi
      have xp : n x=p*m x := heq x
      obtain ⟨η,hη,hmη,hnη⟩ := shc_common_exponent (m x) (n x) (hm x) (hn x) (hmn x) (hgap x)
      have hpt' := exponent_at_ratio hp (hm x).1 hη hmη (xp ▸ hnη) (xp ▸ xv)
      have eqprice : η=ε := (Real.rpow_right_inj (by exact_mod_cast hp.pos)
        (by exact_mod_cast hp.ne_one)).mp (hpt'.trans hpt.symm)
      have nxε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ (((n x).divisors.card : ℝ) / (((n x) : ℕ) : ℝ)^ε)) := eqprice ▸ hnη
      have eqn : n x=y.val.val := by
        apply Nat.factorization_inj (Nat.ne_of_gt (show 0 < n x from (hn x).1)) (Nat.ne_of_gt (show 0 < y.val.val from hyn.1))
        ext q
        by_cases eq : q=p
        · subst q; exact xv
        have norise {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
            (huε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((u.divisors.card : ℝ) / (u : ℝ)^ε))) (hvε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((v.divisors.card : ℝ) / (v : ℝ)^ε))) (hr : u.factorization q < v.factorization q) : False := by
          have hq := prime_of_rise hr
          apply uniq p q a (u.factorization q+1) hp hq (Ne.symm eq) ha (by omega) hpt
          push_cast
          convert (rise hq hu hv he huε hvε hr).2 using 2 <;> ring
        exact le_antisymm (le_of_not_gt (norise hyn.1 (hn x).1 hyε nxε))
          (le_of_not_gt (norise (hn x).1 hyn.1 nxε hyε))
      exact ⟨x,Subtype.ext (Fin.ext eqn)⟩
    exact (Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)).symm.trans card
  · intro m n hm hn hmn hmU hgap
    obtain ⟨ε,he,hmε,hnε⟩ := shc_common_exponent m n hm hn hmn hgap
    have hd := supports_order hm.1 hU hmU hmε hUδ
    have hc : 1≤ε*12 := by dsimp [δ] at hd; linarith
    exact ratio_of_unique_threshold hm.1 hn.1 hmn he hmε hnε (unique_above_cut he hc)


/-- Below exponent 1/12 every maximizer contains all primes through 4095. -/
theorem small_exponent_primorial {m : ℕ} {ε : ℝ} (hm : 0 < m)
    (he : 0 < ε) (hcut : ε*12 < 1) (hmε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((m.divisors.card : ℝ) / (m : ℝ)^ε))) : primorial 4095 ∣ m := by
  classical
  unfold primorial
  apply Finset.prod_primes_dvd _ (fun p hp => (Finset.mem_filter.mp hp).2.prime)
  · intro p h
    obtain ⟨hr,hp⟩ := Finset.mem_filter.mp h
    have hbound : p < 4096 := Finset.mem_range.mp hr
    by_contra hnd
    have hk := (div_le_one (score_pos hm ε)).mpr (hmε (p*m) (Nat.mul_pos hp.pos hm))
    rw [score_step hp hm, Nat.factorization_eq_zero_of_not_dvd hnd] at hk
    norm_num at hk
    have hpos : 0 < (p:ℝ)^ε := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
    have h2 : 2≤(p:ℝ)^ε := by
      apply (div_le_one hpos).mp
      simpa [div_eq_mul_inv] using hk
    have hbig := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) h2 12
    rw [←Real.rpow_mul_natCast (Nat.cast_nonneg p) ε] at hbig
    have hlt := Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hp.one_lt : 1 < (p:ℝ)) hcut
    rw [Real.rpow_one] at hlt
    norm_num at hbig
    have hp' : (p:ℝ) < 4096 := by exact_mod_cast hbound
    linarith

/-- A concrete initial range for the original, weak-SHC conjecture. More generally,
failure of divisibility by the primorial already suffices. -/
theorem prime_ratio_before_primorial {m n : ℕ} (hm : IsSHC m) (hn : IsSHC n) (hmn : m < n)
    (hgap : ∀ k : ℕ, m < k → k < n → ¬IsSHC k) (missing : ¬primorial 4095 ∣ m) :
    ∃ p : ℕ, p.Prime ∧ n=p*m := by
  obtain ⟨ε,he,hmε,hnε⟩ := shc_common_exponent m n hm hn hmn hgap
  have hcut : 1≤ε*12 := le_of_not_gt (fun h => missing (small_exponent_primorial hm.1 he h hmε))
  apply ratio_of_unique_threshold hm.1 hn.1 hmn he hmε hnε
  have exclude {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
      (ha : 0 < a) (hb : 0 < b) (hpt : (p:ℝ)^ε=((a:ℝ)+1)/a)
      (hqt : (q:ℝ)^ε=((b:ℝ)+1)/b) : False := by
    have hba := (necessary_power_window hp.pos hpq ha hb he hpt hqt).1
    apply finite_range hp.two_le hq.one_lt hb hba _ hpt hqt
    by_contra! h
    have hh := (slope_comparison hp.one_lt ha hpt 1 12).2.mp (by simpa using h)
    exact (not_lt_of_ge hcut) (by exact_mod_cast hh)
  intro p q a b hp hq hpq ha hb hpt hqt
  rcases lt_or_gt_of_ne hpq with h | h
  · exact exclude hp hq h ha hb hpt hqt
  · exact exclude hq hp h hb ha hqt hpt

theorem prime_ratio_initial_segment {m n : ℕ} (hm : IsSHC m) (hn : IsSHC n) (hmn : m < n)
    (hgap : ∀ k : ℕ, m < k → k < n → ¬IsSHC k) (low : m < primorial 4095) :
    ∃ p : ℕ, p.Prime ∧ n=p*m :=
  prime_ratio_before_primorial hm hn hmn hgap (fun hd => low.not_ge (Nat.le_of_dvd hm.1 hd))


/-- Every collision produces an adjacent pair with quotient q/p for two distinct
primes. Take the two least tying primes and divide the canonical maximum by each. -/
theorem fraction_of_collision {ε : ℝ} (he : 0 < ε) {p₀ q₀ a₀ b₀ : ℕ}
    (hp₀ : p₀.Prime) (hq₀ : q₀.Prime) (hneq : p₀≠q₀) (ha₀ : 0 < a₀) (hb₀ : 0 < b₀)
    (hpt₀ : (p₀:ℝ)^ε=((a₀:ℝ)+1)/a₀) (hqt₀ : (q₀:ℝ)^ε=((b₀:ℝ)+1)/b₀) :
    ∃ p q m n : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ IsSHC m ∧ IsSHC n ∧ m < n ∧
      (∀ k : ℕ, m < k → k < n → ¬IsSHC k) ∧ p*n=q*m := by
  classical
  let tie (r : ℕ) := r.Prime ∧ ∃ a : ℕ, 0 < a ∧ (r:ℝ)^ε=((a:ℝ)+1)/a
  have t₁ : ∃ r, tie r := ⟨p₀,hp₀,a₀,ha₀,hpt₀⟩
  let p := Nat.find t₁
  obtain ⟨hp,a,ha,hpt⟩ := Nat.find_spec t₁
  have t₂ : ∃ r, tie r ∧ r≠p := by
    by_cases h : p₀=p
    · exact ⟨q₀,⟨hq₀,b₀,hb₀,hqt₀⟩,h ▸ hneq.symm⟩
    · exact ⟨p₀,⟨hp₀,a₀,ha₀,hpt₀⟩,h⟩
  let q := Nat.find t₂
  obtain ⟨⟨hq,b,hb,hqt⟩,hqp⟩ := Nat.find_spec t₂
  have hpq : p < q := lt_of_le_of_ne (Nat.find_min' t₁ (Nat.find_spec t₂).1) hqp.symm
  obtain ⟨N,hN,hNε,hfac⟩ := canonical_maximizer ε he
  obtain ⟨m,hm,hmN,hmε⟩ := lower_at_tie hN hq hb hNε ((hfac q hq).trans (floor_at_tie hb hqt)) hqt
  obtain ⟨n,hn,hnN,hnε⟩ := lower_at_tie hN hp ha hNε ((hfac p hp).trans (floor_at_tie ha hpt)) hpt
  change p.Prime at hp
  change q.Prime at hq
  change N=p*n at hnN
  change N=q*m at hmN
  have balance : p*n=q*m := hnN.symm.trans hmN
  have hmn : m < n := by
    have h := Nat.mul_lt_mul_of_pos_right hpq hm
    rw [←balance] at h
    exact Nat.lt_of_mul_lt_mul_left h
  refine ⟨p,q,m,n,hp,hq,hpq,⟨hm,ε,he,hmε⟩,⟨hn,ε,he,hnε⟩,hmn,?_,balance⟩
  intro k hmk hkn hks
  have hkε := between_best hm hmk hkn hmε hnε hks
  obtain ⟨d,hd⟩ := best_dvd_canonical hN hks.1 he hkε hfac
  have hdpos := Nat.pos_of_mul_pos_left (hd ▸ hN)
  have pd : p < d := by
    by_contra! h
    have h1 := Nat.mul_le_mul_left k h
    have h2 := Nat.mul_lt_mul_of_pos_right hkn hp.pos
    nlinarith only [h1,h2,hd,hnN]
  have dq : d < q := by
    by_contra! h
    have h1 := Nat.mul_le_mul_left k h
    have h2 := Nat.mul_lt_mul_of_pos_right hmk hq.pos
    nlinarith only [h1,h2,hd,hmN]
  have exponent (r : ℕ) (hr : r.Prime) (dr : r ∣ d) : r=p ∧ d.factorization r=1 := by
    have v := hr.factorization_pos_of_dvd hdpos.ne' dr
    have addv : N.factorization r=k.factorization r+d.factorization r := by
      rw [hd,Nat.factorization_mul (Nat.ne_of_gt (show 0 < k from hks.1)) hdpos.ne',Finsupp.add_apply]
    have hlt : k.factorization r < N.factorization r := by omega
    obtain ⟨inc,crit⟩ := rise hr hks.1 hN he hkε hNε hlt
    have rt : tie r := by
      refine ⟨hr,k.factorization r+1,by omega,?_⟩
      push_cast; convert crit using 2 <;> ring
    have eq : r=p := by
      by_contra h
      exact (Nat.find_min t₂ ((Nat.le_of_dvd hdpos dr).trans_lt dq)) ⟨rt,h⟩
    exact ⟨eq,by omega⟩
  obtain ⟨r,hr,dr⟩ := Nat.exists_prime_and_dvd (by have := hp.one_lt; omega : d≠1)
  obtain ⟨hid,vr₀⟩ := exponent r hr dr
  have vr : d.factorization p=1 := hid ▸ vr₀
  have dEq : d=p := Nat.factorization_inj hdpos.ne' hp.ne_zero (by
    ext s
    by_cases e : s=p
    · subst s; rw [vr,hp.factorization_self]
    · by_cases hsp : s.Prime
      · have hs : ¬s∣d := fun ds => e (exponent s hsp ds).1
        rw [Nat.factorization_eq_zero_of_not_dvd hs,hp.factorization,Finsupp.single_eq_of_ne e]
      · simp [Nat.factorization_eq_zero_of_not_prime _ hsp])
  omega

/-- To refute the root it is necessary and sufficient to find an adjacent
fractional prime ratio. -/
theorem failure_iff_fraction : (¬type_of% @OMA.S_oeis_a000705.main) ↔
    ∃ p q m n : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ IsSHC m ∧ IsSHC n ∧ m < n ∧
      (∀ k : ℕ, m < k → k < n → ¬IsSHC k) ∧ p*n=q*m := by
  constructor
  · intro h
    push Not at h
    obtain ⟨m,n,hm,hn,hmn,hgap,hbad⟩ := h
    obtain ⟨ε,he,hmε,hnε⟩ := shc_common_exponent m n hm hn hmn hgap
    have no : ¬∃ p : ℕ, p.Prime ∧ n=p*m := by
      rintro ⟨p,hp,hp'⟩
      exact hbad p hp hp'
    have hh := mt (ratio_of_unique_threshold hm.1 hn.1 hmn he hmε hnε) no
    push Not at hh
    obtain ⟨p,q,a,b,hp,hq,hneq,ha,hb,hpt,hqt⟩ := hh
    exact fraction_of_collision he hp hq hneq ha hb hpt hqt
  · rintro ⟨p,q,m,n,hp,hq,hpq,hm,hn,hmn,hgap,eq⟩ root
    obtain ⟨r,hr,rfl⟩ := root m n hm hn hmn hgap
    have eq' : p*r=q := Nat.eq_of_mul_eq_mul_right hm.1 (by simpa [Nat.mul_assoc] using eq)
    have dp : p∣q := ⟨r,eq'.symm⟩
    exact hpq.ne (((Nat.dvd_prime hq).mp dp).resolve_left hp.ne_one)


/-! ## Density among all consecutive weak maximizers -/


open Filter
open scoped Topology

/-- Among superior highly composite integers up to N, the proportion whose predecessor
has a nonprime ratio tends to zero. The maximizers here allow ties on both sides. -/
theorem prime_ratio_density_one :
    Tendsto (fun N : ℕ =>
      (Nat.card {n : Fin (N+1) // IsSHC n.val ∧ ∃ m : ℕ, IsSHC m ∧ m < n.val ∧
        (∀ k : ℕ, m < k → k < n.val → ¬IsSHC k) ∧
        ¬∃ p : ℕ, p.Prime ∧ n.val = p*m} : ℝ) /
      (Nat.card {n : Fin (N+1) // IsSHC n.val} : ℝ)) atTop (𝓝 0) := by
  classical
  let price (t : ℕ) : ℝ := 1/(8*((t:ℝ)+1))
  have pos (t : ℕ) : 0 < price t := by dsimp [price]; positivity
  have cut (t : ℕ) : price t*(8*((t+1:ℕ):ℝ))=1 := by
    dsimp [price]; push_cast; field_simp
  choose U hU hbest hfac using fun t : ℕ => canonical_maximizer (price t) (pos t)
  have mono : Monotone U := by
    intro i j hij
    rcases lt_or_eq_of_le hij with h | rfl
    · by_contra! hij'
      have rel := supports_order (hU j) (hU i) hij' (hbest j) (hbest i)
      have ht : price j < price i := by
        dsimp [price]
        apply one_div_lt_one_div_of_lt (by positivity)
        have ij : (i:ℝ) < j := by exact_mod_cast h
        linarith
      exact ht.not_ge rel
    · exact le_rfl
  have unbounded (N : ℕ) : ∃ t : ℕ, N≤U t := by
    obtain ⟨q,hN,hq⟩ := Nat.exists_infinite_primes (N+1)
    obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt q (by decide : 1 < (2:ℕ))
    have hqb : q ≤ 2^(8*(t+1)) := ht.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨ε,n,he,hqt,hn,hnε,hqv,-⟩ := prime_endpoint q hq
    have htcut := first_threshold_cut hq he hqt hqb
    have hpe : price t≤ε := (mul_le_mul_iff_left₀ (by positivity : 0 < 8*((t+1:ℕ):ℝ))).mp
      ((cut t).le.trans htcut)
    have hnu : n≤U t := by
      rcases lt_or_eq_of_le hpe with h | h
      · by_contra! larger
        exact h.not_ge (supports_order (hU t) hn larger (hbest t) hnε)
      · exact Nat.le_of_dvd (hU t) (best_dvd_canonical (hU t) hn (pos t) (h ▸ hnε) (hfac t))
    have hdn : q ∣ n := (hq.dvd_iff_one_le_factorization hn.ne').mpr (by omega)
    exact ⟨t,(by omega : N≤q).trans ((Nat.le_of_dvd hn hdn).trans hnu)⟩
  let τ (N : ℕ) := Nat.find (unbounded N)
  have cover (N : ℕ) : N≤U (τ N) := Nat.find_spec (unbounded N)
  have htend : Tendsto τ atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    filter_upwards [eventually_ge_atTop (U j+1)] with N hN
    by_contra! h
    have h1 := mono h.le
    have h2 := cover N
    omega
  let bad (N : ℕ) := {n : Fin (N+1) // IsSHC n.val ∧ ∃ m : ℕ, IsSHC m ∧ m < n.val ∧
      (∀ k : ℕ, m < k → k < n.val → ¬IsSHC k) ∧ ¬∃ p : ℕ, p.Prime ∧ n.val = p*m}
  let allSHC (N : ℕ) := {n : Fin (N+1) // IsSHC n.val}
  have upper (N : ℕ) : Nat.card (bad N) ≤
      2^(5*(τ N+1))*(16*(τ N+1))*2^(256+2*(τ N+1)) := by
    let t := τ N+1
    let pool := {n : Fin (N+1) // ∃ m : ℕ, 0 < m ∧ m < n.val ∧
      (¬∃ p : ℕ, p.Prime ∧ n.val=p*m) ∧ ∃ ε : ℝ, 0 < ε ∧ 1≤ε*(8*(t:ℝ)) ∧
      (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((m.divisors.card : ℝ) / (m : ℝ)^ε)) ∧ (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((n.val.divisors.card : ℝ) / (n.val : ℝ)^ε))}
    have f (x : bad N) : ∃ m : ℕ, 0 < m ∧ m < x.val.val ∧
        (¬∃ p : ℕ, p.Prime ∧ x.val.val=p*m) ∧ ∃ ε : ℝ, 0 < ε ∧ 1≤ε*(8*(t:ℝ)) ∧
        (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((m.divisors.card : ℝ) / (m : ℝ)^ε)) ∧ (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((x.val.val.divisors.card : ℝ) / (x.val.val : ℝ)^ε)) := by
      obtain ⟨hn,m,hm,hmn,hgap,hbad⟩ := x.property
      obtain ⟨ε,he,hmε,hnε⟩ := shc_common_exponent m x.val.val hm hn hmn hgap
      have hmu : m < U (τ N) := hmn.trans_le ((by have := x.val.isLt; omega : x.val.val≤N).trans (cover N))
      have pricele := supports_order hm.1 (hU _) hmu hmε (hbest _)
      have hcc := mul_le_mul_of_nonneg_right pricele (by positivity : 0≤8*(t:ℝ))
      exact ⟨m,hm.1,hmn,hbad,ε,he,(cut _).symm.le.trans hcc,hmε,hnε⟩
    let g (x : bad N) : pool := ⟨x.val,f x⟩
    exact (Nat.card_le_card_of_injective g (fun x y heq => Subtype.ext (congrArg (fun z : pool => z.val) heq))).trans
      (exceptional_transitions N t)
  have lower (N : ℕ) (hn : 1≤τ N) : Nat.primeCounting (2^(8*τ N)) ≤ Nat.card (allSHC N) := by
    have hprev : U (τ N-1)≤N := by
      by_contra! h
      exact Nat.find_min (unbounded N) (show τ N-1 < τ N by omega) h.le
    have h := prefix_population (hU (τ N-1)) (pos _) (cut _) (hbest _) (hfac _) hprev
    simpa [Nat.sub_add_cancel hn,allSHC] using h
  change Tendsto (fun N : ℕ => (Nat.card (bad N):ℝ)/(Nat.card (allSHC N):ℝ)) atTop (𝓝 0)
  apply squeeze_zero' _ _ (CountingLimits.bound_tends_to_zero.comp htend)
  · exact .of_forall (fun _ => by positivity)
  filter_upwards [(tendsto_atTop.mp htend 1)] with N hN
  have hu := upper N
  have hl := lower N hN
  have hcount : 0 < Nat.primeCounting (2^(8*τ N)) := by
    have hh := CountingLimits.dyadic_prime_lower (k:=8*τ N) (by omega)
    by_contra! h
    have zz : Nat.primeCounting (2^(8*τ N))=0 := by omega
    rw [zz] at hh
    simp at hh
    exact (pow_pos (by norm_num : (0:ℝ) < 2) _).not_ge hh
  dsimp only [Function.comp_apply]
  exact div_le_div₀ (by positivity) (by exact_mod_cast hu) (by exact_mod_cast hcount)
    (by exact_mod_cast hl)


end OMA.R_oeis_a000705_R2
