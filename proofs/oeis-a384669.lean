import OMAStatements.S_oeis_a384669

namespace OMA.P_oeis_a384669

open OMA.S_oeis_a384669

/-! ### Part 1: The first 25 primes and the symbolic primorial `P` -/

private def primes25 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
   53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private def p25 (i : ℕ) : ℕ := primes25.getD i 0

private noncomputable def pr (i : ℕ) : ℕ := Nat.nth Nat.Prime i

private lemma pr_prime (i : ℕ) : (pr i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOf_prime i

private lemma pr_strictMono : StrictMono pr :=
  Nat.nth_strictMono Nat.infinite_setOf_prime

private lemma pr_injective : Function.Injective pr := pr_strictMono.injective

private lemma pr_ge_id (i : ℕ) : i ≤ pr i := pr_strictMono.id_le i

private lemma primes25_spec :
    ∀ n < 98, n.Prime ↔ n ∈ primes25 := by decide +kernel

private lemma primes25_sorted : primes25.Pairwise (· < ·) := by decide +kernel

private lemma primes25_len : primes25.length = 25 := by decide +kernel

private lemma primes25_lt_98 : ∀ i : Fin 25, primes25.getD i.1 0 < 98 := by decide +kernel

private lemma primes25_mem (i : Fin 25) : primes25.getD i.1 0 ∈ primes25 := by
  have hi : i.1 < primes25.length := by rw [primes25_len]; exact i.2
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

private lemma primes25_strictMono {i j : ℕ} (hi : i < 25) (hj : j < 25) (hij : i < j) :
    p25 i < p25 j := by
  have hi' : i < primes25.length := by rw [primes25_len]; exact hi
  have hj' : j < primes25.length := by rw [primes25_len]; exact hj
  simp only [p25, List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj']
  exact List.pairwise_iff_getElem.mp primes25_sorted i j hi' hj' hij

private lemma pr_eq_p25 : ∀ i < 25, pr i = p25 i := by
  intro i hi
  have hpi : (p25 i).Prime :=
    (primes25_spec (p25 i) (primes25_lt_98 ⟨i, hi⟩)).mpr (primes25_mem ⟨i, hi⟩)
  have hcnt : Nat.count Nat.Prime (p25 i) = i := by
    rw [Nat.count_eq_card_filter_range]
    have hset : (Finset.range (p25 i)).filter Nat.Prime = (Finset.range i).image p25 := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hxlt, hxp⟩
        have hx98 : x < 98 := lt_trans hxlt (primes25_lt_98 ⟨i, hi⟩)
        have hxmem : x ∈ primes25 := (primes25_spec x hx98).mp hxp
        rcases List.mem_iff_getElem.mp hxmem with ⟨j, hjlen, rfl⟩
        have hj25 : j < 25 := by rwa [primes25_len] at hjlen
        have hxj : p25 j = primes25[j] := by unfold p25; exact List.getD_eq_getElem _ _ hjlen
        refine ⟨j, ?_, hxj⟩
        by_contra hge
        push_neg at hge
        rcases eq_or_lt_of_le hge with rfl | hlt
        · omega
        · have := primes25_strictMono hi hj25 hlt
          omega
      · rintro ⟨j, hji, rfl⟩
        have hj25 : j < 25 := lt_trans hji hi
        exact ⟨primes25_strictMono hj25 hi hji,
          (primes25_spec (p25 j) (primes25_lt_98 ⟨j, hj25⟩)).mpr (primes25_mem ⟨j, hj25⟩)⟩
    rw [hset, Finset.card_image_of_injOn]
    · simp
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_range] at ha hb
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ne_of_lt (primes25_strictMono (lt_trans ha hi) (lt_trans hb hi) hlt) hab
      · exact ne_of_gt (primes25_strictMono (lt_trans hb hi) (lt_trans ha hi) hgt) hab
  have hnth : pr (Nat.count Nat.Prime (p25 i)) = p25 i := Nat.nth_count hpi
  rwa [hcnt] at hnth

private lemma pr_ge_79 {i : ℕ} (hi : 21 ≤ i) : 79 ≤ pr i := by
  have h21 : pr 21 = 79 := by rw [pr_eq_p25 21 (by omega)]; decide
  calc 79 = pr 21 := h21.symm
    _ ≤ pr i := pr_strictMono.monotone hi

/-! ### Part 2: Exponents `eA`, `eC`, `aOpt`, and weight function `wt` -/

private def eAList : List ℕ :=
  [11, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0]

private def eCList : List ℕ :=
  [8, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0]

private def aOptList : List ℕ :=
  [8, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0]

private def eA (i : ℕ) : ℕ := eAList.getD i 0
private def eC (i : ℕ) : ℕ := eCList.getD i 0
private def aOpt (i : ℕ) : ℕ := aOptList.getD i 0

private noncomputable def M_A : ℕ := ∏ i ∈ Finset.range 25, pr i ^ eA i
private noncomputable def M_C : ℕ := ∏ i ∈ Finset.range 25, pr i ^ eC i
private noncomputable def M_star : ℕ := ∏ i ∈ Finset.range 25, pr i ^ aOpt i

private def d_C : ℕ := 212336640
private def d_star : ℕ := 127401984

private lemma p25_pos_fin : ∀ i : Fin 25, 0 < p25 i.1 := by decide +kernel

private lemma p25_pos {i : ℕ} (hi : i < 25) : 0 < p25 i := p25_pos_fin ⟨i, hi⟩

private lemma prod_pr_eq_p25 (g : ℕ → ℕ) :
    ∏ i ∈ Finset.range 25, pr i ^ g i = ∏ i ∈ Finset.range 25, p25 i ^ g i :=
  Finset.prod_congr rfl fun i hi => by rw [pr_eq_p25 i (Finset.mem_range.mp hi)]

private lemma M_A_pos : 0 < M_A :=
  Finset.prod_pos fun i _ => pow_pos (pr_prime i).pos _

private lemma M_C_pos : 0 < M_C :=
  Finset.prod_pos fun i _ => pow_pos (pr_prime i).pos _

private lemma M_star_pos : 0 < M_star :=
  Finset.prod_pos fun i _ => pow_pos (pr_prime i).pos _

private lemma d_star_pos : 0 < d_star := by decide

private lemma d_C_eq_prod : d_C = ∏ i ∈ Finset.range 25, (eC i + 1) := by
  have heC_mid : ∀ j : Fin 25, 7 ≤ j.1 → j.1 < 18 → eC j.1 = 1 := by decide +kernel
  have heC24 : eC 24 = 0 := by decide +kernel
  have hico : Finset.Ico 18 24 = {18, 19, 20, 21, 22, 23} := by decide +kernel
  symm
  rw [Finset.prod_range_succ, heC24, zero_add, mul_one,
      ← Finset.prod_range_mul_prod_Ico _ (by omega : 18 ≤ 24),
      ← Finset.prod_range_mul_prod_Ico _ (by omega : 7 ≤ 18)]
  have hmid : ∏ i ∈ Finset.Ico 7 18, (eC i + 1) = 2 ^ 11 := by
    have : ∏ i ∈ Finset.Ico 7 18, (eC i + 1) = ∏ _i ∈ Finset.Ico 7 18, 2 :=
      Finset.prod_congr rfl fun i hi => by
        have hi' := Finset.mem_Ico.mp hi
        rw [heC_mid ⟨i, by omega⟩ hi'.1 hi'.2]
    rw [this, Finset.prod_const, Nat.card_Ico]
  rw [hmid, hico]
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul]
  decide +kernel

private lemma d_star_eq_prod : d_star = ∏ i ∈ Finset.range 25, (aOpt i + 1) := by
  have haOpt_mid : ∀ j : Fin 25, 7 ≤ j.1 → j.1 < 18 → aOpt j.1 = 1 := by decide +kernel
  have haOpt24 : aOpt 24 = 0 := by decide +kernel
  have hico : Finset.Ico 18 24 = {18, 19, 20, 21, 22, 23} := by decide +kernel
  symm
  rw [Finset.prod_range_succ, haOpt24, zero_add, mul_one,
      ← Finset.prod_range_mul_prod_Ico _ (by omega : 18 ≤ 24),
      ← Finset.prod_range_mul_prod_Ico _ (by omega : 7 ≤ 18)]
  have hmid : ∏ i ∈ Finset.Ico 7 18, (aOpt i + 1) = 2 ^ 11 := by
    have : ∏ i ∈ Finset.Ico 7 18, (aOpt i + 1) = ∏ _i ∈ Finset.Ico 7 18, 2 :=
      Finset.prod_congr rfl fun i hi => by
        have hi' := Finset.mem_Ico.mp hi
        rw [haOpt_mid ⟨i, by omega⟩ hi'.1 hi'.2]
    rw [this, Finset.prod_const, Nat.card_Ico]
  rw [hmid, hico]
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul]
  decide +kernel

private lemma M_A_lt_M_C : M_A < M_C := by
  unfold M_A M_C
  rw [prod_pr_eq_p25 eA, prod_pr_eq_p25 eC,
      ← Finset.prod_range_mul_prod_Ico _ (by omega : 6 ≤ 25),
      ← Finset.prod_range_mul_prod_Ico _ (by omega : 6 ≤ 25)]
  have htail : ∏ i ∈ Finset.Ico 6 25, p25 i ^ eA i = ∏ i ∈ Finset.Ico 6 25, p25 i ^ eC i := by
    have hcheck : ∀ j : Fin 25, 6 ≤ j.1 → eA j.1 = eC j.1 := by decide +kernel
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' := Finset.mem_Ico.mp hi
    rw [hcheck ⟨i, hi'.2⟩ hi'.1]
  have htail_pos : 0 < ∏ i ∈ Finset.Ico 6 25, p25 i ^ eC i :=
    Finset.prod_pos fun i hi => pow_pos (p25_pos (Finset.mem_Ico.mp hi).2) _
  have hhead : ∏ i ∈ Finset.range 6, p25 i ^ eA i < ∏ i ∈ Finset.range 6, p25 i ^ eC i := by
    simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul]
    decide +kernel
  rw [htail]
  exact Nat.mul_lt_mul_of_pos_right hhead htail_pos

private noncomputable def ω : ℕ := M_C + 25

private lemma le_ω : 25 ≤ ω := Nat.le_add_left 25 M_C

private lemma M_C_lt_pr_ω : M_C < pr ω :=
  lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 25)) (pr_ge_id ω)

private noncomputable def P : ℕ := ∏ i ∈ Finset.range ω, pr i

private lemma P_pos : 0 < P :=
  Finset.prod_pos fun i _ => (pr_prime i).pos

private noncomputable def N_A : ℕ := M_A * P
private noncomputable def N_C : ℕ := M_C * P

private lemma N_A_pos : 0 < N_A := Nat.mul_pos M_A_pos P_pos
private lemma N_C_pos : 0 < N_C := Nat.mul_pos M_C_pos P_pos
private lemma N_A_lt_N_C : N_A < N_C := Nat.mul_lt_mul_of_pos_right M_A_lt_M_C P_pos

/-! ### Part 3: Factorization of products of powers of `pr i` -/

private lemma prod_pr_pow_ne_zero (n : ℕ) (g : ℕ → ℕ) :
    (∏ i ∈ Finset.range n, pr i ^ g i) ≠ 0 :=
  ne_of_gt (Finset.prod_pos fun i _ => pow_pos (pr_prime i).pos _)

private lemma factorization_prod_pr_pow (n : ℕ) (g : ℕ → ℕ) (p : ℕ) :
    (∏ i ∈ Finset.range n, pr i ^ g i).factorization p =
      if h : ∃ i < n, pr i = p then g h.choose else 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ,
      Nat.factorization_mul (prod_pr_pow_ne_zero k g) (ne_of_gt (pow_pos (pr_prime k).pos _)),
      Finsupp.add_apply, ih, (pr_prime k).factorization_pow, Finsupp.single_apply]
    by_cases hkp : pr k = p
    · subst hkp
      have hnot : ¬ ∃ i < k, pr i = pr k := by
        rintro ⟨i, hik, heq⟩
        have := pr_injective heq
        omega
      have hex : ∃ i < k + 1, pr i = pr k := ⟨k, Nat.lt_succ_self k, rfl⟩
      rw [dif_neg hnot, dif_pos hex, if_pos rfl, zero_add]
      have hch : hex.choose = k := pr_injective hex.choose_spec.2
      rw [hch]
    · rw [if_neg hkp, add_zero]
      by_cases h1 : ∃ i < k, pr i = p
      · have h2 : ∃ i < k + 1, pr i = p := by
          rcases h1 with ⟨i, hik, heq⟩; exact ⟨i, Nat.lt_succ_of_lt hik, heq⟩
        rw [dif_pos h1, dif_pos h2]
        have hch : h1.choose = h2.choose :=
          pr_injective (h1.choose_spec.2.trans h2.choose_spec.2.symm)
        rw [hch]
      · have h2 : ¬ ∃ i < k + 1, pr i = p := by
          rintro ⟨i, hik, heq⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hlt | rfl
          · exact h1 ⟨i, hlt, heq⟩
          · exact hkp heq
        rw [dif_neg h1, dif_neg h2]

private lemma factorization_prod_pr_pow_at (n : ℕ) (g : ℕ → ℕ) {i : ℕ} (hi : i < n) :
    (∏ j ∈ Finset.range n, pr j ^ g j).factorization (pr i) = g i := by
  rw [factorization_prod_pr_pow]
  have hex : ∃ j < n, pr j = pr i := ⟨i, hi, rfl⟩
  rw [dif_pos hex]
  exact congrArg g (pr_injective hex.choose_spec.2)

private lemma primeFactors_prod_pr_pow_pos (n : ℕ) (g : ℕ → ℕ)
    (hg : ∀ i < n, 1 ≤ g i) :
    (∏ i ∈ Finset.range n, pr i ^ g i).primeFactors = (Finset.range n).image pr := by
  ext p
  rw [Nat.mem_primeFactors, Finset.mem_image]
  constructor
  · rintro ⟨hp, hdvd, hne⟩
    have hpos : 0 < (∏ i ∈ Finset.range n, pr i ^ g i).factorization p :=
      hp.factorization_pos_of_dvd hne hdvd
    rw [factorization_prod_pr_pow] at hpos
    by_cases hex : ∃ i < n, pr i = p
    · rcases hex with ⟨i, hin, rfl⟩
      exact ⟨i, Finset.mem_range.mpr hin, rfl⟩
    · rw [dif_neg hex] at hpos; omega
  · rintro ⟨i, hi, rfl⟩
    have hin : i < n := Finset.mem_range.mp hi
    refine ⟨pr_prime i, ?_, prod_pr_pow_ne_zero n g⟩
    have hd1 : pr i ∣ pr i ^ g i := dvd_pow_self _ (by have := hg i hin; omega)
    exact dvd_trans hd1 (Finset.dvd_prod_of_mem _ hi)

private lemma eA_eq_zero_of_ge {i : ℕ} (hi : 25 ≤ i) : eA i = 0 := by
  unfold eA
  exact List.getD_eq_default _ _ (by simp [eAList]; omega)

private lemma eC_eq_zero_of_ge {i : ℕ} (hi : 25 ≤ i) : eC i = 0 := by
  unfold eC
  exact List.getD_eq_default _ _ (by simp [eCList]; omega)

private lemma N_A_eq_prod : N_A = ∏ i ∈ Finset.range ω, pr i ^ (eA i + 1) := by
  unfold N_A M_A P
  have h25 : ∏ i ∈ Finset.range 25, pr i ^ eA i = ∏ i ∈ Finset.range ω, pr i ^ eA i := by
    refine Finset.prod_subset (Finset.range_mono le_ω) fun i _ hi25 => ?_
    have hi : 25 ≤ i := by simp only [Finset.mem_range] at hi25; omega
    rw [eA_eq_zero_of_ge hi, pow_zero]
  rw [h25, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [pow_succ]

private lemma N_C_eq_prod : N_C = ∏ i ∈ Finset.range ω, pr i ^ (eC i + 1) := by
  unfold N_C M_C P
  have h25 : ∏ i ∈ Finset.range 25, pr i ^ eC i = ∏ i ∈ Finset.range ω, pr i ^ eC i := by
    refine Finset.prod_subset (Finset.range_mono le_ω) fun i _ hi25 => ?_
    have hi : 25 ≤ i := by simp only [Finset.mem_range] at hi25; omega
    rw [eC_eq_zero_of_ge hi, pow_zero]
  rw [h25, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [pow_succ]

/-! ### Part 4: Analytic inequality `N_C ∉ A x` for all sufficiently small `x > 0` -/

private noncomputable def g (x : ℝ) : ℝ :=
  (12 : ℝ) ^ x + 2 * (3 : ℝ) ^ x - (9 : ℝ) ^ x - (6 : ℝ) ^ x - (2 : ℝ) ^ x

private noncomputable def g' (x : ℝ) : ℝ :=
  Real.log 12 * (12 : ℝ) ^ x + 2 * Real.log 3 * (3 : ℝ) ^ x -
    Real.log 9 * (9 : ℝ) ^ x - Real.log 6 * (6 : ℝ) ^ x - Real.log 2 * (2 : ℝ) ^ x

private noncomputable def g'' (x : ℝ) : ℝ :=
  Real.log 12 ^ 2 * (12 : ℝ) ^ x + 2 * Real.log 3 ^ 2 * (3 : ℝ) ^ x -
    Real.log 9 ^ 2 * (9 : ℝ) ^ x - Real.log 6 ^ 2 * (6 : ℝ) ^ x - Real.log 2 ^ 2 * (2 : ℝ) ^ x

private lemma hasDerivAt_const_rpow_pos {c : ℝ} (hc : 0 < c) (x : ℝ) :
    HasDerivAt (fun t : ℝ => c ^ t) (Real.log c * c ^ x) x := by
  have heq : (fun t : ℝ => c ^ t) = fun t : ℝ => Real.exp (Real.log c * t) := by
    ext t; exact Real.rpow_def_of_pos hc t
  rw [heq, Real.rpow_def_of_pos hc x]
  have h1 : HasDerivAt (fun t : ℝ => Real.log c * t) (Real.log c) x := by
    simpa using (hasDerivAt_id x).const_mul (Real.log c)
  simpa [mul_comm] using h1.exp

private lemma hasDerivAt_g (x : ℝ) : HasDerivAt g (g' x) x := by
  have h12 := hasDerivAt_const_rpow_pos (by norm_num : (0 : ℝ) < 12) x
  have h3 := (hasDerivAt_const_rpow_pos (by norm_num : (0 : ℝ) < 3) x).const_mul 2
  have h9 := hasDerivAt_const_rpow_pos (by norm_num : (0 : ℝ) < 9) x
  have h6 := hasDerivAt_const_rpow_pos (by norm_num : (0 : ℝ) < 6) x
  have h2 := hasDerivAt_const_rpow_pos (by norm_num : (0 : ℝ) < 2) x
  have hfun : g = ((((fun t : ℝ => (12 : ℝ) ^ t) + fun t : ℝ => 2 * (3 : ℝ) ^ t) -
      fun t : ℝ => (9 : ℝ) ^ t) - fun t : ℝ => (6 : ℝ) ^ t) - fun t : ℝ => (2 : ℝ) ^ t := by
    ext t; simp [g]
  rw [hfun]
  exact ((((h12.add h3).sub h9).sub h6).sub h2).congr_deriv (by unfold g'; ring)

private lemma hasDerivAt_g' (x : ℝ) : HasDerivAt g' (g'' x) x := by
  have h12 := (hasDerivAt_const_rpow_pos (by norm_num : (0 : ℝ) < 12) x).const_mul (Real.log 12)
  have h3 := (hasDerivAt_const_rpow_pos (by norm_num : (0 : ℝ) < 3) x).const_mul (2 * Real.log 3)
  have h9 := (hasDerivAt_const_rpow_pos (by norm_num : (0 : ℝ) < 9) x).const_mul (Real.log 9)
  have h6 := (hasDerivAt_const_rpow_pos (by norm_num : (0 : ℝ) < 6) x).const_mul (Real.log 6)
  have h2 := (hasDerivAt_const_rpow_pos (by norm_num : (0 : ℝ) < 2) x).const_mul (Real.log 2)
  have hfun : g' = ((((fun t : ℝ => Real.log 12 * (12 : ℝ) ^ t) +
      fun t : ℝ => 2 * Real.log 3 * (3 : ℝ) ^ t) -
      fun t : ℝ => Real.log 9 * (9 : ℝ) ^ t) -
      fun t : ℝ => Real.log 6 * (6 : ℝ) ^ t) -
      fun t : ℝ => Real.log 2 * (2 : ℝ) ^ t := by
    ext t; simp [g']
  rw [hfun]
  exact ((((h12.add h3).sub h9).sub h6).sub h2).congr_deriv (by unfold g''; ring)

private lemma g_zero : g 0 = 0 := by unfold g; norm_num

private lemma log_relations :
    Real.log 12 = 2 * Real.log 2 + Real.log 3 ∧
    Real.log 9 = 2 * Real.log 3 ∧
    Real.log 6 = Real.log 2 + Real.log 3 := by
  have h12 : (12 : ℝ) = 2 ^ 2 * 3 := by norm_num
  have h9 : (9 : ℝ) = 3 ^ 2 := by norm_num
  have h6 : (6 : ℝ) = 2 * 3 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [h12, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  · rw [h9, Real.log_pow]; norm_num
  · rw [h6, Real.log_mul (by norm_num) (by norm_num)]

private lemma g'_zero : g' 0 = 0 := by
  unfold g'
  rcases log_relations with ⟨h12, h9, h6⟩
  simp only [Real.rpow_zero, mul_one, h12, h9, h6]
  ring

private lemma g''_zero_pos : 0 < g'' 0 := by
  unfold g''
  rcases log_relations with ⟨h12, h9, h6⟩
  simp only [Real.rpow_zero, mul_one, h12, h9, h6]
  have ha : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h58 : 5 * Real.log 3 < 8 * Real.log 2 := by
    have hlt : Real.log ((3 : ℝ) ^ 5) < Real.log ((2 : ℝ) ^ 8) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    simp only [Real.log_pow] at hlt
    push_cast at hlt
    linarith
  have hkey : 0 < Real.log 2 ^ 2 + Real.log 2 * Real.log 3 - Real.log 3 ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr h58) (add_pos (mul_pos (by norm_num : (0 : ℝ) < 5) hb)
      (mul_pos (by norm_num : (0 : ℝ) < 3) ha)), sq_pos_of_pos ha]
  linarith

private lemma exists_pos_g_pos : ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, 0 < x → x < δ → 0 < g x := by
  have hslope := (hasDerivAt_g' 0).tendsto_slope_zero_right
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < t⁻¹ • (g' (0 + t) - g' 0) :=
    hslope.eventually (Ioi_mem_nhds g''_zero_pos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδpos, hδ⟩
  refine ⟨δ, hδpos, fun x hx0 hxδ => ?_⟩
  have hcont : ContinuousOn g (Set.Icc 0 x) :=
    fun t _ => (hasDerivAt_g t).continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo 0 x, HasDerivAt g (g' t) t := fun t _ => hasDerivAt_g t
  rcases exists_hasDerivAt_eq_slope g g' hx0 hcont hderiv with ⟨c, ⟨hc0, hcx⟩, hceq⟩
  have hcδ : c < δ := lt_trans hcx hxδ
  have hdist : dist c 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hc0]; exact hcδ
  have hgp : 0 < c⁻¹ • (g' (0 + c) - g' 0) := hδ hdist hc0
  rw [zero_add, g'_zero, sub_zero, smul_eq_mul] at hgp
  have hg'c : 0 < g' c := by
    have := mul_pos hc0 hgp
    rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hc0), one_mul] at this
  rw [g_zero, sub_zero, sub_zero] at hceq
  have hgx : g x = x * g' c := by
    rw [hceq]; field_simp [ne_of_gt hx0]
  rw [hgx]
  exact mul_pos hx0 hg'c

private lemma f_NA_sub_f_NC (x : ℝ) : f x N_A - f x N_C = g x := by
  unfold f
  rw [N_A_eq_prod, N_C_eq_prod]
  rw [primeFactors_prod_pr_pow_pos ω (fun i => eA i + 1) (fun _ _ => by omega)]
  rw [primeFactors_prod_pr_pow_pos ω (fun i => eC i + 1) (fun _ _ => by omega)]
  rw [Finset.sum_image (fun a _ b _ h => pr_injective h)]
  rw [Finset.sum_image (fun a _ b _ h => pr_injective h)]
  rw [← Finset.sum_sub_distrib]
  have h6le : 6 ≤ ω := le_trans (by omega) le_ω
  have hsub :
      ∑ i ∈ Finset.range ω,
        ((((∏ j ∈ Finset.range ω, pr j ^ (eA j + 1)).factorization (pr i) : ℕ) : ℝ) ^ x -
         (((∏ j ∈ Finset.range ω, pr j ^ (eC j + 1)).factorization (pr i) : ℕ) : ℝ) ^ x) =
      ∑ i ∈ Finset.range 6, (((eA i + 1 : ℕ) : ℝ) ^ x - ((eC i + 1 : ℕ) : ℝ) ^ x) := by
    have hstep1 :
        ∑ i ∈ Finset.range ω,
          ((((∏ j ∈ Finset.range ω, pr j ^ (eA j + 1)).factorization (pr i) : ℕ) : ℝ) ^ x -
           (((∏ j ∈ Finset.range ω, pr j ^ (eC j + 1)).factorization (pr i) : ℕ) : ℝ) ^ x) =
        ∑ i ∈ Finset.range ω, (((eA i + 1 : ℕ) : ℝ) ^ x - ((eC i + 1 : ℕ) : ℝ) ^ x) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      rw [factorization_prod_pr_pow_at ω (fun j => eA j + 1) hi',
          factorization_prod_pr_pow_at ω (fun j => eC j + 1) hi']
    rw [hstep1]
    symm
    refine Finset.sum_subset (Finset.range_mono h6le) fun i _ hi6 => ?_
    have hi : 6 ≤ i := by simp only [Finset.mem_range] at hi6; omega
    have heq : eA i = eC i := by
      by_cases h25 : i < 25
      · have hcheck : ∀ j : Fin 25, 6 ≤ j.1 → eA j.1 = eC j.1 := by decide +kernel
        exact hcheck ⟨i, h25⟩ hi
      · rw [eA_eq_zero_of_ge (by omega), eC_eq_zero_of_ge (by omega)]
    rw [heq, sub_self]
  rw [hsub]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have heA0 : eA 0 = 11 := by decide
  have heA1 : eA 1 = 4 := by decide
  have heA2 : eA 2 = 3 := by decide
  have heA3 : eA 3 = 2 := by decide
  have heA4 : eA 4 = 2 := by decide
  have heA5 : eA 5 = 2 := by decide
  have heC0 : eC 0 = 8 := by decide
  have heC1 : eC 1 = 5 := by decide
  have heC2 : eC 2 = 4 := by decide
  have heC3 : eC 3 = 3 := by decide
  have heC4 : eC 4 = 2 := by decide
  have heC5 : eC 5 = 1 := by decide
  rw [heA0, heA1, heA2, heA3, heA4, heA5, heC0, heC1, heC2, heC3, heC4, heC5]
  norm_num [g]
  ring

private lemma NC_not_mem_A : ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, 0 < x → x < δ → N_C ∉ A x := by
  rcases exists_pos_g_pos with ⟨δ, hδpos, hδ⟩
  refine ⟨δ, hδpos, fun x hx0 hxδ hmem => ?_⟩
  have hlt : f x N_A < f x N_C := hmem.2 N_A N_A_pos N_A_lt_N_C
  have hg : 0 < g x := hδ x hx0 hxδ
  linarith [f_NA_sub_f_NC x]

/-! ### Part 5: Pure-integer Ramanujan `ε = 7/44` certificate -/

private lemma r_ge_79_le_one {p : ℕ} (hp : 79 ≤ p) : ∀ a : ℕ, (a + 1) ^ 44 ≤ p ^ (7 * a)
  | 0 => by simp
  | a + 1 => by
    have ih := r_ge_79_le_one hp a
    have hstep : (a + 2) ^ 44 ≤ (a + 1) ^ 44 * p ^ 7 := by
      have h1 : a + 2 ≤ 2 * (a + 1) := by omega
      have h2 : (a + 2) ^ 44 ≤ (2 * (a + 1)) ^ 44 := Nat.pow_le_pow_left h1 44
      have h3 : (2 : ℕ) ^ 44 ≤ 79 ^ 7 := by norm_num
      have h4 : 79 ^ 7 ≤ p ^ 7 := Nat.pow_le_pow_left hp 7
      calc (a + 2) ^ 44 ≤ (2 * (a + 1)) ^ 44 := h2
        _ = (a + 1) ^ 44 * 2 ^ 44 := by rw [mul_pow, mul_comm]
        _ ≤ (a + 1) ^ 44 * p ^ 7 := Nat.mul_le_mul_left _ (le_trans h3 h4)
    calc (a + 1 + 1) ^ 44 = (a + 2) ^ 44 := rfl
      _ ≤ (a + 1) ^ 44 * p ^ 7 := hstep
      _ ≤ p ^ (7 * a) * p ^ 7 := Nat.mul_le_mul_right _ ih
      _ = p ^ (7 * (a + 1)) := by rw [← pow_add]; ring_nf

private lemma mul_rearr_u1 (a b c : ℕ) : a * b * c = a * c * b := by ring
private lemma mul_rearr_u2 (a b c : ℕ) : a * b * c = c * (a * b) := by ring
private lemma mul_rearr_wt (A B C D E : ℕ) : A * B * C * (D * E) = A * E * (D * B * C) := by ring
private lemma mul_rearr_wt2 (A B C D E : ℕ) : A * B * (C * D * E) = C * B * E * (A * D) := by ring
private lemma mul_rearr_gr1 (a b c d : ℕ) : a * b * c * d = a * d * b * c := by ring
private lemma mul_rearr_gr2 (a b c d e f : ℕ) : a * (b * (c * d)) * e * f = a * b * c * (e * d * f) := by ring
private lemma mul_rearr_gr3 (a b c d e : ℕ) : a * (b * c) * d * e = a * d * b * (e * c) := by ring
private lemma mul_rearr_s1 (a b c d : ℕ) : a * b * c * d = a * c * d * b := by ring
private lemma mul_rearr_s2 (a b c d : ℕ) : a * b * c * d = a * (b * d) * c := by ring
private lemma mul_rearr_s3 (a b c : ℕ) : a * (b * c) = b * a * c := by ring
private lemma mul_rearr_s4 (a b c d e : ℕ) : a * b * c * (d * e) = a * b * d * (e * c) := by ring

private lemma unimodal_left {p ao : ℕ} (hpeak : ao ^ 44 * p ^ 7 ≤ (ao + 1) ^ 44) :
    ∀ {a b : ℕ}, a ≤ b → b ≤ ao → (a + 1) ^ 44 * p ^ (7 * b) ≤ (b + 1) ^ 44 * p ^ (7 * a) := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ k hak ih =>
    intro hk1
    have ih' := ih (le_of_lt hk1)
    have hstep : (k + 1) ^ 44 * p ^ 7 ≤ (k + 2) ^ 44 := by
      have hk_le : k + 1 ≤ ao := hk1
      -- (k+1)/(k+2) <= ao/(ao+1) i.e. (k+1)*(ao+1) <= ao*(k+2)
      have hcr : (k + 1) * (ao + 1) ≤ ao * (k + 2) := by nlinarith
      have hcr44 : ((k + 1) * (ao + 1)) ^ 44 ≤ (ao * (k + 2)) ^ 44 := Nat.pow_le_pow_left hcr 44
      have hmul : (k + 1) ^ 44 * p ^ 7 * (ao + 1) ^ 44 ≤ (k + 2) ^ 44 * (ao + 1) ^ 44 := by
        calc (k + 1) ^ 44 * p ^ 7 * (ao + 1) ^ 44
            = ((k + 1) * (ao + 1)) ^ 44 * p ^ 7 := by rw [mul_pow]; exact mul_rearr_u1 _ _ _
          _ ≤ (ao * (k + 2)) ^ 44 * p ^ 7 := Nat.mul_le_mul_right _ hcr44
          _ = (k + 2) ^ 44 * (ao ^ 44 * p ^ 7) := by
              rw [mul_pow, mul_comm (ao ^ 44) ((k + 2) ^ 44), mul_assoc]
          _ ≤ (k + 2) ^ 44 * (ao + 1) ^ 44 := Nat.mul_le_mul_left _ hpeak
      exact Nat.le_of_mul_le_mul_right hmul (pow_pos (Nat.succ_pos ao) 44)
    calc (a + 1) ^ 44 * p ^ (7 * (k + 1))
        = (a + 1) ^ 44 * p ^ (7 * k) * p ^ 7 := by rw [mul_add, mul_one, pow_add, mul_assoc]
      _ ≤ (k + 1) ^ 44 * p ^ (7 * a) * p ^ 7 := Nat.mul_le_mul_right _ ih'
      _ = (k + 1) ^ 44 * p ^ 7 * p ^ (7 * a) := mul_rearr_u1 _ _ _
      _ ≤ (k + 2) ^ 44 * p ^ (7 * a) := Nat.mul_le_mul_right _ hstep

private lemma unimodal_right {p ao : ℕ} (hpeak : (ao + 2) ^ 44 ≤ (ao + 1) ^ 44 * p ^ 7) :
    ∀ {b a : ℕ}, ao ≤ b → b ≤ a → (a + 1) ^ 44 * p ^ (7 * b) ≤ (b + 1) ^ 44 * p ^ (7 * a) := by
  intro b a hba hle
  induction a, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ k hbk ih =>
    have hstep : (k + 2) ^ 44 ≤ (k + 1) ^ 44 * p ^ 7 := by
      have hk_ge : ao ≤ k := le_trans hba hbk
      have hcr : (k + 2) * (ao + 1) ≤ (k + 1) * (ao + 2) := by nlinarith
      have hcr44 : ((k + 2) * (ao + 1)) ^ 44 ≤ ((k + 1) * (ao + 2)) ^ 44 :=
        Nat.pow_le_pow_left hcr 44
      have hmul : (k + 2) ^ 44 * (ao + 1) ^ 44 ≤ (k + 1) ^ 44 * p ^ 7 * (ao + 1) ^ 44 := by
        calc (k + 2) ^ 44 * (ao + 1) ^ 44
            = ((k + 2) * (ao + 1)) ^ 44 := by rw [mul_pow]
          _ ≤ ((k + 1) * (ao + 2)) ^ 44 := hcr44
          _ = (k + 1) ^ 44 * (ao + 2) ^ 44 := by rw [mul_pow]
          _ ≤ (k + 1) ^ 44 * ((ao + 1) ^ 44 * p ^ 7) := Nat.mul_le_mul_left _ hpeak
          _ = (k + 1) ^ 44 * p ^ 7 * (ao + 1) ^ 44 := by rw [← mul_assoc]; exact mul_rearr_u1 _ _ _
      exact Nat.le_of_mul_le_mul_right hmul (pow_pos (Nat.succ_pos ao) 44)
    calc (k + 1 + 1) ^ 44 * p ^ (7 * b)
        = (k + 2) ^ 44 * p ^ (7 * b) := rfl
      _ ≤ (k + 1) ^ 44 * p ^ 7 * p ^ (7 * b) := Nat.mul_le_mul_right _ hstep
      _ = (k + 1) ^ 44 * p ^ (7 * b) * p ^ 7 := mul_rearr_u1 _ _ _
      _ ≤ (b + 1) ^ 44 * p ^ (7 * k) * p ^ 7 := Nat.mul_le_mul_right _ ih
      _ = (b + 1) ^ 44 * p ^ (7 * (k + 1)) := by rw [mul_add, mul_one, pow_add, mul_assoc]

private def optsTable : List (List (ℕ × ℕ)) :=
  [ [(6, 14), (7, 3), (8, 0), (9, 2), (10, 9), (11, 19)],
    [(3, 25), (4, 3), (5, 0), (6, 9)],
    [(2, 14), (3, 0), (4, 15)],
    [(2, 0), (3, 10)],
    [(1, 11), (2, 0)],
    [(1, 0), (2, 1)],
    [(1, 0), (2, 20)],
    [(1, 0)], [(1, 0)], [(1, 0)], [(1, 0)], [(1, 0)],
    [(1, 0)], [(1, 0)], [(1, 0)], [(1, 0)],
    [(0, 20), (1, 0)],
    [(0, 18), (1, 0)],
    [(0, 11), (1, 0)],
    [(0, 6), (1, 0)],
    [(0, 4), (1, 0)],
    [(0, 0), (1, 0)],
    [(0, 0), (1, 4)],
    [(0, 0), (1, 9)],
    [(0, 0), (1, 15)] ]

private def loTable : List ℕ :=
  [6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def hiTable : List ℕ :=
  [11, 6, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private def wt (i a : ℕ) : ℕ :=
  match (optsTable.getD i []).find? (fun p => p.1 == a) with
  | some p => p.2
  | none => 26

private lemma aOpt_peak_left :
    ∀ i : Fin 25, aOpt i.1 ^ 44 * p25 i.1 ^ 7 ≤ (aOpt i.1 + 1) ^ 44 := by decide +kernel

private lemma aOpt_peak_right :
    ∀ i : Fin 25, (aOpt i.1 + 2) ^ 44 ≤ (aOpt i.1 + 1) ^ 44 * p25 i.1 ^ 7 := by decide +kernel

private lemma wt_bounds_check :
    ∀ i : Fin 25,
      let p := p25 i.1
      let ao := aOpt i.1
      let lo := loTable.getD i.1 0
      let hi := hiTable.getD i.1 0
      lo ≤ ao ∧ ao ≤ hi ∧
      (∀ a ∈ List.range (hi + 2),
        lo ≤ a → a ≤ hi →
          (a + 1) ^ 44 * p ^ (7 * ao) * 11 ^ (wt i.1 a) ≤
            (ao + 1) ^ 44 * p ^ (7 * a) * 10 ^ (wt i.1 a)) ∧
      (0 < lo →
        lo ^ 44 * p ^ (7 * ao) * 11 ^ 26 ≤
          (ao + 1) ^ 44 * p ^ (7 * (lo - 1)) * 10 ^ 26) ∧
      ((hi + 2) ^ 44 * p ^ (7 * ao) * 11 ^ 26 ≤
        (ao + 1) ^ 44 * p ^ (7 * (hi + 1)) * 10 ^ 26) ∧
      (∀ a ∈ List.range (hi + 2), a < lo ∨ hi < a → wt i.1 a = 26) := by decide +kernel

private lemma wt_eq_26_of_out {i : Fin 25} {a : ℕ}
    (hout : a < loTable.getD i.1 0 ∨ hiTable.getD i.1 0 < a) : wt i.1 a = 26 := by
  have hall : ∀ i : Fin 25, ∀ pair ∈ optsTable.getD i.1 [],
      loTable.getD i.1 0 ≤ pair.1 ∧ pair.1 ≤ hiTable.getD i.1 0 := by decide +kernel
  unfold wt
  cases hfind : (optsTable.getD i.1 []).find? (fun p => p.1 == a) with
  | none => rfl
  | some pair =>
    have hmem := List.mem_of_find?_eq_some hfind
    have heq : pair.1 = a := by
      have := List.find?_some hfind
      simpa using this
    have hlu := hall i pair hmem
    omega

private lemma wt_spec (i : Fin 25) (a : ℕ) :
    (a + 1) ^ 44 * p25 i.1 ^ (7 * aOpt i.1) * 11 ^ (wt i.1 a) ≤
      (aOpt i.1 + 1) ^ 44 * p25 i.1 ^ (7 * a) * 10 ^ (wt i.1 a) := by
  have hchk := wt_bounds_check i
  dsimp only at hchk
  rcases hchk with ⟨hlo_ao, hao_hi, hmid, hleft, hright, _⟩
  set p := p25 i.1
  set ao := aOpt i.1
  set lo := loTable.getD i.1 0
  set hi := hiTable.getD i.1 0
  have hp_pos : 0 < p := by
    have : ∀ j : Fin 25, 0 < p25 j.1 := by decide
    exact this i
  by_cases hlt : a < lo
  · rw [wt_eq_26_of_out (Or.inl hlt)]
    have hlo_pos : 0 < lo := by omega
    have hle_b : a ≤ lo - 1 := by omega
    have hb_ao : lo - 1 ≤ ao := by omega
    have hu := unimodal_left (aOpt_peak_left i) hle_b hb_ao
    have hb_eq : lo - 1 + 1 = lo := by omega
    rw [hb_eq] at hu
    have hL := hleft hlo_pos
    have hmul :
        ((a + 1) ^ 44 * p ^ (7 * ao) * 11 ^ 26) * (lo ^ 44 * p ^ (7 * (lo - 1))) ≤
        ((ao + 1) ^ 44 * p ^ (7 * a) * 10 ^ 26) * (lo ^ 44 * p ^ (7 * (lo - 1))) := by
      calc ((a + 1) ^ 44 * p ^ (7 * ao) * 11 ^ 26) * (lo ^ 44 * p ^ (7 * (lo - 1)))
          = ((a + 1) ^ 44 * p ^ (7 * (lo - 1))) * (lo ^ 44 * p ^ (7 * ao) * 11 ^ 26) :=
              mul_rearr_wt _ _ _ _ _
        _ ≤ (lo ^ 44 * p ^ (7 * a)) * ((ao + 1) ^ 44 * p ^ (7 * (lo - 1)) * 10 ^ 26) :=
            Nat.mul_le_mul hu hL
        _ = ((ao + 1) ^ 44 * p ^ (7 * a) * 10 ^ 26) * (lo ^ 44 * p ^ (7 * (lo - 1))) :=
              mul_rearr_wt2 _ _ _ _ _
    exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos (pow_pos hlo_pos 44) (pow_pos hp_pos _))
  · by_cases hgt : hi < a
    · rw [wt_eq_26_of_out (Or.inr hgt)]
      have hge_b : hi + 1 ≤ a := by omega
      have hao_b : ao ≤ hi + 1 := by omega
      have hu := unimodal_right (aOpt_peak_right i) hao_b hge_b
      have hmul :
          ((a + 1) ^ 44 * p ^ (7 * ao) * 11 ^ 26) * ((hi + 2) ^ 44 * p ^ (7 * (hi + 1))) ≤
          ((ao + 1) ^ 44 * p ^ (7 * a) * 10 ^ 26) * ((hi + 2) ^ 44 * p ^ (7 * (hi + 1))) := by
        calc ((a + 1) ^ 44 * p ^ (7 * ao) * 11 ^ 26) * ((hi + 2) ^ 44 * p ^ (7 * (hi + 1)))
            = ((a + 1) ^ 44 * p ^ (7 * (hi + 1))) * ((hi + 2) ^ 44 * p ^ (7 * ao) * 11 ^ 26) :=
                mul_rearr_wt _ _ _ _ _
          _ ≤ ((hi + 2) ^ 44 * p ^ (7 * a)) * ((ao + 1) ^ 44 * p ^ (7 * (hi + 1)) * 10 ^ 26) :=
              Nat.mul_le_mul hu hright
          _ = ((ao + 1) ^ 44 * p ^ (7 * a) * 10 ^ 26) * ((hi + 2) ^ 44 * p ^ (7 * (hi + 1))) :=
                mul_rearr_wt2 _ _ _ _ _
      exact Nat.le_of_mul_le_mul_right hmul
        (Nat.mul_pos (pow_pos (by omega) 44) (pow_pos hp_pos _))
    · exact hmid a (List.mem_range.mpr (by omega)) (by omega) (by omega)

private lemma global_ratio_bound_aux {dC dS MC MS : ℕ}
    (hd : dC * 3 = dS * 5) (hMC : MC = MS * 35) (hd_pos : 0 < dS) (hM_pos : 0 < MS) :
    dS ^ 44 * MC ^ 7 * 10 ^ 26 < dC ^ 44 * MS ^ 7 * 11 ^ 26 := by
  have hred : 10 ^ 26 * 7 ^ 7 * 3 ^ 44 < 11 ^ 26 * 5 ^ 37 := by norm_num
  have hmul :
      (dS ^ 44 * MC ^ 7 * 10 ^ 26) * 3 ^ 44 <
      (dC ^ 44 * MS ^ 7 * 11 ^ 26) * 3 ^ 44 := by
    have h1 : (dC ^ 44 * MS ^ 7 * 11 ^ 26) * 3 ^ 44 =
        (dC * 3) ^ 44 * MS ^ 7 * 11 ^ 26 := by
      rw [mul_pow]; exact mul_rearr_gr1 (dC ^ 44) (MS ^ 7) (11 ^ 26) (3 ^ 44)
    rw [h1, hd, hMC]
    have hL : dS ^ 44 * (MS * 35) ^ 7 * 10 ^ 26 * 3 ^ 44 =
        dS ^ 44 * MS ^ 7 * 5 ^ 7 * (10 ^ 26 * 7 ^ 7 * 3 ^ 44) := by
      have h35 : (35 : ℕ) = 5 * 7 := rfl
      rw [h35, mul_pow, mul_pow]
      exact mul_rearr_gr2 (dS ^ 44) (MS ^ 7) (5 ^ 7) (7 ^ 7) (10 ^ 26) (3 ^ 44)
    have hR : (dS * 5) ^ 44 * MS ^ 7 * 11 ^ 26 =
        dS ^ 44 * MS ^ 7 * 5 ^ 7 * (11 ^ 26 * 5 ^ 37) := by
      have h5 : (5 : ℕ) ^ 44 = 5 ^ 7 * 5 ^ 37 := by rw [← pow_add]
      rw [mul_pow, h5]
      exact mul_rearr_gr3 (dS ^ 44) (5 ^ 7) (5 ^ 37) (MS ^ 7) (11 ^ 26)
    rw [hL, hR]
    exact Nat.mul_lt_mul_of_pos_left hred
      (Nat.mul_pos (Nat.mul_pos (pow_pos hd_pos 44) (pow_pos hM_pos 7)) (pow_pos (by decide) 7))
  exact Nat.lt_of_mul_lt_mul_right hmul

private lemma global_ratio_bound :
    d_star ^ 44 * M_C ^ 7 * 10 ^ 26 < d_C ^ 44 * M_star ^ 7 * 11 ^ 26 := by
  have htail_e : ∀ j : Fin 25, 4 ≤ j.1 → eC j.1 = aOpt j.1 := by decide +kernel
  have hMC : M_C = M_star * 35 := by
    unfold M_C M_star
    rw [prod_pr_eq_p25 eC, prod_pr_eq_p25 aOpt,
        ← Finset.prod_range_mul_prod_Ico _ (by omega : 4 ≤ 25),
        ← Finset.prod_range_mul_prod_Ico _ (by omega : 4 ≤ 25)]
    have htl : ∏ i ∈ Finset.Ico 4 25, p25 i ^ eC i = ∏ i ∈ Finset.Ico 4 25, p25 i ^ aOpt i := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi' := Finset.mem_Ico.mp hi
      rw [htail_e ⟨i, hi'.2⟩ hi'.1]
    have hhd : ∏ i ∈ Finset.range 4, p25 i ^ eC i = (∏ i ∈ Finset.range 4, p25 i ^ aOpt i) * 35 := by
      simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul]
      decide +kernel
    rw [htl, hhd]; ring
  exact global_ratio_bound_aux (by decide) hMC d_star_pos M_star_pos

private lemma sum_wt_le_25 (e : ℕ → ℕ)
    (hM : (∏ i ∈ Finset.range ω, pr i ^ e i) < M_C)
    (hd : d_C ≤ ∏ i ∈ Finset.range ω, (e i + 1)) :
    (∑ i ∈ Finset.range 25, wt i (e i)) ≤ 25 := by
  by_contra hgt
  push_neg at hgt
  set W := ∑ i ∈ Finset.range 25, wt i (e i)
  have hW : 26 ≤ W := hgt
  -- Multiply wt_spec over range 25
  have h25 :
      (∏ i ∈ Finset.range 25, (e i + 1)) ^ 44 * M_star ^ 7 * 11 ^ W ≤
        d_star ^ 44 * (∏ i ∈ Finset.range 25, pr i ^ e i) ^ 7 * 10 ^ W := by
    have hprod := Finset.prod_le_prod
      (f := fun i => (e i + 1) ^ 44 * p25 i ^ (7 * aOpt i) * 11 ^ wt i (e i))
      (g := fun i => (aOpt i + 1) ^ 44 * p25 i ^ (7 * e i) * 10 ^ wt i (e i))
      (fun _ _ => Nat.zero_le _)
      (fun i (hi : i ∈ Finset.range 25) => wt_spec ⟨i, Finset.mem_range.mp hi⟩ (e i))
    simp only [Finset.prod_mul_distrib, Finset.prod_pow] at hprod
    rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum] at hprod
    have hp_eq : ∏ i ∈ Finset.range 25, p25 i ^ e i = ∏ i ∈ Finset.range 25, pr i ^ e i := by
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [pr_eq_p25 i (Finset.mem_range.mp hi)]
    have hms : ∏ i ∈ Finset.range 25, p25 i ^ (7 * aOpt i) = M_star ^ 7 := by
      unfold M_star
      rw [prod_pr_eq_p25 aOpt, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_mul, mul_comm]
    have hpe : ∏ i ∈ Finset.range 25, p25 i ^ (7 * e i) =
        (∏ i ∈ Finset.range 25, pr i ^ e i) ^ 7 := by
      rw [← hp_eq, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_mul, mul_comm]
    rw [hms, hpe, ← d_star_eq_prod] at hprod
    exact hprod
  -- Bound tail i ∈ [25, ω): (e i + 1)^44 <= pr i ^ (7 * e i)
  have htail :
      (∏ i ∈ Finset.Ico 25 ω, (e i + 1)) ^ 44 ≤ (∏ i ∈ Finset.Ico 25 ω, pr i ^ e i) ^ 7 := by
    rw [← Finset.prod_pow, ← Finset.prod_pow]
    refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi => ?_
    have hi25 : 25 ≤ i := (Finset.mem_Ico.mp hi).1
    rw [← pow_mul, mul_comm (e i) 7]
    exact r_ge_79_le_one (pr_ge_79 (by omega)) (e i)
  -- Combine range 25 and Ico 25 ω
  have hsplit_d : ∏ i ∈ Finset.range ω, (e i + 1) =
      (∏ i ∈ Finset.range 25, (e i + 1)) * (∏ i ∈ Finset.Ico 25 ω, (e i + 1)) := by
    rw [← Finset.prod_range_mul_prod_Ico _ le_ω]
  have hsplit_M : ∏ i ∈ Finset.range ω, pr i ^ e i =
      (∏ i ∈ Finset.range 25, pr i ^ e i) * (∏ i ∈ Finset.Ico 25 ω, pr i ^ e i) := by
    rw [← Finset.prod_range_mul_prod_Ico _ le_ω]
  have hfull :
      (∏ i ∈ Finset.range ω, (e i + 1)) ^ 44 * M_star ^ 7 * 11 ^ W ≤
        d_star ^ 44 * (∏ i ∈ Finset.range ω, pr i ^ e i) ^ 7 * 10 ^ W := by
    rw [hsplit_d, hsplit_M, mul_pow, mul_pow]
    calc (∏ i ∈ Finset.range 25, (e i + 1)) ^ 44 * (∏ i ∈ Finset.Ico 25 ω, (e i + 1)) ^ 44 *
            M_star ^ 7 * 11 ^ W
        = ((∏ i ∈ Finset.range 25, (e i + 1)) ^ 44 * M_star ^ 7 * 11 ^ W) *
            (∏ i ∈ Finset.Ico 25 ω, (e i + 1)) ^ 44 := mul_rearr_s1 _ _ _ _
      _ ≤ (d_star ^ 44 * (∏ i ∈ Finset.range 25, pr i ^ e i) ^ 7 * 10 ^ W) *
            (∏ i ∈ Finset.Ico 25 ω, pr i ^ e i) ^ 7 := Nat.mul_le_mul h25 htail
      _ = d_star ^ 44 * ((∏ i ∈ Finset.range 25, pr i ^ e i) ^ 7 *
            (∏ i ∈ Finset.Ico 25 ω, pr i ^ e i) ^ 7) * 10 ^ W := mul_rearr_s2 _ _ _ _
  -- Now contradict global_ratio_bound!
  have hpow : 11 ^ 26 * 10 ^ W ≤ 10 ^ 26 * 11 ^ W := by
    have hdiff : W = 26 + (W - 26) := by omega
    rw [hdiff, pow_add, pow_add]
    have h1011 : 10 ^ (W - 26) ≤ 11 ^ (W - 26) := Nat.pow_le_pow_left (by omega) _
    calc 11 ^ 26 * (10 ^ 26 * 10 ^ (W - 26))
        = (10 ^ 26 * 11 ^ 26) * 10 ^ (W - 26) := mul_rearr_s3 _ _ _
      _ ≤ (10 ^ 26 * 11 ^ 26) * 11 ^ (W - 26) := Nat.mul_le_mul_left _ h1011
      _ = 10 ^ 26 * (11 ^ 26 * 11 ^ (W - 26)) := mul_assoc _ _ _
  have h1 : d_C ^ 44 * M_star ^ 7 * 11 ^ W < d_star ^ 44 * M_C ^ 7 * 10 ^ W := by
    have hd44 : d_C ^ 44 ≤ (∏ i ∈ Finset.range ω, (e i + 1)) ^ 44 := Nat.pow_le_pow_left hd 44
    have hM7 : (∏ i ∈ Finset.range ω, pr i ^ e i) ^ 7 < M_C ^ 7 :=
      Nat.pow_lt_pow_left hM (by omega)
    have hds_pos : 0 < d_star ^ 44 := pow_pos d_star_pos 44
    calc d_C ^ 44 * M_star ^ 7 * 11 ^ W
        ≤ (∏ i ∈ Finset.range ω, (e i + 1)) ^ 44 * M_star ^ 7 * 11 ^ W := by gcongr
      _ ≤ d_star ^ 44 * (∏ i ∈ Finset.range ω, pr i ^ e i) ^ 7 * 10 ^ W := hfull
      _ < d_star ^ 44 * M_C ^ 7 * 10 ^ W :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hM7 hds_pos) (pow_pos (by decide) W)
  -- Compare h1 with global_ratio_bound via cross-multiplying by 11^26 and 10^26
  have hbad : (d_C ^ 44 * M_star ^ 7 * 11 ^ W) * (10 ^ 26 * 11 ^ 26) <
      (d_C ^ 44 * M_star ^ 7 * 11 ^ W) * (10 ^ 26 * 11 ^ 26) := by
    calc (d_C ^ 44 * M_star ^ 7 * 11 ^ W) * (10 ^ 26 * 11 ^ 26)
        < (d_star ^ 44 * M_C ^ 7 * 10 ^ W) * (10 ^ 26 * 11 ^ 26) :=
          Nat.mul_lt_mul_of_pos_right h1 (Nat.mul_pos (pow_pos (by decide) 26) (pow_pos (by decide) 26))
      _ = (d_star ^ 44 * M_C ^ 7 * 10 ^ 26) * (11 ^ 26 * 10 ^ W) := mul_rearr_s4 _ _ _ _ _
      _ < (d_C ^ 44 * M_star ^ 7 * 11 ^ 26) * (11 ^ 26 * 10 ^ W) :=
          Nat.mul_lt_mul_of_pos_right global_ratio_bound
            (Nat.mul_pos (pow_pos (by decide) 26) (pow_pos (by decide) W))
      _ ≤ (d_C ^ 44 * M_star ^ 7 * 11 ^ 26) * (10 ^ 26 * 11 ^ W) :=
          Nat.mul_le_mul_left _ hpow
      _ = (d_C ^ 44 * M_star ^ 7 * 11 ^ W) * (10 ^ 26 * 11 ^ 26) := by
          rw [mul_comm (10 ^ 26) (11 ^ 26)]; exact (mul_rearr_s4 _ _ _ _ _).symm
  exact lt_irrefl _ hbad

/-! ### Part 6: Finite 460-leaf antitone checker (kernel `decide`, zero `native_decide`) -/

private def MC_red : ℕ := 123838029186711840000
private def dC_red : ℕ := 103680
private def tB_C_int : ℕ := 181874

private def preOpts0 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(6, 14, 64, 7, 3960), (7, 3, 128, 8, 3465), (8, 0, 256, 9, 3080),
   (9, 2, 512, 10, 2772), (10, 9, 1024, 11, 2520), (11, 19, 2048, 12, 2310)]
private def preOpts1 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(3, 25, 27, 4, 6930), (4, 3, 81, 5, 5544), (5, 0, 243, 6, 4620), (6, 9, 729, 7, 3960)]
private def preOpts2 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(2, 14, 25, 3, 9240), (3, 0, 125, 4, 6930), (4, 15, 625, 5, 5544)]
private def preOpts3 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(2, 0, 49, 3, 9240), (3, 10, 343, 4, 6930)]
private def preOpts4 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(1, 11, 11, 2, 13860), (2, 0, 121, 3, 9240)]
private def preOpts5 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(1, 0, 13, 2, 13860), (2, 1, 169, 3, 9240)]
private def preOpts6 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(1, 0, 17, 2, 13860), (2, 20, 289, 3, 9240)]
private def tailOpts : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(18, 21, 1, 1, 166320), (19, 10, 67, 2, 152460), (20, 4, 4757, 4, 138600),
   (21, 0, 347261, 8, 124740), (22, 0, 27433619, 16, 110880),
   (23, 4, 2276990377, 32, 97020), (24, 13, 202652143553, 64, 83160)]

private def checkLeaves : Bool :=
  preOpts0.all fun (a0, w0, m0, d0, s0) =>
  preOpts1.all fun (a1, w1, m1, d1, s1) =>
    if a1 > a0 || w0 + w1 > 25 then true else
  preOpts2.all fun (a2, w2, m2, d2, s2) =>
    if a2 > a1 || w0 + w1 + w2 > 25 then true else
  preOpts3.all fun (a3, w3, m3, d3, s3) =>
    if a3 > a2 || w0 + w1 + w2 + w3 > 25 then true else
  preOpts4.all fun (a4, w4, m4, d4, s4) =>
    if a4 > a3 || w0 + w1 + w2 + w3 + w4 > 25 then true else
  preOpts5.all fun (a5, w5, m5, d5, s5) =>
    if a5 > a4 || w0 + w1 + w2 + w3 + w4 + w5 > 25 then true else
  preOpts6.all fun (a6, w6, m6, d6, s6) =>
    if a6 > a5 || w0 + w1 + w2 + w3 + w4 + w5 + w6 > 25 then true else
    let wp := w0 + w1 + w2 + w3 + w4 + w5 + w6
    let mp := m0 * m1 * m2 * m3 * m4 * m5 * m6
    let dp := d0 * d1 * d2 * d3 * d4 * d5 * d6
    let sp := s0 + s1 + s2 + s3 + s4 + s5 + s6
  tailOpts.all fun (_, wt', mt, dt, st) =>
    if wp + wt' > 25 then true else
    let m := mp * mt
    let d := dp * dt
    let s := sp + st
    if m < MC_red then
      (d < dC_red) || (d == dC_red && s < tB_C_int)
    else true

private lemma checkLeaves_true : checkLeaves = true := by decide +kernel

private lemma preOpts_sound :
    (∀ x ∈ preOpts0, x.2.1 = wt 0 x.1 ∧ x.2.2.1 = p25 0 ^ x.1 ∧
      x.2.2.2.1 = x.1 + 1 ∧ x.2.2.2.2 = 27720 / (x.1 + 1)) ∧
    (∀ x ∈ preOpts1, x.2.1 = wt 1 x.1 ∧ x.2.2.1 = p25 1 ^ x.1 ∧
      x.2.2.2.1 = x.1 + 1 ∧ x.2.2.2.2 = 27720 / (x.1 + 1)) ∧
    (∀ x ∈ preOpts2, x.2.1 = wt 2 x.1 ∧ x.2.2.1 = p25 2 ^ x.1 ∧
      x.2.2.2.1 = x.1 + 1 ∧ x.2.2.2.2 = 27720 / (x.1 + 1)) ∧
    (∀ x ∈ preOpts3, x.2.1 = wt 3 x.1 ∧ x.2.2.1 = p25 3 ^ x.1 ∧
      x.2.2.2.1 = x.1 + 1 ∧ x.2.2.2.2 = 27720 / (x.1 + 1)) ∧
    (∀ x ∈ preOpts4, x.2.1 = wt 4 x.1 ∧ x.2.2.1 = p25 4 ^ x.1 ∧
      x.2.2.2.1 = x.1 + 1 ∧ x.2.2.2.2 = 27720 / (x.1 + 1)) ∧
    (∀ x ∈ preOpts5, x.2.1 = wt 5 x.1 ∧ x.2.2.1 = p25 5 ^ x.1 ∧
      x.2.2.2.1 = x.1 + 1 ∧ x.2.2.2.2 = 27720 / (x.1 + 1)) ∧
    (∀ x ∈ preOpts6, x.2.1 = wt 6 x.1 ∧ x.2.2.1 = p25 6 ^ x.1 ∧
      x.2.2.2.1 = x.1 + 1 ∧ x.2.2.2.2 = 27720 / (x.1 + 1)) := by decide +kernel

private lemma ico_18_24 : Finset.Ico 18 24 = {18, 19, 20, 21, 22, 23} := by decide +kernel

private lemma tailOpts_sound :
    ∀ x ∈ tailOpts,
      x.2.1 = (∑ j ∈ Finset.Ico 18 24, wt j (if j < x.1 then 1 else 0)) ∧
      x.2.2.1 = (∏ j ∈ Finset.Ico 18 24, p25 j ^ (if j < x.1 then 1 else 0)) ∧
      x.2.2.2.1 = (∏ j ∈ Finset.Ico 18 24, ((if j < x.1 then 1 else 0) + 1)) ∧
      x.2.2.2.2 = (∑ j ∈ Finset.Ico 18 24, 27720 / ((if j < x.1 then 1 else 0) + 1)) := by
  rw [ico_18_24]
  decide +kernel

private lemma pre_complete :
    (∀ a, wt 0 a ≤ 25 → ∃ x ∈ preOpts0, x.1 = a) ∧
    (∀ a, wt 1 a ≤ 25 → ∃ x ∈ preOpts1, x.1 = a) ∧
    (∀ a, wt 2 a ≤ 25 → ∃ x ∈ preOpts2, x.1 = a) ∧
    (∀ a, wt 3 a ≤ 25 → ∃ x ∈ preOpts3, x.1 = a) ∧
    (∀ a, wt 4 a ≤ 25 → ∃ x ∈ preOpts4, x.1 = a) ∧
    (∀ a, wt 5 a ≤ 25 → ∃ x ∈ preOpts5, x.1 = a) ∧
    (∀ a, wt 6 a ≤ 25 → ∃ x ∈ preOpts6, x.1 = a) := by
  have haux :
      (∀ a < 12, wt 0 a ≤ 25 → ∃ x ∈ preOpts0, x.1 = a) ∧
      (∀ a < 7, wt 1 a ≤ 25 → ∃ x ∈ preOpts1, x.1 = a) ∧
      (∀ a < 5, wt 2 a ≤ 25 → ∃ x ∈ preOpts2, x.1 = a) ∧
      (∀ a < 4, wt 3 a ≤ 25 → ∃ x ∈ preOpts3, x.1 = a) ∧
      (∀ a < 3, wt 4 a ≤ 25 → ∃ x ∈ preOpts4, x.1 = a) ∧
      (∀ a < 3, wt 5 a ≤ 25 → ∃ x ∈ preOpts5, x.1 = a) ∧
      (∀ a < 3, wt 6 a ≤ 25 → ∃ x ∈ preOpts6, x.1 = a) := by decide +kernel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a h; by_cases hlt : a < 12
    · exact haux.1 a hlt h
    · have h26 : wt 0 a = 26 := wt_eq_26_of_out (i := ⟨0, by omega⟩) (a := a)
        (Or.inr (by change hiTable.getD 0 0 < a; have : hiTable.getD 0 0 = 11 := rfl; omega))
      omega
  · intro a h; by_cases hlt : a < 7
    · exact haux.2.1 a hlt h
    · have h26 : wt 1 a = 26 := wt_eq_26_of_out (i := ⟨1, by omega⟩) (a := a)
        (Or.inr (by change hiTable.getD 1 0 < a; have : hiTable.getD 1 0 = 6 := rfl; omega))
      omega
  · intro a h; by_cases hlt : a < 5
    · exact haux.2.2.1 a hlt h
    · have h26 : wt 2 a = 26 := wt_eq_26_of_out (i := ⟨2, by omega⟩) (a := a)
        (Or.inr (by change hiTable.getD 2 0 < a; have : hiTable.getD 2 0 = 4 := rfl; omega))
      omega
  · intro a h; by_cases hlt : a < 4
    · exact haux.2.2.2.1 a hlt h
    · have h26 : wt 3 a = 26 := wt_eq_26_of_out (i := ⟨3, by omega⟩) (a := a)
        (Or.inr (by change hiTable.getD 3 0 < a; have : hiTable.getD 3 0 = 3 := rfl; omega))
      omega
  · intro a h; by_cases hlt : a < 3
    · exact haux.2.2.2.2.1 a hlt h
    · have h26 : wt 4 a = 26 := wt_eq_26_of_out (i := ⟨4, by omega⟩) (a := a)
        (Or.inr (by change hiTable.getD 4 0 < a; have : hiTable.getD 4 0 = 2 := rfl; omega))
      omega
  · intro a h; by_cases hlt : a < 3
    · exact haux.2.2.2.2.2.1 a hlt h
    · have h26 : wt 5 a = 26 := wt_eq_26_of_out (i := ⟨5, by omega⟩) (a := a)
        (Or.inr (by change hiTable.getD 5 0 < a; have : hiTable.getD 5 0 = 2 := rfl; omega))
      omega
  · intro a h; by_cases hlt : a < 3
    · exact haux.2.2.2.2.2.2 a hlt h
    · have h26 : wt 6 a = 26 := wt_eq_26_of_out (i := ⟨6, by omega⟩) (a := a)
        (Or.inr (by change hiTable.getD 6 0 < a; have : hiTable.getD 6 0 = 2 := rfl; omega))
      omega

private lemma wt_mid_forced :
    (∀ i : Fin 25, 7 ≤ i.1 → i.1 ≤ 15 → ∀ a < 2, wt i.1 a ≤ 25 → a = 1) ∧
    (∀ i : Fin 25, 16 ≤ i.1 → ∀ a < 2, wt i.1 a ≤ 25 → a = 0 ∨ a = 1) ∧
    (wt 17 0 + wt 18 0 + wt 19 0 + wt 20 0 = 39) ∧
    (wt 21 1 + wt 22 1 + wt 23 1 + wt 24 1 = 28) := by decide +kernel

private lemma mid_const_rel :
    M_C = MC_red * (∏ i ∈ Finset.Ico 7 18, p25 i) ∧
    d_C = dC_red * 2 ^ 11 ∧
    tB_C_int = (∑ i ∈ Finset.range 7, 27720 / (eC i + 1)) +
               (∑ i ∈ Finset.Ico 18 24, 27720 / (eC i + 1)) := by
  have heC_mid : ∀ j : Fin 25, 7 ≤ j.1 → j.1 < 18 → eC j.1 = 1 := by decide +kernel
  have heC24 : eC 24 = 0 := by decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · unfold M_C
    rw [prod_pr_eq_p25 eC, Finset.prod_range_succ, heC24, pow_zero, mul_one,
        ← Finset.prod_range_mul_prod_Ico _ (by omega : 18 ≤ 24),
        ← Finset.prod_range_mul_prod_Ico _ (by omega : 7 ≤ 18)]
    have hmid : ∏ i ∈ Finset.Ico 7 18, p25 i ^ eC i = ∏ i ∈ Finset.Ico 7 18, p25 i := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi' := Finset.mem_Ico.mp hi
      rw [heC_mid ⟨i, by omega⟩ hi'.1 hi'.2, pow_one]
    have hred : (∏ i ∈ Finset.range 7, p25 i ^ eC i) * (∏ i ∈ Finset.Ico 18 24, p25 i ^ eC i) = MC_red := by
      rw [ico_18_24]
      simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul]
      decide +kernel
    rw [hmid]
    linarith [show (∏ i ∈ Finset.range 7, p25 i ^ eC i) * (∏ i ∈ Finset.Ico 7 18, p25 i) *
        (∏ i ∈ Finset.Ico 18 24, p25 i ^ eC i) =
      ((∏ i ∈ Finset.range 7, p25 i ^ eC i) * (∏ i ∈ Finset.Ico 18 24, p25 i ^ eC i)) *
        (∏ i ∈ Finset.Ico 7 18, p25 i) by ring,
      congrArg (· * ∏ i ∈ Finset.Ico 7 18, p25 i) hred]
  · decide
  · rw [ico_18_24]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    decide +kernel

private lemma checkLeaves_elim
    {x0 x1 x2 x3 x4 x5 x6 tk : ℕ × ℕ × ℕ × ℕ × ℕ}
    (hx0 : x0 ∈ preOpts0) (hx1 : x1 ∈ preOpts1) (hx2 : x2 ∈ preOpts2)
    (hx3 : x3 ∈ preOpts3) (hx4 : x4 ∈ preOpts4) (hx5 : x5 ∈ preOpts5)
    (hx6 : x6 ∈ preOpts6) (htk : tk ∈ tailOpts)
    (ha10 : x1.1 ≤ x0.1) (ha21 : x2.1 ≤ x1.1) (ha32 : x3.1 ≤ x2.1)
    (ha43 : x4.1 ≤ x3.1) (ha54 : x5.1 ≤ x4.1) (ha65 : x6.1 ≤ x5.1)
    (hw_tot : x0.2.1 + x1.2.1 + x2.2.1 + x3.2.1 + x4.2.1 + x5.2.1 + x6.2.1 + tk.2.1 ≤ 25)
    (hm_lt : (x0.2.2.1 * x1.2.2.1 * x2.2.2.1 * x3.2.2.1 * x4.2.2.1 * x5.2.2.1 * x6.2.2.1) * tk.2.2.1 < MC_red) :
    ((x0.2.2.2.1 * x1.2.2.2.1 * x2.2.2.2.1 * x3.2.2.2.1 *
        x4.2.2.2.1 * x5.2.2.2.1 * x6.2.2.2.1) * tk.2.2.2.1 < dC_red) ∨
      ((x0.2.2.2.1 * x1.2.2.2.1 * x2.2.2.2.1 * x3.2.2.2.1 *
          x4.2.2.2.1 * x5.2.2.2.1 * x6.2.2.2.1) * tk.2.2.2.1 = dC_red ∧
        (x0.2.2.2.2 + x1.2.2.2.2 + x2.2.2.2.2 + x3.2.2.2.2 +
          x4.2.2.2.2 + x5.2.2.2.2 + x6.2.2.2.2) + tk.2.2.2.2 < tB_C_int) := by
  have hleaf := checkLeaves_true
  unfold checkLeaves at hleaf
  simp only [List.all_eq_true] at hleaf
  have hstep := hleaf x0 hx0 x1 hx1
  have hna10 : ¬ (x1.1 > x0.1) := by omega
  have hna21 : ¬ (x2.1 > x1.1) := by omega
  have hna32 : ¬ (x3.1 > x2.1) := by omega
  have hna43 : ¬ (x4.1 > x3.1) := by omega
  have hna54 : ¬ (x5.1 > x4.1) := by omega
  have hna65 : ¬ (x6.1 > x5.1) := by omega
  have hw1 : ¬ (x0.2.1 + x1.2.1 > 25) := by omega
  have hw2 : ¬ (x0.2.1 + x1.2.1 + x2.2.1 > 25) := by omega
  have hw3 : ¬ (x0.2.1 + x1.2.1 + x2.2.1 + x3.2.1 > 25) := by omega
  have hw4 : ¬ (x0.2.1 + x1.2.1 + x2.2.1 + x3.2.1 + x4.2.1 > 25) := by omega
  have hw5 : ¬ (x0.2.1 + x1.2.1 + x2.2.1 + x3.2.1 + x4.2.1 + x5.2.1 > 25) := by omega
  have hw6 : ¬ (x0.2.1 + x1.2.1 + x2.2.1 + x3.2.1 + x4.2.1 + x5.2.1 + x6.2.1 > 25) := by omega
  have hwt : ¬ (x0.2.1 + x1.2.1 + x2.2.1 + x3.2.1 + x4.2.1 + x5.2.1 + x6.2.1 + tk.2.1 > 25) := by omega
  simp only [hna10, hw1, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    List.all_eq_true] at hstep
  have hstep := hstep x2 hx2
  simp only [hna21, hw2, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    List.all_eq_true] at hstep
  have hstep := hstep x3 hx3
  simp only [hna32, hw3, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    List.all_eq_true] at hstep
  have hstep := hstep x4 hx4
  simp only [hna43, hw4, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    List.all_eq_true] at hstep
  have hstep := hstep x5 hx5
  simp only [hna54, hw5, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    List.all_eq_true] at hstep
  have hstep := hstep x6 hx6
  simp only [hna65, hw6, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    List.all_eq_true] at hstep
  have hstep := hstep tk htk
  simp only [hwt, ↓reduceIte] at hstep
  change (if (x0.2.2.1 * x1.2.2.1 * x2.2.2.1 * x3.2.2.1 * x4.2.2.1 * x5.2.2.1 * x6.2.2.1) * tk.2.2.1 < MC_red then
    (decide ((x0.2.2.2.1 * x1.2.2.2.1 * x2.2.2.2.1 * x3.2.2.2.1 *
        x4.2.2.2.1 * x5.2.2.2.1 * x6.2.2.2.1) * tk.2.2.2.1 < dC_red) ||
      ((x0.2.2.2.1 * x1.2.2.2.1 * x2.2.2.2.1 * x3.2.2.2.1 *
          x4.2.2.2.1 * x5.2.2.2.1 * x6.2.2.2.1) * tk.2.2.2.1 == dC_red &&
        decide ((x0.2.2.2.2 + x1.2.2.2.2 + x2.2.2.2.2 + x3.2.2.2.2 +
          x4.2.2.2.2 + x5.2.2.2.2 + x6.2.2.2.2) + tk.2.2.2.2 < tB_C_int))) else true) = true at hstep
  rw [if_pos hm_lt] at hstep
  simpa [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] using hstep

private lemma hiTable_ge7 : ∀ j : Fin 25, 7 ≤ j.1 → hiTable.getD j.1 0 = 1 := by decide +kernel
private lemma hiTable_ge21 : ∀ k : Fin 25, 21 ≤ k.1 → hiTable.getD k.1 0 = 1 := by decide +kernel
private lemma hiTable_0 : hiTable.getD 0 0 = 11 := rfl
private lemma hiTable_16 : hiTable.getD 16 0 = 1 := rfl
private lemma hiTable_17 : hiTable.getD 17 0 = 1 := rfl
private lemma ico_17_21 : Finset.Ico 17 21 = {17, 18, 19, 20} := by
  ext x; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
private lemma ico_21_25 : Finset.Ico 21 25 = {21, 22, 23, 24} := by
  ext x; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
private lemma div_27720_le11 : ∀ k ≤ 11, k + 1 ∣ 27720 := by decide +kernel
private lemma eC_mid_eq_one : ∀ j : Fin 25, 7 ≤ j.1 → j.1 < 18 → eC j.1 = 1 := by decide +kernel
private lemma eC_24_eq_zero : eC 24 = 0 := rfl

private lemma tailOpts_has (x : ℕ) (h1 : 18 ≤ x) (h2 : x ≤ 24) : ∃ t ∈ tailOpts, t.1 = x := by
  interval_cases x
  · exact ⟨(18, 21, 1, 1, 166320), by simp [tailOpts], rfl⟩
  · exact ⟨(19, 10, 67, 2, 152460), by simp [tailOpts], rfl⟩
  · exact ⟨(20, 4, 4757, 4, 138600), by simp [tailOpts], rfl⟩
  · exact ⟨(21, 0, 347261, 8, 124740), by simp [tailOpts], rfl⟩
  · exact ⟨(22, 0, 27433619, 16, 110880), by simp [tailOpts], rfl⟩
  · exact ⟨(23, 4, 2276990377, 32, 97020), by simp [tailOpts], rfl⟩
  · exact ⟨(24, 13, 202652143553, 64, 83160), by simp [tailOpts], rfl⟩

private lemma ramanujan_antitone_cert (e : ℕ → ℕ)
    (hanti : Antitone e)
    (hzero : ∀ i, ω ≤ i → e i = 0)
    (hM : (∏ i ∈ Finset.range ω, pr i ^ e i) < M_C) :
    (∏ i ∈ Finset.range ω, (e i + 1)) < d_C ∨
      ((∏ i ∈ Finset.range ω, (e i + 1)) = d_C ∧
        (∀ i < ω, e i + 1 ∣ 27720) ∧
        (∑ i ∈ Finset.range ω, 27720 / (e i + 1)) <
          (∑ i ∈ Finset.range ω, 27720 / (eC i + 1))) := by
  by_cases hd : (∏ i ∈ Finset.range ω, (e i + 1)) < d_C
  · exact Or.inl hd
  push_neg at hd
  have hW : (∑ i ∈ Finset.range 25, wt i (e i)) ≤ 25 := sum_wt_le_25 e hM hd
  have hwi : ∀ i < 25, wt i (e i) ≤ 25 := fun i hi =>
    le_trans (Finset.single_le_sum (f := fun j => wt j (e j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)) hW
  -- Bound e i <= hiTable i for all i < 25
  have he_le_hi : ∀ i : Fin 25, e i.1 ≤ hiTable.getD i.1 0 := by
    intro i
    by_contra hgt
    have hgt' : hiTable.getD i.1 0 < e i.1 := Nat.lt_of_not_le hgt
    have h26 : wt i.1 (e i.1) = 26 := wt_eq_26_of_out (i := i) (a := e i.1) (Or.inr hgt')
    have h25 : wt i.1 (e i.1) ≤ 25 := hwi i.1 i.2
    rw [h26] at h25
    exact absurd h25 (by decide)
  -- Forced middle e 7 = ... = e 15 = 1
  have he7_15 : ∀ i, 7 ≤ i → i ≤ 15 → e i = 1 := by
    intro i h7 h15
    have hi25 : i < 25 := Nat.lt_of_le_of_lt h15 (by decide)
    have hle1 : e i ≤ 1 := by
      have h := he_le_hi ⟨i, hi25⟩
      dsimp only at h
      rwa [hiTable_ge7 ⟨i, hi25⟩ h7] at h
    exact wt_mid_forced.1 ⟨i, hi25⟩ h7 h15 (e i) (Nat.lt_succ_of_le hle1) (hwi i hi25)
  -- Forced e 17 = 1 and e 16 = 1
  have he17 : e 17 = 1 := by
    have hle1 : e 17 ≤ 1 := by
      have h := he_le_hi ⟨17, by decide⟩
      dsimp only at h
      rwa [hiTable_17] at h
    by_contra hne
    have h0 : e 17 = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hle1 hne))
    have h18 : e 18 = 0 := Nat.eq_zero_of_le_zero (h0 ▸ hanti (by decide : 17 ≤ 18))
    have h19 : e 19 = 0 := Nat.eq_zero_of_le_zero (h0 ▸ hanti (by decide : 17 ≤ 19))
    have h20 : e 20 = 0 := Nat.eq_zero_of_le_zero (h0 ▸ hanti (by decide : 17 ≤ 20))
    have hsub : Finset.Ico 17 21 ⊆ Finset.range 25 := by
      intro x hx; simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; exact Nat.lt_trans hx.2 (by decide)
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      (f := fun i => wt i (e i))
    have h4 : ∑ i ∈ Finset.Ico 17 21, wt i (e i) =
        wt 17 0 + wt 18 0 + wt 19 0 + wt 20 0 := by
      rw [ico_17_21]; simp [h0, h18, h19, h20]; ring
    rw [h4, wt_mid_forced.2.2.1] at hsum
    exact absurd (le_trans hsum hW) (by decide)
  have he16 : e 16 = 1 := by
    have hge : 1 ≤ e 16 := he17 ▸ hanti (by decide : 16 ≤ 17)
    have hle : e 16 ≤ 1 := by
      have h := he_le_hi ⟨16, by decide⟩
      dsimp only at h
      rwa [hiTable_16] at h
    exact le_antisymm hle hge
  -- Forced e 24 = 0, hence e i = 0 for all i >= 24
  have he24 : e 24 = 0 := by
    by_contra hne
    have hge : 1 ≤ e 24 := Nat.pos_of_ne_zero hne
    have h1 : ∀ j, 21 ≤ j → j ≤ 24 → e j = 1 := by
      intro j h21 h24
      have hj25 : j < 25 := Nat.lt_succ_of_le h24
      have hjge : 1 ≤ e j := le_trans hge (hanti h24)
      have hjle : e j ≤ 1 := by
        have h := he_le_hi ⟨j, hj25⟩
        dsimp only at h
        rwa [hiTable_ge21 ⟨j, hj25⟩ h21] at h
      exact le_antisymm hjle hjge
    have hsub : Finset.Ico 21 25 ⊆ Finset.range 25 := by
      intro x hx; simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; exact hx.2
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      (f := fun i => wt i (e i))
    have h4 : ∑ i ∈ Finset.Ico 21 25, wt i (e i) =
        wt 21 1 + wt 22 1 + wt 23 1 + wt 24 1 := by
      rw [ico_21_25]; simp [h1 21 (by decide) (by decide), h1 22 (by decide) (by decide),
        h1 23 (by decide) (by decide), h1 24 (by decide) (by decide)]; ring
    rw [h4, wt_mid_forced.2.2.2] at hsum
    exact absurd (le_trans hsum hW) (by decide)
  have he_ge24 : ∀ i, 24 ≤ i → e i = 0 := fun i hi =>
    Nat.eq_zero_of_le_zero (he24 ▸ hanti hi)
  have he_mid : ∀ i ∈ Finset.Ico 7 18, e i = 1 := by
    intro i hi
    simp only [Finset.mem_Ico] at hi
    by_cases h15 : i ≤ 15
    · exact he7_15 i hi.1 h15
    · by_cases h16 : i = 16
      · rw [h16]; exact he16
      · have : i = 17 := by omega
        rw [this]; exact he17
  -- Tail index k ∈ {18..24} such that e j = 1 for 18 <= j < k and 0 for k <= j < 24
  have htail_k : ∃ k ∈ tailOpts, ∀ j ∈ Finset.Ico 18 24, e j = if j < k.1 then 1 else 0 := by
    have hle1 : ∀ j, 18 ≤ j → j < 24 → e j ≤ 1 := fun j h18 _ =>
      he17 ▸ hanti (by omega : 17 ≤ j)
    have hmk (k : ℕ) (hk1 : 18 ≤ k) (hk2 : k ≤ 24)
        (hhi : ∀ j, 18 ≤ j → j < k → e j = 1) (hlo : ∀ j, k ≤ j → j < 24 → e j = 0) :
        ∃ t ∈ tailOpts, ∀ j ∈ Finset.Ico 18 24, e j = if j < t.1 then 1 else 0 := by
      rcases tailOpts_has k hk1 hk2 with ⟨t, ht, rfl⟩
      refine ⟨t, ht, fun j hj => ?_⟩
      simp only [Finset.mem_Ico] at hj
      split_ifs with hlt
      · exact hhi j hj.1 hlt
      · exact hlo j (by omega) hj.2
    by_cases h18 : e 18 = 0
    · exact hmk 18 (by omega) (by omega) (fun j _ _ => by omega)
        (fun j hj _ => Nat.eq_zero_of_le_zero (h18 ▸ hanti hj))
    · by_cases h19 : e 19 = 0
      · exact hmk 19 (by omega) (by omega)
          (fun j hj1 hj2 => by
            have hj18 : j = 18 := by omega
            have hle := hle1 18 (by omega) (by omega)
            rw [hj18]; omega)
          (fun j hj _ => Nat.eq_zero_of_le_zero (h19 ▸ hanti hj))
      · by_cases h20 : e 20 = 0
        · exact hmk 20 (by omega) (by omega)
            (fun j hj1 hj2 => by have := hle1 j hj1 (by omega); have := hanti (by omega : j ≤ 19); omega)
            (fun j hj _ => Nat.eq_zero_of_le_zero (h20 ▸ hanti hj))
        · by_cases h21 : e 21 = 0
          · exact hmk 21 (by omega) (by omega)
              (fun j hj1 hj2 => by have := hle1 j hj1 (by omega); have := hanti (by omega : j ≤ 20); omega)
              (fun j hj _ => Nat.eq_zero_of_le_zero (h21 ▸ hanti hj))
          · by_cases h22 : e 22 = 0
            · exact hmk 22 (by omega) (by omega)
                (fun j hj1 hj2 => by have := hle1 j hj1 (by omega); have := hanti (by omega : j ≤ 21); omega)
                (fun j hj _ => Nat.eq_zero_of_le_zero (h22 ▸ hanti hj))
            · by_cases h23 : e 23 = 0
              · exact hmk 23 (by omega) (by omega)
                  (fun j hj1 hj2 => by have := hle1 j hj1 (by omega); have := hanti (by omega : j ≤ 22); omega)
                  (fun j hj _ => Nat.eq_zero_of_le_zero (h23 ▸ hanti hj))
              · exact hmk 24 (by omega) (by omega)
                  (fun j hj1 hj2 => by have := hle1 j hj1 (by omega); have := hanti (by omega : j ≤ 23); omega)
                  (fun j hj1 hj2 => by omega)
  rcases htail_k with ⟨tk, htk_mem, htk_eq⟩
  -- Extract prefix tuples from pre_complete
  rcases pre_complete.1 (e 0) (hwi 0 (by omega)) with ⟨x0, hx0, he0⟩
  rcases pre_complete.2.1 (e 1) (hwi 1 (by omega)) with ⟨x1, hx1, he1⟩
  rcases pre_complete.2.2.1 (e 2) (hwi 2 (by omega)) with ⟨x2, hx2, he2⟩
  rcases pre_complete.2.2.2.1 (e 3) (hwi 3 (by omega)) with ⟨x3, hx3, he3⟩
  rcases pre_complete.2.2.2.2.1 (e 4) (hwi 4 (by omega)) with ⟨x4, hx4, he4⟩
  rcases pre_complete.2.2.2.2.2.1 (e 5) (hwi 5 (by omega)) with ⟨x5, hx5, he5⟩
  rcases pre_complete.2.2.2.2.2.2 (e 6) (hwi 6 (by omega)) with ⟨x6, hx6, he6⟩
  have hs0 := preOpts_sound.1 x0 hx0
  have hs1 := preOpts_sound.2.1 x1 hx1
  have hs2 := preOpts_sound.2.2.1 x2 hx2
  have hs3 := preOpts_sound.2.2.2.1 x3 hx3
  have hs4 := preOpts_sound.2.2.2.2.1 x4 hx4
  have hs5 := preOpts_sound.2.2.2.2.2.1 x5 hx5
  have hs6 := preOpts_sound.2.2.2.2.2.2 x6 hx6
  have hst := tailOpts_sound tk htk_mem
  -- Weight sum <= 25 for prefix + tail
  have hw_tot : x0.2.1 + x1.2.1 + x2.2.1 + x3.2.1 + x4.2.1 + x5.2.1 + x6.2.1 + tk.2.1 ≤ 25 := by
    have hsub : Finset.range 7 ∪ Finset.Ico 18 24 ⊆ Finset.range 25 := by
      intro i hi; simp at hi ⊢; omega
    have hdisj : Disjoint (Finset.range 7) (Finset.Ico 18 24) := by
      rw [Finset.disjoint_left]; intro i h1 h2; simp at h1 h2; omega
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      (f := fun i => wt i (e i))
    rw [Finset.sum_union hdisj] at hle
    have hpre : ∑ i ∈ Finset.range 7, wt i (e i) =
        x0.2.1 + x1.2.1 + x2.2.1 + x3.2.1 + x4.2.1 + x5.2.1 + x6.2.1 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      rw [hs0.1, hs1.1, hs2.1, hs3.1, hs4.1, hs5.1, hs6.1, he0, he1, he2, he3, he4, he5, he6]
    have htl : ∑ i ∈ Finset.Ico 18 24, wt i (e i) = tk.2.1 := by
      rw [hst.1]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [htk_eq j hj]
    rw [hpre, htl] at hle
    exact le_trans hle hW
  -- Compute M', d', and sum of 27720/(e i + 1) in terms of reduced quantities
  set mp := x0.2.2.1 * x1.2.2.1 * x2.2.2.1 * x3.2.2.1 * x4.2.2.1 * x5.2.2.1 * x6.2.2.1
  set dp := x0.2.2.2.1 * x1.2.2.2.1 * x2.2.2.2.1 * x3.2.2.2.1 *
    x4.2.2.2.1 * x5.2.2.2.1 * x6.2.2.2.1
  set sp := x0.2.2.2.2 + x1.2.2.2.2 + x2.2.2.2.2 + x3.2.2.2.2 +
    x4.2.2.2.2 + x5.2.2.2.2 + x6.2.2.2.2
  have hm_lt : mp * tk.2.2.1 < MC_red := by
    have hM_eq : (∏ i ∈ Finset.range ω, pr i ^ e i) =
        (mp * tk.2.2.1) * (∏ i ∈ Finset.Ico 7 18, p25 i) := by
      have hcut : ∏ i ∈ Finset.range ω, pr i ^ e i = ∏ i ∈ Finset.range 24, pr i ^ e i := by
        symm
        refine Finset.prod_subset (Finset.range_mono (le_trans (by decide : 24 ≤ 25) le_ω)) fun i _ hi24 => ?_
        have : 24 ≤ i := by simp at hi24; omega
        rw [he_ge24 i this, pow_zero]
      rw [hcut, ← Finset.prod_range_mul_prod_Ico _ (by decide : 18 ≤ 24),
          ← Finset.prod_range_mul_prod_Ico _ (by decide : 7 ≤ 18)]
      have h1 : ∏ i ∈ Finset.range 7, pr i ^ e i = mp := by
        simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, mp]
        rw [pr_eq_p25 0 (by decide), pr_eq_p25 1 (by decide), pr_eq_p25 2 (by decide),
            pr_eq_p25 3 (by decide), pr_eq_p25 4 (by decide), pr_eq_p25 5 (by decide),
            pr_eq_p25 6 (by decide), hs0.2.1, hs1.2.1, hs2.2.1, hs3.2.1, hs4.2.1, hs5.2.1, hs6.2.1,
            he0, he1, he2, he3, he4, he5, he6]
      have h2 : ∏ i ∈ Finset.Ico 7 18, pr i ^ e i = ∏ i ∈ Finset.Ico 7 18, p25 i := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hi25 : i < 25 := lt_trans (Finset.mem_Ico.mp hi).2 (by decide)
        rw [pr_eq_p25 i hi25, he_mid i hi, pow_one]
      have h3 : ∏ i ∈ Finset.Ico 18 24, pr i ^ e i = tk.2.2.1 := by
        rw [hst.2.1]
        refine Finset.prod_congr rfl fun i hi => ?_
        have hi25 : i < 25 := lt_trans (Finset.mem_Ico.mp hi).2 (by decide)
        rw [pr_eq_p25 i hi25, htk_eq i hi]
      rw [h1, h2, h3]; exact mul_rearr_u1 _ _ _
    rw [hM_eq, mid_const_rel.1] at hM
    exact Nat.lt_of_mul_lt_mul_right hM
  have hd_eq : (∏ i ∈ Finset.range ω, (e i + 1)) = (dp * tk.2.2.2.1) * 2 ^ 11 := by
    have hcut : ∏ i ∈ Finset.range ω, (e i + 1) = ∏ i ∈ Finset.range 24, (e i + 1) := by
      symm
      refine Finset.prod_subset (Finset.range_mono (le_trans (by decide : 24 ≤ 25) le_ω)) fun i _ hi24 => ?_
      have : 24 ≤ i := by simp at hi24; omega
      rw [he_ge24 i this]; rfl
    rw [hcut, ← Finset.prod_range_mul_prod_Ico _ (by decide : 18 ≤ 24),
        ← Finset.prod_range_mul_prod_Ico _ (by decide : 7 ≤ 18)]
    have h1 : ∏ i ∈ Finset.range 7, (e i + 1) = dp := by
      simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, dp]
      rw [hs0.2.2.1, hs1.2.2.1, hs2.2.2.1, hs3.2.2.1, hs4.2.2.1, hs5.2.2.1, hs6.2.2.1,
          he0, he1, he2, he3, he4, he5, he6]
    have h2 : ∏ i ∈ Finset.Ico 7 18, (e i + 1) = 2 ^ 11 := by
      have : ∏ i ∈ Finset.Ico 7 18, (e i + 1) = ∏ _i ∈ Finset.Ico 7 18, 2 :=
        Finset.prod_congr rfl fun i hi => by rw [he_mid i hi]
      rw [this, Finset.prod_const, Nat.card_Ico]
    have h3 : ∏ i ∈ Finset.Ico 18 24, (e i + 1) = tk.2.2.2.1 := by
      rw [hst.2.2.1]
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [htk_eq i hi]
    rw [h1, h2, h3]; exact mul_rearr_u1 _ _ _
  -- Now extract the boolean result from checkLeaves_elim!
  have ha10 : x1.1 ≤ x0.1 := by rw [he0, he1]; exact hanti (by decide : 0 ≤ 1)
  have ha21 : x2.1 ≤ x1.1 := by rw [he1, he2]; exact hanti (by decide : 1 ≤ 2)
  have ha32 : x3.1 ≤ x2.1 := by rw [he2, he3]; exact hanti (by decide : 2 ≤ 3)
  have ha43 : x4.1 ≤ x3.1 := by rw [he3, he4]; exact hanti (by decide : 3 ≤ 4)
  have ha54 : x5.1 ≤ x4.1 := by rw [he4, he5]; exact hanti (by decide : 4 ≤ 5)
  have ha65 : x6.1 ≤ x5.1 := by rw [he5, he6]; exact hanti (by decide : 5 ≤ 6)
  have hres :
      (dp * tk.2.2.2.1 < dC_red) ∨ (dp * tk.2.2.2.1 = dC_red ∧ sp + tk.2.2.2.2 < tB_C_int) :=
    checkLeaves_elim hx0 hx1 hx2 hx3 hx4 hx5 hx6 htk_mem ha10 ha21 ha32 ha43 ha54 ha65 hw_tot hm_lt
  rcases hres with hlt_d | ⟨heq_d, hlt_s⟩
  · exfalso
    rw [hd_eq, mid_const_rel.2.1] at hd
    have hle_d : dC_red ≤ dp * tk.2.2.2.1 := Nat.le_of_mul_le_mul_right hd (pow_pos (by decide) 11)
    exact not_lt_of_ge hle_d hlt_d
  · refine Or.inr ⟨?_, ?_, ?_⟩
    · rw [hd_eq, mid_const_rel.2.1, heq_d]
    · intro i _
      have he0_le : e 0 ≤ 11 := by
        have := he_le_hi ⟨0, by omega⟩
        dsimp only at this
        rwa [hiTable_0] at this
      have hei : e i ≤ 11 := le_trans (hanti (Nat.zero_le i)) he0_le
      exact div_27720_le11 (e i) hei
    · -- Compare full range ω sums of 27720 / (e i + 1) vs 27720 / (eC i + 1)
      have hsplit_sum (g : ℕ → ℕ) :
          ∑ i ∈ Finset.range ω, 27720 / (g i + 1) =
            (∑ i ∈ Finset.range 7, 27720 / (g i + 1)) +
            (∑ i ∈ Finset.Ico 7 18, 27720 / (g i + 1)) +
            (∑ i ∈ Finset.Ico 18 24, 27720 / (g i + 1)) +
            (∑ i ∈ Finset.Ico 24 ω, 27720 / (g i + 1)) := by
        rw [← Finset.sum_range_add_sum_Ico _ (le_trans (by decide : 24 ≤ 25) le_ω),
            ← Finset.sum_range_add_sum_Ico _ (by decide : 18 ≤ 24),
            ← Finset.sum_range_add_sum_Ico _ (by decide : 7 ≤ 18)]
      rw [hsplit_sum e, hsplit_sum eC]
      have hmid_eq :
          ∑ i ∈ Finset.Ico 7 18, 27720 / (e i + 1) =
          ∑ i ∈ Finset.Ico 7 18, 27720 / (eC i + 1) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_Ico.mp hi
        rw [he_mid i hi, eC_mid_eq_one ⟨i, by omega⟩ hi'.1 hi'.2]
      have hfar_eq :
          ∑ i ∈ Finset.Ico 24 ω, 27720 / (e i + 1) =
          ∑ i ∈ Finset.Ico 24 ω, 27720 / (eC i + 1) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi24 : 24 ≤ i := (Finset.mem_Ico.mp hi).1
        have heC0 : eC i = 0 := by
          by_cases h25 : i < 25
          · have : i = 24 := by omega
            rw [this]; exact eC_24_eq_zero
          · exact eC_eq_zero_of_ge (by omega)
        rw [he_ge24 i hi24, heC0]
      have hs_pre : ∑ i ∈ Finset.range 7, 27720 / (e i + 1) = sp := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, sp]
        rw [hs0.2.2.2, hs1.2.2.2, hs2.2.2.2, hs3.2.2.2, hs4.2.2.2, hs5.2.2.2, hs6.2.2.2,
            he0, he1, he2, he3, he4, he5, he6]
      have hs_tl : ∑ i ∈ Finset.Ico 18 24, 27720 / (e i + 1) = tk.2.2.2.2 := by
        rw [hst.2.2.2]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [htk_eq i hi]
      rw [hmid_eq, hfar_eq, hs_pre, hs_tl]
      have hC_tot := mid_const_rel.2.2
      linarith [hlt_s, hC_tot]

/-! ### Part 7: Rearrangement of prime factors & polynomial divisor comparison -/

private lemma card_divisors_pow_eq {m k : ℕ} (hm : 0 < m) (hk : 1 ≤ k) :
    (m ^ k).divisors.card = ∏ p ∈ m.primeFactors, (k * m.factorization p + 1) := by
  rw [Nat.card_divisors (pow_ne_zero k (ne_of_gt hm)),
      Nat.primeFactors_pow m (by omega), Nat.factorization_pow]
  simp [Finsupp.smul_apply]

private lemma prod_k_mul_add_one_bound (n : ℕ) (f : Fin n → ℕ) (k : ℕ) :
    ∏ i : Fin n, (k * f i + 1) =
      ∑ t ∈ (Finset.univ : Finset (Fin n)).powerset, k ^ t.card * (∏ i ∈ t, f i) := by
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const]

private lemma eventually_prod_lt_of_lead_lt {n : ℕ} (f h : Fin n → ℕ)
    (hf : ∀ i, 1 ≤ f i) (hh : ∀ i, 1 ≤ h i)
    (hlt : (∏ i : Fin n, f i) < (∏ i : Fin n, h i)) :
    ∃ K : ℕ, ∀ k ≥ K, (∏ i : Fin n, (k * f i + 1)) < (∏ i : Fin n, (k * h i + 1)) := by
  let S := (Finset.univ : Finset (Fin n)).powerset.erase Finset.univ
  let C := ∑ t ∈ S, ∏ i ∈ t, f i
  refine ⟨C + 1, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := by omega
  rw [prod_k_mul_add_one_bound, prod_k_mul_add_one_bound]
  have huniv : Finset.univ ∈ (Finset.univ : Finset (Fin n)).powerset := Finset.mem_powerset_self _
  have hL : ∑ t ∈ (Finset.univ : Finset (Fin n)).powerset, k ^ t.card * ∏ i ∈ t, f i =
      k ^ n * (∏ i : Fin n, f i) + ∑ t ∈ S, k ^ t.card * ∏ i ∈ t, f i := by
    rw [← Finset.add_sum_erase _ _ huniv]
    simp [Finset.card_univ, S]
  have hR : k ^ n * (∏ i : Fin n, h i) ≤
      ∑ t ∈ (Finset.univ : Finset (Fin n)).powerset, k ^ t.card * ∏ i ∈ t, h i := by
    have := Finset.single_le_sum (fun _ _ => Nat.zero_le _) huniv
      (f := fun t : Finset (Fin n) => k ^ t.card * ∏ i ∈ t, h i)
    simpa [Finset.card_univ] using this
  have hS : ∑ t ∈ S, k ^ t.card * ∏ i ∈ t, f i ≤ k ^ (n - 1) * C := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => ?_
    have hlt_n : t.card < n := by
      have hsub : t ⊂ Finset.univ :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, (Finset.mem_erase.mp ht).1⟩
      simpa [Finset.card_univ] using Finset.card_lt_card hsub
    have hpow : k ^ t.card ≤ k ^ (n - 1) := Nat.pow_le_pow_right hk1 (by omega)
    exact Nat.mul_le_mul_right _ hpow
  have hn_pos : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0; simp at hlt
  have hkn : k ^ n = k ^ (n - 1) * k := by
    rw [← pow_succ, Nat.sub_add_cancel hn_pos]
  rw [hL]
  calc k ^ n * (∏ i : Fin n, f i) + ∑ t ∈ S, k ^ t.card * ∏ i ∈ t, f i
      ≤ k ^ n * (∏ i : Fin n, f i) + k ^ (n - 1) * C := Nat.add_le_add_left hS _
    _ < k ^ n * (∏ i : Fin n, f i) + k ^ (n - 1) * k := by
        exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos hk1 _)) _
    _ = k ^ n * ((∏ i : Fin n, f i) + 1) := by rw [← hkn]; ring
    _ ≤ k ^ n * (∏ i : Fin n, h i) := Nat.mul_le_mul_left _ hlt
    _ ≤ _ := hR

private lemma eventually_prod_lt_of_second_lt {n : ℕ} (hn : 2 ≤ n) (f h : Fin n → ℕ)
    (heq : (∏ i : Fin n, f i) = (∏ i : Fin n, h i))
    (hlt2 : (∑ i : Fin n, ∏ j ∈ Finset.univ.erase i, f j) <
            (∑ i : Fin n, ∏ j ∈ Finset.univ.erase i, h j)) :
    ∃ K : ℕ, ∀ k ≥ K, (∏ i : Fin n, (k * f i + 1)) < (∏ i : Fin n, (k * h i + 1)) := by
  let P := (Finset.univ : Finset (Fin n)).powerset
  let P1 := P.filter (fun t => t.card = n - 1)
  let P2 := P.filter (fun t => t.card ≤ n - 2)
  let C := ∑ t ∈ P2, ∏ i ∈ t, f i
  refine ⟨C + 1, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := by omega
  rw [prod_k_mul_add_one_bound, prod_k_mul_add_one_bound]
  -- Helper: split P into {univ}, P1, P2
  have hsplit (g : Fin n → ℕ) :
      ∑ t ∈ P, k ^ t.card * ∏ i ∈ t, g i =
        k ^ n * (∏ i : Fin n, g i) +
        k ^ (n - 1) * (∑ i : Fin n, ∏ j ∈ Finset.univ.erase i, g j) +
        ∑ t ∈ P2, k ^ t.card * ∏ i ∈ t, g i := by
    have huniv : Finset.univ ∈ P := Finset.mem_powerset_self _
    rw [← Finset.add_sum_erase _ _ huniv]
    have hdisj : Disjoint P1 P2 := by
      rw [Finset.disjoint_left]; intro t h1 h2
      simp only [P1, P2, Finset.mem_filter] at h1 h2; omega
    have hunion : P.erase Finset.univ = P1 ∪ P2 := by
      ext t
      simp only [Finset.mem_erase, Finset.mem_union, P1, P2, Finset.mem_filter]
      constructor
      · rintro ⟨hne, htP⟩
        have hlt : t.card < n := by
          simpa [Finset.card_univ] using Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hne⟩)
        by_cases h1 : t.card = n - 1
        · exact Or.inl ⟨htP, h1⟩
        · exact Or.inr ⟨htP, by omega⟩
      · rintro (⟨htP, h1⟩ | ⟨htP, h2⟩)
        · refine ⟨?_, htP⟩; rintro rfl; simp [Finset.card_univ] at h1; omega
        · refine ⟨?_, htP⟩; rintro rfl; simp [Finset.card_univ] at h2; omega
    rw [hunion, Finset.sum_union hdisj]
    have hP1 : ∑ t ∈ P1, k ^ t.card * ∏ i ∈ t, g i =
        k ^ (n - 1) * ∑ i : Fin n, ∏ j ∈ Finset.univ.erase i, g j := by
      rw [Finset.mul_sum]
      have himg : P1 = (Finset.univ : Finset (Fin n)).image (fun i => Finset.univ.erase i) := by
        ext t
        simp only [P1, P, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, hcard⟩
          have hc : (Finset.univ \ t).card = 1 := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
            omega
          rcases Finset.card_eq_one.mp hc with ⟨i, hi⟩
          refine ⟨i, ?_⟩
          ext j
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          constructor
          · intro hne
            by_contra hj
            have : j ∈ Finset.univ \ t := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩
            rw [hi, Finset.mem_singleton] at this
            exact hne this
          · intro hjt hji
            subst hji
            have : j ∈ Finset.univ \ t := by rw [hi]; exact Finset.mem_singleton_self j
            exact (Finset.mem_sdiff.mp this).2 hjt
        · rintro ⟨i, rfl⟩
          exact ⟨Finset.subset_univ _, by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]⟩
      rw [himg, Finset.sum_image]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      · intro i _ j _ hij
        dsimp only at hij
        by_contra hne
        have : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
        rw [← hij] at this
        exact (Finset.mem_erase.mp this).1 rfl
    simp only [Finset.card_univ, Fintype.card_fin, hP1]
    ring
  rw [hsplit f, hsplit h, heq]
  have hP2_le : ∑ t ∈ P2, k ^ t.card * ∏ i ∈ t, f i ≤ k ^ (n - 2) * C := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => ?_
    have hcard : t.card ≤ n - 2 := (Finset.mem_filter.mp ht).2
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hk1 hcard)
  have hk12 : k ^ (n - 1) = k ^ (n - 2) * k := by
    rw [← pow_succ]; congr 1; omega
  have htail_lt :
      k ^ (n - 1) * (∑ i : Fin n, ∏ j ∈ Finset.univ.erase i, f j) +
        ∑ t ∈ P2, k ^ t.card * ∏ i ∈ t, f i <
      k ^ (n - 1) * (∑ i : Fin n, ∏ j ∈ Finset.univ.erase i, h j) := by
    calc k ^ (n - 1) * (∑ i : Fin n, ∏ j ∈ Finset.univ.erase i, f j) +
            ∑ t ∈ P2, k ^ t.card * ∏ i ∈ t, f i
        ≤ k ^ (n - 1) * (∑ i : Fin n, ∏ j ∈ Finset.univ.erase i, f j) + k ^ (n - 2) * C :=
          Nat.add_le_add_left hP2_le _
      _ < k ^ (n - 1) * (∑ i : Fin n, ∏ j ∈ Finset.univ.erase i, f j) + k ^ (n - 2) * k :=
          Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos hk1 _)) _
      _ = k ^ (n - 1) * ((∑ i : Fin n, ∏ j ∈ Finset.univ.erase i, f j) + 1) := by
          rw [← hk12]; ring
      _ ≤ k ^ (n - 1) * (∑ i : Fin n, ∏ j ∈ Finset.univ.erase i, h j) :=
          Nat.mul_le_mul_left _ hlt2
  omega

/-- Sort any function `g : Fin n → ℕ` into an antitone rearrangement `g ∘ σ` without increasing
`∏ i, pr i ^ g i`. -/
private lemma exists_antitone_rearrangement {n : ℕ} (g : Fin n → ℕ) :
    ∃ σ : Equiv.Perm (Fin n), Antitone (g ∘ σ) ∧
      (∏ i : Fin n, pr i.1 ^ g (σ i)) ≤ (∏ i : Fin n, pr i.1 ^ g i) := by
  -- Use finite minimization of `∏ i, pr i ^ g (σ i)`? Wait: minimizing `∏ i, pr i ^ g (σ i)` directly!
  -- If `g (σ i) < g (σ j)` for `i < j`, swapping `i` and `j` STRICTLY decreases `∏ k, pr k ^ g (σ k)`!
  have hne : (Finset.univ : Finset (Equiv.Perm (Fin n))).Nonempty := ⟨1, Finset.mem_univ _⟩
  rcases Finset.exists_min_image Finset.univ (fun σ : Equiv.Perm (Fin n) =>
      ∏ i : Fin n, pr i.1 ^ g (σ i)) hne with ⟨σ, _, hmin⟩
  refine ⟨σ, ?_, hmin 1 (Finset.mem_univ _)⟩
  intro i j hij
  by_contra hlt
  push_neg at hlt
  have hlt_ij : i < j := lt_of_le_of_ne hij (fun h => by subst h; exact lt_irrefl _ hlt)
  let τ : Equiv.Perm (Fin n) := σ * Equiv.swap i j
  have hle := hmin τ (Finset.mem_univ τ)
  have hpi_lt : pr i.1 < pr j.1 := pr_strictMono hlt_ij
  -- Compare products of τ and σ: they agree outside {i, j}!
  have hne_ij : i ≠ j := ne_of_lt hlt_ij
  have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  have hsplit (ρ : Equiv.Perm (Fin n)) :
      ∏ k : Fin n, pr k.1 ^ g (ρ k) =
        (pr i.1 ^ g (ρ i) * pr j.1 ^ g (ρ j)) *
        (∏ k ∈ Finset.univ \ {i, j}, pr k.1 ^ g (ρ k)) := by
    rw [← Finset.prod_sdiff hsub, mul_comm]
    congr 1
    rw [Finset.prod_pair hne_ij]
  have hrest :
      ∏ k ∈ Finset.univ \ {i, j}, pr k.1 ^ g (τ k) =
      ∏ k ∈ Finset.univ \ {i, j}, pr k.1 ^ g (σ k) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk' : k ≠ i ∧ k ≠ j := by simpa [Finset.mem_sdiff] using hk
    simp [τ, Equiv.swap_apply_of_ne_of_ne hk'.1 hk'.2]
  have hpair :
      pr i.1 ^ g (τ i) * pr j.1 ^ g (τ j) < pr i.1 ^ g (σ i) * pr j.1 ^ g (σ j) := by
    simp only [τ, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    dsimp only [Function.comp_apply] at hlt
    have hd : g (σ j) = g (σ i) + (g (σ j) - g (σ i)) := by omega
    have hd_pos : 0 < g (σ j) - g (σ i) := by omega
    conv_lhs => rw [hd, pow_add]
    conv_rhs => rw [hd, pow_add]
    have hpow : pr i.1 ^ (g (σ j) - g (σ i)) < pr j.1 ^ (g (σ j) - g (σ i)) :=
      Nat.pow_lt_pow_left hpi_lt (by omega)
    have hbase : 0 < pr i.1 ^ g (σ i) * pr j.1 ^ g (σ i) :=
      Nat.mul_pos (pow_pos (pr_prime _).pos _) (pow_pos (pr_prime _).pos _)
    calc pr i.1 ^ g (σ i) * pr i.1 ^ (g (σ j) - g (σ i)) * pr j.1 ^ g (σ i)
        = (pr i.1 ^ g (σ i) * pr j.1 ^ g (σ i)) * pr i.1 ^ (g (σ j) - g (σ i)) := by ring
      _ < (pr i.1 ^ g (σ i) * pr j.1 ^ g (σ i)) * pr j.1 ^ (g (σ j) - g (σ i)) :=
          Nat.mul_lt_mul_of_pos_left hpow hbase
      _ = pr i.1 ^ g (σ i) * (pr j.1 ^ g (σ i) * pr j.1 ^ (g (σ j) - g (σ i))) := by ring
  have hrest_pos : 0 < ∏ k ∈ Finset.univ \ {i, j}, pr k.1 ^ g (σ k) :=
    Finset.prod_pos fun k _ => pow_pos (pr_prime _).pos _
  rw [hsplit τ, hsplit σ, hrest] at hle
  exact not_lt_of_ge hle (Nat.mul_lt_mul_of_pos_right hpair hrest_pos)

private lemma pr_le_of_sorted_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    (i : ℕ) (hi : i < s.card) :
    pr i ≤ (s.sort (· ≤ ·)).getD i 0 := by
  set L := s.sort (· ≤ ·)
  have hlen : L.length = s.card := Finset.length_sort _
  have hiL : i < L.length := by rwa [hlen]
  have hmem : L[i] ∈ s := (Finset.mem_sort _).mp (List.getElem_mem hiL)
  have hprime : L[i].Prime := hs _ hmem
  have hsorted : L.Pairwise (· < ·) := Finset.pairwise_sort s (· ≤ ·) |> fun h => by
    have hnd : L.Nodup := Finset.sort_nodup _ _
    exact (List.pairwise_iff_getElem.mpr fun a b ha hb hab =>
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp h a b ha hb hab)
        (fun heq => ne_of_lt hab ((List.Nodup.getElem_inj_iff hnd).mp heq)))
  have hcnt : i ≤ Nat.count Nat.Prime L[i] := by
    rw [Nat.count_eq_card_filter_range]
    let f : Fin i → ℕ := fun j => L[j.1]'(lt_trans j.2 hiL)
    have hsub : (Finset.univ : Finset (Fin i)).image f ⊆ (Finset.range L[i]).filter Nat.Prime := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
      · exact List.pairwise_iff_getElem.mp hsorted j.1 i (lt_trans j.2 hiL) hiL j.2
      · exact hs _ ((Finset.mem_sort _).mp (List.getElem_mem (lt_trans j.2 hiL)))
    have hinj : Function.Injective f := by
      intro a b hab
      dsimp only [f] at hab
      have hnd : L.Nodup := Finset.sort_nodup s (· ≤ ·)
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hab)
    calc i = (Finset.univ : Finset (Fin i)).card := by simp
      _ = ((Finset.univ : Finset (Fin i)).image f).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ ((Finset.range L[i]).filter Nat.Prime).card := Finset.card_le_card hsub
  have hnth := pr_strictMono.monotone hcnt
  rw [show pr (Nat.count Nat.Prime L[i]) = L[i] from Nat.nth_count hprime] at hnth
  rw [List.getD_eq_getElem _ _ hiL]
  exact hnth

private lemma prod_primorial_le_of_card_primeFactors {m : ℕ} (hm : 0 < m) :
    (∏ i ∈ Finset.range m.primeFactors.card, pr i) ≤ m := by
  set s := m.primeFactors
  set L := s.sort (· ≤ ·)
  have hlen : L.length = s.card := Finset.length_sort _
  have hprod_eq : ∏ p ∈ s, p = ∏ i ∈ Finset.range s.card, L.getD i 0 := by
    rw [← Finset.prod_toList]
    have hperm : s.toList.Perm L :=
      (Finset.sort_perm_toList s (· ≤ ·)).symm
    rw [hperm.prod_eq]
    have hof : L = List.ofFn (fun i : Fin s.card => L.getD i.1 0) := by
      refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
      rw [List.getElem_ofFn, List.getD_eq_getElem _ _ hi1]
    conv_lhs => rw [hof]
    rw [List.prod_ofFn]
    exact Fin.prod_univ_eq_prod_range (fun i => L.getD i 0) s.card
  have hle1 : (∏ i ∈ Finset.range s.card, pr i) ≤ ∏ p ∈ s, p := by
    rw [hprod_eq]
    refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi => ?_
    exact pr_le_of_sorted_primes (fun p hp => Nat.prime_of_mem_primeFactors hp) i
      (Finset.mem_range.mp hi)
  have hdvd : (∏ p ∈ s, p) ∣ m := Nat.prod_primeFactors_dvd m
  exact le_trans hle1 (Nat.le_of_dvd hm hdvd)

/-! ### Part 8: Proof that `N_C ∈ B168264` and `B168264.Infinite` -/

private lemma eventually_divisors_lt_of_card_lt {m N : ℕ} (hm : 0 < m) (hN : 0 < N)
    (hcard : m.primeFactors.card < N.primeFactors.card) :
    ∃ K : ℕ, ∀ k ≥ K, (m ^ k).divisors.card < (N ^ k).divisors.card := by
  set r := m.primeFactors.card
  refine ⟨(m + 1) ^ r + 1, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := by omega
  rw [card_divisors_pow_eq hm hk1, card_divisors_pow_eq hN hk1]
  have hL : (∏ p ∈ m.primeFactors, (k * m.factorization p + 1)) ≤ (m + 1) ^ r * k ^ r := by
    have h1 : ∀ p ∈ m.primeFactors, k * m.factorization p + 1 ≤ (m + 1) * k := by
      intro p hp
      have hfac : m.factorization p ≤ m := Nat.factorization_le_iff_dvd (ne_of_gt hm) (by omega) |>.mp
        le_rfl |> fun _ => le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_two_pow_self) (by
          have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
          exact le_trans (Nat.pow_le_pow_left hp2 _) (Nat.ordProj_le p (ne_of_gt hm))))
      nlinarith
    calc ∏ p ∈ m.primeFactors, (k * m.factorization p + 1)
        ≤ ∏ _p ∈ m.primeFactors, ((m + 1) * k) := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) h1
      _ = ((m + 1) * k) ^ r := by rw [Finset.prod_const]
      _ = (m + 1) ^ r * k ^ r := mul_pow _ _ _
  have hR : k ^ (r + 1) ≤ ∏ p ∈ N.primeFactors, (k * N.factorization p + 1) := by
    have h1 : ∀ p ∈ N.primeFactors, k ≤ k * N.factorization p + 1 := by
      intro p hp
      have hpos : 1 ≤ N.factorization p :=
        (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd (ne_of_gt hN)
          (Nat.dvd_of_mem_primeFactors hp)
      nlinarith
    calc k ^ (r + 1) ≤ k ^ N.primeFactors.card := Nat.pow_le_pow_right hk1 hcard
      _ = ∏ _p ∈ N.primeFactors, k := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ N.primeFactors, (k * N.factorization p + 1) :=
          Finset.prod_le_prod (fun _ _ => Nat.zero_le _) h1
  calc ∏ p ∈ m.primeFactors, (k * m.factorization p + 1)
      ≤ (m + 1) ^ r * k ^ r := hL
    _ < k * k ^ r := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hk1 _)
    _ = k ^ (r + 1) := by rw [pow_succ, mul_comm]
    _ ≤ ∏ p ∈ N.primeFactors, (k * N.factorization p + 1) := hR

private lemma NC_mem_B168264 : N_C ∈ B168264 := by
  refine ⟨N_C_pos, ?_⟩
  have hper_m : ∀ m ∈ Finset.Ioo 0 N_C,
      ∃ K : ℕ, ∀ k ≥ K, (m ^ k).divisors.card < (N_C ^ k).divisors.card := by
    intro m hm
    have hm0 : 0 < m := (Finset.mem_Ioo.mp hm).1
    have hm_lt : m < N_C := (Finset.mem_Ioo.mp hm).2
    have hNC_pf : N_C.primeFactors = (Finset.range ω).image pr := by
      rw [N_C_eq_prod]
      exact primeFactors_prod_pr_pow_pos ω (fun i => eC i + 1) (fun _ _ => by omega)
    have hNC_card : N_C.primeFactors.card = ω := by
      rw [hNC_pf, Finset.card_image_of_injective _ pr_injective, Finset.card_range]
    rcases lt_trichotomy m.primeFactors.card ω with hlt | heq | hgt
    · exact eventually_divisors_lt_of_card_lt hm0 N_C_pos (by rwa [hNC_card])
    · -- Same number of prime factors ω: rearrange to antitone on first ω primes!
      set s := m.primeFactors
      set L := s.sort (· ≤ ·)
      have hlen : L.length = ω := by rw [Finset.length_sort, heq]
      let q : Fin ω → ℕ := fun i => L.getD i.1 0
      let g : Fin ω → ℕ := fun i => m.factorization (q i)
      have hq_mem : ∀ i : Fin ω, q i ∈ s := fun i => by
        have hiL : i.1 < L.length := by rw [hlen]; exact i.2
        dsimp only [q]
        rw [List.getD_eq_getElem _ _ hiL]
        exact (Finset.mem_sort _).mp (List.getElem_mem hiL)
      have hg_pos : ∀ i : Fin ω, 1 ≤ g i := fun i =>
        (Nat.prime_of_mem_primeFactors (hq_mem i)).factorization_pos_of_dvd (ne_of_gt hm0)
          (Nat.dvd_of_mem_primeFactors (hq_mem i))
      have hq_inj : Function.Injective q := by
        intro a b hab
        have haL : a.1 < L.length := by rw [hlen]; exact a.2
        have hbL : b.1 < L.length := by rw [hlen]; exact b.2
        dsimp only [q] at hab
        rw [List.getD_eq_getElem _ _ haL, List.getD_eq_getElem _ _ hbL] at hab
        have hnd : L.Nodup := Finset.sort_nodup s (· ≤ ·)
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hab)
      have hq_img : (Finset.univ : Finset (Fin ω)).image q = s := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hq_mem i
        · rw [Finset.card_image_of_injective _ hq_inj, Finset.card_univ, Fintype.card_fin, heq]
      have hm_prod : m = ∏ i : Fin ω, q i ^ g i := by
        conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (ne_of_gt hm0)]
        rw [Finsupp.prod, Nat.support_factorization]
        change ∏ a ∈ s, a ^ m.factorization a = _
        rw [← hq_img, Finset.prod_image (fun a _ b _ h => hq_inj h)]
      have hpr_le_q : ∀ i : Fin ω, pr i.1 ≤ q i := fun i =>
        pr_le_of_sorted_primes (fun p hp => Nat.prime_of_mem_primeFactors hp) i.1 (by rw [heq]; exact i.2)
      rcases exists_antitone_rearrangement g with ⟨σ, hanti_σ, hprod_σ⟩
      let f : Fin ω → ℕ := g ∘ σ
      let e : ℕ → ℕ := fun i => if h : i < ω then f ⟨i, h⟩ - 1 else 0
      have hf_pos : ∀ i : Fin ω, 1 ≤ f i := fun i => hg_pos (σ i)
      have he_anti : Antitone e := by
        intro a b hab
        dsimp [e]
        by_cases hb : b < ω
        · have ha : a < ω := lt_of_le_of_lt hab hb
          rw [dif_pos ha, dif_pos hb]
          exact Nat.sub_le_sub_right (hanti_σ (show (⟨a, ha⟩ : Fin ω) ≤ ⟨b, hb⟩ from hab)) 1
        · rw [dif_neg hb]; exact Nat.zero_le _
      have he_zero : ∀ i, ω ≤ i → e i = 0 := fun i hi => dif_neg (by omega)
      have hM_lt : (∏ i ∈ Finset.range ω, pr i ^ e i) < M_C := by
        have hmul_le : (∏ i ∈ Finset.range ω, pr i ^ e i) * P ≤ m := by
          unfold P
          rw [← Finset.prod_mul_distrib]
          have h1 : ∏ i ∈ Finset.range ω, pr i ^ e i * pr i = ∏ i : Fin ω, pr i.1 ^ f i := by
            rw [← Fin.prod_univ_eq_prod_range (fun i => pr i ^ e i * pr i)]
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [← pow_succ]
            congr 1
            dsimp only [e]
            rw [dif_pos i.2, Fin.eta]
            have := hf_pos i
            omega
          rw [h1]
          calc ∏ i : Fin ω, pr i.1 ^ f i
              ≤ ∏ i : Fin ω, pr i.1 ^ g i := hprod_σ
            _ ≤ ∏ i : Fin ω, q i ^ g i :=
                Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ =>
                  Nat.pow_le_pow_left (hpr_le_q i) _
            _ = m := hm_prod.symm
        have hlt_P : (∏ i ∈ Finset.range ω, pr i ^ e i) * P < M_C * P :=
          lt_of_le_of_lt hmul_le hm_lt
        exact Nat.lt_of_mul_lt_mul_right hlt_P
      -- Express (m^k).divisors.card and (N_C^k).divisors.card as Fin ω products!
      let hC : Fin ω → ℕ := fun i => eC i.1 + 1
      have hm_div (k : ℕ) (hk : 1 ≤ k) :
          (m ^ k).divisors.card = ∏ i : Fin ω, (k * f i + 1) := by
        rw [card_divisors_pow_eq hm0 hk]
        change ∏ p ∈ s, (k * m.factorization p + 1) = _
        rw [← hq_img, Finset.prod_image (fun a _ b _ h => hq_inj h)]
        exact (Equiv.prod_comp σ (fun i => k * g i + 1)).symm
      have hNC_div (k : ℕ) (hk : 1 ≤ k) :
          (N_C ^ k).divisors.card = ∏ i : Fin ω, (k * hC i + 1) := by
        rw [card_divisors_pow_eq N_C_pos hk, hNC_pf,
            Finset.prod_image (fun a _ b _ h => pr_injective h),
            ← Fin.prod_univ_eq_prod_range (fun i => k * N_C.factorization (pr i) + 1)]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [N_C_eq_prod, factorization_prod_pr_pow_at ω (fun j => eC j + 1) i.2]
      have hf_eq : ∀ i : Fin ω, f i = e i.1 + 1 := fun i => by
        dsimp only [e]; rw [dif_pos i.2, Fin.eta]; have := hf_pos i; omega
      have hprod_f : ∏ i : Fin ω, f i = ∏ i ∈ Finset.range ω, (e i + 1) := by
        rw [← Fin.prod_univ_eq_prod_range (fun i => e i + 1)]
        exact Finset.prod_congr rfl fun i _ => hf_eq i
      have hprod_hC : ∏ i : Fin ω, hC i = d_C := by
        rw [Fin.prod_univ_eq_prod_range (fun i => eC i + 1), d_C_eq_prod]
        symm
        refine Finset.prod_subset (Finset.range_mono le_ω) fun i _ hi25 => ?_
        have hi : 25 ≤ i := by simp at hi25; omega
        rw [eC_eq_zero_of_ge hi]; rfl
      rcases ramanujan_antitone_cert e he_anti he_zero hM_lt with hlt_d | ⟨heq_d, hdvd_f, hlt_s⟩
      · rcases eventually_prod_lt_of_lead_lt f hC hf_pos (fun _ => by dsimp [hC]; omega)
            (by rw [hprod_f, hprod_hC]; exact hlt_d) with ⟨K, hK⟩
        refine ⟨max K 1, fun k hk => ?_⟩
        rw [hm_div k (le_trans (le_max_right K 1) hk), hNC_div k (le_trans (le_max_right K 1) hk)]
        exact hK k (le_trans (le_max_left K 1) hk)
      · have hdvd_hC : ∀ i < ω, eC i + 1 ∣ 27720 := by
          intro i _
          by_cases h25 : i < 25
          · have hchk : ∀ j : Fin 25, eC j.1 + 1 ∣ 27720 := by decide
            exact hchk ⟨i, h25⟩
          · rw [eC_eq_zero_of_ge (by omega)]; norm_num
        have h2nd_eq (u : Fin ω → ℕ) (hu_dvd : ∀ i : Fin ω, u i ∣ 27720) :
            27720 * (∑ i : Fin ω, ∏ j ∈ Finset.univ.erase i, u j) =
              (∏ j : Fin ω, u j) * (∑ i : Fin ω, 27720 / u i) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hsplit := Finset.mul_prod_erase Finset.univ u (Finset.mem_univ i)
          rw [← hsplit, mul_assoc, mul_comm (u i) _, mul_assoc,
              Nat.div_mul_cancel (hu_dvd i), mul_comm]
        have hlt2 :
            (∑ i : Fin ω, ∏ j ∈ Finset.univ.erase i, f j) <
            (∑ i : Fin ω, ∏ j ∈ Finset.univ.erase i, hC j) := by
          have hD_eq : (∏ j : Fin ω, f j) = (∏ j : Fin ω, hC j) := by
            rw [hprod_f, hprod_hC, heq_d]
          have hD_pos : 0 < ∏ j : Fin ω, f j := Finset.prod_pos fun i _ => hf_pos i
          have hmul :
              27720 * (∑ i : Fin ω, ∏ j ∈ Finset.univ.erase i, f j) <
              27720 * (∑ i : Fin ω, ∏ j ∈ Finset.univ.erase i, hC j) := by
            rw [h2nd_eq f (fun i => by rw [hf_eq i]; exact hdvd_f i.1 i.2),
                h2nd_eq hC (fun i => hdvd_hC i.1 i.2), ← hD_eq]
            refine Nat.mul_lt_mul_of_pos_left ?_ hD_pos
            have hsf : ∑ i : Fin ω, 27720 / f i = ∑ i ∈ Finset.range ω, 27720 / (e i + 1) := by
              rw [← Fin.sum_univ_eq_sum_range (fun i => 27720 / (e i + 1))]
              exact Finset.sum_congr rfl fun i _ => by rw [hf_eq i]
            have hsh : ∑ i : Fin ω, 27720 / hC i = ∑ i ∈ Finset.range ω, 27720 / (eC i + 1) :=
              Fin.sum_univ_eq_sum_range (fun i => 27720 / (eC i + 1)) ω
            rw [hsf, hsh]; exact hlt_s
          exact Nat.lt_of_mul_lt_mul_left hmul
        rcases eventually_prod_lt_of_second_lt (le_trans (by omega : 2 ≤ 25) le_ω) f hC
            (by rw [hprod_f, hprod_hC, heq_d]) hlt2 with ⟨K, hK⟩
        refine ⟨max K 1, fun k hk => ?_⟩
        rw [hm_div k (le_trans (le_max_right K 1) hk), hNC_div k (le_trans (le_max_right K 1) hk)]
        exact hK k (le_trans (le_max_left K 1) hk)
    · -- m.primeFactors.card > ω: impossible since m < M_C * P < pr ω * P <= m!
      exfalso
      have h1 : (∏ i ∈ Finset.range (ω + 1), pr i) ≤ m := by
        have hsub := Finset.prod_le_prod_of_subset_of_one_le'
          (Finset.range_mono (Nat.succ_le_of_lt hgt))
          (fun i _ _ => (pr_prime i).one_le)
        exact le_trans hsub (prod_primorial_le_of_card_primeFactors hm0)
      rw [Finset.prod_range_succ] at h1
      have h2 : N_C < P * pr ω := by
        unfold N_C
        rw [mul_comm]
        exact Nat.mul_lt_mul_of_pos_left M_C_lt_pr_ω P_pos
      unfold P at h2
      omega
  choose K hK using hper_m
  refine ⟨(Finset.Ioo 0 N_C).sup (fun m => if h : m ∈ Finset.Ioo 0 N_C then K m h else 0),
    fun k hk m hm0 hm_lt => ?_⟩
  have hm : m ∈ Finset.Ioo 0 N_C := Finset.mem_Ioo.mpr ⟨hm0, hm_lt⟩
  have hkm : K m hm ≤ k := by
    have hle := Finset.le_sup (f := fun x => if h : x ∈ Finset.Ioo 0 N_C then K x h else 0) hm
    rw [dif_pos hm] at hle
    exact le_trans hle hk
  exact hK m hm k hkm

private lemma B168264_infinite : B168264.Infinite := by
  refine Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ => ?_
  let r := B + 1
  let Q := ∏ i ∈ Finset.range r, pr i
  have hQ_pos : 0 < Q := Finset.prod_pos fun i _ => (pr_prime i).pos
  have hQ_pf : Q.primeFactors = (Finset.range r).image pr := by
    have h1 : Q = ∏ i ∈ Finset.range r, pr i ^ 1 := by simp [Q]
    rw [h1]
    exact primeFactors_prod_pr_pow_pos r (fun _ => 1) (fun _ _ => le_rfl)
  have hQ_card : Q.primeFactors.card = r := by
    rw [hQ_pf, Finset.card_image_of_injective _ pr_injective, Finset.card_range]
  have hQ_mem : Q ∈ B168264 := by
    refine ⟨hQ_pos, ?_⟩
    have hper : ∀ m ∈ Finset.Ioo 0 Q,
        ∃ K : ℕ, ∀ k ≥ K, (m ^ k).divisors.card < (Q ^ k).divisors.card := by
      intro m hm
      have hm0 : 0 < m := (Finset.mem_Ioo.mp hm).1
      have hmQ : m < Q := (Finset.mem_Ioo.mp hm).2
      have hcard_lt : m.primeFactors.card < Q.primeFactors.card := by
        rw [hQ_card]
        by_contra hge; push_neg at hge
        have hsub := Finset.prod_le_prod_of_subset_of_one_le'
          (Finset.range_mono hge) (fun i _ _ => (pr_prime i).one_le)
        have hle := le_trans hsub (prod_primorial_le_of_card_primeFactors hm0)
        omega
      exact eventually_divisors_lt_of_card_lt hm0 hQ_pos hcard_lt
    choose K hK using hper
    refine ⟨(Finset.Ioo 0 Q).sup (fun m => if h : m ∈ Finset.Ioo 0 Q then K m h else 0),
      fun k hk m hm0 hmQ => ?_⟩
    have hm : m ∈ Finset.Ioo 0 Q := Finset.mem_Ioo.mpr ⟨hm0, hmQ⟩
    have hle := Finset.le_sup (f := fun x => if h : x ∈ Finset.Ioo 0 Q then K x h else 0) hm
    rw [dif_pos hm] at hle
    exact hK m hm k (le_trans hle hk)
  have hQ_gt : B < Q := by
    have h2r : 2 ^ r ≤ Q := by
      calc 2 ^ r = ∏ _i ∈ Finset.range r, 2 := by rw [Finset.prod_const, Finset.card_range]
        _ ≤ ∏ i ∈ Finset.range r, pr i :=
            Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ => (pr_prime i).two_le
    have : B < 2 ^ (B + 1) := lt_trans (Nat.lt_succ_self B) Nat.lt_two_pow_self
    exact lt_of_lt_of_le this h2r
  have hle : Q ≤ B := hB hQ_mem
  omega

private lemma f_two_pow {x : ℝ} {m : ℕ} (hm : 1 ≤ m) : f x (2 ^ m) = (m : ℝ) ^ x := by
  unfold f
  rw [Nat.primeFactors_pow 2 (by omega), Nat.Prime.primeFactors Nat.prime_two, Finset.sum_singleton,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]

private lemma A_infinite {x : ℝ} (hx : 0 < x) : (A x).Infinite := by
  classical
  refine Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ => ?_
  let B' := max B 1
  have h1mem : 1 ∈ Finset.Icc 1 B' := Finset.mem_Icc.mpr ⟨le_rfl, le_max_right B 1⟩
  have hne : ((Finset.Icc 1 B').image (f x)).Nonempty := ⟨f x 1, Finset.mem_image_of_mem _ h1mem⟩
  let M : ℝ := ((Finset.Icc 1 B').image (f x)).sup' hne id
  have hM_ge : ∀ j, 1 ≤ j → j ≤ B' → f x j ≤ M := fun j hj1 hjB =>
    Finset.le_sup' (f := id) (Finset.mem_image_of_mem (f x) (Finset.mem_Icc.mpr ⟨hj1, hjB⟩))
  let C : ℝ := max M 0 + 1
  have hC_pos : 0 < C := by positivity
  let m : ℕ := Nat.ceil (C ^ x⁻¹) + 1
  have hm1 : 1 ≤ m := by omega
  have hCm : M < (m : ℝ) ^ x := by
    have h1 : C ^ x⁻¹ < (m : ℝ) := by
      calc C ^ x⁻¹ ≤ (Nat.ceil (C ^ x⁻¹) : ℝ) := Nat.le_ceil _
        _ < (Nat.ceil (C ^ x⁻¹) : ℝ) + 1 := lt_add_one _
        _ = (m : ℝ) := by simp [m]
    have h2 : (C ^ x⁻¹) ^ x < (m : ℝ) ^ x :=
      Real.rpow_lt_rpow (Real.rpow_nonneg (le_of_lt hC_pos) _) h1 hx
    rw [← Real.rpow_mul (le_of_lt hC_pos), inv_mul_cancel₀ (ne_of_gt hx), Real.rpow_one] at h2
    have hMC : M < C := lt_of_le_of_lt (le_max_left M 0) (lt_add_one _)
    exact lt_trans hMC h2
  have hex : ∃ k : ℕ, 0 < k ∧ M < f x k :=
    ⟨2 ^ m, pow_pos (by omega) m, by rwa [f_two_pow hm1]⟩
  let k₀ := Nat.find hex
  have hk₀_spec : 0 < k₀ ∧ M < f x k₀ := Nat.find_spec hex
  have hk₀_mem : k₀ ∈ A x := by
    refine ⟨hk₀_spec.1, fun j hj0 hjk => ?_⟩
    have hnot : ¬ (0 < j ∧ M < f x j) := Nat.find_min hex hjk
    have hle : f x j ≤ M := by
      by_contra hgt; push_neg at hgt; exact hnot ⟨hj0, hgt⟩
    exact lt_of_le_of_lt hle hk₀_spec.2
  have hk₀_le_B : k₀ ≤ B := hB hk₀_mem
  have hk₀_le_B' : k₀ ≤ B' := le_trans hk₀_le_B (le_max_left B 1)
  exact not_lt_of_ge (hM_ge k₀ hk₀_spec.1 hk₀_le_B') hk₀_spec.2

end OMA.P_oeis_a384669

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a384669.main) := by
  classical
  intro hmain
  have h2 := hmain.2.1
  let idx := Nat.count (· ∈ OMA.S_oeis_a384669.B168264) OMA.P_oeis_a384669.N_C
  have hnth : Nat.nth (· ∈ OMA.S_oeis_a384669.B168264) idx = OMA.P_oeis_a384669.N_C :=
    Nat.nth_count OMA.P_oeis_a384669.NC_mem_B168264
  have hev := h2 (idx + 1) (by omega)
  simp only [Nat.add_sub_cancel, hnth] at hev
  rcases OMA.P_oeis_a384669.NC_not_mem_A with ⟨δ, hδpos, hnot⟩
  have hIoo : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0), x ∈ Set.Ioo 0 δ :=
    Filter.eventually_iff.mpr (Ioo_mem_nhdsGT hδpos)
  have hboth := hev.and hIoo
  have hne : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  rcases hboth.exists with ⟨x, hterm, hx0, hxδ⟩
  have hmem : OMA.S_oeis_a384669.term x (idx + 1) ∈ OMA.S_oeis_a384669.A x := by
    unfold OMA.S_oeis_a384669.term
    simp only [Nat.add_sub_cancel]
    exact Nat.nth_mem_of_infinite (OMA.P_oeis_a384669.A_infinite hx0) idx
  rw [hterm] at hmem
  exact hnot x hx0 hxδ hmem

