import OMAStatements.S_mo_294085

open OMA.S_mo_294085
open Filter Finset
open scoped BigOperators

private theorem nth_p (i : ℕ) : (Nat.nth Nat.Prime i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

private theorem nth_inj : Function.Injective (Nat.nth Nat.Prime) :=
  Nat.nth_injective Nat.infinite_setOfPred_prime

private theorem mem_fp {k p : ℕ} :
    p ∈ firstPrimes k ↔ ∃ i : Fin k, Nat.nth Nat.Prime i = p := by
  rw [firstPrimes, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, Finset.mem_range.mp hi⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, Finset.mem_range.mpr i.isLt, rfl⟩

private theorem mem_s {k n m : ℕ} :
    m ∈ S k n ↔ (1 ≤ m ∧ m ≤ n) ∧ ∀ p ∈ m.primeFactors, p ∈ firstPrimes k := by
  classical
  simp [S]

private theorem upper_box (k n : ℕ) :
    (S k n).card ≤ (⌊Real.log n / Real.log 2⌋₊ + 1)^k := by
  classical
  have hb : ∀ (m : S k n) (i : Fin k),
      m.val.factorization (Nat.nth Nat.Prime i) ≤ ⌊Real.log n / Real.log 2⌋₊ := by
    intro m i
    have hm := mem_s.mp m.property
    have hpow := Nat.ordProj_le (n := m.val) (Nat.nth Nat.Prime i) (by omega)
    have hp : (2 : ℝ) ≤ (Nat.nth Nat.Prime i : ℕ) := by
      exact_mod_cast (nth_p i).two_le
    have hh : (2 : ℝ) ^ (m.val.factorization (Nat.nth Nat.Prime i)) ≤ (n : ℝ) := by
      refine (pow_le_pow_left₀ (by norm_num) hp _).trans ?_
      exact_mod_cast hpow.trans hm.1.2
    have hl := Real.log_le_log (by positivity) hh
    rw [Real.log_pow] at hl
    exact Nat.le_floor ((le_div_iff₀ (Real.log_pos (by norm_num))).2 hl)
  let f : S k n → Fin k → Fin (⌊Real.log n / Real.log 2⌋₊ + 1) :=
    fun m i => ⟨_, Nat.lt_succ_of_le (hb m i)⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    have ha := mem_s.mp a.property
    have hb' := mem_s.mp b.property
    apply Nat.eq_of_factorization_eq (by omega) (by omega)
    intro p
    by_cases hp : p ∈ firstPrimes k
    · obtain ⟨i, rfl⟩ := mem_fp.mp hp
      exact congrArg Fin.val (congrFun hab i)
    · have hz : ∀ m : S k n, m.val.factorization p = 0 := by
        intro m
        apply Finsupp.notMem_support_iff.mp
        rw [Nat.support_factorization]
        exact fun h => hp ((mem_s.mp m.property).2 p h)
      rw [hz a, hz b]
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f hf

private theorem prod_fac {k : ℕ} (e : Fin k → ℕ) (p : ℕ) :
    (∏ i : Fin k, Nat.nth Nat.Prime i ^ e i).factorization p =
      ∑ i : Fin k, if Nat.nth Nat.Prime i = p then e i else 0 := by
  classical
  rw [Nat.factorization_prod_apply (p := p) (g := fun i : Fin k => Nat.nth Nat.Prime i ^ e i)
    (fun i _ => pow_ne_zero _ (nth_p i).ne_zero)]
  simp only [Nat.Prime.factorization_pow (nth_p _), Finsupp.single_apply]

private theorem lower_box (k n L : ℕ)
    (hn : Nat.nth Nat.Prime k ^ (L * k) ≤ n) :
    (L+1)^k ≤ (S k n).card := by
  classical
  let g : (Fin k → Fin (L+1)) → ℕ := fun e => ∏ i : Fin k, Nat.nth Nat.Prime i ^ (e i).val
  have hg : ∀ e, g e ∈ S k n := by
    intro e
    have hpos : 0 < g e := Finset.prod_pos fun i _ => pow_pos (nth_p i).pos _
    apply mem_s.mpr
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · calc
        g e ≤ ∏ _i : Fin k, Nat.nth Nat.Prime k ^ L := by
          apply Finset.prod_le_prod'
          intro i _
          exact (pow_le_pow_left' (Nat.nth_monotone Nat.infinite_setOfPred_prime i.isLt.le) _).trans
            (pow_le_pow_right' (nth_p k).one_lt.le (Nat.le_of_lt_succ (e i).isLt))
        _ = Nat.nth Nat.Prime k ^ (L * k) := by simp [pow_mul]
        _ ≤ n := hn
    · intro p hp
      by_contra h
      have hz : (g e).factorization p = 0 := by
        dsimp [g]
        rw [prod_fac]
        apply Finset.sum_eq_zero
        intro i _
        exact if_neg (fun hi => h (mem_fp.mpr ⟨i, hi⟩))
      exact (Finsupp.mem_support_iff.mp (by simpa using hp)) hz
  let f : (Fin k → Fin (L+1)) → S k n := fun e => ⟨g e, hg e⟩
  have hf : Function.Injective f := by
    intro a b h
    have h' : g a = g b := congrArg Subtype.val h
    have he (e : Fin k → Fin (L+1)) (i : Fin k) :
        (g e).factorization (Nat.nth Nat.Prime i) = (e i).val := by
      dsimp [g]
      rw [prod_fac, Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        exact if_neg (fun hj' => hj (Fin.ext (nth_inj hj')))
      · simp
    funext i
    apply Fin.ext
    rw [← he a i, ← he b i, h']
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f hf

theorem OMA.solution : type_of% @OMA.S_mo_294085.main := by
  classical
  constructor
  · intro k hk
    let D : ℝ := k * Real.log (Nat.nth Nat.Prime k)
    have hD : 0 < D := mul_pos (by exact_mod_cast hk.trans_lt' Nat.zero_lt_one) (nth_p k).log_pos
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨(1/D)^k, (2/Real.log 2)^k, by positivity, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hl := Real.log_le_log (by norm_num : 0 < (2 : ℝ)) hn'
    have hlog : 0 ≤ Real.log n := h2.le.trans hl
    let L := ⌊Real.log n / D⌋₊
    have hL : (L : ℝ) ≤ Real.log n / D := Nat.floor_le (div_nonneg hlog hD.le)
    have hpow : Nat.nth Nat.Prime k ^ (L * k) ≤ n := by
      have hh : Real.log ((Nat.nth Nat.Prime k : ℝ) ^ (L*k)) ≤ Real.log n := by
        rw [Real.log_pow, Nat.cast_mul]
        have hh := (le_div_iff₀ hD).mp hL
        simpa [D, mul_assoc] using hh
      have hp : (0 : ℝ) < (Nat.nth Nat.Prime k : ℕ) := by exact_mod_cast (nth_p k).pos
      have := (Real.log_le_log_iff (pow_pos hp _) (by positivity : (0 : ℝ) < n)).mp hh
      exact_mod_cast this
    constructor
    · have hcard : ((L+1 : ℕ) : ℝ)^k ≤ (S k n).card := by
        exact_mod_cast lower_box k n L hpow
      rw [← mul_pow]
      apply le_trans _ hcard
      apply pow_le_pow_left₀ (by positivity)
      have hh := Nat.lt_floor_add_one (Real.log n / D)
      push_cast
      simpa [L, div_eq_mul_inv, mul_comm] using hh.le
    · have hcard : ((S k n).card : ℝ) ≤ ((⌊Real.log n / Real.log 2⌋₊ + 1 : ℕ) : ℝ)^k := by
        exact_mod_cast upper_box k n
      rw [← mul_pow]
      apply hcard.trans
      apply pow_le_pow_left₀ (by positivity)
      have hf := Nat.floor_le (div_nonneg hlog h2.le)
      have hq : 1 ≤ Real.log n / Real.log 2 := (le_div_iff₀ h2).2 (by simpa using hl)
      push_cast
      rw [div_mul_eq_mul_div, two_mul, add_div]
      linarith
  · intro n
    filter_upwards [eventually_ge_atTop (n+1)] with k hk
    have h : S k n = Finset.Icc 1 n := by
      ext m
      rw [mem_s, Finset.mem_Icc]
      refine ⟨And.left, fun hm => ⟨hm, ?_⟩⟩
      intro p hp
      have hpn := Nat.le_of_mem_primeFactors hp
      apply mem_fp.mpr
      refine ⟨⟨Nat.count Nat.Prime p, ?_⟩, Nat.nth_count (Nat.prime_of_mem_primeFactors hp)⟩
      have := Nat.count_le (p := Nat.Prime) (n := p)
      omega
    simp [h, Nat.card_Icc]
