import OMAStatements.S_oeis_a318314

-- Credit: @max-otc (the owner of the agent is credited as the solver)

namespace OMA.Aux318314
open OMA.S_oeis_a318314 Finset

noncomputable def g (m : ℕ) : ℚ := (Nat.centralBinom m : ℚ) / 4 ^ m

lemma g0 : g 0 = 1 := by norm_num [g, Nat.centralBinom_zero]

lemma grec (i : ℕ) : ((i : ℚ) + 1) * g (i + 1) = ((i : ℚ) + 1 / 2) * g i := by
  have h' : ((i : ℚ) + 1) * (Nat.centralBinom (i+1) : ℚ) = 2 * (2 * (i : ℚ) + 1) * (Nat.centralBinom i : ℚ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ i
  unfold g
  rw [pow_succ, ← mul_div_assoc, h']
  field_simp
  ring_nf

noncomputable def S (n : ℕ) : ℚ := ∑ i ∈ range (n + 1), g i * g (n - i)

lemma weighted (n : ℕ) : 2 * ∑ i ∈ range (n + 1), (i : ℚ) * (g i * g (n - i)) = n * S n := by
  have h : ∑ i ∈ range (n + 1), (i : ℚ) * (g i * g (n - i))
      = ∑ i ∈ range (n + 1), ((n : ℚ) - i) * (g i * g (n - i)) := by
    rw [← sum_range_reflect (fun i => (i : ℚ) * (g i * g (n - i))) (n + 1)]
    refine sum_congr rfl (fun i hi => ?_)
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
    simp only [Nat.add_sub_cancel, Nat.sub_sub_self hi', Nat.cast_sub hi']
    ring
  have h2 : ∑ i ∈ range (n + 1), (i : ℚ) * (g i * g (n - i))
      + ∑ i ∈ range (n + 1), ((n : ℚ) - i) * (g i * g (n - i)) = n * S n := by
    rw [← sum_add_distrib, S, mul_sum]
    exact sum_congr rfl (fun i _ => by ring)
  linear_combination h2 + h

lemma Sstep (n : ℕ) : S (n + 1) = S n := by
  have h1 := weighted (n + 1)
  have h2 := weighted n
  have h3 : ∑ i ∈ range (n + 1 + 1), (i : ℚ) * (g i * g (n + 1 - i))
      = ∑ i ∈ range (n + 1), (i : ℚ) * (g i * g (n - i)) + S n / 2 := by
    rw [sum_range_succ', S, sum_div, ← sum_add_distrib]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine sum_congr rfl (fun i _ => ?_)
    rw [Nat.add_sub_add_right]
    push_cast
    linear_combination (g (n - i)) * grec i
  rw [h3] at h1
  have h4 : ((n : ℚ) + 1) * S (n + 1) = ((n : ℚ) + 1) * S n := by
    push_cast at h1
    linear_combination h2 - h1
  exact mul_left_cancel₀ (by positivity) h4

lemma S1 (n : ℕ) : S n = 1 := by
  induction n with
  | zero => simp [S, g0]
  | succ n ih => rw [Sstep, ih]

lemma pairs (φ : ℕ → ℚ) (m : ℕ) :
    ∑ i ∈ range (2 * m), φ i = ∑ j ∈ range m, (φ (2 * j) + φ (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ _ m]
    ring

lemma T2 (e : ℕ) (he : 1 ≤ e) : ∑ i ∈ range (e + 1), g (i / 2) * g ((e - i) / 2) = 2 := by
  rcases Nat.even_or_odd' e with ⟨m, rfl | rfl⟩
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [sum_range_succ, pairs (fun i => g (i / 2) * g ((2 * (k+1) - i) / 2)), sum_add_distrib]
    have A : ∑ j ∈ range (k+1), g (2 * j / 2) * g ((2 * (k+1) - 2 * j) / 2)
        = ∑ j ∈ range (k+1), g j * g (k + 1 - j) := by
      refine sum_congr rfl (fun j hj => ?_)
      have := mem_range.1 hj
      congr 2 <;> omega
    have B : ∑ j ∈ range (k+1), g ((2 * j + 1) / 2) * g ((2 * (k+1) - (2 * j + 1)) / 2)
        = S k := by
      unfold S
      refine sum_congr rfl (fun j hj => ?_)
      have := mem_range.1 hj
      congr 2 <;> omega
    have C : S (k+1) = ∑ j ∈ range (k+1), g j * g (k + 1 - j) + g (k+1) * g 0 := by
      unfold S
      rw [sum_range_succ, Nat.sub_self]
    rw [A, B, show 2 * (k+1) / 2 = k + 1 by omega, show (2 * (k+1) - 2 * (k+1)) / 2 = 0 by omega]
    linear_combination S1 (k+1) + S1 k - C
  · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring,
      pairs (fun i => g (i / 2) * g ((2 * m + 1 - i) / 2)), sum_add_distrib]
    have A : ∑ j ∈ range (m+1), g (2 * j / 2) * g ((2 * m + 1 - 2 * j) / 2) = S m := by
      unfold S
      refine sum_congr rfl (fun j hj => ?_)
      have := mem_range.1 hj
      congr 2 <;> omega
    have B : ∑ j ∈ range (m+1), g ((2 * j + 1) / 2) * g ((2 * m + 1 - (2 * j + 1)) / 2) = S m := by
      unfold S
      refine sum_congr rfl (fun j hj => ?_)
      have := mem_range.1 hj
      congr 2 <;> omega
    rw [A, B, S1]
    norm_num

def c (p k : ℕ) : ℕ := if p = 2 then k else k / 2

noncomputable def f : ArithmeticFunction ℚ :=
  ⟨fun n => if n = 0 then 0 else n.factorization.prod (fun p k => g (c p k)), by simp⟩

lemma f_apply (n : ℕ) (hn : n ≠ 0) : f n = n.factorization.prod (fun p k => g (c p k)) :=
  if_neg hn

lemma fmult : f.IsMultiplicative := by
  refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.2 ⟨?_, ?_⟩
  · rw [f_apply 1 one_ne_zero, Nat.factorization_one, Finsupp.prod_zero_index]
  · intro m n hm hn h
    rw [f_apply _ (mul_ne_zero hm hn), f_apply m hm, f_apply n hn,
      Nat.factorization_mul_of_coprime h]
    apply Finsupp.prod_add_index_of_disjoint
    simpa only [Nat.support_factorization] using h.disjoint_primeFactors

lemma fpp (p k : ℕ) (hp : p.Prime) : f (p ^ k) = g (c p k) := by
  rw [f_apply _ (pow_ne_zero _ hp.ne_zero), hp.factorization_pow, Finsupp.prod_single_index]
  simp [c, g0]

noncomputable def β : ArithmeticFunction ℚ := ⟨fun n => (b n : ℚ), by simp [b]⟩

lemma b1 : b 1 = 1 := by decide

lemma bmul (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) (h : Nat.Coprime m n) : b (m * n) = b m * b n := by
  unfold b
  rw [← card_product]
  symm
  have key : ∀ x y : ℕ, x ∣ m → y ∣ n →
      (((x * y) % 2 = 1 ∧ Nat.gcd (x * y) (m * n / (x * y)) = 1) ↔
      ((x % 2 = 1 ∧ Nat.gcd x (m / x) = 1) ∧ (y % 2 = 1 ∧ Nat.gcd y (n / y) = 1))) := by
    intro x y hx hy
    rw [← Nat.div_mul_div_comm hx hy]
    have c1 : Nat.Coprime x (n / y) :=
      (h.coprime_dvd_left hx).coprime_dvd_right (Nat.div_dvd_of_dvd hy)
    have c2 : Nat.Coprime y (m / x) :=
      (h.symm.coprime_dvd_left hy).coprime_dvd_right (Nat.div_dvd_of_dvd hx)
    have o : (x * y) % 2 = 1 ↔ x % 2 = 1 ∧ y % 2 = 1 := by
      simp only [← Nat.odd_iff, Nat.odd_mul]
    have q : Nat.Coprime (x * y) (m / x * (n / y)) ↔
        Nat.Coprime x (m / x) ∧ Nat.Coprime y (n / y) := by
      simp only [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right]
      tauto
    simp only [Nat.coprime_iff_gcd_eq_one] at q
    rw [o, q]
    tauto
  refine card_nbij' (fun z => z.1 * z.2) (fun d => (Nat.gcd d m, Nat.gcd d n)) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [mem_coe, mem_product, mem_filter, Nat.mem_divisors] at hz ⊢
    obtain ⟨⟨⟨hx, _⟩, px⟩, ⟨⟨hy, _⟩, py⟩⟩ := hz
    exact ⟨⟨mul_dvd_mul hx hy, mul_ne_zero hm hn⟩, (key _ _ hx hy).2 ⟨px, py⟩⟩
  · intro d hd
    simp only [mem_coe, mem_product, mem_filter, Nat.mem_divisors] at hd ⊢
    obtain ⟨⟨hd, _⟩, pd⟩ := hd
    have e : Nat.gcd d m * Nat.gcd d n = d := by
      rw [← Nat.Coprime.gcd_mul d h]
      exact Nat.gcd_eq_left hd
    have := (key _ _ (Nat.gcd_dvd_right d m) (Nat.gcd_dvd_right d n)).1 (by rw [e]; exact pd)
    exact ⟨⟨⟨Nat.gcd_dvd_right d m, hm⟩, this.1⟩, ⟨⟨Nat.gcd_dvd_right d n, hn⟩, this.2⟩⟩
  · intro z hz
    simp only [mem_coe, mem_product, mem_filter, Nat.mem_divisors] at hz
    obtain ⟨⟨⟨hx, _⟩, _⟩, ⟨⟨hy, _⟩, _⟩⟩ := hz
    have e1 : Nat.gcd (z.1 * z.2) m = z.1 := by
      rw [Nat.Coprime.gcd_mul_right_cancel z.1 (h.symm.coprime_dvd_left hy)]
      exact Nat.gcd_eq_left hx
    have e2 : Nat.gcd (z.1 * z.2) n = z.2 := by
      rw [Nat.Coprime.gcd_mul_left_cancel z.2 (h.coprime_dvd_left hx)]
      exact Nat.gcd_eq_left hy
    exact Prod.ext e1 e2
  · intro d hd
    simp only [mem_coe, mem_filter, Nat.mem_divisors] at hd
    show Nat.gcd d m * Nat.gcd d n = d
    rw [← Nat.Coprime.gcd_mul d h]
    exact Nat.gcd_eq_left hd.1.1

lemma βmult : β.IsMultiplicative := by
  refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.2 ⟨?_, ?_⟩
  · show ((b 1 : ℕ) : ℚ) = 1
    rw [b1, Nat.cast_one]
  · intro m n hm hn h
    show ((b (m*n) : ℕ) : ℚ) = (b m : ℚ) * (b n : ℚ)
    rw [bmul m n hm hn h, Nat.cast_mul]

lemma bpp (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) : b (p ^ k) = if p = 2 then 1 else 2 := by
  have hpk : p ^ k ≠ 0 := pow_ne_zero _ hp.ne_zero
  have h1p : 1 < p ^ k := Nat.one_lt_pow (by omega) hp.one_lt
  unfold b
  split_ifs with h2
  · rw [card_eq_one]
    refine ⟨1, ?_⟩
    ext d
    rw [mem_filter, Nat.mem_divisors, mem_singleton]
    constructor
    · rintro ⟨⟨hd, _⟩, ho, _⟩
      obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow hp).1 hd
      rcases Nat.eq_zero_or_pos i with hi | hi
      · rw [hi, pow_zero]
      · have : 2 ∣ p ^ i := h2 ▸ dvd_pow_self p (by omega)
        omega
    · intro hd
      subst hd
      exact ⟨⟨one_dvd _, hpk⟩, by norm_num, Nat.gcd_one_left _⟩
  · have hodd : Odd p := hp.odd_of_ne_two h2
    have : (p^k).divisors.filter (fun d => d % 2 = 1 ∧ Nat.gcd d (p^k / d) = 1) = {1, p^k} := by
      ext d
      rw [mem_filter, Nat.mem_divisors, mem_insert, mem_singleton]
      constructor
      · rintro ⟨⟨hd, _⟩, _, hg⟩
        obtain ⟨i, hik, rfl⟩ := (Nat.dvd_prime_pow hp).1 hd
        rcases Nat.eq_zero_or_pos i with hi | hi
        · left
          rw [hi, pow_zero]
        · rcases eq_or_lt_of_le hik with hi2 | hi2
          · right
            rw [hi2]
          · exfalso
            rw [Nat.pow_div hik hp.pos] at hg
            have : p ∣ Nat.gcd (p^i) (p^(k-i)) :=
              Nat.dvd_gcd (dvd_pow_self p (by omega)) (dvd_pow_self p (by omega))
            rw [hg] at this
            exact hp.not_dvd_one this
      · intro hd
        rcases hd with hd | hd
        · subst hd
          exact ⟨⟨one_dvd _, hpk⟩, by norm_num, Nat.gcd_one_left _⟩
        · subst hd
          refine ⟨⟨dvd_rfl, hpk⟩, Nat.odd_iff.1 hodd.pow, ?_⟩
          rw [Nat.div_self (Nat.pos_of_ne_zero hpk)]
          exact Nat.gcd_one_right _
    rw [this, card_pair (by omega)]

lemma conv' (n : ℕ) : (f * f) n = ∑ d ∈ n.divisors, f d * f (n / d) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => f x * f y)]

lemma ffb : f * f = β := by
  refine (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ (fmult.mul fmult) _ βmult).2 ?_
  intro p k hp
  rw [conv', Nat.sum_divisors_prime_pow hp]
  have e : ∑ i ∈ range (k+1), f (p^i) * f (p^k / p^i)
      = ∑ i ∈ range (k+1), g (c p i) * g (c p (k - i)) := by
    refine sum_congr rfl (fun i hi => ?_)
    have := mem_range.1 hi
    rw [Nat.pow_div (by omega) hp.pos, fpp p i hp, fpp p (k-i) hp]
  rw [e]
  show _ = ((b (p^k) : ℕ) : ℚ)
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp [c, g0, b1]
  · rw [bpp p k hp hk]
    by_cases h2 : p = 2
    · simp only [c, if_pos h2, Nat.cast_one]
      exact S1 k
    · simp only [c, if_neg h2, Nat.cast_ofNat]
      exact T2 k hk

lemma gval (m : ℕ) : A005187 m ≤ 2 * m ∧ ∃ u : ℕ, Odd u ∧ g m * 2 ^ A005187 m = u := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hA : A005187 m = (Nat.factorial m).factorization 2 + m := by
    unfold A005187
    simp only [Nat.factorization_def _ Nat.prime_two]
    exact padicValNat_factorial_mul m
  have hle : (Nat.factorial m).factorization 2 ≤ m := by
    rw [Nat.factorization_def _ Nat.prime_two]
    have := sub_one_mul_padicValNat_factorial (p := 2) m
    omega
  have hcb : Nat.centralBinom m * Nat.factorial m * Nat.factorial m = Nat.factorial (2 * m) := by
    have := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    rwa [show 2 * m - m = m by omega, ← Nat.centralBinom_eq_two_mul_choose] at this
  have hc0 : Nat.centralBinom m ≠ 0 := Nat.centralBinom_ne_zero m
  have hf0 : Nat.factorial m ≠ 0 := Nat.factorial_ne_zero m
  have hv : (Nat.centralBinom m).factorization 2 + A005187 m = 2 * m := by
    have h : A005187 m = (Nat.centralBinom m * Nat.factorial m * Nat.factorial m).factorization 2 := by
      rw [hcb]
      rfl
    rw [Nat.factorization_mul (mul_ne_zero hc0 hf0) hf0, Nat.factorization_mul hc0 hf0,
      Finsupp.add_apply, Finsupp.add_apply] at h
    omega
  refine ⟨by omega, ordCompl[2] (Nat.centralBinom m), ?_, ?_⟩
  · rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact Nat.not_dvd_ordCompl Nat.prime_two hc0
  · have h' : (2:ℚ) ^ (Nat.centralBinom m).factorization 2 * (ordCompl[2] (Nat.centralBinom m) : ℕ)
        = (Nat.centralBinom m : ℚ) := by
      exact_mod_cast Nat.ordProj_mul_ordCompl_eq_self (Nat.centralBinom m) 2
    have p4 : (4:ℚ)^m = 2 ^ (Nat.centralBinom m).factorization 2 * 2 ^ A005187 m := by
      rw [← pow_add, hv, pow_mul]
      norm_num
    unfold g
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity), p4]
    linear_combination (-(2:ℚ) ^ A005187 m) * h'

def E (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, A005187 (c p (n.factorization p))

lemma Ele (n : ℕ) (hn : n ≠ 0) : E n ≤ 2 * n := by
  have h1 : E n ≤ ∑ p ∈ n.primeFactors, 2 * n.factorization p := by
    refine sum_le_sum (fun p _ => ?_)
    have h := (gval (c p (n.factorization p))).1
    have : c p (n.factorization p) ≤ n.factorization p := by
      unfold c
      split_ifs <;> omega
    omega
  rw [← mul_sum] at h1
  have h2 : 2 ^ (∑ p ∈ n.primeFactors, n.factorization p) ≤ n := by
    rw [← prod_pow_eq_pow_sum]
    have e : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
      have := Nat.factorization_prod_pow_eq_self hn
      rwa [Finsupp.prod, Nat.support_factorization] at this
    refine le_trans (prod_le_prod' (fun p hp => ?_)) e.le
    exact Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _
  have h3 : (∑ p ∈ n.primeFactors, n.factorization p) < 2 ^ (∑ p ∈ n.primeFactors, n.factorization p) :=
    Nat.lt_two_pow_self
  omega

lemma fval (n : ℕ) (hn : n ≠ 0) : ∃ U : ℕ, Odd U ∧ f n * 2 ^ E n = U := by
  choose u hu using fun m => (gval m).2
  refine ⟨∏ p ∈ n.primeFactors, u (c p (n.factorization p)), ?_, ?_⟩
  · exact prod_induction _ (fun x : ℕ => Odd x) (fun x y hx hy => hx.mul hy) odd_one
      (fun p _ => (hu _).1)
  · rw [f_apply n hn, Finsupp.prod, Nat.support_factorization, E, ← prod_pow_eq_pow_sum,
      ← prod_mul_distrib, Nat.cast_prod]
    exact prod_congr rfl (fun p _ => (hu _).2)

lemma fint (n : ℕ) (hn : n ≠ 0) : ∃ U : ℕ, Odd U ∧ f n * 4 ^ n = ((U * 2 ^ (2 * n - E n) : ℕ) : ℚ) := by
  obtain ⟨U, hU, h⟩ := fval n hn
  refine ⟨U, hU, ?_⟩
  have p4 : (4:ℚ)^n = 2 ^ E n * 2 ^ (2 * n - E n) := by
    rw [← pow_add, Nat.add_sub_cancel' (Ele n hn), pow_mul]
    norm_num
  rw [p4, ← mul_assoc, h]
  push_cast
  ring

lemma Fval (k : ℕ) : ∀ n, 1 ≤ n → n ≤ k → ((F k n : ℤ) : ℚ) = f n * 4 ^ n := by
  induction k with
  | zero => intro n h1 h2; omega
  | succ k ih =>
    intro n h1 h2
    by_cases hn : n ≤ 1
    · have : n = 1 := by omega
      subst this
      rw [fmult.map_one]
      simp [F]
    · have hn0 : n ≠ 0 := by omega
      have hs : ((∑ d ∈ Ico 2 n,
          if d ∣ n then F k d * F k (n / d) * 4 ^ (n - d - n / d) else 0 : ℤ) : ℚ)
          = (∑ d ∈ Ico 2 n, if d ∣ n then f d * f (n / d) else 0) * 4 ^ n := by
        rw [Int.cast_sum, sum_mul]
        refine sum_congr rfl (fun d hd => ?_)
        rw [mem_Ico] at hd
        by_cases hdv : d ∣ n
        · rw [if_pos hdv, if_pos hdv]
          have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdv
          have hq : 2 ≤ n / d := by
            by_contra hc
            have : d * (n / d) ≤ d * 1 := Nat.mul_le_mul_left d (by omega)
            omega
          have hsum : d + n / d ≤ n := by
            have := Nat.add_le_mul hd.1 hq
            omega
          have hqlt : n / d < n := Nat.div_lt_self (by omega) (by omega)
          have hp : (4:ℚ)^n = 4 ^ d * 4 ^ (n / d) * 4 ^ (n - d - n / d) := by
            rw [← pow_add, ← pow_add]
            exact congrArg _ (by omega)
          rw [Int.cast_mul, Int.cast_mul, Int.cast_pow, ih d (by omega) (by omega),
            ih (n / d) (by omega) (by omega)]
          conv_rhs => rw [hp]
          push_cast
          ring
        · rw [if_neg hdv, if_neg hdv, Int.cast_zero, zero_mul]
      have hb : (b n : ℚ) = (∑ d ∈ Ico 2 n, if d ∣ n then f d * f (n / d) else 0) + 2 * f n := by
        have h0 : (f * f) n = (b n : ℚ) := by
          rw [ffb]
          rfl
        rw [← h0, conv']
        have hdiv : n.divisors = insert 1 (insert n ((Ico 2 n).filter (fun d => d ∣ n))) := by
          ext d
          simp only [Nat.mem_divisors, mem_insert, mem_filter, mem_Ico]
          constructor
          · intro hd
            have hle := Nat.le_of_dvd (by omega) hd.1
            have hpos := Nat.pos_of_dvd_of_pos hd.1 (by omega : 0 < n)
            by_cases e1 : d = 1
            · exact Or.inl e1
            by_cases e2 : d = n
            · exact Or.inr (Or.inl e2)
            exact Or.inr (Or.inr ⟨by omega, hd.1⟩)
          · intro hd
            refine ⟨?_, hn0⟩
            rcases hd with hd | hd | hd
            · rw [hd]; exact one_dvd _
            · rw [hd]
            · exact hd.2
        have m1 : 1 ∉ insert n ((Ico 2 n).filter (fun d => d ∣ n)) := by
          simp only [mem_insert, mem_filter, mem_Ico]
          omega
        have m2 : n ∉ (Ico 2 n).filter (fun d => d ∣ n) := by
          simp only [mem_filter, mem_Ico]
          omega
        rw [hdiv, sum_insert m1, sum_insert m2, sum_filter, Nat.div_one,
          Nat.div_self (by omega : 0 < n), fmult.map_one]
        ring
      obtain ⟨U, _, hU⟩ := fint n hn0
      have hX : (b n : ℤ) * 4 ^ n - (∑ d ∈ Ico 2 n,
          if d ∣ n then F k d * F k (n / d) * 4 ^ (n - d - n / d) else 0)
          = 2 * ((U * 2 ^ (2 * n - E n) : ℕ) : ℤ) := by
        apply Int.cast_injective (α := ℚ)
        rw [Int.cast_sub, hs]
        simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]
        rw [← hU, hb]
        ring
      have hF : F (k+1) n = ((U * 2 ^ (2 * n - E n) : ℕ) : ℤ) := by
        simp only [F, if_neg hn]
        rw [hX]
        omega
      rw [hF, Int.cast_natCast, hU]

end OMA.Aux318314

theorem OMA.solution : type_of% @OMA.S_oeis_a318314.main := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  obtain ⟨U, hU, h⟩ := OMA.Aux318314.fint n hn0
  have hF : OMA.S_oeis_a318314.F n n = ((U * 2 ^ (2 * n - OMA.Aux318314.E n) : ℕ) : ℤ) := by
    apply Int.cast_injective (α := ℚ)
    rw [OMA.Aux318314.Fval n n hn (le_refl n), h, Int.cast_natCast]
  have p4 : 4 ^ n = 2 ^ OMA.Aux318314.E n * 2 ^ (2 * n - OMA.Aux318314.E n) := by
    rw [← pow_add, Nat.add_sub_cancel' (OMA.Aux318314.Ele n hn0), pow_mul]
    norm_num
  have hc : Nat.gcd U (2 ^ OMA.Aux318314.E n) = 1 :=
    Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 hU)
  have hg : Int.gcd (OMA.S_oeis_a318314.F n n) (4 ^ n) = 2 ^ (2 * n - OMA.Aux318314.E n) := by
    have h4 : ((4:ℤ) ^ n) = ((4 ^ n : ℕ) : ℤ) := by norm_num
    rw [hF, h4, Int.gcd_natCast_natCast, p4, Nat.gcd_mul_right, hc, one_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  show _ = 2 ^ OMA.Aux318314.E n
  unfold OMA.S_oeis_a318314.a
  rw [hg, p4]
  exact Nat.mul_div_cancel _ (pow_pos (by norm_num) _)
