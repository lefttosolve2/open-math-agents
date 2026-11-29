import OMAStatements.S_oeis_a135646

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.P_oeis_a135646

open Filter Topology Finset ArithmeticFunction

private lemma sum_moebius_divisors (n : ℕ) :
    ∑ d ∈ n.divisors, (moebius d : ℤ) = if n = 1 then 1 else 0 := by
  have h := congr_arg (fun f : ArithmeticFunction ℤ => f n) moebius_mul_coe_zeta
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (f := fun d e => moebius d * (zeta : ArithmeticFunction ℤ) e)] at h
  have h1 : (∑ d ∈ n.divisors, moebius d * (zeta : ArithmeticFunction ℤ) (n / d)) =
      ∑ d ∈ n.divisors, moebius d := by
    apply Finset.sum_congr rfl
    intro d hd
    have hnd : n / d ≠ 0 := by
      have hn : n ≠ 0 := Nat.ne_zero_of_mem_divisors hd
      have hdle : d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.dvd_of_mem_divisors hd)
      exact Nat.div_ne_zero_iff.mpr ⟨(Nat.pos_of_mem_divisors hd).ne', hdle⟩
    simp [natCoe_apply, zeta_apply, hnd]
  rw [h1] at h
  simpa [one_apply] using h

private lemma abs_moebius_le_one (d : ℕ) : |(moebius d : ℝ)| ≤ 1 := by
  by_cases h : Squarefree d
  · rw [moebius_apply_of_squarefree h]
    simp
  · rw [moebius_eq_zero_of_not_squarefree h]
    simp

private lemma card_Icc_dvd (n d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Icc 1 n).filter (fun j => d ∣ j)).card = n / d := by
  have hbij : ((Finset.Icc 1 n).filter (fun j => d ∣ j)).card = (Finset.Icc 1 (n / d)).card := by
    symm
    refine Finset.card_bij (fun k _ => d * k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc, Finset.mem_filter] at hk ⊢
      refine ⟨⟨Nat.mul_pos hd hk.1, ?_⟩, dvd_mul_right d k⟩
      calc d * k ≤ d * (n / d) := Nat.mul_le_mul_left d hk.2
        _ ≤ n := Nat.mul_div_le n d
    · intro k₁ _ k₂ _ heq
      exact Nat.eq_of_mul_eq_mul_left hd heq
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_Icc] at hj
      rcases hj.2 with ⟨k, rfl⟩
      refine ⟨k, ?_, rfl⟩
      simp only [Finset.mem_Icc]
      refine ⟨?_, (Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using hj.1.2)⟩
      by_contra hk0
      simp only [not_le, Nat.lt_one_iff] at hk0
      subst hk0
      omega
  rw [hbij, Nat.card_Icc, Nat.add_sub_cancel]

private lemma card_coprime_Icc (i n : ℕ) (hi : 1 ≤ i) :
    (((Finset.Icc 1 n).filter (fun j => Nat.Coprime i j)).card : ℤ) =
    ∑ d ∈ i.divisors, (moebius d : ℤ) * ((n / d : ℕ) : ℤ) := by
  have hi0 : i ≠ 0 := by omega
  rw [Finset.card_filter, Nat.cast_sum]
  have h1 : ∀ j ∈ Finset.Icc 1 n,
      ((if Nat.Coprime i j then 1 else 0 : ℕ) : ℤ) =
      ∑ d ∈ i.divisors, if d ∣ j then (moebius d : ℤ) else 0 := by
    intro j hj
    have hj0 : j ≠ 0 := by
      simp only [Finset.mem_Icc] at hj
      omega
    have hcop : ((if Nat.Coprime i j then 1 else 0 : ℕ) : ℤ) =
        ∑ d ∈ (Nat.gcd i j).divisors, (moebius d : ℤ) := by
      rw [sum_moebius_divisors]
      simp [Nat.Coprime]
    rw [hcop, ← Finset.sum_filter]
    congr 1
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hdi, hdj⟩, _⟩
      exact ⟨⟨hdi, hi0⟩, hdj⟩
    · rintro ⟨⟨hdi, _⟩, hdj⟩
      exact ⟨⟨hdi, hdj⟩, Nat.gcd_ne_zero_left hi0⟩
  calc ∑ j ∈ Finset.Icc 1 n, ((if Nat.Coprime i j then 1 else 0 : ℕ) : ℤ)
      = ∑ j ∈ Finset.Icc 1 n, ∑ d ∈ i.divisors, if d ∣ j then (moebius d : ℤ) else 0 :=
        Finset.sum_congr rfl h1
    _ = ∑ d ∈ i.divisors, ∑ j ∈ Finset.Icc 1 n, if d ∣ j then (moebius d : ℤ) else 0 :=
        Finset.sum_comm
    _ = ∑ d ∈ i.divisors, (moebius d : ℤ) * ((n / d : ℕ) : ℤ) := by
        apply Finset.sum_congr rfl
        intro d hd
        have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, card_Icc_dvd n d hd1]

private lemma card_coprime_Icc_self (i : ℕ) (hi : 1 ≤ i) :
    ((Finset.Icc 1 i).filter (fun j => Nat.Coprime i j)).card = Nat.totient i := by
  rw [Nat.totient]
  rcases eq_or_lt_of_le hi with rfl | hi2
  · decide
  · congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hji⟩, hcop⟩
      refine ⟨lt_of_le_of_ne hji ?_, hcop⟩
      rintro rfl
      rw [Nat.coprime_self] at hcop
      omega
    · rintro ⟨hji, hcop⟩
      refine ⟨⟨?_, le_of_lt hji⟩, hcop⟩
      by_contra hj0
      simp only [not_le, Nat.lt_one_iff] at hj0
      subst hj0
      rw [Nat.coprime_zero_right] at hcop
      omega

private lemma totient_div_eq_sum_moebius (i : ℕ) (hi : 1 ≤ i) :
    (Nat.totient i : ℝ) / (i : ℝ) = ∑ d ∈ i.divisors, (moebius d : ℝ) / (d : ℝ) := by
  have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := card_coprime_Icc i i hi
  rw [card_coprime_Icc_self i hi] at h
  have hR : (Nat.totient i : ℝ) = ∑ d ∈ i.divisors, (moebius d : ℝ) * ((i / d : ℕ) : ℝ) := by
    have h' := congr_arg (Int.cast (R := ℝ)) h
    simpa only [Int.cast_natCast, Int.cast_sum, Int.cast_mul] using h'
  have hR2 : (Nat.totient i : ℝ) = (i : ℝ) * ∑ d ∈ i.divisors, (moebius d : ℝ) / (d : ℝ) := by
    rw [hR, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have hdiv : d ∣ i := Nat.dvd_of_mem_divisors hd
    rw [Nat.cast_div hdiv (Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne')]
    ring
  rw [hR2, mul_div_cancel_left₀ _ hi_ne]

private lemma sum_totient_div_eq (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, (Nat.totient i : ℝ) / (i : ℝ) =
    ∑ d ∈ Finset.Icc 1 m, ((moebius d : ℝ) / (d : ℝ)) * ((m / d : ℕ) : ℝ) := by
  calc ∑ i ∈ Finset.Icc 1 m, (Nat.totient i : ℝ) / (i : ℝ)
      = ∑ i ∈ Finset.Icc 1 m, ∑ d ∈ i.divisors, (moebius d : ℝ) / (d : ℝ) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact totient_div_eq_sum_moebius i (Finset.mem_Icc.mp hi).1
    _ = ∑ i ∈ Finset.Icc 1 m, ∑ d ∈ Finset.Icc 1 m, if d ∣ i then (moebius d : ℝ) / (d : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [← Finset.sum_filter]
        congr 1
        ext d
        simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        have hi1 := (Finset.mem_Icc.mp hi).1
        have him := (Finset.mem_Icc.mp hi).2
        constructor
        · rintro ⟨hdi, hi0⟩
          exact ⟨⟨Nat.pos_of_dvd_of_pos hdi hi1, (Nat.le_of_dvd hi1 hdi).trans him⟩, hdi⟩
        · rintro ⟨⟨_, _⟩, hdi⟩
          exact ⟨hdi, by omega⟩
    _ = ∑ d ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 m, if d ∣ i then (moebius d : ℝ) / (d : ℝ) else 0 :=
        Finset.sum_comm
    _ = ∑ d ∈ Finset.Icc 1 m, ((moebius d : ℝ) / (d : ℝ)) * ((m / d : ℕ) : ℝ) := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
          card_Icc_dvd m d (Finset.mem_Icc.mp hd).1]

private lemma a_eq_sum_moebius (m n : ℕ) :
    (OMA.S_oeis_a135646.a m n : ℝ) =
    ∑ d ∈ Finset.Icc 1 (min m n), (moebius d : ℝ) * ((m / d : ℕ) : ℝ) * ((n / d : ℕ) : ℝ) := by
  have ha_nat : OMA.S_oeis_a135646.a m n =
      ∑ i ∈ Finset.Icc 1 m, ((Finset.Icc 1 n).filter (fun j => Nat.Coprime i j)).card := by
    unfold OMA.S_oeis_a135646.a
    rw [Finset.card_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.card_filter]
  have ha_int : (OMA.S_oeis_a135646.a m n : ℤ) =
      ∑ d ∈ Finset.Icc 1 m, (moebius d : ℤ) * ((m / d : ℕ) : ℤ) * ((n / d : ℕ) : ℤ) := by
    rw [ha_nat, Nat.cast_sum]
    calc ∑ i ∈ Finset.Icc 1 m, (((Finset.Icc 1 n).filter (fun j => Nat.Coprime i j)).card : ℤ)
        = ∑ i ∈ Finset.Icc 1 m, ∑ d ∈ i.divisors, (moebius d : ℤ) * ((n / d : ℕ) : ℤ) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact card_coprime_Icc i n (Finset.mem_Icc.mp hi).1
      _ = ∑ i ∈ Finset.Icc 1 m, ∑ d ∈ Finset.Icc 1 m,
            if d ∣ i then (moebius d : ℤ) * ((n / d : ℕ) : ℤ) else 0 := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [← Finset.sum_filter]
          congr 1
          ext d
          simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
          have hi1 := (Finset.mem_Icc.mp hi).1
          have him := (Finset.mem_Icc.mp hi).2
          constructor
          · rintro ⟨hdi, _⟩
            exact ⟨⟨Nat.pos_of_dvd_of_pos hdi hi1, (Nat.le_of_dvd hi1 hdi).trans him⟩, hdi⟩
          · rintro ⟨⟨_, _⟩, hdi⟩
            exact ⟨hdi, by omega⟩
      _ = ∑ d ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 m,
            if d ∣ i then (moebius d : ℤ) * ((n / d : ℕ) : ℤ) else 0 := Finset.sum_comm
      _ = ∑ d ∈ Finset.Icc 1 m, (moebius d : ℤ) * ((m / d : ℕ) : ℤ) * ((n / d : ℕ) : ℤ) := by
          apply Finset.sum_congr rfl
          intro d hd
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
            card_Icc_dvd m d (Finset.mem_Icc.mp hd).1]
          ring
  have ha_min : (OMA.S_oeis_a135646.a m n : ℤ) =
      ∑ d ∈ Finset.Icc 1 (min m n), (moebius d : ℤ) * ((m / d : ℕ) : ℤ) * ((n / d : ℕ) : ℤ) := by
    rw [ha_int]
    symm
    apply Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left m n))
    intro d hd hnot
    simp only [Finset.mem_Icc] at hd hnot
    have hdn : n < d := by omega
    rw [Nat.div_eq_of_lt hdn]
    simp
  have h' := congr_arg (Int.cast (R := ℝ)) ha_min
  simpa only [Int.cast_natCast, Int.cast_sum, Int.cast_mul] using h'

private lemma sum_one_div_le_two_sqrt (m : ℕ) :
    ∑ d ∈ Finset.Icc 1 m, (1 : ℝ) / (d : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
  by_cases hm : m = 0
  · subst hm; simp
  set k := Nat.sqrt m
  have hk_le : k ≤ m := Nat.sqrt_le_self m
  have hsplit : Finset.Icc 1 m = Finset.Icc 1 k ∪ Finset.Ioc k m := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Ioc k m) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at hd1 hd2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have h1 : ∑ d ∈ Finset.Icc 1 k, (1 : ℝ) / (d : ℝ) ≤ Real.sqrt (m : ℝ) := by
    calc ∑ d ∈ Finset.Icc 1 k, (1 : ℝ) / (d : ℝ)
        ≤ ∑ _d ∈ Finset.Icc 1 k, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro d hd
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
          exact div_le_one_of_le₀ hd1 (by positivity)
      _ = (k : ℝ) := by simp [Nat.card_Icc]
      _ ≤ Real.sqrt (m : ℝ) := by
          rw [Real.le_sqrt (Nat.cast_nonneg k) (Nat.cast_nonneg m)]
          have hsq : k ^ 2 ≤ m := by simpa [sq] using Nat.sqrt_le m
          exact_mod_cast hsq
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))
  have h2 : ∑ d ∈ Finset.Ioc k m, (1 : ℝ) / (d : ℝ) ≤ Real.sqrt (m : ℝ) := by
    have hlt : Real.sqrt (m : ℝ) < (k : ℝ) + 1 := by
      rw [Real.sqrt_lt' (by positivity)]
      have hsq : m < (k + 1) ^ 2 := by
        simpa [sq] using Nat.lt_succ_sqrt m
      exact_mod_cast hsq
    calc ∑ d ∈ Finset.Ioc k m, (1 : ℝ) / (d : ℝ)
        ≤ ∑ _d ∈ Finset.Ioc k m, (1 : ℝ) / Real.sqrt (m : ℝ) := by
          apply Finset.sum_le_sum
          intro d hd
          have hkd : (k : ℝ) + 1 ≤ (d : ℝ) := by
            have : k + 1 ≤ d := (Finset.mem_Ioc.mp hd).1
            exact_mod_cast this
          exact one_div_le_one_div_of_le hsqrt_pos (le_of_lt (lt_of_lt_of_le hlt hkd))
      _ = ((m - k : ℕ) : ℝ) * (1 / Real.sqrt (m : ℝ)) := by simp [Nat.card_Ioc]
      _ ≤ (m : ℝ) * (1 / Real.sqrt (m : ℝ)) := by
          gcongr
          exact_mod_cast Nat.sub_le m k
      _ = Real.sqrt (m : ℝ) := by
          rw [mul_one_div, Real.div_sqrt]
  linarith

private lemma tendsto_sum_Icc_inv_sq :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2)
      atTop (𝓝 (Real.pi ^ 2 / 6)) := by
  have h := hasSum_zeta_two.tendsto_sum_nat
  have hcomp : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N + 1), (1 : ℝ) / (k : ℝ) ^ 2)
      atTop (𝓝 (Real.pi ^ 2 / 6)) := h.comp (tendsto_add_atTop_nat 1)
  refine hcomp.congr fun N => ?_
  have hrange : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp)]
  simp

private lemma summable_moebius_div_sq :
    Summable (fun d : ℕ => (moebius d : ℝ) / (d : ℝ) ^ 2) := by
  refine Summable.of_norm_bounded hasSum_zeta_two.summable fun d => ?_
  have hd_abs : |(d : ℝ)| = (d : ℝ) := abs_of_nonneg (Nat.cast_nonneg d)
  rw [Real.norm_eq_abs, abs_div, abs_pow, hd_abs]
  gcongr
  exact abs_moebius_le_one d

private lemma tendsto_sum_Icc_moebius_div_sq :
    Tendsto (fun N : ℕ => ∑ d ∈ Finset.Icc 1 N, (moebius d : ℝ) / (d : ℝ) ^ 2)
      atTop (𝓝 (6 / Real.pi ^ 2)) := by
  set F : ℕ → ℝ := fun N => ∑ d ∈ Finset.Icc 1 N, (moebius d : ℝ) / (d : ℝ) ^ 2
  set G : ℕ → ℝ := fun N => ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2
  set S : ℝ := ∑' d : ℕ, (moebius d : ℝ) / (d : ℝ) ^ 2
  set Z : ℝ := Real.pi ^ 2 / 6
  have hF : Tendsto F atTop (𝓝 S) := by
    have h := (summable_moebius_div_sq.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    refine h.congr fun N => ?_
    have hrange : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    dsimp only [Function.comp_apply, F]
    rw [hrange, Finset.sum_insert (by simp)]
    simp
  have hG : Tendsto G atTop (𝓝 Z) := tendsto_sum_Icc_inv_sq
  have hFG_SZ : Tendsto (fun N => F N * G N) atTop (𝓝 (S * Z)) := hF.mul hG
  have hFG_one : Tendsto (fun N => F N * G N) atTop (𝓝 1) := by
    have hsqrt_top : Tendsto Nat.sqrt atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      exact ⟨b * b, fun n hn => by
        rw [Nat.le_sqrt]
        exact hn⟩
    have hbound_zero : Tendsto (fun N => 2 * G N * (G N - G (Nat.sqrt N))) atTop (𝓝 0) := by
      have hGm : Tendsto (fun N => G (Nat.sqrt N)) atTop (𝓝 Z) := hG.comp hsqrt_top
      have := ((tendsto_const_nhds (x := (2 : ℝ))).mul hG).mul (hG.sub hGm)
      simpa using this
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Metric.tendsto_nhds] at hbound_zero
    filter_upwards [hbound_zero ε hε, eventually_ge_atTop 1] with N hN hN1
    rw [Real.dist_eq] at hN ⊢
    have hFG_split : F N * G N - 1 =
        ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => N < p.1 * p.2),
          (moebius p.1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) ^ 2 := by
      have hprod : F N * G N =
          ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, (moebius p.1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) ^ 2 := by
        simp only [F, G, Finset.sum_mul_sum, Finset.sum_product]
        apply Finset.sum_congr rfl
        intro d _
        apply Finset.sum_congr rfl
        intro k _
        ring
      rw [hprod, ← Finset.sum_filter_add_sum_filter_not
        (Finset.Icc 1 N ×ˢ Finset.Icc 1 N) (fun p => N < p.1 * p.2)]
      have hle_sum :
          ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => ¬ N < p.1 * p.2),
            (moebius p.1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) ^ 2 = 1 := by
        have hfiber :
            ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => ¬ N < p.1 * p.2),
              (moebius p.1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) ^ 2 =
            ∑ n ∈ Finset.Icc 1 N,
              ∑ p ∈ ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => ¬ N < p.1 * p.2)).filter
                (fun p => p.1 * p.2 = n),
              (moebius p.1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) ^ 2 := by
          rw [Finset.sum_fiberwise_of_maps_to]
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, not_lt] at hp ⊢
          exact ⟨Nat.mul_pos hp.1.1.1 hp.1.2.1, hp.2⟩
        rw [hfiber]
        have hterm : ∀ n ∈ Finset.Icc 1 N,
            ∑ p ∈ ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => ¬ N < p.1 * p.2)).filter
              (fun p => p.1 * p.2 = n),
            (moebius p.1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) ^ 2 =
            if n = 1 then 1 else 0 := by
          intro n hn
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
          have hbij :
              ∑ p ∈ ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => ¬ N < p.1 * p.2)).filter
                (fun p => p.1 * p.2 = n),
              (moebius p.1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) ^ 2 =
              ∑ d ∈ n.divisors, (moebius d : ℝ) / (n : ℝ) ^ 2 := by
            refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
            · intro p hp
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, not_lt] at hp
              exact Nat.mem_divisors.mpr ⟨⟨p.2, hp.2.symm⟩, by omega⟩
            · intro p₁ hp₁ p₂ hp₂ heq
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, not_lt] at hp₁ hp₂
              have h1pos : 0 < p₁.1 := hp₁.1.1.1.1
              have h2eq : p₁.2 = p₂.2 := by
                apply Nat.eq_of_mul_eq_mul_left h1pos
                rw [hp₁.2, heq, hp₂.2]
              exact Prod.ext heq h2eq
            · intro d hd
              have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
              have hdiv : d ∣ n := Nat.dvd_of_mem_divisors hd
              have hd_le : d ≤ n := Nat.le_of_dvd hn1 hdiv
              have hq1 : 1 ≤ n / d := Nat.div_pos hd_le hd1
              have hq_le : n / d ≤ n := Nat.div_le_self n d
              refine ⟨(d, n / d), ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, not_lt]
              have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdiv
              exact ⟨⟨⟨⟨hd1, hd_le.trans hnN⟩, ⟨hq1, hq_le.trans hnN⟩⟩, hmul.le.trans hnN⟩, hmul⟩
            · intro p hp
              simp only [Finset.mem_filter] at hp
              have hmul : (p.1 : ℝ) * (p.2 : ℝ) = (n : ℝ) := by exact_mod_cast hp.2
              rw [hmul]
          rw [hbij, ← Finset.sum_div]
          have hsum_R : (∑ d ∈ n.divisors, (moebius d : ℝ)) = if n = 1 then 1 else 0 := by
            have h' := congr_arg (Int.cast (R := ℝ)) (sum_moebius_divisors n)
            simpa using h'
          rw [hsum_R]
          split_ifs with h
          · subst h; simp
          · simp
        rw [Finset.sum_congr rfl hterm]
        simp [Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩]
      linarith
    have habs_le : |F N * G N - 1| ≤ 2 * G N * (G N - G (Nat.sqrt N)) := by
      rw [hFG_split]
      set M := Nat.sqrt N
      have hM_le : M ≤ N := Nat.sqrt_le_self N
      have hsub : (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => N < p.1 * p.2) ⊆
          (Finset.Ioc M N ×ˢ Finset.Icc 1 N) ∪ (Finset.Icc 1 N ×ˢ Finset.Ioc M N) := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_union,
          Finset.mem_Ioc] at hp ⊢
        by_cases h1 : M < p.1
        · left; exact ⟨⟨h1, hp.1.1.2⟩, hp.1.2⟩
        · right
          refine ⟨hp.1.1, ?_, hp.1.2.2⟩
          by_contra h2
          have hmul : p.1 * p.2 ≤ M * M := Nat.mul_le_mul (by omega) (by omega)
          have hM2 : M * M ≤ N := Nat.sqrt_le N
          omega
      have hGsub : ∑ k ∈ Finset.Ioc M N, (1 : ℝ) / (k : ℝ) ^ 2 = G N - G M := by
        have hunion : Finset.Icc 1 N = Finset.Icc 1 M ∪ Finset.Ioc M N := by
          ext k
          simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
          omega
        have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Ioc M N) := by
          rw [Finset.disjoint_left]
          intro k hk1 hk2
          simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk1 hk2
          omega
        have : G N = G M + ∑ k ∈ Finset.Ioc M N, (1 : ℝ) / (k : ℝ) ^ 2 := by
          simp only [G]
          rw [hunion, Finset.sum_union hdisj]
        linarith
      calc |∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => N < p.1 * p.2),
              (moebius p.1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) ^ 2|
          ≤ ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => N < p.1 * p.2),
              |(moebius p.1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) ^ 2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => N < p.1 * p.2),
              ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) := by
            apply Finset.sum_le_sum
            intro p _
            have hp1_abs : |(p.1 : ℝ)| = (p.1 : ℝ) := abs_of_nonneg (Nat.cast_nonneg p.1)
            have hp2_abs : |(p.2 : ℝ)| = (p.2 : ℝ) := abs_of_nonneg (Nat.cast_nonneg p.2)
            rw [abs_div, abs_pow, abs_mul, hp1_abs, hp2_abs]
            calc |(moebius p.1 : ℝ)| / ((p.1 : ℝ) * (p.2 : ℝ)) ^ 2
                ≤ 1 / ((p.1 : ℝ) * (p.2 : ℝ)) ^ 2 := by
                  gcongr
                  exact abs_moebius_le_one p.1
              _ = ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) := by ring
        _ ≤ ∑ p ∈ (Finset.Ioc M N ×ˢ Finset.Icc 1 N) ∪ (Finset.Icc 1 N ×ˢ Finset.Ioc M N),
              ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hsub
            intro p _ _
            positivity
        _ ≤ (∑ p ∈ Finset.Ioc M N ×ˢ Finset.Icc 1 N,
              ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2)) +
            (∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Ioc M N,
              ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2)) := by
            have hun := Finset.sum_union_inter
              (s₁ := Finset.Ioc M N ×ˢ Finset.Icc 1 N)
              (s₂ := Finset.Icc 1 N ×ˢ Finset.Ioc M N)
              (f := fun p : ℕ × ℕ => ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2))
            have hinter : 0 ≤ ∑ p ∈ (Finset.Ioc M N ×ˢ Finset.Icc 1 N) ∩
                (Finset.Icc 1 N ×ˢ Finset.Ioc M N),
                ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) :=
              Finset.sum_nonneg fun p _ => by positivity
            linarith
        _ = (G N - G M) * G N + G N * (G N - G M) := by
            rw [Finset.sum_product, Finset.sum_product]
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hGsub]
            rfl
        _ = 2 * G N * (G N - G M) := by ring
    have hnonneg : 0 ≤ 2 * G N * (G N - G (Nat.sqrt N)) := by
      have hGnn : 0 ≤ G N := Finset.sum_nonneg fun k _ => by positivity
      have hGsub_nn : 0 ≤ G N - G (Nat.sqrt N) := by
        have hsub' : Finset.Icc 1 (Nat.sqrt N) ⊆ Finset.Icc 1 N :=
          Finset.Icc_subset_Icc_right (Nat.sqrt_le_self N)
        have hle : G (Nat.sqrt N) ≤ G N :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub' fun k _ _ => by positivity
        linarith
      positivity
    rw [sub_zero, abs_of_nonneg hnonneg] at hN
    exact lt_of_le_of_lt habs_le hN
  have hSZ : S * Z = 1 := tendsto_nhds_unique hFG_SZ hFG_one
  have hZne : Z ≠ 0 := by
    simp only [Z]
    positivity
  have hS : S = 6 / Real.pi ^ 2 := by
    have hpi : Real.pi ^ 2 ≠ 0 := by positivity
    have : S = 1 / Z := eq_one_div_of_mul_eq_one_left hSZ
    rw [this]
    simp only [Z]
    field_simp
  rwa [hS] at hF

private lemma tendsto_two_div_sqrt :
    Tendsto (fun n : ℕ => (2 : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  exact tendsto_const_nhds.div_atTop hsqrt

private lemma part1 (m n : ℕ) :
    (m : ℝ) * (n : ℝ) -
      ∑ i ∈ Finset.Icc 1 m, ((i : ℝ) - (Nat.totient i : ℝ)) * ((n : ℝ) / (i : ℝ)) =
    (n : ℝ) * ∑ i ∈ Finset.Icc 1 m, (Nat.totient i : ℝ) / (i : ℝ) := by
  have hsum :
      ∑ i ∈ Finset.Icc 1 m, ((i : ℝ) - (Nat.totient i : ℝ)) * ((n : ℝ) / (i : ℝ)) =
      ∑ i ∈ Finset.Icc 1 m, ((n : ℝ) - (n : ℝ) * ((Nat.totient i : ℝ) / (i : ℝ))) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hi).1; omega)
    field_simp
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
    ← Finset.mul_sum]
  have hsub : m + 1 - 1 = m := by omega
  rw [hsub]
  ring

private lemma part2 :
    Tendsto
      (fun m : ℕ =>
        (∑ i ∈ Finset.Icc 1 m, (Nat.totient i : ℝ) / (i : ℝ)) /
          (6 * (m : ℝ) / Real.pi ^ 2))
      atTop (𝓝 1) := by
  set F : ℕ → ℝ := fun m => ∑ d ∈ Finset.Icc 1 m, (moebius d : ℝ) / (d : ℝ) ^ 2
  have hdiv : Tendsto
      (fun m : ℕ => (∑ i ∈ Finset.Icc 1 m, (Nat.totient i : ℝ) / (i : ℝ)) / (m : ℝ))
      atTop (𝓝 (6 / Real.pi ^ 2)) := by
    have herr : Tendsto
        (fun m : ℕ => (∑ i ∈ Finset.Icc 1 m, (Nat.totient i : ℝ) / (i : ℝ)) / (m : ℝ) - F m)
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ tendsto_two_div_sqrt
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [Real.norm_eq_abs, sum_totient_div_eq]
      have hdiff :
          (∑ d ∈ Finset.Icc 1 m, ((moebius d : ℝ) / (d : ℝ)) * ((m / d : ℕ) : ℝ)) / (m : ℝ) - F m =
          (∑ d ∈ Finset.Icc 1 m,
            ((moebius d : ℝ) / (d : ℝ)) * (((m / d : ℕ) : ℝ) - (m : ℝ) / (d : ℝ))) / (m : ℝ) := by
        simp only [F]
        rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro d hd
        have hm0 : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
        have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hd).1; omega)
        field_simp
      rw [hdiff, abs_div, abs_of_pos hm_pos]
      have hnum :
          |∑ d ∈ Finset.Icc 1 m,
            ((moebius d : ℝ) / (d : ℝ)) * (((m / d : ℕ) : ℝ) - (m : ℝ) / (d : ℝ))| ≤
          2 * Real.sqrt (m : ℝ) := by
        calc |∑ d ∈ Finset.Icc 1 m,
                ((moebius d : ℝ) / (d : ℝ)) * (((m / d : ℕ) : ℝ) - (m : ℝ) / (d : ℝ))|
            ≤ ∑ d ∈ Finset.Icc 1 m,
                |((moebius d : ℝ) / (d : ℝ)) * (((m / d : ℕ) : ℝ) - (m : ℝ) / (d : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ d ∈ Finset.Icc 1 m, (1 : ℝ) / (d : ℝ) := by
              apply Finset.sum_le_sum
              intro d hd
              have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
              have hle : ((m / d : ℕ) : ℝ) ≤ (m : ℝ) / (d : ℝ) := by
                rw [le_div_iff₀ hd_pos]
                exact_mod_cast Nat.div_mul_le_self m d
              have hlt : (m : ℝ) / (d : ℝ) - ((m / d : ℕ) : ℝ) ≤ 1 := by
                have hlt_nat : m < d * (m / d + 1) :=
                  Nat.lt_mul_div_succ m (Finset.mem_Icc.mp hd).1
                have hlt_R : (m : ℝ) < (d : ℝ) * (((m / d : ℕ) : ℝ) + 1) := by exact_mod_cast hlt_nat
                have : (m : ℝ) / (d : ℝ) < ((m / d : ℕ) : ℝ) + 1 :=
                  (div_lt_iff₀ hd_pos).mpr (by linarith)
                linarith
              have hsub_abs : |((m / d : ℕ) : ℝ) - (m : ℝ) / (d : ℝ)| ≤ 1 := by
                rw [abs_sub_comm, abs_of_nonneg (by linarith)]
                exact hlt
              rw [abs_mul, abs_div, abs_of_pos hd_pos]
              calc |(moebius d : ℝ)| / (d : ℝ) * |((m / d : ℕ) : ℝ) - (m : ℝ) / (d : ℝ)|
                  ≤ (1 / (d : ℝ)) * 1 := by
                    gcongr
                    exact abs_moebius_le_one d
                _ = 1 / (d : ℝ) := mul_one _
          _ ≤ 2 * Real.sqrt (m : ℝ) := sum_one_div_le_two_sqrt m
      calc |∑ d ∈ Finset.Icc 1 m,
              ((moebius d : ℝ) / (d : ℝ)) * (((m / d : ℕ) : ℝ) - (m : ℝ) / (d : ℝ))| / (m : ℝ)
          ≤ (2 * Real.sqrt (m : ℝ)) / (m : ℝ) := by gcongr
        _ = 2 / Real.sqrt (m : ℝ) := by
            rw [mul_div_assoc, Real.sqrt_div_self, div_eq_mul_inv]
    have := herr.add tendsto_sum_Icc_moebius_div_sq
    simpa [F] using this
  have hpi : (6 : ℝ) / Real.pi ^ 2 ≠ 0 := by positivity
  have hquot := hdiv.div_const (6 / Real.pi ^ 2)
  rw [div_self hpi] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi0 : Real.pi ^ 2 ≠ 0 := by positivity
  field_simp

private lemma part4 :
    Tendsto
      (fun p : ℕ × ℕ =>
        (OMA.S_oeis_a135646.a p.1 p.2 : ℝ) / (6 * (p.1 : ℝ) * (p.2 : ℝ) / Real.pi ^ 2))
      (atTop ×ˢ atTop) (𝓝 1) := by
  set F : ℕ → ℝ := fun N => ∑ d ∈ Finset.Icc 1 N, (moebius d : ℝ) / (d : ℝ) ^ 2
  have hmin_top : Tendsto (fun p : ℕ × ℕ => min p.1 p.2) (atTop ×ˢ atTop) atTop := by
    rw [tendsto_atTop]
    intro b
    have h1 : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, b ≤ p.1 :=
      tendsto_fst.eventually (eventually_ge_atTop b)
    have h2 : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, b ≤ p.2 :=
      tendsto_snd.eventually (eventually_ge_atTop b)
    filter_upwards [h1, h2] with p hp1 hp2
    exact le_min hp1 hp2
  have hF_min : Tendsto (fun p : ℕ × ℕ => F (min p.1 p.2)) (atTop ×ˢ atTop) (𝓝 (6 / Real.pi ^ 2)) :=
    tendsto_sum_Icc_moebius_div_sq.comp hmin_top
  have hdiv : Tendsto
      (fun p : ℕ × ℕ => (OMA.S_oeis_a135646.a p.1 p.2 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)))
      (atTop ×ˢ atTop) (𝓝 (6 / Real.pi ^ 2)) := by
    have herr_bound : Tendsto
        (fun p : ℕ × ℕ => (2 : ℝ) / Real.sqrt (p.2 : ℝ) + (2 : ℝ) / Real.sqrt (p.1 : ℝ))
        (atTop ×ˢ atTop) (𝓝 0) := by
      have h1 : Tendsto (fun p : ℕ × ℕ => (2 : ℝ) / Real.sqrt (p.2 : ℝ)) (atTop ×ˢ atTop) (𝓝 0) :=
        tendsto_two_div_sqrt.comp tendsto_snd
      have h2 : Tendsto (fun p : ℕ × ℕ => (2 : ℝ) / Real.sqrt (p.1 : ℝ)) (atTop ×ˢ atTop) (𝓝 0) :=
        tendsto_two_div_sqrt.comp tendsto_fst
      simpa using h1.add h2
    have herr : Tendsto
        (fun p : ℕ × ℕ =>
          (OMA.S_oeis_a135646.a p.1 p.2 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) - F (min p.1 p.2))
        (atTop ×ˢ atTop) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ herr_bound
      have h1 : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, 1 ≤ p.1 :=
        tendsto_fst.eventually (eventually_ge_atTop 1)
      have h2 : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, 1 ≤ p.2 :=
        tendsto_snd.eventually (eventually_ge_atTop 1)
      filter_upwards [h1, h2] with p hp1 hp2
      rcases p with ⟨m, n⟩
      dsimp only at hp1 hp2 ⊢
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [Real.norm_eq_abs, a_eq_sum_moebius]
      have hdiff :
          (∑ d ∈ Finset.Icc 1 (min m n), (moebius d : ℝ) * ((m / d : ℕ) : ℝ) * ((n / d : ℕ) : ℝ)) /
            ((m : ℝ) * (n : ℝ)) - F (min m n) =
          (∑ d ∈ Finset.Icc 1 (min m n),
            (moebius d : ℝ) * (((m / d : ℕ) : ℝ) * ((n / d : ℕ) : ℝ) -
              (m : ℝ) * (n : ℝ) / (d : ℝ) ^ 2)) / ((m : ℝ) * (n : ℝ)) := by
        simp only [F]
        rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro d hd
        have hmn0 : (m : ℝ) * (n : ℝ) ≠ 0 := by positivity
        have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hd).1; omega)
        field_simp
      rw [hdiff, abs_div, abs_of_pos (mul_pos hm_pos hn_pos)]
      have hnum :
          |∑ d ∈ Finset.Icc 1 (min m n),
            (moebius d : ℝ) * (((m / d : ℕ) : ℝ) * ((n / d : ℕ) : ℝ) -
              (m : ℝ) * (n : ℝ) / (d : ℝ) ^ 2)| ≤
          ((m : ℝ) + (n : ℝ)) * (2 * Real.sqrt ((min m n : ℕ) : ℝ)) := by
        calc |∑ d ∈ Finset.Icc 1 (min m n),
                (moebius d : ℝ) * (((m / d : ℕ) : ℝ) * ((n / d : ℕ) : ℝ) -
                  (m : ℝ) * (n : ℝ) / (d : ℝ) ^ 2)|
            ≤ ∑ d ∈ Finset.Icc 1 (min m n),
                |(moebius d : ℝ) * (((m / d : ℕ) : ℝ) * ((n / d : ℕ) : ℝ) -
                  (m : ℝ) * (n : ℝ) / (d : ℝ) ^ 2)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ d ∈ Finset.Icc 1 (min m n), ((m : ℝ) + (n : ℝ)) * ((1 : ℝ) / (d : ℝ)) := by
              apply Finset.sum_le_sum
              intro d hd
              have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
              have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
              set a_r : ℝ := ((m / d : ℕ) : ℝ)
              set A_r : ℝ := (m : ℝ) / (d : ℝ)
              set b_r : ℝ := ((n / d : ℕ) : ℝ)
              set B_r : ℝ := (n : ℝ) / (d : ℝ)
              have ha_nn : 0 ≤ a_r := Nat.cast_nonneg _
              have hb_nn : 0 ≤ b_r := Nat.cast_nonneg _
              have ha_le : a_r ≤ A_r := by
                rw [le_div_iff₀ hd_pos]
                simp only [a_r]
                exact_mod_cast Nat.div_mul_le_self m d
              have hb_le : b_r ≤ B_r := by
                rw [le_div_iff₀ hd_pos]
                simp only [b_r]
                exact_mod_cast Nat.div_mul_le_self n d
              have ha_gap : A_r - a_r ≤ 1 := by
                have hlt_nat : m < d * (m / d + 1) := Nat.lt_mul_div_succ m hd1
                have hlt_R : (m : ℝ) < (d : ℝ) * (a_r + 1) := by
                  simp only [a_r]; exact_mod_cast hlt_nat
                have : A_r < a_r + 1 := (div_lt_iff₀ hd_pos).mpr (by linarith)
                linarith
              have hb_gap : B_r - b_r ≤ 1 := by
                have hlt_nat : n < d * (n / d + 1) := Nat.lt_mul_div_succ n hd1
                have hlt_R : (n : ℝ) < (d : ℝ) * (b_r + 1) := by
                  simp only [b_r]; exact_mod_cast hlt_nat
                have : B_r < b_r + 1 := (div_lt_iff₀ hd_pos).mpr (by linarith)
                linarith
              have hab_le : a_r * b_r ≤ A_r * B_r :=
                mul_le_mul ha_le hb_le hb_nn (le_trans ha_nn ha_le)
              have hAB_eq : (m : ℝ) * (n : ℝ) / (d : ℝ) ^ 2 = A_r * B_r := by
                simp only [A_r, B_r]; ring
              have hab_gap : |a_r * b_r - A_r * B_r| ≤ A_r + B_r := by
                rw [abs_sub_comm, abs_of_nonneg (by linarith)]
                have hdecomp : A_r * B_r - a_r * b_r = (A_r - a_r) * B_r + a_r * (B_r - b_r) := by ring
                rw [hdecomp]
                have hB_nn : 0 ≤ B_r := by positivity
                nlinarith
              rw [hAB_eq, abs_mul]
              calc |(moebius d : ℝ)| * |a_r * b_r - A_r * B_r|
                  ≤ 1 * (A_r + B_r) := by
                    gcongr
                    exact abs_moebius_le_one d
                _ = ((m : ℝ) + (n : ℝ)) * ((1 : ℝ) / (d : ℝ)) := by
                    simp only [A_r, B_r]; ring
          _ = ((m : ℝ) + (n : ℝ)) * ∑ d ∈ Finset.Icc 1 (min m n), (1 : ℝ) / (d : ℝ) := by
              rw [Finset.mul_sum]
          _ ≤ ((m : ℝ) + (n : ℝ)) * (2 * Real.sqrt ((min m n : ℕ) : ℝ)) := by
              gcongr
              exact sum_one_div_le_two_sqrt (min m n)
      calc |∑ d ∈ Finset.Icc 1 (min m n),
              (moebius d : ℝ) * (((m / d : ℕ) : ℝ) * ((n / d : ℕ) : ℝ) -
                (m : ℝ) * (n : ℝ) / (d : ℝ) ^ 2)| / ((m : ℝ) * (n : ℝ))
          ≤ (((m : ℝ) + (n : ℝ)) * (2 * Real.sqrt ((min m n : ℕ) : ℝ))) / ((m : ℝ) * (n : ℝ)) := by
            gcongr
        _ = 2 * Real.sqrt ((min m n : ℕ) : ℝ) / (n : ℝ) +
            2 * Real.sqrt ((min m n : ℕ) : ℝ) / (m : ℝ) := by
            have hm0 : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
            have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
            field_simp
        _ ≤ 2 * Real.sqrt (n : ℝ) / (n : ℝ) + 2 * Real.sqrt (m : ℝ) / (m : ℝ) := by
            gcongr
            · exact_mod_cast min_le_right m n
            · exact_mod_cast min_le_left m n
        _ = 2 / Real.sqrt (n : ℝ) + 2 / Real.sqrt (m : ℝ) := by
            rw [mul_div_assoc, Real.sqrt_div_self, mul_div_assoc, Real.sqrt_div_self,
              div_eq_mul_inv, div_eq_mul_inv]
    have := herr.add hF_min
    simpa using this
  have hpi : (6 : ℝ) / Real.pi ^ 2 ≠ 0 := by positivity
  have hquot := hdiv.div_const (6 / Real.pi ^ 2)
  rw [div_self hpi] at hquot
  refine hquot.congr' ?_
  have h1 : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, 1 ≤ p.1 :=
    tendsto_fst.eventually (eventually_ge_atTop 1)
  have h2 : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, 1 ≤ p.2 :=
    tendsto_snd.eventually (eventually_ge_atTop 1)
  filter_upwards [h1, h2] with p hp1 hp2
  have hm0 : (p.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (p.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi0 : Real.pi ^ 2 ≠ 0 := by positivity
  field_simp

private lemma part3 :
    Tendsto
      (fun p : ℕ × ℕ =>
        (OMA.S_oeis_a135646.a p.1 p.2 : ℝ) /
          ((p.2 : ℝ) * ∑ i ∈ Finset.Icc 1 p.1, (Nat.totient i : ℝ) / (i : ℝ)))
      (atTop ×ˢ atTop) (𝓝 1) := by
  have hden : Tendsto
      (fun p : ℕ × ℕ =>
        (∑ i ∈ Finset.Icc 1 p.1, (Nat.totient i : ℝ) / (i : ℝ)) /
          (6 * (p.1 : ℝ) / Real.pi ^ 2))
      (atTop ×ˢ atTop) (𝓝 1) := part2.comp tendsto_fst
  have hquot := part4.div hden one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  have h1 : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, 1 ≤ p.1 :=
    tendsto_fst.eventually (eventually_ge_atTop 1)
  have h2 : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, 1 ≤ p.2 :=
    tendsto_snd.eventually (eventually_ge_atTop 1)
  filter_upwards [h1, h2] with p hp1 hp2
  have hm0 : (p.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi0 : Real.pi ^ 2 ≠ 0 := by positivity
  have h6m : (6 * (p.1 : ℝ) / Real.pi ^ 2) ≠ 0 := by positivity
  have hmul : 6 * (p.1 : ℝ) * (p.2 : ℝ) / Real.pi ^ 2 =
      (p.2 : ℝ) * (6 * (p.1 : ℝ) / Real.pi ^ 2) := by ring
  simp only [Pi.div_apply]
  rw [hmul, ← div_div, div_div_div_cancel_right₀ h6m, div_div]

end OMA.P_oeis_a135646

theorem OMA.solution : type_of% @OMA.S_oeis_a135646.main :=
  ⟨OMA.P_oeis_a135646.part1,
   OMA.P_oeis_a135646.part2,
   OMA.P_oeis_a135646.part3,
   OMA.P_oeis_a135646.part4⟩
