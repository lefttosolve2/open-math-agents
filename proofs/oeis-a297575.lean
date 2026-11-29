import OMAStatements.S_oeis_a297575
import Mathlib

namespace OEISA297575Proof

open scoped ArithmeticFunction.sigma
open Complex Filter Topology DirichletCharacter LSeries ArithmeticFunction

private lemma ten_dvd_sum_divisors_of_exact_prime {n p : ℕ}
    (hp : p.Prime) (hp9 : p % 10 = 9) (hdvd : p ∣ n) (hndvd : ¬ p ^ 2 ∣ n) :
    10 ∣ ∑ d ∈ n.divisors, d := by
  obtain ⟨m, rfl⟩ := hdvd
  have hpm : ¬ p ∣ m := by
    intro h
    apply hndvd
    rw [sq]
    exact mul_dvd_mul_left p h
  have hcop : p.Coprime m := hp.coprime_iff_not_dvd.mpr hpm
  rw [← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
    ArithmeticFunction.sigma_one_apply p, hp.divisors,
    Finset.sum_pair hp.ne_one.symm]
  have h10 : 10 ∣ 1 + p := by omega
  exact dvd_mul_of_dvd_left h10 _

private lemma zmod_ten_eq_neg_one_iff (n : ℕ) :
    (n : ZMod 10) = (-1 : ZMod 10) ↔ n % 10 = 9 := by
  have h9 : (-1 : ZMod 10) = ((9 : ℕ) : ZMod 10) := by decide
  rw [h9, ZMod.natCast_eq_natCast_iff]
  change n % 10 = 9 % 10 ↔ n % 10 = 9
  norm_num

private lemma LSeriesSummable_char_vonMangoldt_div_log (χ : DirichletCharacter ℂ 10)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ => χ n * (vonMangoldt n : ℂ) / (Real.log n : ℂ)) s := by
  refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => ?_) hs
  by_cases hn : 2 ≤ n
  · have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [norm_div, norm_mul, norm_real, norm_real, Real.norm_of_nonneg vonMangoldt_nonneg,
      Real.norm_of_nonneg hlog.le]
    calc ‖χ n‖ * vonMangoldt n / Real.log n
      _ ≤ 1 * Real.log n / Real.log n := by
          gcongr
          · exact χ.norm_le_one n
          · exact vonMangoldt_le_log
      _ = 1 := by rw [one_mul, div_self hlog.ne']
  · have h0 : vonMangoldt n = 0 := by
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> simp
    simp [h0]

private lemma not_summable_one_div_primes_mod_ten :
    ¬ Summable (fun n : ℕ => if n.Prime ∧ n % 10 = 9 then (1 : ℝ) / n else 0) := by
  intro hsum_p
  let a : ZMod 10 := -1
  have ha_unit : IsUnit a := isUnit_one.neg
  have ha_sq : a * a = 1 := by decide
  have ha_inv : a⁻¹ = a := by
    calc a⁻¹ = a⁻¹ * 1 := (mul_one _).symm
      _ = a⁻¹ * (a * a) := by rw [ha_sq]
      _ = (a⁻¹ * a) * a := by rw [mul_assoc]
      _ = 1 * a := by rw [ZMod.inv_mul_of_unit a ha_unit]
      _ = a := one_mul _
  let g : ℕ → ℝ := fun n => vonMangoldt.residueClass a n / Real.log n
  have hg_zero : g 0 = 0 := by simp [g]
  have hg_one : g 1 = 0 := by simp [g, vonMangoldt.residueClass]
  have hg_nonneg : ∀ n, 0 ≤ g n := fun n =>
    div_nonneg (vonMangoldt.residueClass_nonneg a n) (Real.log_natCast_nonneg n)
  have hsum_prime_part : Summable (fun n : ℕ => (if n.Prime then g n else 0) / n) := by
    refine hsum_p.congr fun n => ?_
    by_cases hp : n.Prime
    · have hlog : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
      by_cases hmod : n % 10 = 9
      · have hzm : (n : ZMod 10) = a := (zmod_ten_eq_neg_one_iff n).mpr hmod
        simp [hp, hmod, g, vonMangoldt.residueClass, hzm, vonMangoldt_apply_prime hp,
          div_self hlog]
      · have hzm : (n : ZMod 10) ≠ a := fun h => hmod ((zmod_ten_eq_neg_one_iff n).mp h)
        simp [hp, hmod, g, vonMangoldt.residueClass, hzm]
    · simp [hp]
  have hsum_nonprime_part : Summable (fun n : ℕ => (if n.Prime then 0 else g n) / n) := by
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
    have hbase := (vonMangoldt.summable_residueClass_non_primes_div a).mul_left (Real.log 2)⁻¹
    refine hbase.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    · exact div_nonneg (by split_ifs; exacts [le_rfl, hg_nonneg n]) (Nat.cast_nonneg n)
    · by_cases hn : 2 ≤ n
      · by_cases hp : n.Prime
        · simp [hp]
        · simp only [hp, ↓reduceIte, g]
          have hlog_le : Real.log (2 : ℝ) ≤ Real.log (n : ℝ) :=
            Real.log_le_log zero_lt_two (by exact_mod_cast hn)
          have hinv_le : (Real.log (n : ℝ))⁻¹ ≤ (Real.log (2 : ℝ))⁻¹ :=
            inv_anti₀ hlog2 hlog_le
          rw [div_eq_mul_inv (vonMangoldt.residueClass a n), div_eq_mul_inv _ (n : ℝ),
            div_eq_mul_inv (vonMangoldt.residueClass a n) (n : ℝ)]
          calc vonMangoldt.residueClass a n * (Real.log n)⁻¹ * (n : ℝ)⁻¹
            _ ≤ vonMangoldt.residueClass a n * (Real.log 2)⁻¹ * (n : ℝ)⁻¹ := by
                gcongr
                exact vonMangoldt.residueClass_nonneg a n
            _ = (Real.log 2)⁻¹ * (vonMangoldt.residueClass a n * (n : ℝ)⁻¹) := by ring
      · have : n = 0 ∨ n = 1 := by omega
        rcases this with rfl | rfl
        · simp [hg_zero]
        · simp [hg_one, vonMangoldt.residueClass, Nat.not_prime_one, Set.indicator_apply]
  have hsum_g : Summable (fun n : ℕ => g n / n) := by
    refine (hsum_prime_part.add hsum_nonprime_part).congr fun n => ?_
    by_cases hp : n.Prime <;> simp [hp]
  set C : ℝ := ∑' n : ℕ, g n / n
  have hbound : ∀ {x : ℝ}, 1 < x →
      Summable (fun n : ℕ => g n / (n : ℝ) ^ x) ∧ ∑' n : ℕ, g n / (n : ℝ) ^ x ≤ C := by
    intro x hx
    have hle : ∀ n : ℕ, g n / (n : ℝ) ^ x ≤ g n / n := by
      intro n
      rcases n.eq_zero_or_pos with rfl | hn
      · simp [hg_zero]
      · refine div_le_div_of_nonneg_left (hg_nonneg n) (by exact_mod_cast hn) ?_
        conv_lhs => rw [← Real.rpow_one (n : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hx.le
    have hsx : Summable (fun n : ℕ => g n / (n : ℝ) ^ x) :=
      hsum_g.of_nonneg_of_le (fun n => div_nonneg (hg_nonneg n) (by positivity)) hle
    exact ⟨hsx, hsx.tsum_le_tsum hle hsum_g⟩
  let F : DirichletCharacter ℂ 10 → ℕ → ℂ :=
    fun χ n => χ n * (vonMangoldt n : ℂ) / (Real.log n : ℂ)
  let prodFactor : DirichletCharacter ℂ 10 → ℂ → ℂ :=
    fun χ s => if χ a = 1 then LFunction χ s else (LFunction χ s)⁻¹
  let P : ℂ → ℂ := fun s =>
    ((s - 1) * LFunctionTrivChar 10 s) *
      ∏ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ 10)), prodFactor χ s
  have hchi_sq : ∀ χ : DirichletCharacter ℂ 10, χ a = 1 ∨ χ a = -1 := by
    intro χ
    have hsq : χ a * χ a = 1 := by rw [← map_mul, ha_sq, map_one]
    exact mul_self_eq_one_iff.mp hsq
  have hP_eq : ∀ {x : ℝ}, 1 < x →
      P (x : ℂ) = ((x : ℂ) - 1) *
        Complex.exp (((Nat.totient 10 : ℝ) * ∑' n : ℕ, g n / (n : ℝ) ^ x : ℝ) : ℂ) := by
    intro x hx
    have hxs : 1 < (x : ℂ).re := by simpa using hx
    have hexp_char : ∀ χ : DirichletCharacter ℂ 10,
        Complex.exp (χ a * LSeries (F χ) (x : ℂ)) = prodFactor χ (x : ℂ) := by
      intro χ
      have hL : Complex.exp (LSeries (F χ) (x : ℂ)) = LFunction χ (x : ℂ) := by
        rw [LFunction_eq_LSeries χ hxs]
        exact DirichletCharacter.LSeries_eq_exp_LSeries χ hxs
      rcases hchi_sq χ with h1 | hm1
      · simp [prodFactor, h1, hL]
      · have hne : χ a ≠ 1 := by rw [hm1]; norm_num
        simp only [prodFactor, hne, ↓reduceIte]
        rw [hm1, neg_one_mul, Complex.exp_neg, hL]
    have hprod_exp :
        Complex.exp (∑ χ : DirichletCharacter ℂ 10, χ a * LSeries (F χ) (x : ℂ)) =
          LFunctionTrivChar 10 (x : ℂ) *
            ∏ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ 10)), prodFactor χ (x : ℂ) := by
      rw [Complex.exp_sum]
      simp_rw [hexp_char]
      rw [Fintype.prod_eq_mul_prod_compl (1 : DirichletCharacter ℂ 10)]
      have h1 : (1 : DirichletCharacter ℂ 10) a = 1 := MulChar.one_apply ha_unit
      simp [prodFactor, h1, LFunctionTrivChar]
    have hsum_L :
        ∑ χ : DirichletCharacter ℂ 10, χ a * LSeries (F χ) (x : ℂ) =
          (((Nat.totient 10 : ℝ) * ∑' n : ℕ, g n / (n : ℝ) ^ x : ℝ) : ℂ) := by
      have hlin : ∑ χ : DirichletCharacter ℂ 10, χ a * LSeries (F χ) (x : ℂ) =
          LSeries (fun n => ∑ χ : DirichletCharacter ℂ 10, χ a * F χ n) (x : ℂ) := by
        simp_rw [← LSeries_smul]
        rw [← LSeries_sum (fun χ _ => (LSeriesSummable_char_vonMangoldt_div_log χ hxs).smul (χ a))]
        refine LSeries_congr (fun {n} _ => ?_) (x : ℂ)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rfl
      rw [hlin]
      have hcoeff : ∀ n : ℕ, ∑ χ : DirichletCharacter ℂ 10, χ a * F χ n =
          (Nat.totient 10 : ℂ) * (g n : ℂ) := by
        intro n
        have hstep : ∑ χ : DirichletCharacter ℂ 10, χ a * F χ n =
            (∑ χ : DirichletCharacter ℂ 10, χ a⁻¹ * χ n) *
              ((vonMangoldt n : ℂ) / (Real.log n : ℂ)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun χ _ => ?_
          rw [ha_inv]
          dsimp only [F]
          ring
        rw [hstep, sum_char_inv_mul_char_eq ℂ ha_unit n]
        by_cases hna : (n : ZMod 10) = a
        · simp [hna, g, vonMangoldt.residueClass, Set.indicator_of_mem]
        · have hna' : a ≠ (n : ZMod 10) := fun h => hna h.symm
          simp [hna, hna', g, vonMangoldt.residueClass]
      have hL_eq : LSeries (fun n => ∑ χ : DirichletCharacter ℂ 10, χ a * F χ n) (x : ℂ) =
          (Nat.totient 10 : ℂ) * LSeries (fun n => (g n : ℂ)) (x : ℂ) := by
        rw [← LSeries_smul]
        exact LSeries_congr (fun {n} _ => by simp [hcoeff n]) (x : ℂ)
      rw [hL_eq]
      push_cast
      congr 1
      rw [LSeries]
      refine tsum_congr fun n => ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term_zero, hg_zero]
      · simp [LSeries.term_of_ne_zero hn, Complex.ofReal_cpow (Nat.cast_nonneg n)]
    rw [← hsum_L, hprod_exp]
    dsimp only [P]
    ring
  have hP_norm_le : ∀ {x : ℝ}, 1 < x →
      ‖P (x : ℂ)‖ ≤ (x - 1) * Real.exp ((Nat.totient 10 : ℝ) * C) := by
    intro x hx
    rw [hP_eq hx, norm_mul, Complex.norm_exp_ofReal]
    have hxsub : ‖(x : ℂ) - 1‖ = x - 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (sub_pos.mpr hx).le]
    rw [hxsub]
    gcongr
    exact (hbound hx).2
  have htend_zero : Tendsto (fun x : ℝ => ‖P (x : ℂ)‖) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    have hupper : Tendsto (fun x : ℝ => (x - 1) * Real.exp ((Nat.totient 10 : ℝ) * C))
        (𝓝[>] (1 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => (x - 1) * Real.exp ((Nat.totient 10 : ℝ) * C))
          (𝓝 (1 : ℝ)) (𝓝 ((1 - 1) * Real.exp ((Nat.totient 10 : ℝ) * C))) :=
        ((continuous_id.sub continuous_const).mul continuous_const).tendsto 1
      rw [sub_self, zero_mul] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · exact Eventually.of_forall fun x => norm_nonneg _
    · filter_upwards [self_mem_nhdsWithin] with x hx using hP_norm_le hx
  let L_res : ℂ := ∏ p ∈ (10 : ℕ).primeFactors, (1 - (p : ℂ)⁻¹)
  let L_prod : ℂ := L_res *
    ∏ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ 10)), prodFactor χ 1
  have hofReal_tend : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      intro heq
      have : x = 1 := Complex.ofReal_injective heq
      exact hx.ne' this
  have hres_tend : Tendsto (fun x : ℝ => ((x : ℂ) - 1) * LFunctionTrivChar 10 (x : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 L_res) :=
    (LFunctionTrivChar_residue_one (N := 10)).comp hofReal_tend
  have hfac_tend : Tendsto (fun x : ℝ =>
      ∏ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ 10)), prodFactor χ (x : ℂ))
      (𝓝[>] (1 : ℝ))
      (𝓝 (∏ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ 10)), prodFactor χ 1)) := by
    refine tendsto_finsetProd _ fun χ hχ => ?_
    have hχne : χ ≠ 1 := by simpa using hχ
    have hcont : ContinuousAt (LFunction χ) 1 := (differentiable_LFunction hχne).continuous.continuousAt
    have hLne : LFunction χ 1 ≠ 0 := LFunction_apply_one_ne_zero hχne
    have hcomp : Tendsto (fun x : ℝ => LFunction χ (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (LFunction χ 1)) :=
      hcont.tendsto.comp (hofReal_tend.mono_right nhdsWithin_le_nhds)
    dsimp only [prodFactor]
    split_ifs
    · exact hcomp
    · exact hcomp.inv₀ hLne
  have hP_tend : Tendsto (fun x : ℝ => ‖P (x : ℂ)‖) (𝓝[>] (1 : ℝ)) (𝓝 ‖L_prod‖) :=
    (hres_tend.mul hfac_tend).norm
  have hnorm_eq_zero : ‖L_prod‖ = 0 := tendsto_nhds_unique hP_tend htend_zero
  have hLprod_ne : L_prod ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      rw [sub_ne_zero, ne_comm]
      intro hinv
      have hp1 : (p : ℂ) = 1 := inv_eq_one.mp hinv
      have : p = 1 := by exact_mod_cast hp1
      exact hp_prime.ne_one this
    · refine Finset.prod_ne_zero_iff.mpr fun χ hχ => ?_
      have hχne : χ ≠ 1 := by simpa using hχ
      have hLne : LFunction χ 1 ≠ 0 := LFunction_apply_one_ne_zero hχne
      dsimp only [prodFactor]
      split_ifs
      · exact hLne
      · exact inv_ne_zero hLne
  exact hLprod_ne (norm_eq_zero.mp hnorm_eq_zero)

private lemma exists_finset_primes_sum_gt (B : ℝ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p % 10 = 9) ∧
      B < ∑ p ∈ P, ((p : ℝ) - 1) / (p : ℝ) ^ 2 := by
  let f : ℕ → ℝ := fun n => if n.Prime ∧ n % 10 = 9 then (1 : ℝ) / n else 0
  have hf_nonneg : ∀ n, 0 ≤ f n := fun n => by
    dsimp only [f]
    split_ifs
    · positivity
    · exact le_rfl
  have hex : ∃ S : Finset ℕ, 2 * B < ∑ n ∈ S, f n := by
    by_contra h
    push Not at h
    exact not_summable_one_div_primes_mod_ten (summable_of_sum_le hf_nonneg h)
  obtain ⟨S, hS⟩ := hex
  refine ⟨S.filter (fun n => n.Prime ∧ n % 10 = 9), fun p hp => (Finset.mem_filter.mp hp).2, ?_⟩
  have hsum_eq : ∑ n ∈ S, f n =
      ∑ p ∈ S.filter (fun n => n.Prime ∧ n % 10 = 9), (1 : ℝ) / p := by
    rw [Finset.sum_filter]
  have hterm : ∀ p ∈ S.filter (fun n => n.Prime ∧ n % 10 = 9),
      (1 / 2 : ℝ) * ((1 : ℝ) / p) ≤ ((p : ℝ) - 1) / (p : ℝ) ^ 2 := by
    intro p hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2.1
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hp0 : (0 : ℝ) < (p : ℝ) := by positivity
    rw [one_div_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc B
    _ = (1 / 2 : ℝ) * (2 * B) := by ring
    _ < (1 / 2 : ℝ) * ∑ n ∈ S, f n := by linarith
    _ = ∑ p ∈ S.filter (fun n => n.Prime ∧ n % 10 = 9), (1 / 2 : ℝ) * ((1 : ℝ) / p) := by
        rw [hsum_eq, Finset.mul_sum]
    _ ≤ ∑ p ∈ S.filter (fun n => n.Prime ∧ n % 10 = 9), ((p : ℝ) - 1) / (p : ℝ) ^ 2 :=
        Finset.sum_le_sum hterm

private abbrev avoidsExact (P : Finset ℕ) (n : ℕ) : Prop :=
  ∀ p ∈ P, ¬ (p ∣ n ∧ ¬ p ^ 2 ∣ n)

private lemma dvd_mod_iff_of_dvd {a b n : ℕ} (hab : a ∣ b) : a ∣ n % b ↔ a ∣ n := by
  have h := Nat.dvd_add_right (dvd_trans hab (dvd_mul_right b (n / b))) (c := n % b)
  rw [Nat.div_add_mod] at h
  exact h.symm

private lemma avoidsExact_mod_iff {P : Finset ℕ} {M n : ℕ} (hM : ∀ p ∈ P, p ^ 2 ∣ M) :
    avoidsExact P (n % M) ↔ avoidsExact P n := by
  refine forall₂_congr fun p hp => ?_
  have h2 : p ^ 2 ∣ M := hM p hp
  have h1 : p ∣ M := dvd_trans (dvd_pow_self p two_ne_zero) h2
  rw [dvd_mod_iff_of_dvd h1, dvd_mod_iff_of_dvd h2]

private lemma card_filter_crt {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : m.Coprime n)
    (A B : ℕ → Prop) [DecidablePred A] [DecidablePred B] :
    ((Finset.range (m * n)).filter (fun r => A (r % m) ∧ B (r % n))).card =
      ((Finset.range m).filter A).card * ((Finset.range n).filter B).card := by
  rw [← Finset.card_product]
  refine Finset.card_bij (fun r _ => (r % m, r % n)) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_product] at hr ⊢
    exact ⟨⟨Nat.mod_lt r hm, hr.2.1⟩, ⟨Nat.mod_lt r hn, hr.2.2⟩⟩
  · intro r₁ hr₁ r₂ hr₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
    have h1 : r₁ ≡ r₂ [MOD m] := congrArg Prod.fst heq
    have h2 : r₁ ≡ r₂ [MOD n] := congrArg Prod.snd heq
    have hmn : r₁ ≡ r₂ [MOD m * n] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
    change r₁ % (m * n) = r₂ % (m * n) at hmn
    rwa [Nat.mod_eq_of_lt hr₁.1, Nat.mod_eq_of_lt hr₂.1] at hmn
  · rintro ⟨a, b⟩ hab
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hab
    let cr := Nat.chineseRemainder hcop a b
    have hlt : cr.1 < m * n := Nat.chineseRemainder_lt_mul hcop a b hm.ne' hn.ne'
    have hrm : cr.1 % m = a := Eq.trans cr.2.1 (Nat.mod_eq_of_lt hab.1.1)
    have hrn : cr.1 % n = b := Eq.trans cr.2.2 (Nat.mod_eq_of_lt hab.2.1)
    refine ⟨cr.1, ?_, Prod.ext hrm hrn⟩
    simp only [Finset.mem_filter, Finset.mem_range, hrm, hrn]
    exact ⟨hlt, hab.1.2, hab.2.2⟩

private lemma card_single_prime_avoids {p : ℕ} (hp : p.Prime) :
    ((Finset.range (p ^ 2)).filter (fun r => ¬ (p ∣ r ∧ ¬ p ^ 2 ∣ r))).card =
      p ^ 2 - (p - 1) := by
  have hcomp := Finset.card_filter_add_card_filter_not
    (s := Finset.range (p ^ 2)) (p := fun r => p ∣ r ∧ ¬ p ^ 2 ∣ r)
  have hgood : ((Finset.range (p ^ 2)).filter (fun r => p ∣ r ∧ ¬ p ^ 2 ∣ r)).card = p - 1 := by
    have heq : (Finset.range (p ^ 2)).filter (fun r => p ∣ r ∧ ¬ p ^ 2 ∣ r) =
        (Finset.Ico 1 p).image (fun k => k * p) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_Ico]
      constructor
      · rintro ⟨hr_lt, ⟨k, rfl⟩, hndvd⟩
        refine ⟨k, ⟨?_, ?_⟩, mul_comm k p⟩
        · by_contra hk0
          have : k = 0 := by omega
          subst this
          exact hndvd (dvd_zero _)
        · nlinarith [hp.pos]
      · rintro ⟨k, ⟨hk1, hkp⟩, rfl⟩
        refine ⟨by nlinarith [hp.pos], dvd_mul_left p k, ?_⟩
        intro h2
        obtain ⟨t, ht⟩ := h2
        rcases eq_or_ne t 0 with rfl | ht0
        · simp only [mul_zero] at ht
          have := mul_eq_zero.mp ht
          omega
        · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
          nlinarith [hp.pos]
    rw [heq, Finset.card_image_of_injective _ (mul_left_injective₀ hp.ne_zero), Nat.card_Ico]
  rw [Finset.card_range, hgood] at hcomp
  omega

private lemma card_range_avoidsExact (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ((Finset.range (∏ p ∈ P, p ^ 2)).filter (avoidsExact P)).card =
      ∏ p ∈ P, (p ^ 2 - (p - 1)) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    simp [avoidsExact]
  | @insert p s hps ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hps, Finset.prod_insert hps]
    set m := ∏ q ∈ s, q ^ 2
    have hm_pos : 0 < m := Finset.prod_pos fun q hq => pow_pos (hs q hq).pos 2
    have hcop : (p ^ 2).Coprime m := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hne : p ≠ q := fun h => hps (h ▸ hq)
      exact ((Nat.coprime_primes hp (hs q hq)).mpr hne).pow 2 2
    have hfilter_eq : (Finset.range (p ^ 2 * m)).filter (avoidsExact (insert p s)) =
        (Finset.range (p ^ 2 * m)).filter
          (fun r => (¬ (p ∣ r % p ^ 2 ∧ ¬ p ^ 2 ∣ r % p ^ 2)) ∧ avoidsExact s (r % m)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range]
      refine and_congr_right fun _ => ?_
      have hp_mod : (¬ (p ∣ r % p ^ 2 ∧ ¬ p ^ 2 ∣ r % p ^ 2)) ↔ ¬ (p ∣ r ∧ ¬ p ^ 2 ∣ r) := by
        rw [dvd_mod_iff_of_dvd (dvd_pow_self p two_ne_zero), dvd_mod_iff_of_dvd dvd_rfl]
      have hs_mod : avoidsExact s (r % m) ↔ avoidsExact s r :=
        avoidsExact_mod_iff fun q hq => Finset.dvd_prod_of_mem _ hq
      rw [hp_mod, hs_mod]
      simp [avoidsExact]
    rw [hfilter_eq, card_filter_crt (pow_pos hp.pos 2) hm_pos hcop
        (fun r => ¬ (p ∣ r ∧ ¬ p ^ 2 ∣ r)) (avoidsExact s),
      card_single_prime_avoids hp, ih hs]

private lemma card_range_mul_avoidsExact {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (K : ℕ) :
    ((Finset.range (K * ∏ p ∈ P, p ^ 2)).filter (avoidsExact P)).card =
      K * ∏ p ∈ P, (p ^ 2 - (p - 1)) := by
  set M := ∏ p ∈ P, p ^ 2
  induction K with
  | zero => simp
  | succ k ih =>
    have hmul : (k + 1) * M = k * M + M := by ring
    have hsplit : Finset.range ((k + 1) * M) = Finset.range (k * M) ∪ Finset.Ico (k * M) ((k + 1) * M) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range (k * M)) (Finset.Ico (k * M) ((k + 1) * M)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2
      omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), ih]
    have hblock : ((Finset.Ico (k * M) ((k + 1) * M)).filter (avoidsExact P)).card =
        ((Finset.range M).filter (avoidsExact P)).card := by
      refine Finset.card_bij (fun x _ => x - k * M) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hx ⊢
        refine ⟨by omega, ?_⟩
        have hmod_eq : (x - k * M) % M = x % M := by
          have : x = (x - k * M) + k * M := by omega
          conv_rhs => rw [this]
          rw [Nat.add_mul_mod_self_right]
        have hM_dvd : ∀ p ∈ P, p ^ 2 ∣ M := fun p hp => Finset.dvd_prod_of_mem _ hp
        rw [← avoidsExact_mod_iff hM_dvd, hmod_eq, avoidsExact_mod_iff hM_dvd]
        exact hx.2
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [Finset.mem_filter, Finset.mem_Ico] at hx₁ hx₂
        omega
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_range] at hr
        refine ⟨k * M + r, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨by omega, by nlinarith⟩, ?_⟩
        have hM_dvd : ∀ p ∈ P, p ^ 2 ∣ M := fun p hp => Finset.dvd_prod_of_mem _ hp
        rw [← avoidsExact_mod_iff hM_dvd, Nat.mul_add_mod_self_right, avoidsExact_mod_iff hM_dvd]
        exact hr.2
    rw [hblock, card_range_avoidsExact P hP]
    ring

private lemma card_Ioc_avoidsExact_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (N : ℕ) :
    ((Finset.Ioc 0 N).filter (avoidsExact P)).card ≤
      (N / (∏ p ∈ P, p ^ 2) + 1) * ∏ p ∈ P, (p ^ 2 - (p - 1)) := by
  set M := ∏ p ∈ P, p ^ 2
  have hM_pos : 0 < M := Finset.prod_pos fun p hp => pow_pos (hP p hp).pos 2
  have hsub : Finset.Ioc 0 N ⊆ Finset.range ((N / M + 1) * M) := by
    intro n hn
    simp only [Finset.mem_Ioc, Finset.mem_range] at hn ⊢
    have hmod : N % M < M := Nat.mod_lt N hM_pos
    have hdiv : M * (N / M) + N % M = N := Nat.div_add_mod N M
    nlinarith
  calc ((Finset.Ioc 0 N).filter (avoidsExact P)).card
    _ ≤ ((Finset.range ((N / M + 1) * M)).filter (avoidsExact P)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ hsub)
    _ = (N / M + 1) * ∏ p ∈ P, (p ^ 2 - (p - 1)) := card_range_mul_avoidsExact hP (N / M + 1)

private lemma one_sub_density_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p % 10 = 9)
    {N : ℕ} (hN : 0 < N) :
    1 - (OMA.S_oeis_a297575.count 10 N : ℝ) / N ≤
      Real.exp (- ∑ p ∈ P, ((p : ℝ) - 1) / (p : ℝ) ^ 2) +
        ((∏ p ∈ P, p ^ 2 : ℕ) : ℝ) / N := by
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  set M := ∏ p ∈ P, p ^ 2
  set B := ∏ p ∈ P, (p ^ 2 - (p - 1))
  have hM_pos : 0 < M := Finset.prod_pos fun p hp => pow_pos (hP_prime p hp).pos 2
  have hB_le_M : B ≤ M :=
    Finset.prod_le_prod' fun p _ => Nat.sub_le _ _
  have hcomp : OMA.S_oeis_a297575.count 10 N +
      ((Finset.Ioc 0 N).filter (fun n => ¬ 10 ∣ ∑ d ∈ n.divisors, d)).card = N := by
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.Ioc 0 N) (p := fun n => 10 ∣ ∑ d ∈ n.divisors, d)
    simpa [OMA.S_oeis_a297575.count, Nat.card_Ioc] using h
  have hbad_sub : (Finset.Ioc 0 N).filter (fun n => ¬ 10 ∣ ∑ d ∈ n.divisors, d) ⊆
      (Finset.Ioc 0 N).filter (avoidsExact P) := by
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    refine ⟨hn.1, fun p hp ⟨hdvd, hndvd⟩ => ?_⟩
    exact hn.2 (ten_dvd_sum_divisors_of_exact_prime (hP p hp).1 (hP p hp).2 hdvd hndvd)
  have hbad_le : ((Finset.Ioc 0 N).filter (fun n => ¬ 10 ∣ ∑ d ∈ n.divisors, d)).card ≤
      (N / M + 1) * B :=
    (Finset.card_le_card hbad_sub).trans (card_Ioc_avoidsExact_le hP_prime N)
  have hN_pos_R : (0 : ℝ) < N := by exact_mod_cast hN
  have hM_pos_R : (0 : ℝ) < M := by exact_mod_cast hM_pos
  have h_sub_le : 1 - (OMA.S_oeis_a297575.count 10 N : ℝ) / N ≤
      ((N / M : ℕ) + 1 : ℝ) * (B : ℝ) / N := by
    have h1 : (N : ℝ) - (OMA.S_oeis_a297575.count 10 N : ℝ) ≤ ((N / M + 1) * B : ℕ) := by
      have hcast : (OMA.S_oeis_a297575.count 10 N : ℝ) +
          (((Finset.Ioc 0 N).filter (fun n => ¬ 10 ∣ ∑ d ∈ n.divisors, d)).card : ℝ) = N := by
        exact_mod_cast hcomp
      have hle_R : (((Finset.Ioc 0 N).filter (fun n => ¬ 10 ∣ ∑ d ∈ n.divisors, d)).card : ℝ) ≤
          (((N / M + 1) * B : ℕ) : ℝ) := by exact_mod_cast hbad_le
      linarith
    calc 1 - (OMA.S_oeis_a297575.count 10 N : ℝ) / N
      _ = ((N : ℝ) - (OMA.S_oeis_a297575.count 10 N : ℝ)) / N := by field_simp
      _ ≤ (((N / M + 1) * B : ℕ) : ℝ) / N := div_le_div_of_nonneg_right h1 hN_pos_R.le
      _ = ((N / M : ℕ) + 1 : ℝ) * (B : ℝ) / N := by push_cast; ring
  have hdiv_le : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / M := Nat.cast_div_le
  have h_BM : ((N / M : ℕ) + 1 : ℝ) * (B : ℝ) / N ≤ (B : ℝ) / M + (M : ℝ) / N := by
    have h1 : ((N / M : ℕ) : ℝ) * (B : ℝ) / N ≤ (B : ℝ) / M := by
      calc ((N / M : ℕ) : ℝ) * (B : ℝ) / N
        _ ≤ ((N : ℝ) / M) * (B : ℝ) / N := by gcongr
        _ = (B : ℝ) / M := by field_simp
    have h2 : (B : ℝ) / N ≤ (M : ℝ) / N := by gcongr
    calc ((N / M : ℕ) + 1 : ℝ) * (B : ℝ) / N
      _ = ((N / M : ℕ) : ℝ) * (B : ℝ) / N + (B : ℝ) / N := by ring
      _ ≤ (B : ℝ) / M + (M : ℝ) / N := add_le_add h1 h2
  have h_prod_eq : (B : ℝ) / M = ∏ p ∈ P, (1 - ((p : ℝ) - 1) / (p : ℝ) ^ 2) := by
    dsimp only [B, M]
    rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_prime := hP_prime p hp
    have hp2 : 2 ≤ p := hp_prime.two_le
    have hp1_le : p - 1 ≤ p ^ 2 := le_trans (Nat.sub_le p 1) (by nlinarith)
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_prime.pos
    rw [Nat.cast_sub hp1_le, Nat.cast_sub (by omega : 1 ≤ p)]
    push_cast
    field_simp
  have h_prod_le_exp : ∏ p ∈ P, (1 - ((p : ℝ) - 1) / (p : ℝ) ^ 2) ≤
      Real.exp (- ∑ p ∈ P, ((p : ℝ) - 1) / (p : ℝ) ^ 2) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod (fun p hp => ?_) (fun p _ => ?_)
    · have hp_prime := hP_prime p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
      have hp_pos : (0 : ℝ) < p := by positivity
      rw [sub_nonneg, div_le_one (by positivity)]
      nlinarith
    · have h := Real.add_one_le_exp (- (((p : ℝ) - 1) / (p : ℝ) ^ 2))
      linarith
  linarith

end OEISA297575Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a297575.main := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨P, hP, hsum⟩ := OEISA297575Proof.exists_finset_primes_sum_gt (Real.log (2 / ε))
  set M : ℕ := ∏ p ∈ P, p ^ 2
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (2 * (M : ℝ) / ε) 0)
  refine ⟨N₀, fun N hN => ?_⟩
  have hN_pos_R : (0 : ℝ) < (N : ℝ) := by
    have : (0 : ℝ) < (N₀ : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN₀
    exact lt_of_lt_of_le this (by exact_mod_cast hN)
  have hN_pos : 0 < N := by exact_mod_cast hN_pos_R
  have hcount_le : OMA.S_oeis_a297575.count 10 N ≤ N := by
    calc OMA.S_oeis_a297575.count 10 N
      _ ≤ (Finset.Ioc 0 N).card := Finset.card_filter_le _ _
      _ = N := by simp
  have hdens_le : (OMA.S_oeis_a297575.count 10 N : ℝ) / N ≤ 1 := by
    rw [div_le_one hN_pos_R]
    exact_mod_cast hcount_le
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hdens_le), neg_sub]
  have hbound := OEISA297575Proof.one_sub_density_le hP hN_pos
  have hexp_lt : Real.exp (- ∑ p ∈ P, ((p : ℝ) - 1) / (p : ℝ) ^ 2) < ε / 2 := by
    calc Real.exp (- ∑ p ∈ P, ((p : ℝ) - 1) / (p : ℝ) ^ 2)
      _ < Real.exp (- Real.log (2 / ε)) := Real.exp_lt_exp.mpr (neg_lt_neg hsum)
      _ = (Real.exp (Real.log (2 / ε)))⁻¹ := Real.exp_neg _
      _ = (2 / ε)⁻¹ := by rw [Real.exp_log (by positivity)]
      _ = ε / 2 := by field_simp
  have hM_lt : (M : ℝ) / (N : ℝ) < ε / 2 := by
    have h1 : 2 * (M : ℝ) / ε < (N : ℝ) :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hN₀) (by exact_mod_cast hN)
    rw [div_lt_iff₀ hN_pos_R]
    have h2 : 2 * (M : ℝ) < (N : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    linarith
  linarith
