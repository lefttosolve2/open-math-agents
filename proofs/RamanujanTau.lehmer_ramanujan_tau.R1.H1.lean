import OMAReductions.R_RamanujanTau_lehmer_ramanujan_tau_R1
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

-- Step RamanujanTau.lehmer_ramanujan_tau.R1.H1: Multiplicativity of Ramanujan tau (Mordell 1917).
-- Original Lean 4 proof by @R0kett (Antigravity Neon 5-Agent Team) via prime Hecke operators T_p on S_12(SL_2(Z)).

/-!
Mordell's 1917 proof of multiplicativity and the Hecke recurrence for Ramanujan's tau function,
via the prime Hecke operators T_p on weight-12 level-1 cusp forms and dim S_12(SL_2(Z)) = 1.
-/

namespace OMARamanujanTauR1H1

open Complex Filter Function MatrixGroups ModularForm ModularFormClass
  SlashInvariantForm SlashInvariantFormClass Periodic PowerSeries.WithPiTopology
open UpperHalfPlane hiding I
open scoped Real Topology Manifold

private lemma pow_one_sub_X_tail_coeff (n k : ℕ) (hk : n < k) :
    ∀ j ≤ n, PowerSeries.coeff j (((1 : PowerSeries ℤ) - PowerSeries.X ^ k) ^ 24) =
      if j = 0 then 1 else 0 := by
  have h1 : ∀ m : ℕ, ∀ j ≤ n,
      PowerSeries.coeff j (((1 : PowerSeries ℤ) - PowerSeries.X ^ k) ^ m) =
        if j = 0 then 1 else 0 := by
    intro m
    induction m with
    | zero =>
      intro j _
      simp [PowerSeries.coeff_one]
    | succ m ih =>
      intro j hj
      rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hterm : ∀ i ∈ Finset.range (j + 1),
          PowerSeries.coeff i (((1 : PowerSeries ℤ) - PowerSeries.X ^ k) ^ m) *
          PowerSeries.coeff (j - i) ((1 : PowerSeries ℤ) - PowerSeries.X ^ k) =
            if i = 0 ∧ j = 0 then 1 else 0 := by
        intro i hi
        have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [ih i (le_trans hi' hj)]
        have hsub : PowerSeries.coeff (j - i) ((1 : PowerSeries ℤ) - PowerSeries.X ^ k) =
            if j - i = 0 then 1 else 0 := by
          rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
          have hne : j - i ≠ k := by omega
          simp [hne]
        rw [hsub]
        split_ifs <;> omega
      rw [Finset.sum_congr rfl hterm]
      by_cases hj0 : j = 0
      · subst hj0; simp
      · simp [hj0]
  exact h1 24

private lemma mul_pow_one_sub_X_coeff (f : PowerSeries ℤ) (n k : ℕ) (hk : n < k) :
    ∀ j ≤ n, PowerSeries.coeff j (f * ((1 : PowerSeries ℤ) - PowerSeries.X ^ k) ^ 24) =
      PowerSeries.coeff j f := by
  intro j hj
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hterm : ∀ i ∈ Finset.range (j + 1),
      PowerSeries.coeff i f *
        PowerSeries.coeff (j - i) (((1 : PowerSeries ℤ) - PowerSeries.X ^ k) ^ 24) =
      if i = j then PowerSeries.coeff j f else 0 := by
    intro i hi
    have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [pow_one_sub_X_tail_coeff n k hk (j - i) (by omega)]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : j - i ≠ 0 := by omega
      simp [hij, hne]
  rw [Finset.sum_congr rfl hterm]
  simp

private lemma formal_prod_trunc (n N : ℕ) (hN : n ≤ N) :
    PowerSeries.coeff n (∏' (m : ℕ+), ((1 : PowerSeries ℤ) - PowerSeries.X ^ (m : ℕ)) ^ 24) =
      PowerSeries.coeff n (∏ i ∈ Finset.range N, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (i + 1)) ^ 24) := by
  have hprod := RamanujanTau.multipliable.hasProd
  have hcont : Continuous (PowerSeries.coeff n : PowerSeries ℤ → ℤ) :=
    PowerSeries.WithPiTopology.continuous_coeff ℤ n
  have htend : Tendsto (fun s : Finset ℕ+ =>
      PowerSeries.coeff n (∏ m ∈ s, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (m : ℕ)) ^ 24))
      atTop (𝓝 (PowerSeries.coeff n (∏' (m : ℕ+), ((1 : PowerSeries ℤ) - PowerSeries.X ^ (m : ℕ)) ^ 24))) :=
    (hcont.tendsto _).comp hprod
  let toPNat : ℕ → ℕ+ := fun i => ⟨i + 1, Nat.succ_pos i⟩
  let base : Finset ℕ+ := (Finset.range N).image toPNat
  have hbase_eq :
      ∏ m ∈ base, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (m : ℕ)) ^ 24 =
      ∏ i ∈ Finset.range N, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (i + 1)) ^ 24 := by
    dsimp only [base]
    rw [Finset.prod_image]
    · rfl
    · intro a _ b _ hab
      have hval : a + 1 = b + 1 := congrArg PNat.val hab
      omega
  have hev : ∀ᶠ s : Finset ℕ+ in atTop,
      PowerSeries.coeff n (∏ m ∈ s, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (m : ℕ)) ^ 24) =
      PowerSeries.coeff n (∏ i ∈ Finset.range N, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (i + 1)) ^ 24) := by
    filter_upwards [Filter.eventually_ge_atTop base] with s hs
    have hsplit : s = base ∪ (s \ base) := (Finset.union_sdiff_of_subset hs).symm
    rw [hsplit, Finset.prod_union Finset.disjoint_sdiff, hbase_eq]
    have hgt : ∀ m ∈ s \ base, n < (m : ℕ) := by
      intro m hm
      have hnot : m ∉ base := (Finset.mem_sdiff.mp hm).2
      by_contra hle
      push Not at hle
      apply hnot
      have hm_pos : 0 < (m : ℕ) := m.pos
      refine Finset.mem_image.mpr ⟨(m : ℕ) - 1, Finset.mem_range.mpr (by omega), ?_⟩
      apply Subtype.ext
      change (m : ℕ) - 1 + 1 = (m : ℕ)
      omega
    generalize s \ base = t at hgt ⊢
    induction t using Finset.induction_on with
    | empty => simp
    | @insert m t hmt ih =>
      rw [Finset.prod_insert hmt, ← mul_assoc, mul_right_comm]
      rw [mul_pow_one_sub_X_coeff _ n (m : ℕ) (hgt m (Finset.mem_insert_self _ _)) n le_rfl]
      exact ih (fun x hx => hgt x (Finset.mem_insert_of_mem hx))
  exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))

private lemma tau_eq_trunc_poly (n N : ℕ) (hN : n ≤ N) :
    RamanujanTau.τ n =
      PowerSeries.coeff n (PowerSeries.X * ∏ i ∈ Finset.range N, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (i + 1)) ^ 24) := by
  cases n with
  | zero =>
    simp [RamanujanTau.τ_zero]
  | succ k =>
    unfold RamanujanTau.τ RamanujanTau.Δ
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
    exact formal_prod_trunc k N (by omega)

private lemma poly_eval_eq_sum_coeff (p : Polynomial ℤ) (q : ℂ) :
    (p.map (Int.castRingHom ℂ)).eval q =
      ∑ m ∈ Finset.range (p.natDegree + 1), (p.coeff m : ℂ) * q ^ m := by
  rw [Polynomial.eval_eq_sum_range' (n := p.natDegree + 1)]
  · apply Finset.sum_congr rfl
    intro m _
    simp
  · calc (p.map (Int.castRingHom ℂ)).natDegree ≤ p.natDegree := Polynomial.natDegree_map_le
      _ < p.natDegree + 1 := Nat.lt_succ_self _

private lemma norm_prod_one_sub_sub_one_le (N M : ℕ) {q : ℂ} (hq : ‖q‖ ≤ 1 / 2) :
    ‖(∏ i ∈ Finset.range M, (1 - q ^ (i + N + 1))) - 1‖ ≤ 4 * ‖q‖ ^ (N + 1) := by
  have h1 : ∀ m : ℕ,
      ‖(∏ i ∈ Finset.range m, (1 - q ^ (i + N + 1))) - 1‖ ≤
        (∏ i ∈ Finset.range m, (1 + ‖q‖ ^ (i + N + 1))) - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      set A := ∏ i ∈ Finset.range m, (1 - q ^ (i + N + 1))
      set B := ∏ i ∈ Finset.range m, (1 + ‖q‖ ^ (i + N + 1))
      set u := q ^ (m + N + 1)
      have hA_le : ‖A‖ ≤ B := by
        have htri : ‖A‖ ≤ ‖A - 1‖ + ‖(1 : ℂ)‖ := by
          have : A = (A - 1) + 1 := by ring
          conv_lhs => rw [this]
          exact norm_add_le _ _
        simp only [norm_one] at htri
        linarith
      have hstep : A * (1 - u) - 1 = (A - 1) - A * u := by ring
      rw [hstep]
      calc ‖(A - 1) - A * u‖ ≤ ‖A - 1‖ + ‖A * u‖ := norm_sub_le _ _
        _ = ‖A - 1‖ + ‖A‖ * ‖u‖ := by rw [norm_mul]
        _ ≤ (B - 1) + B * ‖u‖ := add_le_add ih (mul_le_mul_of_nonneg_right hA_le (norm_nonneg u))
        _ = B * (1 + ‖q‖ ^ (m + N + 1)) - 1 := by rw [norm_pow]; ring
  have h2 : (∏ i ∈ Finset.range M, (1 + ‖q‖ ^ (i + N + 1))) ≤
      Real.exp (∑ i ∈ Finset.range M, ‖q‖ ^ (i + N + 1)) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod (fun i _ => by positivity) (fun i _ => ?_)
    linarith [Real.add_one_le_exp (‖q‖ ^ (i + N + 1))]
  have hsum : ∑ i ∈ Finset.range M, ‖q‖ ^ (i + N + 1) ≤ 2 * ‖q‖ ^ (N + 1) := by
    have hrew : ∑ i ∈ Finset.range M, ‖q‖ ^ (i + N + 1) =
        ‖q‖ ^ (N + 1) * ∑ i ∈ Finset.range M, ‖q‖ ^ i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← pow_add, add_comm (N + 1) i, add_assoc]
    rw [hrew]
    have hgeom : ∑ i ∈ Finset.range M, ‖q‖ ^ i ≤ 2 := by
      have hle : ∑ i ∈ Finset.range M, ‖q‖ ^ i ≤ ∑ i ∈ Finset.range M, ((1 / 2 : ℝ)) ^ i :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg q) hq i
      have hval : ∑ i ∈ Finset.range M, ((1 / 2 : ℝ)) ^ i = 2 - 2 * ((1 / 2 : ℝ)) ^ M := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        ring
      have hpos : 0 ≤ 2 * ((1 / 2 : ℝ)) ^ M := by positivity
      linarith
    nlinarith [pow_nonneg (norm_nonneg q) (N + 1)]
  have hx_le : ∑ i ∈ Finset.range M, ‖q‖ ^ (i + N + 1) ≤ 1 := by
    have hqN : ‖q‖ ^ (N + 1) ≤ (1 / 2 : ℝ) := by
      calc ‖q‖ ^ (N + 1) ≤ (1 / 2 : ℝ) ^ (N + 1) := pow_le_pow_left₀ (norm_nonneg q) hq _
        _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos N)
        _ = 1 / 2 := pow_one _
    linarith
  have hx_nn : 0 ≤ ∑ i ∈ Finset.range M, ‖q‖ ^ (i + N + 1) :=
    Finset.sum_nonneg fun i _ => pow_nonneg (norm_nonneg q) _
  have hexp : Real.exp (∑ i ∈ Finset.range M, ‖q‖ ^ (i + N + 1)) - 1 ≤
      2 * ∑ i ∈ Finset.range M, ‖q‖ ^ (i + N + 1) := by
    have hb := Real.exp_bound (x := ∑ i ∈ Finset.range M, ‖q‖ ^ (i + N + 1)) (n := 2)
      (by rw [abs_of_nonneg hx_nn]; exact hx_le) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add, abs_of_nonneg hx_nn] at hb
    have habs := (abs_le.mp hb).2
    nlinarith
  calc ‖(∏ i ∈ Finset.range M, (1 - q ^ (i + N + 1))) - 1‖
      ≤ (∏ i ∈ Finset.range M, (1 + ‖q‖ ^ (i + N + 1))) - 1 := h1 M
    _ ≤ Real.exp (∑ i ∈ Finset.range M, ‖q‖ ^ (i + N + 1)) - 1 := sub_le_sub_right h2 1
    _ ≤ 2 * ∑ i ∈ Finset.range M, ‖q‖ ^ (i + N + 1) := hexp
    _ ≤ 4 * ‖q‖ ^ (N + 1) := by linarith

private lemma tprod_tail_sub_one_le (N : ℕ) {q : ℂ} (hq : ‖q‖ ≤ 1 / 2) :
    ‖(∏' i : ℕ, (1 - q ^ (i + N + 1)) ^ 24) - 1‖ ≤ 24 * 3 ^ 23 * (4 * ‖q‖ ^ (N + 1)) := by
  have hsumm : Summable fun i : ℕ => ‖-q ^ (i + N + 1)‖ := by
    have hq1 : ‖q‖ < 1 := by linarith
    have hgeom : Summable fun i : ℕ => ‖q‖ ^ i := summable_geometric_of_lt_one (norm_nonneg q) hq1
    have hmul := hgeom.mul_left (‖q‖ ^ (N + 1))
    refine hmul.congr fun i => ?_
    rw [norm_neg, norm_pow, ← pow_add, add_comm (N + 1) i, add_assoc]
  have hmult : Multipliable fun i : ℕ => (1 - q ^ (i + N + 1)) := by
    have h := multipliable_one_add_of_summable_prod (summable_finsetProd_of_summable_norm hsumm)
    simpa [sub_eq_add_neg] using h
  have htend : Tendsto (fun M : ℕ => (∏ i ∈ Finset.range M, (1 - q ^ (i + N + 1))) - 1)
      atTop (𝓝 ((∏' i : ℕ, (1 - q ^ (i + N + 1))) - 1)) :=
    (hmult.hasProd.tendsto_prod_nat).sub_const 1
  have hS_bound : ‖(∏' i : ℕ, (1 - q ^ (i + N + 1))) - 1‖ ≤ 4 * ‖q‖ ^ (N + 1) :=
    le_of_tendsto (continuous_norm.continuousAt.tendsto.comp htend)
      (Eventually.of_forall fun M => norm_prod_one_sub_sub_one_le N M hq)
  set S := ∏' i : ℕ, (1 - q ^ (i + N + 1))
  have hpow_eq : (∏' i : ℕ, (1 - q ^ (i + N + 1)) ^ 24) = S ^ 24 := hmult.tprod_pow 24
  rw [hpow_eq]
  have hS_le : ‖S‖ ≤ 3 := by
    have hqN : ‖q‖ ^ (N + 1) ≤ 1 / 2 := by
      calc ‖q‖ ^ (N + 1) ≤ (1 / 2 : ℝ) ^ (N + 1) := pow_le_pow_left₀ (norm_nonneg q) hq _
        _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos N)
        _ = 1 / 2 := pow_one _
    have := norm_sub_norm_le S 1
    simp only [norm_one] at this
    linarith
  have hfac : S ^ 24 - 1 = (S - 1) * ∑ j ∈ Finset.range 24, S ^ j := by
    rw [mul_comm, geom_sum_mul]
  rw [hfac, norm_mul]
  have hsum_le : ‖∑ j ∈ Finset.range 24, S ^ j‖ ≤ 24 * 3 ^ 23 := by
    calc ‖∑ j ∈ Finset.range 24, S ^ j‖
        ≤ ∑ j ∈ Finset.range 24, ‖S ^ j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range 24, (3 : ℝ) ^ 23 := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [norm_pow]
        have hj' : j ≤ 23 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        calc ‖S‖ ^ j ≤ 3 ^ j := pow_le_pow_left₀ (norm_nonneg S) hS_le j
          _ ≤ 3 ^ 23 := pow_le_pow_right₀ (by norm_num) hj'
      _ = 24 * 3 ^ 23 := by simp
  calc ‖S - 1‖ * ‖∑ j ∈ Finset.range 24, S ^ j‖
      ≤ (4 * ‖q‖ ^ (N + 1)) * (24 * 3 ^ 23) :=
        mul_le_mul hS_bound hsum_le (norm_nonneg _) (by positivity)
    _ = 24 * 3 ^ 23 * (4 * ‖q‖ ^ (N + 1)) := by ring

private lemma tau_eq_discriminant_qExpansion_coeff (n : ℕ) :
    (RamanujanTau.τ n : ℂ) = (qExpansion 1 ModularForm.discriminant).coeff n := by
  let N := n + 1
  let P : Polynomial ℤ := Polynomial.X * ∏ i ∈ Finset.range N, (1 - Polynomial.X ^ (i + 1)) ^ 24
  let c : ℕ → ℂ := fun m => (qExpansion 1 ModularForm.discriminant).coeff m
  let a : ℕ → ℂ := fun m => (P.coeff m : ℂ)
  have hP_ps : (P : PowerSeries ℤ) =
      PowerSeries.X * ∏ i ∈ Finset.range N, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (i + 1)) ^ 24 := by
    dsimp only [P]
    rw [Polynomial.coe_mul, Polynomial.coe_X]
    congr 1
    change (Polynomial.coeToPowerSeries.ringHom (R := ℤ))
      (∏ i ∈ Finset.range N, (1 - Polynomial.X ^ (i + 1)) ^ 24) = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [Polynomial.coeToPowerSeries.ringHom]
  have htau : ∀ k ≤ n, (RamanujanTau.τ k : ℂ) = a k := by
    intro k hk
    dsimp [a]
    rw [tau_eq_trunc_poly k N (by omega), ← hP_ps, Polynomial.coeff_coe]
  have hP_eval : ∀ q : ℂ, (P.map (Int.castRingHom ℂ)).eval q =
      q * ∏ i ∈ Finset.range N, (1 - q ^ (i + 1)) ^ 24 := by
    intro q
    dsimp only [P]
    rw [Polynomial.map_mul, Polynomial.map_X, Polynomial.map_prod, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => by simp
  have hcusp_hasSum : ∀ q : ℂ, ‖q‖ < 1 →
      HasSum (fun m : ℕ => c m * q ^ m) (cuspFunction 1 ModularForm.discriminant q) := by
    intro q hq
    simpa [c, smul_eq_mul] using
      UpperHalfPlane.hasSum_qExpansion_of_norm_lt (f := ModularForm.discriminant) one_pos
        (SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant one_mem_strictPeriods_SL)
        CuspForm.discriminant.holo'
        (ModularFormClass.bdd_at_infty CuspForm.discriminant) hq
  have hP_hasSum : ∀ q : ℂ,
      HasSum (fun m : ℕ => a m * q ^ m) ((P.map (Int.castRingHom ℂ)).eval q) := by
    intro q
    rw [poly_eval_eq_sum_coeff P q]
    refine hasSum_sum_of_ne_finset_zero (s := Finset.range (P.natDegree + 1)) ?_
    intro m hm
    have hgt : P.natDegree < m := by
      simp only [Finset.mem_range, not_lt] at hm
      omega
    simp [a, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  have hdiff_hasSum : ∀ q : ℂ, ‖q‖ < 1 →
      HasSum (fun m : ℕ => (c m - a m) * q ^ m)
        (cuspFunction 1 ModularForm.discriminant q - (P.map (Int.castRingHom ℂ)).eval q) := by
    intro q hq
    simpa [sub_mul] using (hcusp_hasSum q hq).sub (hP_hasSum q)
  have hdiff_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℂ, ‖q‖ ≤ 1 / 2 →
      ‖cuspFunction 1 ModularForm.discriminant q - (P.map (Int.castRingHom ℂ)).eval q‖ ≤
        C * ‖q‖ ^ (N + 1) := by
    let M : ℝ := (1 / 2) * (2 ^ 24) ^ N
    refine ⟨M * (24 * 3 ^ 23 * 4), by positivity, fun q hq => ?_⟩
    have hq1 : q ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    rw [ModularForm.discriminant_cuspFunction_eqOn hq1, hP_eval q]
    dsimp only
    have hsumm_tail : Summable fun i : ℕ => ‖-q ^ (i + N + 1)‖ := by
      have hgeom : Summable fun i : ℕ => ‖q‖ ^ i :=
        summable_geometric_of_lt_one (norm_nonneg q) (by linarith)
      refine (hgeom.mul_left (‖q‖ ^ (N + 1))).congr fun i => ?_
      rw [norm_neg, norm_pow, ← pow_add]
      congr 1
      dsimp only [N]
      omega
    have hmult_tail : Multipliable fun i : ℕ => (1 - q ^ (i + N + 1)) ^ 24 := by
      have h := multipliable_one_add_of_summable_prod (summable_finsetProd_of_summable_norm hsumm_tail)
      exact (by simpa [sub_eq_add_neg] using h : Multipliable fun i : ℕ => 1 - q ^ (i + N + 1)).pow 24
    have hsplit : (∏' i : ℕ, (1 - q ^ (i + 1)) ^ 24) =
        (∏ i ∈ Finset.range N, (1 - q ^ (i + 1)) ^ 24) *
          (∏' i : ℕ, (1 - q ^ (i + N + 1)) ^ 24) := by
      have hp_tail : HasProd (fun i : ℕ => (1 - q ^ (i + N + 1)) ^ 24)
          (∏' i : ℕ, (1 - q ^ (i + N + 1)) ^ 24) := hmult_tail.hasProd
      have hp_all := HasProd.prod_range_mul (f := fun i : ℕ => (1 - q ^ (i + 1)) ^ 24) (k := N) hp_tail
      exact hp_all.tprod_eq
    rw [hsplit]
    have hrew : q * ((∏ i ∈ Finset.range N, (1 - q ^ (i + 1)) ^ 24) *
        (∏' i : ℕ, (1 - q ^ (i + N + 1)) ^ 24)) -
        q * ∏ i ∈ Finset.range N, (1 - q ^ (i + 1)) ^ 24 =
        (q * ∏ i ∈ Finset.range N, (1 - q ^ (i + 1)) ^ 24) *
          ((∏' i : ℕ, (1 - q ^ (i + N + 1)) ^ 24) - 1) := by ring
    rw [hrew, norm_mul]
    have hP_le : ‖q * ∏ i ∈ Finset.range N, (1 - q ^ (i + 1)) ^ 24‖ ≤ M := by
      rw [norm_mul, norm_prod]
      have hprod_le : ∏ i ∈ Finset.range N, ‖(1 - q ^ (i + 1)) ^ 24‖ ≤ (2 ^ 24 : ℝ) ^ N := by
        calc ∏ i ∈ Finset.range N, ‖(1 - q ^ (i + 1)) ^ 24‖
            ≤ ∏ _i ∈ Finset.range N, (2 ^ 24 : ℝ) := by
              refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
              rw [norm_pow]
              have hle2 : ‖1 - q ^ (i + 1)‖ ≤ 2 := by
                have hqpow : ‖q ^ (i + 1)‖ ≤ 1 := by
                  rw [norm_pow]
                  exact pow_le_one₀ (norm_nonneg q) (by linarith)
                calc ‖1 - q ^ (i + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (i + 1)‖ := norm_sub_le _ _
                  _ ≤ 1 + 1 := by simpa using hqpow
                  _ = 2 := by norm_num
              exact pow_le_pow_left₀ (norm_nonneg _) hle2 24
          _ = (2 ^ 24 : ℝ) ^ N := by simp
      exact mul_le_mul hq hprod_le (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    have hR := tprod_tail_sub_one_le N hq
    have hM_nn : 0 ≤ M := by positivity
    calc ‖q * ∏ i ∈ Finset.range N, (1 - q ^ (i + 1)) ^ 24‖ *
          ‖(∏' i : ℕ, (1 - q ^ (i + N + 1)) ^ 24) - 1‖
        ≤ M * (24 * 3 ^ 23 * (4 * ‖q‖ ^ (N + 1))) :=
          mul_le_mul hP_le hR (norm_nonneg _) hM_nn
      _ = M * (24 * 3 ^ 23 * 4) * ‖q‖ ^ (N + 1) := by ring
  obtain ⟨C, hC_nn, hC⟩ := hdiff_bound
  have hcoeff_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ, ‖c m - a m‖ ≤ B * 2 ^ m := by
    have h0 := (hdiff_hasSum (1 / 2 : ℂ) (by norm_num)).summable.tendsto_cofinite_zero
    have hev : ∀ᶠ m : ℕ in atTop, ‖(c m - a m) * ((1 / 2 : ℂ)) ^ m‖ < 1 := by
      have h0' : Tendsto (fun m : ℕ => (c m - a m) * ((1 / 2 : ℂ)) ^ m) atTop (𝓝 0) := by
        simpa [Nat.cofinite_eq_atTop] using h0
      exact (continuous_norm.continuousAt.tendsto.comp h0').eventually (gt_mem_nhds (by norm_num))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨M0, hM0⟩ := hev
    let B : ℝ := 1 + ∑ m ∈ Finset.range M0, ‖(c m - a m) * ((1 / 2 : ℂ)) ^ m‖
    refine ⟨B, by positivity, fun m => ?_⟩
    have hterm : ‖(c m - a m) * ((1 / 2 : ℂ)) ^ m‖ ≤ B := by
      by_cases hm : m < M0
      · have hle := Finset.single_le_sum (f := fun i => ‖(c i - a i) * ((1 / 2 : ℂ)) ^ i‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr hm)
        dsimp [B]; linarith
      · have := hM0 m (by omega)
        have hsum_nn : 0 ≤ ∑ i ∈ Finset.range M0, ‖(c i - a i) * ((1 / 2 : ℂ)) ^ i‖ :=
          Finset.sum_nonneg fun _ _ => norm_nonneg _
        dsimp [B]; linarith
    rw [norm_mul, norm_pow] at hterm
    have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    rw [hhalf] at hterm
    have h2pos : (0 : ℝ) < 2 ^ m := by positivity
    have hinv : ((1 / 2 : ℝ)) ^ m * 2 ^ m = 1 := by
      rw [← mul_pow]; norm_num
    calc ‖c m - a m‖ = ‖c m - a m‖ * ((1 / 2 : ℝ)) ^ m * 2 ^ m := by rw [mul_assoc, hinv, mul_one]
      _ ≤ B * 2 ^ m := mul_le_mul_of_nonneg_right hterm h2pos.le
  obtain ⟨B, hB_nn, hB⟩ := hcoeff_bdd
  have heq : ∀ k ≤ n, c k = a k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hkn
      by_contra hne
      have hpos_d : 0 < ‖c k - a k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      let K : ℝ := C + 2 * B * 2 ^ (k + 1) + 1
      have hK_pos : 0 < K := by positivity
      let r : ℝ := min (1 / 4) (‖c k - a k‖ / (2 * K))
      have hr_pos : 0 < r := lt_min (by norm_num) (div_pos hpos_d (by positivity))
      have hr_le : r ≤ 1 / 4 := min_le_left _ _
      have hr_lt1 : ‖(r : ℂ)‖ < 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; linarith
      have hr_le_half : ‖(r : ℂ)‖ ≤ 1 / 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; linarith
      have hs := hdiff_hasSum (r : ℂ) hr_lt1
      have hsplit := hs.summable.sum_add_tsum_nat_add (k + 1)
      rw [hs.tsum_eq] at hsplit
      have hhead : ∑ i ∈ Finset.range (k + 1), (c i - a i) * (r : ℂ) ^ i = (c k - a k) * (r : ℂ) ^ k := by
        rw [Finset.sum_range_succ]
        have hzero : ∑ i ∈ Finset.range k, (c i - a i) * (r : ℂ) ^ i = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hik : i < k := Finset.mem_range.mp hi
          rw [ih i hik (by omega), sub_self, zero_mul]
        rw [hzero, zero_add]
      rw [hhead] at hsplit
      have htail_le : ‖∑' m : ℕ, (c (m + (k + 1)) - a (m + (k + 1))) * (r : ℂ) ^ (m + (k + 1))‖ ≤
          2 * B * 2 ^ (k + 1) * r ^ (k + 1) := by
        have hgeom : Summable fun m : ℕ => (B * 2 ^ (k + 1) * r ^ (k + 1)) * ((1 / 2 : ℝ)) ^ m :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
        have hdom : ∀ m : ℕ, ‖(c (m + (k + 1)) - a (m + (k + 1))) * (r : ℂ) ^ (m + (k + 1))‖ ≤
            (B * 2 ^ (k + 1) * r ^ (k + 1)) * ((1 / 2 : ℝ)) ^ m := by
          intro m
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
          have h2r : 2 * r ≤ 1 / 2 := by linarith
          calc ‖c (m + (k + 1)) - a (m + (k + 1))‖ * r ^ (m + (k + 1))
              ≤ (B * 2 ^ (m + (k + 1))) * r ^ (m + (k + 1)) :=
                mul_le_mul_of_nonneg_right (hB _) (pow_nonneg hr_pos.le _)
            _ = (B * 2 ^ (k + 1) * r ^ (k + 1)) * (2 * r) ^ m := by
                rw [pow_add, pow_add, mul_pow]; ring
            _ ≤ (B * 2 ^ (k + 1) * r ^ (k + 1)) * ((1 / 2 : ℝ)) ^ m :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2r m) (by positivity)
        have h1 := norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdom hgeom)
        have h2 := Summable.tsum_le_tsum hdom (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdom hgeom) hgeom
        have h3 : (∑' m : ℕ, (B * 2 ^ (k + 1) * r ^ (k + 1)) * ((1 / 2 : ℝ)) ^ m) =
            2 * B * 2 ^ (k + 1) * r ^ (k + 1) := by
          rw [tsum_mul_left, tsum_geometric_two]
          ring
        linarith
      have hmain := hC (r : ℂ) hr_le_half
      rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le] at hmain
      have hterm_eq : (c k - a k) * (r : ℂ) ^ k =
          (cuspFunction 1 ModularForm.discriminant (r : ℂ) - (P.map (Int.castRingHom ℂ)).eval (r : ℂ)) -
            ∑' m : ℕ, (c (m + (k + 1)) - a (m + (k + 1))) * (r : ℂ) ^ (m + (k + 1)) := by
        rw [← hsplit]; ring
      have hnorm_lhs : ‖(c k - a k) * (r : ℂ) ^ k‖ = ‖c k - a k‖ * r ^ k := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      have hnorm_rhs : ‖c k - a k‖ * r ^ k ≤ C * r ^ (N + 1) + 2 * B * 2 ^ (k + 1) * r ^ (k + 1) := by
        rw [← hnorm_lhs, hterm_eq]
        calc ‖_ - _‖ ≤ ‖cuspFunction 1 ModularForm.discriminant (r : ℂ) -
                (P.map (Int.castRingHom ℂ)).eval (r : ℂ)‖ +
              ‖∑' m : ℕ, (c (m + (k + 1)) - a (m + (k + 1))) * (r : ℂ) ^ (m + (k + 1))‖ :=
            norm_sub_le _ _
          _ ≤ C * r ^ (N + 1) + 2 * B * 2 ^ (k + 1) * r ^ (k + 1) := add_le_add hmain htail_le
      have hrN : r ^ (N + 1) ≤ r ^ (k + 1) :=
        pow_le_pow_of_le_one hr_pos.le (by linarith) (by omega)
      have hbound2 : ‖c k - a k‖ * r ^ k ≤ (K * r) * r ^ k := by
        have h1 : C * r ^ (N + 1) ≤ C * r ^ (k + 1) := mul_le_mul_of_nonneg_left hrN hC_nn
        have h2 : C * r ^ (k + 1) + 2 * B * 2 ^ (k + 1) * r ^ (k + 1) =
            (C + 2 * B * 2 ^ (k + 1)) * r * r ^ k := by rw [pow_succ]; ring
        have h3 : (C + 2 * B * 2 ^ (k + 1)) * r * r ^ k ≤ (K * r) * r ^ k := by
          dsimp [K]
          nlinarith [pow_pos hr_pos k]
        linarith
      have hfinal : ‖c k - a k‖ ≤ K * r := le_of_mul_le_mul_right hbound2 (pow_pos hr_pos k)
      have hKr : K * r ≤ ‖c k - a k‖ / 2 := by
        have := min_le_right (1 / 4) (‖c k - a k‖ / (2 * K))
        have h1 : K * r ≤ K * (‖c k - a k‖ / (2 * K)) := mul_le_mul_of_nonneg_left this hK_pos.le
        have h2 : K * (‖c k - a k‖ / (2 * K)) = ‖c k - a k‖ / 2 := by field_simp [hK_pos.ne']
        linarith
      linarith
  rw [htau n le_rfl]
  exact (heq n le_rfl).symm

-- =====================================================================
-- Block 2: Prime Hecke Operator T_p on CuspForm 𝒮ℒ 12
-- =====================================================================

private def mulP (p : ℕ) (hp : 0 < p) (z : ℍ) : ℍ :=
  ⟨(p : ℂ) * z, by
    rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos (Nat.cast_pos.mpr hp) z.im_pos⟩

private noncomputable def divP (p : ℕ) (hp : 0 < p) (b : ℕ) (z : ℍ) : ℍ :=
  ⟨((z : ℂ) + b) / p, by
    rw [div_eq_mul_inv, Complex.mul_im, Complex.add_im, Complex.natCast_im, add_zero]
    have hre : ((p : ℂ)⁻¹).re = ((p : ℝ))⁻¹ := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
    have him : ((p : ℂ)⁻¹).im = 0 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
    rw [hre, him, mul_zero, zero_add]
    exact mul_pos z.im_pos (inv_pos.mpr (Nat.cast_pos.mpr hp))⟩

private noncomputable def heckeFun (p : ℕ) (hp : 0 < p) (z : ℍ) : ℂ :=
  (p : ℂ) ^ 11 * ModularForm.discriminant (mulP p hp z) +
    ((p : ℂ))⁻¹ * ∑ b ∈ Finset.range p, ModularForm.discriminant (divP p hp b z)

private lemma denom_T_eq_one (z : ℍ) : UpperHalfPlane.denom ModularGroup.T z = 1 := by
  rw [ModularGroup.denom_apply]
  simp [ModularGroup.T]

private lemma discriminant_vadd_one (z : ℍ) :
    ModularForm.discriminant ((1 : ℝ) +ᵥ z) = ModularForm.discriminant z := by
  have h := congrFun ModularForm.discriminant_T_invariant z
  rw [SL_slash_apply, UpperHalfPlane.modular_T_smul, denom_T_eq_one, one_zpow, mul_one] at h
  exact h

private lemma discriminant_add_nat (m : ℕ) :
    ∀ (z w : ℍ), (w : ℂ) = (z : ℂ) + m →
      ModularForm.discriminant w = ModularForm.discriminant z := by
  induction m with
  | zero =>
    intro z w hw
    have : w = z := UpperHalfPlane.ext (by simpa using hw)
    rw [this]
  | succ m ih =>
    intro z w hw
    let z' : ℍ := (1 : ℝ) +ᵥ z
    have hw' : (w : ℂ) = (z' : ℂ) + (m : ℂ) := by
      simp only [z', UpperHalfPlane.coe_vadd, Complex.ofReal_one]
      rw [hw]
      push_cast
      ring
    rw [ih z' w hw', discriminant_vadd_one z]

private lemma heckeFun_T_invariant (p : ℕ) (hp : 0 < p) :
    (heckeFun p hp ∣[(12 : ℤ)] ModularGroup.T) = heckeFun p hp := by
  ext z
  rw [SL_slash_apply, UpperHalfPlane.modular_T_smul, denom_T_eq_one, one_zpow, mul_one]
  have h1 : ModularForm.discriminant (mulP p hp ((1 : ℝ) +ᵥ z)) =
      ModularForm.discriminant (mulP p hp z) := by
    apply discriminant_add_nat p (mulP p hp z)
    simp only [mulP, UpperHalfPlane.coe_vadd, Complex.ofReal_one]
    ring
  have hsum1 : ∑ b ∈ Finset.range p, ModularForm.discriminant (divP p hp b ((1 : ℝ) +ᵥ z)) =
      ∑ b ∈ Finset.range p, ModularForm.discriminant (divP p hp ((b + 1) % p) z) := by
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb' : b < p := Finset.mem_range.mp hb
    by_cases hlast : b + 1 = p
    · have hmod : (b + 1) % p = 0 := by rw [hlast, Nat.mod_self]
      rw [hmod]
      apply discriminant_add_nat 1 (divP p hp 0 z)
      simp only [divP, UpperHalfPlane.coe_vadd, Complex.ofReal_one, Nat.cast_zero, add_zero,
        Nat.cast_one]
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      have hb_cast : (b : ℂ) + 1 = (p : ℂ) := by exact_mod_cast hlast
      field_simp [hp0]
      linear_combination hb_cast
    · have hlt : b + 1 < p := by omega
      have hmod : (b + 1) % p = b + 1 := Nat.mod_eq_of_lt hlt
      rw [hmod]
      congr 1
      apply UpperHalfPlane.ext
      simp only [divP, UpperHalfPlane.coe_vadd, Complex.ofReal_one, Nat.cast_add, Nat.cast_one]
      ring
  have hsum2 : ∑ b ∈ Finset.range p, ModularForm.discriminant (divP p hp ((b + 1) % p) z) =
      ∑ b ∈ Finset.range p, ModularForm.discriminant (divP p hp b z) := by
    refine Finset.sum_bij (fun b _ => (b + 1) % p) ?_ ?_ ?_ ?_
    · intro b _
      exact Finset.mem_range.mpr (Nat.mod_lt _ hp)
    · intro b1 hb1 b2 hb2 heq
      have h1' : b1 < p := Finset.mem_range.mp hb1
      have h2' : b2 < p := Finset.mem_range.mp hb2
      by_cases h1l : b1 + 1 = p <;> by_cases h2l : b2 + 1 = p
      · omega
      · rw [h1l, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
      · rw [h2l, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
    · intro c hc
      have hc' : c < p := Finset.mem_range.mp hc
      by_cases hc0 : c = 0
      · refine ⟨p - 1, Finset.mem_range.mpr (by omega), ?_⟩
        subst hc0
        rw [Nat.sub_add_cancel hp, Nat.mod_self]
      · refine ⟨c - 1, Finset.mem_range.mpr (by omega), ?_⟩
        rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hc']
    · intro _ _; rfl
  simp only [heckeFun, h1, hsum1, hsum2]

private lemma discriminant_S_apply (w : ℍ) :
    ModularForm.discriminant (ModularGroup.S • w) = (w : ℂ) ^ 12 * ModularForm.discriminant w := by
  have h := congrFun ModularForm.discriminant_S_invariant w
  rw [SL_slash_apply, ModularGroup.denom_S] at h
  have hw0 : (w : ℂ) ≠ 0 := w.ne_zero
  have hpow : ((w : ℂ) ^ (-12 : ℤ)) = ((w : ℂ) ^ (12 : ℕ))⁻¹ := by
    rw [show (-12 : ℤ) = -(12 : ℕ) by rfl, zpow_neg, zpow_natCast]
  rw [hpow] at h
  calc ModularForm.discriminant (ModularGroup.S • w)
      = (ModularForm.discriminant (ModularGroup.S • w) * ((w : ℂ) ^ 12)⁻¹) * (w : ℂ) ^ 12 := by
        field_simp [hw0]
    _ = (w : ℂ) ^ 12 * ModularForm.discriminant w := by rw [h]; ring

private lemma hecke_S_term (p : ℕ) (hp : p.Prime) (z : ℍ) (b c a : ℕ) (ha : b * c + 1 = p * a) :
    ModularForm.discriminant (divP p hp.pos b (ModularGroup.S • z)) =
      (z : ℂ) ^ 12 * ModularForm.discriminant (divP p hp.pos c z) := by
  have hz0 : (z : ℂ) ≠ 0 := z.ne_zero
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let γ : SL(2, ℤ) := ⟨!![(b : ℤ), -(a : ℤ); (p : ℤ), -(c : ℤ)], by
    simp only [Matrix.det_fin_two_of]
    zify at ha
    linarith⟩
  have hγ := congrFun (SlashInvariantForm.slash_action_generators_SL2Z
      ModularForm.discriminant_S_invariant ModularForm.discriminant_T_invariant γ)
    (divP p hp.pos c z)
  rw [SL_slash_apply] at hγ
  have hdenγ : UpperHalfPlane.denom γ (divP p hp.pos c z) = (z : ℂ) := by
    rw [ModularGroup.denom_apply]
    simp only [γ, divP, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Int.cast_natCast, Int.cast_neg]
    field_simp [hp0]
    ring
  have hact : γ • divP p hp.pos c z = divP p hp.pos b (ModularGroup.S • z) := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.specialLinearGroup_apply]
    simp only [γ, divP, UpperHalfPlane.modular_S_smul,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      eq_intCast, Int.cast_natCast, Int.cast_neg,
      Complex.ofReal_natCast, Complex.ofReal_neg]
    have ha_C : (b : ℂ) * (c : ℂ) + 1 = (p : ℂ) * (a : ℂ) := by exact_mod_cast ha
    field_simp [hp0, hz0]
    linear_combination (z : ℂ) * ha_C
  rw [hact, hdenγ] at hγ
  have hpow : ((z : ℂ) ^ (-12 : ℤ)) = ((z : ℂ) ^ (12 : ℕ))⁻¹ := by
    rw [show (-12 : ℤ) = -(12 : ℕ) by rfl, zpow_neg, zpow_natCast]
  rw [hpow] at hγ
  calc ModularForm.discriminant (divP p hp.pos b (ModularGroup.S • z))
      = (ModularForm.discriminant (divP p hp.pos b (ModularGroup.S • z)) * ((z : ℂ) ^ 12)⁻¹) *
          (z : ℂ) ^ 12 := by field_simp [hz0]
    _ = (z : ℂ) ^ 12 * ModularForm.discriminant (divP p hp.pos c z) := by rw [hγ]; ring

private lemma sum_erase_zero_invNeg (p : ℕ) [hpF : Fact p.Prime] (f : ℕ → ℂ) :
    ∑ b ∈ (Finset.range p).erase 0, f ((-(b : ZMod p)⁻¹).val) =
      ∑ b ∈ (Finset.range p).erase 0, f b := by
  let invNeg : ℕ → ℕ := fun b => (-(b : ZMod p)⁻¹).val
  have hinv_mem : ∀ b ∈ (Finset.range p).erase 0, invNeg b ∈ (Finset.range p).erase 0 := by
    intro b hb
    have hb_pos : 0 < b := Nat.pos_of_ne_zero (Finset.mem_erase.mp hb).1
    have hb_lt : b < p := Finset.mem_range.mp (Finset.mem_erase.mp hb).2
    have hbz : (b : ZMod p) ≠ 0 := by
      intro h0
      have hd : p ∣ b := (ZMod.natCast_eq_zero_iff b p).mp h0
      exact Nat.not_lt.mpr (Nat.le_of_dvd hb_pos hd) hb_lt
    have hneg : (-(b : ZMod p)⁻¹) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hbz)
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr (ZMod.val_lt _)⟩
    intro hval0
    dsimp only [invNeg] at hval0
    apply hneg
    have h1 : ((-(b : ZMod p)⁻¹).val : ZMod p) = -(b : ZMod p)⁻¹ := ZMod.natCast_zmod_val _
    rw [hval0, Nat.cast_zero] at h1
    exact h1.symm
  have hinv_invol : ∀ b ∈ (Finset.range p).erase 0, invNeg (invNeg b) = b := by
    intro b hb
    have hb_lt : b < p := Finset.mem_range.mp (Finset.mem_erase.mp hb).2
    dsimp only [invNeg]
    rw [ZMod.natCast_zmod_val, inv_neg, inv_inv, neg_neg]
    exact ZMod.val_natCast_of_lt hb_lt
  refine Finset.sum_bij (fun b _ => invNeg b) hinv_mem ?_ ?_ (fun _ _ => rfl)
  · intro b1 hb1 b2 hb2 heq
    have := congrArg invNeg heq
    rw [hinv_invol b1 hb1, hinv_invol b2 hb2] at this
    exact this
  · intro c hc
    exact ⟨invNeg c, hinv_mem c hc, hinv_invol c hc⟩

private lemma heckeFun_S_invariant (p : ℕ) (hp : p.Prime) :
    (heckeFun p hp.pos ∣[(12 : ℤ)] ModularGroup.S) = heckeFun p hp.pos := by
  have : Fact p.Prime := ⟨hp⟩
  ext z
  rw [SL_slash_apply, ModularGroup.denom_S]
  have hz0 : (z : ℂ) ≠ 0 := z.ne_zero
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hgoal : heckeFun p hp.pos (ModularGroup.S • z) = (z : ℂ) ^ 12 * heckeFun p hp.pos z := by
    have hmem0 : 0 ∈ Finset.range p := Finset.mem_range.mpr hp.pos
    have hswap1 : (p : ℂ) ^ 11 * ModularForm.discriminant (mulP p hp.pos (ModularGroup.S • z)) =
        (z : ℂ) ^ 12 * (((p : ℂ))⁻¹ * ModularForm.discriminant (divP p hp.pos 0 z)) := by
      have heq : mulP p hp.pos (ModularGroup.S • z) = ModularGroup.S • divP p hp.pos 0 z := by
        apply UpperHalfPlane.ext
        simp only [mulP, divP, UpperHalfPlane.modular_S_smul, Nat.cast_zero, add_zero]
        field_simp [hz0, hp0]
      rw [heq, discriminant_S_apply]
      simp only [divP, Nat.cast_zero, add_zero]
      field_simp [hp0]
    have hswap2 : ((p : ℂ))⁻¹ * ModularForm.discriminant (divP p hp.pos 0 (ModularGroup.S • z)) =
        (z : ℂ) ^ 12 * ((p : ℂ) ^ 11 * ModularForm.discriminant (mulP p hp.pos z)) := by
      have heq : divP p hp.pos 0 (ModularGroup.S • z) = ModularGroup.S • mulP p hp.pos z := by
        apply UpperHalfPlane.ext
        simp only [mulP, divP, UpperHalfPlane.modular_S_smul, Nat.cast_zero, add_zero]
        field_simp [hz0, hp0]
      rw [heq, discriminant_S_apply]
      simp only [mulP]
      field_simp [hp0]
    have hterm : ∀ b ∈ (Finset.range p).erase 0,
        ModularForm.discriminant (divP p hp.pos b (ModularGroup.S • z)) =
          (z : ℂ) ^ 12 * ModularForm.discriminant (divP p hp.pos ((-(b : ZMod p)⁻¹).val) z) := by
      intro b hb
      have hb_pos : 0 < b := Nat.pos_of_ne_zero (Finset.mem_erase.mp hb).1
      have hb_lt : b < p := Finset.mem_range.mp (Finset.mem_erase.mp hb).2
      have hbz : (b : ZMod p) ≠ 0 := by
        intro h0
        have hd : p ∣ b := (ZMod.natCast_eq_zero_iff b p).mp h0
        exact Nat.not_lt.mpr (Nat.le_of_dvd hb_pos hd) hb_lt
      have hbc : ((b * (-(b : ZMod p)⁻¹).val + 1 : ℕ) : ZMod p) = 0 := by
        push_cast
        rw [ZMod.natCast_zmod_val, mul_neg, mul_inv_cancel₀ hbz, neg_add_cancel]
      obtain ⟨a, ha⟩ := (ZMod.natCast_eq_zero_iff _ p).mp hbc
      exact hecke_S_term p hp z b (-(b : ZMod p)⁻¹).val a ha
    have hsum_eq : ∑ b ∈ (Finset.range p).erase 0,
        ModularForm.discriminant (divP p hp.pos b (ModularGroup.S • z)) =
        (z : ℂ) ^ 12 * ∑ b ∈ (Finset.range p).erase 0,
          ModularForm.discriminant (divP p hp.pos b z) := by
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      exact congrArg ((z : ℂ) ^ 12 * ·)
        (sum_erase_zero_invNeg p (fun c => ModularForm.discriminant (divP p hp.pos c z)))
    have hlhs : heckeFun p hp.pos (ModularGroup.S • z) =
        (p : ℂ) ^ 11 * ModularForm.discriminant (mulP p hp.pos (ModularGroup.S • z)) +
          ((p : ℂ))⁻¹ * ModularForm.discriminant (divP p hp.pos 0 (ModularGroup.S • z)) +
          ((p : ℂ))⁻¹ * ∑ b ∈ (Finset.range p).erase 0,
            ModularForm.discriminant (divP p hp.pos b (ModularGroup.S • z)) := by
      unfold heckeFun
      rw [← Finset.add_sum_erase _ _ hmem0]
      ring
    have hrhs : heckeFun p hp.pos z =
        (p : ℂ) ^ 11 * ModularForm.discriminant (mulP p hp.pos z) +
          ((p : ℂ))⁻¹ * ModularForm.discriminant (divP p hp.pos 0 z) +
          ((p : ℂ))⁻¹ * ∑ b ∈ (Finset.range p).erase 0,
            ModularForm.discriminant (divP p hp.pos b z) := by
      unfold heckeFun
      rw [← Finset.add_sum_erase _ _ hmem0]
      ring
    rw [hlhs, hrhs, hswap1, hswap2, hsum_eq]
    ring
  rw [hgoal]
  have hpow : ((z : ℂ) ^ (-12 : ℤ)) = ((z : ℂ) ^ (12 : ℕ))⁻¹ := by
    rw [show (-12 : ℤ) = -(12 : ℕ) by rfl, zpow_neg, zpow_natCast]
  rw [hpow]
  field_simp [hz0]

private lemma heckeFun_holo (p : ℕ) (hp : 0 < p) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (heckeFun p hp) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hΔ : DifferentiableOn ℂ (ModularForm.discriminant ∘ UpperHalfPlane.ofComplex)
      upperHalfPlaneSet := UpperHalfPlane.mdifferentiable_iff.mp CuspForm.discriminant.holo'
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have h1 : DifferentiableOn ℂ (fun z : ℂ =>
      (p : ℂ) ^ 11 * ModularForm.discriminant (mulP p hp (UpperHalfPlane.ofComplex z)))
      upperHalfPlaneSet := by
    refine DifferentiableOn.congr (f := fun z : ℂ =>
        (p : ℂ) ^ 11 * (ModularForm.discriminant ∘ UpperHalfPlane.ofComplex) ((p : ℂ) * z)) ?_ ?_
    · refine DifferentiableOn.const_mul ?_ _
      refine hΔ.comp (differentiableOn_const _ |>.mul differentiableOn_id) ?_
      intro z hz
      change 0 < ((p : ℂ) * z).im
      rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
      exact mul_pos hp_pos hz
    · intro z hz
      have hmul_im : 0 < ((p : ℂ) * z).im := by
        rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
        exact mul_pos hp_pos hz
      dsimp only [Function.comp_apply]
      congr 2
      apply UpperHalfPlane.ext
      simp [mulP, UpperHalfPlane.ofComplex_apply_of_im_pos hz,
        UpperHalfPlane.ofComplex_apply_of_im_pos hmul_im]
  have h2 : DifferentiableOn ℂ (fun z : ℂ =>
      ((p : ℂ))⁻¹ * ∑ b ∈ Finset.range p,
        ModularForm.discriminant (divP p hp b (UpperHalfPlane.ofComplex z)))
      upperHalfPlaneSet := by
    refine DifferentiableOn.const_mul ?_ _
    refine DifferentiableOn.fun_sum fun b _ => ?_
    refine DifferentiableOn.congr (f := fun z : ℂ =>
        (ModularForm.discriminant ∘ UpperHalfPlane.ofComplex) ((z + (b : ℂ)) / (p : ℂ))) ?_ ?_
    · refine hΔ.comp ((differentiableOn_id.add (differentiableOn_const _)).div_const _) ?_
      intro z hz
      change 0 < ((z + (b : ℂ)) / (p : ℂ)).im
      rw [div_eq_mul_inv, Complex.mul_im, Complex.add_im, Complex.natCast_im, add_zero]
      have hre : ((p : ℂ)⁻¹).re = ((p : ℝ))⁻¹ := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
      have him : ((p : ℂ)⁻¹).im = 0 := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
      rw [hre, him, mul_zero, zero_add]
      exact mul_pos hz (inv_pos.mpr hp_pos)
    · intro z hz
      have hdiv_im : 0 < ((z + (b : ℂ)) / (p : ℂ)).im := by
        rw [div_eq_mul_inv, Complex.mul_im, Complex.add_im, Complex.natCast_im, add_zero]
        have hre : ((p : ℂ)⁻¹).re = ((p : ℝ))⁻¹ := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
        have him : ((p : ℂ)⁻¹).im = 0 := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
        rw [hre, him, mul_zero, zero_add]
        exact mul_pos hz (inv_pos.mpr hp_pos)
      dsimp only [Function.comp_apply]
      congr 1
      apply UpperHalfPlane.ext
      simp [divP, UpperHalfPlane.ofComplex_apply_of_im_pos hz,
        UpperHalfPlane.ofComplex_apply_of_im_pos hdiv_im]
  exact h1.add h2

private lemma heckeFun_isZeroAtImInfty (p : ℕ) (hp : 0 < p) :
    IsZeroAtImInfty (heckeFun p hp) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hmul_tend : Tendsto (mulP p hp) atImInfty atImInfty := by
    rw [UpperHalfPlane.atImInfty, Filter.tendsto_comap_iff]
    have : (UpperHalfPlane.im ∘ mulP p hp) = fun z : ℍ => (p : ℝ) * z.im := by
      funext z
      change ((p : ℂ) * (z : ℂ)).im = (p : ℝ) * (z : ℂ).im
      rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    rw [this]
    exact (Filter.Tendsto.const_mul_atTop hp_pos tendsto_id).comp Filter.tendsto_comap
  have hdiv_tend : ∀ b : ℕ, Tendsto (divP p hp b) atImInfty atImInfty := by
    intro b
    rw [UpperHalfPlane.atImInfty, Filter.tendsto_comap_iff]
    have : (UpperHalfPlane.im ∘ divP p hp b) = fun z : ℍ => ((p : ℝ))⁻¹ * z.im := by
      funext z
      change (((z : ℂ) + (b : ℂ)) / (p : ℂ)).im = ((p : ℝ))⁻¹ * (z : ℂ).im
      rw [div_eq_mul_inv, Complex.mul_im, Complex.add_im, Complex.natCast_im, add_zero]
      have hre : ((p : ℂ)⁻¹).re = ((p : ℝ))⁻¹ := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
      have him : ((p : ℂ)⁻¹).im = 0 := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
      rw [hre, him, mul_zero, zero_add, mul_comm]
    rw [this]
    exact (Filter.Tendsto.const_mul_atTop (inv_pos.mpr hp_pos) tendsto_id).comp Filter.tendsto_comap
  have h1 : Tendsto (fun z => (p : ℂ) ^ 11 * ModularForm.discriminant (mulP p hp z))
      atImInfty (𝓝 0) := by
    simpa using (ModularForm.discriminant_isZeroAtImInfty.comp hmul_tend).const_mul ((p : ℂ) ^ 11)
  have h2 : Tendsto (fun z => ((p : ℂ))⁻¹ * ∑ b ∈ Finset.range p,
      ModularForm.discriminant (divP p hp b z)) atImInfty (𝓝 0) := by
    have hsum : Tendsto (fun z => ∑ b ∈ Finset.range p,
        ModularForm.discriminant (divP p hp b z)) atImInfty (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.range p) fun b _ =>
        ModularForm.discriminant_isZeroAtImInfty.comp (hdiv_tend b)
    simpa using hsum.const_mul ((p : ℂ))⁻¹
  have h12 := h1.add h2
  rw [add_zero] at h12
  exact h12

private noncomputable def heckeDelta (p : ℕ) (hp : p.Prime) : CuspForm 𝒮ℒ 12 where
  toFun := heckeFun p hp.pos
  slash_action_eq' A hA := by
    obtain ⟨A, rfl⟩ := hA
    exact slash_action_generators_SL2Z (heckeFun_S_invariant p hp) (heckeFun_T_invariant p hp.pos) A
  holo' := heckeFun_holo p hp.pos
  zero_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    rw [slash_action_generators_SL2Z (heckeFun_S_invariant p hp) (heckeFun_T_invariant p hp.pos)]
    exact heckeFun_isZeroAtImInfty p hp.pos

-- =====================================================================
-- Block 3: q-expansion of T_p Δ and Eigenform Identity
-- =====================================================================

private lemma root_of_unity_sum (p : ℕ) (hp : 0 < p) (n : ℕ) :
    ∑ b ∈ Finset.range p, Complex.exp (2 * ↑Real.pi * I * (n : ℂ) / (p : ℂ)) ^ b =
      if p ∣ n then (p : ℂ) else 0 := by
  set ζ := Complex.exp (2 * ↑Real.pi * I * (n : ℂ) / (p : ℂ))
  have hζp : ζ ^ p = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    have heq : (p : ℂ) * (2 * ↑Real.pi * I * (n : ℂ) / (p : ℂ)) =
        (n : ℂ) * (2 * ↑Real.pi * I) := by field_simp [hp0]
    rw [heq]
    exact Complex.exp_nat_mul_two_pi_mul_I n
  by_cases hd : p ∣ n
  · rw [if_pos hd]
    obtain ⟨k, rfl⟩ := hd
    have hζ1 : ζ = 1 := by
      dsimp [ζ]
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      have heq : 2 * ↑Real.pi * I * ((p * k : ℕ) : ℂ) / (p : ℂ) =
          (k : ℂ) * (2 * ↑Real.pi * I) := by
        push_cast; field_simp [hp0]
      rw [heq]
      exact Complex.exp_nat_mul_two_pi_mul_I k
    simp [hζ1]
  · rw [if_neg hd]
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have h2pi : (2 * ↑Real.pi * I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, I_ne_zero]
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      have hdiv : ((n : ℂ) / (p : ℂ)) = (k : ℂ) := by
        apply mul_left_cancel₀ h2pi
        calc (2 * ↑Real.pi * I) * ((n : ℂ) / (p : ℂ))
            = 2 * ↑Real.pi * I * (n : ℂ) / (p : ℂ) := by ring
          _ = (k : ℂ) * (2 * ↑Real.pi * I) := hk
          _ = (2 * ↑Real.pi * I) * (k : ℂ) := by ring
      have hn_eq : (n : ℂ) = (k : ℂ) * (p : ℂ) := by
        have := congrArg (· * (p : ℂ)) hdiv
        simpa [div_mul_cancel₀ _ hp0] using this
      have hZ : (n : ℤ) = k * (p : ℤ) := by exact_mod_cast hn_eq
      have hdvdZ : (p : ℤ) ∣ (n : ℤ) := ⟨k, by linarith⟩
      exact hd (Int.natCast_dvd_natCast.mp hdvdZ)
    rw [geom_sum_eq hζ_ne1, hζp, sub_self, zero_div]

private lemma heckeDelta_qExpansion_hasSum (p : ℕ) (hp : p.Prime) (z : ℍ) :
    HasSum (fun m : ℕ =>
        ((qExpansion 1 ModularForm.discriminant).coeff (p * m) +
          if p ∣ m then (p : ℂ) ^ 11 * (qExpansion 1 ModularForm.discriminant).coeff (m / p) else 0) •
        Periodic.qParam 1 (z : ℂ) ^ m)
      (heckeDelta p hp z) := by
  let a : ℕ → ℂ := fun m => (qExpansion 1 ModularForm.discriminant).coeff m
  have h1 : HasSum (fun m : ℕ =>
      (if p ∣ m then (p : ℂ) ^ 11 * a (m / p) else 0) * Periodic.qParam 1 (z : ℂ) ^ m)
      ((p : ℂ) ^ 11 * ModularForm.discriminant (mulP p hp.pos z)) := by
    have hbase := (ModularForm.hasSum_qExpansion (f := CuspForm.discriminant) one_pos
      one_mem_strictPeriods_SL (mulP p hp.pos z)).mul_left ((p : ℂ) ^ 11)
    have hcomp : HasSum (fun k : ℕ =>
        (if p ∣ (p * k) then (p : ℂ) ^ 11 * a ((p * k) / p) else 0) *
          Periodic.qParam 1 (z : ℂ) ^ (p * k))
        ((p : ℂ) ^ 11 * ModularForm.discriminant (mulP p hp.pos z)) := by
      refine hbase.congr_fun fun k => ?_
      rw [if_pos (dvd_mul_right p k), Nat.mul_div_cancel_left k hp.pos]
      have hqp : Periodic.qParam 1 (mulP p hp.pos z : ℂ) ^ k = Periodic.qParam 1 (z : ℂ) ^ (p * k) := by
        simp only [Periodic.qParam, mulP, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      rw [hqp]
      dsimp [a]
      ring
    have hinj : Function.Injective (fun k : ℕ => p * k) := mul_right_injective₀ hp.ne_zero
    refine (hinj.hasSum_iff ?_).mp hcomp
    intro m hm
    have hnd : ¬ p ∣ m := by
      rintro ⟨k, rfl⟩
      exact hm ⟨k, rfl⟩
    simp [hnd]
  have h2 : HasSum (fun m : ℕ => a (p * m) * Periodic.qParam 1 (z : ℂ) ^ m)
      (((p : ℂ))⁻¹ * ∑ b ∈ Finset.range p, ModularForm.discriminant (divP p hp.pos b z)) := by
    have hsum_b : HasSum (fun n : ℕ =>
        ∑ b ∈ Finset.range p, a n * Periodic.qParam 1 (divP p hp.pos b z : ℂ) ^ n)
        (∑ b ∈ Finset.range p, ModularForm.discriminant (divP p hp.pos b z)) :=
      hasSum_sum fun b _ => ModularForm.hasSum_qExpansion (f := CuspForm.discriminant) one_pos
        one_mem_strictPeriods_SL (divP p hp.pos b z)
    have hscaled := hsum_b.mul_left ((p : ℂ))⁻¹
    have hsimp : HasSum (fun n : ℕ =>
        if p ∣ n then a n * Periodic.qParam 1 (z : ℂ) ^ (n / p) else 0)
        (((p : ℂ))⁻¹ * ∑ b ∈ Finset.range p, ModularForm.discriminant (divP p hp.pos b z)) := by
      refine hscaled.congr_fun fun n => ?_
      have hfac : ∀ b : ℕ, Periodic.qParam 1 (divP p hp.pos b z : ℂ) ^ n =
          Periodic.qParam 1 (divP p hp.pos 0 z : ℂ) ^ n *
            Complex.exp (2 * ↑Real.pi * I * (n : ℂ) / (p : ℂ)) ^ b := by
        intro b
        simp only [Periodic.qParam, divP, Complex.ofReal_one, div_one, Nat.cast_zero, add_zero,
          ← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1
        have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        field_simp [hp0]
      have hpull : (∑ b ∈ Finset.range p, a n * Periodic.qParam 1 (divP p hp.pos b z : ℂ) ^ n) =
          a n * Periodic.qParam 1 (divP p hp.pos 0 z : ℂ) ^ n *
            ∑ b ∈ Finset.range p, Complex.exp (2 * ↑Real.pi * I * (n : ℂ) / (p : ℂ)) ^ b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hfac b]; ring
      rw [hpull, root_of_unity_sum p hp.pos n]
      by_cases hd : p ∣ n
      · rw [if_pos hd, if_pos hd]
        have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        obtain ⟨m, rfl⟩ := hd
        rw [Nat.mul_div_cancel_left m hp.pos]
        have hq0 : Periodic.qParam 1 (divP p hp.pos 0 z : ℂ) ^ (p * m) =
            Periodic.qParam 1 (z : ℂ) ^ m := by
          simp only [Periodic.qParam, divP, Complex.ofReal_one, div_one, Nat.cast_zero, add_zero,
            ← Complex.exp_nat_mul]
          congr 1; push_cast; field_simp [hp0]
        rw [hq0]
        field_simp [hp0]
      · simp [hd]
    have hinj : Function.Injective (fun m : ℕ => p * m) := mul_right_injective₀ hp.ne_zero
    have hcomp := (hinj.hasSum_iff (f := fun n : ℕ =>
        if p ∣ n then a n * Periodic.qParam 1 (z : ℂ) ^ (n / p) else 0) (by
      intro n hn
      have hnd : ¬ p ∣ n := by rintro ⟨m, rfl⟩; exact hn ⟨m, rfl⟩
      simp [hnd])).mpr hsimp
    refine hcomp.congr_fun fun m => ?_
    dsimp only [Function.comp_apply]
    rw [if_pos (dvd_mul_right p m), Nat.mul_div_cancel_left m hp.pos]
  have hsum := h2.add h1
  have htarget : ((p : ℂ))⁻¹ * ∑ b ∈ Finset.range p, ModularForm.discriminant (divP p hp.pos b z) +
      (p : ℂ) ^ 11 * ModularForm.discriminant (mulP p hp.pos z) = heckeDelta p hp z := by
    change _ = (p : ℂ) ^ 11 * ModularForm.discriminant (mulP p hp.pos z) +
      ((p : ℂ))⁻¹ * ∑ b ∈ Finset.range p, ModularForm.discriminant (divP p hp.pos b z)
    ring
  rw [htarget] at hsum
  refine hsum.congr_fun fun m => ?_
  simp only [smul_eq_mul, add_mul, a]

private theorem tau_hecke_prime (p : ℕ) (hp : p.Prime) (m : ℕ) :
    RamanujanTau.τ (p * m) + (if p ∣ m then (p : ℤ) ^ 11 * RamanujanTau.τ (m / p) else 0) =
      RamanujanTau.τ p * RamanujanTau.τ m := by
  obtain ⟨lam, hlam⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve (heckeDelta p hp)
  have hcoeff : ∀ k : ℕ,
      (qExpansion 1 ModularForm.discriminant).coeff (p * k) +
        (if p ∣ k then (p : ℂ) ^ 11 * (qExpansion 1 ModularForm.discriminant).coeff (k / p) else 0) =
      lam * (qExpansion 1 ModularForm.discriminant).coeff k := by
    intro k
    have h1 := ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL
      (heckeDelta_qExpansion_hasSum p hp) k
    have h2 : (qExpansion 1 (heckeDelta p hp)).coeff k =
        lam * (qExpansion 1 ModularForm.discriminant).coeff k := by
      rw [← hlam, FunLike.coe_smul,
        ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL lam CuspForm.discriminant]
      simp [smul_eq_mul]
    exact h1.trans h2
  have hlam_eq : lam = (qExpansion 1 ModularForm.discriminant).coeff p := by
    have h1 := hcoeff 1
    rw [mul_one, if_neg hp.not_dvd_one, add_zero, ModularForm.discriminant_qExpansion_coeff_one,
      mul_one] at h1
    exact h1.symm
  have hm := hcoeff m
  rw [hlam_eq] at hm
  rw [← tau_eq_discriminant_qExpansion_coeff (p * m),
    ← tau_eq_discriminant_qExpansion_coeff (m / p),
    ← tau_eq_discriminant_qExpansion_coeff p,
    ← tau_eq_discriminant_qExpansion_coeff m] at hm
  apply Int.cast_injective (α := ℂ)
  push_cast
  split_ifs at hm ⊢ <;> simpa using hm

-- =====================================================================
-- Block 4: Both H2 (Hecke Recurrence) and H1 (Multiplicativity)
-- =====================================================================

private lemma tau_prime_pow_recurrence (p : ℕ) (hp : p.Prime) (n : ℕ) :
    RamanujanTau.τ (p ^ (n + 2)) =
      RamanujanTau.τ p * RamanujanTau.τ (p ^ (n + 1)) - (p : ℤ) ^ 11 * RamanujanTau.τ (p ^ n) := by
  have h := tau_hecke_prime p hp (p ^ (n + 1))
  have hd : p ∣ p ^ (n + 1) := dvd_pow_self p (Nat.succ_ne_zero n)
  rw [if_pos hd, show p * p ^ (n + 1) = p ^ (n + 2) by ring,
    show p ^ (n + 1) / p = p ^ n by rw [pow_succ', Nat.mul_div_cancel_left _ hp.pos]] at h
  linarith

lemma tau_mul_prime_pow_coprime (p : ℕ) (hp : p.Prime) (k b : ℕ) (hcop : ¬ p ∣ b) :
    RamanujanTau.τ (p ^ k * b) = RamanujanTau.τ (p ^ k) * RamanujanTau.τ b := by
  induction k using Nat.twoStepInduction with
  | zero =>
    simp [RamanujanTau.τ_one]
  | one =>
    have h := tau_hecke_prime p hp b
    rw [if_neg hcop, add_zero] at h
    simpa [pow_one] using h
  | more k ih0 ih1 =>
    have h := tau_hecke_prime p hp (p ^ (k + 1) * b)
    have hd : p ∣ p ^ (k + 1) * b := dvd_mul_of_dvd_left (dvd_pow_self p (Nat.succ_ne_zero k)) b
    have hdiv : (p ^ (k + 1) * b) / p = p ^ k * b := by
      rw [show p ^ (k + 1) * b = p * (p ^ k * b) by ring, Nat.mul_div_cancel_left _ hp.pos]
    rw [if_pos hd, hdiv, show p * (p ^ (k + 1) * b) = p ^ (k + 2) * b by ring, ih0, ih1] at h
    have hrec := tau_prime_pow_recurrence p hp k
    rw [hrec]
    linear_combination h

end OMARamanujanTauR1H1

theorem OMA.solution : OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1.H1 := by
  intro a b hab
  induction a using Nat.recOnPrimeCoprime generalizing b with
  | zero =>
    simp [RamanujanTau.τ_zero]
  | prime_pow p k hp =>
    cases k with
    | zero =>
      simp [RamanujanTau.τ_one]
    | succ k =>
      have hnd : ¬ p ∣ b := by
        intro hd
        have hp_dvd : p ∣ p ^ (k + 1) := dvd_pow_self p (Nat.succ_ne_zero k)
        have hd1 : p ∣ Nat.gcd (p ^ (k + 1)) b := Nat.dvd_gcd hp_dvd hd
        rw [hab.gcd_eq_one] at hd1
        exact hp.not_dvd_one hd1
      exact OMARamanujanTauR1H1.tau_mul_prime_pow_coprime p hp (k + 1) b hnd
  | coprime x y hx hy hxy ihx ihy =>
    have hxb : x.Coprime b := Nat.Coprime.coprime_dvd_left (dvd_mul_right x y) hab
    have hyb : y.Coprime b := Nat.Coprime.coprime_dvd_left (dvd_mul_left y x) hab
    have hx_yb : x.Coprime (y * b) := hxy.mul_right hxb
    rw [mul_assoc, ihx (y * b) hx_yb, ihy b hyb, ihx y hxy]
    ring
