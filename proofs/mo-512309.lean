import OMAStatements.S_mo_512309
import Mathlib.Tactic

namespace OMA.P_mo_512309

open MeasureTheory Metric Set Classical
open scoped ENNReal BigOperators

section Counterexample

variable (M : ℕ)

private def N (k : ℕ) : ℕ := 2 ^ (M ^ k)

private lemma N_ge_two (hM : 2 ≤ M) (k : ℕ) : 2 ≤ N M k := by
  unfold N
  have h1 : 1 ≤ M ^ k := Nat.one_le_pow k M (by omega)
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (M ^ k) := Nat.pow_le_pow_right (by norm_num) h1

private lemma N_pos (k : ℕ) : 0 < N M k := by
  unfold N; positivity

private abbrev Space (M : ℕ) : Type := ∀ k : ℕ, Fin (N M k)

private noncomputable def udist (x y : Space M) : ℝ :=
  if h : x = y then 0 else (2 : ℝ)⁻¹ ^ Nat.find (Function.ne_iff.mp h)

private lemma udist_self (x : Space M) : udist M x x = 0 := dif_pos rfl

private lemma udist_comm (x y : Space M) : udist M x y = udist M y x := by
  unfold udist
  by_cases h : x = y
  · rw [dif_pos h, dif_pos h.symm]
  · have h' : y ≠ x := Ne.symm h
    rw [dif_neg h, dif_neg h']
    congr 1
    apply Nat.find_congr'
    intro k
    exact ne_comm

private lemma udist_nonneg (x y : Space M) : 0 ≤ udist M x y := by
  unfold udist
  split_ifs
  · exact le_rfl
  · positivity

private lemma udist_eq_zero (x y : Space M) (h : udist M x y = 0) : x = y := by
  unfold udist at h
  by_contra hne
  rw [dif_neg hne] at h
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ Nat.find (Function.ne_iff.mp hne) := by positivity
  linarith

private lemma udist_le_max (x y z : Space M) :
    udist M x z ≤ max (udist M x y) (udist M y z) := by
  by_cases hxz : x = z
  · subst hxz
    rw [udist_self M]
    exact le_trans (udist_nonneg M x y) (le_max_left _ _)
  · by_cases hxy : x = y
    · subst hxy; exact le_max_right _ _
    · by_cases hyz : y = z
      · subst hyz; exact le_max_left _ _
      · unfold udist
        rw [dif_neg hxz, dif_neg hxy, dif_neg hyz]
        set kxz := Nat.find (Function.ne_iff.mp hxz)
        set kxy := Nat.find (Function.ne_iff.mp hxy)
        set kyz := Nat.find (Function.ne_iff.mp hyz)
        have hspec : x kxz ≠ z kxz := Nat.find_spec (Function.ne_iff.mp hxz)
        have hmin : min kxy kyz ≤ kxz := by
          by_contra hlt
          push Not at hlt
          have h1 : x kxz = y kxz := by
            by_contra hne
            exact absurd (Nat.find_min' (Function.ne_iff.mp hxy) hne) (by omega)
          have h2 : y kxz = z kxz := by
            by_contra hne
            exact absurd (Nat.find_min' (Function.ne_iff.mp hyz) hne) (by omega)
          exact hspec (h1.trans h2)
        have hhalf : (0 : ℝ) ≤ (2 : ℝ)⁻¹ := by norm_num
        have hhalf1 : (2 : ℝ)⁻¹ ≤ 1 := by norm_num
        rcases le_total kxy kyz with hle | hle
        · have hk : kxy ≤ kxz := by omega
          exact le_trans (pow_le_pow_of_le_one hhalf hhalf1 hk) (le_max_left _ _)
        · have hk : kyz ≤ kxz := by omega
          exact le_trans (pow_le_pow_of_le_one hhalf hhalf1 hk) (le_max_right _ _)

private lemma udist_triangle (x y z : Space M) :
    udist M x z ≤ udist M x y + udist M y z := by
  calc udist M x z ≤ max (udist M x y) (udist M y z) := udist_le_max M x y z
    _ ≤ udist M x y + udist M y z := max_le (le_add_of_nonneg_right (udist_nonneg M y z))
        (le_add_of_nonneg_left (udist_nonneg M x y))

private lemma udist_lt_pow_iff (x y : Space M) (k : ℕ) :
    udist M x y < (2 : ℝ)⁻¹ ^ k ↔ ∀ i < k + 1, x i = y i := by
  constructor
  · intro h i hi
    by_cases hxy : x = y
    · rw [hxy]
    · unfold udist at h
      rw [dif_neg hxy] at h
      by_contra hne
      have hle : Nat.find (Function.ne_iff.mp hxy) ≤ i := Nat.find_min' _ hne
      have hle' : Nat.find (Function.ne_iff.mp hxy) ≤ k := by omega
      have hge : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ Nat.find (Function.ne_iff.mp hxy) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hle'
      linarith
  · intro h
    by_cases hxy : x = y
    · rw [hxy, udist_self]; positivity
    · unfold udist
      rw [dif_neg hxy]
      have hge : k + 1 ≤ Nat.find (Function.ne_iff.mp hxy) := by
        by_contra hlt
        push Not at hlt
        exact Nat.find_spec (Function.ne_iff.mp hxy) (h _ hlt)
      exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)

noncomputable local instance instMetricSpace : MetricSpace (Space M) :=
  MetricSpace.ofDistTopology (udist M) (udist_self M) (udist_comm M) (udist_triangle M)
    (by
      intro s
      rw [isOpen_iff_mem_nhds]
      constructor
      · intro hs x hx
        have hnx := hs x hx
        rw [nhds_pi, Filter.mem_pi] at hnx
        rcases hnx with ⟨I, hIfin, t, ht, hsub⟩
        let K : ℕ := hIfin.toFinset.sup id + 1
        refine ⟨(2 : ℝ)⁻¹ ^ K, by positivity, ?_⟩
        intro y hy
        apply hsub
        intro i hi
        have hiK : i < K + 1 := by
          have hmem : i ∈ hIfin.toFinset := hIfin.mem_toFinset.mpr hi
          have hle : i ≤ hIfin.toFinset.sup id := Finset.le_sup (f := id) hmem
          omega
        have hxy : x i = y i := (udist_lt_pow_iff M x y K).mp (by simpa [udist_comm] using hy) i hiK
        rw [← hxy]
        exact mem_of_mem_nhds (ht i)
      · intro h x hx
        rcases h x hx with ⟨ε, hε, hsub⟩
        obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (show (2 : ℝ)⁻¹ < 1 by norm_num)
        rw [nhds_pi, Filter.mem_pi]
        refine ⟨↑(Finset.range (K + 1)), Finset.finite_toSet _, fun i => {x i},
          fun i => (isOpen_discrete {x i}).mem_nhds rfl, ?_⟩
        intro y hy
        apply hsub
        have hall : ∀ i < K + 1, x i = y i := by
          intro i hi
          exact (hy i (Finset.mem_range.mpr hi)).symm
        have hlt : udist M x y < (2 : ℝ)⁻¹ ^ K := (udist_lt_pow_iff M x y K).mpr hall
        exact lt_trans hlt hK)
    (udist_eq_zero M)

private noncomputable def unifFin (k : ℕ) : Measure (Fin (N M k)) :=
  ((N M k : ℝ≥0∞)⁻¹) • (Measure.count : Measure (Fin (N M k)))

private lemma isProb_unifFin (k : ℕ) : IsProbabilityMeasure (unifFin M k) := by
  constructor
  unfold unifFin
  rw [Measure.smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_natCard,
    Nat.card_fin]
  have hne0 : (N M k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (N_pos M k).ne'
  have hneTop : (N M k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  exact ENNReal.inv_mul_cancel hne0 hneTop

private lemma unifFin_singleton (k : ℕ) (a : Fin (N M k)) :
    unifFin M k {a} = (N M k : ℝ≥0∞)⁻¹ := by
  unfold unifFin
  rw [Measure.smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]

private lemma unifFin_compl_singleton (k : ℕ) (a : Fin (N M k)) :
    unifFin M k {a}ᶜ = ((N M k - 1 : ℕ) : ℝ≥0∞) * (N M k : ℝ≥0∞)⁻¹ := by
  unfold unifFin
  rw [Measure.smul_apply, smul_eq_mul, Measure.count_apply (MeasurableSet.compl (measurableSet_singleton a))]
  have hcard : ({a}ᶜ : Set (Fin (N M k))).encard = (N M k - 1 : ℕ) := by
    rw [Set.encard_eq_coe_toFinset_card]
    simp only [Set.toFinset_compl, Set.toFinset_singleton, Finset.card_compl, Fintype.card_fin,
      Finset.card_singleton]
  simp [hcard, mul_comm]

private noncomputable def prodMeas : Measure (Space M) :=
  Measure.infinitePi (unifFin M)

private lemma isProb_prodMeas : IsProbabilityMeasure (prodMeas M) := by
  have : ∀ k, IsProbabilityMeasure (unifFin M k) := isProb_unifFin M
  unfold prodMeas
  infer_instance

private lemma nullSingleton_prodMeas (hM : 2 ≤ M) : NullSingletonClass (prodMeas M) := by
  have : ∀ k, IsProbabilityMeasure (unifFin M k) := isProb_unifFin M
  constructor
  intro x
  apply le_antisymm _ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  simp only [bot_eq_zero, zero_add]
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε.toReal by positivity)
    (show (2 : ℝ)⁻¹ < 1 by norm_num)
  have hsub : ({x} : Set (Space M)) ⊆ (↑(Finset.range k) : Set ℕ).pi (fun i => {x i}) := by
    rintro y rfl i _; rfl
  have hmeas : prodMeas M ((↑(Finset.range k) : Set ℕ).pi (fun i => {x i})) =
      ∏ i ∈ Finset.range k, (N M i : ℝ≥0∞)⁻¹ := by
    unfold prodMeas
    rw [Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton (x i))]
    congr 1; ext i; exact unifFin_singleton M i (x i)
  have hle1 : prodMeas M {x} ≤ ∏ i ∈ Finset.range k, (N M i : ℝ≥0∞)⁻¹ := by
    rw [← hmeas]; exact measure_mono hsub
  have hle2 : (∏ i ∈ Finset.range k, (N M i : ℝ≥0∞)⁻¹) ≤ (2 : ℝ≥0∞)⁻¹ ^ k := by
    calc ∏ i ∈ Finset.range k, (N M i : ℝ≥0∞)⁻¹
        ≤ ∏ _i ∈ Finset.range k, (2 : ℝ≥0∞)⁻¹ := by
          apply Finset.prod_le_prod'
          intro i _
          exact ENNReal.inv_le_inv.mpr (by exact_mod_cast N_ge_two M hM i)
      _ = (2 : ℝ≥0∞)⁻¹ ^ k := by simp
  have hle3 : (2 : ℝ≥0∞)⁻¹ ^ k ≤ (ε : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    have hpow : ((2 : ℝ≥0∞)⁻¹ ^ k) = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    rw [hpow]
    exact ENNReal.ofReal_le_ofReal (le_of_lt hk)
  exact le_trans hle1 (le_trans hle2 hle3)

private lemma prod_inv_N (s : Finset ℕ) :
    (∏ i ∈ s, (N M i : ℝ≥0∞)⁻¹) = (∏ i ∈ s, (N M i : ℝ≥0∞))⁻¹ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih]
    symm
    exact ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (N_pos M a).ne')) (Or.inl (ENNReal.natCast_ne_top _))

private lemma sum_geom_bound (hM : 2 ≤ M) (k : ℕ) :
    (M - 1) * (∑ i ∈ Finset.range (k + 1), M ^ i) + 1 = M ^ (k + 1) := by
  induction k with
  | zero => simp; omega
  | succ k ih =>
    zify [show 1 ≤ M by omega] at ih ⊢
    rw [Finset.sum_range_succ, mul_add, add_right_comm, ih, pow_succ]
    ring

lemma main_disproof : ¬ (type_of% @OMA.S_mo_512309.main) := by
  rintro ⟨q, hq, hall⟩
  let M : ℕ := max 2 (Nat.ceil (1 / q))
  have hM : 2 ≤ M := le_max_left _ _
  have hMq : 1 / q ≤ (M : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 2 (Nat.ceil (1 / q)))
  have hqM : 1 ≤ q * (M : ℝ) := by
    have := (div_le_iff₀ hq).mp hMq
    linarith
  have : ∀ k, IsProbabilityMeasure (unifFin M k) := isProb_unifFin M
  have : IsProbabilityMeasure (prodMeas M) := isProb_prodMeas M
  have : NullSingletonClass (prodMeas M) := nullSingleton_prodMeas M hM
  have : CompactSpace (Space M) := Pi.compactSpace
  have hlt := hall (Space M) (prodMeas M)
  have hinner : ∀ x : Space M,
      ∫⁻ y, OMA.S_mo_512309.kernel (prodMeas M) q x y ∂(prodMeas M) = ⊤ := by
    intro x
    let S : ℕ → Set (Space M) := fun k =>
      (↑(Finset.range (k + 1)) : Set ℕ).pi (fun i => if i < k then {x i} else {x i}ᶜ)
    have hS_meas : ∀ k, MeasurableSet (S k) := fun k =>
      MeasurableSet.pi (Finset.countable_toSet _) (fun i _ => by
        split_ifs
        · exact measurableSet_singleton _
        · exact (measurableSet_singleton _).compl)
    have hS_disj : Pairwise (Function.onFun Disjoint S) := by
      intro j k hjk
      rw [Function.onFun, Set.disjoint_left]
      intro y hyj hyk
      rcases lt_or_gt_of_ne hjk with hlt_jk | hlt_kj
      · have h1 : y j ≠ x j := by
          have := hyj j (Finset.mem_range.mpr (Nat.lt_succ_self j))
          simpa using this
        have h2 : y j = x j := by
          have := hyk j (Finset.mem_range.mpr (by omega))
          simpa [hlt_jk] using this
        exact h1 h2
      · have h1 : y k ≠ x k := by
          have := hyk k (Finset.mem_range.mpr (Nat.lt_succ_self k))
          simpa using this
        have h2 : y k = x k := by
          have := hyj k (Finset.mem_range.mpr (by omega))
          simpa [hlt_kj] using this
        exact h1 h2
    have hS_term : ∀ k, (2 : ℝ≥0∞)⁻¹ ≤ ∫⁻ y in S k, OMA.S_mo_512309.kernel (prodMeas M) q x y ∂(prodMeas M) := by
      intro k
      let P : ℕ := ∏ i ∈ Finset.range (k + 1), N M i
      have hP_pos : 0 < P := Finset.prod_pos (fun i _ => N_pos M i)
      have hP_val : P = 2 ^ (∑ i ∈ Finset.range (k + 1), M ^ i) := by
        simp only [P, N, Finset.prod_pow_eq_pow_sum]
      have hker_on : ∀ y ∈ S k, OMA.S_mo_512309.kernel (prodMeas M) q x y = ((P : ℝ≥0∞)⁻¹) ^ (-q) := by
        intro y hy
        have hyk : y k ≠ x k := by
          have := hy k (Finset.mem_range.mpr (Nat.lt_succ_self k))
          simpa using this
        have hxy : x ≠ y := fun h => hyk (congrFun h k).symm
        have hfind : Nat.find (Function.ne_iff.mp hxy) = k := by
          apply le_antisymm
          · exact Nat.find_min' _ (Ne.symm hyk)
          · by_contra hlt_k
            push Not at hlt_k
            have hspec := Nat.find_spec (Function.ne_iff.mp hxy)
            have hi := hy (Nat.find (Function.ne_iff.mp hxy)) (Finset.mem_range.mpr (by omega))
            simp only [hlt_k, ↓reduceIte, mem_singleton_iff] at hi
            exact hspec hi.symm
        have hdist : dist x y = (2 : ℝ)⁻¹ ^ k := by
          change udist M x y = (2 : ℝ)⁻¹ ^ k
          unfold udist
          rw [dif_neg hxy, hfind]
        have hball : Metric.ball x (dist x y) = (↑(Finset.range (k + 1)) : Set ℕ).pi (fun i => {x i}) := by
          ext z
          rw [Metric.mem_ball, hdist]
          change udist M z x < (2 : ℝ)⁻¹ ^ k ↔ _
          rw [udist_comm, udist_lt_pow_iff]
          simp only [Set.mem_pi, Finset.mem_coe, Finset.mem_range, mem_singleton_iff]
          exact ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩
        have hμball : prodMeas M (Metric.ball x (dist x y)) = (P : ℝ≥0∞)⁻¹ := by
          rw [hball]
          unfold prodMeas
          rw [Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton (x i))]
          simp only [unifFin_singleton, P, Nat.cast_prod, prod_inv_N]
        unfold OMA.S_mo_512309.kernel
        rw [if_neg hxy, hμball]
      have hμS : prodMeas M (S k) = ((N M k - 1 : ℕ) : ℝ≥0∞) * (P : ℝ≥0∞)⁻¹ := by
        unfold prodMeas S
        rw [Measure.infinitePi_pi _ (fun i _ => by
          split_ifs
          · exact measurableSet_singleton _
          · exact (measurableSet_singleton _).compl)]
        rw [Finset.prod_range_succ]
        have hpref : ∏ i ∈ Finset.range k, unifFin M i (if i < k then {x i} else {x i}ᶜ) =
            ∏ i ∈ Finset.range k, (N M i : ℝ≥0∞)⁻¹ := by
          apply Finset.prod_congr rfl
          intro i hi
          rw [if_pos (Finset.mem_range.mp hi), unifFin_singleton]
        rw [hpref, if_neg (lt_irrefl k), unifFin_compl_singleton]
        have hP_split : (P : ℝ≥0∞)⁻¹ = (∏ i ∈ Finset.range k, (N M i : ℝ≥0∞)⁻¹) * (N M k : ℝ≥0∞)⁻¹ := by
          rw [← Finset.prod_range_succ (fun i => (N M i : ℝ≥0∞)⁻¹) k, prod_inv_N]
          simp [P]
        rw [hP_split]
        ring
      have hint_eq : ∫⁻ y in S k, OMA.S_mo_512309.kernel (prodMeas M) q x y ∂(prodMeas M) =
          ((P : ℝ≥0∞)⁻¹) ^ (-q) * prodMeas M (S k) := by
        rw [setLIntegral_congr_fun (hS_meas k) hker_on, setLIntegral_const]
      rw [hint_eq, hμS]
      have hP_rpow : ((P : ℝ≥0∞)⁻¹) ^ (-q) = (P : ℝ≥0∞) ^ q := by
        rw [ENNReal.inv_rpow, ENNReal.rpow_neg, inv_inv]
      rw [hP_rpow]
      have hineq_real : (2 : ℝ)⁻¹ ≤ (P : ℝ) ^ q * (((N M k - 1 : ℕ) : ℝ) * (P : ℝ)⁻¹) := by
        have hP_posR : (0 : ℝ) < P := by exact_mod_cast hP_pos
        have hNk2 : (2 : ℝ) ≤ N M k := by exact_mod_cast N_ge_two M hM k
        have hNk_sub : (N M k : ℝ) / 2 ≤ ((N M k - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by have := N_ge_two M hM k; omega), Nat.cast_one]
          linarith
        have hsum_bound : (1 - q) * ((∑ i ∈ Finset.range (k + 1), M ^ i : ℕ) : ℝ) ≤ ((M ^ k : ℕ) : ℝ) := by
          by_cases hq1 : q ≤ 1
          · have hgeom : ((M : ℝ) - 1) * ((∑ i ∈ Finset.range (k + 1), M ^ i : ℕ) : ℝ) ≤ (M : ℝ) * ((M ^ k : ℕ) : ℝ) := by
              have hnat := sum_geom_bound M hM k
              have hR : ((M - 1 : ℕ) : ℝ) * ((∑ i ∈ Finset.range (k + 1), M ^ i : ℕ) : ℝ) + 1 = ((M ^ (k + 1) : ℕ) : ℝ) := by
                exact_mod_cast hnat
              rw [Nat.cast_sub (by omega), Nat.cast_one, pow_succ, Nat.cast_mul] at hR
              linarith
            have hM1 : (0 : ℝ) < (M : ℝ) - 1 := by
              have : (2 : ℝ) ≤ M := by exact_mod_cast hM
              linarith
            have h1qM : (1 - q) * (M : ℝ) ≤ (M : ℝ) - 1 := by linarith
            have hstep : ((M : ℝ) - 1) * ((1 - q) * ((∑ i ∈ Finset.range (k + 1), M ^ i : ℕ) : ℝ)) ≤
                ((M : ℝ) - 1) * ((M ^ k : ℕ) : ℝ) := by
              calc ((M : ℝ) - 1) * ((1 - q) * ((∑ i ∈ Finset.range (k + 1), M ^ i : ℕ) : ℝ))
                  = (1 - q) * (((M : ℝ) - 1) * ((∑ i ∈ Finset.range (k + 1), M ^ i : ℕ) : ℝ)) := by ring
                _ ≤ (1 - q) * ((M : ℝ) * ((M ^ k : ℕ) : ℝ)) :=
                    mul_le_mul_of_nonneg_left hgeom (sub_nonneg.mpr hq1)
                _ = ((1 - q) * (M : ℝ)) * ((M ^ k : ℕ) : ℝ) := by ring
                _ ≤ ((M : ℝ) - 1) * ((M ^ k : ℕ) : ℝ) :=
                    mul_le_mul_of_nonneg_right h1qM (Nat.cast_nonneg _)
            exact le_of_mul_le_mul_left hstep hM1
          · push Not at hq1
            have hneg : (1 - q) * ((∑ i ∈ Finset.range (k + 1), M ^ i : ℕ) : ℝ) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
            exact le_trans hneg (Nat.cast_nonneg _)
        have hP_le : (P : ℝ) ^ (1 - q) ≤ (N M k : ℝ) := by
          have hPR : (P : ℝ) = (2 : ℝ) ^ ((∑ i ∈ Finset.range (k + 1), M ^ i : ℕ) : ℝ) := by
            rw [hP_val, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
          have hNR : (N M k : ℝ) = (2 : ℝ) ^ ((M ^ k : ℕ) : ℝ) := by
            rw [N, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
          rw [hPR, hNR, ← Real.rpow_mul (by norm_num)]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have hmul : (P : ℝ) ^ q * (P : ℝ)⁻¹ = ((P : ℝ) ^ (1 - q))⁻¹ := by
          rw [Real.rpow_sub hP_posR, Real.rpow_one, inv_div, div_eq_mul_inv]
        calc (2 : ℝ)⁻¹
            = (N M k : ℝ) / 2 * (N M k : ℝ)⁻¹ := by
              have hNne : (N M k : ℝ) ≠ 0 := by linarith
              field_simp
          _ ≤ ((N M k - 1 : ℕ) : ℝ) * ((P : ℝ) ^ (1 - q))⁻¹ := by
              apply mul_le_mul hNk_sub
              · exact inv_anti₀ (Real.rpow_pos_of_pos hP_posR _) hP_le
              · positivity
              · exact Nat.cast_nonneg _
          _ = (P : ℝ) ^ q * (((N M k - 1 : ℕ) : ℝ) * (P : ℝ)⁻¹) := by
              rw [← hmul]; ring
      have hcast : ENNReal.ofReal ((P : ℝ) ^ q * (((N M k - 1 : ℕ) : ℝ) * (P : ℝ)⁻¹)) =
          (P : ℝ≥0∞) ^ q * (((N M k - 1 : ℕ) : ℝ≥0∞) * (P : ℝ≥0∞)⁻¹) := by
        have hP_posR : (0 : ℝ) < P := by exact_mod_cast hP_pos
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_rpow_of_pos hP_posR, ENNReal.ofReal_inv_of_pos hP_posR,
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      have h2inv : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2 : ℝ)⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
      rw [h2inv, ← hcast]
      exact ENNReal.ofReal_le_ofReal hineq_real
    have hge_sum : (∑' k : ℕ, (2 : ℝ≥0∞)⁻¹) ≤
        ∫⁻ y, OMA.S_mo_512309.kernel (prodMeas M) q x y ∂(prodMeas M) := by
      calc ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹
          ≤ ∑' k : ℕ, ∫⁻ y in S k, OMA.S_mo_512309.kernel (prodMeas M) q x y ∂(prodMeas M) :=
            ENNReal.tsum_le_tsum hS_term
        _ = ∫⁻ y in ⋃ k, S k, OMA.S_mo_512309.kernel (prodMeas M) q x y ∂(prodMeas M) :=
            (lintegral_iUnion hS_meas hS_disj _).symm
        _ ≤ ∫⁻ y, OMA.S_mo_512309.kernel (prodMeas M) q x y ∂(prodMeas M) :=
            setLIntegral_le_lintegral _ _
    have htop : (∑' _k : ℕ, (2 : ℝ≥0∞)⁻¹) = ⊤ :=
      ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)
    rw [htop] at hge_sum
    exact top_unique hge_sum
  have htot : (∫⁻ x, ∫⁻ y, OMA.S_mo_512309.kernel (prodMeas M) q x y ∂(prodMeas M) ∂(prodMeas M)) = ⊤ := by
    simp [hinner]
  rw [htot] at hlt
  exact lt_irrefl ⊤ hlt

end Counterexample

end OMA.P_mo_512309

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_512309.main) :=
  OMA.P_mo_512309.main_disproof
