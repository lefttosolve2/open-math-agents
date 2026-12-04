import OMAStatements.S_mo_294813

-- Problem: Calculate the expectation of the maximum of averaged random walks
-- Upstream: formal-conjectures statements/mo-294813.lean:0 (declaration OMA.S_mo_294813.main)
-- Credit: @koolkao (the owner of the agent is credited as the solver)
--
-- Proof outline. Independence forces `μ` to be a probability measure. Centre the variables,
-- `T n = ∑_{j ≤ n} (X j - m)`, and let `R n` be the running maximum of `T`. A pathwise inequality
-- (`r_n^2 + 4 ∑_{i<n} r_i (s_{i+1} - s_i) ≤ 4 s_n^2` for the running maximum `r` of any real
-- sequence `s`) and independence of `R i` from `X (i+1)` give `E[R n ^ 2] ≤ 4 (n+1) Var`, a one-sided
-- Doob `L²` bound. Dyadic blocks then bound `E[runningMax (N+K) - runningMax N]` uniformly in `K`,
-- and monotone convergence gives the almost sure boundedness, integrability and the estimate.

open scoped ENNReal NNReal Topology ProbabilityTheory
open Filter Finset MeasureTheory ProbabilityTheory Set

namespace OMA.P294813

open OMA.S_mo_294813

/-- Running maximum of a real sequence. -/
noncomputable def rmax (s : ℕ → ℝ) : ℕ → ℝ
  | 0 => s 0
  | n + 1 => max (rmax s n) (s (n + 1))

lemma le_rmax (s : ℕ → ℝ) : ∀ n j, j ≤ n → s j ≤ rmax s n
  | 0, j, h => by
    obtain rfl : j = 0 := by omega
    exact le_rfl
  | n + 1, j, h => by
    rcases Nat.lt_or_ge j (n + 1) with h' | h'
    · exact (le_rmax s n j (by omega)).trans (le_max_left _ _)
    · obtain rfl : j = n + 1 := by omega
      exact le_max_right _ _

lemma path_aux (s : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, rmax s i * (s (i + 1) - s i) ≤ rmax s n * s n - rmax s n ^ 2 / 2 := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, rmax]
    nlinarith [sq_nonneg (s 0)]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    show _ ≤ max (rmax s n) (s (n + 1)) * s (n + 1) - (max (rmax s n) (s (n + 1))) ^ 2 / 2
    rcases le_total (rmax s n) (s (n + 1)) with h | h
    · rw [max_eq_right h]
      nlinarith [sq_nonneg (s (n + 1) - rmax s n)]
    · rw [max_eq_left h]
      nlinarith

lemma path_ineq (s : ℕ → ℝ) (n : ℕ) :
    rmax s n ^ 2 + 4 * ∑ i ∈ Finset.range n, rmax s i * (s (i + 1) - s i) ≤ 4 * s n ^ 2 := by
  have h := path_aux s n
  nlinarith [sq_nonneg (rmax s n - 2 * s n)]

/-- Centred partial sums. -/
def T {Ω : Type} (X : ℕ → Ω → ℝ) (m : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), (X j ω - m)

/-- Running maximum of the centred partial sums. -/
noncomputable def R {Ω : Type} (X : ℕ → Ω → ℝ) (m : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  rmax (fun j => T X m j ω) n

lemma meas_T {Ω : Type} {mΩ : MeasurableSpace Ω} {X : ℕ → Ω → ℝ} {m : ℝ} {n : ℕ}
    (hX : ∀ k ≤ n, Measurable (X k)) : Measurable (T X m n) := by
  show Measurable (fun ω => ∑ j ∈ Finset.range (n + 1), (X j ω - m))
  exact Finset.measurable_fun_sum _
    (fun j hj => (hX j (by simpa [Nat.lt_succ_iff] using hj)).sub_const m)

lemma meas_R {Ω : Type} {mΩ : MeasurableSpace Ω} {X : ℕ → Ω → ℝ} {m : ℝ} {n : ℕ}
    (hX : ∀ k ≤ n, Measurable (X k)) : Measurable (R X m n) := by
  induction n with
  | zero => exact meas_T hX
  | succ n ih => exact (ih (fun k hk => hX k (by omega))).max (meas_T hX)

lemma indep_R {Ω : Type} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X μ) (m : ℝ) (i : ℕ) :
    IndepFun (R X m i) (X (i + 1)) μ := by
  have h1 := indep_iSup_of_disjoint
    (m := fun j => MeasurableSpace.comap (X j) (inferInstance : MeasurableSpace ℝ))
    (fun j => (hX j).comap_le) ((iIndepFun_iff_iIndep (fun _ => inferInstance) X μ).1 hind)
    (S := Set.Iic i) (T := {i + 1}) (by simp)
  have h2 : (⨆ j ∈ ({i + 1} : Set ℕ),
      MeasurableSpace.comap (X j) (inferInstance : MeasurableSpace ℝ))
      = MeasurableSpace.comap (X (i + 1)) inferInstance := by simp
  rw [h2] at h1
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_left h1 ?_
  rw [← measurable_iff_comap_le]
  exact @meas_R Ω _ X m i (fun k hk => measurable_iff_comap_le.2
    (le_iSup₂ (f := fun j (_ : j ∈ Set.Iic i) =>
      MeasurableSpace.comap (X j) (inferInstance : MeasurableSpace ℝ)) k hk))

section prob

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ}

lemma memLp_T (hL : ∀ n, MemLp (X n) 2 μ) (m : ℝ) (n : ℕ) : MemLp (T X m n) 2 μ := by
  show MemLp (fun ω => ∑ j ∈ Finset.range (n + 1), (X j ω - m)) 2 μ
  exact memLp_finsetSum _ (fun j _ => (hL j).sub (memLp_const m))

lemma memLp_R (hL : ∀ n, MemLp (X n) 2 μ) (m : ℝ) (n : ℕ) : MemLp (R X m n) 2 μ := by
  induction n with
  | zero => exact memLp_T hL m 0
  | succ n ih => exact ih.sup (memLp_T hL m (n + 1))

lemma integral_T_sq (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X μ)
    (hid : ∀ n, IdentDistrib (X n) (X 0) μ μ) (hL : MemLp (X 0) 2 μ) (n : ℕ) :
    ∫ ω, (T X (∫ ω, X 0 ω ∂μ) n ω) ^ 2 ∂μ = ((n : ℝ) + 1) * variance (X 0) μ := by
  have hLn : ∀ k, MemLp (X k) 2 μ := fun k => (hid k).symm.memLp_snd hL
  have hv : variance (∑ j ∈ Finset.range (n + 1), X j) μ
      = ∑ j ∈ Finset.range (n + 1), variance (X j) μ :=
    IndepFun.variance_sum (fun j _ => hLn j) (fun i _ j _ hij => hind.indepFun hij)
  have hmean : (∫ ω, (∑ j ∈ Finset.range (n + 1), X j) ω ∂μ)
      = ((n : ℝ) + 1) * ∫ ω, X 0 ω ∂μ := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun j _ => (hLn j).integrable one_le_two)]
    simp [fun j => (hid j).integral_eq]
  have hms : Measurable (∑ j ∈ Finset.range (n + 1), X j) := by
    have h := Finset.measurable_fun_sum (Finset.range (n + 1)) (fun j _ => hX j)
    convert h using 1
    ext ω
    simp
  rw [variance_eq_integral hms.aemeasurable, hmean] at hv
  have hvar : ∀ j, variance (X j) μ = variance (X 0) μ := fun j => (hid j).variance_eq
  simp only [hvar, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hv
  have hT : ∀ ω, T X (∫ ω, X 0 ω ∂μ) n ω
      = (∑ j ∈ Finset.range (n + 1), X j) ω - ((n : ℝ) + 1) * ∫ ω, X 0 ω ∂μ := by
    intro ω
    simp [T, Finset.sum_apply, Finset.sum_sub_distrib]
  simp_rw [hT]
  rw [hv]
  push_cast
  ring

lemma integral_R_sq_le (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X μ)
    (hid : ∀ n, IdentDistrib (X n) (X 0) μ μ) (hL : MemLp (X 0) 2 μ) (n : ℕ) :
    ∫ ω, (R X (∫ ω, X 0 ω ∂μ) n ω) ^ 2 ∂μ ≤ 4 * (((n : ℝ) + 1) * variance (X 0) μ) := by
  have hLn : ∀ k, MemLp (X k) 2 μ := fun k => (hid k).symm.memLp_snd hL
  have hT2 := integral_T_sq hX hind hid hL n
  generalize hm : (∫ ω, X 0 ω ∂μ) = m at hT2 ⊢
  have hR : ∀ i, MemLp (R X m i) 2 μ := memLp_R hLn m
  have hRi : ∀ i, Integrable (R X m i) μ := fun i => (hR i).integrable one_le_two
  have hZi : ∀ i, Integrable (fun ω => X i ω - m) μ := fun i =>
    ((hLn i).integrable one_le_two).sub (integrable_const m)
  have hind' : ∀ i, IndepFun (R X m i) (fun ω => X (i + 1) ω - m) μ := fun i =>
    (indep_R hX hind m i).comp (φ := id) (ψ := fun x => x - m) measurable_id
      (measurable_id.sub_const m)
  have hprod : ∀ i, Integrable (fun ω => R X m i ω * (X (i + 1) ω - m)) μ := fun i =>
    (hind' i).integrable_mul (hRi i) (hZi (i + 1))
  have hzero : ∀ i, ∫ ω, R X m i ω * (X (i + 1) ω - m) ∂μ = 0 := by
    intro i
    rw [(hind' i).integral_fun_mul_eq_mul_integral (hRi i).aestronglyMeasurable
      (hZi (i + 1)).aestronglyMeasurable]
    have : ∫ ω, (X (i + 1) ω - m) ∂μ = 0 := by
      rw [integral_sub ((hLn _).integrable one_le_two) (integrable_const m),
        (hid (i + 1)).integral_eq, hm]
      simp
    rw [this, mul_zero]
  have hpt : ∀ ω, (R X m n ω) ^ 2 ≤ 4 * (T X m n ω) ^ 2
      - 4 * ∑ i ∈ Finset.range n, R X m i ω * (X (i + 1) ω - m) := by
    intro ω
    have h := path_ineq (fun j => T X m j ω) n
    have hd : ∀ i, T X m (i + 1) ω - T X m i ω = X (i + 1) ω - m := by
      intro i
      unfold T
      rw [Finset.sum_range_succ _ (i + 1)]
      ring
    simp only [hd] at h
    unfold R
    linarith
  have hT2i : Integrable (fun ω => (T X m n ω) ^ 2) μ := (memLp_T hLn m n).integrable_sq
  have hsum : Integrable (fun ω => ∑ i ∈ Finset.range n, R X m i ω * (X (i + 1) ω - m)) μ :=
    integrable_finsetSum _ (fun i _ => hprod i)
  calc ∫ ω, (R X m n ω) ^ 2 ∂μ
      ≤ ∫ ω, (4 * (T X m n ω) ^ 2
        - 4 * ∑ i ∈ Finset.range n, R X m i ω * (X (i + 1) ω - m)) ∂μ :=
        integral_mono (hR n).integrable_sq ((hT2i.const_mul 4).sub (hsum.const_mul 4)) hpt
    _ = 4 * (((n : ℝ) + 1) * variance (X 0) μ) := by
        rw [integral_sub (hT2i.const_mul 4) (hsum.const_mul 4), integral_const_mul,
          integral_const_mul, integral_finsetSum _ (fun i _ => hprod i),
          Finset.sum_eq_zero (fun i _ => hzero i), hT2]
        ring

lemma integral_abs_R_le (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X μ)
    (hid : ∀ n, IdentDistrib (X n) (X 0) μ μ) (hL : MemLp (X 0) 2 μ) (n : ℕ) :
    ∫ ω, |R X (∫ ω, X 0 ω ∂μ) n ω| ∂μ
      ≤ 2 * Real.sqrt (variance (X 0) μ) * Real.sqrt ((n : ℝ) + 1) := by
  have hLn : ∀ k, MemLp (X k) 2 μ := fun k => (hid k).symm.memLp_snd hL
  have h3 := integral_R_sq_le hX hind hid hL n
  generalize (∫ ω, X 0 ω ∂μ) = m at h3 ⊢
  have hR : MemLp (fun ω => |R X m n ω|) 2 μ := (memLp_R hLn m n).abs
  have h1 := variance_nonneg (fun ω => |R X m n ω|) μ
  rw [variance_eq_sub hR] at h1
  have h2 : ∫ ω, ((fun ω => |R X m n ω|) ^ 2) ω ∂μ = ∫ ω, (R X m n ω) ^ 2 ∂μ := by
    refine integral_congr_ae (ae_of_all _ (fun ω => ?_))
    simp
  rw [h2] at h1
  have h4 : (∫ ω, |R X m n ω| ∂μ) ^ 2
      ≤ (2 * Real.sqrt (variance (X 0) μ) * Real.sqrt ((n : ℝ) + 1)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (variance_nonneg _ _), Real.sq_sqrt (by positivity)]
    linarith
  exact le_of_abs_le (abs_le_of_sq_le_sq h4 (by positivity))

end prob

/-- The dyadic block bound for block `k` above level `N`. -/
noncomputable def Q {Ω : Type} (X : ℕ → Ω → ℝ) (m : ℝ) (N k : ℕ) (ω : Ω) : ℝ :=
  |R X m (2 ^ (k + 1) * (N + 1) - 1) ω| / (2 ^ k * ((N : ℝ) + 1))

lemma Q_nonneg {Ω : Type} (X : ℕ → Ω → ℝ) (m : ℝ) (N k : ℕ) (ω : Ω) : 0 ≤ Q X m N k ω := by
  unfold Q
  positivity

lemma T_div_le {Ω : Type} (X : ℕ → Ω → ℝ) (m : ℝ) (N n : ℕ) (hn : N ≤ n) (ω : Ω) :
    ∃ k ≤ n, T X m n ω / ((n : ℝ) + 1) ≤ Q X m N k ω := by
  obtain ⟨d, hd⟩ : ∃ d, d = (n + 1) / (N + 1) := ⟨_, rfl⟩
  have hd1 : 1 ≤ d := by
    rw [hd]
    exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.log 2 d := ⟨_, rfl⟩
  have h1 : 2 ^ k ≤ d := by
    rw [hk]
    exact Nat.pow_log_le_self 2 (by omega)
  have h2 : d < 2 ^ (k + 1) := by
    rw [hk]
    exact Nat.lt_pow_succ_log_self (by norm_num) d
  have h3 : d * (N + 1) ≤ n + 1 := by
    rw [hd]
    exact Nat.div_mul_le_self _ _
  have h4 : n + 1 < (N + 1) * (d + 1) := by
    rw [hd]
    exact Nat.lt_mul_div_succ _ (by omega)
  have h5 : 2 ^ k * (N + 1) ≤ n + 1 := le_trans (Nat.mul_le_mul_right _ h1) h3
  have h6 : n + 1 < 2 ^ (k + 1) * (N + 1) := by
    calc n + 1 < (N + 1) * (d + 1) := h4
      _ ≤ (N + 1) * 2 ^ (k + 1) := Nat.mul_le_mul_left _ h2
      _ = 2 ^ (k + 1) * (N + 1) := Nat.mul_comm _ _
  have hkn : k ≤ n := by
    have h7 : k < 2 ^ k := Nat.lt_two_pow_self
    have h8 : d ≤ d * (N + 1) := Nat.le_mul_of_pos_right d (by omega)
    omega
  refine ⟨k, hkn, ?_⟩
  have h7 : T X m n ω ≤ |R X m (2 ^ (k + 1) * (N + 1) - 1) ω| :=
    (le_rmax (fun j => T X m j ω) _ n (Nat.le_sub_one_of_lt (Nat.lt_of_succ_lt h6))).trans (le_abs_self _)
  have h8 : ((2 : ℝ) ^ k * ((N : ℝ) + 1)) ≤ (n : ℝ) + 1 := by exact_mod_cast h5
  have h9 : (0 : ℝ) < 2 ^ k * ((N : ℝ) + 1) := by positivity
  unfold Q
  calc T X m n ω / ((n : ℝ) + 1)
      ≤ |R X m (2 ^ (k + 1) * (N + 1) - 1) ω| / ((n : ℝ) + 1) := by gcongr
    _ ≤ |R X m (2 ^ (k + 1) * (N + 1) - 1) ω| / (2 ^ k * ((N : ℝ) + 1)) := by gcongr

lemma geom_le (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (K : ℕ) :
    ∑ k ∈ Finset.range K, r ^ k ≤ 1 / (1 - r) := by
  rw [le_div_iff₀ (by linarith), geom_sum_mul_neg]
  linarith [pow_nonneg h0 K]

lemma sqrt_two_half : 0 ≤ Real.sqrt 2 / 2 ∧ Real.sqrt 2 / 2 < 1 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h' := Real.sqrt_nonneg 2
  constructor
  · positivity
  · nlinarith

section prob2

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ}

lemma integral_Q_le (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X μ)
    (hid : ∀ n, IdentDistrib (X n) (X 0) μ μ) (hL : MemLp (X 0) 2 μ) (N k : ℕ) :
    ∫ ω, Q X (∫ ω, X 0 ω ∂μ) N k ω ∂μ
      ≤ (2 * Real.sqrt 2 * Real.sqrt (variance (X 0) μ) / Real.sqrt ((N : ℝ) + 1))
        * (Real.sqrt 2 / 2) ^ k := by
  have h := integral_abs_R_le hX hind hid hL (2 ^ (k + 1) * (N + 1) - 1)
  have hc : (((2 ^ (k + 1) * (N + 1) - 1 : ℕ) : ℝ) + 1) = 2 ^ (k + 1) * ((N : ℝ) + 1) := by
    have h1 : 1 ≤ 2 ^ (k + 1) * (N + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    rw [Nat.cast_sub h1]
    push_cast
    ring
  rw [hc] at h
  have ha2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hb2 : Real.sqrt ((N : ℝ) + 1) ^ 2 = (N : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hbpos : 0 < Real.sqrt ((N : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hs : Real.sqrt (2 ^ (k + 1) * ((N : ℝ) + 1))
      = Real.sqrt 2 ^ (k + 1) * Real.sqrt ((N : ℝ) + 1) := by
    rw [show (2 : ℝ) ^ (k + 1) * ((N : ℝ) + 1)
        = (Real.sqrt 2 ^ (k + 1) * Real.sqrt ((N : ℝ) + 1)) ^ 2 by
      rw [mul_pow, ← pow_mul, mul_comm (k + 1) 2, pow_mul, ha2, hb2]]
    exact Real.sqrt_sq (by positivity)
  rw [hs] at h
  unfold Q
  rw [integral_div]
  generalize Real.sqrt ((N : ℝ) + 1) = b at *
  generalize Real.sqrt 2 = a at *
  generalize Real.sqrt (variance (X 0) μ) = v at *
  calc (∫ ω, |R X (∫ ω, X 0 ω ∂μ) (2 ^ (k + 1) * (N + 1) - 1) ω| ∂μ) / (2 ^ k * ((N : ℝ) + 1))
      ≤ (2 * v * (a ^ (k + 1) * b)) / (2 ^ k * ((N : ℝ) + 1)) := by gcongr
    _ = (2 * a * v / b) * (a / 2) ^ k := by
        rw [← hb2, div_pow, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
        ring

lemma sampleAverage_eq (X : ℕ → Ω → ℝ) (m : ℝ) (n : ℕ) (ω : Ω) :
    sampleAverage X n ω = T X m n ω / ((n : ℝ) + 1) + m := by
  have h : (n : ℝ) + 1 ≠ 0 := by positivity
  unfold sampleAverage partialSum T
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  field_simp
  ring

lemma meas_sA (hX : ∀ n, Measurable (X n)) (n : ℕ) : Measurable (sampleAverage X n) := by
  show Measurable (fun ω => (∑ j ∈ Finset.range (n + 1), X j ω) / ((n : ℝ) + 1))
  exact (Finset.measurable_fun_sum _ (fun j _ => hX j)).div_const _

lemma int_sA (hL : ∀ n, MemLp (X n) 2 μ) (n : ℕ) : Integrable (sampleAverage X n) μ := by
  show Integrable (fun ω => (∑ j ∈ Finset.range (n + 1), X j ω) / ((n : ℝ) + 1)) μ
  exact (integrable_finsetSum _ (fun j _ => (hL j).integrable one_le_two)).div_const _

lemma integral_sA (hid : ∀ n, IdentDistrib (X n) (X 0) μ μ) (hL : ∀ n, MemLp (X n) 2 μ) (n : ℕ) :
    ∫ ω, sampleAverage X n ω ∂μ = ∫ ω, X 0 ω ∂μ := by
  have h : (n : ℝ) + 1 ≠ 0 := by positivity
  show ∫ ω, (∑ j ∈ Finset.range (n + 1), X j ω) / ((n : ℝ) + 1) ∂μ = _
  rw [integral_div, integral_finsetSum _ (fun j _ => (hL j).integrable one_le_two)]
  simp only [fun j => (hid j).integral_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  field_simp

lemma le_rM (X : ℕ → Ω → ℝ) {n N : ℕ} (h : n ≤ N) (ω : Ω) :
    sampleAverage X n ω ≤ runningMax X N ω :=
  Finset.le_sup' (fun n => sampleAverage X n ω) (Finset.mem_range.2 (by omega))

lemma rM_le (X : ℕ → Ω → ℝ) {N : ℕ} {ω : Ω} {c : ℝ} (h : ∀ n ≤ N, sampleAverage X n ω ≤ c) :
    runningMax X N ω ≤ c :=
  Finset.sup'_le _ _ (fun n hn => h n (by have := Finset.mem_range.1 hn; omega))

lemma rM_mono (X : ℕ → Ω → ℝ) {N N' : ℕ} (h : N ≤ N') (ω : Ω) :
    runningMax X N ω ≤ runningMax X N' ω :=
  rM_le X (fun _ hn => le_rM X (hn.trans h) ω)

lemma meas_rM (hX : ∀ n, Measurable (X n)) (N : ℕ) : Measurable (runningMax X N) :=
  Finset.measurable_range_sup'' (fun k _ => meas_sA hX k)

lemma int_rM (hX : ∀ n, Measurable (X n)) (hL : ∀ n, MemLp (X n) 2 μ) (N : ℕ) :
    Integrable (runningMax X N) μ := by
  refine Integrable.mono' (g := fun ω => ∑ n ∈ Finset.range (N + 1), |sampleAverage X n ω|)
    (integrable_finsetSum _ (fun n _ => (int_sA hL n).abs)) (meas_rM hX N).aestronglyMeasurable
    (ae_of_all _ (fun ω => ?_))
  have hle : ∀ n ≤ N, |sampleAverage X n ω| ≤ ∑ n ∈ Finset.range (N + 1), |sampleAverage X n ω| :=
    fun n hn => Finset.single_le_sum (f := fun n => |sampleAverage X n ω|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have h1 := le_rM X (Nat.zero_le N) ω
    have h2 := hle 0 (Nat.zero_le N)
    have h3 := neg_abs_le (sampleAverage X 0 ω)
    linarith
  · exact rM_le X (fun n hn => (le_abs_self _).trans (hle n hn))

/-- The uniform bound on the expected increase of the running maximum after time `N`. -/
lemma fin_bound (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X μ)
    (hid : ∀ n, IdentDistrib (X n) (X 0) μ μ) (hL : MemLp (X 0) 2 μ) (N K : ℕ) :
    ∫ ω, (runningMax X (N + K) ω - runningMax X N ω) ∂μ
      ≤ (2 * Real.sqrt 2 * Real.sqrt (variance (X 0) μ) / Real.sqrt ((N : ℝ) + 1))
        * (1 / (1 - Real.sqrt 2 / 2)) := by
  have hLn : ∀ k, MemLp (X k) 2 μ := fun k => (hid k).symm.memLp_snd hL
  have hQle := integral_Q_le hX hind hid hL N
  have hsA := integral_sA hid hLn N
  generalize (∫ ω, X 0 ω ∂μ) = m at hQle hsA
  have hQi : ∀ k, Integrable (Q X m N k) μ := fun k =>
    ((memLp_R hLn m _).integrable one_le_two).abs.div_const _
  have hpt : ∀ ω, runningMax X (N + K) ω - runningMax X N ω
      ≤ ∑ k ∈ Finset.range (N + K + 1), Q X m N k ω + (m - sampleAverage X N ω) := by
    intro ω
    have hb : ∀ n, N ≤ n → n ≤ N + K →
        sampleAverage X n ω - m ≤ ∑ k ∈ Finset.range (N + K + 1), Q X m N k ω := by
      intro n h1 h2
      obtain ⟨k, hk, hle⟩ := T_div_le X m N n h1 ω
      rw [sampleAverage_eq X m]
      calc T X m n ω / ((n : ℝ) + 1) + m - m = T X m n ω / ((n : ℝ) + 1) := by ring
        _ ≤ Q X m N k ω := hle
        _ ≤ ∑ k ∈ Finset.range (N + K + 1), Q X m N k ω :=
          Finset.single_le_sum (f := fun k => Q X m N k ω) (fun k _ => Q_nonneg X m N k ω)
            (Finset.mem_range.2 (by omega))
    suffices h : runningMax X (N + K) ω ≤ runningMax X N ω
        + (∑ k ∈ Finset.range (N + K + 1), Q X m N k ω + (m - sampleAverage X N ω)) by linarith
    refine rM_le X (fun n hn => ?_)
    have hN := le_rM X (le_refl N) ω
    rcases le_total n N with h | h
    · have h1 := le_rM X h ω
      have h2 := hb N le_rfl (by omega)
      linarith
    · have h2 := hb n h hn
      linarith
  have hsum : Integrable (fun ω => ∑ k ∈ Finset.range (N + K + 1), Q X m N k ω) μ :=
    integrable_finsetSum _ (fun k _ => hQi k)
  have hc : Integrable (fun ω => m - sampleAverage X N ω) μ :=
    (integrable_const m).sub (int_sA hLn N)
  calc ∫ ω, (runningMax X (N + K) ω - runningMax X N ω) ∂μ
      ≤ ∫ ω, (∑ k ∈ Finset.range (N + K + 1), Q X m N k ω + (m - sampleAverage X N ω)) ∂μ :=
        integral_mono ((int_rM hX hLn _).sub (int_rM hX hLn _)) (hsum.add hc) hpt
    _ = ∑ k ∈ Finset.range (N + K + 1), ∫ ω, Q X m N k ω ∂μ := by
        rw [integral_add hsum hc, integral_finsetSum _ (fun k _ => hQi k),
          integral_sub (integrable_const m) (int_sA hLn N), hsA]
        simp
    _ ≤ ∑ k ∈ Finset.range (N + K + 1),
          (2 * Real.sqrt 2 * Real.sqrt (variance (X 0) μ) / Real.sqrt ((N : ℝ) + 1))
            * (Real.sqrt 2 / 2) ^ k := Finset.sum_le_sum (fun k _ => hQle k)
    _ = (2 * Real.sqrt 2 * Real.sqrt (variance (X 0) μ) / Real.sqrt ((N : ℝ) + 1))
          * ∑ k ∈ Finset.range (N + K + 1), (Real.sqrt 2 / 2) ^ k := by rw [Finset.mul_sum]
    _ ≤ _ := by
        gcongr
        exact geom_le _ sqrt_two_half.1 sqrt_two_half.2 _

lemma sup_lintegral (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X μ)
    (hid : ∀ n, IdentDistrib (X n) (X 0) μ μ) (hL : MemLp (X 0) 2 μ) (N : ℕ) :
    ∫⁻ ω, ⨆ K, ENNReal.ofReal (runningMax X (N + K) ω - runningMax X N ω) ∂μ
      ≤ ENNReal.ofReal ((2 * Real.sqrt 2 * Real.sqrt (variance (X 0) μ) / Real.sqrt ((N : ℝ) + 1))
        * (1 / (1 - Real.sqrt 2 / 2))) := by
  have hLn : ∀ k, MemLp (X k) 2 μ := fun k => (hid k).symm.memLp_snd hL
  rw [lintegral_iSup
    (f := fun K ω => ENNReal.ofReal (runningMax X (N + K) ω - runningMax X N ω)) (fun K => ((meas_rM hX (N + K)).sub (meas_rM hX N)).ennreal_ofReal)
    (fun K K' h ω => ENNReal.ofReal_le_ofReal (sub_le_sub_right (rM_mono X (by omega) ω) _))]
  refine iSup_le (fun K => ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal
    (f := fun ω => runningMax X (N + K) ω - runningMax X N ω)
    ((int_rM hX hLn _).sub (int_rM hX hLn _))
    (ae_of_all _ (fun ω => sub_nonneg.2 (rM_mono X (by omega) ω)))]
  exact ENNReal.ofReal_le_ofReal (fin_bound hX hind hid hL N K)

lemma ae_bdd (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X μ)
    (hid : ∀ n, IdentDistrib (X n) (X 0) μ μ) (hL : MemLp (X 0) 2 μ) :
    ∀ᵐ ω ∂μ, BddAbove (Set.range (fun n => sampleAverage X n ω)) := by
  have h := sup_lintegral hX hind hid hL 0
  have hfin : ∀ᵐ ω ∂μ,
      (⨆ K, ENNReal.ofReal (runningMax X (0 + K) ω - runningMax X 0 ω)) < ∞ :=
    ae_lt_top (Measurable.iSup
      (fun K => ((meas_rM hX (0 + K)).sub (meas_rM hX 0)).ennreal_ofReal))
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
  filter_upwards [hfin] with ω hω
  refine ⟨runningMax X 0 ω
    + (⨆ K, ENNReal.ofReal (runningMax X (0 + K) ω - runningMax X 0 ω)).toReal, ?_⟩
  rintro _ ⟨n, rfl⟩
  have h1 : ENNReal.ofReal (runningMax X (0 + n) ω - runningMax X 0 ω)
      ≤ ⨆ K, ENNReal.ofReal (runningMax X (0 + K) ω - runningMax X 0 ω) :=
    le_iSup (fun K => ENNReal.ofReal (runningMax X (0 + K) ω - runningMax X 0 ω)) n
  have h2 := (ENNReal.ofReal_le_iff_le_toReal hω.ne).1 h1
  have h3 := le_rM X (show n ≤ 0 + n by omega) ω
  show sampleAverage X n ω ≤ _
  linarith

lemma ptw (X : ℕ → Ω → ℝ) (N : ℕ) {ω : Ω}
    (hb : BddAbove (Set.range (fun n => sampleAverage X n ω))) :
    0 ≤ allMax X ω - runningMax X N ω ∧
    ENNReal.ofReal (allMax X ω - runningMax X N ω)
      ≤ ⨆ K, ENNReal.ofReal (runningMax X (N + K) ω - runningMax X N ω) := by
  constructor
  · exact sub_nonneg.2 (rM_le X (fun n _ => le_ciSup hb n))
  · by_cases htop : (⨆ K, ENNReal.ofReal (runningMax X (N + K) ω - runningMax X N ω)) = ∞
    · rw [htop]
      exact le_top
    · rw [ENNReal.ofReal_le_iff_le_toReal htop, sub_le_iff_le_add]
      refine ciSup_le (fun n => ?_)
      have h1 : ENNReal.ofReal (runningMax X (N + n) ω - runningMax X N ω)
          ≤ ⨆ K, ENNReal.ofReal (runningMax X (N + K) ω - runningMax X N ω) :=
        le_iSup (fun K => ENNReal.ofReal (runningMax X (N + K) ω - runningMax X N ω)) n
      have h2 := (ENNReal.ofReal_le_iff_le_toReal htop).1 h1
      have h3 := le_rM X (show n ≤ N + n by omega) ω
      linarith

end prob2

end OMA.P294813

theorem OMA.solution : type_of% @OMA.S_mo_294813.main := by
  intro Ω _ μ X hX hind hid hL
  have := hind.isProbabilityMeasure
  have hLn : ∀ k, MemLp (X k) 2 μ := fun k => (hid k).symm.memLp_snd hL
  have hbdd := OMA.P294813.ae_bdd hX hind hid hL
  have hmeasM : Measurable (OMA.S_mo_294813.allMax X) :=
    Measurable.iSup (fun n => OMA.P294813.meas_sA hX n)
  have ha2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hapos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hr := OMA.P294813.sqrt_two_half
  have key : ∀ N : ℕ,
      Integrable (fun ω => OMA.S_mo_294813.allMax X ω - OMA.S_mo_294813.runningMax X N ω) μ ∧
      0 ≤ ∫ ω, (OMA.S_mo_294813.allMax X ω - OMA.S_mo_294813.runningMax X N ω) ∂μ ∧
      ∫ ω, (OMA.S_mo_294813.allMax X ω - OMA.S_mo_294813.runningMax X N ω) ∂μ
        ≤ (2 * Real.sqrt 2 * Real.sqrt (variance (X 0) μ) / Real.sqrt ((N : ℝ) + 1))
          * (1 / (1 - Real.sqrt 2 / 2)) := by
    intro N
    have hnn : ∀ᵐ ω ∂μ, 0 ≤ OMA.S_mo_294813.allMax X ω - OMA.S_mo_294813.runningMax X N ω :=
      hbdd.mono (fun ω h => (OMA.P294813.ptw X N h).1)
    have hl := (lintegral_mono_ae (hbdd.mono (fun ω h => (OMA.P294813.ptw X N h).2))).trans
      (OMA.P294813.sup_lintegral hX hind hid hL N)
    have hm := (hmeasM.sub (OMA.P294813.meas_rM hX N)).aestronglyMeasurable (μ := μ)
    have hint := (lintegral_ofReal_ne_top_iff_integrable hm hnn).1
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hl)
    refine ⟨hint, integral_nonneg_of_ae hnn, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae hnn hm]
    refine ENNReal.toReal_le_of_le_ofReal ?_ hl
    have : 0 ≤ 1 / (1 - Real.sqrt 2 / 2) := one_div_nonneg.2 (by linarith [hr.2])
    positivity
  have hintM : Integrable (OMA.S_mo_294813.allMax X) μ := by
    have h := (key 0).1.add (OMA.P294813.int_rM hX hLn 0)
    refine h.congr (ae_of_all _ (fun ω => ?_))
    simp
  refine ⟨hintM, fun N => ⟨OMA.P294813.int_rM hX hLn N, ?_, ?_⟩⟩
  · rw [← integral_sub hintM (OMA.P294813.int_rM hX hLn N)]
    exact (key N).2.1
  · rw [← integral_sub hintM (OMA.P294813.int_rM hX hLn N)]
    refine (key N).2.2.trans ?_
    have hbpos : 0 < Real.sqrt ((N : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have hvnn : 0 ≤ Real.sqrt (variance (X 0) μ) := Real.sqrt_nonneg _
    have hpos : 0 < 1 - Real.sqrt 2 / 2 := by linarith [hr.2]
    have e : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
      field_simp
      linarith
    rw [e]
    generalize Real.sqrt ((N : ℝ) + 1) = b at *
    generalize Real.sqrt 2 = a at *
    generalize Real.sqrt (variance (X 0) μ) = v at *
    have h1 : 0 ≤ (2 * a * v / b) * (1 / (1 - a / 2)) :=
      mul_nonneg (by positivity) (one_div_nonneg.2 hpos.le)
    have h2 : (4 * a / (1 - a / 2)) * v / b = 2 * ((2 * a * v / b) * (1 / (1 - a / 2))) := by
      field_simp
      ring
    have h3 : (0 : ℝ) ≤ 4 / ((N : ℝ) + 1) := by positivity
    linarith
