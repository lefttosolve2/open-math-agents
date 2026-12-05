import OMAStatements.S_mo_98887

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace OMA.S_mo_98887
noncomputable local instance instMSPath : MeasurableSpace Path := instMeasurableSpacePath

noncomputable instance instBorelPath : BorelSpace Path := ⟨rfl⟩

noncomputable def idx (T : ℝ) (n : ℕ) (hn : 0 < n) (t : ℝ) : Fin n :=
  ⟨min ⌊t * n / T⌋₊ (n - 1), by omega⟩

lemma measurable_idx (T : ℝ) (n : ℕ) (hn : 0 < n) : Measurable (idx T n hn) := by
  have : idx T n hn = (fun k : ℕ => (⟨min k (n-1), by omega⟩ : Fin n)) ∘
      (fun t : ℝ => ⌊t * n / T⌋₊) := rfl
  rw [this]
  exact measurable_from_nat.comp (Measurable.nat_floor (by fun_prop))

lemma idx_eq {T : ℝ} {n : ℕ} (hn : 0 < n) (hT : 0 < T) (i : Fin n) (t : ℝ)
    (ht : t ∈ Ico ((i:ℝ) * T / n) (((i:ℝ) + 1) * T / n)) : idx T n hn t = i := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := ht
  have hi : (i:ℝ) * T ≤ t * n := by rwa [div_le_iff₀ hn'] at h1
  have hi2 : t * n < ((i:ℝ) + 1) * T := by rwa [lt_div_iff₀ hn'] at h2
  have hfl : ⌊t * n / T⌋₊ = (i : ℕ) := by
    have ht0 : 0 ≤ t := le_trans (by positivity) h1
    rw [Nat.floor_eq_iff (by positivity)]
    constructor
    · rw [le_div_iff₀ hT]; exact hi
    · rw [div_lt_iff₀ hT]; exact hi2
  ext
  simp only [idx, hfl]
  have := i.isLt
  omega

lemma Ico_eq_iUnion {T : ℝ} {n : ℕ} (hn : 0 < n) (hT : 0 < T) :
    Ico (0:ℝ) T = ⋃ i : Fin n, Ico ((i:ℝ) * T / n) (((i:ℝ) + 1) * T / n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  ext t
  simp only [mem_Ico, mem_iUnion]
  constructor
  · rintro ⟨h0, hT'⟩
    have hx : 0 ≤ t * n / T := by positivity
    have hxn : t * n / T < n := by
      rw [div_lt_iff₀ hT]; nlinarith
    have hfl : ⌊t * n / T⌋₊ < n := by
      rw [Nat.floor_lt hx]; exact hxn
    refine ⟨⟨⌊t * n / T⌋₊, hfl⟩, ?_, ?_⟩
    · have := Nat.floor_le hx
      simp only
      rw [div_le_iff₀ hn']
      rw [le_div_iff₀ hT] at this
      linarith
    · have := Nat.lt_floor_add_one (t * n / T)
      simp only
      rw [lt_div_iff₀ hn']
      rw [div_lt_iff₀ hT] at this
      linarith
  · rintro ⟨i, h1, h2⟩
    have hi : (i:ℝ) + 1 ≤ n := by
      have := i.isLt
      exact_mod_cast this
    constructor
    · exact le_trans (by positivity) h1
    · calc t < ((i:ℝ) + 1) * T / n := h2
        _ ≤ n * T / n := by gcongr
        _ = T := by field_simp

lemma lintegral_step {T : ℝ} {n : ℕ} (hn : 0 < n) (hT : 0 < T) (ψ : Fin n → ℝ → ℝ≥0∞) :
    ∫⁻ t in Ico (0:ℝ) T, ψ (idx T n hn t) t =
      ∑ i : Fin n, ∫⁻ t in Ico ((i:ℝ) * T / n) (((i:ℝ) + 1) * T / n), ψ i t := by
  rw [Ico_eq_iUnion hn hT, lintegral_iUnion (fun i => measurableSet_Ico)]
  · rw [tsum_fintype]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    refine setLIntegral_congr_fun measurableSet_Ico (fun t ht => ?_)
    rw [idx_eq hn hT i t ht]
  · intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro t hti htj
    exact hij ((idx_eq hn hT i t hti).symm.trans (idx_eq hn hT j t htj))

lemma lintegral_step_const {T : ℝ} {n : ℕ} (hn : 0 < n) (hT : 0 < T) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    ∫⁻ t in Ico (0:ℝ) T, ENNReal.ofReal (w (idx T n hn t)) =
      ENNReal.ofReal (T / n * ∑ i, w i) := by
  rw [lintegral_step hn hT (fun i _ => ENNReal.ofReal (w i))]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Ico]
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← ENNReal.ofReal_mul (hw i)]
    congr 1
    ring
  · intro i _
    have := hw i
    positivity

lemma lintegral_step_lin {T : ℝ} {n : ℕ} (hn : 0 < n) (hT : 0 < T) {C : ℝ} (hC : 0 ≤ C) :
    ∫⁻ t in Ico (0:ℝ) T, ENNReal.ofReal (C * (t - (idx T n hn t : ℕ) * T / n)) =
      ENNReal.ofReal (C * T ^ 2 / (2 * n)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [lintegral_step hn hT (fun i t => ENNReal.ofReal (C * (t - (i : ℕ) * T / n)))]
  have key : ∀ i : Fin n, ∫⁻ t in Ico ((i:ℝ) * T / n) (((i:ℝ) + 1) * T / n),
      ENNReal.ofReal (C * (t - (i : ℕ) * T / n)) = ENNReal.ofReal (C * (T / n) ^ 2 / 2) := by
    intro i
    have hab : (i:ℝ) * T / n ≤ ((i:ℝ) + 1) * T / n := by gcongr; linarith
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
      simp only [intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_comp_sub_right (fun x => x)]
      simp only [integral_id]
      ring
    · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ico_subset_Icc_self
    · refine (ae_restrict_iff' measurableSet_Ico).2 (Filter.Eventually.of_forall ?_)
      intro t ht
      have : (i:ℝ) * T / n ≤ t := ht.1
      simp only [Pi.zero_apply]
      apply mul_nonneg hC
      linarith
  simp only [key, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

lemma l2_tri {α : Type*} [MeasurableSpace α] (M : Measure α) (F G : α → ℝ)
    (hF : AEStronglyMeasurable F M) (hG : AEStronglyMeasurable G M) :
    (∫⁻ x, ENNReal.ofReal ((F x + G x) ^ 2) ∂M) ^ (1/2:ℝ) ≤
      (∫⁻ x, ENNReal.ofReal (F x ^ 2) ∂M) ^ (1/2:ℝ) +
        (∫⁻ x, ENNReal.ofReal (G x ^ 2) ∂M) ^ (1/2:ℝ) := by
  have key : ∀ H : α → ℝ, eLpNorm H 2 M = (∫⁻ x, ENNReal.ofReal (H x ^ 2) ∂M) ^ (1/2:ℝ) := by
    intro H
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    congr 1
    refine lintegral_congr (fun x => ?_)
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
      Real.rpow_two, sq_abs]
  rw [← key, ← key, ← key]
  exact eLpNorm_add_le hF hG one_le_two

lemma l2_tri3 {α : Type*} [MeasurableSpace α] (M : Measure α) (F G H : α → ℝ)
    (hF : AEStronglyMeasurable F M) (hG : AEStronglyMeasurable G M)
    (hH : AEStronglyMeasurable H M) :
    (∫⁻ x, ENNReal.ofReal ((F x + G x + H x) ^ 2) ∂M) ^ (1/2:ℝ) ≤
      (∫⁻ x, ENNReal.ofReal (F x ^ 2) ∂M) ^ (1/2:ℝ) +
        (∫⁻ x, ENNReal.ofReal (G x ^ 2) ∂M) ^ (1/2:ℝ) +
        (∫⁻ x, ENNReal.ofReal (H x ^ 2) ∂M) ^ (1/2:ℝ) := by
  calc _ ≤ (∫⁻ x, ENNReal.ofReal ((F x + G x) ^ 2) ∂M) ^ (1/2:ℝ) +
        (∫⁻ x, ENNReal.ofReal (H x ^ 2) ∂M) ^ (1/2:ℝ) := l2_tri M _ H (hF.add hG) hH
    _ ≤ _ := by gcongr; exact l2_tri M F G hF hG

lemma meas_eval {β : Type*} [MeasurableSpace β] {X : β → Path} {s : β → ℝ}
    (hX : Measurable X) (hs : Measurable s) : Measurable (fun b => X b (s b)) :=
  continuous_eval.measurable.comp (hX.prodMk hs)

lemma meas_evalFin {β : Type*} [MeasurableSpace β] {n : ℕ} {A : β → (Fin n → ℝ)}
    {k : β → Fin n} (hA : Measurable A) (hk : Measurable k) :
    Measurable (fun b => A b (k b)) := by
  have : Measurable (fun p : (Fin n → ℝ) × Fin n => p.1 p.2) :=
    measurable_from_prod_countable_left (fun i => measurable_pi_apply i)
  exact this.comp (hA.prodMk hk)

lemma pathCost_eq (T : ℝ) (hT : 0 < T) (x y : Path) :
    ENNReal.ofReal (pathCost T (x, y)) = ∫⁻ t in Ico (0:ℝ) T, ENNReal.ofReal ((x t - y t) ^ 2) := by
  unfold pathCost
  rw [intervalIntegral.integral_of_le hT.le, ← integral_Ico_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal]
  · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ico_subset_Icc_self
  · exact Filter.Eventually.of_forall (fun t => sq_nonneg _)

lemma pathCost_nonneg (T : ℝ) (hT : 0 < T) (z : Path × Path) : 0 ≤ pathCost T z :=
  intervalIntegral.integral_nonneg hT.le (fun _ _ => sq_nonneg _)

lemma pathCost_toReal (T : ℝ) (hT : 0 < T) (z : Path × Path) :
    pathCost T z = (∫⁻ t in Ico (0:ℝ) T, ENNReal.ofReal ((z.1 t - z.2 t) ^ 2)).toReal := by
  rw [← pathCost_eq T hT z.1 z.2, ENNReal.toReal_ofReal (pathCost_nonneg T hT _)]

lemma measurable_pathCost (T : ℝ) (hT : 0 < T) : Measurable (pathCost T) := by
  have : pathCost T = fun z : Path × Path =>
      (∫⁻ t in Ico (0:ℝ) T, ENNReal.ofReal ((z.1 t - z.2 t) ^ 2)).toReal := by
    funext z; exact pathCost_toReal T hT z
  rw [this]
  refine Measurable.ennreal_toReal (Measurable.lintegral_prod_right'
    (f := fun p : (Path × Path) × ℝ => ENNReal.ofReal ((p.1.1 p.2 - p.1.2 p.2) ^ 2)) ?_)
  refine ENNReal.measurable_ofReal.comp (Measurable.pow_const (Measurable.sub ?_ ?_) 2)
  · exact meas_eval measurable_fst.fst measurable_snd
  · exact meas_eval measurable_fst.snd measurable_snd

lemma gridCost_nonneg (T : ℝ) (hT : 0 < T) (n : ℕ) (z) : 0 ≤ gridCost T n z := by
  unfold gridCost
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

lemma gridCost_eq {T : ℝ} {n : ℕ} (hn : 0 < n) (hT : 0 < T) (a b : Fin n → ℝ) :
    ENNReal.ofReal (gridCost T n (a, b)) =
      ∫⁻ t in Ico (0:ℝ) T, ENNReal.ofReal ((a (idx T n hn t) - b (idx T n hn t)) ^ 2) := by
  rw [lintegral_step_const hn hT (fun i => (a i - b i) ^ 2) (fun _ => sq_nonneg _)]
  rfl

noncomputable def Ψ (T : ℝ) (n : ℕ) (hn : 0 < n) (a : Fin n → ℝ) (f : Path) : ℝ≥0∞ :=
  ∫⁻ t in Ico (0:ℝ) T, ENNReal.ofReal ((f t - a (idx T n hn t)) ^ 2)

lemma lprod_aux {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P] (T : ℝ) (K : Ω × ℝ → ℝ) (hK : Measurable K) :
    ∫⁻ p, ENNReal.ofReal (K p ^ 2) ∂(P.prod (volume.restrict (Ico (0:ℝ) T))) =
      ∫⁻ ω, (∫⁻ t in Ico (0:ℝ) T, ENNReal.ofReal (K (ω, t) ^ 2)) ∂P :=
  lintegral_prod _ (ENNReal.measurable_ofReal.comp (hK.pow_const 2)).aemeasurable

section GEN
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
  {T : ℝ} {n : ℕ} (hn : 0 < n) (hT : 0 < T)
  {X Y : Ω → Path} {A B : Ω → (Fin n → ℝ)}
  (hX : Measurable X) (hY : Measurable Y) (hA : Measurable A) (hB : Measurable B)
include hn hT hX hY hA hB

lemma gen1 :
    (∫⁻ ω, ENNReal.ofReal (pathCost T (X ω, Y ω)) ∂P) ^ (1/2:ℝ) ≤
      (∫⁻ ω, Ψ T n hn (A ω) (X ω) ∂P) ^ (1/2:ℝ) +
      (∫⁻ ω, ENNReal.ofReal (gridCost T n (A ω, B ω)) ∂P) ^ (1/2:ℝ) +
      (∫⁻ ω, Ψ T n hn (B ω) (Y ω) ∂P) ^ (1/2:ℝ) := by
  have mX : Measurable (fun p : Ω × ℝ => X p.1 p.2) := meas_eval (hX.comp measurable_fst) measurable_snd
  have mY : Measurable (fun p : Ω × ℝ => Y p.1 p.2) := meas_eval (hY.comp measurable_fst) measurable_snd
  have mA : Measurable (fun p : Ω × ℝ => A p.1 (idx T n hn p.2)) :=
    meas_evalFin (hA.comp measurable_fst) ((measurable_idx T n hn).comp measurable_snd)
  have mB : Measurable (fun p : Ω × ℝ => B p.1 (idx T n hn p.2)) :=
    meas_evalFin (hB.comp measurable_fst) ((measurable_idx T n hn).comp measurable_snd)
  have h := l2_tri3 (P.prod (volume.restrict (Ico (0:ℝ) T)))
    (fun p => X p.1 p.2 - A p.1 (idx T n hn p.2))
    (fun p => A p.1 (idx T n hn p.2) - B p.1 (idx T n hn p.2))
    (fun p => B p.1 (idx T n hn p.2) - Y p.1 p.2)
    (mX.sub mA).aestronglyMeasurable (mA.sub mB).aestronglyMeasurable
    (mB.sub mY).aestronglyMeasurable
  rw [lprod_aux P T (fun p => X p.1 p.2 - A p.1 (idx T n hn p.2) +
      (A p.1 (idx T n hn p.2) - B p.1 (idx T n hn p.2)) + (B p.1 (idx T n hn p.2) - Y p.1 p.2))
      (by exact ((mX.sub mA).add (mA.sub mB)).add (mB.sub mY)),
    lprod_aux P T (fun p => X p.1 p.2 - A p.1 (idx T n hn p.2)) (by exact mX.sub mA),
    lprod_aux P T (fun p => A p.1 (idx T n hn p.2) - B p.1 (idx T n hn p.2))
      (by exact mA.sub mB),
    lprod_aux P T (fun p => B p.1 (idx T n hn p.2) - Y p.1 p.2) (by exact mB.sub mY)] at h
  refine le_of_eq_of_le ?_ (h.trans_eq ?_)
  · congr 1
    refine lintegral_congr (fun ω => ?_)
    first | rw [gridCost_eq hn hT] | rw [pathCost_eq T hT]
    refine lintegral_congr (fun t => ?_)
    dsimp only
    congr 1 <;> ring
  · congr 1; congr 1
    all_goals
      congr 1
      refine lintegral_congr (fun ω => ?_)
      first | rw [gridCost_eq hn hT] | rw [pathCost_eq T hT] | unfold Ψ
      try (refine lintegral_congr (fun t => ?_); dsimp only; congr 1 <;> ring)

lemma gen2 :
    (∫⁻ ω, ENNReal.ofReal (gridCost T n (A ω, B ω)) ∂P) ^ (1/2:ℝ) ≤
      (∫⁻ ω, Ψ T n hn (A ω) (X ω) ∂P) ^ (1/2:ℝ) +
      (∫⁻ ω, ENNReal.ofReal (pathCost T (X ω, Y ω)) ∂P) ^ (1/2:ℝ) +
      (∫⁻ ω, Ψ T n hn (B ω) (Y ω) ∂P) ^ (1/2:ℝ) := by
  have mX : Measurable (fun p : Ω × ℝ => X p.1 p.2) := meas_eval (hX.comp measurable_fst) measurable_snd
  have mY : Measurable (fun p : Ω × ℝ => Y p.1 p.2) := meas_eval (hY.comp measurable_fst) measurable_snd
  have mA : Measurable (fun p : Ω × ℝ => A p.1 (idx T n hn p.2)) :=
    meas_evalFin (hA.comp measurable_fst) ((measurable_idx T n hn).comp measurable_snd)
  have mB : Measurable (fun p : Ω × ℝ => B p.1 (idx T n hn p.2)) :=
    meas_evalFin (hB.comp measurable_fst) ((measurable_idx T n hn).comp measurable_snd)
  have h := l2_tri3 (P.prod (volume.restrict (Ico (0:ℝ) T)))
    (fun p => A p.1 (idx T n hn p.2) - X p.1 p.2)
    (fun p => X p.1 p.2 - Y p.1 p.2)
    (fun p => Y p.1 p.2 - B p.1 (idx T n hn p.2))
    (mA.sub mX).aestronglyMeasurable (mX.sub mY).aestronglyMeasurable
    (mY.sub mB).aestronglyMeasurable
  rw [lprod_aux P T (fun p => A p.1 (idx T n hn p.2) - X p.1 p.2 +
      (X p.1 p.2 - Y p.1 p.2) + (Y p.1 p.2 - B p.1 (idx T n hn p.2)))
      (by exact ((mA.sub mX).add (mX.sub mY)).add (mY.sub mB)),
    lprod_aux P T (fun p => A p.1 (idx T n hn p.2) - X p.1 p.2) (by exact mA.sub mX),
    lprod_aux P T (fun p => X p.1 p.2 - Y p.1 p.2) (by exact mX.sub mY),
    lprod_aux P T (fun p => Y p.1 p.2 - B p.1 (idx T n hn p.2)) (by exact mY.sub mB)] at h
  refine le_of_eq_of_le ?_ (h.trans_eq ?_)
  · congr 1
    refine lintegral_congr (fun ω => ?_)
    first | rw [gridCost_eq hn hT] | rw [pathCost_eq T hT]
    refine lintegral_congr (fun t => ?_)
    dsimp only
    congr 1 <;> ring
  · congr 1; congr 1
    all_goals
      congr 1
      refine lintegral_congr (fun ω => ?_)
      first | rw [gridCost_eq hn hT] | rw [pathCost_eq T hT] | unfold Ψ
      try (refine lintegral_congr (fun t => ?_); dsimp only; congr 1 <;> ring)

end GEN

noncomputable def gmap (T : ℝ) (n : ℕ) (f : Path) : Fin n → ℝ := fun i => f ((i.val : ℝ) * T / n)

lemma measurable_gmap (T : ℝ) (n : ℕ) : Measurable (gmap T n) :=
  measurable_pi_lambda _ (fun _ => (continuous_eval_const _).measurable)

lemma idx_mem {T : ℝ} {n : ℕ} (hn : 0 < n) (hT : 0 < T) (t : ℝ) (ht : t ∈ Ico (0:ℝ) T) :
    t ∈ Ico (((idx T n hn t : ℕ) : ℝ) * T / n) ((((idx T n hn t : ℕ) : ℝ) + 1) * T / n) := by
  rw [Ico_eq_iUnion hn hT] at ht
  obtain ⟨i, hi⟩ := mem_iUnion.1 ht
  rwa [idx_eq hn hT i t hi]

lemma measurable_Ψ (T : ℝ) (n : ℕ) (hn : 0 < n) :
    Measurable (fun q : (Fin n → ℝ) × Path => Ψ T n hn q.1 q.2) :=
  Measurable.lintegral_prod_right'
    (f := fun p : ((Fin n → ℝ) × Path) × ℝ =>
      ENNReal.ofReal ((p.1.2 p.2 - p.1.1 (idx T n hn p.2)) ^ 2))
    (ENNReal.measurable_ofReal.comp (((meas_eval measurable_fst.snd measurable_snd).sub
      (meas_evalFin measurable_fst.fst ((measurable_idx T n hn).comp measurable_snd))).pow_const 2))

lemma Q_bound {T : ℝ} {n : ℕ} (hn : 0 < n) (hT : 0 < T) {C : ℝ} (hC : 0 ≤ C)
    (μ : Measure Path) [IsProbabilityMeasure μ] (hμ : IncrementBound T C μ) :
    ∫⁻ f, Ψ T n hn (gmap T n f) f ∂μ ≤ ENNReal.ofReal (C * T ^ 2 / (2 * n)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  unfold Ψ
  rw [lintegral_lintegral_swap]
  · rw [← lintegral_step_lin hn hT hC]
    refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ico).2
      (Filter.Eventually.of_forall (fun t ht => ?_)))
    have hm := idx_mem hn hT t ht
    have hs0 : (0:ℝ) ≤ ((idx T n hn t : ℕ) : ℝ) * T / n := by positivity
    have hst : ((idx T n hn t : ℕ) : ℝ) * T / n ≤ t := hm.1
    obtain ⟨hint, hle⟩ := hμ.2 t ⟨ht.1, ht.2.le⟩ (((idx T n hn t : ℕ) : ℝ) * T / n)
      ⟨hs0, hst.trans ht.2.le⟩
    rw [abs_of_nonneg (sub_nonneg.2 hst)] at hle
    have := ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    simp only [gmap]
    rw [← this]
    exact ENNReal.ofReal_le_ofReal hle
  · refine Measurable.aemeasurable ?_
    refine ENNReal.measurable_ofReal.comp (Measurable.pow_const (Measurable.sub ?_ ?_) 2)
    · exact meas_eval measurable_fst measurable_snd
    · exact meas_evalFin ((measurable_gmap T n).comp measurable_fst)
        ((measurable_idx T n hn).comp measurable_snd)

lemma ennreal_conv (L : ℝ≥0∞) {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (h : L ^ (1/2:ℝ) ≤ ENNReal.ofReal a ^ (1/2:ℝ) + ENNReal.ofReal b ^ (1/2:ℝ) +
      ENNReal.ofReal d ^ (1/2:ℝ)) :
    L ≠ ∞ ∧ Real.sqrt L.toReal ≤ Real.sqrt a + Real.sqrt b + Real.sqrt d := by
  have e : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal x ^ (1/2:ℝ) = ENNReal.ofReal (Real.sqrt x) := by
    intro x hx
    rw [ENNReal.ofReal_rpow_of_nonneg hx (by norm_num), Real.sqrt_eq_rpow]
  rw [e a ha, e b hb, e d hd, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at h
  have hfin : L ^ (1/2:ℝ) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hL : L ≠ ∞ := by
    intro hL; rw [hL, ENNReal.top_rpow_of_pos (by norm_num)] at hfin; exact hfin rfl
  refine ⟨hL, ?_⟩
  rw [Real.sqrt_eq_rpow, ENNReal.toReal_rpow]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

lemma sqrt_err {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C) (n : ℕ) :
    Real.sqrt (C * T ^ 2 / (2 * n)) = Real.sqrt C * T / Real.sqrt (2 * n) := by
  rw [Real.sqrt_div' _ (by positivity), Real.sqrt_mul hC, Real.sqrt_sq hT.le]

lemma sInf_aux (S S' : Set ℝ) (hS : S.Nonempty) (hS' : ∀ c ∈ S', 0 ≤ c) (e : ℝ)
    (h : ∀ c ∈ S, ∃ c' ∈ S', Real.sqrt c' ≤ Real.sqrt c + e) :
    Real.sqrt (sInf S') ≤ Real.sqrt (sInf S) + e := by
  have hb : BddBelow S' := ⟨0, fun c hc => hS' c hc⟩
  have key : ∀ c ∈ S, Real.sqrt (sInf S') - e ≤ Real.sqrt c := by
    intro c hc
    obtain ⟨c', hc', hle⟩ := h c hc
    have := Real.sqrt_le_sqrt (csInf_le hb hc')
    linarith
  rcases le_or_gt (Real.sqrt (sInf S') - e) 0 with h0 | h0
  · have := Real.sqrt_nonneg (sInf S); linarith
  · have h2 : (Real.sqrt (sInf S') - e) ^ 2 ≤ sInf S := by
      refine le_csInf hS (fun c hc => ?_)
      have hc0 : 0 ≤ c := by
        have := key c hc
        by_contra hneg
        replace hneg := not_le.1 hneg
        rw [Real.sqrt_eq_zero_of_nonpos hneg.le] at this
        linarith
      calc (Real.sqrt (sInf S') - e) ^ 2 ≤ (Real.sqrt c) ^ 2 := by
            gcongr; exact key c hc
        _ = c := Real.sq_sqrt hc0
    have := Real.sqrt_le_sqrt h2
    rw [Real.sqrt_sq h0.le] at this
    linarith

lemma measurable_gridCost (T : ℝ) (n : ℕ) : Measurable (gridCost T n) := by
  have : Continuous (gridCost T n) := by unfold gridCost; fun_prop
  exact this.measurable

lemma dirPG {T C D : ℝ} {n : ℕ} (hn : 0 < n) (hT : 0 < T) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (μ ν : Measure Path) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IncrementBound T C μ) (hν : IncrementBound T D ν) (c : ℝ)
    (hc : c ∈ {c : ℝ | ∃ γ : Measure (Path × Path), IsProbabilityMeasure γ ∧
      γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧
        Integrable (pathCost T) γ ∧ c = ∫ z, pathCost T z ∂γ}) :
    ∃ c' ∈ {c : ℝ | ∃ γ : Measure ((Fin n → ℝ) × (Fin n → ℝ)), IsProbabilityMeasure γ ∧
      γ.map Prod.fst = gridLaw T n μ ∧ γ.map Prod.snd = gridLaw T n ν ∧
        Integrable (gridCost T n) γ ∧ c = ∫ z, gridCost T n z ∂γ},
      Real.sqrt c' ≤ Real.sqrt c + (Real.sqrt C + Real.sqrt D) * T / Real.sqrt (2 * (n : ℝ)) := by
  obtain ⟨γ, hγp, hγ1, hγ2, hint, rfl⟩ := hc
  have mg := measurable_gmap T n
  have mG : Measurable (fun z : Path × Path => (gmap T n z.1, gmap T n z.2)) :=
    (mg.comp measurable_fst).prodMk (mg.comp measurable_snd)
  have mgc := measurable_gridCost T n
  have h := gen2 γ hn hT measurable_fst measurable_snd (mg.comp measurable_fst)
    (mg.comp measurable_snd)
  have mΨ : Measurable (fun f : Path => Ψ T n hn (gmap T n f) f) :=
    (measurable_Ψ T n hn).comp (mg.prodMk measurable_id)
  have eA : ∫⁻ z, Ψ T n hn (gmap T n z.1) z.1 ∂γ = ∫⁻ f, Ψ T n hn (gmap T n f) f ∂μ := by
    rw [← hγ1]
    exact (lintegral_map mΨ measurable_fst).symm
  have eB : ∫⁻ z, Ψ T n hn (gmap T n z.2) z.2 ∂γ = ∫⁻ f, Ψ T n hn (gmap T n f) f ∂ν := by
    rw [← hγ2]
    exact (lintegral_map mΨ measurable_snd).symm
  have eP : ∫⁻ z, ENNReal.ofReal (pathCost T (z.1, z.2)) ∂γ =
      ENNReal.ofReal (∫ z, pathCost T z ∂γ) :=
    (ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall (fun z => pathCost_nonneg T hT z))).symm
  have eG : ∫⁻ z, ENNReal.ofReal (gridCost T n (gmap T n z.1, gmap T n z.2)) ∂γ =
      ∫⁻ q, ENNReal.ofReal (gridCost T n q) ∂(γ.map
        (fun z : Path × Path => (gmap T n z.1, gmap T n z.2))) :=
    (lintegral_map (ENNReal.measurable_ofReal.comp mgc) mG).symm
  simp only [Function.comp_apply] at h
  rw [eA, eB, eP, eG] at h
  have h' : (∫⁻ q, ENNReal.ofReal (gridCost T n q) ∂(γ.map
        (fun z : Path × Path => (gmap T n z.1, gmap T n z.2)))) ^ (1/2:ℝ) ≤
      ENNReal.ofReal (C * T ^ 2 / (2 * n)) ^ (1/2:ℝ) +
        ENNReal.ofReal (∫ z, pathCost T z ∂γ) ^ (1/2:ℝ) +
        ENNReal.ofReal (D * T ^ 2 / (2 * n)) ^ (1/2:ℝ) := h.trans (by
    gcongr
    · exact Q_bound hn hT hC μ hμ
    · exact Q_bound hn hT hD ν hν)
  have hc0 : 0 ≤ ∫ z, pathCost T z ∂γ := integral_nonneg (fun z => pathCost_nonneg T hT z)
  obtain ⟨hfin, hsq⟩ := ennreal_conv _ (by positivity) hc0 (by positivity) h'
  refine ⟨_, ⟨γ.map (fun z : Path × Path => (gmap T n z.1, gmap T n z.2)),
    Measure.isProbabilityMeasure_map mG.aemeasurable, ?_, ?_, ?_, rfl⟩, ?_⟩
  · rw [Measure.map_map measurable_fst mG]
    show _ = (μ.map (gmap T n))
    rw [← hγ1, Measure.map_map mg measurable_fst]
    rfl
  · rw [Measure.map_map measurable_snd mG]
    show _ = (ν.map (gmap T n))
    rw [← hγ2, Measure.map_map mg measurable_snd]
    rfl
  · exact ⟨mgc.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall (fun z => gridCost_nonneg T hT n z))).2 hfin.lt_top⟩
  · rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (fun z => gridCost_nonneg T hT n z)) mgc.aestronglyMeasurable]
    rw [sqrt_err hT hC, sqrt_err hT hD] at hsq
    have : (Real.sqrt C + Real.sqrt D) * T / Real.sqrt (2 * (n : ℝ)) =
        Real.sqrt C * T / Real.sqrt (2 * n) + Real.sqrt D * T / Real.sqrt (2 * n) := by ring
    rw [this]
    linarith

lemma map_compProd_comap {α β δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace δ] (P : Measure α) [SFinite P] {f : α → β} (hf : Measurable f)
    (κ : Kernel β δ) [IsSFiniteKernel κ] :
    (P ⊗ₘ κ.comap f hf).map (fun p => (f p.1, p.2)) = (P.map f) ⊗ₘ κ := by
  have hm : Measurable (fun p : α × δ => (f p.1, p.2)) :=
    (hf.comp measurable_fst).prodMk measurable_snd
  ext s hs
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs), Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
  rfl

lemma dirGP {T C D : ℝ} {n : ℕ} (hn : 0 < n) (hT : 0 < T) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (μ ν : Measure Path) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IncrementBound T C μ) (hν : IncrementBound T D ν) (c : ℝ)
    (hc : c ∈ {c : ℝ | ∃ γ : Measure ((Fin n → ℝ) × (Fin n → ℝ)), IsProbabilityMeasure γ ∧
      γ.map Prod.fst = gridLaw T n μ ∧ γ.map Prod.snd = gridLaw T n ν ∧
        Integrable (gridCost T n) γ ∧ c = ∫ z, gridCost T n z ∂γ}) :
    ∃ c' ∈ {c : ℝ | ∃ γ : Measure (Path × Path), IsProbabilityMeasure γ ∧
      γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧
        Integrable (pathCost T) γ ∧ c = ∫ z, pathCost T z ∂γ},
      Real.sqrt c' ≤ Real.sqrt c + (Real.sqrt C + Real.sqrt D) * T / Real.sqrt (2 * (n : ℝ)) := by
  obtain ⟨π, hπp, hπ1, hπ2, hint, rfl⟩ := hc
  have mg := measurable_gmap T n
  have mR : Measurable (fun f : Path => (gmap T n f, f)) := mg.prodMk measurable_id
  set ρμ := μ.map (fun f : Path => (gmap T n f, f)) with hρμdef
  set ρν := ν.map (fun f : Path => (gmap T n f, f)) with hρνdef
  have : IsProbabilityMeasure ρμ := Measure.isProbabilityMeasure_map mR.aemeasurable
  have : IsProbabilityMeasure ρν := Measure.isProbabilityMeasure_map mR.aemeasurable
  have hfμ : ρμ.fst = gridLaw T n μ := by
    rw [Measure.fst, hρμdef, Measure.map_map measurable_fst mR]; rfl
  have hfν : ρν.fst = gridLaw T n ν := by
    rw [Measure.fst, hρνdef, Measure.map_map measurable_fst mR]; rfl
  have hsμ : ρμ.map Prod.snd = μ := by
    rw [hρμdef, Measure.map_map measurable_snd mR]; exact Measure.map_id
  have hsν : ρν.map Prod.snd = ν := by
    rw [hρνdef, Measure.map_map measurable_snd mR]; exact Measure.map_id
  set Γ1 := π ⊗ₘ (ρμ.condKernel.comap Prod.fst measurable_fst) with hΓ1
  set Γ2 := Γ1 ⊗ₘ (ρν.condKernel.comap
    (fun w : ((Fin n → ℝ) × (Fin n → ℝ)) × Path => w.1.2) measurable_fst.snd) with hΓ2
  have F1 : Γ2.map Prod.fst = Γ1 := Measure.fst_compProd _ _
  have F2 : Γ1.map Prod.fst = π := Measure.fst_compProd _ _
  have mAX : Measurable (fun w : (((Fin n → ℝ) × (Fin n → ℝ)) × Path) × Path =>
      (w.1.1.1, w.1.2)) := by fun_prop
  have mBY : Measurable (fun w : (((Fin n → ℝ) × (Fin n → ℝ)) × Path) × Path =>
      (w.1.1.2, w.2)) := by fun_prop
  have mXY : Measurable (fun w : (((Fin n → ℝ) × (Fin n → ℝ)) × Path) × Path =>
      (w.1.2, w.2)) := by fun_prop
  have F3 : Γ2.map (fun w => (w.1.1.1, w.1.2)) = ρμ := by
    calc Γ2.map (fun w => (w.1.1.1, w.1.2))
        = (Γ2.map Prod.fst).map (fun p => (p.1.1, p.2)) := by
          rw [Measure.map_map (by fun_prop) measurable_fst]; rfl
      _ = (π.map Prod.fst) ⊗ₘ ρμ.condKernel := by
          rw [F1]; exact map_compProd_comap π measurable_fst _
      _ = ρμ := by rw [hπ1, ← hfμ]; exact ρμ.disintegrate ρμ.condKernel
  have F4 : Γ2.map (fun w => (w.1.1.2, w.2)) = ρν := by
    calc Γ2.map (fun w => (w.1.1.2, w.2))
        = (Γ1.map (fun p => p.1.2)) ⊗ₘ ρν.condKernel :=
          map_compProd_comap Γ1 (f := fun w : ((Fin n → ℝ) × (Fin n → ℝ)) × Path => w.1.2)
            measurable_fst.snd ρν.condKernel
      _ = (π.map Prod.snd) ⊗ₘ ρν.condKernel := by
          rw [← F2, Measure.map_map measurable_snd measurable_fst]; rfl
      _ = ρν := by rw [hπ2, ← hfν]; exact ρν.disintegrate ρν.condKernel
  have F5 : Γ2.map (fun w => w.1.1) = π := by
    rw [← F2, ← F1, Measure.map_map measurable_fst measurable_fst]; rfl
  set γ := Γ2.map (fun w => (w.1.2, w.2)) with hγ
  have hγ1 : γ.map Prod.fst = μ := by
    rw [hγ, Measure.map_map measurable_fst mXY, ← hsμ, ← F3, Measure.map_map measurable_snd mAX]
    rfl
  have hγ2 : γ.map Prod.snd = ν := by
    rw [hγ, Measure.map_map measurable_snd mXY, ← hsν, ← F4, Measure.map_map measurable_snd mBY]
    rfl
  have mpc := measurable_pathCost T hT
  have mgc := measurable_gridCost T n
  have h := gen1 Γ2 hn hT (X := fun w => w.1.2) (Y := fun w => w.2) (A := fun w => w.1.1.1)
    (B := fun w => w.1.1.2) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have mΨ := measurable_Ψ T n hn
  have mΨ' : Measurable (fun f : Path => Ψ T n hn (gmap T n f) f) := mΨ.comp mR
  have eA : ∫⁻ w, Ψ T n hn w.1.1.1 w.1.2 ∂Γ2 = ∫⁻ f, Ψ T n hn (gmap T n f) f ∂μ := by
    calc ∫⁻ w, Ψ T n hn w.1.1.1 w.1.2 ∂Γ2
        = ∫⁻ q, Ψ T n hn q.1 q.2 ∂(Γ2.map (fun w => (w.1.1.1, w.1.2))) :=
          (lintegral_map mΨ mAX).symm
      _ = ∫⁻ q, Ψ T n hn q.1 q.2 ∂ρμ := by rw [F3]
      _ = _ := lintegral_map mΨ mR
  have eB : ∫⁻ w, Ψ T n hn w.1.1.2 w.2 ∂Γ2 = ∫⁻ f, Ψ T n hn (gmap T n f) f ∂ν := by
    calc ∫⁻ w, Ψ T n hn w.1.1.2 w.2 ∂Γ2
        = ∫⁻ q, Ψ T n hn q.1 q.2 ∂(Γ2.map (fun w => (w.1.1.2, w.2))) :=
          (lintegral_map mΨ mBY).symm
      _ = ∫⁻ q, Ψ T n hn q.1 q.2 ∂ρν := by rw [F4]
      _ = _ := lintegral_map mΨ mR
  have eG : ∫⁻ w, ENNReal.ofReal (gridCost T n (w.1.1.1, w.1.1.2)) ∂Γ2 =
      ENNReal.ofReal (∫ z, gridCost T n z ∂π) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall (fun z => gridCost_nonneg T hT n z)), ← F5]
    exact (lintegral_map (ENNReal.measurable_ofReal.comp mgc)
      (by fun_prop : Measurable (fun w : (((Fin n → ℝ) × (Fin n → ℝ)) × Path) × Path => w.1.1))).symm
  have eP : ∫⁻ w, ENNReal.ofReal (pathCost T (w.1.2, w.2)) ∂Γ2 =
      ∫⁻ z, ENNReal.ofReal (pathCost T z) ∂γ :=
    (lintegral_map (ENNReal.measurable_ofReal.comp mpc) mXY).symm
  rw [eA, eB, eG, eP] at h
  have h' : (∫⁻ z, ENNReal.ofReal (pathCost T z) ∂γ) ^ (1/2:ℝ) ≤
      ENNReal.ofReal (C * T ^ 2 / (2 * n)) ^ (1/2:ℝ) +
        ENNReal.ofReal (∫ z, gridCost T n z ∂π) ^ (1/2:ℝ) +
        ENNReal.ofReal (D * T ^ 2 / (2 * n)) ^ (1/2:ℝ) := h.trans (by
    gcongr
    · exact Q_bound hn hT hC μ hμ
    · exact Q_bound hn hT hD ν hν)
  have hc0 : 0 ≤ ∫ z, gridCost T n z ∂π := integral_nonneg (fun z => gridCost_nonneg T hT n z)
  obtain ⟨hfin, hsq⟩ := ennreal_conv _ (by positivity) hc0 (by positivity) h'
  refine ⟨_, ⟨γ, Measure.isProbabilityMeasure_map mXY.aemeasurable, hγ1, hγ2, ?_, rfl⟩, ?_⟩
  · exact ⟨mpc.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall (fun z => pathCost_nonneg T hT z))).2 hfin.lt_top⟩
  · rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (fun z => pathCost_nonneg T hT z)) mpc.aestronglyMeasurable]
    rw [sqrt_err hT hC, sqrt_err hT hD] at hsq
    have : (Real.sqrt C + Real.sqrt D) * T / Real.sqrt (2 * (n : ℝ)) =
        Real.sqrt C * T / Real.sqrt (2 * n) + Real.sqrt D * T / Real.sqrt (2 * n) := by ring
    rw [this]
    linarith

lemma lint_fst_lt_top {T : ℝ} (μ ν : Measure Path) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hint : Integrable (fun f : Path => (f 0) ^ 2) μ) :
    ∫⁻ z, ENNReal.ofReal (2 * T * (z.1 0) ^ 2) ∂(μ.prod ν) < ∞ := by
  have hp1 : (μ.prod ν).map Prod.fst = μ := by rw [Measure.map_fst_prod]; simp
  have hm : Measurable (fun f : Path => ENNReal.ofReal (2 * T * (f 0) ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_eval_const (0:ℝ)).measurable.pow_const 2 |>.const_mul _)
  rw [show (∫⁻ z, ENNReal.ofReal (2 * T * (z.1 0) ^ 2) ∂(μ.prod ν)) =
      ∫⁻ f, ENNReal.ofReal (2 * T * (f 0) ^ 2) ∂((μ.prod ν).map Prod.fst) from
      (lintegral_map hm measurable_fst).symm, hp1]
  exact (hint.const_mul (2 * T)).lintegral_lt_top

lemma lint_snd_lt_top {T : ℝ} (μ ν : Measure Path) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hint : Integrable (fun f : Path => (f 0) ^ 2) ν) :
    ∫⁻ z, ENNReal.ofReal (2 * T * (z.2 0) ^ 2) ∂(μ.prod ν) < ∞ := by
  have hp1 : (μ.prod ν).map Prod.snd = ν := by rw [Measure.map_snd_prod]; simp
  have hm : Measurable (fun f : Path => ENNReal.ofReal (2 * T * (f 0) ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_eval_const (0:ℝ)).measurable.pow_const 2 |>.const_mul _)
  rw [show (∫⁻ z, ENNReal.ofReal (2 * T * (z.2 0) ^ 2) ∂(μ.prod ν)) =
      ∫⁻ f, ENNReal.ofReal (2 * T * (f 0) ^ 2) ∂((μ.prod ν).map Prod.snd) from
      (lintegral_map hm measurable_snd).symm, hp1]
  exact (hint.const_mul (2 * T)).lintegral_lt_top

lemma spath_nonempty {T C D : ℝ} (hT : 0 < T) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (μ ν : Measure Path) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IncrementBound T C μ) (hν : IncrementBound T D ν) :
    {c : ℝ | ∃ γ : Measure (Path × Path), IsProbabilityMeasure γ ∧
      γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧
        Integrable (pathCost T) γ ∧ c = ∫ z, pathCost T z ∂γ}.Nonempty := by
  have hn : 0 < 1 := one_pos
  have mg := measurable_gmap T 1
  have hp1 : (μ.prod ν).map Prod.fst = μ := by rw [Measure.map_fst_prod]; simp
  have hp2 : (μ.prod ν).map Prod.snd = ν := by rw [Measure.map_snd_prod]; simp
  have h := gen1 (μ.prod ν) hn hT measurable_fst measurable_snd (mg.comp measurable_fst)
    (mg.comp measurable_snd)
  have mΨ : Measurable (fun f : Path => Ψ T 1 hn (gmap T 1 f) f) :=
    (measurable_Ψ T 1 hn).comp (mg.prodMk measurable_id)
  have eA : ∫⁻ z, Ψ T 1 hn (gmap T 1 z.1) z.1 ∂(μ.prod ν) =
      ∫⁻ f, Ψ T 1 hn (gmap T 1 f) f ∂μ := by
    have := lintegral_map mΨ (measurable_fst (α := Path) (β := Path)) (μ := μ.prod ν)
    rw [hp1] at this; exact this.symm
  have eB : ∫⁻ z, Ψ T 1 hn (gmap T 1 z.2) z.2 ∂(μ.prod ν) =
      ∫⁻ f, Ψ T 1 hn (gmap T 1 f) f ∂ν := by
    have := lintegral_map mΨ (measurable_snd (α := Path) (β := Path)) (μ := μ.prod ν)
    rw [hp2] at this; exact this.symm
  simp only [Function.comp_apply] at h
  rw [eA, eB] at h
  set G := ∫⁻ z, ENNReal.ofReal (gridCost T 1 (gmap T 1 z.1, gmap T 1 z.2)) ∂(μ.prod ν)
  have hG : G ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(lint_fst_lt_top (T := T) μ ν hμ.1).ne,
      (lint_snd_lt_top (T := T) μ ν hν.1).ne⟩) ?_
    rw [← lintegral_add_left]
    · refine lintegral_mono (fun z => ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      simp only [gridCost, gmap, Fin.sum_univ_one, Fin.val_zero, Nat.cast_zero, zero_mul,
        Nat.cast_one, div_one]
      nlinarith [sq_nonneg (z.1 0 + z.2 0)]
    · exact ENNReal.measurable_ofReal.comp
        ((((continuous_eval_const (0:ℝ)).measurable.comp measurable_fst).pow_const 2).const_mul _)
  rw [← ENNReal.ofReal_toReal hG] at h
  have h' : (∫⁻ z, ENNReal.ofReal (pathCost T (z.1, z.2)) ∂(μ.prod ν)) ^ (1/2:ℝ) ≤
      ENNReal.ofReal (C * T ^ 2 / (2 * (1:ℕ))) ^ (1/2:ℝ) + ENNReal.ofReal G.toReal ^ (1/2:ℝ) +
        ENNReal.ofReal (D * T ^ 2 / (2 * (1:ℕ))) ^ (1/2:ℝ) := h.trans (by
    gcongr
    · exact Q_bound hn hT hC μ hμ
    · exact Q_bound hn hT hD ν hν)
  obtain ⟨hfin, -⟩ := ennreal_conv _ (by positivity) ENNReal.toReal_nonneg (by positivity) h'
  have mpc := measurable_pathCost T hT
  refine ⟨_, ⟨μ.prod ν, inferInstance, hp1, hp2, ?_, rfl⟩⟩
  refine ⟨mpc.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall (fun z => pathCost_nonneg T hT z))).2 ?_⟩
  simpa using hfin.lt_top

lemma part1 : ∀ (T C D : ℝ) (μ ν : Measure Path) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      0 < T → 0 ≤ C → 0 ≤ D → IncrementBound T C μ → IncrementBound T D ν →
      ∀ n : ℕ, 0 < n →
        |transport μ ν (pathCost T) -
          transport (gridLaw T n μ) (gridLaw T n ν) (gridCost T n)| ≤
            (Real.sqrt C + Real.sqrt D) * T / Real.sqrt (2 * (n : ℝ)) := by
  intro T C D μ ν _ _ hT hC hD hμ hν n hn
  unfold transport
  have hSp := spath_nonempty hT hC hD μ ν hμ hν
  obtain ⟨c0, hc0⟩ := hSp
  obtain ⟨c1, hc1, -⟩ := dirPG hn hT hC hD μ ν hμ hν c0 hc0
  rw [abs_sub_le_iff]
  constructor
  · have := sInf_aux _ _ ⟨c1, hc1⟩ (by
      rintro c ⟨γ, -, -, -, -, rfl⟩
      exact integral_nonneg (fun z => pathCost_nonneg T hT z)) _
      (fun c hc => dirGP hn hT hC hD μ ν hμ hν c hc)
    linarith
  · have := sInf_aux _ _ ⟨c0, hc0⟩ (by
      rintro c ⟨γ, -, -, -, -, rfl⟩
      exact integral_nonneg (fun z => gridCost_nonneg T hT n z)) _
      (fun c hc => dirPG hn hT hC hD μ ν hμ hν c hc)
    linarith

def Φ (x b σ : ℝ) (f : Path) : Path := ⟨fun t => x + b * t + σ * f t, by fun_prop⟩

lemma Φ_apply (x b σ : ℝ) (f : Path) (t : ℝ) : Φ x b σ f t = x + b * t + σ * f t := rfl

lemma constantLaw_eq (W : Measure Path) (x b σ : ℝ) :
    constantLaw W x b σ = W.map (Φ x b σ) := rfl

lemma measurable_Φ (x b σ : ℝ) : Measurable (Φ x b σ) := by
  refine (ContinuousMap.continuous_of_continuous_uncurry _ ?_).measurable
  show Continuous (fun p : Path × ℝ => x + b * p.2 + σ * p.1 p.2)
  exact (continuous_const.add (continuous_const.mul continuous_snd)).add
    (continuous_const.mul continuous_eval)

lemma integrable_of_sq (W : Measure Path) [IsProbabilityMeasure W] (t : ℝ)
    (hi2 : Integrable (fun f : Path => (f t) ^ 2) W) : Integrable (fun f : Path => f t) W := by
  refine Integrable.mono' (hi2.add (integrable_const (1:ℝ)))
    (continuous_eval_const t).measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun f => ?_))
  rw [Real.norm_eq_abs, Pi.add_apply]
  nlinarith [sq_abs (f t), abs_nonneg (f t)]

lemma sq_moment (W : Measure Path) [IsProbabilityMeasure W] (u : Path → ℝ) (t : ℝ)
    (hu1 : Integrable u W) (hu2 : Integrable (fun f => (u f) ^ 2) W)
    (m1 : ∫ f, u f ∂W = 0) (m2 : ∫ f, (u f) ^ 2 ∂W = t) (d k : ℝ) :
    Integrable (fun f => (d + k * u f) ^ 2) W ∧ ∫ f, (d + k * u f) ^ 2 ∂W = d ^ 2 + k ^ 2 * t := by
  have e : (fun f => (d + k * u f) ^ 2) = fun f => (d ^ 2 + (2 * d * k) * u f) + k ^ 2 * (u f) ^ 2 := by
    funext f; ring
  have i1 : Integrable (fun f => d ^ 2 + (2 * d * k) * u f) W :=
    (integrable_const _).add (hu1.const_mul _)
  have i2 : Integrable (fun f => k ^ 2 * (u f) ^ 2) W := hu2.const_mul _
  rw [e]
  refine ⟨i1.add i2, ?_⟩
  rw [integral_add i1 i2, integral_add (integrable_const _) (hu1.const_mul _),
    integral_const_mul, integral_const_mul, m1, m2]
  simp

lemma marg {γ : Measure (Path × Path)} {W : Measure Path} {x b σ t : ℝ}
    (π : Path × Path → Path) (hπ : Measurable π) (hmap : γ.map π = W.map (Φ x b σ))
    (h : ℝ → ℝ) (hh : Continuous h) (hint : Integrable (fun f : Path => h (σ * f t)) W) :
    Integrable (fun z => h (π z t - (x + b * t))) γ ∧
      ∫ z, h (π z t - (x + b * t)) ∂γ = ∫ f, h (σ * f t) ∂W := by
  have mg : Measurable (fun p : Path => h (p t - (x + b * t))) :=
    hh.measurable.comp ((continuous_eval_const t).measurable.sub_const _)
  have mΦ := measurable_Φ x b σ
  have e : (fun f : Path => h (Φ x b σ f t - (x + b * t))) = fun f => h (σ * f t) := by
    funext f; rw [Φ_apply]; congr 1; ring
  constructor
  · have : Integrable (fun p : Path => h (p t - (x + b * t))) (W.map (Φ x b σ)) := by
      rw [integrable_map_measure mg.aestronglyMeasurable mΦ.aemeasurable, Function.comp_def, e]
      exact hint
    rw [← hmap, integrable_map_measure mg.aestronglyMeasurable hπ.aemeasurable] at this
    exact this
  · calc ∫ z, h (π z t - (x + b * t)) ∂γ
        = ∫ p, h (p t - (x + b * t)) ∂(γ.map π) :=
          (integral_map hπ.aemeasurable mg.aestronglyMeasurable).symm
      _ = ∫ p, h (p t - (x + b * t)) ∂(W.map (Φ x b σ)) := by rw [hmap]
      _ = ∫ f, h (Φ x b σ f t - (x + b * t)) ∂W :=
          integral_map mΦ.aemeasurable mg.aestronglyMeasurable
      _ = _ := by rw [e]

lemma amgm_aux {σ τ ε : ℝ} (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hε : 0 < ε) :
    (σ - τ) ^ 2 - ε * (σ + τ) ≤
      (1 - (τ + ε) / (σ + ε)) * σ ^ 2 + (1 - 1 / ((τ + ε) / (σ + ε))) * τ ^ 2 := by
  have hp : 0 < σ + ε := by linarith
  have hq : 0 < τ + ε := by linarith
  have h1 : (τ + ε) / (σ + ε) * σ ^ 2 ≤ (τ + ε) * σ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hp]
    have : σ ^ 2 ≤ σ * (σ + ε) := by nlinarith
    nlinarith
  have h2 : 1 / ((τ + ε) / (σ + ε)) * τ ^ 2 ≤ (σ + ε) * τ := by
    rw [one_div_div, div_mul_eq_mul_div, div_le_iff₀ hq]
    have : τ ^ 2 ≤ τ * (τ + ε) := by nlinarith
    nlinarith
  nlinarith

lemma pt_ineq (U V δ a : ℝ) (ha : 0 < a) :
    (1 - a) * U ^ 2 + (1 - 1 / a) * V ^ 2 + 2 * δ * U - 2 * δ * V + δ ^ 2 ≤ (U - V + δ) ^ 2 := by
  rw [← sub_nonneg]
  have : (U - V + δ) ^ 2 - ((1 - a) * U ^ 2 + (1 - 1 / a) * V ^ 2 + 2 * δ * U - 2 * δ * V + δ ^ 2)
      = (a * U - V) ^ 2 / a := by
    field_simp; ring
  rw [this]; positivity

lemma lower_t {W : Measure Path} [IsProbabilityMeasure W] {γ : Measure (Path × Path)}
    [IsProbabilityMeasure γ] {x y b c σ τ t : ℝ} (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (ht : 0 ≤ t)
    (h1 : γ.map Prod.fst = W.map (Φ x b σ)) (h2 : γ.map Prod.snd = W.map (Φ y c τ))
    (hWt : Integrable (fun f : Path => (f t) ^ 2) W ∧ (∫ f : Path, f t ∂W) = 0 ∧
      (∫ f : Path, (f t) ^ 2 ∂W) = t) :
    ENNReal.ofReal (((x - y) + (b - c) * t) ^ 2 + (σ - τ) ^ 2 * t) ≤
      ∫⁻ z, ENNReal.ofReal ((z.1 t - z.2 t) ^ 2) ∂γ := by
  obtain ⟨hi2, hm1, hm2⟩ := hWt
  have hi1 := integrable_of_sq W t hi2
  have isq : ∀ s : ℝ, Integrable (fun f : Path => (fun r => r ^ 2) (s * f t)) W := fun s =>
    (hi2.const_mul (s ^ 2)).congr (Filter.Eventually.of_forall (fun f => by simp only; ring))
  have iid : ∀ s : ℝ, Integrable (fun f : Path => id (s * f t)) W := fun s => hi1.const_mul s
  have esq : ∀ s : ℝ, ∫ f : Path, (fun r => r ^ 2) (s * f t) ∂W = s ^ 2 * t := by
    intro s
    simp only [mul_pow]
    rw [integral_const_mul, hm2]
  have eid : ∀ s : ℝ, ∫ f : Path, id (s * f t) ∂W = 0 := by
    intro s; simp only [id]; rw [integral_const_mul, hm1, mul_zero]
  obtain ⟨IU, EU⟩ := marg Prod.fst measurable_fst h1 id continuous_id (iid σ)
  obtain ⟨IU2, EU2⟩ := marg Prod.fst measurable_fst h1 (fun r => r ^ 2) (continuous_pow 2) (isq σ)
  obtain ⟨IV, EV⟩ := marg Prod.snd measurable_snd h2 id continuous_id (iid τ)
  obtain ⟨IV2, EV2⟩ := marg Prod.snd measurable_snd h2 (fun r => r ^ 2) (continuous_pow 2) (isq τ)
  rw [eid] at EU EV
  rw [esq] at EU2 EV2
  simp only [id] at IU EU IV EV
  set L := ∫⁻ z, ENNReal.ofReal ((z.1 t - z.2 t) ^ 2) ∂γ with hL
  by_cases hLt : L = ∞
  · rw [hLt]; exact le_top
  have mF : Measurable (fun z : Path × Path => (z.1 t - z.2 t) ^ 2) :=
    (((continuous_eval_const t).measurable.comp measurable_fst).sub
      ((continuous_eval_const t).measurable.comp measurable_snd)).pow_const 2
  have IF : Integrable (fun z : Path × Path => (z.1 t - z.2 t) ^ 2) γ :=
    ⟨mF.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall (fun z => sq_nonneg _))).2 (lt_top_iff_ne_top.2 hLt)⟩
  rw [hL, ← ofReal_integral_eq_lintegral_ofReal IF
    (Filter.Eventually.of_forall (fun z => sq_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  set δ := (x - y) + (b - c) * t
  have hA : ∀ a : ℝ, 0 < a →
      (1 - a) * (σ ^ 2 * t) + (1 - 1 / a) * (τ ^ 2 * t) + δ ^ 2 ≤
        ∫ z, (z.1 t - z.2 t) ^ 2 ∂γ := by
    intro a ha
    have iA : Integrable (fun z : Path × Path => (1 - a) * (z.1 t - (x + b * t)) ^ 2 +
        (1 - 1 / a) * (z.2 t - (y + c * t)) ^ 2) γ := (IU2.const_mul _).add (IV2.const_mul _)
    have iB : Integrable (fun z : Path × Path => (1 - a) * (z.1 t - (x + b * t)) ^ 2 +
        (1 - 1 / a) * (z.2 t - (y + c * t)) ^ 2 + 2 * δ * (z.1 t - (x + b * t))) γ :=
      iA.add (IU.const_mul _)
    have iC : Integrable (fun z : Path × Path => (1 - a) * (z.1 t - (x + b * t)) ^ 2 +
        (1 - 1 / a) * (z.2 t - (y + c * t)) ^ 2 + 2 * δ * (z.1 t - (x + b * t)) -
        2 * δ * (z.2 t - (y + c * t))) γ := iB.sub (IV.const_mul _)
    have hR : ∫ z, ((1 - a) * (z.1 t - (x + b * t)) ^ 2 +
        (1 - 1 / a) * (z.2 t - (y + c * t)) ^ 2 + 2 * δ * (z.1 t - (x + b * t)) -
        2 * δ * (z.2 t - (y + c * t)) + δ ^ 2) ∂γ =
        (1 - a) * (σ ^ 2 * t) + (1 - 1 / a) * (τ ^ 2 * t) + δ ^ 2 := by
      rw [integral_add iC (integrable_const _), integral_sub iB (IV.const_mul _),
        integral_add iA (IU.const_mul _), integral_add (IU2.const_mul _) (IV2.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        EU, EV, EU2, EV2]
      simp
    rw [← hR]
    refine integral_mono (iC.add (integrable_const _)) IF (fun z => ?_)
    have := pt_ineq (z.1 t - (x + b * t)) (z.2 t - (y + c * t)) δ a ha
    have e2 : z.1 t - (x + b * t) - (z.2 t - (y + c * t)) + δ = z.1 t - z.2 t := by
      simp only [δ]; ring
    rw [e2] at this
    exact this
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  set ε0 := ε / ((σ + τ) * t + 1)
  have hε0 : 0 < ε0 := div_pos hε (by positivity)
  have hε0' : ε0 * ((σ + τ) * t) ≤ ε := by
    simp only [ε0]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (add_nonneg hσ hτ) ht]
  have key := hA _ (div_pos (by linarith : 0 < τ + ε0) (by linarith : 0 < σ + ε0))
  have am := amgm_aux hσ hτ hε0
  have : ((σ - τ) ^ 2 - ε0 * (σ + τ)) * t ≤
      ((1 - (τ + ε0) / (σ + ε0)) * σ ^ 2 + (1 - 1 / ((τ + ε0) / (σ + ε0))) * τ ^ 2) * t :=
    mul_le_mul_of_nonneg_right am ht
  nlinarith

lemma ofReal_I {T : ℝ} (hT : 0 < T) (p q k : ℝ) :
    ENNReal.ofReal (∫ t in (0:ℝ)..T, (p + q * t) ^ 2 + k ^ 2 * t) =
      ∫⁻ t in Ico (0:ℝ) T, ENNReal.ofReal ((p + q * t) ^ 2 + k ^ 2 * t) := by
  rw [intervalIntegral.integral_of_le hT.le, ← integral_Ico_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal]
  · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ico_subset_Icc_self
  · refine (ae_restrict_iff' measurableSet_Ico).2 (Filter.Eventually.of_forall (fun t ht => ?_))
    have := ht.1
    simp only [Pi.zero_apply]
    positivity

lemma part2 : ∀ (T : ℝ) (W : Measure Path) [IsProbabilityMeasure W],
      0 < T →
      (∀ t ∈ Set.Icc 0 T, Integrable (fun f : Path => (f t) ^ 2) W ∧
        (∫ f : Path, f t ∂W) = 0 ∧ (∫ f : Path, (f t) ^ 2 ∂W) = t) →
      ∀ x y b c σ τ : ℝ, 0 ≤ σ → 0 ≤ τ →
        transport (constantLaw W x b σ) (constantLaw W y c τ) (pathCost T) =
          Real.sqrt (∫ t in (0 : ℝ)..T, ((x - y) + (b - c) * t) ^ 2 + (σ - τ) ^ 2 * t) := by
  intro T W _ hT hW x y b c σ τ hσ hτ
  unfold transport
  rw [constantLaw_eq, constantLaw_eq]
  congr 1
  set I := ∫ t in (0:ℝ)..T, ((x - y) + (b - c) * t) ^ 2 + (σ - τ) ^ 2 * t with hIdef
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hT.le (fun t ht => by
    have := ht.1; positivity)
  have mpc := measurable_pathCost T hT
  have mΦΦ : Measurable (fun f => (Φ x b σ f, Φ y c τ f)) :=
    (measurable_Φ x b σ).prodMk (measurable_Φ y c τ)
  have key : ∫⁻ z, ENNReal.ofReal (pathCost T z) ∂(W.map (fun f => (Φ x b σ f, Φ y c τ f))) =
      ENNReal.ofReal I := by
    rw [lintegral_map (f := fun z => ENNReal.ofReal (pathCost T z))
      (ENNReal.measurable_ofReal.comp mpc) mΦΦ, hIdef, ofReal_I hT]
    have mU : Measurable (Function.uncurry fun (f : Path) (t : ℝ) =>
        ENNReal.ofReal (((x - y) + (b - c) * t + (σ - τ) * f t) ^ 2)) := by
      refine (ENNReal.continuous_ofReal.comp (Continuous.pow ?_ 2)).measurable
      exact (continuous_const.add (continuous_const.mul continuous_snd)).add
        (continuous_const.mul continuous_eval)
    calc ∫⁻ f, ENNReal.ofReal (pathCost T (Φ x b σ f, Φ y c τ f)) ∂W
        = ∫⁻ f, (∫⁻ t in Ico (0:ℝ) T,
            ENNReal.ofReal (((x - y) + (b - c) * t + (σ - τ) * f t) ^ 2)) ∂W := by
          refine lintegral_congr (fun f => ?_)
          rw [pathCost_eq T hT]
          refine lintegral_congr (fun t => ?_)
          rw [Φ_apply, Φ_apply]
          congr 2; ring
      _ = ∫⁻ t in Ico (0:ℝ) T, ∫⁻ f,
            ENNReal.ofReal (((x - y) + (b - c) * t + (σ - τ) * f t) ^ 2) ∂W :=
          lintegral_lintegral_swap mU.aemeasurable
      _ = _ := by
          refine setLIntegral_congr_fun measurableSet_Ico (fun t ht => ?_)
          obtain ⟨hi2, hm1, hm2⟩ := hW t ⟨ht.1, ht.2.le⟩
          obtain ⟨Iq, Eq⟩ := sq_moment W (fun f => f t) t (integrable_of_sq W t hi2) hi2 hm1 hm2
            ((x - y) + (b - c) * t) (σ - τ)
          rw [← ofReal_integral_eq_lintegral_ofReal Iq
            (Filter.Eventually.of_forall (fun _ => sq_nonneg _)), Eq]
  have mem : I ∈ {r : ℝ | ∃ γ : Measure (Path × Path), IsProbabilityMeasure γ ∧
      γ.map Prod.fst = W.map (Φ x b σ) ∧ γ.map Prod.snd = W.map (Φ y c τ) ∧
        Integrable (pathCost T) γ ∧ r = ∫ z, pathCost T z ∂γ} := by
    refine ⟨W.map (fun f => (Φ x b σ f, Φ y c τ f)),
      Measure.isProbabilityMeasure_map mΦΦ.aemeasurable, ?_, ?_, ?_, ?_⟩
    · rw [Measure.map_map measurable_fst mΦΦ]; rfl
    · rw [Measure.map_map measurable_snd mΦΦ]; rfl
    · exact ⟨mpc.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
        (Filter.Eventually.of_forall (fun z => pathCost_nonneg T hT z))).2
        (by rw [key]; exact ENNReal.ofReal_lt_top)⟩
    · rw [integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall (fun z => pathCost_nonneg T hT z)) mpc.aestronglyMeasurable,
        key, ENNReal.toReal_ofReal hI0]
  refine le_antisymm (csInf_le ⟨0, ?_⟩ mem) (le_csInf ⟨I, mem⟩ ?_)
  · rintro r ⟨γ, -, -, -, -, rfl⟩
    exact integral_nonneg (fun z => pathCost_nonneg T hT z)
  · rintro r ⟨γ, hγp, h1, h2, hint, rfl⟩
    rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg (fun z => pathCost_nonneg T hT z)),
      ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall (fun z => pathCost_nonneg T hT z))]
    have mU : Measurable (Function.uncurry fun (z : Path × Path) (t : ℝ) =>
        ENNReal.ofReal ((z.1 t - z.2 t) ^ 2)) :=
      ENNReal.measurable_ofReal.comp (Measurable.pow_const (Measurable.sub
        (meas_eval measurable_fst.fst measurable_snd)
        (meas_eval measurable_fst.snd measurable_snd)) 2)
    have e : ∫⁻ z, ENNReal.ofReal (pathCost T z) ∂γ =
        ∫⁻ t in Ico (0:ℝ) T, ∫⁻ z, ENNReal.ofReal ((z.1 t - z.2 t) ^ 2) ∂γ := by
      rw [← lintegral_lintegral_swap mU.aemeasurable]
      exact lintegral_congr (fun z => pathCost_eq T hT z.1 z.2)
    rw [e, hIdef, ofReal_I hT]
    refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ico).2
      (Filter.Eventually.of_forall (fun t ht => ?_)))
    exact lower_t hσ hτ ht.1 h1 h2 (hW t ⟨ht.1, ht.2.le⟩)

end OMA.S_mo_98887

theorem OMA.solution : type_of% @OMA.S_mo_98887.main :=
  ⟨OMA.S_mo_98887.part1, OMA.S_mo_98887.part2⟩
