import OMAStatements.S_mo_418768
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
Proof of `OMA.S_mo_418768.main`:
1. Sharp Gagliardo upper bound: on `{x ∈ B | u x < k} × {y ∈ B | l < u y}` and its symmetric
   reflection `{x ∈ B | l < u x} × {y ∈ B | u y < k}`, we have `|u x - u y| ≥ l - k`.
   Using Tonelli's theorem (`lintegral_lintegral_swap`) and disjointness of the two level sets
   gives `2 * ENNReal.ofReal (l - k) * levelSetInteraction B u (N + s) k l ≤ gagliardoSeminorm B u (N + s)`.
2. No upper bound in terms of level-set measures alone: on `B = (-1, 1) ⊂ ℝ`, for any `m ≥ 1`,
   define `u_m` to take value `k - 1` on `m` alternating intervals `I_j = [2j/(2m), (2j+1)/(2m))`
   and `l + 1` on `J_j = [(2j+1)/(2m), (2j+2)/(2m))`, and `(k + l)/2` elsewhere.
   Each level set has exact Lebesgue measure `1/2`, the Gagliardo seminorm is finite (bounded via
   `(y - x)^{1+s} ≥ (b - x)^{(1+s)/2} (y - c)^{(1+s)/2}` on disjoint intervals since `(1+s)/2 < 1`),
   and summing the lower bound on adjacent pairs `I_j × J_j` yields `I(u_m, k, l) ≥ (1/4) m^s → ∞`.
-/

open MeasureTheory OMA.S_mo_418768

section UpperBound

private lemma sharp_gagliardo_bound
    (N : ℕ) (B : Set (EuclideanSpace ℝ (Fin N)))
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (s k l : ℝ)
    (hB : MeasurableSet B) (hu : Measurable u) (_hs : 0 < s) (hkl : k < l) :
    2 * ENNReal.ofReal (l - k) * levelSetInteraction B u ((N : ℝ) + s) k l ≤
      gagliardoSeminorm B u ((N : ℝ) + s) := by
  let Ek : Set (EuclideanSpace ℝ (Fin N)) := {x ∈ B | u x < k}
  let El : Set (EuclideanSpace ℝ (Fin N)) := {y ∈ B | l < u y}
  have hEk_meas : MeasurableSet Ek := hB.inter (measurableSet_lt hu measurable_const)
  have hEl_meas : MeasurableSet El := hB.inter (measurableSet_lt measurable_const hu)
  have hEk_sub : Ek ⊆ B := fun _ hx => hx.1
  have hEl_sub : El ⊆ B := fun _ hx => hx.1
  have hdisj : Disjoint Ek El := by
    rw [Set.disjoint_left]
    intro x hxk hxl
    linarith [hxk.2, hxl.2]
  let p : ℝ := (N : ℝ) + s
  let G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ENNReal :=
    fun x y => ENNReal.ofReal (|u x - u y| / ‖x - y‖ ^ p)
  have hG_meas : Measurable (Function.uncurry G) := by
    refine Measurable.ennreal_ofReal (Measurable.div ?_ ?_)
    · exact continuous_abs.measurable.comp ((hu.comp measurable_fst).sub (hu.comp measurable_snd))
    · exact (continuous_norm.measurable.comp (measurable_fst.sub measurable_snd)).pow_const p
  have hG_symm : ∀ x y, G y x = G x y := by
    intro x y
    dsimp only [G]
    rw [abs_sub_comm, norm_sub_rev]
  have h_one_side :
      ENNReal.ofReal (l - k) * levelSetInteraction B u p k l ≤
        ∫⁻ x in Ek, ∫⁻ y in El, G x y := by
    dsimp only [levelSetInteraction]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae (by fun_prop) (Filter.Eventually.of_forall fun x hx => ?_)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae (by fun_prop) (Filter.Eventually.of_forall fun y hy => ?_)
    dsimp only [G]
    rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hkl.le)]
    apply ENNReal.ofReal_le_ofReal
    have hdiff : l - k ≤ |u x - u y| := by
      have h1 : l - k ≤ u y - u x := by linarith [hx.2, hy.2]
      exact le_trans h1 (by rw [abs_sub_comm]; exact le_abs_self _)
    have hden : 0 ≤ ‖x - y‖ ^ p := Real.rpow_nonneg (norm_nonneg _) p
    calc (l - k) * (1 / ‖x - y‖ ^ p) = (l - k) / ‖x - y‖ ^ p := by ring
      _ ≤ |u x - u y| / ‖x - y‖ ^ p := div_le_div_of_nonneg_right hdiff hden
  have h_swap : ∫⁻ x in El, ∫⁻ y in Ek, G x y = ∫⁻ x in Ek, ∫⁻ y in El, G x y := by
    rw [lintegral_lintegral_swap hG_meas.aemeasurable]
    simp_rw [hG_symm]
  have h_two_sides :
      (∫⁻ x in Ek, ∫⁻ y in El, G x y) + (∫⁻ x in El, ∫⁻ y in Ek, G x y) ≤
        gagliardoSeminorm B u p := by
    have h1 : ∫⁻ x in Ek, ∫⁻ y in El, G x y ≤ ∫⁻ x in Ek, ∫⁻ y in B, G x y :=
      setLIntegral_mono' hEk_meas fun x _ => lintegral_mono_set hEl_sub
    have h2 : ∫⁻ x in El, ∫⁻ y in Ek, G x y ≤ ∫⁻ x in El, ∫⁻ y in B, G x y :=
      setLIntegral_mono' hEl_meas fun x _ => lintegral_mono_set hEk_sub
    have h3 : (∫⁻ x in Ek, ∫⁻ y in B, G x y) + (∫⁻ x in El, ∫⁻ y in B, G x y) =
        ∫⁻ x in Ek ∪ El, ∫⁻ y in B, G x y :=
      (lintegral_union hEl_meas hdisj).symm
    have h4 : ∫⁻ x in Ek ∪ El, ∫⁻ y in B, G x y ≤ ∫⁻ x in B, ∫⁻ y in B, G x y :=
      lintegral_mono_set (Set.union_subset hEk_sub hEl_sub)
    calc (∫⁻ x in Ek, ∫⁻ y in El, G x y) + (∫⁻ x in El, ∫⁻ y in Ek, G x y)
        ≤ (∫⁻ x in Ek, ∫⁻ y in B, G x y) + (∫⁻ x in El, ∫⁻ y in B, G x y) := add_le_add h1 h2
      _ = ∫⁻ x in Ek ∪ El, ∫⁻ y in B, G x y := h3
      _ ≤ gagliardoSeminorm B u p := h4
  calc 2 * ENNReal.ofReal (l - k) * levelSetInteraction B u p k l
      = ENNReal.ofReal (l - k) * levelSetInteraction B u p k l +
          ENNReal.ofReal (l - k) * levelSetInteraction B u p k l := by rw [two_mul, add_mul]
    _ ≤ (∫⁻ x in Ek, ∫⁻ y in El, G x y) + (∫⁻ x in El, ∫⁻ y in Ek, G x y) := by
          rw [h_swap]
          exact add_le_add h_one_side h_one_side
    _ ≤ gagliardoSeminorm B u p := h_two_sides

end UpperBound

section Counterexample

private lemma lintegral_rpow_neg_Ioo_lt_top {α L : ℝ} (hα : α < 1) (hL : 0 < L) :
    ∫⁻ t in Set.Ioo (0 : ℝ) L, ENNReal.ofReal (t ^ (-α)) < ⊤ := by
  have hint : IntervalIntegrable (fun t : ℝ => t ^ (-α)) volume 0 L :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < -α)
  have hon : IntegrableOn (fun t : ℝ => t ^ (-α)) (Set.Ioo 0 L) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).mp hint
  have hlt : ∫⁻ t in Set.Ioo (0 : ℝ) L, ‖t ^ (-α)‖ₑ < ⊤ := hon.2
  refine lt_of_le_of_lt (setLIntegral_mono_ae (by fun_prop)
    (Filter.Eventually.of_forall fun t ht => ?_)) hlt
  have hnn : 0 ≤ t ^ (-α) := Real.rpow_nonneg ht.1.le (-α)
  rw [Real.enorm_eq_ofReal hnn]

private lemma disjoint_interval_kernel_lt_top {s a b c d : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b) (hbc : b ≤ c) (hcd : c < d) :
    ∫⁻ x in Set.Ico a b, ∫⁻ y in Set.Ico c d,
      ENNReal.ofReal (1 / ‖x - y‖ ^ (1 + s)) < ⊤ := by
  set α : ℝ := (1 + s) / 2
  have hα_pos : 0 < α := by positivity
  have hα_lt1 : α < 1 := by dsimp only [α]; linarith
  have h1 : ∫⁻ x in Set.Ioo a b, ENNReal.ofReal ((b - x) ^ (-α)) < ⊤ := by
    have htr : ∫⁻ x in Set.Ioo a b, ENNReal.ofReal ((b - x) ^ (-α)) =
        ∫⁻ t in Set.Ioo (0 : ℝ) (b - a), ENNReal.ofReal (t ^ (-α)) := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
        ← lintegral_sub_left_eq_self _ b]
      refine lintegral_congr fun t => ?_
      by_cases ht : t ∈ Set.Ioo (0 : ℝ) (b - a)
      · have hbt : b - t ∈ Set.Ioo a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        simp [Set.indicator_of_mem ht, Set.indicator_of_mem hbt]
      · have hbt : b - t ∉ Set.Ioo a b := fun h => ht ⟨by linarith [h.2], by linarith [h.1]⟩
        simp [Set.indicator_of_notMem ht, Set.indicator_of_notMem hbt]
    rw [htr]
    exact lintegral_rpow_neg_Ioo_lt_top hα_lt1 (sub_pos.mpr hab)
  have h2 : ∫⁻ y in Set.Ioo c d, ENNReal.ofReal ((y - c) ^ (-α)) < ⊤ := by
    have htr : ∫⁻ y in Set.Ioo c d, ENNReal.ofReal ((y - c) ^ (-α)) =
        ∫⁻ t in Set.Ioo (0 : ℝ) (d - c), ENNReal.ofReal (t ^ (-α)) := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
        ← lintegral_add_right_eq_self _ c]
      refine lintegral_congr fun t => ?_
      by_cases ht : t ∈ Set.Ioo (0 : ℝ) (d - c)
      · have htc : t + c ∈ Set.Ioo c d := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        simp [Set.indicator_of_mem ht, Set.indicator_of_mem htc]
      · have htc : t + c ∉ Set.Ioo c d := fun h => ht ⟨by linarith [h.1], by linarith [h.2]⟩
        simp [Set.indicator_of_notMem ht, Set.indicator_of_notMem htc]
    rw [htr]
    exact lintegral_rpow_neg_Ioo_lt_top hα_lt1 (sub_pos.mpr hcd)
  have h_ae :
      ∫⁻ x in Set.Ico a b, ∫⁻ y in Set.Ico c d, ENNReal.ofReal (1 / ‖x - y‖ ^ (1 + s)) =
      ∫⁻ x in Set.Ioo a b, ∫⁻ y in Set.Ioo c d, ENNReal.ofReal (1 / ‖x - y‖ ^ (1 + s)) := by
    rw [setLIntegral_congr Ioo_ae_eq_Ico.symm]
    refine setLIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
    exact setLIntegral_congr Ioo_ae_eq_Ico.symm
  rw [h_ae]
  have hbound :
      ∫⁻ x in Set.Ioo a b, ∫⁻ y in Set.Ioo c d, ENNReal.ofReal (1 / ‖x - y‖ ^ (1 + s)) ≤
      (∫⁻ x in Set.Ioo a b, ENNReal.ofReal ((b - x) ^ (-α))) *
      (∫⁻ y in Set.Ioo c d, ENNReal.ofReal ((y - c) ^ (-α))) := by
    rw [← lintegral_mul_const _ (by fun_prop)]
    refine setLIntegral_mono_ae (by fun_prop) (Filter.Eventually.of_forall fun x hx => ?_)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae (by fun_prop) (Filter.Eventually.of_forall fun y hy => ?_)
    have hbx : 0 < b - x := sub_pos.mpr hx.2
    have hyc : 0 < y - c := sub_pos.mpr hy.1
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hbx.le (-α))]
    apply ENNReal.ofReal_le_ofReal
    have hyx : 0 < y - x := by linarith
    have hnorm : ‖x - y‖ = y - x := by
      rw [Real.norm_eq_abs, abs_sub_comm, abs_of_pos hyx]
    rw [hnorm]
    have hprod_le : (b - x) * (y - c) ≤ (y - x) ^ 2 := by
      have hsum : (b - x) + (y - c) ≤ y - x := by linarith
      have hsq : ((b - x) + (y - c)) ^ 2 ≤ (y - x) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsum 2
      nlinarith [sq_nonneg ((b - x) - (y - c))]
    have hrpow_le : ((b - x) * (y - c)) ^ α ≤ (y - x) ^ (1 + s) := by
      have h1' : ((b - x) * (y - c)) ^ α ≤ ((y - x) ^ 2) ^ α :=
        Real.rpow_le_rpow (by positivity) hprod_le hα_pos.le
      have h2' : ((y - x) ^ 2) ^ α = (y - x) ^ (1 + s) := by
        rw [← Real.rpow_natCast (y - x) 2, ← Real.rpow_mul hyx.le]
        congr 1
        dsimp only [α]
        push_cast
        ring
      linarith
    rw [Real.mul_rpow hbx.le hyc.le] at hrpow_le
    rw [Real.rpow_neg hbx.le, Real.rpow_neg hyc.le, ← mul_inv]
    rw [one_div]
    exact inv_anti₀ (by positivity) hrpow_le
  exact lt_of_le_of_lt hbound (ENNReal.mul_lt_top h1 h2)

private lemma no_measure_bound (s k l M : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hkl : k < l) :
    ∃ u : ℝ → ℝ,
      Measurable u ∧
      gagliardoSeminorm (Metric.ball (0 : ℝ) 1) u (1 + s) < ⊤ ∧
      volume {x ∈ Metric.ball (0 : ℝ) 1 | u x < k} = ENNReal.ofReal (1 / 2) ∧
      volume {y ∈ Metric.ball (0 : ℝ) 1 | l < u y} = ENNReal.ofReal (1 / 2) ∧
      ENNReal.ofReal M < levelSetInteraction (Metric.ball (0 : ℝ) 1) u (1 + s) k l := by
  classical
  have hM_ex : ∃ m : ℕ, 0 < m ∧ max M 0 < (1 / 4 : ℝ) * (m : ℝ) ^ s := by
    have htend : Filter.Tendsto (fun m : ℕ => (1 / 4 : ℝ) * (m : ℝ) ^ s)
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num)
        ((tendsto_rpow_atTop hs0).comp tendsto_natCast_atTop_atTop)
    rcases (Filter.tendsto_atTop.mp htend (max M 0 + 1)).exists_forall_of_atTop with ⟨N, hN⟩
    refine ⟨max N 1, lt_of_lt_of_le zero_lt_one (le_max_right N 1), ?_⟩
    have := hN (max N 1) (le_max_left N 1)
    linarith
  rcases hM_ex with ⟨m, hm_pos, hm_gt⟩
  have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  set h : ℝ := 1 / (2 * (m : ℝ))
  have hh_pos : 0 < h := by positivity
  let piece : ℕ → Set ℝ := fun i => Set.Ico ((i : ℝ) * h) (((i + 1 : ℕ) : ℝ) * h)
  let I : ℕ → Set ℝ := fun j => piece (2 * j)
  let J : ℕ → Set ℝ := fun j => piece (2 * j + 1)
  let E : Set ℝ := ⋃ j ∈ Finset.range m, I j
  let F : Set ℝ := ⋃ j ∈ Finset.range m, J j
  have hpiece_meas : ∀ i, MeasurableSet (piece i) := fun _ => measurableSet_Ico
  have hE_meas : MeasurableSet E :=
    Finset.measurableSet_biUnion _ fun j _ => hpiece_meas (2 * j)
  have hF_meas : MeasurableSet F :=
    Finset.measurableSet_biUnion _ fun j _ => hpiece_meas (2 * j + 1)
  have hpiece_disj : Pairwise (fun i₁ i₂ => Disjoint (piece i₁) (piece i₂)) := by
    intro i₁ i₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : ((i₁ + 1 : ℕ) : ℝ) ≤ (i₂ : ℝ) := by exact_mod_cast hlt
      have h2 : ((i₁ + 1 : ℕ) : ℝ) * h ≤ (i₂ : ℝ) * h := mul_le_mul_of_nonneg_right h1 hh_pos.le
      linarith [hx₁.2, hx₂.1]
    · have h1 : ((i₂ + 1 : ℕ) : ℝ) ≤ (i₁ : ℝ) := by exact_mod_cast hgt
      have h2 : ((i₂ + 1 : ℕ) : ℝ) * h ≤ (i₁ : ℝ) * h := mul_le_mul_of_nonneg_right h1 hh_pos.le
      linarith [hx₂.2, hx₁.1]
  have hEF_disj : Disjoint E F := by
    rw [Set.disjoint_left]
    intro x hxE hxF
    simp only [E, F, Set.mem_iUnion, Finset.mem_range] at hxE hxF
    rcases hxE with ⟨j₁, _, hx₁⟩
    rcases hxF with ⟨j₂, _, hx₂⟩
    have hne : 2 * j₁ ≠ 2 * j₂ + 1 := by omega
    exact Set.disjoint_left.mp (hpiece_disj hne) hx₁ hx₂
  have hpiece_sub_ball : ∀ i < 2 * m, piece i ⊆ Metric.ball (0 : ℝ) 1 := by
    intro i hi x hx
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    have hx0 : 0 ≤ x := le_trans (by positivity) hx.1
    have h1 : ((i + 1 : ℕ) : ℝ) ≤ (2 * m : ℕ) := by exact_mod_cast hi
    have h2 : ((i + 1 : ℕ) : ℝ) * h ≤ 1 := by
      have : ((2 * m : ℕ) : ℝ) * h = 1 := by
        dsimp only [h]
        push_cast
        field_simp [hm_r.ne']
      calc ((i + 1 : ℕ) : ℝ) * h ≤ ((2 * m : ℕ) : ℝ) * h :=
            mul_le_mul_of_nonneg_right h1 hh_pos.le
        _ = 1 := this
    rw [abs_of_nonneg hx0]
    linarith [hx.2]
  have hE_sub : E ⊆ Metric.ball (0 : ℝ) 1 := by
    intro x hx
    simp only [E, Set.mem_iUnion, Finset.mem_range] at hx
    rcases hx with ⟨j, hj, hxj⟩
    exact hpiece_sub_ball (2 * j) (by omega) hxj
  have hF_sub : F ⊆ Metric.ball (0 : ℝ) 1 := by
    intro x hx
    simp only [F, Set.mem_iUnion, Finset.mem_range] at hx
    rcases hx with ⟨j, hj, hxj⟩
    exact hpiece_sub_ball (2 * j + 1) (by omega) hxj
  let u : ℝ → ℝ := fun x =>
    if x ∈ E then k - 1 else if x ∈ F then l + 1 else (k + l) / 2
  have hu_meas : Measurable u :=
    Measurable.ite hE_meas measurable_const
      (Measurable.ite hF_meas measurable_const measurable_const)
  have hlevel_k : {x ∈ Metric.ball (0 : ℝ) 1 | u x < k} = E := by
    ext x
    constructor
    · rintro ⟨_, hux⟩
      by_contra hxE
      by_cases hxF : x ∈ F
      · simp [u, hxE, hxF] at hux; linarith
      · simp [u, hxE, hxF] at hux; linarith
    · intro hxE
      exact ⟨hE_sub hxE, by simp [u, hxE]⟩
  have hlevel_l : {y ∈ Metric.ball (0 : ℝ) 1 | l < u y} = F := by
    ext y
    constructor
    · rintro ⟨_, huy⟩
      by_contra hyF
      by_cases hyE : y ∈ E
      · simp [u, hyE, hyF] at huy; linarith
      · simp [u, hyE, hyF] at huy; linarith
    · intro hyF
      have hyE : y ∉ E := fun h => Set.disjoint_left.mp hEF_disj h hyF
      exact ⟨hF_sub hyF, by simp [u, hyE, hyF]⟩
  have hpiece_vol : ∀ i, volume (piece i) = ENNReal.ofReal h := by
    intro i
    dsimp only [piece]
    rw [Real.volume_Ico]
    congr 1
    push_cast
    ring
  have hE_vol : volume E = ENNReal.ofReal (1 / 2) := by
    rw [measure_biUnion_finset]
    · simp_rw [I, hpiece_vol, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
      congr 1
      dsimp only [h]
      field_simp [hm_r.ne']
    · intro j₁ _ j₂ _ hne
      exact hpiece_disj (by omega)
    · intro j _; exact hpiece_meas (2 * j)
  have hF_vol : volume F = ENNReal.ofReal (1 / 2) := by
    rw [measure_biUnion_finset]
    · simp_rw [J, hpiece_vol, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
      congr 1
      dsimp only [h]
      field_simp [hm_r.ne']
    · intro j₁ _ j₂ _ hne
      exact hpiece_disj (by omega)
    · intro j _; exact hpiece_meas (2 * j + 1)
  have hinter_gt : ENNReal.ofReal M < levelSetInteraction (Metric.ball (0 : ℝ) 1) u (1 + s) k l := by
    dsimp only [levelSetInteraction]
    rw [hlevel_k, hlevel_l]
    have hsum_le :
        ∑ j ∈ Finset.range m, ∫⁻ x in I j, ∫⁻ y in J j,
          ENNReal.ofReal (1 / ‖x - y‖ ^ (1 + s)) ≤
        ∫⁻ x in E, ∫⁻ y in F, ENNReal.ofReal (1 / ‖x - y‖ ^ (1 + s)) := by
      have hE_split :
          ∫⁻ x in E, ∫⁻ y in F, ENNReal.ofReal (1 / ‖x - y‖ ^ (1 + s)) =
          ∑ j ∈ Finset.range m, ∫⁻ x in I j, ∫⁻ y in F, ENNReal.ofReal (1 / ‖x - y‖ ^ (1 + s)) :=
        lintegral_biUnion_finset (fun j₁ _ j₂ _ hne => hpiece_disj (by omega))
          (fun j _ => hpiece_meas (2 * j)) _
      rw [hE_split]
      refine Finset.sum_le_sum fun j hj => ?_
      refine setLIntegral_mono' (hpiece_meas (2 * j)) fun x _ => ?_
      exact lintegral_mono_set (Set.subset_biUnion_of_mem hj)
    have hpair_ge : ∀ j ∈ Finset.range m,
        ENNReal.ofReal (h ^ 2 / (2 * h) ^ (1 + s)) ≤
        ∫⁻ x in I j, ∫⁻ y in J j, ENNReal.ofReal (1 / ‖x - y‖ ^ (1 + s)) := by
      intro j _
      have hconst : ENNReal.ofReal (h ^ 2 / (2 * h) ^ (1 + s)) =
          ∫⁻ _ in I j, ∫⁻ _ in J j, ENNReal.ofReal (1 / (2 * h) ^ (1 + s)) := by
        simp only [setLIntegral_const, I, J, hpiece_vol]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      rw [hconst]
      refine setLIntegral_mono_ae (by fun_prop) (Filter.Eventually.of_forall fun x hx => ?_)
      refine setLIntegral_mono_ae (by fun_prop) (Filter.Eventually.of_forall fun y hy => ?_)
      apply ENNReal.ofReal_le_ofReal
      have hyx_pos : 0 < y - x := by
        have h1 : ((2 * j + 1 : ℕ) : ℝ) * h ≤ y := hy.1
        have h2 : x < ((2 * j + 1 : ℕ) : ℝ) * h := hx.2
        linarith
      have hyx_lt : y - x < 2 * h := by
        have h1 : ((2 * j : ℕ) : ℝ) * h ≤ x := hx.1
        have h2 : y < ((2 * j + 2 : ℕ) : ℝ) * h := hy.2
        have h3 : ((2 * j + 2 : ℕ) : ℝ) * h - ((2 * j : ℕ) : ℝ) * h = 2 * h := by
          push_cast; ring
        linarith
      have hnorm : ‖x - y‖ = y - x := by
        rw [Real.norm_eq_abs, abs_sub_comm, abs_of_pos hyx_pos]
      rw [hnorm]
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hyx_pos _)
        (Real.rpow_le_rpow hyx_pos.le hyx_lt.le (by positivity))
    have htotal_ge : ENNReal.ofReal ((1 / 4 : ℝ) * (m : ℝ) ^ s) ≤
        ∫⁻ x in E, ∫⁻ y in F, ENNReal.ofReal (1 / ‖x - y‖ ^ (1 + s)) := by
      have hsum_ge := Finset.sum_le_sum hpair_ge
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_ge
      refine le_trans ?_ (le_trans hsum_ge hsum_le)
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
      apply ENNReal.ofReal_le_ofReal
      have h2h : 2 * h = ((m : ℝ))⁻¹ := by
        dsimp only [h]
        field_simp [hm_r.ne']
      have hcalc : (m : ℝ) * (h ^ 2 / (2 * h) ^ (1 + s)) = (1 / 4 : ℝ) * (m : ℝ) ^ s := by
        rw [h2h, Real.inv_rpow hm_r.le, div_inv_eq_mul, Real.rpow_add hm_r, Real.rpow_one]
        dsimp only [h]
        field_simp [hm_r.ne']
        ring
      linarith
    have hlt_enn : ENNReal.ofReal M < ENNReal.ofReal ((1 / 4 : ℝ) * (m : ℝ) ^ s) := by
      apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      exact lt_of_le_of_lt (le_max_left M 0) hm_gt
    exact lt_of_lt_of_le hlt_enn htotal_ge
  have hsemi_lt : gagliardoSeminorm (Metric.ball (0 : ℝ) 1) u (1 + s) < ⊤ := by
    let P : Fin (2 * m + 1) → Set ℝ := fun idx =>
      if hlt : idx.1 < 2 * m then piece idx.1 else Set.Ico (-1 : ℝ) 0
    have hP_meas : ∀ idx, MeasurableSet (P idx) := by
      intro idx
      by_cases hlt : idx.1 < 2 * m <;> simp [P, hlt, hpiece_meas, measurableSet_Ico]
    have hP_cover : Metric.ball (0 : ℝ) 1 ⊆ ⋃ idx : Fin (2 * m + 1), P idx := by
      intro x hx
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hx
      by_cases hx0 : x < 0
      · exact Set.mem_iUnion.mpr ⟨⟨2 * m, Nat.lt_succ_self _⟩, by simp [P, hx.1.le, hx0]⟩
      · push_neg at hx0
        set i : ℕ := Nat.floor (x / h)
        have hi_lt : i < 2 * m := by
          have hxh : x / h < (2 * m : ℕ) := by
            have : (1 : ℝ) / h = (2 * m : ℕ) := by
              dsimp only [h]; push_cast; field_simp [hm_r.ne']
            calc x / h < 1 / h := div_lt_div_of_pos_right hx.2 hh_pos
              _ = (2 * m : ℕ) := this
          exact (Nat.floor_lt (div_nonneg hx0 hh_pos.le)).mpr hxh
        refine Set.mem_iUnion.mpr ⟨⟨i, Nat.lt_succ_of_lt hi_lt⟩, ?_⟩
        simp only [P, hi_lt, ↓reduceDIte, piece, Set.mem_Ico]
        constructor
        · exact (le_div_iff₀ hh_pos).mp (Nat.floor_le (div_nonneg hx0 hh_pos.le))
        · push_cast; exact (div_lt_iff₀ hh_pos).mp (Nat.lt_floor_add_one (x / h))
    have hu_const_on : ∀ idx, ∀ x ∈ P idx, ∀ y ∈ P idx, u x = u y := by
      intro idx x hx y hy
      by_cases hlt : idx.1 < 2 * m
      · simp only [P, hlt, ↓reduceDIte] at hx hy
        have hmem_E : ∀ z ∈ piece idx.1, z ∈ E ↔ Even idx.1 := by
          intro z hz
          constructor
          · intro hzE
            simp only [E, Set.mem_iUnion, Finset.mem_range] at hzE
            rcases hzE with ⟨j, _, hzj⟩
            have heq : idx.1 = 2 * j := by
              by_contra hne
              exact Set.disjoint_left.mp (hpiece_disj hne) hz hzj
            exact ⟨j, by omega⟩
          · rintro ⟨j, hj⟩
            simp only [E, Set.mem_iUnion, Finset.mem_range]
            exact ⟨j, by omega, by simpa [I, show 2 * j = idx.1 by omega] using hz⟩
        have hmem_F : ∀ z ∈ piece idx.1, z ∈ F ↔ Odd idx.1 := by
          intro z hz
          constructor
          · intro hzF
            simp only [F, Set.mem_iUnion, Finset.mem_range] at hzF
            rcases hzF with ⟨j, _, hzj⟩
            have heq : idx.1 = 2 * j + 1 := by
              by_contra hne
              exact Set.disjoint_left.mp (hpiece_disj hne) hz hzj
            exact ⟨j, heq⟩
          · rintro ⟨j, hj⟩
            simp only [F, Set.mem_iUnion, Finset.mem_range]
            exact ⟨j, by omega, by simpa [J, ← hj] using hz⟩
        by_cases hev : Even idx.1
        · simp [u, (hmem_E x hx).mpr hev, (hmem_E y hy).mpr hev]
        · have hodd : Odd idx.1 := Nat.not_even_iff_odd.mp hev
          simp [u, mt (hmem_E x hx).mp hev, mt (hmem_E y hy).mp hev,
            (hmem_F x hx).mpr hodd, (hmem_F y hy).mpr hodd]
      · simp only [P, hlt, ↓reduceDIte, Set.mem_Ico] at hx hy
        have hnotE : ∀ z : ℝ, z < 0 → z ∉ E := by
          intro z hz hzE
          simp only [E, Set.mem_iUnion, Finset.mem_range] at hzE
          rcases hzE with ⟨j, _, hzj⟩
          have : 0 ≤ z := le_trans (by positivity) hzj.1
          linarith
        have hnotF : ∀ z : ℝ, z < 0 → z ∉ F := by
          intro z hz hzF
          simp only [F, Set.mem_iUnion, Finset.mem_range] at hzF
          rcases hzF with ⟨j, _, hzj⟩
          have : 0 ≤ z := le_trans (by positivity) hzj.1
          linarith
        simp [u, hnotE x hx.2, hnotE y hy.2, hnotF x hx.2, hnotF y hy.2]
    have hu_diff_bound : ∀ x y : ℝ, |u x - u y| ≤ (l - k) + 2 := by
      intro x y
      have hrange : ∀ z : ℝ, k - 1 ≤ u z ∧ u z ≤ l + 1 := by
        intro z
        dsimp only [u]
        split_ifs <;> constructor <;> linarith
      have hx := hrange x
      have hy := hrange y
      rw [abs_le]
      constructor <;> linarith
    have hpair_lt : ∀ idx₁ idx₂ : Fin (2 * m + 1),
        ∫⁻ x in P idx₁, ∫⁻ y in P idx₂,
          ENNReal.ofReal (|u x - u y| / ‖x - y‖ ^ (1 + s)) < ⊤ := by
      intro idx₁ idx₂
      by_cases heq : idx₁ = idx₂
      · subst heq
        have hzero : ∫⁻ x in P idx₁, ∫⁻ y in P idx₁,
            ENNReal.ofReal (|u x - u y| / ‖x - y‖ ^ (1 + s)) = 0 := by
          rw [lintegral_eq_zero_iff (by fun_prop)]
          filter_upwards [ae_restrict_mem (hP_meas idx₁)] with x hx
          change ∫⁻ y in P idx₁, ENNReal.ofReal (|u x - u y| / ‖x - y‖ ^ (1 + s)) = 0
          rw [lintegral_eq_zero_iff (by fun_prop)]
          filter_upwards [ae_restrict_mem (hP_meas idx₁)] with y hy
          simp [hu_const_on idx₁ x hx y hy]
        rw [hzero]
        exact ENNReal.zero_lt_top
      · have hle_const :
            ∫⁻ x in P idx₁, ∫⁻ y in P idx₂,
              ENNReal.ofReal (|u x - u y| / ‖x - y‖ ^ (1 + s)) ≤
            ENNReal.ofReal ((l - k) + 2) *
              ∫⁻ x in P idx₁, ∫⁻ y in P idx₂, ENNReal.ofReal (1 / ‖x - y‖ ^ (1 + s)) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_mono_ae (by fun_prop) (Filter.Eventually.of_forall fun x _ => ?_)
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_mono_ae (by fun_prop) (Filter.Eventually.of_forall fun y _ => ?_)
          rw [← ENNReal.ofReal_mul (by linarith)]
          apply ENNReal.ofReal_le_ofReal
          calc |u x - u y| / ‖x - y‖ ^ (1 + s)
              ≤ ((l - k) + 2) / ‖x - y‖ ^ (1 + s) :=
                div_le_div_of_nonneg_right (hu_diff_bound x y) (Real.rpow_nonneg (norm_nonneg _) _)
            _ = ((l - k) + 2) * (1 / ‖x - y‖ ^ (1 + s)) := by ring
        refine lt_of_le_of_lt hle_const (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
        have hIco_pair : ∀ (a₁ b₁ a₂ b₂ : ℝ), a₁ < b₁ → a₂ < b₂ → (b₁ ≤ a₂ ∨ b₂ ≤ a₁) →
            ∫⁻ x in Set.Ico a₁ b₁, ∫⁻ y in Set.Ico a₂ b₂,
              ENNReal.ofReal (1 / ‖x - y‖ ^ (1 + s)) < ⊤ := by
          intro a₁ b₁ a₂ b₂ h₁ h₂ hor
          rcases hor with hle | hle
          · exact disjoint_interval_kernel_lt_top hs0 hs1 h₁ hle h₂
          · have hswap :
                ∫⁻ x in Set.Ico a₁ b₁, ∫⁻ y in Set.Ico a₂ b₂,
                  ENNReal.ofReal (1 / ‖x - y‖ ^ (1 + s)) =
                ∫⁻ y in Set.Ico a₂ b₂, ∫⁻ x in Set.Ico a₁ b₁,
                  ENNReal.ofReal (1 / ‖y - x‖ ^ (1 + s)) := by
              rw [lintegral_lintegral_swap (by fun_prop)]
              simp_rw [norm_sub_rev]
            rw [hswap]
            exact disjoint_interval_kernel_lt_top hs0 hs1 h₂ hle h₁
        by_cases h1 : idx₁.1 < 2 * m <;> by_cases h2 : idx₂.1 < 2 * m
        · simp only [P, h1, h2, ↓reduceDIte, piece]
          apply hIco_pair
          · have : ((idx₁.1 + 1 : ℕ) : ℝ) * h - (idx₁.1 : ℝ) * h = h := by push_cast; ring
            linarith
          · have : ((idx₂.1 + 1 : ℕ) : ℝ) * h - (idx₂.1 : ℝ) * h = h := by push_cast; ring
            linarith
          · have hne : idx₁.1 ≠ idx₂.1 := fun h => heq (Fin.ext h)
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · left
              have : ((idx₁.1 + 1 : ℕ) : ℝ) ≤ (idx₂.1 : ℝ) := by exact_mod_cast hlt
              exact mul_le_mul_of_nonneg_right this hh_pos.le
            · right
              have : ((idx₂.1 + 1 : ℕ) : ℝ) ≤ (idx₁.1 : ℝ) := by exact_mod_cast hgt
              exact mul_le_mul_of_nonneg_right this hh_pos.le
        · simp only [P, h1, h2, ↓reduceDIte, piece]
          apply hIco_pair
          · have : ((idx₁.1 + 1 : ℕ) : ℝ) * h - (idx₁.1 : ℝ) * h = h := by push_cast; ring
            linarith
          · norm_num
          · right; positivity
        · simp only [P, h1, h2, ↓reduceDIte, piece]
          apply hIco_pair
          · norm_num
          · have : ((idx₂.1 + 1 : ℕ) : ℝ) * h - (idx₂.1 : ℝ) * h = h := by push_cast; ring
            linarith
          · left; positivity
        · exact (heq (Fin.ext (by omega))).elim
    have hcov_le :
        gagliardoSeminorm (Metric.ball (0 : ℝ) 1) u (1 + s) ≤
        ∑ idx₁ : Fin (2 * m + 1), ∑ idx₂ : Fin (2 * m + 1),
          ∫⁻ x in P idx₁, ∫⁻ y in P idx₂,
            ENNReal.ofReal (|u x - u y| / ‖x - y‖ ^ (1 + s)) := by
      dsimp only [gagliardoSeminorm]
      calc ∫⁻ x in Metric.ball (0 : ℝ) 1, ∫⁻ y in Metric.ball (0 : ℝ) 1,
              ENNReal.ofReal (|u x - u y| / ‖x - y‖ ^ (1 + s))
          ≤ ∫⁻ x in ⋃ idx₁ : Fin (2 * m + 1), P idx₁,
              ∫⁻ y in ⋃ idx₂ : Fin (2 * m + 1), P idx₂,
                ENNReal.ofReal (|u x - u y| / ‖x - y‖ ^ (1 + s)) := by
            refine le_trans (setLIntegral_mono' measurableSet_ball fun x _ =>
              lintegral_mono_set hP_cover) (lintegral_mono_set hP_cover)
        _ ≤ ∑ idx₁ : Fin (2 * m + 1), ∫⁻ x in P idx₁,
              ∫⁻ y in ⋃ idx₂ : Fin (2 * m + 1), P idx₂,
                ENNReal.ofReal (|u x - u y| / ‖x - y‖ ^ (1 + s)) := by
            exact (lintegral_iUnion_le _ _).trans_eq (tsum_fintype _)
        _ ≤ ∑ idx₁ : Fin (2 * m + 1), ∫⁻ x in P idx₁,
              ∑ idx₂ : Fin (2 * m + 1), ∫⁻ y in P idx₂,
                ENNReal.ofReal (|u x - u y| / ‖x - y‖ ^ (1 + s)) := by
            refine Finset.sum_le_sum fun idx₁ _ => ?_
            refine setLIntegral_mono' (hP_meas idx₁) fun x _ => ?_
            exact (lintegral_iUnion_le _ _).trans_eq (tsum_fintype _)
        _ = ∑ idx₁ : Fin (2 * m + 1), ∑ idx₂ : Fin (2 * m + 1),
              ∫⁻ x in P idx₁, ∫⁻ y in P idx₂,
                ENNReal.ofReal (|u x - u y| / ‖x - y‖ ^ (1 + s)) := by
            refine Finset.sum_congr rfl fun idx₁ _ => ?_
            exact lintegral_finset_sum _ fun idx₂ _ => by fun_prop
    refine lt_of_le_of_lt hcov_le ?_
    exact ENNReal.sum_lt_top.mpr fun idx₁ _ => ENNReal.sum_lt_top.mpr fun idx₂ _ => hpair_lt idx₁ idx₂
  exact ⟨u, hu_meas, hsemi_lt, hlevel_k.symm ▸ hE_vol, hlevel_l.symm ▸ hF_vol, hinter_gt⟩

end Counterexample

theorem OMA.solution : type_of% @OMA.S_mo_418768.main :=
  ⟨sharp_gagliardo_bound, no_measure_bound⟩
