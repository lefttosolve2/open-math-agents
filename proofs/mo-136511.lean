import OMAStatements.S_mo_136511
import Mathlib

open MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_136511

noncomputable def gp (k j : ℕ) : Time :=
  ⟨min ((j : ℝ) / 2 ^ k) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩

theorem gp_val (k j : ℕ) (hj : j ≤ 2 ^ k) : ((gp k j : Time) : ℝ) = (j : ℝ) / 2 ^ k := by
  simp only [gp]
  apply min_eq_left
  rw [div_le_one (by positivity)]
  exact_mod_cast hj

theorem gp_mono (k : ℕ) : Monotone (gp k) := by
  intro i j hij
  change min ((i : ℝ) / 2 ^ k) 1 ≤ min ((j : ℝ) / 2 ^ k) 1
  apply min_le_min_right
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast hij

theorem gp_double (k j : ℕ) : gp (k + 1) (2 * j) = gp k j := by
  apply Subtype.ext
  simp only [gp]
  congr 1
  rw [pow_succ]; push_cast; field_simp

noncomputable def DD {X : Type} [MetricSpace X] (f : Time → X) (k : ℕ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (2 ^ k), edist (f (gp k (j + 1))) (f (gp k j))

theorem sum_two_mul (h : ℕ → ℝ≥0∞) (m : ℕ) :
    ∑ i ∈ Finset.range (2 * m), h i = ∑ j ∈ Finset.range m, (h (2 * j + 1) + h (2 * j)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

theorem DD_mono {X : Type} [MetricSpace X] (f : Time → X) : Monotone (DD f) := by
  apply monotone_nat_of_le_succ
  intro k
  unfold DD
  rw [pow_succ, mul_comm, sum_two_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← gp_double k (j + 1), ← gp_double k j, show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
  exact edist_triangle _ _ _

theorem tele (h : ℕ → ℝ≥0∞) (a : ℕ → ℕ) (ha : Monotone a) (N : ℕ) :
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.Ico (a i) (a (i + 1)), h j =
      ∑ j ∈ Finset.Ico (a 0) (a N), h j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Ico_consecutive _ (ha (Nat.zero_le _))
      (ha (Nat.le_succ _))]

theorem grid_sum {X : Type} [MetricSpace X] (f : Time → X) (k : ℕ) (a : ℕ → ℕ)
    (ha : Monotone a) (hb : ∀ i, a i ≤ 2 ^ k) (N : ℕ) :
    ∑ i ∈ Finset.range N, edist (f (gp k (a (i + 1)))) (f (gp k (a i))) ≤ DD f k := by
  calc _ ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.Ico (a i) (a (i + 1)),
        edist (f (gp k j)) (f (gp k (j + 1))) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [edist_comm]
        exact edist_le_Ico_sum_edist (fun j => f (gp k j)) (ha (Nat.le_succ i))
    _ = ∑ j ∈ Finset.Ico (a 0) (a N), edist (f (gp k j)) (f (gp k (j + 1))) := tele _ a ha N
    _ ≤ ∑ j ∈ Finset.range (2 ^ k), edist (f (gp k j)) (f (gp k (j + 1))) := by
        apply Finset.sum_le_sum_of_subset
        intro j hj
        rw [Finset.mem_Ico] at hj
        rw [Finset.mem_range]
        exact lt_of_lt_of_le hj.2 (hb N)
    _ = DD f k := by
        unfold DD
        refine Finset.sum_congr rfl fun j _ => edist_comm _ _

theorem var_le {X : Type} [MetricSpace X] (f : Time → X) (hf : Continuous f) :
    eVariationOn f univ ≤ ⨆ k, DD f k := by
  refine iSup_le fun p => ?_
  obtain ⟨N, u, hu, -⟩ := p
  simp only
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have huc := CompactSpace.uniformContinuous_of_continuous hf
  set ε' : ℝ := (ε : ℝ) / (2 * N + 1) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuous_iff.1 huc ε' hε'0
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  let a : ℕ → ℕ := fun i => ⌊((u i : Time) : ℝ) * 2 ^ k⌋₊
  have ha : Monotone a := by
    intro i j hij
    apply Nat.floor_mono
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact hu hij
  have hb : ∀ i, a i ≤ 2 ^ k := by
    intro i
    apply Nat.floor_le_of_le
    have := (u i).2.2
    calc ((u i : Time) : ℝ) * 2 ^ k ≤ 1 * 2 ^ k := by
          apply mul_le_mul_of_nonneg_right this (by positivity)
      _ = ((2 ^ k : ℕ) : ℝ) := by push_cast; ring
  have hclose : ∀ i, edist (f (u i)) (f (gp k (a i))) ≤ ENNReal.ofReal ε' := by
    intro i
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    apply le_of_lt
    apply hδf
    rw [Subtype.dist_eq, gp_val k (a i) (hb i), Real.dist_eq]
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    have hfl := Nat.floor_le (show 0 ≤ ((u i : Time) : ℝ) * 2 ^ k by
      have := (u i).2.1; positivity)
    have hlt := Nat.lt_floor_add_one (((u i : Time) : ℝ) * 2 ^ k)
    have e1 : (a i : ℝ) / 2 ^ k ≤ ((u i : Time) : ℝ) := by
      rw [div_le_iff₀ h2k]; exact hfl
    have e2 : ((u i : Time) : ℝ) - (a i : ℝ) / 2 ^ k < 1 / 2 ^ k := by
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ h2k]; linarith
    have e3 : (1 : ℝ) / 2 ^ k = (1 / 2) ^ k := by rw [div_pow, one_pow]
    rw [abs_of_nonneg (by linarith)]
    linarith
  calc ∑ i ∈ Finset.range N, edist (f (u (i + 1))) (f (u i))
      ≤ ∑ i ∈ Finset.range N, (edist (f (gp k (a (i + 1)))) (f (gp k (a i))) +
          2 * ENNReal.ofReal ε') := by
        refine Finset.sum_le_sum fun i _ => ?_
        calc edist (f (u (i + 1))) (f (u i))
            ≤ edist (f (u (i + 1))) (f (gp k (a (i + 1)))) +
              edist (f (gp k (a (i + 1)))) (f (u i)) := edist_triangle _ _ _
          _ ≤ edist (f (u (i + 1))) (f (gp k (a (i + 1)))) +
              (edist (f (gp k (a (i + 1)))) (f (gp k (a i))) + edist (f (gp k (a i))) (f (u i))) :=
              add_le_add_right (edist_triangle _ _ _) _
          _ ≤ ENNReal.ofReal ε' + (edist (f (gp k (a (i + 1)))) (f (gp k (a i))) +
              ENNReal.ofReal ε') := by
              gcongr
              · exact hclose (i + 1)
              · rw [edist_comm]; exact hclose i
          _ = _ := by ring
    _ = ∑ i ∈ Finset.range N, edist (f (gp k (a (i + 1)))) (f (gp k (a i))) +
          N * (2 * ENNReal.ofReal ε') := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (⨆ k, DD f k) + ε := by
        gcongr
        · exact (grid_sum f k a ha hb N).trans (le_iSup (DD f) k)
        · have : (N : ℝ≥0∞) * (2 * ENNReal.ofReal ε') = ENNReal.ofReal (N * (2 * ε')) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
            simp
          rw [this, ← ENNReal.ofReal_coe_nnreal]
          apply ENNReal.ofReal_le_ofReal
          rw [hε']
          have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
          rw [mul_div_assoc', mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [NNReal.coe_nonneg ε]

theorem part_le {X : Type} [MetricSpace X] (f : Time → X) (n : ℕ) (u : Partition n) :
    partitionSum (fun a b => edist (f a) (f b)) n u ≤ eVariationOn f univ := by
  unfold partitionSum
  apply eVariationOn.sum_le (u := fun i => atIndex u i)
  · intro i j hij
    apply u.2
    change min i n ≤ min j n
    exact min_le_min_right _ hij
  · intro i; trivial

noncomputable def dyPart (k : ℕ) : Partition (2 ^ k) :=
  ⟨fun j => gp k j.val, fun i j hij => gp_mono k hij⟩

theorem dyPart_sum (d : Time → Time → ℝ≥0∞) (k : ℕ) :
    partitionSum d (2 ^ k) (dyPart k) =
      ∑ j ∈ Finset.range (2 ^ k), d (gp k (j + 1)) (gp k j) := by
  unfold partitionSum
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  simp only [atIndex, dyPart, Fin.clamp]
  rw [min_eq_left (by omega), min_eq_left (by omega)]


end OMA.S_mo_136511

open OMA.S_mo_136511

theorem OMA.solution : type_of% @OMA.S_mo_136511.main := by
  intro G X _ _ _ _ μ T γ hT hγ
  have hmeas : ∀ a b : Time, Measurable fun g => edist (T g (γ a)) (T g (γ b)) := by
    intro a b
    apply Continuous.measurable
    apply Continuous.edist
    · exact hT.comp (continuous_id.prodMk continuous_const)
    · exact hT.comp (continuous_id.prodMk continuous_const)
  have hcont : ∀ g, Continuous (T g ∘ γ) := fun g =>
    (hT.comp (continuous_const.prodMk continuous_id)).comp hγ
  apply le_antisymm
  · refine iSup_le fun n => iSup_le fun u => ?_
    unfold partitionSum
    rw [← lintegral_finsetSum _ (fun i _ => hmeas _ _)]
    apply lintegral_mono
    intro g
    exact part_le (T g ∘ γ) n u
  · calc ∫⁻ g, eVariationOn (T g ∘ γ) univ ∂μ ≤ ∫⁻ g, ⨆ k, DD (T g ∘ γ) k ∂μ :=
          lintegral_mono fun g => var_le _ (hcont g)
      _ = ⨆ k, ∫⁻ g, DD (T g ∘ γ) k ∂μ := by
          apply lintegral_iSup
          · intro k
            unfold DD
            exact Finset.measurable_sum _ fun j _ => hmeas _ _
          · intro k k' hkk' g
            exact DD_mono _ hkk'
      _ ≤ _ := by
          refine iSup_le fun k => ?_
          refine le_trans (le_of_eq ?_) (le_iSup_of_le (2 ^ k) (le_iSup_of_le (dyPart k) le_rfl))
          rw [dyPart_sum]
          unfold DD
          exact lintegral_finsetSum _ (fun i _ => hmeas _ _)
