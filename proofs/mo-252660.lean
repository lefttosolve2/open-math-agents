import OMAStatements.S_mo_252660

open OMA.S_mo_252660
open scoped BigOperators

open scoped ENNReal
open MeasureTheory Metric

private theorem shell_count {n : ℕ} {d R : ℝ} (hd : 0 < d) (hR : 0 < R + d / 2)
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (hsep : S.Pairwise fun x y => d ≤ dist x y)
    (t : Finset S) (ht : ∀ x ∈ t, ‖(x : EuclideanSpace ℝ (Fin n))‖ < R) :
    (t.card : ℝ) ≤ ((R + d / 2) / (d / 2)) ^ n := by
  let E := EuclideanSpace ℝ (Fin n)
  let μ : Measure E := volume
  let B (x : S) := ball (x : E) (d / 2)
  have hd' : 0 < d / 2 := by positivity
  have hdisj : (t : Set S).PairwiseDisjoint B := by
    intro x _ y _ hxy
    exact ball_disjoint_ball (by simpa using hsep x.property y.property (Subtype.coe_ne_coe.mpr hxy))
  have hsub : (⋃ x ∈ t, B x) ⊆ ball (0 : E) (R + d / 2) := by
    intro z hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨x, hx, hzx⟩ := hz
    have hzx' : dist z (x : E) < d / 2 := hzx
    rw [mem_ball]
    calc
      dist z 0 ≤ dist z (x : E) + dist (x : E) 0 := dist_triangle _ _ _
      _ < R + d / 2 := by rw [dist_zero_right]; linarith [ht x hx]
  have hvol (x : E) : μ.real (ball x (d / 2)) = μ.real (ball (0 : E) (d / 2)) := by
    simp only [measureReal_def, Measure.addHaar_ball_center]
  have hpos : 0 < μ.real (ball (0 : E) (d / 2)) :=
    ENNReal.toReal_pos (ne_of_gt (measure_ball_pos μ 0 hd')) measure_ball_lt_top.ne
  have hmul : ((R + d / 2) / (d / 2)) * (d / 2) = R + d / 2 :=
    div_mul_cancel₀ _ hd'.ne'
  have hscale : μ.real (ball (0 : E) (R + d / 2)) =
      ((R + d / 2) / (d / 2)) ^ n * μ.real (ball (0 : E) (d / 2)) := by
    conv_lhs => rw [← hmul]
    rw [measureReal_def,
      Measure.addHaar_ball_mul_of_pos μ _ (div_pos hR hd'), ENNReal.toReal_mul]
    simp [E, measureReal_def, ENNReal.toReal_ofReal (by positivity :
      0 ≤ ((R + d / 2) / (d / 2)) ^ n)]
  have hle := measureReal_mono (μ := μ) hsub measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset hdisj (fun _ _ => measurableSet_ball), hscale] at hle
  simp only [B, hvol, Finset.sum_const, nsmul_eq_mul] at hle
  exact le_of_mul_le_mul_right hle hpos

theorem OMA.solution : type_of% @OMA.S_mo_252660.main := by
  intro n d hd f _ hm S h0 hsep
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let shell (x : S) := ⌊‖(x : E)‖ / d⌋₊
  let bound (k : ℕ) : ℝ≥0∞ := if k = 0 then ENNReal.ofReal (f 0)
    else ((2 * (k : ℝ≥0∞) + 3) ^ n) * ENNReal.ofReal (f ((k : ℝ) * d))
  have hlo (x : S) : (shell x : ℝ) * d ≤ ‖(x : E)‖ :=
    (le_div_iff₀ hd).mp (Nat.floor_le (by positivity))
  have hhi (x : S) : ‖(x : E)‖ < ((shell x : ℝ) + 1) * d :=
    (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  change (∑' x : S, ENNReal.ofReal (f ‖(x : E)‖)) ≤ ∑' k, bound k
  rw [ENNReal.tsum_eq_iSup_sum, iSup_le_iff]
  intro t
  rw [← Finset.sum_fiberwise_of_maps_to (t := t.image shell)
    (fun x hx => Finset.mem_image_of_mem shell hx)]
  calc
    _ ≤ ∑ k ∈ t.image shell, bound k := by
      apply Finset.sum_le_sum
      intro k _
      let u := t.filter fun x => shell x = k
      change (∑ x ∈ u, ENNReal.ofReal (f ‖(x : E)‖)) ≤ bound k
      have hnorm (x : S) (hx : x ∈ u) : ‖(x : E)‖ < ((k : ℝ) + 1) * d := by
        simpa [(Finset.mem_filter.mp hx).2] using hhi x
      by_cases hk : k = 0
      · subst k
        have hu : u ⊆ {⟨0, h0⟩} := by
          intro x hx
          apply Finset.mem_singleton.mpr
          apply Subtype.ext
          by_contra hn
          have h := hsep x.property h0 hn
          change d ≤ dist (x : E) 0 at h
          rw [dist_zero_right] at h
          exact (not_lt_of_ge h) (by simpa using hnorm x hx)
        simpa [bound] using Finset.sum_le_sum_of_subset
          (f := fun x : S => ENNReal.ofReal (f ‖(x : E)‖)) hu
      · have hk' : d ≤ (k : ℝ) * d := by
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
          nlinarith
        have hcard := shell_count hd (R := ((k : ℝ) + 1) * d) (by positivity) S hsep u hnorm
        have heq : (((k : ℝ) + 1) * d + d / 2) / (d / 2) = 2 * (k : ℝ) + 3 := by
          apply (div_eq_iff (by positivity : d / 2 ≠ 0)).mpr
          ring
        rw [heq] at hcard
        have hc : (u.card : ℝ≥0∞) ≤ (2 * (k : ℝ≥0∞) + 3) ^ n := by
          have h : ENNReal.ofReal ((2 * (k : ℝ) + 3) ^ n) =
              (2 * (k : ℝ≥0∞) + 3) ^ n := by
            rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_mul (by positivity)]
            norm_num
          simpa only [h, ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hcard
        rw [show bound k = _ from if_neg hk]
        calc
          _ ≤ ∑ x ∈ u, ENNReal.ofReal (f ((k : ℝ) * d)) := by
            apply Finset.sum_le_sum
            intro x hx
            have h := hlo x
            rw [(Finset.mem_filter.mp hx).2] at h
            exact ENNReal.ofReal_le_ofReal (hm hk' (hk'.trans h) h)
          _ = (u.card : ℝ≥0∞) * ENNReal.ofReal (f ((k : ℝ) * d)) := by
            simp [nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_left hc _
    _ ≤ ∑' k, bound k := ENNReal.sum_le_tsum _
