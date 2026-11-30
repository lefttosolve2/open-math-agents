import OMAStatements.S_arxiv_2609_36133

open Set MeasureTheory OMA.S_arxiv_2609_36133
open scoped ENNReal
namespace OMASlicing

theorem cost_puncture_ambient (G : Set Plane) (Ω : ℝ → Set Plane) (p : Plane) :
    cost (G \ {p}) Ω = cost G Ω := by
  let : NullSingletonClass (Measure.hausdorffMeasure 1 : Measure Plane) :=
    Measure.nullSingletonClass_hausdorff Plane zero_lt_one
  unfold cost
  apply lintegral_congr
  intro t
  rw [show (G \ {p}) ∩ frontier (Ω t) = (G ∩ frontier (Ω t)) \ {p} by ext z; simp; tauto]
  exact measure_sdiff_null (measure_singleton p)

theorem cost_puncture_slices (G : Set Plane) (Ω : ℝ → Set Plane) (p : Plane) :
    cost (G \ {p}) (fun t => Ω t \ {p}) = cost (G \ {p}) Ω := by
  unfold cost
  apply lintegral_congr
  intro t
  have hu : IsOpen ({p} : Set Plane)ᶜ := isClosed_singleton.isOpen_compl
  have he := frontier_inter_open_inter (s := Ω t) hu
  congr 1
  change (G ∩ ({p} : Set Plane)ᶜ) ∩ frontier (Ω t ∩ ({p} : Set Plane)ᶜ) =
    (G ∩ ({p} : Set Plane)ᶜ) ∩ frontier (Ω t)
  rw [inter_assoc, inter_comm ({p} : Set Plane)ᶜ, he,
    inter_comm (frontier (Ω t)), ← inter_assoc]

theorem value_puncture (G : Set Plane) (p : Plane) :
    slicingValue (G \ {p}) = slicingValue G := by
  unfold slicingValue
  congr 1
  ext c
  constructor
  · rintro ⟨Ω, hΩ, hc⟩
    refine ⟨Ω, ⟨?_,hΩ.2⟩, (cost_puncture_ambient G Ω p).symm.trans hc⟩
    intro t ht
    obtain ⟨hs, hm, hv⟩ := hΩ.1 t ht
    exact ⟨hs.trans sdiff_subset,hm,hv⟩
  · rintro ⟨Ω, hΩ, hc⟩
    refine ⟨fun t => Ω t \ {p}, ⟨?_,?_⟩,
      (cost_puncture_slices G Ω p).trans ((cost_puncture_ambient G Ω p).trans hc)⟩
    · intro t ht
      obtain ⟨hs, hm, hv⟩ := hΩ.1 t ht
      exact ⟨sdiff_subset_sdiff_left hs, hm.diff (measurableSet_singleton _),
        (measure_sdiff_null (measure_singleton p) : volume (Ω t \ {p}) = volume (Ω t)).trans hv⟩
    · intro s hs t ht hst
      exact sdiff_subset_sdiff_left (hΩ.2 s hs t ht hst)

theorem disc_area : volume unitDisc = 1 := by
  unfold unitDisc
  rw [Complex.volume_ball, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2,
    Real.sq_sqrt (by positivity)]
  rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi, ← ENNReal.ofReal_mul (by positivity)]
  rw [div_mul_cancel₀ 1 Real.pi_ne_zero, ENNReal.ofReal_one]

theorem punctured_not_disc : ¬ IsDisc (unitDisc \ {0}) := by
  rintro ⟨c,R,_,hG⟩
  have hcv : Convex ℝ (unitDisc \ {0}) := hG.symm ▸ convex_ball c R
  let r := Real.sqrt (1/Real.pi)
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  let x : Plane := ((r/2 : ℝ) : ℂ)
  have hx0 : x ≠ 0 := by
    change ((r/2 : ℝ) : ℂ) ≠ 0
    exact_mod_cast (ne_of_gt (half_pos hr))
  have hx : x ∈ unitDisc := by
    change dist x 0 < r
    rw [dist_zero_right]
    simpa [x, abs_of_pos hr] using half_lt_self hr
  have hnx : -x ∈ unitDisc := by
    change dist (-x) 0 < r
    rw [dist_zero_right, norm_neg, ← dist_zero_right]
    exact hx
  have hmid := hcv (show x ∈ unitDisc \ {0} from ⟨hx,hx0⟩)
    (show -x ∈ unitDisc \ {0} from ⟨hnx,neg_ne_zero.mpr hx0⟩)
    (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num)
    (show (1/2:ℝ)+1/2=1 by norm_num)
  rw [smul_neg, add_neg_cancel] at hmid
  exact hmid.2 rfl

end OMASlicing

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2609_36133.main) := by
  intro h
  let G : Set Plane := unitDisc \ {0}
  have ho : IsOpen G := Metric.isOpen_ball.sdiff isClosed_singleton
  have hb : Bornology.IsBounded G := Metric.isBounded_ball.subset sdiff_subset
  have hv : volume G = 1 := (measure_sdiff_null (measure_singleton 0)).trans OMASlicing.disc_area
  exact OMASlicing.punctured_not_disc ((h G ho hb hv).2.2.mp (OMASlicing.value_puncture unitDisc 0))
