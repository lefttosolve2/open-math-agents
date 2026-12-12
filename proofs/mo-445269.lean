import OMAStatements.S_mo_445269

namespace OMA.S_mo_445269
open BoxIntegral BoxIntegral.IntegrationParams Filter
open scoped MeasureTheory
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private def cube (m : ℕ) : Box (Fin m) := ⟨0, 1, fun _ => zero_lt_one⟩

-- Every gauge sum of a function taking values in C is a convex combination
-- of values in C, even when the function is not absolutely integrable.
omit [CompleteSpace E] in
private lemma gauge_mean {m : ℕ} {g : (Fin m → ℝ) → E} {a : E} {C : Set E}
    (hc : IsClosed C) (hv : Convex ℝ C)
    (hg : HasIntegral (cube m) GP g BoxAdditiveMap.volume a)
    (h : ∀ x ∈ Box.Icc (cube m), g x ∈ C) : a ∈ C := by
  refine hc.mem_of_tendsto hg.tendsto ?_
  filter_upwards [GP.eventually_isPartition (cube m)] with p hp
  have hs := (MeasureTheory.volume (α := Fin m → ℝ)).toBoxAdditive.sum_partition_boxes
    le_top hp
  have hsum : ∑ J ∈ p.boxes, ∏ j, (J.upper j - J.lower j) = (1 : ℝ) := by
    simp only [Box.volume_apply] at hs
    simpa [cube] using hs
  simp only [integralSum, BoxAdditiveMap.volume_apply]
  exact hv.sum_mem (fun J _ => Finset.prod_nonneg fun j _ =>
    sub_nonneg.mpr (J.lower_le_upper j)) hsum (fun J _ => h _ (p.tag_mem_Icc J))

-- The difference of the two face integrals is the integral of a constant.
private lemma face_value {m : ℕ} {u v : (Fin m → ℝ) → E} {d : E}
    (hu : ContinuousOn u (Box.Icc (cube m))) (hv : ContinuousOn v (Box.Icc (cube m)))
    (hd : ∀ y ∈ Box.Icc (cube m), u y - v y = d) :
    integral (cube m) GP u BoxAdditiveMap.volume -
      integral (cube m) GP v BoxAdditiveMap.volume = d := by
  have hi : HasIntegral (cube m) GP (u - v) BoxAdditiveMap.volume d := by
    have he : Set.EqOn (u - v) (fun _ => d) (Box.Icc (cube m)) := fun _ hy => hd _ hy
    rw [hasIntegral_congr _ GP he (Set.eqOn_refl (BoxAdditiveMap.volume (E := E)) _) _]
    simpa [BoxAdditiveMap.volume_apply, cube] using
      (hasIntegral_const (I := cube m) (l := GP) (vol := BoxAdditiveMap.volume) d)
  exact ((integrable_of_continuousOn GP hu MeasureTheory.volume).hasIntegral.sub
    (integrable_of_continuousOn GP hv MeasureTheory.volume).hasIntegral).unique hi

omit [CompleteSpace E] in
private lemma gauge_mean_off_countable {m : ℕ} [NeZero m] {g : (Fin m → ℝ) → E} {a : E}
    {C : Set E} {s : Set (Fin m → ℝ)} (hC : C.Nonempty) (hc : IsClosed C)
    (hv : Convex ℝ C) (hs : s.Countable) (hg : HasIntegral (cube m) GP g BoxAdditiveMap.volume a)
    (h : ∀ x ∈ Box.Icc (cube m) \ s, g x ∈ C) : a ∈ C := by
  classical
  obtain ⟨w,hw⟩ := hC
  let G := fun x => if x ∈ s then w else g x
  have he : g =ᵐ[MeasureTheory.volume.restrict (cube m)] G := by
    apply MeasureTheory.ae_restrict_of_ae
    filter_upwards [hs.ae_notMem MeasureTheory.volume] with x hx
    exact (if_neg hx).symm
  refine gauge_mean hc hv (HasIntegral.congr_ae hg he rfl) ?_
  intro x hx
  by_cases hxs : x ∈ s
  · simpa [G,hxs] using hw
  simpa [G,hxs] using h x ⟨hx,hxs⟩

end
end OMA.S_mo_445269

open OMA.S_mo_445269 BoxIntegral BoxIntegral.IntegrationParams in
theorem OMA.solution : type_of% @OMA.S_mo_445269.main := by
  intro E _ _ _ n C hC hc hv f D s d hs hf hD hd h
  let I := cube (n + 1)
  have hS : (s ∩ Box.Icc I).Countable := hs.mono Set.inter_subset_left
  have hI := hasIntegral_GP_divergence_of_forall_hasDerivWithinAt I f D _ hS
    (fun x hx => hf x hx.2) (fun x hx => hD x ⟨hx.1,fun hs' => hx.2 ⟨hs',hx.1⟩⟩)
  have hflux : (∑ i,
      (integral (I.face i) GP (fun x => f (i.insertNth (I.upper i) x) i) BoxAdditiveMap.volume -
        integral (I.face i) GP (fun x => f (i.insertNth (I.lower i) x) i) BoxAdditiveMap.volume)) =
      ∑ i, d i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : ContinuousOn (fun x => f x i) (Box.Icc I) := continuousOn_pi.mp hf i
    exact face_value (m := n)
      (Box.continuousOn_face_Icc hi (Set.right_mem_Icc.mpr (I.lower_le_upper i)))
      (Box.continuousOn_face_Icc hi (Set.left_mem_Icc.mpr (I.lower_le_upper i))) (hd i)
  rw [hflux] at hI
  exact gauge_mean_off_countable hC hc hv hs hI h
