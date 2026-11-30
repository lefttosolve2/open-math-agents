import OMAStatements.S_mo_221657

open Set OMA.S_mo_221657

private lemma init_eq (T : ℝ) (hT : 0 < T) (x v z w : ℝ → ℝ)
    (hx : oscillatorOn T x v) (hz : oscillatorOn T z w)
    (hopp : ∀ t ∈ Icc 0 T, v t + w t = 0) :
    equilibrium (x 0) (v 0) := by
  let s := Icc (0 : ℝ) T
  have h0 : 0 ∈ s := ⟨le_rfl, hT.le⟩
  have hu := uniqueDiffOn_Icc hT
  have hsum (t : ℝ) (ht : t ∈ s) : x t + z t = x 0 + z 0 := by
    have hh (a : ℝ) (ha : a ∈ s) :
        HasDerivWithinAt (fun t => x t + z t) 0 s a :=
      hopp a ha ▸ ((hx a ha).1.add (hz a ha).1)
    exact (convex_Icc 0 T).is_const_of_fderivWithin_eq_zero
      (fun a ha => (hh a ha).differentiableWithinAt)
      (fun a ha => by simpa using (hh a ha).hasFDerivWithinAt.fderivWithin (hu a ha)) ht h0
  have hsq (t : ℝ) (ht : t ∈ s) : x t ^ 2 + z t ^ 2 = 4 * (x t + z t) := by
    have hp := ((hx t ht).2.add (hz t ht).2).derivWithin (hu t ht)
    change derivWithin (fun t => v t + w t) s t = _ at hp
    have hn : HasDerivWithinAt (fun t => v t + w t) 0 s t :=
      (hasDerivWithinAt_const t s (0 : ℝ)).congr hopp (hopp t ht)
    linarith [hn.derivWithin (hu t ht)]
  have hpair (t : ℝ) (ht : t ∈ s) : x t = x 0 ∨ x t = z 0 := by
    have Hsum := hsum t ht
    have Hsq := hsq t ht
    have H0 := hsq 0 h0
    have hprod : (x t - x 0) * (x t - z 0) = 0 := by
      linear_combination (Hsq - H0 + (4 - (z t - x t + x 0 + z 0)) * Hsum) / 2
    exact (mul_eq_zero.mp hprod).imp sub_eq_zero.mp sub_eq_zero.mp
  have hc : ContinuousOn x s := fun t ht => (hx t ht).1.continuousWithinAt
  have hpre : IsPreconnected (x '' s) := (convex_Icc 0 T).isPreconnected.image x hc
  have hfin : (x '' s).Finite :=
    (Set.finite_singleton (z 0)).insert (x 0) |>.subset (by
      rintro _ ⟨t, ht, rfl⟩
      simpa using hpair t ht)
  have heq (t : ℝ) (ht : t ∈ s) : x t = x 0 := by
    by_contra h
    exact hfin.not_infinite (hpre.infinite_of_nontrivial
      ⟨x t, ⟨t, ht, rfl⟩, x 0, ⟨0, h0, rfl⟩, h⟩)
  have hv (t : ℝ) (ht : t ∈ s) : v t = 0 := by
    have hconst : HasDerivWithinAt x 0 s t :=
      (hasDerivWithinAt_const t s (x 0)).congr heq (heq t ht)
    exact ((hx t ht).1.derivWithin (hu t ht)).symm.trans (hconst.derivWithin (hu t ht))
  have hconst : HasDerivWithinAt v 0 s 0 :=
    (hasDerivWithinAt_const 0 s (0 : ℝ)).congr hv (hv 0 h0)
  have hp := ((hx 0 h0).2.derivWithin (hu 0 h0)).symm.trans (hconst.derivWithin (hu 0 h0))
  have hprod : x 0 * (x 0 - 4) = 0 := by linear_combination hp
  exact ⟨(mul_eq_zero.mp hprod).imp id sub_eq_zero.mp, hv 0 h0⟩

theorem OMA.solution : type_of% @OMA.S_mo_221657.main := by
  constructor
  · intro T x v z w hT hx hz h0 hne
    by_contra! h
    have hc : ∀ t ∈ Icc 0 T, v t + w t = 0 := by
      intro t ht
      rcases ht.1.eq_or_lt with he | hp
      · rwa [← he]
      · exact h t ⟨hp, ht.2⟩
    exact hne.elim (fun hn => hn (init_eq T hT x v z w hx hz hc))
      (fun hn => hn (init_eq T hT z w x v hz hx (fun t ht => by rw [add_comm, hc t ht])))
  · refine ⟨fun _ => 4, fun _ => 0, fun _ => 4, fun _ => 0, ?_, ?_, ?_, ?_, by simp⟩
    all_goals norm_num [oscillatorOn, hasDerivWithinAt_const]
