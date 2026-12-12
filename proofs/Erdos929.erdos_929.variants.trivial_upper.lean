import FormalConjectures.ErdosProblems.«929»

/-! The periodic-error argument of Vestige, Witek-ops and SulkBash.
Use the count at the end of a period as the normalization, and bound
the error over one period by its maximum absolute value. -/
open Nat Filter Erdos929 in
theorem OMA.solution : type_of% @Erdos929.erdos_929.variants.trivial_upper := by
  classical
  intro k
  apply S_le
  let d := 2 * (k+1)!
  set p := AllHaveSmallPrimeFactor (k+1) k
  have hd : 2 ≤ d := Nat.le_mul_of_pos_right _ (factorial_pos _)
  have hp : p 1 := fun i hi => by
    have := Finset.mem_Icc.mp hi
    exact ⟨_,minFac_prime (by omega),(minFac_le (by omega)).trans (by omega),minFac_dvd _⟩
  have per n : p (d+n) = p n := propext <| forall₂_congr fun i _ => exists_congr fun q =>
    and_congr_right fun h => and_congr_right fun l => by
      rw [add_assoc, Nat.dvd_add_right ((dvd_factorial h.pos l).mul_left 2)]
  let c := (count p d : ℝ) / d
  have h : 0 < count p d :=
    zero_lt_of_lt ((count_lt_count_succ_iff.mpr hp).trans_le (count_monotone p hd))
  let e (n : ℕ) := (count p n : ℝ) - n*c
  have he : Function.Periodic e d := fun n => by
    simp only [e,add_comm n,count_add,per,cast_add,add_mul]
    unfold c
    field_simp
    ring
  obtain ⟨B,hB⟩ := ((Set.finite_Iio d).image (fun n => |e n|)).bddAbove
  refine ⟨c,by unfold c; positivity,?_⟩
  rw [Set.HasDensity,← add_zero c]
  refine (tendsto_const_nhds.add (squeeze_zero_norm (f := fun n : ℕ => e n/n)
    (fun n => ?_) (tendsto_const_div_atTop_nhds_zero_nat B))).congr' ?_
  · simpa [abs_div] using div_le_div_of_nonneg_right (hB
      ⟨_,mod_lt n (by omega),congrArg abs (he.map_mod_nat n)⟩) n.cast_nonneg
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Set.partialDensity, Set.inter_univ, Set.univ_inter, Set.ncard_Iio_nat,
    show {m | p m} ∩ Set.Iio n = ↑((Finset.range n).filter p) by ext; simp [and_comm],
    Set.ncard_coe_finset,← count_eq_card_filter_range]
  unfold e
  field_simp
  ring
