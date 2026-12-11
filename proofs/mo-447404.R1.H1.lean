import OMAReductions.R_mo_447404_R1

-- Credit: @bigdegenenergy

open Set Filter OnePoint Function
open scoped Topology

namespace SquareOrbitArc

private def squareMap : OnePoint ℂ → OnePoint ℂ := OnePoint.map (fun z : ℂ => z ^ 2)

private def orbit (z : ℂ) : Set (OnePoint ℂ) :=
  {w | ∃ n : ℕ, 1 ≤ n ∧ w = squareMap^[n] (z : OnePoint ℂ)}

private lemma iterate_square (z : ℂ) (n : ℕ) :
    squareMap^[n] (z : OnePoint ℂ) = ((z ^ (2 ^ n : ℕ) : ℂ) : OnePoint ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ, pow_mul]
    rfl

private lemma orbit_subset_powers (z : ℂ) :
    orbit z ⊆ range (fun n : ℕ => ((z ^ (2 ^ n : ℕ) : ℂ) : OnePoint ℂ)) := by
  rintro w ⟨n, -, rfl⟩
  exact ⟨n, (iterate_square z n).symm⟩

private lemma countable_of_limit {s : Set (OnePoint ℂ)}
    {u : ℕ → OnePoint ℂ} {a : OnePoint ℂ} (hs : s ⊆ range u)
    (hu : Tendsto u atTop (𝓝 a)) : (closure s).Countable :=
  ((countable_range u).insert a).mono
    (closure_minimal (hs.trans (subset_insert a _)) hu.isCompact_insert_range.isClosed)

private lemma orbit_off_circle {z : ℂ} (hz : ‖z‖ ≠ 1) : (closure (orbit z)).Countable := by
  have ht : Tendsto (fun n : ℕ => (2 : ℕ) ^ n) atTop atTop :=
    (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).tendsto_atTop
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · exact countable_of_limit (orbit_subset_powers z)
      (OnePoint.continuous_coe.continuousAt.tendsto.comp
        ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt).comp ht))
  · have hd : Tendsto (fun n : ℕ => dist (z ^ (2 ^ n : ℕ)) 0) atTop atTop := by
      simp_rw [dist_zero_right, norm_pow]
      exact (tendsto_pow_atTop_atTop_of_one_lt hgt).comp ht
    have hu := tendsto_cocompact_of_tendsto_dist_comp_atTop (0 : ℂ) hd
    have hinf := OnePoint.tendsto_coe_infty (X := ℂ)
    rw [coclosedCompact_eq_cocompact] at hinf
    exact countable_of_limit (orbit_subset_powers z) (hinf.comp hu)

private lemma orbit_at_root {z : ℂ} {m : ℕ} (hm : 0 < m) (hz : z ^ m = 1) :
    (closure (orbit z)).Countable := by
  have hf : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hz⟩
  have hfin := hf.finite_powers.image ((↑) : ℂ → OnePoint ℂ)
  refine hfin.countable.mono (closure_minimal ?_ hfin.isClosed)
  rintro w ⟨n, -, rfl⟩
  exact ⟨z ^ (2 ^ n : ℕ), ⟨2 ^ n, rfl⟩, (iterate_square z n).symm⟩

private lemma arc_uncountable {A : Set ℂ} (e : A ≃ₜ Icc (0 : ℝ) 1) : ¬ A.Countable := by
  intro h
  let : Countable A := h.to_subtype
  have hr : (Icc (0 : ℝ) 1).Countable :=
    (countable_range (fun a : A => (e a : ℝ))).mono (by
      intro t ht
      exact ⟨e.symm ⟨t, ht⟩, congrArg Subtype.val (e.apply_symm_apply ⟨t, ht⟩)⟩)
  have hzero := hr.measure_zero MeasureTheory.volume
  rw [Real.volume_Icc] at hzero
  norm_num at hzero

private lemma square_fiber_countable (w : OnePoint ℂ) :
    {z : ℂ | ((z ^ 2 : ℂ) : OnePoint ℂ) = w}.Countable := by
  let S : Set ℂ := {z | ((z ^ 2 : ℂ) : OnePoint ℂ) = w}
  change S.Countable
  by_cases he : S.Nonempty
  · obtain ⟨a, ha⟩ := he
    refine ((countable_singleton (-a)).insert a).mono ?_
    intro z hz
    have hza : ((z ^ 2 : ℂ) : OnePoint ℂ) = ((a ^ 2 : ℂ) : OnePoint ℂ) := hz.trans ha.symm
    simpa only [mem_insert_iff, mem_singleton_iff] using
      sq_eq_sq_iff_eq_or_eq_neg.mp (OnePoint.coe_injective hza)
  · rw [not_nonempty_iff_eq_empty.mp he]
    exact countable_empty

private lemma square_preimage_countable {K : Set (OnePoint ℂ)} (hK : K.Countable) :
    {z : ℂ | ((z ^ 2 : ℂ) : OnePoint ℂ) ∈ K}.Countable := by
  refine (hK.biUnion (t := fun w _ => {z : ℂ | ((z ^ 2 : ℂ) : OnePoint ℂ) = w})
    (fun w _ => square_fiber_countable w)).mono ?_
  intro z hz
  exact mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨hz, rfl⟩⟩

private lemma arc_on_circle_root {A : Set ℂ} (e : A ≃ₜ Icc (0 : ℝ) 1)
    (hunit : ∀ z ∈ A, ‖z‖ = 1) : ∃ z ∈ A, ∃ m : ℕ, 0 < m ∧ z ^ m = 1 := by
  by_cases hneg : (-1 : ℂ) ∈ A
  · exact ⟨-1, hneg, 2, by decide, neg_one_sq⟩
  have hexp (z : ℂ) (hz : z ∈ A) : Complex.exp ((z.arg : ℂ) * Complex.I) = z := by
    simpa [hunit z hz] using Complex.norm_mul_exp_arg_mul_I z
  have hslit : A ⊆ Complex.slitPlane := by
    intro z hz
    refine Complex.mem_slitPlane_iff_arg.mpr ⟨?_, ?_⟩
    · intro hp
      have h := hexp z hz
      rw [hp, Complex.exp_pi_mul_I] at h
      exact hneg (by rw [h]; exact hz)
    · intro he
      simpa [he] using hunit z hz
  let : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have hpre : IsPreconnected A := by
    have hr : range (fun t : Icc (0 : ℝ) 1 => (e.symm t : ℂ)) = A := by
      ext z
      constructor
      · rintro ⟨t, rfl⟩
        exact (e.symm t).property
      · intro hz
        exact ⟨e ⟨z, hz⟩, congrArg Subtype.val (e.symm_apply_apply ⟨z, hz⟩)⟩
    rw [← hr]
    exact isPreconnected_range (continuous_subtype_val.comp e.symm.continuous)
  have hinj : Set.InjOn Complex.arg A := by
    intro x hx y hy hxy
    rw [← hexp x hx, ← hexp y hy, hxy]
  obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ Complex.arg '' A, ∃ b ∈ Complex.arg '' A, a < b := by
    by_contra! h
    have hsub : (Complex.arg '' A).Subsingleton := fun a ha b hb =>
      le_antisymm (h b hb a ha) (h a ha b hb)
    exact arc_uncountable e (countable_of_injective_of_countable_image hinj hsub.countable)
  have hp := Real.pi_pos
  obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn ((div_lt_div_iff_of_pos_right hp).mpr hab)
  have hmid : (q : ℝ) * Real.pi ∈ Complex.arg '' A :=
    (hpre.image _ (Complex.continuousOn_arg.mono hslit)).ordConnected.out ha hb
      ⟨((div_lt_iff₀ hp).mp hqa).le, ((lt_div_iff₀ hp).mp hqb).le⟩
  obtain ⟨z, hz, hzarg⟩ := hmid
  refine ⟨z, hz, 2 * q.den, Nat.mul_pos (by decide) q.den_pos, ?_⟩
  rw [← hexp z hz, hzarg]
  push_cast
  exact Complex.exp_rat_mul_pi_mul_I_pow_two_mul_den q

private theorem no_common_orbit_closure (A : Set ℂ) (K : Set (OnePoint ℂ))
    (e : A ≃ₜ Icc (0 : ℝ) 1) (h : ∀ z ∈ A, closure (orbit z) = K) : False := by
  have hK : ¬ K.Countable := by
    intro hc
    apply arc_uncountable e
    refine (square_preimage_countable hc).mono ?_
    intro z hz
    change ((z ^ 2 : ℂ) : OnePoint ℂ) ∈ K
    rw [← h z hz]
    exact subset_closure ⟨1, le_rfl, by simpa only [pow_one] using (iterate_square z 1).symm⟩
  have hunit : ∀ z ∈ A, ‖z‖ = 1 := by
    intro z hz
    by_contra hn
    exact hK (h z hz ▸ orbit_off_circle hn)
  obtain ⟨z, hz, m, hm, hr⟩ := arc_on_circle_root e hunit
  exact hK (h z hz ▸ orbit_at_root hm hr)

end SquareOrbitArc

theorem OMA.solution : OMA.R_mo_447404_R1.H1 := by
  intro A K he h
  obtain ⟨e⟩ := he
  exact SquareOrbitArc.no_common_orbit_closure A K e h
