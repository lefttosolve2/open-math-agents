import OMAStatements.S_mo_228786
namespace MOProof
open Filter Set
open scoped Topology
abbrev Seq := BoundedContinuousFunction ℕ ℝ

lemma seq_complete (s : Set Seq) (hs : s.Nonempty) (hb : BddAbove s) :
    ∃ a, IsLUB s a := by
  classical
  obtain ⟨b, hb⟩ := hb
  obtain ⟨c, hc⟩ := hs
  have bdd (n : ℕ) : BddAbove ((fun x : Seq => x n) '' s) :=
    ⟨b n, by rintro _ ⟨x, hx, rfl⟩; exact hb hx n⟩
  let a : ℕ → ℝ := fun n => sSup ((fun x : Seq => x n) '' s)
  have low (n) : c n ≤ a n := le_csSup (bdd n) ⟨c, hc, rfl⟩
  have high (n) : a n ≤ b n := csSup_le ⟨c n, c, hc, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hb hx n)
  let A : Seq := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete a (‖b‖ + ‖c‖)
    (fun n => by rw [Real.norm_eq_abs, abs_le]; constructor
                 · linarith [low n, c.neg_norm_le_apply n, norm_nonneg b]
                 · linarith [high n, b.apply_le_norm n, norm_nonneg c])
  refine ⟨A, ?_, ?_⟩
  · intro x hx n
    exact le_csSup (bdd n) ⟨x, hx, rfl⟩
  · intro x hx n
    exact csSup_le ⟨c n, c, hc, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hx hy n)

noncomputable def limseq (U : Ultrafilter ℕ) (x : Seq) : ℝ := limUnder (U : Filter ℕ) x

lemma limseq_tendsto (U : Ultrafilter ℕ) (x : Seq) :
    Tendsto x (U : Filter ℕ) (𝓝 (limseq U x)) := by
  apply tendsto_nhds_limUnder
  obtain ⟨r, hr, ht⟩ := (isCompact_Icc : IsCompact (Icc (-‖x‖) ‖x‖)).ultrafilter_le_nhds (U.map x)
    (by rw [Ultrafilter.coe_map, le_principal_iff, mem_map]; exact Eventually.of_forall
          (fun n => ⟨x.neg_norm_le_apply n, x.apply_le_norm n⟩))
  exact ⟨r, ht⟩

noncomputable def limlinear (U : Ultrafilter ℕ) : Seq →ₗ[ℝ] ℝ where
  toFun := limseq U
  map_add' x y := tendsto_nhds_unique (limseq_tendsto U (x + y))
    ((limseq_tendsto U x).add (limseq_tendsto U y))
  map_smul' r x := tendsto_nhds_unique (limseq_tendsto U (r • x))
    ((limseq_tendsto U x).const_smul r)

lemma lim_const (U : Ultrafilter ℕ) (r : ℝ) :
    limlinear U (BoundedContinuousFunction.const ℕ r) = r :=
  tendsto_nhds_unique (limseq_tendsto U _) tendsto_const_nhds

lemma lim_mono (U : Ultrafilter ℕ) {x y : Seq} (h : x ≤ y) :
    limlinear U x ≤ limlinear U y :=
  le_of_tendsto_of_tendsto (limseq_tendsto U x) (limseq_tendsto U y) (Eventually.of_forall h)

lemma lim_abs (U : Ultrafilter ℕ) (x : Seq) : limlinear U |x| = |limlinear U x| :=
  tendsto_nhds_unique (limseq_tendsto U _) (limseq_tendsto U x).abs

lemma lim_sup (U : Ultrafilter ℕ) (x y : Seq) :
    limlinear U (x ⊔ y) = max (limlinear U x) (limlinear U y) :=
  tendsto_nhds_unique (limseq_tendsto U _) ((limseq_tendsto U x).max (limseq_tendsto U y))

noncomputable def cutseq (m : ℕ) : Seq :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun n => if n ≤ m then 1 else 0) 1
    (by intro n; split_ifs <;> norm_num)

lemma prefix_lim (U : Ultrafilter ℕ) (hu : (U : Filter ℕ) ≤ atTop) (m : ℕ) :
    limlinear U (cutseq m) = 0 := by
  apply tendsto_nhds_unique (limseq_tendsto U _)
  apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) (U : Filter ℕ) (𝓝 0)).congr'
  apply hu
  filter_upwards [eventually_gt_atTop m] with n hn
  simp [cutseq, not_le.mpr hn]

lemma nonband (U : Ultrafilter ℕ) (hu : (U : Filter ℕ) ≤ atTop) :
    ∃ s : Set Seq, s.Nonempty ∧
      (∀ x ∈ s, 0 ≤ x ∧ x ∈ LinearMap.ker (limlinear U)) ∧
      ∃ a, IsLUB s a ∧ a ∉ LinearMap.ker (limlinear U) := by
  refine ⟨range cutseq, ⟨cutseq 0, mem_range_self 0⟩, ?_, BoundedContinuousFunction.const ℕ 1, ?_, ?_⟩
  · rintro _ ⟨m, rfl⟩
    constructor
    · intro n; change 0 ≤ if n ≤ m then (1 : ℝ) else 0; split_ifs <;> norm_num
    · exact prefix_lim U hu m
  · constructor
    · rintro _ ⟨m, rfl⟩ n
      change (if n ≤ m then (1 : ℝ) else 0) ≤ 1
      split_ifs <;> norm_num
    · intro x hx n
      have h := hx (mem_range_self n) n
      simpa [cutseq] using h
  · change limlinear U (BoundedContinuousFunction.const ℕ 1) ≠ 0
    rw [lim_const]; norm_num

lemma solid (U : Ultrafilter ℕ) (x y : Seq) (h : |x| ≤ |y|)
    (hy : y ∈ LinearMap.ker (limlinear U)) : x ∈ LinearMap.ker (limlinear U) := by
  change limlinear U x = 0
  change limlinear U y = 0 at hy
  have hh := lim_mono U h
  rw [lim_abs, lim_abs, hy, abs_zero] at hh
  exact abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))

lemma quotient_order (U : Ultrafilter ℕ) :
    ∃ e : (Seq ⧸ LinearMap.ker (limlinear U)) ≃ₗ[ℝ] ℝ,
      ∀ x y : Seq,
        e ((LinearMap.ker (limlinear U)).mkQ x) ≤ e ((LinearMap.ker (limlinear U)).mkQ y) ↔
          ∃ k ∈ LinearMap.ker (limlinear U), x ≤ y + k := by
  let L := limlinear U
  have surj : Function.Surjective L := fun r => ⟨BoundedContinuousFunction.const ℕ r, lim_const U r⟩
  refine ⟨L.quotKerEquivOfSurjective surj, ?_⟩
  intro x y
  change L x ≤ L y ↔ ∃ k ∈ LinearMap.ker L, x ≤ y + k
  constructor
  · intro h
    refine ⟨(x - y) ⊔ 0, ?_, ?_⟩
    · change limlinear U ((x - y) ⊔ 0) = 0
      rw [lim_sup, map_sub, map_zero, max_eq_right (sub_nonpos.mpr h)]
    · intro n
      have hh : x n - y n ≤ max (x n - y n) 0 := le_max_left _ _
      change x n ≤ y n + max (x n - y n) 0
      linarith
  · rintro ⟨k, hk, hh⟩
    have h := lim_mono U hh
    change L k = 0 at hk
    change L x ≤ L (y + k) at h
    simpa [map_add, hk] using h

end MOProof

theorem OMA.solution : type_of% @OMA.S_mo_228786.main := by
  refine ⟨MOProof.seq_complete, ?_⟩
  let U := Ultrafilter.of (Filter.atTop : Filter ℕ)
  have hu : (U : Filter ℕ) ≤ Filter.atTop := Ultrafilter.of_le _
  exact ⟨U, hu, MOProof.limlinear U, MOProof.limseq_tendsto U,
    MOProof.solid U, MOProof.nonband U hu, MOProof.quotient_order U⟩