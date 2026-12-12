import OMAReductions.R_mo_188161_R1

-- Reduction mo-188161.R1.H1.R1 of step mo-188161.R1.H1
-- Credit: @para1lel

namespace OMA.R_mo_188161_R1_H1_R1

open Set MeasureTheory Metric

/-- The determinant volume formula for the image of the unit cube under a surjective map.
See Gover–Krikorian, Linear Algebra Appl. 433 (2010), doi:10.1016/j.laa.2010.01.031. -/
def H1 : Prop :=
  ∀ (m k : ℕ) (L : (Fin m → ℝ) →L[ℝ] (Fin k → ℝ)), Function.Surjective L →
    let weight (J : Finset (Fin m)) := if h : J.card = k then
      |(Matrix.of fun i j : Fin k => L (Pi.single (J.orderEmbOfFin h j) 1) i).det| else 0
    let cube := L '' closedBall 0 1
    0 < volume.real cube ∧ volume.real cube =
      (2 : ℝ) ^ k * ∑ J ∈ (Finset.univ : Finset (Fin m)).powersetCard k, weight J

/-- The same volume formula for a proper signed face, with only the free generators.
Fixing any signs translates the projected zonotope. -/
def H2 : Prop :=
  ∀ (m k : ℕ) (L : (Fin m → ℝ) →L[ℝ] (Fin k → ℝ)),
    ∀ (I : Finset (Fin m)), I.Nonempty → ∀ w : I → Bool,
      let weight (J : Finset (Fin m)) := if h : J.card = k then
        |(Matrix.of fun i j : Fin k => L (Pi.single (J.orderEmbOfFin h j) 1) i).det| else 0
      let face := L '' {z | z ∈ closedBall 0 1 ∧ ∀ j : I, z j = if w j then 1 else -1}
      volume.real face = (2 : ℝ) ^ k * ∑ J ∈ Iᶜ.powersetCard k, weight J

/-- Integrating the number of sets through each point gives their total volume. -/
theorem finite_incidence {E ι : Type*} [MeasurableSpace E] [Nonempty E] [Fintype ι]
    (μ : Measure E) (big : Set E) (hbig : MeasurableSet big) (hfin : μ big ≠ ⊤)
    (s : ι → Set E) (hs : ∀ i, MeasurableSet (s i)) (hsub : ∀ i, s i ⊆ big) :
    ∃ (x : E) (t : Finset ι), (∑ i, μ.real (s i)) ≤ (t.card : ℝ) * μ.real big ∧
      ∀ i ∈ t, x ∈ s i := by
  classical
  let near (x : E) := Finset.univ.filter fun i => x ∈ s i
  obtain ⟨c, hc⟩ := Nat.findGreatest_spec
    (P := fun b : ℕ => ∃ x : E, (near x).card = b)
    (Finset.card_le_univ (near (Classical.choice ‹Nonempty E›)))
    ⟨Classical.choice ‹Nonempty E›, rfl⟩
  have hmax (x : E) : (near x).card ≤ (near c).card := by
    rw [hc]
    exact Nat.le_findGreatest (Finset.card_le_univ (near x)) ⟨x, rfl⟩
  let f (i : ι) := (s i).indicator (1 : E → ℝ)
  have hf (i : ι) : Integrable (f i) μ :=
    (integrable_indicator_iff (hs i)).2
      (integrableOn_const (ne_top_of_le_ne_top hfin (measure_mono (hsub i))))
  have hdom : (fun x => ∑ i, f i x) ≤
      big.indicator (fun _ : E => ((near c).card : ℝ)) := by
    intro x
    have hcount : (∑ i, f i x) = ((near x).card : ℝ) := by
      simp [f, near, Set.indicator_apply, Finset.sum_boole]
    change (∑ i, f i x) ≤ _
    rw [hcount]
    by_cases hx : x ∈ big
    · rw [Set.indicator_of_mem hx]
      exact_mod_cast hmax x
    · rw [Set.indicator_of_notMem hx]
      have hempty : near x = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        exact hx (hsub i (Finset.mem_filter.mp hi).2)
      simp [hempty]
  have hint := integral_mono (integrable_finsetSum Finset.univ fun i _ => hf i)
    ((integrable_indicator_iff hbig).2 (integrableOn_const (μ := μ) hfin)) hdom
  rw [integral_finsetSum _ fun i _ => hf i, integral_indicator_const _ hbig] at hint
  refine ⟨c, near c, ?_, fun i hi => (Finset.mem_filter.mp hi).2⟩
  simpa [f, near, integral_indicator_one, hs, smul_eq_mul, mul_comm] using hint

/-- Double counting the free determinant sets in the weighted sum over fixed coordinates. -/
theorem face_average (m k : ℕ) (weight : Finset (Fin m) → ℝ) :
    ∑ I : Finset (Fin m), (2 : ℝ) ^ (m - I.card) *
          (2 : ℝ) ^ I.card * (∑ J ∈ Iᶜ.powersetCard k, weight J) =
      (2 : ℝ) ^ m * (2 : ℝ) ^ (m - k) *
        ∑ J ∈ (Finset.univ : Finset (Fin m)).powersetCard k, weight J := by
  classical
  let B := (Finset.univ : Finset (Fin m)).powersetCard k
  have hB (I : Finset (Fin m)) : Iᶜ.powersetCard k = B.filter (fun J => I ⊆ Jᶜ) := by
    ext J
    simp [B, Finset.subset_compl_iff_disjoint_right, disjoint_comm, and_comm]
  simp_rw [hB, Finset.sum_filter]
  calc
    _ = ∑ I : Finset (Fin m), (2 : ℝ) ^ m *
        ∑ J ∈ B, if I ⊆ Jᶜ then weight J else 0 := by
      apply Finset.sum_congr rfl
      intro I _
      rw [← pow_add, Nat.sub_add_cancel (by simpa using Finset.card_le_univ I)]
    _ = (2 : ℝ) ^ m * ∑ J ∈ B, ∑ I : Finset (Fin m),
        if I ⊆ Jᶜ then weight J else 0 := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := by
      rw [mul_assoc]
      apply congrArg ((2 : ℝ) ^ m * ·)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro J hJ
      rw [← Finset.sum_filter]
      have hfilter : (Finset.univ : Finset (Finset (Fin m))).filter (fun I => I ⊆ Jᶜ) =
          Jᶜ.powerset := by ext I; simp
      rw [hfilter, Finset.sum_const, nsmul_eq_mul, Finset.card_powerset,
        Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp hJ).2]
      push_cast <;> rfl

theorem exponential_bound {m k n : ℕ} (hn : 2 ≤ n) (hk : 3 * k ≤ m)
    (hm : (3 / Real.log (32 / 27)) * Real.log (n : ℝ) ≤ m) :
    (n : ℝ) * (3 : ℝ) ^ m ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ (m - k) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpos : 0 < Real.log (32 / 27) := Real.log_pos (by norm_num)
  have hk' : 3 * (k : ℝ) ≤ m := by exact_mod_cast hk
  have hmk' : ((m - k : ℕ) : ℝ) = m - k := by
    exact Nat.cast_sub (by omega)
  have hlog : Real.log (32 / 27) = 5 * Real.log 2 - 3 * Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (32 : ℝ) = 2 ^ 5 by norm_num,
      show (27 : ℝ) = 3 ^ 3 by norm_num, Real.log_pow, Real.log_pow]
    norm_num
  have hm' : 3 * Real.log (n : ℝ) ≤ (m : ℝ) * Real.log (32 / 27) := by
    apply (div_le_iff₀ hpos).mp
    simpa only [div_mul_eq_mul_div] using hm
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul hn'.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, hmk']
  rw [hlog] at hm'
  nlinarith [mul_le_mul_of_nonneg_right hk' (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]

theorem main : H1 → H2 → OMA.R_mo_188161_R1.H1 := by
  intro hcube hface
  classical
  refine ⟨3 / Real.log (32 / 27), div_pos (by norm_num) (Real.log_pos (by norm_num)), ?_⟩
  intro m n V r hn _ _ hcod hsize _
  let : IsClosed (V : Set (Fin m → ℝ)) := V.closed_of_finiteDimensional
  let k := Module.finrank ℝ ((Fin m → ℝ) ⧸ V)
  let e : ((Fin m → ℝ) ⧸ V) ≃L[ℝ] (Fin k → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [k])
  let L := e.toContinuousLinearMap.comp V.mkQL
  have hL : Function.Surjective L := e.surjective.comp V.mkQ_surjective
  let cube := L '' closedBall 0 1
  let face (I : Finset (Fin m)) (w : I → Bool) :=
    L '' {z | z ∈ closedBall 0 1 ∧ ∀ j : I, z j = if w j then 1 else -1}
  let weight (J : Finset (Fin m)) := if h : J.card = k then
    |(Matrix.of fun i j : Fin k => L (Pi.single (J.orderEmbOfFin h j) 1) i).det| else 0
  obtain ⟨hpos, hvol⟩ := hcube m k L hL
  change 0 < volume.real cube at hpos
  change volume.real cube = (2 : ℝ) ^ k *
    ∑ J ∈ (Finset.univ : Finset (Fin m)).powersetCard k, weight J at hvol
  have hcube_comp : IsCompact cube := (isCompact_closedBall _ _).image L.continuous
  have hfaces_comp (I : Finset (Fin m)) (w : I → Bool) : IsCompact (face I w) := by
    apply IsCompact.image _ L.continuous
    have hclosed : IsClosed {z : Fin m → ℝ | ∀ j : I, z j = if w j then 1 else -1} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun j => isClosed_eq (continuous_apply (j : Fin m)) continuous_const
    exact (isCompact_closedBall _ _).inter_right hclosed
  have hsub (I : Finset (Fin m)) (w : I → Bool) : face I w ⊆ cube :=
    Set.image_mono fun _ hz => hz.1
  have hfacevol (I : Finset (Fin m)) (w : I → Bool) :
      volume.real (face I w) = (2 : ℝ) ^ k * ∑ J ∈ Iᶜ.powersetCard k, weight J := by
    by_cases hI : I.Nonempty
    · exact hface m k L I hI w
    · have hI' : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
      subst I
      have hEq : face ∅ w = cube := by
        unfold face cube
        congr 1
        ext z
        simp
      simpa only [hEq, Finset.compl_empty] using hvol
  let b (I : Finset (Fin m)) := ∑ w : I → Bool, volume.real (face I w)
  have hb (I : Finset (Fin m)) : b I =
      (2 : ℝ) ^ I.card * ((2 : ℝ) ^ k * ∑ J ∈ Iᶜ.powersetCard k, weight J) := by
    simp [b, hfacevol, nsmul_eq_mul]
  have hmass : (∑ I : Finset (Fin m), (2 : ℝ) ^ (m - I.card) * b I) =
      ((2 : ℝ) ^ m * (2 : ℝ) ^ (m - k)) * volume.real cube := by
    calc
      _ = (2 : ℝ) ^ k * ∑ I : Finset (Fin m), (2 : ℝ) ^ (m - I.card) *
          (2 : ℝ) ^ I.card * (∑ J ∈ Iᶜ.powersetCard k, weight J) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro I _
        rw [hb]
        ring
      _ = _ := by rw [face_average, hvol]; ring
  have hweights : (∑ I : Finset (Fin m), (2 : ℝ) ^ (m - I.card)) = (3 : ℝ) ^ m := by
    simpa [show (1 : ℝ) + 2 = 3 by norm_num] using
      Fintype.sum_pow_mul_eq_add_pow (Fin m) (1 : ℝ) 2
  have hncast : (n : ℝ) * (3 : ℝ) ^ m ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ (m - k) :=
    exponential_bound hn hcod hsize
  have hlarge : ∃ I, (n : ℝ) * volume.real cube ≤ b I := by
    by_contra! hsmall
    have hlt : (∑ I : Finset (Fin m), (2 : ℝ) ^ (m - I.card) * b I) <
        ∑ I : Finset (Fin m), (2 : ℝ) ^ (m - I.card) * ((n : ℝ) * volume.real cube) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        (fun I _ => mul_lt_mul_of_pos_left (hsmall I) (by positivity))
    rw [← Finset.sum_mul, hmass, hweights, ← mul_assoc, mul_comm ((3 : ℝ) ^ m) n] at hlt
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hncast hpos.le)) hlt
  obtain ⟨I, hI⟩ := hlarge
  obtain ⟨c, t, hc, ht⟩ := finite_incidence volume cube hcube_comp.measurableSet
    hcube_comp.measure_ne_top (face I) (fun w => (hfaces_comp I w).measurableSet) (hsub I)
  have hcard : n ≤ t.card := by
    exact_mod_cast le_of_mul_le_mul_right (hI.trans hc) hpos
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin n) (β := ↥t) (by simpa using hcard)
  refine ⟨I, fun i => (f i).val, e.symm c, Subtype.val_injective.comp f.injective, ?_⟩
  intro i
  obtain ⟨z, hz, hzc⟩ := ht (f i).val (f i).property
  exact ⟨z, e.injective (by simpa [L] using hzc), by simpa [mem_closedBall, dist_zero_right] using hz.1,
    hz.2⟩

end OMA.R_mo_188161_R1_H1_R1
