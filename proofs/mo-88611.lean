import OMAStatements.S_mo_88611

/- Test the row with its own restriction above x, or with the whole row at x = 1. -/

namespace OneSided

open Set MeasureTheory
open OMA.S_mo_88611

theorem necessity (G L R : ℝ → ℝ → ℝ) (x : ℝ) (hx : x ∈ Icc 0 1)
    (hg : ContinuousOn (G x) (Icc 0 1)) (hfac : FactorsAt G L R x) :
    ∀ v ∈ Icc 0 1, x < v ∨ x = 1 → G x v = 0 := by
  let b : ℝ := if x = 1 then 0 else x
  have hb0 : 0 ≤ b := by dsimp [b]; split_ifs <;> linarith [hx.1]
  have hb1 : b < 1 := by
    dsimp [b]
    split_ifs with hh
    · norm_num
    · exact lt_of_le_of_ne hx.2 hh
  have hsub : Icc b 1 ⊆ Icc 0 1 := by
    intro t ht
    exact ⟨hb0.trans ht.1, ht.2⟩
  have hg' : ContinuousOn (G x) (Icc b 1) := hg.mono hsub
  let f : ℝ → ℝ := (Ioc b 1).indicator (G x)
  have hf : Integrable f volume :=
    (integrable_indicator_iff measurableSet_Ioc).2 (hg'.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have houter : (∫ u in Ioc x 1, L x u * ∫ v in Ioc 0 x, R u v * f v) = 0 := by
    by_cases hh : x = 1
    · simp [hh]
    · have hins (u : ℝ) : (∫ v in Ioc 0 x, R u v * f v) = 0 := by
        calc
          (∫ v in Ioc 0 x, R u v * f v) = ∫ _ : ℝ in Ioc 0 x, (0 : ℝ) := by
            apply setIntegral_congr_fun measurableSet_Ioc
            intro t ht
            have hn : t ∉ Ioc b 1 := by
              intro hp
              exact (not_lt_of_ge ht.2) (by simpa only [b, if_neg hh] using hp.1)
            simp [f, indicator_of_notMem hn]
          _ = 0 := by simp
      simp [hins]
  have htest := (hfac f hf.integrableOn).2.2
  rw [houter] at htest
  have hsq : (∫ t in Ioc b 1, G x t * G x t) = 0 := by
    have hmul : (fun t => G x t * f t) = (Ioc b 1).indicator (fun t => G x t * G x t) := by
      funext t
      by_cases ht : t ∈ Ioc b 1 <;> simp [f, ht]
    have hbsub : Ioc b 1 ⊆ Ioc 0 1 := fun t ht => ⟨hb0.trans_lt ht.1, ht.2⟩
    rw [hmul, integral_indicator measurableSet_Ioc, Measure.restrict_restrict_of_subset hbsub] at htest
    exact htest
  have hgSq : ContinuousOn (fun t => G x t * G x t) (Icc b 1) := hg'.mul hg'
  have hSqFin : IntegrableOn (fun t => G x t * G x t) (Ioc b 1) :=
    hgSq.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hae : (fun t => G x t * G x t) =ᵐ[volume.restrict (Ioc b 1)] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun t => mul_self_nonneg (G x t))
      hSqFin).1 hsq
  rw [restrict_Ioc_eq_restrict_Icc] at hae
  have hpt := Measure.eqOn_Icc_of_ae_eq volume hb1.ne hae hgSq continuousOn_const
  intro v hv h
  have hvb : b ≤ v := by
    rcases h with h | h
    · have hx1 : x ≠ 1 := fun h1 => (not_lt_of_ge hv.2) (h1 ▸ h)
      simpa only [b, if_neg hx1] using h.le
    · simpa only [b, if_pos h] using hv.1
  exact mul_self_eq_zero.mp (hpt (show v ∈ Icc b 1 from ⟨hvb, hv.2⟩))

end OneSided

open Set MeasureTheory Topology Filter TopologicalSpace
open scoped ENNReal
noncomputable section
namespace OneSided
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [SeparableSpace E]

private def atoms (E : Type) [NormedAddCommGroup E] [SeparableSpace E] (n : ℕ) : E :=
  if n = 0 then 0 else denseSeq E (n - 1)

private def unitAtom (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [SeparableSpace E]
    (k : ℕ) : E :=
  ‖atoms E k.unpair.2‖⁻¹ • atoms E k.unpair.2

private theorem unitAtom_norm (k : ℕ) : ‖unitAtom E k‖ ≤ 1 := by
  unfold unitAtom
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact inv_mul_le_one_of_le₀ le_rfl (by positivity)

/- Approximate residuals geometrically. Pairing the step with a dense index puts all selected atoms beyond any prescribed cutoff. -/
private theorem expansion (g : E) (N : ℕ) :
    ∃ (b : ℕ → ℕ) (c : ℕ → ℝ), Function.Injective b ∧ (∀ n, N ≤ b n) ∧
    Summable (fun n => ‖c n‖) ∧ HasSum (fun n => c n • unitAtom E (b n)) g := by
  have approx (v : E) : ∃ i, ‖v - atoms E i‖ ≤ (1/2:ℝ) * ‖v‖ := by
    by_cases hv : v = 0
    · exact ⟨0, by simp [hv, atoms]⟩
    obtain ⟨i, hi⟩ := (denseRange_denseSeq E).exists_dist_lt v
      (show 0 < (1/2:ℝ) * ‖v‖ by positivity)
    exact ⟨i+1, by simpa [atoms, dist_eq_norm] using hi.le⟩
  choose j hj using approx
  let a : ℕ → E := Nat.rec g (fun _ v => v - atoms E (j v))
  have step (n : ℕ) : a (n+1) = a n - atoms E (j (a n)) := rfl
  have bd (n : ℕ) : ‖a n‖ ≤ (1/2:ℝ)^n * ‖g‖ := by
    induction n with
    | zero => simp [a]
    | succ n ih =>
      rw [step, pow_succ', mul_assoc]
      exact (hj (a n)).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  have sm : Summable fun n => ‖a n‖ :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) bd
      ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right _)
  let b := fun n => Nat.pair (N+n) (j (a n))
  let c := fun n => ‖atoms E (j (a n))‖
  have key (n : ℕ) : c n • unitAtom E (b n) = a n - a (n+1) := by
    simp only [c, b, unitAtom, Nat.unpair_pair, step, sub_sub_cancel]
    by_cases h : atoms E (j (a n)) = 0
    · simp [h]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]
  have cs : Summable (fun n => ‖c n‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
      (sm.add ((summable_nat_add_iff 1).mpr sm))
    intro n
    change ‖‖atoms E (j (a n))‖‖ ≤ ‖a n‖ + ‖a (n+1)‖
    rw [norm_norm]
    simpa only [step, sub_sub_cancel] using norm_sub_le (a n) (a (n+1))
  refine ⟨b, c, ?_, fun n => le_trans (Nat.le_add_right N n) (Nat.left_le_pair _ _), cs, ?_⟩
  · intro m n h
    simpa [b] using congrArg (fun k => k.unpair.1) h
  simp_rw [key]
  have ds : Summable fun n => ‖a n - a (n+1)‖ :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sub_le _ _)
      (sm.add ((summable_nat_add_iff 1).mpr sm))
  rw [hasSum_iff_tendsto_nat_of_summable_norm ds]
  simp_rw [Finset.sum_range_sub']
  have lim : Tendsto a atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr sm.tendsto_atTop_zero
  simpa only [sub_zero, show a 0 = g from rfl] using tendsto_const_nhds (x := a 0) |>.sub lim

private def edge (n : ℕ) : ℝ := 1 - (1/2:ℝ)^n
private def cell (n : ℕ) := Ioc (edge n) (edge (n+1))

private theorem edge_strict : StrictMono edge := by
  apply strictMono_nat_of_lt_succ
  intro n
  simp only [edge, pow_succ]
  linarith [show (0:ℝ) < (1/2:ℝ)^n by positivity]

private theorem separate : Pairwise (fun i j => Disjoint (cell i) (cell j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro u hu hv
  rcases lt_or_gt_of_ne hij with h|h
  · exact hv.1.not_ge (hu.2.trans (edge_strict.monotone h))
  · exact hu.1.not_ge (hv.2.trans (edge_strict.monotone h))

private theorem onCells {X : Type} [Zero X] (s : ℕ → Set ℝ)
    (hd : Pairwise (fun i j => Disjoint (s i) (s j))) (v : ℕ → X) :
    ∃ h : ℝ → X, (∀ i u, u ∈ s i → h u = v i) ∧ (∀ u, u ∉ ⋃ i, s i → h u = 0) := by
  classical
  refine ⟨fun u => if h : ∃ i, u ∈ s i then v h.choose else 0, ?_, ?_⟩
  · intro i u hu
    have h : ∃ i, u ∈ s i := ⟨i, hu⟩
    simp only [dif_pos h]
    exact congrArg v (by by_contra hne; exact Set.disjoint_left.mp (hd hne) h.choose_spec hu)
  · intro u hu
    exact dif_neg (mt mem_iUnion.mpr hu)

private theorem width_pos (k : ℕ) : 0 < volume.real (cell k) := by
  rw [cell, Real.volume_real_Ioc]
  exact lt_of_lt_of_le (sub_pos.mpr (edge_strict (Nat.lt_succ_self k))) (le_max_left _ _)

private theorem evaluateStep (x : ℝ) (b : ℕ → ℕ) (hb : Function.Injective b)
    (hs : ∀ n, cell (b n) ⊆ Ioc x 1)
    (l : ℝ → ℝ) (z : ℕ → ℝ) (hz : Summable (fun n => ‖z n‖))
    (hl : ∀ i u, u ∈ cell (b i) → l u = z i / volume.real (cell (b i)))
    (hout : ∀ u, u ∉ ⋃ i, cell (b i) → l u = 0) :
    IntegrableOn l (Ioc x 1) ∧ (∫ u in Ioc x 1, l u) = ∑' n, z n := by
  let s := fun n => cell (b n)
  let A := ⋃ n, s n
  have hA : A ⊆ Ioc x 1 := iUnion_subset hs
  have ms (n : ℕ) : MeasurableSet (s n) := measurableSet_Ioc
  have mA : MeasurableSet A := MeasurableSet.iUnion ms
  have ds : Pairwise (fun i j => Disjoint (s i) (s j)) := fun _ _ h => separate (hb.ne h)
  have hx (n : ℕ) : Set.EqOn l (fun _ => z n / volume.real (s n)) (s n) :=
    fun u hu => hl n u hu
  have hi : IntegrableOn l A := by
    apply integrableOn_iUnion_of_summable_integral_norm
    · intro i
      have hf : volume (s i) ≠ ⊤ := by unfold s cell; rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
      exact (integrableOn_const hf).congr_fun (hx i).symm (ms i)
    · apply hz.congr
      intro n
      have hv : 0 < volume.real (s n) := width_pos _
      have hy : Set.EqOn (fun u => ‖l u‖) (fun _ => ‖z n / volume.real (s n)‖) (s n) :=
        fun _ h => congrArg norm (hx n h)
      rw [setIntegral_congr_fun (ms n) hy, setIntegral_const, smul_eq_mul, norm_div,
        Real.norm_of_nonneg hv.le]
      field_simp
  have eq : A.indicator l = l := by
    funext u
    exact indicator_apply_eq_self.mpr (hout u)
  constructor
  · have ht := (integrable_indicator_iff mA).mpr hi
    rw [eq] at ht
    exact ht.integrableOn
  · calc
      _ = ∫ u in Ioc x 1, A.indicator l u := by rw [eq]
      _ = ∫ u in A, l u := by rw [setIntegral_indicator mA, inter_eq_self_of_subset_right hA]
      _ = _ := by
        rw [integral_iUnion ms ds hi]
        apply tsum_congr
        intro n
        have hv : 0 < volume.real (s n) := width_pos _
        rw [setIntegral_congr_fun (ms n) (hx n), setIntegral_const, smul_eq_mul]
        field_simp
/- Allocate mass cᵢ uniformly on its selected interval. Integrating against any continuous linear functional now reads the absolutely summable expansion. -/

private theorem synthesis :
    ∃ R : ℝ → E, (∀ u, ‖R u‖ ≤ 1) ∧ ∀ x : ℝ, x < 1 → ∀ g : E,
      ∃ l : ℝ → ℝ, IntegrableOn l (Ioc x 1) ∧ ∀ F : E →L[ℝ] ℝ,
        IntegrableOn (fun u => l u * F (R u)) (Ioc x 1) ∧
        (∫ u in Ioc x 1, l u * F (R u)) = F g := by
  obtain ⟨R, hR, hR'⟩ := onCells cell separate (unitAtom E)
  refine ⟨R, ?_, ?_⟩
  · intro u
    by_cases h : u ∈ ⋃ n, cell n
    · obtain ⟨n, hn⟩ := mem_iUnion.mp h
      rw [hR n u hn]
      exact unitAtom_norm n
    · simp [hR' u h]
  intro x hx g
  have lim : Tendsto edge atTop (𝓝 1) := by
    have t := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    unfold edge
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub t
  obtain ⟨N, hN⟩ := (lim.eventually (lt_mem_nhds hx)).exists
  obtain ⟨b, c, hb, hbn, cs, sum⟩ := expansion g N
  have hs (n : ℕ) : cell (b n) ⊆ Ioc x 1 := by
    apply Ioc_subset_Ioc
    · exact (show x < edge N from hN).le.trans (edge_strict.monotone (hbn n))
    · exact sub_le_self _ (by positivity)
  have sep : Pairwise (fun i j => Disjoint (cell (b i)) (cell (b j))) :=
    fun _ _ h => separate (hb.ne h)
  obtain ⟨l, hl, lz⟩ := onCells _ sep (fun i => c i / volume.real (cell (b i)))
  refine ⟨l, (evaluateStep x b hb hs l c cs hl lz).1, ?_⟩
  intro F
  let z := fun n => F (c n • unitAtom E (b n))
  have hz : Summable (fun n => ‖z n‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (cs.mul_left ‖F‖)
    intro n
    apply (F.le_opNorm _).trans
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) (unitAtom_norm _))
      (norm_nonneg _)
  have hzsum : HasSum z (F g) := F.hasSum sum
  rw [← hzsum.tsum_eq]
  apply evaluateStep x b hb hs _ _ hz
  · intro i u hu
    simp only [hl i u hu, hR _ _ hu, z, map_smul, smul_eq_mul]
    ring
  · intro u hu
    simp [lz u hu]

private abbrev Row := C(Icc (0:ℝ) 1, ℝ)
private def clip : ℝ → Icc (0:ℝ) 1 := projIcc 0 1 zero_le_one

private theorem testIntegral (x : ℝ) (f : ℝ → ℝ) (hf : IntegrableOn f (Ioc 0 x)) :
    ∃ F : Row →L[ℝ] ℝ, ∀ r : Row,
      IntegrableOn (fun v => r (clip v) * f v) (Ioc 0 x) ∧
      F r = ∫ v in Ioc 0 x, r (clip v) * f v := by
  have hi (r : Row) : IntegrableOn (fun v => r (clip v) * f v) (Ioc 0 x) :=
    hf.bdd_mul (r.continuous.comp (show Continuous clip from continuous_projIcc)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => r.norm_coe_le_norm (clip v))
  let A : Row →ₗ[ℝ] ℝ :=
    { toFun := fun r => ∫ v in Ioc 0 x, r (clip v) * f v
      map_add' := by
        intro r s
        simp only [ContinuousMap.add_apply, add_mul]
        exact integral_add (hi r) (hi s)
      map_smul' := by
        intro c r
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]
        exact integral_const_mul c _ }
  let C := ∫ v in Ioc 0 x, ‖f v‖
  have hb (r : Row) : ‖A r‖ ≤ C * ‖r‖ := by
    change ‖∫ v in Ioc 0 x, r (clip v) * f v‖ ≤ _
    rw [mul_comm C]
    unfold C
    rw [← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono (hi r).norm (hf.norm.const_mul _) ?_
    intro v
    simp only [norm_mul]
    exact mul_le_mul_of_nonneg_right (r.norm_coe_le_norm _) (norm_nonneg _)
  exact ⟨A.mkContinuous C hb, fun r => ⟨hi r, rfl⟩⟩

open OMA.S_mo_88611

theorem converse :
    ∃ R : ℝ → ℝ → ℝ, (∀ u, Continuous (R u) ∧ ∀ v, |R u v| ≤ 1) ∧
      ∀ G : ℝ → ℝ → ℝ, (∀ x ∈ Icc 0 1, ContinuousOn (G x) (Icc 0 1)) →
        (∀ x ∈ Icc 0 1, ∀ v ∈ Icc 0 1, x < v ∨ x = 1 → G x v = 0) →
        ∃ L : ℝ → ℝ → ℝ, ∀ x ∈ Icc 0 1,
          IntegrableOn (L x) (Ioc x 1) ∧ FactorsAt G L R x := by
  obtain ⟨r, hr, hh⟩ := synthesis (E := Row)
  let R := fun u v => r u (clip v)
  refine ⟨R, fun u => ⟨(r u).continuous.comp continuous_projIcc, fun v =>
    ((r u).norm_coe_le_norm (clip v)).trans (hr u)⟩, ?_⟩
  intro G hg hv
  have rows (x : ℝ) : ∃ l : ℝ → ℝ, x ∈ Icc 0 1 →
      IntegrableOn l (Ioc x 1) ∧ FactorsAt G (fun _ => l) R x := by
    by_cases hx : x ∈ Icc (0:ℝ) 1
    swap
    · exact ⟨0, fun h => (hx h).elim⟩
    rcases lt_or_eq_of_le hx.2 with hlt | rfl
    · let g : Row := ⟨(Icc (0:ℝ) 1).domRestrict (G x), continuousOn_iff_continuous_domRestrict.mp (hg x hx)⟩
      obtain ⟨l, hl, h⟩ := hh x hlt g
      refine ⟨l, fun _ => ⟨hl, ?_⟩⟩
      intro f hf
      obtain ⟨F, hF⟩ := testIntegral x f (hf.mono_set (Ioc_subset_Ioc le_rfl hx.2))
      have id (u : ℝ) : F (r u) = ∫ v in Ioc 0 x, R u v * f v := (hF (r u)).2
      have out := h F
      simp_rw [id] at out
      refine ⟨fun u _ => (hF (r u)).1, out.1, ?_⟩
      rw [out.2, (hF g).2]
      calc
        _ = ∫ v in Ioc 0 x, G x v * f v := by
          apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
            (Ioc_subset_Ioc le_rfl hx.2)
          intro v h
          have hvx : x < v := lt_of_not_ge fun hle => h.2 ⟨h.1.1, hle⟩
          rw [hv x hx v ⟨h.1.1.le, h.1.2⟩ (.inl hvx), zero_mul]
        _ = _ := by
          apply setIntegral_congr_fun measurableSet_Ioc
          intro v h
          have hv' : v ∈ Icc (0:ℝ) 1 := ⟨h.1.le, h.2.trans hx.2⟩
          change G x v * f v = G x (projIcc 0 1 zero_le_one v) * f v
          rw [projIcc_of_mem zero_le_one hv']
    · refine ⟨0, fun _ => ⟨integrableOn_zero, ?_⟩⟩
      intro f hf
      refine ⟨?_, ?_, ?_⟩
      · simp
      · simp
      · simp only [Ioc_self, setIntegral_empty]
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro v h
        rw [hv 1 hx v ⟨h.1.le, h.2⟩ (.inr rfl), zero_mul]
  choose L hL using rows
  exact ⟨L, fun x hx => hL x hx⟩

end OneSided
end

theorem OMA.solution : type_of% @OMA.S_mo_88611.main :=
  ⟨OneSided.necessity, OneSided.converse⟩
