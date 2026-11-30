import OMAStatements.S_mo_96538
import Mathlib

open MeasureTheory Filter Topology

namespace OMA.S_mo_96538

noncomputable section

private structure Shift3 where
  val : ℤ → Fin 3

private lemma shift3_ext {x y : Shift3} (h : ∀ k, x.val k = y.val k) : x = y := by
  cases x; cases y; congr; funext k; exact h k

private def d0 (a b : Fin 3) : ℝ := |(a.val : ℝ) - (b.val : ℝ)|

private lemma d0_nonneg (a b : Fin 3) : 0 ≤ d0 a b := abs_nonneg _
private lemma d0_self (a : Fin 3) : d0 a a = 0 := by simp [d0]
private lemma d0_comm (a b : Fin 3) : d0 a b = d0 b a := abs_sub_comm _ _
private lemma d0_triangle (a b c : Fin 3) : d0 a c ≤ d0 a b + d0 b c := abs_sub_le _ _ _

private def eZN : ℤ ≃ ℕ := Equiv.intEquivNat

private def tailTerm (x y : Shift3) (m : ℕ) : ℝ :=
  (1 / 4 : ℝ) ^ (m + 1) * if x.val (eZN.symm m) = y.val (eZN.symm m) then 0 else 1

private lemma summable_geom4 : Summable (fun m : ℕ => (1 / 4 : ℝ) ^ (m + 1)) := by
  have h : Summable (fun m : ℕ => (1 / 4 : ℝ) ^ m) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  simpa [pow_succ'] using h.mul_left (1 / 4 : ℝ)

private lemma summable_tailTerm (x y : Shift3) : Summable (tailTerm x y) := by
  refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) summable_geom4
  · unfold tailTerm; split_ifs <;> positivity
  · unfold tailTerm; split_ifs <;> simp <;> positivity

private def dTail (x y : Shift3) : ℝ := ∑' m : ℕ, tailTerm x y m

private lemma dTail_nonneg (x y : Shift3) : 0 ≤ dTail x y :=
  tsum_nonneg fun m => by unfold tailTerm; split_ifs <;> positivity

private lemma dTail_le_third (x y : Shift3) : dTail x y ≤ 1 / 3 := by
  have h1 : dTail x y ≤ ∑' m : ℕ, (1 / 4 : ℝ) ^ (m + 1) :=
    (summable_tailTerm x y).tsum_le_tsum (fun m => by
      unfold tailTerm; split_ifs <;> simp <;> positivity) summable_geom4
  have h2 : (∑' m : ℕ, (1 / 4 : ℝ) ^ (m + 1)) = 1 / 3 := by
    have hg : (∑' m : ℕ, (1 / 4 : ℝ) ^ m) = (1 - 1 / 4 : ℝ)⁻¹ :=
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)
    have hmul : (∑' m : ℕ, (1 / 4 : ℝ) ^ (m + 1)) = (1 / 4 : ℝ) * ∑' m : ℕ, (1 / 4 : ℝ) ^ m := by
      rw [← tsum_mul_left]
      congr 1; ext m; ring
    rw [hmul, hg]; norm_num
  linarith

private lemma dTail_self (x : Shift3) : dTail x x = 0 := by
  simp [dTail, tailTerm]

private lemma dTail_comm (x y : Shift3) : dTail x y = dTail y x := by
  unfold dTail tailTerm
  congr 1; ext m
  by_cases h : x.val (eZN.symm m) = y.val (eZN.symm m)
  · simp [h]
  · simp [h, Ne.symm h]

private lemma dTail_triangle (x y z : Shift3) : dTail x z ≤ dTail x y + dTail y z := by
  unfold dTail
  rw [← (summable_tailTerm x y).tsum_add (summable_tailTerm y z)]
  refine (summable_tailTerm x z).tsum_le_tsum (fun m => ?_)
    ((summable_tailTerm x y).add (summable_tailTerm y z))
  unfold tailTerm
  by_cases h1 : x.val (eZN.symm m) = y.val (eZN.symm m) <;>
    by_cases h2 : y.val (eZN.symm m) = z.val (eZN.symm m)
  · simp [h1, h2]
  · simp [h1, h2]
  · by_cases h3 : x.val (eZN.symm m) = z.val (eZN.symm m) <;> simp [h1, h2, h3] <;> positivity
  · by_cases h3 : x.val (eZN.symm m) = z.val (eZN.symm m) <;> simp [h1, h2, h3] <;> positivity

private instance : MetricSpace Shift3 where
  dist x y := d0 (x.val 0) (y.val 0) + dTail x y
  dist_self x := by simp [d0_self, dTail_self]
  dist_comm x y := by rw [d0_comm, dTail_comm]
  dist_triangle x y z := by
    have h1 := d0_triangle (x.val 0) (y.val 0) (z.val 0)
    have h2 := dTail_triangle x y z
    linarith
  eq_of_dist_eq_zero {x y} h := by
    have hdt : dTail x y = 0 := by linarith [d0_nonneg (x.val 0) (y.val 0), dTail_nonneg x y]
    apply shift3_ext
    intro k
    by_contra hne
    have hle : tailTerm x y (eZN k) ≤ dTail x y :=
      (summable_tailTerm x y).le_tsum (eZN k) (fun m _ => by
        unfold tailTerm; split_ifs <;> positivity)
    have hpos : 0 < tailTerm x y (eZN k) := by
      unfold tailTerm
      simp only [Equiv.symm_apply_apply, hne, ite_false, mul_one]
      positivity
    linarith

private lemma dist_shift3_def (x y : Shift3) :
    dist x y = d0 (x.val 0) (y.val 0) + dTail x y := rfl

private lemma shift3_val_continuous : Continuous Shift3.val := by
  refine continuous_pi fun k => ?_
  rw [continuous_discrete_rng]
  intro c
  rw [isOpen_iff_mem_nhds]
  intro x hx
  rw [Metric.mem_nhds_iff]
  refine ⟨(1 / 4 : ℝ) ^ (eZN k + 1), by positivity, fun y hy => ?_⟩
  have hmem : dist y x < (1 / 4 : ℝ) ^ (eZN k + 1) := hy
  have heq : y.val k = x.val k := by
    by_contra hne
    have hle : tailTerm y x (eZN k) ≤ dTail y x :=
      (summable_tailTerm y x).le_tsum (eZN k) (fun m _ => by
        unfold tailTerm; split_ifs <;> positivity)
    have hval : tailTerm y x (eZN k) = (1 / 4 : ℝ) ^ (eZN k + 1) := by
      unfold tailTerm; simp [hne]
    rw [dist_shift3_def] at hmem
    linarith [d0_nonneg (y.val 0) (x.val 0)]
  change y.val k = c
  rw [heq]
  exact hx

private lemma shift3_mk_continuous : Continuous Shift3.mk := by
  rw [continuous_iff_continuousAt]
  intro f
  rw [Metric.continuousAt_iff']
  intro ε hε
  have htend : Tendsto (fun N : ℕ => ∑' m : ℕ, (1 / 4 : ℝ) ^ (m + N + 1)) atTop (nhds 0) := by
    have heq : (fun N : ℕ => ∑' m : ℕ, (1 / 4 : ℝ) ^ (m + N + 1)) =
        fun N : ℕ => (1 / 4 : ℝ) ^ N * (1 / 3 : ℝ) := by
      ext N
      have hg : (∑' m : ℕ, (1 / 4 : ℝ) ^ m) = 4 / 3 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      have h1 : (∑' m : ℕ, (1 / 4 : ℝ) ^ (m + N + 1)) =
          ((1 / 4 : ℝ) ^ N * (1 / 4 : ℝ)) * ∑' m : ℕ, (1 / 4 : ℝ) ^ m := by
        rw [← tsum_mul_left]; congr 1; ext m; ring
      rw [h1, hg]; ring
    rw [heq]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)).mul_const (1 / 3 : ℝ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2 ε hε)
  let S : Finset ℤ := insert 0 ((Finset.range N).image eZN.symm)
  have hmem : {g : ℤ → Fin 3 | ∀ k ∈ S, g k = f k} ∈ 𝓝 f := by
    have hopen : IsOpen {g : ℤ → Fin 3 | ∀ k ∈ S, g k = f k} := by
      have : {g : ℤ → Fin 3 | ∀ k ∈ S, g k = f k} = ⋂ k ∈ S, (fun g : ℤ → Fin 3 => g k) ⁻¹' {f k} := by
        ext g; simp
      rw [this]
      exact isOpen_biInter_finset fun k _ => (isOpen_discrete {f k}).preimage (continuous_apply k)
    exact hopen.mem_nhds fun k _ => rfl
  filter_upwards [hmem] with g hg
  rw [dist_shift3_def]
  dsimp only
  have h0 : g 0 = f 0 := hg 0 (Finset.mem_insert_self 0 _)
  rw [h0, d0_self, zero_add]
  have hzero : ∀ m < N, tailTerm ⟨g⟩ ⟨f⟩ m = 0 := by
    intro m hm
    have hk : g (eZN.symm m) = f (eZN.symm m) :=
      hg (eZN.symm m) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hm)))
    simp [tailTerm, hk]
  have hsplit := (summable_tailTerm ⟨g⟩ ⟨f⟩).sum_add_tsum_nat_add N
  have hsum0 : (∑ m ∈ Finset.range N, tailTerm ⟨g⟩ ⟨f⟩ m) = 0 :=
    Finset.sum_eq_zero fun m hm => hzero m (Finset.mem_range.mp hm)
  have htail_eq : dTail ⟨g⟩ ⟨f⟩ = ∑' m : ℕ, tailTerm ⟨g⟩ ⟨f⟩ (m + N) := by
    unfold dTail; linarith
  rw [htail_eq]
  have hsum_shift : Summable (fun m : ℕ => (1 / 4 : ℝ) ^ (m + N + 1)) :=
    (summable_geom4.comp_injective (add_right_injective N)).congr fun m => by
      simp [Function.comp_def, add_comm]
  have hle : (∑' m : ℕ, tailTerm ⟨g⟩ ⟨f⟩ (m + N)) ≤ ∑' m : ℕ, (1 / 4 : ℝ) ^ (m + N + 1) := by
    refine ((summable_tailTerm ⟨g⟩ ⟨f⟩).comp_injective (add_left_injective N)).tsum_le_tsum
      (fun m => ?_) hsum_shift
    unfold tailTerm; split_ifs <;> simp <;> positivity
  exact lt_of_le_of_lt hle (hN N le_rfl)

private def shift3Homeo : Shift3 ≃ₜ (ℤ → Fin 3) where
  toFun := Shift3.val
  invFun := Shift3.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := shift3_val_continuous
  continuous_invFun := shift3_mk_continuous

private instance : CompactSpace Shift3 :=
  shift3Homeo.symm.compactSpace

private instance : MeasurableSpace Shift3 := borel Shift3

private instance : BorelSpace Shift3 := ⟨rfl⟩

private def shiftPi : (ℤ → Fin 3) ≃ₜ (ℤ → Fin 3) where
  toFun x k := x (k + 1)
  invFun x k := x (k - 1)
  left_inv x := by ext k; simp
  right_inv x := by ext k; simp
  continuous_toFun := continuous_pi fun k => continuous_apply (k + 1)
  continuous_invFun := continuous_pi fun k => continuous_apply (k - 1)

private def TMap : Shift3 ≃ₜ Shift3 :=
  (shift3Homeo.trans shiftPi).trans shift3Homeo.symm

private lemma TMap_iter_val (n : ℕ) (x : Shift3) (k : ℤ) :
    ((TMap^[n]) x).val k = x.val (k + n) := by
  induction n generalizing x k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change ((TMap^[n]) x).val (k + 1) = x.val (k + ↑(n + 1))
    rw [ih]
    congr 1; push_cast; ring

private def μFin : Measure (Fin 3) := (1 / 3 : ENNReal) • Measure.count

private instance : IsProbabilityMeasure μFin := by
  refine ⟨?_⟩
  simp [μFin, Measure.count_apply_finite _ (Set.toFinite _)]
  rw [show (3 : ENNReal) = 3 by rfl]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma μFin_apply (s : Set (Fin 3)) :
    μFin s = (s.ncard : ENNReal) / 3 := by
  rw [μFin, Measure.smul_apply, smul_eq_mul, Measure.count_apply_finite s (Set.toFinite s),
    Set.ncard_eq_toFinset_card s (Set.toFinite s)]
  simp [div_eq_mul_inv, mul_comm]

private def μ0 : Measure (ℤ → Fin 3) := Measure.infinitePi (fun _ : ℤ => μFin)

private instance : IsProbabilityMeasure μ0 := by
  unfold μ0; infer_instance

private lemma shiftPi_mp : MeasurePreserving shiftPi μ0 μ0 := by
  have heq : (shiftPi : (ℤ → Fin 3) → (ℤ → Fin 3)) =
      Equiv.piCongrLeft (fun _ : ℤ => Fin 3) (Equiv.addRight (-1 : ℤ)) := by
    funext x; funext k
    simp [shiftPi, Equiv.piCongrLeft, sub_eq_add_neg]
  refine ⟨shiftPi.continuous.measurable, ?_⟩
  rw [heq]
  exact Measure.infinitePi_map_piCongrLeft (fun _ : ℤ => μFin) (Equiv.addRight (-1 : ℤ))

private lemma shiftPi_iter_apply (k : ℕ) (x : ℤ → Fin 3) (i : ℤ) :
    (shiftPi^[k]) x i = x (i + k) := by
  induction k generalizing x i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change (shiftPi^[k]) x (i + 1) = x (i + ↑(k + 1))
    rw [ih]; congr 1; push_cast; ring

private def FinCyl (M : ℕ) (S : Set (ℤ → Fin 3)) : Prop :=
  ∃ T : Set (Finset.Icc (-M : ℤ) M → Fin 3),
    S = (fun x (i : Finset.Icc (-M : ℤ) M) => x i) ⁻¹' T

private lemma finCyl_measurable {M : ℕ} {S : Set (ℤ → Fin 3)} (hS : FinCyl M S) :
    MeasurableSet S := by
  rcases hS with ⟨T, rfl⟩
  exact (MeasurableSet.of_discrete (s := T)).preimage
    (measurable_pi_lambda _ fun i => measurable_pi_apply i.1)

private lemma finCyl_mono {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) {S : Set (ℤ → Fin 3)} (hS : FinCyl M₁ S) :
    FinCyl M₂ S := by
  rcases hS with ⟨T, rfl⟩
  let r : (Finset.Icc (-M₂ : ℤ) M₂ → Fin 3) → (Finset.Icc (-M₁ : ℤ) M₁ → Fin 3) :=
    fun f i => f ⟨i.1, Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp i.2).1],
      by linarith [(Finset.mem_Icc.mp i.2).2]⟩⟩
  exact ⟨r ⁻¹' T, rfl⟩

private lemma finCyl_indep_shift {M : ℕ} {S : Set (ℤ → Fin 3)} (hS : FinCyl M S) :
    μ0 (S ∩ (shiftPi^[2 * M + 1]) ⁻¹' S) = μ0 S * μ0 S := by
  rcases hS with ⟨T, rfl⟩
  let I : Finset ℤ := Finset.Icc (-M : ℤ) M
  let k : ℕ := 2 * M + 1
  let J : Finset ℤ := I.image (· + (k : ℤ))
  have hdisj : Disjoint I J := by
    rw [Finset.disjoint_left]
    intro a ha haJ
    rw [Finset.mem_image] at haJ
    rcases haJ with ⟨b, hb, rfl⟩
    have ha2 := (Finset.mem_Icc.mp ha).2
    have hb1 := (Finset.mem_Icc.mp hb).1
    dsimp [k] at ha2
    linarith
  have hpre : (shiftPi^[k]) ⁻¹' ((fun x (i : I) => x i) ⁻¹' T) =
      (fun x (j : J) => x j) ⁻¹'
        {g : J → Fin 3 | (fun i : I => g ⟨i.1 + k, Finset.mem_image_of_mem _ i.2⟩) ∈ T} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_setOf_eq]
    have heq : (fun i : I => (shiftPi^[k]) x i.1) = fun i : I => x (i.1 + k) := by
      funext i; exact shiftPi_iter_apply k x i.1
    rw [heq]
  rw [hpre]
  let T' : Set (J → Fin 3) :=
    {g : J → Fin 3 | (fun i : I => g ⟨i.1 + k, Finset.mem_image_of_mem _ i.2⟩) ∈ T}
  let IJ : Finset ℤ := I ∪ J
  let U : Set (IJ → Fin 3) :=
    {h : IJ → Fin 3 |
      (fun i : I => h ⟨i.1, Finset.mem_union_left J i.2⟩) ∈ T ∧
      (fun j : J => h ⟨j.1, Finset.mem_union_right I j.2⟩) ∈ T'}
  have hinter : ((fun (x : ℤ → Fin 3) (i : I) => x i) ⁻¹' T) ∩
      ((fun (x : ℤ → Fin 3) (j : J) => x j) ⁻¹' T') = cylinder IJ U := by
    ext x; simp [cylinder, U]
  have hS_cyl : ((fun (x : ℤ → Fin 3) (i : I) => x i) ⁻¹' T) = cylinder I T := rfl
  have hS'_cyl : ((fun (x : ℤ → Fin 3) (j : J) => x j) ⁻¹' T') = cylinder J T' := rfl
  rw [hinter, hS_cyl, μ0, Measure.infinitePi_cylinder _ (MeasurableSet.of_discrete),
    Measure.infinitePi_cylinder _ (MeasurableSet.of_discrete)]
  have hpi_card : ∀ (K : Finset ℤ) (W : Set (K → Fin 3)),
      Measure.pi (fun _ : K => μFin) W = (W.ncard : ENNReal) * (1 / 3 : ENNReal) ^ K.card := by
    intro K W
    have hdec : W = ⋃ w ∈ W.toFinite.toFinset, ({w} : Set (K → Fin 3)) := by
      ext w; simp
    conv_lhs => rw [hdec]
    rw [measure_biUnion_finset (fun a _ b _ hab => Set.disjoint_singleton.mpr hab)
      (fun _ _ => MeasurableSet.of_discrete)]
    have hsing : ∀ w : K → Fin 3,
        Measure.pi (fun _ : K => μFin) {w} = (1 / 3 : ENNReal) ^ K.card := by
      intro w
      rw [← Set.univ_pi_singleton, Measure.pi_pi]
      have h1 : ∀ i : K, μFin {w i} = 1 / 3 := by
        intro i; rw [μFin_apply, Set.ncard_singleton]; simp [one_div]
      simp [h1]
    simp_rw [hsing, Finset.sum_const, nsmul_eq_mul]
    congr 1
    exact congrArg Nat.cast (Set.ncard_eq_toFinset_card W (Set.toFinite W)).symm
  rw [hpi_card IJ U, hpi_card I T]
  have hcard_IJ : IJ.card = I.card + J.card := Finset.card_union_of_disjoint hdisj
  have hcard_J : J.card = I.card := Finset.card_image_of_injective I (add_left_injective (k : ℤ))
  have hU_equiv : U.toFinite.toFinset.card = T.toFinite.toFinset.card * T.toFinite.toFinset.card := by
    classical
    let e : {h : IJ → Fin 3 // h ∈ U} ≃ {f : I → Fin 3 // f ∈ T} × {f : I → Fin 3 // f ∈ T} :=
      { toFun := fun ⟨h, hh⟩ =>
          (⟨fun i => h ⟨i.1, Finset.mem_union_left J i.2⟩, hh.1⟩,
           ⟨fun i => h ⟨i.1 + k, Finset.mem_union_right I (Finset.mem_image_of_mem _ i.2)⟩, hh.2⟩)
        invFun := fun ⟨⟨f1, hf1⟩, ⟨f2, hf2⟩⟩ =>
          ⟨fun x => if hx : x.1 ∈ I then f1 ⟨x.1, hx⟩
            else f2 ⟨x.1 - k, by
              have hxJ : x.1 ∈ J := (Finset.mem_union.mp x.2).resolve_left hx
              rcases Finset.mem_image.mp hxJ with ⟨b, hb, hbx⟩
              have : x.1 - k = b := by linarith
              rwa [this]⟩,
           by
             constructor
             · convert hf1 using 1; funext i; simp [i.2]
             · change (fun i : I => _) ∈ T
               convert hf2 using 1; funext i
               have hnotI : i.1 + (k : ℤ) ∉ I :=
                 Finset.disjoint_right.mp hdisj (Finset.mem_image_of_mem _ i.2)
               simp only [hnotI, dif_neg, not_false_eq_true, add_sub_cancel_right]⟩
        left_inv := fun ⟨h, _⟩ => by
          apply Subtype.ext; funext ⟨x, hx⟩
          by_cases hxI : x ∈ I
          · simp [hxI]
          · simp only [hxI, dif_neg, not_false_eq_true]
            exact congrArg h (Subtype.ext (sub_add_cancel x k))
        right_inv := fun ⟨⟨f1, _⟩, ⟨f2, _⟩⟩ => by
          apply Prod.ext
          · apply Subtype.ext; funext i; simp [i.2]
          · apply Subtype.ext; funext i
            have hnotI : i.1 + (k : ℤ) ∉ I :=
              Finset.disjoint_right.mp hdisj (Finset.mem_image_of_mem _ i.2)
            simp [hnotI] }
    have hc := Fintype.card_congr e
    simp only [Fintype.card_prod] at hc
    have hc1 : Fintype.card {h : IJ → Fin 3 // h ∈ U} = U.toFinite.toFinset.card :=
      Fintype.card_of_subtype U.toFinite.toFinset (fun _ => Set.Finite.mem_toFinset _)
    have hc2 : Fintype.card {f : I → Fin 3 // f ∈ T} = T.toFinite.toFinset.card :=
      Fintype.card_of_subtype T.toFinite.toFinset (fun _ => Set.Finite.mem_toFinset _)
    rw [hc1, hc2] at hc
    exact hc
  have hncU : U.ncard = T.ncard * T.ncard := by
    rw [Set.ncard_eq_toFinset_card U (Set.toFinite U), Set.ncard_eq_toFinset_card T (Set.toFinite T),
      hU_equiv]
  rw [hncU, hcard_IJ, hcard_J, pow_add, Nat.cast_mul]
  ring

private lemma approx_by_finCyl (E : Set (ℤ → Fin 3)) (hE : MeasurableSet E) :
    ∀ ε : ENNReal, 0 < ε → ∃ M : ℕ, ∃ S : Set (ℤ → Fin 3),
      FinCyl M S ∧ μ0 (symmDiff E S) < ε := by
  let P : Set (ℤ → Fin 3) → Prop := fun F =>
    MeasurableSet F ∧
    ∀ ε : ENNReal, 0 < ε → ∃ M : ℕ, ∃ S : Set (ℤ → Fin 3),
      FinCyl M S ∧ μ0 (symmDiff F S) < ε
  have hP_empty : P ∅ := ⟨MeasurableSet.empty, fun ε hε => ⟨0, ∅, ⟨∅, rfl⟩, by simpa using hε⟩⟩
  have hP_compl : ∀ F, P F → P Fᶜ := by
    intro F ⟨hFm, hF⟩
    refine ⟨hFm.compl, fun ε hε => ?_⟩
    obtain ⟨M, S, ⟨T, rfl⟩, hlt⟩ := hF ε hε
    refine ⟨M, ((fun x (i : Finset.Icc (-M : ℤ) M) => x i) ⁻¹' T)ᶜ, ⟨Tᶜ, rfl⟩, ?_⟩
    have hsd : symmDiff Fᶜ ((fun x (i : Finset.Icc (-M : ℤ) M) => x i) ⁻¹' T)ᶜ =
        symmDiff F ((fun x (i : Finset.Icc (-M : ℤ) M) => x i) ⁻¹' T) := by
      ext x; simp [symmDiff]; tauto
    rwa [hsd]
  have hP_iUnion : ∀ f : ℕ → Set (ℤ → Fin 3), (∀ n, P (f n)) → P (⋃ n, f n) := by
    intro f hf
    have hfm : ∀ n, MeasurableSet (f n) := fun n => (hf n).1
    refine ⟨MeasurableSet.iUnion hfm, fun ε hε => ?_⟩
    by_cases htop : ε = ⊤
    · subst htop
      refine ⟨0, ∅, ⟨∅, rfl⟩, measure_lt_top μ0 _⟩
    have hε2 : (0 : ENNReal) < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
    let U : ℕ → Set (ℤ → Fin 3) := fun N => ⋃ n < N, f n
    have hU_mono : Monotone U := fun a b hab =>
      Set.biUnion_subset_biUnion_left fun n hn => lt_of_lt_of_le hn hab
    have hU_eq : (⋃ N, U N) = ⋃ n, f n := by
      ext x; simp only [Set.mem_iUnion, U]
      exact ⟨fun ⟨N, n, _, hx⟩ => ⟨n, hx⟩, fun ⟨n, hx⟩ => ⟨n + 1, n, Nat.lt_succ_self n, hx⟩⟩
    have htend : Tendsto (fun N => μ0 (U N)) atTop (nhds (μ0 (⋃ n, f n))) := by
      rw [← hU_eq]; exact tendsto_measure_iUnion_atTop hU_mono
    have hdiff_tend : Tendsto (fun N => μ0 ((⋃ n, f n) \ U N)) atTop (nhds 0) := by
      have heq : ∀ N, μ0 ((⋃ n, f n) \ U N) = μ0 (⋃ n, f n) - μ0 (U N) := fun N =>
        measure_diff (Set.iUnion₂_subset fun n _ => Set.subset_iUnion f n)
          (MeasurableSet.biUnion (Set.to_countable _) fun n _ => hfm n).nullMeasurableSet
          (measure_ne_top μ0 _)
      simp_rw [heq]
      have hsub := ENNReal.Tendsto.sub (tendsto_const_nhds (x := μ0 (⋃ n, f n))) htend
        (Or.inl (measure_ne_top μ0 _))
      simpa using hsub
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hdiff_tend).2 (ε / 2) hε2)
    have hN0 := hN N le_rfl
    have hεN : (0 : ENNReal) < (ε / 2) / (N + 1 : ℕ) :=
      ENNReal.div_pos hε2.ne' (ENNReal.natCast_ne_top _)
    have hex : ∀ n : Fin N, ∃ M : ℕ, ∃ S : Set (ℤ → Fin 3),
        FinCyl M S ∧ μ0 (symmDiff (f n.1) S) < (ε / 2) / (N + 1 : ℕ) :=
      fun n => (hf n.1).2 _ hεN
    choose Ms Ss hMs hSlt using hex
    let M : ℕ := Finset.univ.sup Ms
    let S : Set (ℤ → Fin 3) := ⋃ n : Fin N, Ss n
    have hS_cyl : FinCyl M S := by
      have hall : ∀ n : Fin N, FinCyl M (Ss n) := fun n =>
        finCyl_mono (Finset.le_sup (Finset.mem_univ n)) (hMs n)
      choose Ts hTs using hall
      refine ⟨⋃ n : Fin N, Ts n, ?_⟩
      ext x
      simp only [S, Set.mem_iUnion, Set.mem_preimage]
      exact exists_congr fun n => by rw [hTs n]; rfl
    refine ⟨M, S, hS_cyl, ?_⟩
    have hsub : symmDiff (⋃ n, f n) S ⊆
        ((⋃ n, f n) \ U N) ∪ (⋃ n : Fin N, symmDiff (f n.1) (Ss n)) := by
      intro x hx
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · by_cases hxU : x ∈ U N
        · right
          simp only [U, Set.mem_iUnion] at hxU
          rcases hxU with ⟨n, hn, hxn⟩
          refine Set.mem_iUnion.mpr ⟨⟨n, hn⟩, Or.inl ⟨hxn, fun hxs => h2 (Set.mem_iUnion.mpr ⟨⟨n, hn⟩, hxs⟩)⟩⟩
        · exact Or.inl ⟨h1, hxU⟩
      · right
        rcases Set.mem_iUnion.mp h1 with ⟨n, hxn⟩
        refine Set.mem_iUnion.mpr ⟨n, Or.inr ⟨hxn, fun hxf => h2 (Set.mem_iUnion.mpr ⟨n.1, hxf⟩)⟩⟩
    have hle1 : μ0 (symmDiff (⋃ n, f n) S) ≤
        μ0 ((⋃ n, f n) \ U N) + μ0 (⋃ n : Fin N, symmDiff (f n.1) (Ss n)) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    have hle2 : μ0 (⋃ n : Fin N, symmDiff (f n.1) (Ss n)) ≤
        ∑ n : Fin N, μ0 (symmDiff (f n.1) (Ss n)) :=
      measure_iUnion_fintype_le _ _
    have hle3 : (∑ n : Fin N, μ0 (symmDiff (f n.1) (Ss n))) ≤ ε / 2 := by
      calc (∑ n : Fin N, μ0 (symmDiff (f n.1) (Ss n)))
          ≤ ∑ _n : Fin N, (ε / 2) / (N + 1 : ℕ) :=
            Finset.sum_le_sum fun n _ => le_of_lt (hSlt n)
        _ = (N : ENNReal) * ((ε / 2) / (N + 1 : ℕ)) := by simp
        _ ≤ ((N + 1 : ℕ) : ENNReal) * ((ε / 2) / (N + 1 : ℕ)) := by
            gcongr; norm_cast; omega
        _ = ε / 2 := ENNReal.mul_div_cancel (by positivity) (ENNReal.natCast_ne_top _)
    calc μ0 (symmDiff (⋃ n, f n) S)
        ≤ μ0 ((⋃ n, f n) \ U N) + μ0 (⋃ n : Fin N, symmDiff (f n.1) (Ss n)) := hle1
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add_of_lt_of_le (by simp [htop]) hN0 (hle2.trans hle3)
      _ = ε := ENNReal.add_halves ε
  let mP : MeasurableSpace (ℤ → Fin 3) :=
    { MeasurableSet' := P
      measurableSet_empty := hP_empty
      measurableSet_compl := hP_compl
      measurableSet_iUnion := hP_iUnion }
  have hle : (MeasurableSpace.pi : MeasurableSpace (ℤ → Fin 3)) ≤ mP := by
    refine iSup_le fun k => ?_
    refine MeasurableSpace.comap_le_iff_le_map.mpr fun B _ => ?_
    refine ⟨(MeasurableSet.of_discrete (s := B)).preimage (measurable_pi_apply k), fun ε hε => ?_⟩
    refine ⟨k.natAbs, (fun x => x k) ⁻¹' B, ?_, by simpa using hε⟩
    have hk : k ∈ Finset.Icc (-(k.natAbs : ℤ)) (k.natAbs : ℤ) := by
      rw [Finset.mem_Icc]
      exact ⟨neg_le_of_abs_le (by simp), le_of_abs_le (by simp)⟩
    exact ⟨{g | g ⟨k, hk⟩ ∈ B}, rfl⟩
  exact (hle E hE).2

private lemma shiftPi_ergodic : Ergodic shiftPi μ0 := by
  refine ⟨shiftPi_mp, ⟨fun E hE hinv => ?_⟩⟩
  have hsq : μ0.real E = μ0.real E * μ0.real E := by
    by_contra hne
    let δ : ℝ := |μ0.real E - μ0.real E * μ0.real E|
    have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hne)
    let ε : ENNReal := ENNReal.ofReal (δ / 5)
    have hε : 0 < ε := ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨M, S, hScyl, hSlt⟩ := approx_by_finCyl E hE ε hε
    let k : ℕ := 2 * M + 1
    have hmpk : MeasurePreserving (shiftPi^[k]) μ0 μ0 := shiftPi_mp.iterate k
    have hinvk : (shiftPi^[k]) ⁻¹' E = E := by
      clear hSlt hScyl hmpk
      induction k with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ, Set.preimage_comp, ih, hinv]
    have hsym_real : μ0.real (symmDiff E S) < δ / 5 := by
      have hfin : μ0 (symmDiff E S) < ENNReal.ofReal (δ / 5) := hSlt
      rw [Measure.real, ← ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ δ / 5)]
      exact ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hfin
    have hdiff_ES : |μ0.real E - μ0.real S| ≤ μ0.real (symmDiff E S) := by
      have h1 : μ0.real E ≤ μ0.real S + μ0.real (symmDiff E S) := by
        have hsub : E ⊆ S ∪ symmDiff E S := fun x hx => by
          by_cases hxS : x ∈ S
          · exact Or.inl hxS
          · exact Or.inr (Or.inl ⟨hx, hxS⟩)
        exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
      have h2 : μ0.real S ≤ μ0.real E + μ0.real (symmDiff E S) := by
        have hsub : S ⊆ E ∪ symmDiff E S := fun x hx => by
          by_cases hxE : x ∈ E
          · exact Or.inl hxE
          · exact Or.inr (Or.inr ⟨hx, hxE⟩)
        exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hsym_inter : symmDiff E (S ∩ (shiftPi^[k]) ⁻¹' S) ⊆
        symmDiff E S ∪ (shiftPi^[k]) ⁻¹' (symmDiff E S) := by
      intro x hx
      have h1 : (x ∈ E ↔ x ∈ (shiftPi^[k]) ⁻¹' E) := by rw [hinvk]
      rcases hx with ⟨hxE, hnot⟩ | ⟨⟨hxS, hxSk⟩, hxE⟩
      · by_cases hxS : x ∈ S
        · right
          refine Or.inl ⟨h1.mp hxE, fun h => hnot ⟨hxS, h⟩⟩
        · exact Or.inl (Or.inl ⟨hxE, hxS⟩)
      · exact Or.inl (Or.inr ⟨hxS, hxE⟩)
    have hmu_sym_k : μ0.real ((shiftPi^[k]) ⁻¹' (symmDiff E S)) = μ0.real (symmDiff E S) := by
      rw [Measure.real, Measure.real,
        hmpk.measure_preimage (hE.symmDiff (finCyl_measurable hScyl)).nullMeasurableSet]
    have hdiff_inter : |μ0.real E - μ0.real (S ∩ (shiftPi^[k]) ⁻¹' S)| ≤
        2 * μ0.real (symmDiff E S) := by
      have hle : μ0.real (symmDiff E (S ∩ (shiftPi^[k]) ⁻¹' S)) ≤ 2 * μ0.real (symmDiff E S) := by
        calc μ0.real (symmDiff E (S ∩ (shiftPi^[k]) ⁻¹' S))
            ≤ μ0.real (symmDiff E S ∪ (shiftPi^[k]) ⁻¹' (symmDiff E S)) := measureReal_mono hsym_inter
          _ ≤ μ0.real (symmDiff E S) + μ0.real ((shiftPi^[k]) ⁻¹' (symmDiff E S)) :=
              measureReal_union_le _ _
          _ = 2 * μ0.real (symmDiff E S) := by rw [hmu_sym_k]; ring
      have h1 : μ0.real E ≤ μ0.real (S ∩ (shiftPi^[k]) ⁻¹' S) +
          μ0.real (symmDiff E (S ∩ (shiftPi^[k]) ⁻¹' S)) := by
        refine (measureReal_mono fun x hx => ?_).trans (measureReal_union_le _ _)
        by_cases h : x ∈ S ∩ (shiftPi^[k]) ⁻¹' S
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨hx, h⟩)
      have h2 : μ0.real (S ∩ (shiftPi^[k]) ⁻¹' S) ≤ μ0.real E +
          μ0.real (symmDiff E (S ∩ (shiftPi^[k]) ⁻¹' S)) := by
        refine (measureReal_mono fun x hx => ?_).trans (measureReal_union_le _ _)
        by_cases h : x ∈ E
        · exact Or.inl h
        · exact Or.inr (Or.inr ⟨hx, h⟩)
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hind : μ0.real (S ∩ (shiftPi^[k]) ⁻¹' S) = μ0.real S * μ0.real S := by
      rw [Measure.real, Measure.real, finCyl_indep_shift hScyl, ENNReal.toReal_mul]
    rw [hind] at hdiff_inter
    have hE_le : μ0.real E ≤ 1 := by
      have : μ0 E ≤ 1 := by simpa using measure_mono (μ := μ0) (Set.subset_univ E)
      rw [Measure.real]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
    have hS_le : μ0.real S ≤ 1 := by
      have : μ0 S ≤ 1 := by simpa using measure_mono (μ := μ0) (Set.subset_univ S)
      rw [Measure.real]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
    have hE_nn : 0 ≤ μ0.real E := measureReal_nonneg
    have hS_nn : 0 ≤ μ0.real S := measureReal_nonneg
    have hsq_diff : |μ0.real S * μ0.real S - μ0.real E * μ0.real E| ≤
        2 * |μ0.real E - μ0.real S| := by
      have hfac : μ0.real S * μ0.real S - μ0.real E * μ0.real E =
          -(μ0.real S + μ0.real E) * (μ0.real E - μ0.real S) := by ring
      rw [hfac, abs_mul, abs_neg, abs_of_nonneg (by linarith)]
      nlinarith [abs_nonneg (μ0.real E - μ0.real S)]
    have htri : δ ≤ |μ0.real E - μ0.real S * μ0.real S| +
        |μ0.real S * μ0.real S - μ0.real E * μ0.real E| := abs_sub_le _ _ _
    linarith
  have h01 : μ0.real E = 0 ∨ μ0.real E = 1 := by
    have : μ0.real E * (1 - μ0.real E) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  rw [eventuallyConst_set']
  rcases h01 with h0 | h1
  · left
    rw [ae_eq_empty]
    exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top μ0 E)
  · right
    rw [ae_eq_univ]
    have hE1 : μ0 E = 1 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ0 E), ← Measure.real, h1, ENNReal.ofReal_one]
    rw [measure_compl hE (measure_ne_top μ0 E), measure_univ, hE1, tsub_self]

private def μS : Measure Shift3 := μ0.map shift3Homeo.symm

private instance : IsProbabilityMeasure μS :=
  Measure.isProbabilityMeasure_map shift3Homeo.symm.continuous.measurable.aemeasurable

private lemma shift3Homeo_symm_mp : MeasurePreserving shift3Homeo.symm μ0 μS :=
  ⟨shift3Homeo.symm.continuous.measurable, rfl⟩

private lemma TMap_ergodic : Ergodic TMap μS := by
  have hsemi : Function.Semiconj shift3Homeo.symm shiftPi TMap := fun x => rfl
  exact shift3Homeo_symm_mp.ergodic_of_ergodic_semiconj shiftPi_ergodic TMap.continuous.measurable hsemi

private def ASet : Set Shift3 := {x | x.val 0 = 1}

private lemma ASet_measurable : MeasurableSet ASet :=
  (isClosed_discrete ({1} : Set (Fin 3))).measurableSet.preimage
    ((continuous_apply (0 : ℤ)).comp shift3_val_continuous).measurable

private lemma μS_preimage_eq (S : Set (ℤ → Fin 3)) (hS : MeasurableSet S) :
    μS (Shift3.val ⁻¹' S) = μ0 S := by
  have hpre : shift3Homeo.symm ⁻¹' (Shift3.val ⁻¹' S) = S := by ext x; rfl
  rw [μS, Measure.map_apply shift3Homeo.symm.continuous.measurable
    (hS.preimage shift3_val_continuous.measurable), hpre]

private lemma μS_ASet : μS ASet = 1 / 3 := by
  have hEq : ASet = Shift3.val ⁻¹' (((({(0 : ℤ)} : Finset ℤ) : Set ℤ)).pi fun _ => ({1} : Set (Fin 3))) := by
    ext x; simp [ASet]
  rw [hEq, μS_preimage_eq _ (MeasurableSet.pi (Set.to_countable _) fun _ _ => MeasurableSet.of_discrete)]
  rw [μ0, Measure.infinitePi_pi _ fun _ _ => MeasurableSet.of_discrete]
  simp [μFin_apply, one_div]

private lemma dist_lt_three_halves_iff (u v : Shift3) :
    dist u v < 3 / 2 ↔ d0 (u.val 0) (v.val 0) ≤ 1 := by
  rw [dist_shift3_def]
  have ht0 := dTail_nonneg u v
  have ht1 := dTail_le_third u v
  have hd : d0 (u.val 0) (v.val 0) = 0 ∨ d0 (u.val 0) (v.val 0) = 1 ∨ d0 (u.val 0) (v.val 0) = 2 := by
    generalize u.val 0 = a; generalize v.val 0 = b
    fin_cases a <;> fin_cases b <;> simp [d0] <;> norm_num
  rcases hd with h | h | h <;> rw [h] <;> constructor <;> intro hyp <;> linarith

private lemma bowenBall_eq (n : ℕ) (x : Shift3) :
    bowenBall (⇑TMap) n (3 / 2) x =
      Shift3.val ⁻¹' ((((Finset.range n).image (Int.ofNat : ℕ → ℤ)) : Set ℤ).pi
        fun k => {c : Fin 3 | d0 (x.val k) c ≤ 1}) := by
  ext y
  simp only [bowenBall, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_pi, Finset.mem_coe,
    Finset.mem_image, Finset.mem_range]
  constructor
  · rintro hy k ⟨i, hi, rfl⟩
    have h := (dist_lt_three_halves_iff _ _).mp (hy i hi)
    rwa [TMap_iter_val, TMap_iter_val, zero_add] at h
  · intro hy i hi
    rw [dist_lt_three_halves_iff, TMap_iter_val, TMap_iter_val, zero_add]
    exact hy (i : ℤ) ⟨i, hi, rfl⟩

private lemma f_eval (n : ℕ) (hn : 1 ≤ n) (x : Shift3) :
    f (⇑TMap) μS ASet (3 / 2) n x = if x.val 0 = 1 then (1 / 3 : ℝ) else 1 / 2 := by
  unfold f
  let s : Finset ℤ := (Finset.range n).image (Int.ofNat : ℕ → ℤ)
  have h0s : (0 : ℤ) ∈ s := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hn, rfl⟩
  have hB : μS (bowenBall (⇑TMap) n (3 / 2) x) =
      ∏ k ∈ s, μFin {c : Fin 3 | d0 (x.val k) c ≤ 1} := by
    rw [bowenBall_eq, μS_preimage_eq _ (MeasurableSet.pi (Set.to_countable _) fun _ _ => MeasurableSet.of_discrete)]
    exact Measure.infinitePi_pi _ fun _ _ => MeasurableSet.of_discrete
  have hAB : μS (ASet ∩ bowenBall (⇑TMap) n (3 / 2) x) =
      ∏ k ∈ s, μFin (if k = 0 then {1} else {c : Fin 3 | d0 (x.val k) c ≤ 1}) := by
    have heq : ASet ∩ bowenBall (⇑TMap) n (3 / 2) x =
        Shift3.val ⁻¹' ((s : Set ℤ).pi fun k => if k = 0 then {1} else {c : Fin 3 | d0 (x.val k) c ≤ 1}) := by
      rw [bowenBall_eq]
      ext y
      simp only [Set.mem_inter_iff, ASet, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_pi,
        Finset.mem_coe]
      constructor
      · rintro ⟨hy0, hyB⟩ k hk
        by_cases hk0 : k = 0
        · subst hk0; simpa using hy0
        · simp [hk0, hyB k hk]
      · intro hy
        refine ⟨by simpa using hy 0 h0s, fun k hk => ?_⟩
        by_cases hk0 : k = 0
        · subst hk0
          have hy0 : y.val 0 = 1 := by simpa using hy 0 h0s
          rw [hy0]
          generalize x.val 0 = a
          fin_cases a <;> simp [d0] <;> norm_num
        · simpa [hk0] using hy k hk
    rw [heq, μS_preimage_eq _ (MeasurableSet.pi (Set.to_countable _) fun _ _ => MeasurableSet.of_discrete)]
    exact Measure.infinitePi_pi _ fun _ _ => MeasurableSet.of_discrete
  rw [hB, hAB, ← Finset.mul_prod_erase s _ h0s, ← Finset.mul_prod_erase s _ h0s]
  have hrest : (∏ k ∈ s.erase 0, μFin (if k = 0 then {1} else {c : Fin 3 | d0 (x.val k) c ≤ 1})) =
      ∏ k ∈ s.erase 0, μFin {c : Fin 3 | d0 (x.val k) c ≤ 1} := by
    refine Finset.prod_congr rfl fun k hk => ?_
    simp [(Finset.mem_erase.mp hk).1]
  rw [hrest]
  simp only [ite_true]
  let P : ENNReal := ∏ k ∈ s.erase 0, μFin {c : Fin 3 | d0 (x.val k) c ≤ 1}
  have hP_pos : 0 < P := by
    rw [pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro k _
    have hmem : x.val k ∈ {c : Fin 3 | d0 (x.val k) c ≤ 1} := by simp [d0_self]
    have hge : μFin {x.val k} ≤ μFin {c : Fin 3 | d0 (x.val k) c ≤ 1} :=
      measure_mono (Set.singleton_subset_iff.mpr hmem)
    have hpos1 : (0 : ENNReal) < μFin {x.val k} := by
      rw [μFin_apply, Set.ncard_singleton]; norm_num
    exact (lt_of_lt_of_le hpos1 hge).ne'
  have hP_ne_top : P ≠ ⊤ :=
    ENNReal.prod_ne_top fun k _ => measure_ne_top μFin _
  have hP_real_ne : P.toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hP_pos.ne', hP_ne_top⟩
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, mul_div_mul_right _ _ hP_real_ne]
  have hnum : (μFin {1}).toReal = 1 / 3 := by
    rw [μFin_apply, Set.ncard_singleton]; norm_num
  rw [hnum]
  have hden : (μFin {c : Fin 3 | d0 (x.val 0) c ≤ 1}).toReal = if x.val 0 = 1 then 1 else 2 / 3 := by
    generalize x.val 0 = a
    fin_cases a
    · change (μFin {c : Fin 3 | d0 0 c ≤ 1}).toReal = if (0 : Fin 3) = 1 then 1 else 2 / 3
      have hs : ({c : Fin 3 | d0 0 c ≤ 1} : Set (Fin 3)) = {0, 1} := by
        ext c; fin_cases c <;> simp [d0] <;> norm_num
      rw [hs, μFin_apply]
      have hcard : ({(0 : Fin 3), 1} : Set (Fin 3)).ncard = 2 := by
        rw [Set.ncard_pair (by decide)]
      rw [hcard]; norm_num
    · change (μFin {c : Fin 3 | d0 1 c ≤ 1}).toReal = if (1 : Fin 3) = 1 then 1 else 2 / 3
      have hs : ({c : Fin 3 | d0 1 c ≤ 1} : Set (Fin 3)) = Set.univ := by
        ext c; fin_cases c <;> simp [d0] <;> norm_num
      rw [hs, measure_univ]; norm_num
    · change (μFin {c : Fin 3 | d0 2 c ≤ 1}).toReal = if (2 : Fin 3) = 1 then 1 else 2 / 3
      have hs : ({c : Fin 3 | d0 2 c ≤ 1} : Set (Fin 3)) = {1, 2} := by
        ext c; fin_cases c <;> simp [d0] <;> norm_num
      rw [hs, μFin_apply]
      have hcard : ({(1 : Fin 3), 2} : Set (Fin 3)).ncard = 2 := by
        rw [Set.ncard_pair (by decide)]
      rw [hcard]; simp
  rw [hden]
  split_ifs <;> norm_num

private lemma integral_f_eq (n : ℕ) (hn : 1 ≤ n) :
    (∫ x, f (⇑TMap) μS ASet (3 / 2) n x ∂μS) = 4 / 9 := by
  have heq : (fun x => f (⇑TMap) μS ASet (3 / 2) n x) =
      fun x => (1 / 2 : ℝ) + ASet.indicator (fun _ => (-1 / 6 : ℝ)) x := by
    ext x
    rw [f_eval n hn x]
    by_cases hx : x ∈ ASet
    · have hx1 : x.val 0 = 1 := hx
      simp [hx, hx1]; norm_num
    · have hx1 : x.val 0 ≠ 1 := hx
      simp [hx, hx1]
  rw [heq, integral_add (integrable_const _) ((integrable_const _).indicator ASet_measurable),
    integral_const, integral_indicator ASet_measurable, setIntegral_const, smul_eq_mul, smul_eq_mul,
    Measure.real, Measure.real, measure_univ, μS_ASet]
  norm_num

end

end OMA.S_mo_96538

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_96538.main) := by
  intro hmain
  have hApos : 0 < OMA.S_mo_96538.μS OMA.S_mo_96538.ASet := by
    rw [OMA.S_mo_96538.μS_ASet]; norm_num
  have htend := hmain OMA.S_mo_96538.Shift3 OMA.S_mo_96538.TMap OMA.S_mo_96538.μS
    OMA.S_mo_96538.TMap_ergodic OMA.S_mo_96538.ASet OMA.S_mo_96538.ASet_measurable
    hApos (3 / 2) (by norm_num)
  have htend2 : Filter.Tendsto
      (fun n : ℕ => ∫ x, OMA.S_mo_96538.f (⇑OMA.S_mo_96538.TMap) OMA.S_mo_96538.μS
        OMA.S_mo_96538.ASet (3 / 2) n x ∂OMA.S_mo_96538.μS)
      Filter.atTop (nhds (4 / 9 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact (OMA.S_mo_96538.integral_f_eq n hn).symm
  have heq := tendsto_nhds_unique htend htend2
  rw [OMA.S_mo_96538.μS_ASet] at heq
  norm_num at heq
