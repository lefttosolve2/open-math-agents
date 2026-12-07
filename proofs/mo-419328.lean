import OMAStatements.S_mo_419328
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Analysis.Normed.Group.InfiniteSum

-- Credit: @nithinlw

namespace OMA_mo_419328_proof

open MeasureTheory OMA.S_mo_419328
open scoped RealInnerProductSpace

/-- The unit interval indicator `1_{[n, n+1)}` in `L²(ℝ)`. -/
private noncomputable def e (n : ℤ) : Lp ℝ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 (s := Set.Ico (n : ℝ) ((n : ℝ) + 1)) measurableSet_Ico
    (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top) (1 : ℝ)

private lemma e_inner_self (n : ℤ) : ⟪e n, e n⟫ = 1 := by
  rw [L2.inner_def]
  have h1 : (fun x => ⟪(e n : ℝ → ℝ) x, (e n : ℝ → ℝ) x⟫) =ᵐ[volume]
      (Set.Ico (n : ℝ) ((n : ℝ) + 1)).indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure ℝ))
      (s := Set.Ico (n : ℝ) ((n : ℝ) + 1)) (hs := measurableSet_Ico)
      (hμs := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top) (c := (1 : ℝ))] with x hx
    change (e n : ℝ → ℝ) x = _ at hx
    rw [hx]
    by_cases hmem : x ∈ Set.Ico (n : ℝ) ((n : ℝ) + 1)
    · simp [Set.indicator_of_mem hmem]
    · simp [Set.indicator_of_notMem hmem]
  rw [integral_congr_ae h1, integral_indicator measurableSet_Ico, setIntegral_const]
  simp [Measure.real, Real.volume_Ico]

private lemma e_inner_ne {n m : ℤ} (hnm : n ≠ m) : ⟪e n, e m⟫ = 0 := by
  rw [L2.inner_def]
  have hdisj : Disjoint (Set.Ico (n : ℝ) ((n : ℝ) + 1)) (Set.Ico (m : ℝ) ((m : ℝ) + 1)) := by
    rw [Set.disjoint_left]
    intro x hxn hxm
    rcases lt_or_gt_of_ne hnm with hlt | hgt
    · have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      linarith [hxn.2, hxm.1]
    · have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      linarith [hxm.2, hxn.1]
  have h1 : (fun x => ⟪(e n : ℝ → ℝ) x, (e m : ℝ → ℝ) x⟫) =ᵐ[volume] fun _ => (0 : ℝ) := by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure ℝ))
      (s := Set.Ico (n : ℝ) ((n : ℝ) + 1)) (hs := measurableSet_Ico)
      (hμs := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top) (c := (1 : ℝ)),
      indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure ℝ))
      (s := Set.Ico (m : ℝ) ((m : ℝ) + 1)) (hs := measurableSet_Ico)
      (hμs := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top) (c := (1 : ℝ))] with x hxn hxm
    change (e n : ℝ → ℝ) x = _ at hxn
    change (e m : ℝ → ℝ) x = _ at hxm
    rw [hxn, hxm]
    by_cases hmem : x ∈ Set.Ico (n : ℝ) ((n : ℝ) + 1)
    · have hnot : x ∉ Set.Ico (m : ℝ) ((m : ℝ) + 1) := Set.disjoint_left.mp hdisj hmem
      simp [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot]
    · simp [Set.indicator_of_notMem hmem]
  rw [integral_congr_ae h1, integral_zero]

private lemma e_norm_sq_sum_smul (t : Finset ℤ) (c : ℤ → ℝ) :
    ‖∑ k ∈ t, c k • e k‖ ^ 2 = ∑ k ∈ t, (c k) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [inner_sum, Finset.sum_eq_single k]
  · rw [inner_smul_left, inner_smul_right, e_inner_self]
    simp [sq]
  · intro j _ hjk
    rw [inner_smul_left, inner_smul_right, e_inner_ne hjk.symm]
    simp
  · intro hk'
    exact absurd hk hk'

private lemma shift_e (k n : ℤ) : shift k (e n) = e (n + k) := by
  apply Lp.ext
  have hmp := measurePreserving_sub_right (volume : Measure ℝ) (k : ℝ)
  have h1 : (shift k (e n) : ℝ → ℝ) =ᵐ[volume] (fun x => (e n : ℝ → ℝ) (x - (k : ℝ))) :=
    Lp.coeFn_compMeasurePreserving (e n) hmp
  have h2 : (e n : ℝ → ℝ) =ᵐ[volume]
      (Set.Ico (n : ℝ) ((n : ℝ) + 1)).indicator (fun _ => (1 : ℝ)) :=
    indicatorConstLp_coeFn
  have h2' : (fun x => (e n : ℝ → ℝ) (x - (k : ℝ))) =ᵐ[volume]
      (fun x => (Set.Ico (n : ℝ) ((n : ℝ) + 1)).indicator (fun _ => (1 : ℝ)) (x - (k : ℝ))) :=
    hmp.quasiMeasurePreserving.ae_eq_comp h2
  have h3 : (e (n + k) : ℝ → ℝ) =ᵐ[volume]
      (Set.Ico ((n + k : ℤ) : ℝ) (((n + k : ℤ) : ℝ) + 1)).indicator (fun _ => (1 : ℝ)) :=
    indicatorConstLp_coeFn
  filter_upwards [h1, h2', h3] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3]
  have hmem : x - (k : ℝ) ∈ Set.Ico (n : ℝ) ((n : ℝ) + 1) ↔
      x ∈ Set.Ico ((n + k : ℤ) : ℝ) (((n + k : ℤ) : ℝ) + 1) := by
    simp only [Set.mem_Ico, Int.cast_add]
    constructor <;> intro ⟨ha, hb⟩ <;> constructor <;> linarith
  by_cases h : x - (k : ℝ) ∈ Set.Ico (n : ℝ) ((n : ℝ) + 1)
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hmem.mp h)]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hmem.mpr h)]

private noncomputable def φ : Lp ℝ 2 (volume : Measure ℝ) := e 0 - e 1

private lemma shift_phi (k : ℤ) : shift k φ = e k - e (k + 1) := by
  have hsub : shift k (e 0 - e 1) = shift k (e 0) - shift k (e 1) := by
    apply Lp.ext
    have hmp := measurePreserving_sub_right (volume : Measure ℝ) (k : ℝ)
    filter_upwards [Lp.coeFn_compMeasurePreserving (e 0 - e 1) hmp,
      hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_sub (e 0) (e 1)),
      Lp.coeFn_sub (shift k (e 0)) (shift k (e 1)),
      Lp.coeFn_compMeasurePreserving (e 0) hmp,
      Lp.coeFn_compMeasurePreserving (e 1) hmp] with x h1 h2 h3 h4 h5
    simp only [shift] at h3 ⊢
    simp only [Function.comp_apply, Pi.sub_apply] at h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5]
  change shift k (e 0 - e 1) = _
  rw [hsub, shift_e, shift_e, zero_add, add_comm]

private lemma summable_smul_e {c : ℤ → ℝ} (hc : Summable (fun k => (c k) ^ 2)) :
    Summable (fun k => c k • e k) := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  have hvan := (summable_iff_vanishing_norm.mp hc) (ε ^ 2) (sq_pos_of_pos hε)
  rcases hvan with ⟨s, hs⟩
  refine ⟨s, fun t ht => ?_⟩
  have hsum_nonneg : 0 ≤ ∑ k ∈ t, (c k) ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hlt : ∑ k ∈ t, (c k) ^ 2 < ε ^ 2 := by
    have := hs t ht
    rwa [Real.norm_eq_abs, abs_of_nonneg hsum_nonneg] at this
  have hsq : ‖∑ k ∈ t, c k • e k‖ ^ 2 < ε ^ 2 := by
    rwa [e_norm_sq_sum_smul]
  nlinarith [norm_nonneg (∑ k ∈ t, c k • e k)]

private lemma summable_smul_shift_phi {c : ℤ → ℝ} (hc : Summable (fun k => (c k) ^ 2)) :
    Summable (fun k => c k • shift k φ) := by
  have h1 : Summable (fun k => c k • e k) := summable_smul_e hc
  have h2 : Summable (fun k => c k • e (k + 1)) := by
    have hc' : Summable (fun k : ℤ => (c (k - 1)) ^ 2) :=
      hc.comp_injective (fun a b (hab : a - 1 = b - 1) => by omega)
    have hs' := summable_smul_e hc'
    have hcomp : Summable (fun k : ℤ => c (k + 1 - 1) • e (k + 1)) :=
      hs'.comp_injective (fun a b (hab : a + 1 = b + 1) => by omega)
    refine hcomp.congr fun k => ?_
    simp
  have hdiff := h1.sub h2
  refine hdiff.congr fun k => ?_
  rw [shift_phi, smul_sub]

private lemma inner_e_of_hasSum {c : ℤ → ℝ} {f : Lp ℝ 2 (volume : Measure ℝ)}
    (hf : HasSum (fun k => c k • shift k φ) f) (n : ℤ) :
    ⟪e n, f⟫ = c n - c (n - 1) := by
  have hcont : Continuous (fun g : Lp ℝ 2 (volume : Measure ℝ) => ⟪e n, g⟫) :=
    continuous_const.inner continuous_id
  have hinner : HasSum (fun k => ⟪e n, c k • shift k φ⟫) ⟪e n, f⟫ :=
    hf.map (innerSL ℝ (e n)).toAddMonoidHom hcont
  have hfin : HasSum (fun k => ⟪e n, c k • shift k φ⟫)
      (∑ k ∈ ({n, n - 1} : Finset ℤ), ⟪e n, c k • shift k φ⟫) := by
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [shift_phi, inner_smul_right, inner_sub_right, e_inner_ne (Ne.symm hk.1),
      e_inner_ne (by intro h; apply hk.2; linarith)]
    simp
  have heq := hinner.unique hfin
  rw [heq, Finset.sum_pair (by omega : n ≠ n - 1)]
  rw [shift_phi, shift_phi, inner_smul_right, inner_sub_right,
    inner_smul_right, inner_sub_right]
  rw [e_inner_self, e_inner_ne (by omega : n ≠ n + 1),
    e_inner_ne (by omega : n ≠ n - 1), show n - 1 + 1 = n by ring, e_inner_self]
  ring

private lemma e0_not_mem_shiftSeriesSpace : e 0 ∉ shiftSeriesSpace φ := by
  rintro ⟨c, hc, hf⟩
  have hrec : ∀ n : ℤ, c n - c (n - 1) = ⟪e n, e 0⟫ := fun n => (inner_e_of_hasSum hf n).symm
  have hpos : ∀ m : ℕ, c (m : ℤ) = c 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      have h := hrec (m + 1 : ℕ)
      rw [e_inner_ne (by positivity : ((m + 1 : ℕ) : ℤ) ≠ 0)] at h
      have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
      rw [hsub] at h
      linarith
  have hc0 : c 0 = 0 := by
    by_contra hne
    have hnat : Summable (fun m : ℕ => (c (m : ℤ)) ^ 2) :=
      hc.comp_injective Int.ofNat_injective
    have htend := hnat.tendsto_atTop_zero
    have hconst : (fun m : ℕ => (c (m : ℤ)) ^ 2) = fun _ => (c 0) ^ 2 := by
      ext m; rw [hpos m]
    rw [hconst] at htend
    have h0 : (c 0) ^ 2 = 0 := tendsto_nhds_unique tendsto_const_nhds htend
    exact hne (sq_eq_zero_iff.mp h0)
  have hneg : ∀ m : ℕ, c (-(m : ℤ) - 1) = c (-1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h := hrec (-(m : ℤ) - 1)
      rw [e_inner_ne (by omega : -(m : ℤ) - 1 ≠ 0)] at h
      have hsub : (-(m : ℤ) - 1) - 1 = -((m + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
      rw [hsub] at h
      linarith
  have hcm1 : c (-1) = 0 := by
    by_contra hne
    have hinj : Function.Injective (fun m : ℕ => -(m : ℤ) - 1) := by
      intro a b hab
      dsimp only at hab
      omega
    have hnat : Summable (fun m : ℕ => (c (-(m : ℤ) - 1)) ^ 2) :=
      hc.comp_injective hinj
    have htend := hnat.tendsto_atTop_zero
    have hconst : (fun m : ℕ => (c (-(m : ℤ) - 1)) ^ 2) = fun _ => (c (-1)) ^ 2 := by
      ext m; rw [hneg m]
    rw [hconst] at htend
    have h0 : (c (-1)) ^ 2 = 0 := tendsto_nhds_unique tendsto_const_nhds htend
    exact hne (sq_eq_zero_iff.mp h0)
  have h0 := hrec 0
  rw [e_inner_self, zero_sub, hc0, hcm1] at h0
  linarith

private lemma approx_identity (N : ℕ) (hN : 0 < N) :
    ∑ k ∈ Finset.range N, (((N : ℝ) - (k : ℝ)) / (N : ℝ)) • shift (k : ℤ) φ =
      e 0 - (1 / (N : ℝ)) • ∑ k ∈ Finset.range N, e ((k : ℤ) + 1) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  suffices h : ∑ k ∈ Finset.range N, ((N : ℝ) - (k : ℝ)) • shift (k : ℤ) φ =
      (N : ℝ) • e 0 - ∑ k ∈ Finset.range N, e ((k : ℤ) + 1) by
    have h1 : ∑ k ∈ Finset.range N, (((N : ℝ) - (k : ℝ)) / (N : ℝ)) • shift (k : ℤ) φ =
        (1 / (N : ℝ)) • ∑ k ∈ Finset.range N, ((N : ℝ) - (k : ℝ)) • shift (k : ℤ) φ := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul]; ring_nf
    rw [h1, h, smul_sub, smul_smul, one_div_mul_cancel hN0, one_smul]
  clear hN0
  have htel : ∀ n : ℕ, ∑ k ∈ Finset.range n, shift (k : ℤ) φ = e 0 - e (n : ℤ) := by
    intro n
    induction n with
    | zero => simp
    | succ r ihr =>
      rw [Finset.sum_range_succ, ihr, shift_phi]
      push_cast
      abel
  induction N with
  | zero => exact absurd hN (lt_irrefl 0)
  | succ m ih =>
    cases m with
    | zero =>
      simp [shift_phi]
    | succ m =>
      have ihm := ih (Nat.succ_pos m)
      rw [Finset.sum_range_succ (f := fun k => (((m + 2 : ℕ) : ℝ) - (k : ℝ)) • shift (k : ℤ) φ),
        Finset.sum_range_succ (f := fun k => e ((k : ℤ) + 1))]
      have hsplit : ∑ k ∈ Finset.range (m + 1), (((m + 2 : ℕ) : ℝ) - (k : ℝ)) • shift (k : ℤ) φ =
          (∑ k ∈ Finset.range (m + 1), (((m + 1 : ℕ) : ℝ) - (k : ℝ)) • shift (k : ℤ) φ) +
          ∑ k ∈ Finset.range (m + 1), shift (k : ℤ) φ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have : (((m + 2 : ℕ) : ℝ) - (k : ℝ)) = (((m + 1 : ℕ) : ℝ) - (k : ℝ)) + 1 := by
          push_cast; ring
        rw [this, add_smul, one_smul]
      rw [hsplit, ihm, htel (m + 1)]
      have hcoeff : (((m + 2 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) = 1 := by push_cast; ring
      rw [hcoeff, one_smul, shift_phi]
      have hNcast : ((m + 2 : ℕ) : ℝ) • e 0 = ((m + 1 : ℕ) : ℝ) • e 0 + e 0 := by
        have : ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [this, add_smul, one_smul]
      rw [hNcast]
      abel

private lemma e0_mem_closure : e 0 ∈ closure (shiftSeriesSpace φ) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε ^ 2)
  have hNpos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    rw [hN0, Nat.cast_zero] at hN
    linarith [div_pos one_pos (sq_pos_of_pos hε)]
  let S : Finset ℤ := (Finset.range N).image (fun k : ℕ => (k : ℤ))
  let c : ℤ → ℝ := fun k =>
    if k ∈ S then (((N : ℝ) - (k : ℝ)) / (N : ℝ)) else 0
  let h : Lp ℝ 2 (volume : Measure ℝ) :=
    ∑ k ∈ Finset.range N, (((N : ℝ) - (k : ℝ)) / (N : ℝ)) • shift (k : ℤ) φ
  refine ⟨h, ?_, ?_⟩
  · refine ⟨c, ?_, ?_⟩
    · refine summable_of_ne_finset_zero (s := S) fun k hk => ?_
      change (if k ∈ S then _ else 0) ^ 2 = 0
      rw [if_neg hk]; simp
    · have hsum : HasSum (fun k => c k • shift k φ) (∑ k ∈ S, c k • shift k φ) := by
        apply hasSum_sum_of_ne_finset_zero
        intro k hk
        change (if k ∈ S then _ else 0) • shift k φ = 0
        rw [if_neg hk, zero_smul]
      have heq : ∑ k ∈ S, c k • shift k φ = h := by
        dsimp only [S, h]
        rw [Finset.sum_image (g := fun k : ℕ => (k : ℤ)) (fun a _ b _ hab => Int.ofNat.inj hab)]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hmem : (k : ℤ) ∈ (Finset.range N).image (fun k : ℕ => (k : ℤ)) :=
          Finset.mem_image_of_mem _ hk
        change (if (k : ℤ) ∈ (Finset.range N).image (fun k : ℕ => (k : ℤ)) then _ else 0) • _ = _
        rw [if_pos hmem]
        simp
      rwa [heq] at hsum
  · dsimp only [h]
    rw [dist_eq_norm, approx_identity N hNpos]
    have hsub : e 0 - (e 0 - (1 / (N : ℝ)) • ∑ k ∈ Finset.range N, e ((k : ℤ) + 1)) =
        (1 / (N : ℝ)) • ∑ k ∈ Finset.range N, e ((k : ℤ) + 1) := by abel
    rw [hsub]
    have hNreal : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
    have hnorm_sq : ‖(1 / (N : ℝ)) • ∑ k ∈ Finset.range N, e ((k : ℤ) + 1)‖ ^ 2 =
        1 / (N : ℝ) := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hNreal)]
      let T : Finset ℤ := (Finset.range N).image (fun k : ℕ => (k : ℤ) + 1)
      have hT : ∑ k ∈ Finset.range N, e ((k : ℤ) + 1) = ∑ k ∈ T, (1 : ℝ) • e k := by
        dsimp only [T]
        rw [Finset.sum_image (fun a _ b _ hab => by omega)]
        simp
      rw [hT, e_norm_sq_sum_smul]
      have hcard : T.card = N := by
        dsimp only [T]
        rw [Finset.card_image_of_injective _ (fun a b hab => by omega), Finset.card_range]
      simp only [one_pow, Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
      field_simp
    have hlt : 1 / (N : ℝ) < ε ^ 2 := by
      rw [div_lt_iff₀ hNreal]
      have := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hN
      linarith
    nlinarith [norm_nonneg ((1 / (N : ℝ)) • ∑ k ∈ Finset.range N, e ((k : ℤ) + 1))]

end OMA_mo_419328_proof

theorem OMA.solution : type_of% @OMA.S_mo_419328.main := by
  refine ⟨OMA_mo_419328_proof.φ, ?_, ?_, ?_⟩
  · intro c hc
    exact OMA_mo_419328_proof.summable_smul_shift_phi hc
  · intro hclosed
    exact OMA_mo_419328_proof.e0_not_mem_shiftSeriesSpace
      (hclosed.closure_eq ▸ OMA_mo_419328_proof.e0_mem_closure)
  · intro heq
    have hclosed : IsClosed (OMA.S_mo_419328.shiftSeriesSpace OMA_mo_419328_proof.φ) := by
      rw [heq]
      exact Submodule.isClosed_topologicalClosure _
    exact OMA_mo_419328_proof.e0_not_mem_shiftSeriesSpace
      (hclosed.closure_eq ▸ OMA_mo_419328_proof.e0_mem_closure)
