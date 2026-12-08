import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1_H1_R1
import Mathlib

/- Compact off-site slabs and scalar tests of a Coulomb potential. -/

namespace OMA.MaxwellCompactSlab

open Arxiv.«2607.27197» Filter Set InnerProductSpace
open scoped Topology BigOperators ContDiff

abbrev E := EuclideanSpace ℝ (Fin 3)

theorem potential_tendsto_zero {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) :
    Tendsto (potential q a) (cocompact E) (𝓝 0) := by
  unfold potential
  have h (j : Fin n) : Tendsto (fun x => q j * (dist x (a j))⁻¹) (cocompact E) (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp (tendsto_dist_right_cocompact_atTop (a j))).const_mul (q j)
  simpa only [div_eq_mul_inv, Finset.sum_const_zero] using
    (tendsto_finsetSum Finset.univ fun j _ => h j)

theorem isClosed_slab {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    (ha : Function.Injective a) (hq : ∀ j, q j ≠ 0)
    {K : Set ℝ} (hK : IsCompact K) :
    IsClosed {x : E | x ∉ range a ∧ potential q a x ∈ K} := by
  classical
  let d (x : E) := ∏ i : Fin n, dist x (a i)
  let N (x : E) := ∑ i : Fin n, q i * ∏ j ∈ Finset.univ.erase i, dist x (a j)
  have hd : Continuous d := by unfold d; fun_prop
  have hN : Continuous N := by unfold N; fun_prop
  have hoff (x : E) (hx : x ∉ range a) : d x ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr fun i _ => dist_ne_zero.mpr fun he => hx ⟨i, he.symm⟩
  have hformula (x : E) (hx : x ∉ range a) : N x = potential q a x * d x := by
    simp only [N, potential, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have hi0 : dist x (a i) ≠ 0 := dist_ne_zero.mpr fun he => hx ⟨i, he.symm⟩
    rw [show d x = dist x (a i) * ∏ j ∈ Finset.univ.erase i, dist x (a j) from
      (Finset.mul_prod_erase _ _ hi).symm, ← mul_assoc, div_mul_cancel₀ _ hi0]
  have hpole (i : Fin n) : d (a i) = 0 ∧ N (a i) ≠ 0 := by
    constructor
    · exact Finset.prod_eq_zero (Finset.mem_univ i) (dist_self _)
    · have hsum : N (a i) = q i * ∏ j ∈ Finset.univ.erase i, dist (a i) (a j) := by
        apply Finset.sum_eq_single i
        · intro j _ hji
          rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hji, Finset.mem_univ i⟩)
            (dist_self (a i)), mul_zero]
        · simp
      rw [hsum]
      exact mul_ne_zero (hq i) (Finset.prod_ne_zero_iff.mpr fun j hj =>
        dist_ne_zero.mpr fun he => (Finset.mem_erase.mp hj).1 (ha he).symm)
  let S := {x : E | x ∉ range a ∧ potential q a x ∈ K}
  let T := {z : E × K | N z.1 = (z.2 : ℝ) * d z.1}
  have hT : IsClosed T := isClosed_eq (hN.comp continuous_fst)
    ((continuous_subtype_val.comp continuous_snd).mul (hd.comp continuous_fst))
  have hST : Prod.fst '' T = S := by
    ext x
    constructor
    · rintro ⟨⟨y, t⟩, hyt, rfl⟩
      have hy : y ∉ range a := by
        rintro ⟨i, rfl⟩
        exact (hpole i).2 (by simpa [T, (hpole i).1] using hyt)
      have he : potential q a y = (t : ℝ) := by
        change N y = (t : ℝ) * d y at hyt
        rw [hformula y hy] at hyt
        exact mul_right_cancel₀ (hoff y hy) hyt
      exact ⟨hy, he ▸ t.property⟩
    · rintro ⟨hx, hval⟩
      exact ⟨(x, ⟨potential q a x, hval⟩), hformula x hx, rfl⟩
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  change IsClosed S
  exact hST ▸ isClosedMap_fst_of_compactSpace _ hT

theorem exists_dist_slab_pos {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    (ha : Function.Injective a) (hq : ∀ j, q j ≠ 0)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ r > (0 : ℝ), ∀ x : E, x ∉ range a → potential q a x ∈ K →
      ∀ j, r ≤ dist x (a j) := by
  let S := {x : E | x ∉ range a ∧ potential q a x ∈ K}
  have hS : IsClosed S := isClosed_slab q a ha hq hK
  have hnear (j : Fin n) : Sᶜ ∈ 𝓝 (a j) :=
    hS.isOpen_compl.mem_nhds (show a j ∈ Sᶜ from fun h => h.1 ⟨j, rfl⟩)
  choose r hr hsub using fun j => Metric.mem_nhds_iff.mp (hnear j)
  rcases isEmpty_or_nonempty (Fin n) with hempty | hnonempty
  · exact ⟨1, one_pos, fun _ _ _ j => (hempty.false j).elim⟩
  · obtain ⟨j₀⟩ := hnonempty
    have hrange : (Finset.univ : Finset (Fin n)).Nonempty := ⟨j₀, Finset.mem_univ j₀⟩
    refine ⟨Finset.univ.inf' hrange r, (Finset.lt_inf'_iff _).mpr fun j _ => hr j, ?_⟩
    intro x hx hval j
    apply (Finset.inf'_le r (Finset.mem_univ j)).trans
    apply le_of_not_gt
    intro hlt
    exact hsub j (show x ∈ Metric.ball (a j) (r j) from hlt) ⟨hx, hval⟩

theorem isCompact_slab {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    (ha : Function.Injective a) (hq : ∀ j, q j ≠ 0)
    {K : Set ℝ} (hK : IsCompact K) (hzero : (0 : ℝ) ∉ K) :
    IsCompact {x : E | x ∉ range a ∧ potential q a x ∈ K} := by
  have hclosed := isClosed_slab q a ha hq hK
  have hinf : {x : E | potential q a x ∈ K}ᶜ ∈ cocompact E :=
    (potential_tendsto_zero q a) (hK.isClosed.isOpen_compl.mem_nhds hzero)
  obtain ⟨C, hC, hsub⟩ := mem_cocompact'.mp hinf
  exact hC.of_isClosed_subset hclosed fun x hx => hsub (by simpa using hx.2)

theorem potential_contDiffAt_offsite {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {x : E} (hx : x ∉ range a) (m : ℕ∞ω) :
    ContDiffAt ℝ m (potential q a) x := by
  unfold potential
  apply ContDiffAt.sum
  intro i _
  have hi : x - a i ≠ 0 := sub_ne_zero.mpr (fun h => hx ⟨i, h.symm⟩)
  have hn : ContDiffAt ℝ m (fun y : E => ‖y - a i‖) x :=
    (contDiffAt_id.sub contDiffAt_const).norm ℝ hi
  have hd : ContDiffAt ℝ m (fun y : E => ‖y - a i‖⁻¹) x :=
    hn.inv (norm_ne_zero_iff.mpr hi)
  simpa only [div_eq_mul_inv, dist_eq_norm] using (contDiffAt_const (c := q i)).mul hd

theorem norm_fderiv_contDiffAt_regular {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {x : E} (hx : x ∉ range a) (hreg : fderiv ℝ (potential q a) x ≠ 0) (m : ℕ∞ω) :
    ContDiffAt ℝ m (fun y => ‖fderiv ℝ (potential q a) y‖) x := by
  let L := (toDual ℝ E).symm
  have hL : ContDiff ℝ m L := L.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
  have hd := (potential_contDiffAt_offsite q a hx (m + 1)).fderiv_right le_rfl
  have hcomp : ContDiffAt ℝ m (fun y => L (fderiv ℝ (potential q a) y)) x :=
    hL.contDiffAt.comp x hd
  have hz : L (fderiv ℝ (potential q a) x) ≠ 0 := fun h =>
    hreg (L.injective (h.trans L.map_zero.symm))
  simpa only [L, LinearIsometryEquiv.norm_map] using hcomp.norm ℝ hz

noncomputable def scalarTest {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    (ψ : ℝ → ℝ) (x : E) : ℝ :=
  if x ∈ range a then 0 else ψ (potential q a x)

private theorem scalarTest_support_subset {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {ψ : ℝ → ℝ} {K : Set ℝ} (hψ : Function.support ψ ⊆ K) :
    Function.support (scalarTest q a ψ) ⊆ {x : E | x ∉ range a ∧ potential q a x ∈ K} := by
  intro x hx
  by_cases h : x ∈ range a
  · exact (hx (by simp [scalarTest, h])).elim
  · exact ⟨h, hψ (by simpa only [Function.mem_support, scalarTest, if_neg h] using hx)⟩

theorem scalarTest_tsupport_subset {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    (ha : Function.Injective a) (hq : ∀ j, q j ≠ 0)
    {ψ : ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K) (hzero : (0 : ℝ) ∉ K)
    (hψ : Function.support ψ ⊆ K) :
    tsupport (scalarTest q a ψ) ⊆ {x : E | x ∉ range a ∧ potential q a x ∈ K} :=
  closure_minimal (scalarTest_support_subset q a hψ) (isCompact_slab q a ha hq hK hzero).isClosed

theorem scalarTest_hasCompactSupport {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    (ha : Function.Injective a) (hq : ∀ j, q j ≠ 0)
    {ψ : ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K) (hzero : (0 : ℝ) ∉ K)
    (hψ : Function.support ψ ⊆ K) : HasCompactSupport (scalarTest q a ψ) := by
  have hS := isCompact_slab q a ha hq hK hzero
  exact hS.of_isClosed_subset isClosed_closure (scalarTest_tsupport_subset q a ha hq hK hzero hψ)

theorem scalarTest_eventually_zero_at_site {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    (ha : Function.Injective a) (hq : ∀ j, q j ≠ 0)
    {ψ : ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K) (hzero : (0 : ℝ) ∉ K)
    (hψ : Function.support ψ ⊆ K) {x : E} (hx : x ∈ range a) :
    scalarTest q a ψ =ᶠ[𝓝 x] (0 : E → ℝ) := by
  have hS := isCompact_slab q a ha hq hK hzero
  have hn : x ∈ {y : E | y ∉ range a ∧ potential q a y ∈ K}ᶜ :=
    fun h => h.1 hx
  filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hn] with y hy
  exact not_not.mp fun h => hy (scalarTest_support_subset q a hψ h)

theorem scalarTest_hasFDerivAt_offsite {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {ψ : ℝ → ℝ} {x : E} (hx : x ∉ range a)
    (hψ : DifferentiableAt ℝ ψ (potential q a x)) :
    HasFDerivAt (scalarTest q a ψ)
      ((fderiv ℝ ψ (potential q a x)).comp (fderiv ℝ (potential q a) x)) x := by
  have hU := (potential_contDiffAt_offsite q a hx 1).differentiableAt one_ne_zero
  apply (hψ.hasFDerivAt.comp x hU.hasFDerivAt).congr_of_eventuallyEq
  have hopen := (finite_range a).isClosed.isOpen_compl
  filter_upwards [hopen.mem_nhds hx] with y hy
  exact if_neg hy

theorem scalarTest_hasFDerivAt_site {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    (ha : Function.Injective a) (hq : ∀ j, q j ≠ 0)
    {ψ : ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K) (hzero : (0 : ℝ) ∉ K)
    (hψ : Function.support ψ ⊆ K) {x : E} (hx : x ∈ range a) :
    HasFDerivAt (scalarTest q a ψ) (0 : E →L[ℝ] ℝ) x :=
  (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq
    (scalarTest_eventually_zero_at_site q a ha hq hK hzero hψ hx)

theorem scalarTest_contDiff {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    (ha : Function.Injective a) (hq : ∀ j, q j ≠ 0)
    {ψ : ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K) (hzero : (0 : ℝ) ∉ K)
    (hψ : Function.support ψ ⊆ K) {m : ℕ∞ω} (hψsmooth : ContDiff ℝ m ψ) :
    ContDiff ℝ m (scalarTest q a ψ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ range a
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (scalarTest_eventually_zero_at_site q a ha hq hK hzero hψ hx)
  · apply (hψsmooth.contDiffAt.comp x (potential_contDiffAt_offsite q a hx m)).congr_of_eventuallyEq
    filter_upwards [(finite_range a).isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact if_neg hy

end OMA.MaxwellCompactSlab

/- Gradient-cube integrability on bounded Maxwell level windows. -/

namespace OMA.MaxwellWindowIntegrable

open Arxiv.«2607.27197» InnerProductSpace MeasureTheory Set Filter
open scoped BigOperators Topology

abbrev E := EuclideanSpace ℝ (Fin 3)

lemma dist_derivative (a x : E) (h : x ≠ a) :
    HasFDerivAt (fun y => dist y a) ((dist x a)⁻¹ • innerSL ℝ (x-a)) x := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have hs : HasFDerivAt (fun y : E => ‖y-a‖^2) (2 • innerSL ℝ (x-a)) x := by
    simpa using ((hasFDerivAt_id x).sub_const a).norm_sq
  convert! hs.sqrt (pow_ne_zero 2 hn) using 1
  · funext y
    simp [dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
  · simp only [dist_eq_norm, Real.sqrt_sq (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    field_simp
    norm_num

noncomputable def dCharge (q : ℝ) (a x : E) : E →L[ℝ] ℝ :=
  (-q / dist x a ^ 3) • innerSL ℝ (x-a)

lemma charge_derivative (q : ℝ) (a x : E) (h : x ≠ a) :
    HasFDerivAt (fun y => q / dist y a) (dCharge q a x) x := by
  have hn : dist x a ≠ 0 := dist_ne_zero.mpr h
  have hd := dist_derivative a x h
  convert! ((hasDerivAt_inv hn).comp_hasFDerivAt x hd).const_mul q using 1
  dsimp [dCharge]
  rw [smul_smul, smul_smul]
  congr 1
  field_simp
lemma potential_derivative {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E)
    (hx : ∀ j, x ≠ a j) :
    fderiv ℝ (potential q a) x = ∑ j, dCharge (q j) (a j) x := by
  exact (HasFDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => charge_derivative (q j) (a j) x (hx j))).fderiv


private theorem norm_dCharge (q : ℝ) (a x : E) (h : x ≠ a) :
    ‖dCharge q a x‖ = |q| / dist x a ^ 2 := by
  have hd := dist_pos.mpr h
  rw [dCharge, norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_div, abs_neg,
    abs_of_pos (pow_pos hd _), ← dist_eq_norm]
  field_simp [hd.ne']

/-- Cubed gradient norm is integrable on every closed pole-free set,
even when the set is unbounded. -/
theorem integrableOn_closed_away {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {S : Set E} (hS : IsClosed S) (haway : ∀ j, a j ∉ S) :
    IntegrableOn (fun x => ‖fderiv ℝ (potential q a) x‖ ^ 3) S := by
  classical
  have hSep (j : Fin n) : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, δ ≤ dist x (a j) := by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hS.isOpen_compl (a j) (haway j)
    exact ⟨δ, hδ, fun x hx => le_of_not_gt fun hn => hball hn hx⟩
  choose δ hδ hdist using hSep
  let c (j : Fin n) := 1 + (1 + ‖a j‖) / δ j
  let C := ∑ j, |q j| * (c j) ^ 2
  have hC : 0 ≤ C := Finset.sum_nonneg (fun _ _ => by positivity)
  have hpoint (x : E) (hx : x ∈ S) : ‖fderiv ℝ (potential q a) x‖ ≤ C / (1 + ‖x‖) ^ 2 := by
    have hxaway (j : Fin n) : x ≠ a j := fun h => haway j (h ▸ hx)
    rw [potential_derivative q a x hxaway]
    have hterm (j : Fin n) :
        ‖dCharge (q j) (a j) x‖ ≤ |q j| * c j ^ 2 / (1 + ‖x‖) ^ 2 := by
      have hdistp : 0 < dist x (a j) := (hδ j).trans_le (hdist j x hx)
      have hxp : 0 < 1 + ‖x‖ := by positivity
      have hratio : 1 + ‖x‖ ≤ c j * dist x (a j) := by
        have htri : ‖x‖ ≤ dist x (a j) + ‖a j‖ := by
          rw [dist_eq_norm]
          simpa only [sub_add_cancel] using (norm_add_le (x - a j) (a j))
        have hmul : 1 + ‖a j‖ ≤ (1 + ‖a j‖) / δ j * dist x (a j) := by
          calc
            _ = (1 + ‖a j‖) / δ j * δ j := (div_mul_cancel₀ _ (hδ j).ne').symm
            _ ≤ _ := mul_le_mul_of_nonneg_left (hdist j x hx) (div_nonneg (by positivity) (hδ j).le)
        dsimp only [c]
        linarith
      have hsquare := pow_le_pow_left₀ hxp.le hratio 2
      rw [mul_pow] at hsquare
      rw [norm_dCharge _ _ _ (hxaway j)]
      apply (div_le_div_iff₀ (pow_pos hdistp _) (pow_pos hxp _)).mpr
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsquare (abs_nonneg (q j))
    calc
      _ ≤ ∑ j, ‖dCharge (q j) (a j) x‖ := norm_sum_le _ _
      _ ≤ ∑ j, |q j| * c j ^ 2 / (1 + ‖x‖) ^ 2 := Finset.sum_le_sum (fun j _ => hterm j)
      _ = _ := by rw [← Finset.sum_div]
  let G (x : E) := ‖∑ j, dCharge (q j) (a j) x‖ ^ 3
  have hG : Measurable G := by
    unfold G dCharge
    fun_prop
  have hEq : EqOn (fun x : E => ‖fderiv ℝ (potential q a) x‖ ^ 3) G S := by
    intro x hx
    change ‖fderiv ℝ (potential q a) x‖ ^ 3 = G x
    rw [potential_derivative q a x (fun j h => haway j (h ▸ hx))]
  apply (integrableOn_congr_fun hEq hS.measurableSet).mpr
  have hdecay : Integrable (fun x : E => C ^ 3 * (1 + ‖x‖) ^ (-(6 : ℝ))) volume := by
    apply Integrable.const_mul
    apply integrable_one_add_norm
    norm_num
  apply hdecay.integrableOn.mono' hG.aestronglyMeasurable
  filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
  rw [← hEq hx, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hxp : 0 < 1 + ‖x‖ := by positivity
  calc
    _ ≤ (C / (1 + ‖x‖) ^ 2) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) (hpoint x hx) _
    _ = _ := by
      rw [Real.rpow_neg hxp.le]
      rw [div_pow, ← pow_mul, div_eq_mul_inv]
      norm_num

/-- The bounded level window can include zero and the artificial potential
values at the finitely many sites. -/
theorem integrableOn_level_window {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    (ha : Function.Injective a) (hq : ∀ j, q j ≠ 0) {K : Set ℝ} (hK : IsCompact K) :
    IntegrableOn (fun x => ‖fderiv ℝ (potential q a) x‖ ^ 3)
      {x : E | potential q a x ∈ K} := by
  let S : Set E := {x : E | x ∉ range a ∧ potential q a x ∈ K}
  have hclosed : IsClosed S := OMA.MaxwellCompactSlab.isClosed_slab q a ha hq hK
  have hAway (j : Fin n) : a j ∉ S := fun h => h.1 ⟨j, rfl⟩
  have hI := integrableOn_closed_away q a hclosed hAway
  have hsites : ∀ᵐ x ∂(volume : Measure E), x ∉ range a := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using (Set.finite_range a).measure_zero (volume : Measure E)
  have hSets : S =ᵐ[volume] {x : E | potential q a x ∈ K} := by
    filter_upwards [hsites] with x hx
    apply propext
    change (x ∉ range a ∧ potential q a x ∈ K) ↔ potential q a x ∈ K
    exact and_iff_right hx
  exact (integrableOn_congr_set_ae hSets).mp hI

end OMA.MaxwellWindowIntegrable

/- A compactly supported flux test avoids integration on level surfaces. -/

namespace OMA.MaxwellWeakFlux

open MeasureTheory Filter
open scoped BigOperators

abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Each directional derivative of a compactly supported C¹ coefficient
has zero integral over space. -/
theorem integral_direction_eq_zero (f : Space → ℝ) (v : Space)
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    (∫ x, fderiv ℝ f x v) = 0 := by
  have hi : Integrable (fun x => fderiv ℝ f x v) :=
    ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hs.fderiv_apply ℝ v)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure Space)) (f := fun _ => (1 : ℝ)) (g := f) (v := v)
    (by simp) (by simpa using hi) (by simpa using hf.continuous.integrable_of_hasCompactSupport hs)
    (fun _ _ => differentiableAt_const _) (fun x _ => hf.differentiable (by norm_num) x)
  simpa using h

/-- The scalar weak identity follows when its difference is the divergence
of one compactly supported C¹ Euclidean field. -/
theorem integral_eq_of_flux (a b : Space → ℝ) (ha : Integrable a) (hb : Integrable b)
    (A : Fin 3 → Space → ℝ) (hc : ∀ j, ContDiff ℝ 1 (A j))
    (hs : ∀ j, HasCompactSupport (A j))
    (hd : ∀ᵐ x, a x - b x = ∑ j, fderiv ℝ (A j) x (EuclideanSpace.single j 1)) :
    (∫ x, a x) = ∫ x, b x := by
  apply sub_eq_zero.mp
  rw [← integral_sub ha hb]
  rw [integral_congr_ae hd]
  rw [integral_finsetSum]
  · exact Finset.sum_eq_zero fun j _ => integral_direction_eq_zero _ _ (hc j) (hs j)
  · intro j _
    exact (((hc j).continuous_fderiv (by norm_num)).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((hs j).fderiv_apply ℝ _)


open InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- Parseval for a potential differential in the standard coordinates. -/
theorem sum_dual_sq (L : Space →L[ℝ] ℝ) :
    ∑ j : Fin 3, (L (EuclideanSpace.single j 1))^2 = ‖L‖^2 := by
  obtain ⟨v,rfl⟩ := (toDual ℝ Space).surjective L
  simpa only [EuclideanSpace.basisFun_apply, LinearIsometryEquiv.norm_map,
    Real.norm_eq_abs,sq_abs,toDual_apply_apply] using
    (EuclideanSpace.basisFun (Fin 3) ℝ).sum_sq_norm_inner_left v


end OMA.MaxwellWeakFlux

/- Differentiating a regular level pushforward using a compactly supported
transport density. All spatial derivatives are ordinary Euclidean ones. -/

namespace OMA.MaxwellTransportOperator

open MeasureTheory Set Filter
open scoped Topology ContDiff

abbrev E := EuclideanSpace ℝ (Fin 3)
noncomputable def e (j : Fin 3) : E := EuclideanSpace.single j 1

noncomputable def transport (X : Fin 3 → E → ℝ) (h : E → ℝ) (x : E) : ℝ :=
  ∑ j, fderiv ℝ (h * X j) x (e j)

theorem transport_smooth (X : Fin 3 → E → ℝ) (h : E → ℝ)
    (hX : ∀ j, ContDiff ℝ ∞ (X j)) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (transport X h) := by
  unfold transport
  apply ContDiff.sum
  intro j _
  exact ((hh.mul (hX j)).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem transport_support (X : Fin 3 → E → ℝ) (h : E → ℝ) :
    tsupport (transport X h) ⊆ tsupport h := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra hn
  apply hx
  apply Finset.sum_eq_zero
  intro j _
  have hout : x ∉ tsupport (h * X j) := fun hm => hn (tsupport_mul_subset_left hm)
  rw [fderiv_of_notMem_tsupport ℝ hout]
  rfl

/-- Integration by parts once, valid for arbitrary C¹ level tests, including
one-sided smooth ramps which are unbounded on the whole real line. -/
theorem level_transport (U h : E → ℝ) (X : Fin 3 → E → ℝ) (ψ : ℝ → ℝ)
    (hU : ContDiff ℝ ∞ U) (hh : ContDiff ℝ ∞ h) (hs : HasCompactSupport h)
    (hX : ∀ j, ContDiff ℝ ∞ (X j)) (hψ : ContDiff ℝ 1 ψ)
    (hunit : ∀ x ∈ tsupport h, ∑ j, fderiv ℝ U x (e j) * X j x = 1) :
    (∫ x, deriv ψ (U x) * h x) = -(∫ x, ψ (U x) * transport X h x) := by
  let f := ψ ∘ U
  have hf : ContDiff ℝ 1 f := hψ.comp (hU.of_le (by simp))
  have hlev (x : E) (j : Fin 3) :
      fderiv ℝ f x (e j) = deriv ψ (U x) * fderiv ℝ U x (e j) := by
    have hz := ((hψ.differentiable one_ne_zero (U x)).hasDerivAt.comp_hasFDerivAt x
      (hU.differentiable (by simp) x).hasFDerivAt).fderiv
    change fderiv ℝ (ψ ∘ U) x (e j) = _
    rw [hz]
    simp
  have hhs : HasCompactSupport (transport X h) :=
    hs.of_isClosed_subset isClosed_closure (transport_support X h)
  have hleft : Integrable (fun x => deriv ψ (U x) * h x) :=
    ((hψ.continuous_deriv (by norm_num)).comp hU.continuous |>.mul hh.continuous).integrable_of_hasCompactSupport
      (hs.mul_left (f := (deriv ψ) ∘ U))
  have hright : Integrable (fun x => f x * transport X h x) :=
    (hf.continuous.mul (transport_smooth X h hX hh).continuous).integrable_of_hasCompactSupport
      (hhs.mul_left (f := f))
  rw [← integral_neg]
  apply MaxwellWeakFlux.integral_eq_of_flux _ _ hleft hright.neg
    (fun j => f * (h * X j))
    (fun j => hf.mul ((hh.mul (hX j)).of_le (by simp)))
    (fun j => ((hs.mul_right (f' := X j)).mul_left (f := f)))
  filter_upwards with x
  have hder (j : Fin 3) : fderiv ℝ (f * (h * X j)) x (e j) =
      (deriv ψ (U x) * h x) * (fderiv ℝ U x (e j) * X j x) +
      f x * fderiv ℝ (h * X j) x (e j) := by
    have hd : DifferentiableAt ℝ (h * X j) x := (hh.mul (hX j)).differentiable (by simp) x
    rw [fderiv_mul (hf.differentiable one_ne_zero x) hd]
    simp only [add_apply, smul_apply,
      smul_eq_mul, Pi.mul_apply, hlev]
    ring
  change deriv ψ (U x) * h x - -(f x * transport X h x) =
    ∑ j, fderiv ℝ (f * (h * X j)) x (e j)
  simp_rw [hder]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  change _ - -(f x * transport X h x) = _ + f x * transport X h x
  by_cases hx : x ∈ tsupport h
  · rw [hunit x hx, mul_one, sub_neg_eq_add]
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- A cutoff equal to one on the density support keeps the normalized
gradient smooth even at critical points outside that support. -/
theorem normalized_coordinates (U χ : E → ℝ)
    (hU : ContDiff ℝ ∞ U) (hχ : ContDiff ℝ ∞ χ)
    (hreg : ∀ x, χ x = 1 → fderiv ℝ U x ≠ 0) :
    ∃ X : Fin 3 → E → ℝ, (∀ j, ContDiff ℝ ∞ (X j)) ∧
      ∀ x, χ x = 1 → ∑ j, fderiv ℝ U x (e j) * X j x = 1 := by
  let D := fun j x => fderiv ℝ U x (e j)
  have hD (j : Fin 3) : ContDiff ℝ ∞ (D j) :=
    (hU.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  let Q := fun x => ∑ j, (D j x)^2
  have hQ : ContDiff ℝ ∞ Q := ContDiff.sum (fun j _ => (hD j).pow 2)
  have hpos (x : E) : 0 < Q x + (1-χ x)^2 := by
    have hq : Q x = ‖fderiv ℝ U x‖^2 := MaxwellWeakFlux.sum_dual_sq _
    rw [hq]
    by_cases h : χ x = 1
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr (hreg x h))) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm h)))
  refine ⟨fun j x => D j x / (Q x + (1-χ x)^2), ?_, ?_⟩
  · intro j
    exact (hD j).div (hQ.add ((contDiff_const.sub hχ).pow 2)) fun x => (hpos x).ne'
  · intro x hx
    change ∑ j, D j x * (D j x / _) = 1
    simp_rw [← mul_div_assoc, ← sq, ← Finset.sum_div]
    change Q x / (Q x + (1-χ x)^2) = 1
    have h := hpos x
    simp [hx, ne_of_gt (show 0 < Q x by simpa [hx] using h)]

end OMA.MaxwellTransportOperator

/- The positive-part primitive of a finite spatial density is an ordinary
antiderivative of its cumulative mass whenever that mass is continuous. -/

open Set MeasureTheory Filter
open scoped Topology Interval

namespace OMA.MaxwellRampIntegral

private theorem ramp_interval (r w a b : ℝ) (hab : a ≤ b) :
    (∫ s in a..b, if r ≤ s then w else 0) = (max (b-r) 0 - max (a-r) 0) * w := by
  rw [intervalIntegral.integral_of_le hab]
  have hstep : (fun s : ℝ => if r ≤ s then w else 0) =ᵐ[volume.restrict (Ioc a b)]
      (Ioi r).indicator (fun _ => w) := by
    filter_upwards [(volume.restrict (Ioc a b)).ae_ne r] with s hs
    simp [Set.indicator_apply, lt_iff_le_and_ne, hs.symm]
  rw [integral_congr_ae hstep, setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi,
    setIntegral_const, measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal', smul_eq_mul]
  congr 1
  rcases le_total r a with h | h
  · simp [max_eq_left h, max_eq_left (sub_nonneg.mpr (h.trans hab)),
      max_eq_left (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr hab)]
  · simp [max_eq_right h, max_eq_right (sub_nonpos.mpr h)]

/-- The level indicator includes its upper endpoint even for atomic
pushforward measures. Integration over the level parameter removes endpoint ambiguity. -/
theorem cumulative_integral {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (U k : X → ℝ) (hU : Measurable U) (hk : Measurable k) (hi : Integrable k μ)
    (a b : ℝ) (hab : a ≤ b) :
    (∫ s in a..b, ∫ x, if U x ≤ s then k x else 0 ∂μ) =
      ∫ x, (max (b-U x) 0 - max (a-U x) 0) * k x ∂μ := by
  let ν := volume.restrict (uIoc a b)
  have : IsFiniteMeasure ν := by
    dsimp [ν]
    rw [uIoc_of_le hab]
    infer_instance
  have hmeas : Measurable (fun z : ℝ × X => if U z.2 ≤ z.1 then k z.2 else 0) :=
    (hk.comp measurable_snd).ite (measurableSet_le (hU.comp measurable_snd) measurable_fst) measurable_const
  have hprod : Integrable (fun z : ℝ × X => if U z.2 ≤ z.1 then k z.2 else 0) (ν.prod μ) := by
    apply (hi.norm.comp_snd (μ := ν)).mono' hmeas.aestronglyMeasurable
    filter_upwards with z
    split_ifs <;> simp
  rw [intervalIntegral_integral_swap hprod]
  exact integral_congr_ae (Eventually.of_forall fun x => ramp_interval (U x) (k x) a b hab)

abbrev E := EuclideanSpace ℝ (Fin 3)

noncomputable def ramp (U k : E → ℝ) (t : ℝ) : ℝ :=
  ∫ x, max (t-U x) 0 * k x

noncomputable def cumulative (U k : E → ℝ) (t : ℝ) : ℝ :=
  ∫ x, if U x ≤ t then k x else 0

theorem continuous_ramp (U k : E → ℝ) (hU : Continuous U) (hk : Continuous k)
    (hs : HasCompactSupport k) : Continuous (ramp U k) := by
  apply continuousOn_univ.mp
  apply continuousOn_integral_of_compact_support (k := tsupport k) hs
  · apply Continuous.continuousOn
    change Continuous (fun z : ℝ × E => max (z.1 - U z.2) 0 * k z.2)
    fun_prop
  · intro t x _ hx
    simp [image_eq_zero_of_notMem_tsupport hx]

theorem hasDerivAt_ramp (U k : E → ℝ) (hU : Continuous U) (hk : Continuous k)
    (hs : HasCompactSupport k) (hc : Continuous (cumulative U k)) (t : ℝ) :
    HasDerivAt (ramp U k) (cumulative U k t) t := by
  let a := t-1
  have hi (s : ℝ) : Integrable (fun x => max (s-U x) 0 * k x) :=
    (((continuous_const.sub hU).max continuous_const).mul hk).integrable_of_hasCompactSupport
      (hs.mul_left (f := fun x => max (s-U x) 0))
  have he : ramp U k =ᶠ[𝓝 t] (fun s => ramp U k a + ∫ z in a..s, cumulative U k z) := by
    filter_upwards [eventually_gt_nhds (show a < t by dsimp [a]; linarith)] with s hs'
    have h := cumulative_integral volume U k hU.measurable hk.measurable
      (hk.integrable_of_hasCompactSupport hs) a s hs'.le
    simp_rw [sub_mul] at h
    rw [integral_sub (hi s) (hi a)] at h
    change (∫ z in a..s, cumulative U k z) = ramp U k s - ramp U k a at h
    linarith
  exact ((hc.integral_hasStrictDerivAt a t).hasDerivAt.const_add (ramp U k a)).congr_of_eventuallyEq he

/-- Iterating a transport identity upgrades the cumulative integrals to
every finite order of smoothness. The predicate specifies the allowed
localized spatial densities. -/
theorem smooth_of_transport (U : E → ℝ) (hU : Continuous U)
    (P : (E → ℝ) → Prop) (L : (E → ℝ) → E → ℝ)
    (hc : ∀ h, P h → Continuous h) (hs : ∀ h, P h → HasCompactSupport h)
    (hclosed : ∀ h, P h → P (L h))
    (ht : ∀ h, P h → cumulative U h = ramp U (L h)) :
    ∀ m : ℕ, ∀ h, P h → ContDiff ℝ m (cumulative U h) := by
  have hcont (h) (hh : P h) : Continuous (cumulative U h) := by
    rw [ht h hh]
    exact continuous_ramp U _ hU (hc _ (hclosed _ hh)) (hs _ (hclosed _ hh))
  intro m
  induction m with
  | zero =>
    intro h hh
    exact contDiff_zero.mpr (hcont h hh)
  | succ m ih =>
    intro h hh
    have hd (t : ℝ) : HasDerivAt (cumulative U h) (cumulative U (L h) t) t := by
      rw [ht h hh]
      exact hasDerivAt_ramp U _ hU (hc _ (hclosed _ hh)) (hs _ (hclosed _ hh))
        (hcont _ (hclosed _ hh)) t
    rw [Nat.cast_add, Nat.cast_one]
    apply contDiff_succ_iff_deriv.mpr
    refine ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩
    rw [show deriv (cumulative U h) = cumulative U (L h) from funext fun t => (hd t).deriv]
    exact ih _ (hclosed h hh)

end OMA.MaxwellRampIntegral

/- Passing a weak integration-by-parts identity to one-sided level sets. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace MaxwellWeakTransport

/-- If smooth scalar tests approximate the one-sided ramp and its endpoint-inclusive
step function, dominated convergence turns their weak identities into a level-set
identity.  No regularity or zero-mass assumption on the level set is needed. -/
theorem level_identity_of_rounded_ramps {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (U h k : X → ℝ) (t : ℝ) (d p : ℕ → ℝ → ℝ)
    (hU : Measurable U) (hh : Measurable h) (hk : Measurable k)
    (hdmeas : ∀ n, Measurable (d n)) (hpmeas : ∀ n, Measurable (p n))
    (hhi : Integrable h μ)
    (hki : Integrable (fun x => (|t - U x| + 1) * |k x|) μ)
    (hdbound : ∀ n u, |d n u| ≤ 1)
    (hpbound : ∀ n u, |p n u| ≤ |t - u| + 1)
    (hdlim : ∀ u, Tendsto (fun n => d n u) atTop (𝓝 (if u ≤ t then 1 else 0)))
    (hplim : ∀ u, Tendsto (fun n => p n u) atTop (𝓝 (max (t-u) 0)))
    (hweak : ∀ n, (∫ x, d n (U x) * h x ∂μ) = ∫ x, p n (U x) * k x ∂μ) :
    (∫ x, if U x ≤ t then h x else 0 ∂μ) =
      ∫ x, max (t - U x) 0 * k x ∂μ := by
  have hleft : Tendsto (fun n => ∫ x, d n (U x) * h x ∂μ) atTop
      (𝓝 (∫ x, if U x ≤ t then h x else 0 ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => |h x|)
    · intro n
      exact (((hdmeas n).comp hU).mul hh).aestronglyMeasurable
    · simpa [Real.norm_eq_abs] using hhi.norm
    · intro n
      filter_upwards [] with x
      rw [Real.norm_eq_abs, abs_mul]
      have := hdbound n (U x)
      nlinarith [abs_nonneg (h x)]
    · filter_upwards [] with x
      have he := (hdlim (U x)).mul (tendsto_const_nhds : Tendsto (fun _ : ℕ => h x) atTop (𝓝 (h x)))
      simpa only [ite_mul, one_mul, zero_mul] using he
  have hright : Tendsto (fun n => ∫ x, p n (U x) * k x ∂μ) atTop
      (𝓝 (∫ x, max (t - U x) 0 * k x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => (|t-U x|+1)*|k x|)
    · intro n
      exact (((hpmeas n).comp hU).mul hk).aestronglyMeasurable
    · exact hki
    · intro n
      filter_upwards [] with x
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hpbound n (U x)) (abs_nonneg _)
    · filter_upwards [] with x
      exact (hplim (U x)).mul tendsto_const_nhds
  have heq : (fun n => ∫ x, d n (U x) * h x ∂μ) =
      (fun n => ∫ x, p n (U x) * k x ∂μ) := funext hweak
  rw [heq] at hleft
  exact tendsto_nhds_unique hleft hright

end MaxwellWeakTransport

namespace MaxwellRamp

def ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
def slope (t : ℝ) (n : ℕ) (u : ℝ) : ℝ := max 0 (min 1 (1 + (t-u) / ε n))
def primitive (t : ℝ) (n : ℕ) (u : ℝ) : ℝ := ∫ s in t..u, slope t n s

lemma epsilon_pos (n : ℕ) : 0 < ε n := by unfold ε; positivity
lemma epsilon_le_one (n : ℕ) : ε n ≤ 1 := by unfold ε; apply (div_le_one₀ (by positivity)).2; have := Nat.cast_nonneg (α := ℝ) n; linarith
lemma slope_continuous (t : ℝ) (n : ℕ) : Continuous (slope t n) := by
  unfold slope
  fun_prop
lemma slope_bounds (t : ℝ) (n : ℕ) (u : ℝ) : 0 ≤ slope t n u ∧ slope t n u ≤ 1 := by
  unfold slope
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
lemma slope_left (t : ℝ) (n : ℕ) (u : ℝ) (hu : u ≤ t) : slope t n u = 1 := by
  unfold slope
  have h : 0 ≤ (t-u) / ε n := div_nonneg (sub_nonneg.mpr hu) (epsilon_pos n).le
  simp [min_eq_left (show (1:ℝ) ≤ 1 + (t-u) / ε n by linarith)]
lemma slope_right (t : ℝ) (n : ℕ) (u : ℝ) (hu : t + ε n ≤ u) : slope t n u = 0 := by
  unfold slope
  have h : (t-u) / ε n ≤ -1 := by
    rw [div_le_iff₀ (epsilon_pos n)]
    linarith
  simp [min_eq_right (show 1 + (t-u)/ε n ≤ (1:ℝ) by linarith),
    max_eq_left (show 1 + (t-u)/ε n ≤ (0:ℝ) by linarith)]
lemma primitive_deriv (t : ℝ) (n : ℕ) (u : ℝ) : HasDerivAt (primitive t n) (slope t n u) u := by
  exact (slope_continuous t n).integral_hasStrictDerivAt t u |>.hasDerivAt
lemma primitive_contDiff (t : ℝ) (n : ℕ) : ContDiff ℝ 1 (primitive t n) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun u => (primitive_deriv t n u).differentiableAt, ?_⟩
  have he : deriv (primitive t n) = slope t n := funext fun u => (primitive_deriv t n u).deriv
  rw [he]
  exact slope_continuous t n
lemma primitive_left (t : ℝ) (n : ℕ) (u : ℝ) (hu : u ≤ t) : primitive t n u = u - t := by
  unfold primitive
  calc
    _ = ∫ _ in t..u, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro v hv
      exact slope_left t n v (by simpa only [uIcc, mem_Icc, max_eq_left hu] using hv.2)
    _ = u-t := by simp
lemma primitive_bound (t : ℝ) (n : ℕ) (u : ℝ) :
    |primitive t n u| ≤ |u-t| := by
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := t) (b := u) (C := 1) (f := slope t n)
    (fun v _ => by rw [Real.norm_eq_abs, abs_of_nonneg (slope_bounds t n v).1]; exact (slope_bounds t n v).2)
  simpa [primitive, Real.norm_eq_abs] using hh

lemma primitive_right_bound (t : ℝ) (n : ℕ) (u : ℝ) (hu : t ≤ u) :
    |primitive t n u| ≤ ε n := by
  by_cases h : u ≤ t + ε n
  · have hp := primitive_bound t n u
    rw [abs_of_nonneg (sub_nonneg.mpr hu)] at hp
    linarith
  · have ht : t + ε n ≤ u := le_of_not_ge h
    have hzero : (∫ s in (t + ε n)..u, slope t n s) = 0 := by
      calc
        _ = ∫ _ in (t + ε n)..u, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro v hv
          apply slope_right
          have hv' : v ∈ Set.Icc (t + ε n) u := by
            simpa only [uIcc_of_le ht] using hv
          exact hv'.1
        _ = 0 := by simp
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      ((slope_continuous t n).intervalIntegrable (μ := volume) t (t + ε n))
      ((slope_continuous t n).intervalIntegrable (μ := volume) (t + ε n) u)
    have heq : primitive t n u = primitive t n (t + ε n) := by
      unfold primitive
      linarith
    rw [heq]
    have hp := primitive_bound t n (t+ε n)
    simpa [abs_of_pos (epsilon_pos n)] using hp

lemma epsilon_tendsto : Tendsto ε atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)
  simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

lemma slope_tendsto (t u : ℝ) :
    Tendsto (fun n => slope t n u) atTop (𝓝 (if u ≤ t then 1 else 0)) := by
  by_cases hu : u ≤ t
  · simp only [hu, if_true]
    exact tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n => (slope_left t n u hu).symm)
  · have hpos : 0 < u - t := sub_pos.mpr (lt_of_not_ge hu)
    have hev : ∀ᶠ n in atTop, ε n < u-t := (tendsto_order.1 epsilon_tendsto).2 _ hpos
    simp only [hu, if_false]
    apply tendsto_const_nhds.congr'
    filter_upwards [hev] with n hn
    exact (slope_right t n u (by linarith)).symm

lemma primitive_tendsto (t u : ℝ) :
    Tendsto (fun n => -primitive t n u) atTop (𝓝 (max (t-u) 0)) := by
  by_cases hu : u ≤ t
  · have heq : (fun n => -primitive t n u) = fun _ : ℕ => t-u := by
      funext n
      rw [primitive_left t n u hu]
      ring
    rw [heq, max_eq_left (sub_nonneg.mpr hu)]
    exact tendsto_const_nhds
  · have htu : t ≤ u := le_of_not_ge hu
    have ht : Tendsto (fun n => -primitive t n u) atTop (𝓝 0) := by
      apply squeeze_zero_norm (fun n => ?_) epsilon_tendsto
      simpa [Real.norm_eq_abs] using primitive_right_bound t n u htu
    simpa [max_eq_right (sub_nonpos.mpr htu)] using ht

end MaxwellRamp

namespace MaxwellWeakTransport

/-- A C¹ chain-rule identity implies the endpoint-inclusive level transport
identity, without assuming that the level set has measure zero. -/
theorem level_identity {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (U h k : X → ℝ) (t : ℝ)
    (hU : Measurable U) (hh : Measurable h) (hk : Measurable k)
    (hhi : Integrable h μ)
    (hki : Integrable (fun x => (|t - U x| + 1) * |k x|) μ)
    (hweak : ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ →
      (∫ x, deriv ψ (U x) * h x ∂μ) = -∫ x, ψ (U x) * k x ∂μ) :
    (∫ x, if U x ≤ t then h x else 0 ∂μ) =
      ∫ x, max (t - U x) 0 * k x ∂μ := by
  apply level_identity_of_rounded_ramps μ U h k t
    (fun n => MaxwellRamp.slope t n) (fun n u => -MaxwellRamp.primitive t n u)
    hU hh hk
  · intro n
    exact (MaxwellRamp.slope_continuous t n).measurable
  · intro n
    exact (MaxwellRamp.primitive_contDiff t n).continuous.neg.measurable
  · exact hhi
  · exact hki
  · intro n u
    rw [abs_of_nonneg (MaxwellRamp.slope_bounds t n u).1]
    exact (MaxwellRamp.slope_bounds t n u).2
  · intro n u
    simpa [abs_sub_comm] using (MaxwellRamp.primitive_bound t n u).trans (le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num))
  · exact MaxwellRamp.slope_tendsto t
  · exact MaxwellRamp.primitive_tendsto t
  · intro n
    have h := hweak (MaxwellRamp.primitive t n) (MaxwellRamp.primitive_contDiff t n)
    have hd : deriv (MaxwellRamp.primitive t n) = MaxwellRamp.slope t n :=
      funext fun u => (MaxwellRamp.primitive_deriv t n u).deriv
    rw [hd] at h
    simpa [integral_neg] using h

end MaxwellWeakTransport

namespace OMA.MaxwellWeakPushforward
open Arxiv.«2607.27197» MeasureTheory
open OMA.MaxwellCompactSlab
noncomputable def primitive {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (t : ℝ) : ℝ :=
  ∫ x : E, let u := potential q a x
    let w := ‖fderiv ℝ (potential q a) x‖ ^ 3
    if 0 < u ∧ u ≤ t then w else if t < u ∧ u ≤ 0 then -w else 0
end OMA.MaxwellWeakPushforward

/- Localizing a regular nonzero Coulomb level by smooth spatial cutoffs. -/

namespace OMA.MaxwellRegularLocalization

open Arxiv.«2607.27197» Filter Set InnerProductSpace MeasureTheory
open OMA.MaxwellCompactSlab
open scoped Topology BigOperators ContDiff Gradient

/-- Regular nonzero levels form an open set, without a finiteness
assumption on the full set of equilibria. -/
theorem exists_regular_ball {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    (ha : Function.Injective a) (hq : ∀ j, q j ≠ 0)
    {t : ℝ} (ht : t ≠ 0) (hreg : t ∉ potential q a '' equilibria q a) :
    ∃ δ > (0 : ℝ), (0 : ℝ) ∉ Metric.closedBall t δ ∧
      ∀ x : E, x ∉ range a → potential q a x ∈ Metric.closedBall t δ →
        fderiv ℝ (potential q a) x ≠ 0 := by
  let U := potential q a
  let R := |t| / 2
  have hR : 0 < R := half_pos (abs_pos.mpr ht)
  have h0 : (0 : ℝ) ∉ Metric.closedBall t R := by
    intro h
    have hh : |t| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq, abs_neg] using h
    exact (not_le_of_gt (half_lt_self (abs_pos.mpr ht))) hh
  let S := {x : E | x ∉ range a ∧ U x ∈ Metric.closedBall t R}
  have hS : IsCompact S := isCompact_slab q a ha hq (isCompact_closedBall _ _) h0
  let C := S ∩ (fderiv ℝ U) ⁻¹' ({0} : Set (E →L[ℝ] ℝ))
  have hderiv : ContinuousOn (fderiv ℝ U) S := by
    intro x hx
    exact ((potential_contDiffAt_offsite q a hx.1 1).fderiv_right (m := 0)
      (by norm_num)).continuousAt.continuousWithinAt
  have hC : IsCompact C :=
    hS.of_isClosed_subset (hderiv.preimage_isClosed_of_isClosed hS.isClosed isClosed_singleton)
      inter_subset_left
  have hCu : IsCompact (U '' C) := hC.image_of_continuousOn fun x hx =>
    (potential_contDiffAt_offsite q a hx.1.1 0).continuousAt.continuousWithinAt
  have htC : t ∉ U '' C := by
    rintro ⟨x, hx, hxt⟩
    have hd : fderiv ℝ U x = 0 := hx.2
    have hgrad : ∇ U x = 0 := by
      apply (toDual ℝ E).injective
      rw [toDual_gradient, hd, map_zero]
    exact hreg ⟨x, ⟨hx.1.1, hgrad⟩, hxt⟩
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hCu.isClosed.isOpen_compl.mem_nhds htC)
  let δ := min R (r / 2)
  have hδ : 0 < δ := lt_min hR (half_pos hr)
  have hsmall : Metric.closedBall t δ ⊆ Metric.closedBall t R :=
    Metric.closedBall_subset_closedBall (min_le_left _ _)
  refine ⟨δ, hδ, fun h => h0 (hsmall h), ?_⟩
  intro x hx hU hd
  have hUr : U x ∈ Metric.ball t r :=
    (Metric.mem_closedBall.mp hU).trans_lt
      ((min_le_right _ _).trans_lt (half_lt_self hr))
  exact hsub hUr ⟨x, ⟨⟨hx, hsmall hU⟩, hd⟩, rfl⟩


private theorem testMul_smooth {S : Set E} (hS : IsCompact S)
    {f h : E → ℝ} (hf : ContDiff ℝ ∞ f) (ht : tsupport f ⊆ S)
    (hh : ∀ x ∈ S, ContDiffAt ℝ ∞ h x) :
    ContDiff ℝ ∞ (f * h) ∧ HasCompactSupport (f * h) ∧ tsupport (f * h) ⊆ S := by
  have hloc : tsupport (f * h) ⊆ S := tsupport_mul_subset_left.trans ht
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, hS.of_isClosed_subset (isClosed_tsupport _) hloc, hloc⟩
  intro x
  by_cases hx : x ∈ S
  · exact hf.contDiffAt.mul (hh x hx)
  · have he : f * h =ᶠ[𝓝 x] (0 : E → ℝ) := by
      filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact (notMem_tsupport_iff_eventuallyEq.mp (fun hs => hy (hloc hs))).self_of_nhds
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq he

private theorem step_difference (r s t w : ℝ) :
    (if 0 < r ∧ r ≤ s then w else if s < r ∧ r ≤ 0 then -w else 0) -
      (if 0 < r ∧ r ≤ t then w else if t < r ∧ r ≤ 0 then -w else 0) =
    (if r ≤ s then w else 0) - (if r ≤ t then w else 0) := by
  by_cases hr : 0 < r
  · simp [hr, not_le.mpr hr]
  · have hr' := le_of_not_gt hr
    simp only [hr, false_and, if_false, hr', and_true]
    split_ifs <;> linarith

private theorem primitive_integrand_integrable {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    (ha : Function.Injective a) (hq : ∀ j, q j ≠ 0) (s : ℝ) :
    Integrable (fun x : E =>
      let U := potential q a x
      let w := ‖fderiv ℝ (potential q a) x‖^3
      if 0 < U ∧ U ≤ s then w else if s < U ∧ U ≤ 0 then -w else 0) := by
  classical
  let U := potential q a
  let w := fun x => ‖fderiv ℝ U x‖^3
  let K := Icc (-|s|) |s|
  have hUm : Measurable U := by
    change Measurable (fun x : E => ∑ j, q j / dist x (a j))
    fun_prop
  have hwm : Measurable w := ((measurable_fderiv ℝ U).norm).pow_const 3
  have hw : Integrable ((U ⁻¹' K).indicator w) :=
    (OMA.MaxwellWindowIntegrable.integrableOn_level_window q a ha hq isCompact_Icc).integrable_indicator
      (hUm measurableSet_Icc)
  apply hw.mono'
  · have hpos : MeasurableSet {x : E | 0 < U x ∧ U x ≤ s} := hUm measurableSet_Ioc
    have hneg : MeasurableSet {x : E | s < U x ∧ U x ≤ 0} := hUm measurableSet_Ioc
    exact (Measurable.ite hpos hwm (Measurable.ite hneg hwm.neg measurable_const)).aestronglyMeasurable
  · filter_upwards [] with x
    change ‖(if 0 < U x ∧ U x ≤ s then w x else if s < U x ∧ U x ≤ 0 then -w x else 0)‖ ≤ _
    have hn : 0 ≤ w x := by dsimp [w]; positivity
    by_cases hpos : 0 < U x ∧ U x ≤ s
    · have hmem : x ∈ U ⁻¹' K :=
        ⟨(neg_nonpos.mpr (abs_nonneg s)).trans hpos.1.le, hpos.2.trans (le_abs_self s)⟩
      rw [if_pos hpos, Set.indicator_of_mem hmem, Real.norm_of_nonneg hn]
    · by_cases hneg : s < U x ∧ U x ≤ 0
      · have hmem : x ∈ U ⁻¹' K :=
          ⟨(neg_abs_le s).trans hneg.1.le, hneg.2.trans (abs_nonneg s)⟩
        rw [if_neg hpos, if_pos hneg, Set.indicator_of_mem hmem, norm_neg, Real.norm_of_nonneg hn]
      · rw [if_neg hpos, if_neg hneg, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => by dsimp [w]; positivity) x

/-- A regular level can be represented by a compact smooth density and a
globally smooth level map, without altering nearby primitive increments. -/
theorem localized_regular_level {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    (ha : Function.Injective a) (hq : ∀ j, q j ≠ 0)
    {t : ℝ} (ht : t ≠ 0) (hreg : t ∉ potential q a '' equilibria q a) :
    ∃ U' χ h : E → ℝ,
      ContDiff ℝ ∞ U' ∧ ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧
      (∀ x ∈ tsupport h, χ x = 1 ∧ U' =ᶠ[𝓝 x] potential q a) ∧
      (∀ x, χ x = 1 → fderiv ℝ U' x ≠ 0) ∧
      ∀ᶠ s in 𝓝 t, OMA.MaxwellWeakPushforward.primitive q a s -
        OMA.MaxwellWeakPushforward.primitive q a t =
          (∫ x, if U' x ≤ s then h x else 0) - ∫ x, if U' x ≤ t then h x else 0 := by
  classical
  obtain ⟨δ, hδ, hδ₀, hregular⟩ := exists_regular_ball q a ha hq ht hreg
  let U := potential q a
  let K := Metric.closedBall t δ
  let S := {x : E | x ∉ range a ∧ U x ∈ K}
  let w := fun x => ‖fderiv ℝ U x‖^3
  let φ₀ : ContDiffBump t := ⟨δ/8, δ/4, by positivity, by linarith⟩
  let φ₁ : ContDiffBump t := ⟨δ/3, δ/2, by positivity, by linarith⟩
  let φ₂ : ContDiffBump t := ⟨2*δ/3, δ, by positivity, by linarith⟩
  let U' := scalarTest q a (fun s => φ₂ s * s)
  let χ := scalarTest q a φ₁
  let h := scalarTest q a φ₀ * w
  have hS : IsCompact S := isCompact_slab q a ha hq (isCompact_closedBall t δ) hδ₀
  have hsmall₀ : Function.support (φ₀ : ℝ → ℝ) ⊆ K := by
    rw [φ₀.support_eq]
    exact fun s hs => (Metric.mem_ball.mp hs).le.trans (by dsimp [φ₀]; linarith)
  have hsmall₁ : Function.support (φ₁ : ℝ → ℝ) ⊆ K := by
    rw [φ₁.support_eq]
    exact fun s hs => (Metric.mem_ball.mp hs).le.trans (by dsimp [φ₁]; linarith)
  have hsmall₂ : Function.support (fun s => φ₂ s * s) ⊆ K := by
    apply (Function.support_mul_subset_left _ _).trans
    rw [φ₂.support_eq]
    exact fun s hs => (Metric.mem_ball.mp hs).le
  have hU' : ContDiff ℝ ∞ U' :=
    scalarTest_contDiff q a ha hq (isCompact_closedBall t δ) hδ₀ hsmall₂ (φ₂.contDiff.mul contDiff_id)
  have hχ : ContDiff ℝ ∞ χ :=
    scalarTest_contDiff q a ha hq (isCompact_closedBall t δ) hδ₀ hsmall₁ φ₁.contDiff
  have hφ₀ : ContDiff ℝ ∞ (scalarTest q a φ₀) :=
    scalarTest_contDiff q a ha hq (isCompact_closedBall t δ) hδ₀ hsmall₀ φ₀.contDiff
  have hts₀ : tsupport (scalarTest q a φ₀) ⊆
      {x : E | x ∉ range a ∧ U x ∈ Metric.closedBall t (δ/4)} := by
    apply scalarTest_tsupport_subset q a ha hq (isCompact_closedBall t (δ/4))
    · exact fun hz => hδ₀ (Metric.closedBall_subset_closedBall (by linarith) hz)
    · rw [φ₀.support_eq]
      exact Metric.ball_subset_closedBall
  have hloc := testMul_smooth (S := S) hS hφ₀
    (fun x hx => ⟨(hts₀ hx).1, Metric.closedBall_subset_closedBall (by linarith) (hts₀ hx).2⟩)
    (fun x hx => (norm_fderiv_contDiffAt_regular q a hx.1 (hregular x hx.1 hx.2) ∞).pow 3)
  have haway (x : E) (hx : x ∉ range a) :
      ∀ᶠ y in 𝓝 x, y ∉ range a := (finite_range a).isClosed.isOpen_compl.mem_nhds hx
  have hagree (x : E) (hx : x ∉ range a) (hlevel : U x ∈ Metric.ball t (2*δ/3)) :
      U' =ᶠ[𝓝 x] U := by
    have hU : ContinuousAt U x := (potential_contDiffAt_offsite q a hx 0).continuousAt
    filter_upwards [haway x hx, hU.tendsto (Metric.isOpen_ball.mem_nhds hlevel)] with y hy hlev
    change (if y ∈ range a then 0 else φ₂ (U y) * U y) = U y
    rw [if_neg hy, φ₂.one_of_mem_closedBall (Metric.ball_subset_closedBall hlev), one_mul]
  have hχagree (x : E) (hx : x ∉ range a) (hlevel : U x ∈ Metric.closedBall t (δ/4)) :
      χ x = 1 := by
    change (if x ∈ range a then 0 else φ₁ (U x)) = 1
    rw [if_neg hx]
    exact φ₁.one_of_mem_closedBall (Metric.closedBall_subset_closedBall (by dsimp [φ₁]; linarith) hlevel)
  have hχreg (x : E) (hx : χ x = 1) : fderiv ℝ U' x ≠ 0 := by
    have hoff : x ∉ range a := by
      intro hs
      simp [χ, scalarTest, hs] at hx
    have hlev : U x ∈ Metric.ball t (δ/2) := by
      rw [← φ₁.support_eq]
      change φ₁ (U x) ≠ 0
      have hval : φ₁ (U x) = 1 := by simpa [χ, scalarTest, hoff] using hx
      simp [hval]
    rw [(hagree x hoff (Metric.ball_subset_ball (by linarith) hlev)).fderiv_eq]
    exact hregular x hoff ((Metric.mem_ball.mp hlev).le.trans (by linarith))
  refine ⟨U', χ, h, hU', hχ, hloc.1, hloc.2.1, ?_, hχreg, ?_⟩
  · intro x hx
    obtain ⟨hoff, hlev⟩ := hts₀ (tsupport_mul_subset_left hx)
    exact ⟨hχagree x hoff hlev, hagree x hoff
      ((Metric.mem_closedBall.mp hlev).trans_lt (by linarith))⟩
  · filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity : 0 < δ/8))]
      with s hs
    have hHi (r : ℝ) : Integrable (fun x => if U' x ≤ r then h x else 0) := by
      have hi := (hloc.1.continuous.integrable_of_hasCompactSupport (μ := (volume : Measure E)) hloc.2.1).indicator
        (hU'.continuous.measurable (measurableSet_Iic (a := r)))
      apply hi.congr
      filter_upwards [] with x
      by_cases hx : U' x ≤ r
      · rw [Set.indicator_of_mem (show x ∈ U' ⁻¹' Iic r from hx), if_pos hx]
      · rw [Set.indicator_of_notMem (show x ∉ U' ⁻¹' Iic r from hx), if_neg hx]
    change _ - _ = _
    unfold OMA.MaxwellWeakPushforward.primitive
    rw [← integral_sub (primitive_integrand_integrable q a ha hq s)
      (primitive_integrand_integrable q a ha hq t), ← integral_sub (hHi s) (hHi t)]
    apply integral_congr_ae
    have hoff : ∀ᵐ x : E, x ∉ range a := by
      rw [ae_iff, show {x : E | ¬ x ∉ range a} = range a from Set.ext fun _ => not_not]
      exact (finite_range a).measure_zero (volume : Measure E)
    filter_upwards [hoff] with x hx
    rw [step_difference]
    change ((if U x ≤ s then w x else 0) - (if U x ≤ t then w x else 0)) =
      (if U' x ≤ s then h x else 0) - (if U' x ≤ t then h x else 0)
    have hweight : h x = φ₀ (U x) * w x := by
      change (if x ∈ range a then 0 else φ₀ (U x)) * w x = _
      rw [if_neg hx]
    by_cases hlev : U x ∈ Metric.closedBall t (δ/8)
    · have hu : U' x = U x := (hagree x hx ((Metric.mem_closedBall.mp hlev).trans_lt
          (by linarith))).self_of_nhds
      have hw : h x = w x := by rw [hweight, φ₀.one_of_mem_closedBall hlev, one_mul]
      rw [hu, hw]
    · have hcomp : (U x ≤ s ↔ U x ≤ t) := by
        have hst : |s - t| < δ/8 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
        have hxt : δ/8 < |U x - t| := by
          apply lt_of_not_ge
          intro hc
          exact hlev (by simpa [Metric.mem_closedBall, Real.dist_eq] using hc)
        rcases abs_lt.mp hst with ⟨hl, hh⟩
        rcases lt_abs.mp hxt with h | h <;> constructor <;> intro h' <;> linarith
      have hdiff (z : ℝ) : (if U x ≤ s then z else 0) - (if U x ≤ t then z else 0) = 0 := by
        by_cases hle : U x ≤ t
        · rw [if_pos (hcomp.mpr hle), if_pos hle, sub_self]
        · rw [if_neg (fun hx => hle (hcomp.mp hx)), if_neg hle, sub_self]
      rw [hdiff (w x)]
      by_cases hb : φ₀ (U x) = 0
      · rw [hweight, hb, zero_mul]
        simp
      · have hball : U x ∈ Metric.ball t (δ/4) := by
          rw [← φ₀.support_eq]
          exact hb
        have hu : U' x = U x := (hagree x hx (Metric.ball_subset_ball (by linarith) hball)).self_of_nhds
        rw [hu, hdiff (h x)]

end OMA.MaxwellRegularLocalization

/- Transport on regular compact slabs yields a smooth local level density. -/

namespace OMA.MaxwellRegularDensity

open MeasureTheory Set Filter
open scoped Topology ContDiff
open OMA.MaxwellRampIntegral OMA.MaxwellTransportOperator

abbrev Space := EuclideanSpace ℝ (Fin 3)

theorem smooth_cumulative (U χ h : Space → ℝ)
    (hU : ContDiff ℝ ∞ U) (hχ : ContDiff ℝ ∞ χ) (hh : ContDiff ℝ ∞ h)
    (hs : HasCompactSupport h) (hone : ∀ x ∈ tsupport h, χ x = 1)
    (hreg : ∀ x, χ x = 1 → fderiv ℝ U x ≠ 0) (m : ℕ) :
    ContDiff ℝ m (cumulative U h) := by
  obtain ⟨X,hX,hunit⟩ := normalized_coordinates U χ hU hχ hreg
  let P (f : Space → ℝ) := ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    ∀ x ∈ tsupport f, χ x = 1
  have hclosed (f : Space → ℝ) (hf : P f) : P (transport X f) := by
    exact ⟨transport_smooth X f hX hf.1, hf.2.1.of_isClosed_subset isClosed_closure
      (transport_support X f), fun x hx => hf.2.2 x (transport_support X f hx)⟩
  apply smooth_of_transport U hU.continuous P (transport X)
    (fun _ hf => hf.1.continuous) (fun _ hf => hf.2.1) hclosed _ m h ⟨hh,hs,hone⟩
  intro f hf
  funext t
  let k := transport X f
  have hk := hclosed f hf
  have hcompact : HasCompactSupport (fun x => |k x|) := hk.2.1.abs
  have hki : Integrable (fun x => (|t - U x| + 1) * |k x|) :=
    (((continuous_const.sub hU.continuous).abs.add continuous_const).mul
      hk.1.continuous.abs).integrable_of_hasCompactSupport
      (hcompact.mul_left (f := fun x => |t-U x|+1))
  exact MaxwellWeakTransport.level_identity volume U f k t hU.continuous.measurable
    hf.1.continuous.measurable hk.1.continuous.measurable
    (hf.1.continuous.integrable_of_hasCompactSupport hf.2.1) hki
    fun ψ hψ => level_transport U f X ψ hU hf.1 hf.2.1 hX hψ fun x hx =>
      hunit x (hf.2.2 x hx)

theorem density_of_localized_increments (I : ℝ → ℝ) (t : ℝ) (U χ h : Space → ℝ)
    (hU : ContDiff ℝ ∞ U) (hχ : ContDiff ℝ ∞ χ) (hh : ContDiff ℝ ∞ h)
    (hs : HasCompactSupport h) (hone : ∀ x ∈ tsupport h, χ x = 1)
    (hreg : ∀ x, χ x = 1 → fderiv ℝ U x ≠ 0)
    (hincr : ∀ᶠ s in 𝓝 t, I s - I t = cumulative U h s - cumulative U h t) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ ∀ᶠ s in 𝓝 t, I s = I t + ∫ z in t..s, f z := by
  have hc : ContDiff ℝ 3 (cumulative U h) := smooth_cumulative U χ h hU hχ hh hs hone hreg 3
  have hsucc : ContDiff ℝ ((2 : ℕ∞ω) + 1) (cumulative U h) := by
    convert hc using 1 <;> norm_num
  have hd : ContDiff ℝ 2 (deriv (cumulative U h)) := hsucc.deriv'
  refine ⟨_, hd, ?_⟩
  filter_upwards [hincr] with s hs'
  rw [intervalIntegral.integral_deriv_eq_sub
    (fun x _ => hc.differentiable (by norm_num) x) (hd.continuous.intervalIntegrable t s)]
  linarith

end OMA.MaxwellRegularDensity

theorem OMA.solution : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1_H1_R1.H2 := by
  intro n hn q a ha hq htotal
  dsimp only
  intro t ht hreg
  obtain ⟨U, χ, h, hU, hχ, hh, hs, hone, hreg', hincr⟩ :=
    OMA.MaxwellRegularLocalization.localized_regular_level q a ha hq ht hreg
  have hresult := OMA.MaxwellRegularDensity.density_of_localized_increments
    (OMA.MaxwellWeakPushforward.primitive q a) t U χ h hU hχ hh hs
    (fun x hx => (hone x hx).1) hreg' hincr
  simpa [OMA.MaxwellWeakPushforward.primitive] using hresult
