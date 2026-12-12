import OMAStatements.S_mo_402305
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A transport solution with spatial energy but without a square-integrable time derivative.
Credit: @JoakimMunkhammar
-/

open MeasureTheory Set intervalIntegral Filter
open scoped Topology
namespace TransportCounterexample
noncomputable section

def gap (t : ℝ) := (1-t)^(2/3:ℝ)
def velocity (t : ℝ) := (2/3:ℝ)*(1-t)^(-1/3:ℝ)
def profile (t x : ℝ) := Real.log (x + gap t)
def slopeX (t x : ℝ) := (x + gap t)⁻¹
def speed (t x : ℝ) := -velocity t * slopeX t x

theorem gap_pos {t : ℝ} (ht : t < 1) : 0 < gap t :=
  Real.rpow_pos_of_pos (by linarith) _
theorem gap_le {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) : gap t ≤ 1 :=
  Real.rpow_le_one (by linarith [ht.2]) (by linarith [ht.1]) (by norm_num)

theorem derivs {t x : ℝ} (ht : t < 1) (hx : 0 ≤ x) :
    HasDerivAt (profile t) (slopeX t x) x ∧ HasDerivAt (fun s => profile s x) (speed t x) t := by
  have hz : 0 < x + gap t := add_pos_of_nonneg_of_pos hx (gap_pos ht)
  have hd : HasDerivAt gap (-velocity t) t := by
    have H := ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).rpow_const (p := (2/3:ℝ))
      (Or.inl (by linarith : 1 - t ≠ 0))
    convert! H using 1
    norm_num [gap,velocity]
  constructor
  · convert! ((hasDerivAt_id x).add_const (gap t)).log hz.ne' using 1
    simp [slopeX,one_div]
  · exact (hd.const_add x).log hz.ne'

theorem square_slope {t : ℝ} (ht : t < 1) :
    (∫ x in (0:ℝ)..1, (slopeX t x)^2) = (gap t)⁻¹ - (1+gap t)⁻¹ := by
  have hp := gap_pos ht
  have h (x : ℝ) (hx : x ∈ uIcc (0:ℝ) 1) : 0 < x+gap t := by
    rw [uIcc_of_le zero_le_one] at hx
    linarith [hx.1]
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x : ℝ => -(x+gap t)⁻¹)
    (f':=fun x => (slopeX t x)^2) (fun x hx => by
      convert! (((hasDerivAt_id x).add_const (gap t)).inv (h x hx).ne').neg using 1
      simp [slopeX,inv_pow,neg_div,one_div])
    (ContinuousOn.intervalIntegrable (by unfold slopeX; fun_prop (disch := exact fun x hx => (h x hx).ne')))
  simpa [sub_eq_add_neg,add_comm] using H

theorem square_time {t : ℝ} (ht : t < 1) :
    (∫ x in (0:ℝ)..1, (speed t x)^2) = (velocity t)^2 * ((gap t)⁻¹ - (1+gap t)⁻¹) := by
  simp only [speed,mul_pow,neg_sq,intervalIntegral.integral_const_mul,square_slope ht]

theorem time_weight {t : ℝ} (ht : t < 1) :
    (velocity t)^2 * (gap t)⁻¹ = (4/9:ℝ)*(1-t)^(-4/3:ℝ) := by
  have h : 0 < 1-t := by linarith
  simp only [velocity,mul_pow,gap,← Real.rpow_mul_natCast h.le,← Real.rpow_neg h.le]
  rw [mul_assoc, ← Real.rpow_add h]
  norm_num

theorem velocity_sq {t : ℝ} (ht : t < 1) : (velocity t)^2 = (4/9:ℝ)*(1-t)^(-2/3:ℝ) := by
  have h : 0 < 1-t := by linarith
  simp only [velocity,mul_pow,← Real.rpow_mul_natCast h.le]
  norm_num

theorem rev_integrable {a : ℝ} (ha : -1 < a) :
    IntervalIntegrable (fun t : ℝ => (1-t)^a) volume 0 1 := by
  simpa using ((intervalIntegrable_rpow' (a:=0) (b:=1) (r:=a) ha).comp_sub_left 1).symm

theorem inv_gap_int : IntervalIntegrable (fun t => (gap t)⁻¹) volume 0 1 := by
  apply (rev_integrable (a:=(-2/3:ℝ)) (by norm_num)).congr_uIoo
  intro t ht
  rw [uIoo_of_lt zero_lt_one] at ht
  simp only [gap,show (-2/3:ℝ) = -(2/3:ℝ) by ring,Real.rpow_neg (by linarith [ht.2] : 0 ≤ 1-t)]

theorem velocity_int : IntervalIntegrable (fun t => (velocity t)^2) volume 0 1 := by
  apply ((rev_integrable (a:=(-2/3:ℝ)) (by norm_num)).const_mul (4/9:ℝ)).congr_uIoo
  intro t ht
  rw [uIoo_of_lt zero_lt_one] at ht
  exact (velocity_sq ht.2).symm

private theorem scalar_conts (t : ℝ) (ht : t < 1) :
    ContinuousOn (profile t) (uIcc 0 1) ∧ ContinuousOn (slopeX t) (uIcc 0 1) := by
  have h (x : ℝ) (hx : x ∈ uIcc (0:ℝ) 1) : x+gap t ≠ 0 := by
    rw [uIcc_of_le zero_le_one] at hx
    exact (add_pos_of_nonneg_of_pos hx.1 (gap_pos ht)).ne'
  constructor
  · unfold profile
    fun_prop (disch := exact h)
  · unfold slopeX
    fun_prop (disch := exact h)

theorem log_upper {z : ℝ} (hz : 0 < z) (hz2 : z ≤ 2) : (Real.log z)^2 ≤ 2 + 2*(z⁻¹)^2 := by
  have ha := Real.log_le_sub_one_of_pos hz
  have hb := Real.one_sub_inv_le_log_of_pos hz
  have hn := inv_nonneg.mpr hz.le
  have hc : |Real.log z| ≤ 1 + z⁻¹ := by rw [abs_le]; constructor <;> linarith
  nlinarith [sq_abs (Real.log z),sq_nonneg (1-z⁻¹),mul_self_le_mul_self (abs_nonneg _) hc]

theorem profile_bound {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    (∫ x in (0:ℝ)..1, (profile t x)^2) ≤ 2+2*(gap t)⁻¹ := by
  obtain ⟨hl,hs⟩ := scalar_conts t ht.2
  have H := intervalIntegral.integral_mono_on (a:=(0:ℝ)) (b:=1) (μ:=volume) zero_le_one
    ((hl.pow 2).intervalIntegrable) ((continuousOn_const.add (continuousOn_const.mul (hs.pow 2))).intervalIntegrable)
    (g:=fun x => 2+2*(slopeX t x)^2) (fun x hx => by
      apply log_upper (add_pos_of_nonneg_of_pos hx.1 (gap_pos ht.2))
      linarith [hx.2,gap_le ht])
  have hk : IntervalIntegrable (fun x => (2:ℝ)*(slopeX t x)^2) volume 0 1 := (hs.pow 2).intervalIntegrable.const_mul _
  rw [intervalIntegral.integral_add (f:=fun _ : ℝ => (2:ℝ)) intervalIntegrable_const hk,
    intervalIntegral.integral_const_mul, square_slope ht.2] at H
  simp only [intervalIntegral.integral_const,sub_zero,one_smul] at H
  have hp := gap_pos ht.2
  change (∫ x in (0:ℝ)..1, (profile t x)^2) ≤ 2+2*((gap t)⁻¹-(1+gap t)⁻¹) at H
  linarith [show 0 ≤ (1+gap t)⁻¹ by positivity]

end
end TransportCounterexample

open MeasureTheory Set intervalIntegral Filter
open scoped Topology
namespace TransportCounterexample
open OMA.S_mo_402305
noncomputable section

private theorem energy_of_bound {g : ℝ → ℝ → ℝ} {M : ℝ → ℝ}
    (hm : Measurable (Function.uncurry g)) (hM : IntervalIntegrable M volume 0 1)
    (h : ∀ t ∈ Ioo (0:ℝ) 1, (∫ x in (0:ℝ)..1, (g t x)^2) ≤ M t) : finiteEnergy g := by
  unfold finiteEnergy
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hM ⊢
  apply hM.mono'
  · simp only [intervalIntegral.integral_of_le zero_le_one]
    exact (hm.pow_const 2).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (0:ℝ) 1) measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (intervalIntegral.integral_nonneg zero_le_one (fun x _ => sq_nonneg _))]
    exact h t ht

theorem profile_energy : finiteEnergy profile := by
  apply energy_of_bound (M := fun t => 2+2*(gap t)⁻¹)
  · unfold Function.uncurry profile gap; fun_prop
  · exact intervalIntegrable_const.add (inv_gap_int.const_mul 2)
  · intro t ht
    exact profile_bound ⟨ht.1.le,ht.2⟩

theorem slope_energy : finiteEnergy slopeX := by
  apply energy_of_bound (M := fun t => (gap t)⁻¹)
  · unfold Function.uncurry slopeX gap; fun_prop
  · exact inv_gap_int
  · intro t ht
    rw [square_slope ht.2]
    have hp := gap_pos ht.2
    exact sub_le_self _ (by positivity)

theorem no_speed_energy : ¬ finiteEnergy speed := by
  intro h
  have hdom := h.const_mul (9/2:ℝ)
  have bad : IntervalIntegrable (fun t : ℝ => (1-t)^(-4/3:ℝ)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hdom ⊢
    apply hdom.mono' (by exact (by fun_prop : Measurable (fun t : ℝ => (1-t)^(-4/3:ℝ))).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (0:ℝ) 1) measurableSet_Ioo] with t ht
    have hs := gap_pos ht.2
    have hs' := gap_le ⟨ht.1.le,ht.2⟩
    have hcomp : 2 * (1+gap t)⁻¹ ≤ (gap t)⁻¹ := by
      rw [←div_eq_mul_inv,← one_div (gap t),div_le_div_iff₀ (by linarith) hs]
      linarith
    have hmult := mul_le_mul_of_nonneg_left hcomp (sq_nonneg (velocity t))
    have hw := time_weight ht.2
    change ‖(1-t)^(-4/3:ℝ)‖ ≤ (9/2:ℝ)*(∫ x in (0:ℝ)..1, (speed t x)^2)
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (by linarith [ht.2]) _),square_time ht.2]
    nlinarith only [hmult,hw]
  have rev := (bad.comp_sub_left 1).symm
  have hb : IntervalIntegrable (fun t : ℝ => t^(-4/3:ℝ)) volume 0 1 := by simpa using rev
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one,integrableOn_Ioo_rpow_iff zero_lt_one] at hb
  norm_num at hb

end
end TransportCounterexample

open MeasureTheory Set

namespace TransportFubini

theorem weakIdentity {u w q : ℝ → ℝ → ℝ} {b : ℝ → ℝ}
    (hq : ContinuousOn (Function.uncurry q) (Ico 0 1 ×ˢ Icc 0 1))
    (hder : ∀ t ∈ Ico (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt (fun s => u s x) (q t x) t)
    (hpde : ∀ t ∈ Ico (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1, q t x + b t * w t x = 0)
    (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1)
    (v : ℝ → ℝ) (hv : IntervalIntegrable v volume 0 1) :
    (∫ x in (0:ℝ)..1, (u t x - u 0 x) * v x) =
      -(∫ s in (0:ℝ)..t, ∫ x in (0:ℝ)..1, (b s * w s x) * v x) := by
  have sub : Icc (0:ℝ) t ⊆ Ico 0 1 := fun _ h => ⟨h.1, h.2.trans_lt ht.2⟩
  have hqc := hq.mono (Set.prod_mono sub (Subset.rfl : Icc (0:ℝ) 1 ⊆ _))
  have hi : IntegrableOn (fun p : ℝ × ℝ => v p.2) (uIoc 0 t ×ˢ uIoc 0 1) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    simp only [uIoc_of_le ht.1, uIoc_of_le zero_le_one]
    exact hv.1.comp_snd (volume.restrict (Ioc (0:ℝ) t))
  have hiq : IntegrableOn (Function.uncurry fun s x => q s x * v x) (uIoc 0 t ×ˢ uIoc 0 1) := by
    apply IntegrableOn.continuousOn_mul_of_subset hqc hi (isCompact_Icc.prod isCompact_Icc)
      (measurableSet_uIoc.prod measurableSet_uIoc)
    simp only [uIoc_of_le ht.1, uIoc_of_le zero_le_one]
    exact Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have ftc (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      (∫ s in (0:ℝ)..t, q s x) = u t x - u 0 x := by
    have hc : ContinuousOn (fun s => q s x) (uIcc 0 t) := by
      rw [uIcc_of_le ht.1]
      apply hqc.comp (continuous_id.prodMk continuous_const).continuousOn
      intro s hs
      exact ⟨hs,hx⟩
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hc.intervalIntegrable
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact hder s (sub hs) x hx
  calc
    (∫ x in (0:ℝ)..1, (u t x - u 0 x) * v x) =
        ∫ x in (0:ℝ)..1, ∫ s in (0:ℝ)..t, q s x * v x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le zero_le_one] at hx
      dsimp only
      rw [intervalIntegral.integral_mul_const, ftc x hx]
    _ = ∫ s in (0:ℝ)..t, ∫ x in (0:ℝ)..1, q s x * v x :=
      (intervalIntegral_intervalIntegral_swap hiq).symm
    _ = _ := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      dsimp only
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le zero_le_one] at hx
      have he := hpde s (sub hs) x hx
      dsimp
      rw [show q s x = -(b s * w s x) by linarith, neg_mul]

end TransportFubini

open MeasureTheory Set intervalIntegral Filter
open scoped Topology
open TransportCounterexample OMA.S_mo_402305

namespace TransportCounterexample
private theorem joint {p : ℝ × ℝ} (hp : p ∈ Ico (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) :
    ContinuousAt (Function.uncurry profile) p ∧ ContinuousAt (Function.uncurry slopeX) p ∧
      ContinuousAt (Function.uncurry speed) p := by
  have h : 0 < 1-p.1 := by linarith [hp.1.2]
  have hz : p.2+gap p.1 ≠ 0 := (add_pos_of_nonneg_of_pos hp.2.1 (gap_pos hp.1.2)).ne'
  have hgap : ContinuousAt (fun z : ℝ × ℝ => gap z.1) p := by
    unfold gap; fun_prop (disch := first | exact Or.inl h.ne' | positivity | norm_num)
  have hvel : ContinuousAt (fun z : ℝ × ℝ => velocity z.1) p := by
    unfold velocity; fun_prop (disch := first | exact Or.inl h.ne' | exact h.ne' | positivity | norm_num)
  have hadd := continuousAt_snd.add hgap
  exact ⟨hadd.log hz,hadd.inv₀ hz,hvel.neg.mul (hadd.inv₀ hz)⟩
end TransportCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_402305.main) := by
  intro h
  apply no_speed_energy
  apply h profile slopeX speed velocity
  have hpde (t : ℝ) (_ : t ∈ Ico (0:ℝ) 1) (x : ℝ) (_ : x ∈ Icc (0:ℝ) 1) :
      speed t x + velocity t * slopeX t x = 0 := by unfold speed; ring
  refine ⟨?_,?_,?_,profile_energy,slope_energy,?_,velocity_int,hpde,?_⟩
  · intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · unfold Function.uncurry profile gap; fun_prop
    · unfold Function.uncurry slopeX gap; fun_prop
    · unfold Function.uncurry speed velocity slopeX gap; fun_prop
  · intro g hg p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact (joint hp).1.continuousWithinAt
    · exact (joint hp).2.1.continuousWithinAt
    · exact (joint hp).2.2.continuousWithinAt
  · intro t ht x hx
    exact derivs ht.2 hx.1
  · unfold velocity; fun_prop
  · exact TransportFubini.weakIdentity (fun p hp => (joint hp).2.2.continuousWithinAt)
      (fun t ht x hx => (derivs ht.2 hx.1).2) hpde
