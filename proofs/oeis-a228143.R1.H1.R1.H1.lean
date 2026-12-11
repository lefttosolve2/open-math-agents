import OMAReductions.R_oeis_a228143_R1_H1_R1
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

namespace OMA.S_oeis_a228143
open MeasureTheory
open scoped ENNReal

/-- Nonnegative Volterra primitives on the regular-endpoint coordinate.
Using lower integrals makes the Picard fixed point available even before
the local factorial bound proves finiteness. -/
noncomputable def a228143_lowerIntegral (ν : Measure ℝ) (f : ℝ → ℝ≥0∞) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Set.Ioc 0 s, f x ∂ν

theorem a228143_lowerIntegral_monotone (ν : Measure ℝ) (f : ℝ → ℝ≥0∞) :
    Monotone (a228143_lowerIntegral ν f) := by
  intro s t hst
  exact lintegral_mono_set (Set.Ioc_subset_Ioc le_rfl hst)

theorem a228143_lowerIntegral_measurable (ν : Measure ℝ) (f : ℝ → ℝ≥0∞) :
    Measurable (a228143_lowerIntegral ν f) :=
  (a228143_lowerIntegral_monotone ν f).measurable

private theorem a228143_lowerIntegral_tsum (ν : Measure ℝ) (s : ℝ) (f : ℕ → ℝ → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    a228143_lowerIntegral ν (fun x => ∑' i, f i x) s =
      ∑' i, a228143_lowerIntegral ν (f i) s := by
  unfold a228143_lowerIntegral
  exact lintegral_tsum (fun i => (hf i).aemeasurable)

noncomputable def a228143_volterra
    (ν : Measure ℝ) (Ainv B f : ℝ → ℝ≥0∞) (s : ℝ) : ℝ≥0∞ :=
  a228143_lowerIntegral ν (fun u =>
    Ainv u * a228143_lowerIntegral ν (fun t => B t*f t) u) s

theorem a228143_volterra_measurable (ν : Measure ℝ) (Ainv B f : ℝ → ℝ≥0∞) :
    Measurable (a228143_volterra ν Ainv B f) :=
  a228143_lowerIntegral_measurable ν _

theorem a228143_volterra_tsum (ν : Measure ℝ) (Ainv B : ℝ → ℝ≥0∞)
    (hA : Measurable Ainv) (hB : Measurable B) (f : ℕ → ℝ → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) (s : ℝ) :
    a228143_volterra ν Ainv B (fun t => ∑' i, f i t) s =
      ∑' i, a228143_volterra ν Ainv B (f i) s := by
  have h₀ (u : ℝ) :
      a228143_lowerIntegral ν (fun t => B t * ∑' i, f i t) u =
        ∑' i, a228143_lowerIntegral ν (fun t => B t*f i t) u := by
    simp only [← ENNReal.tsum_mul_left]
    exact a228143_lowerIntegral_tsum ν u _ (fun i => hB.mul (hf i))
  unfold a228143_volterra
  simp_rw [h₀]
  simp_rw [← ENNReal.tsum_mul_left]
  exact a228143_lowerIntegral_tsum ν s
    (fun i u => Ainv u*a228143_lowerIntegral ν (fun t => B t*f i t) u)
    (fun i => hA.mul (a228143_lowerIntegral_measurable ν _))

noncomputable def a228143_picardIterate (ν : Measure ℝ) (Ainv B : ℝ → ℝ≥0∞) :
    ℕ → ℝ → ℝ≥0∞
  | 0 => fun _ => 1
  | n+1 => a228143_volterra ν Ainv B (a228143_picardIterate ν Ainv B n)

theorem a228143_picardIterate_measurable  (ν : Measure ℝ) (Ainv B : ℝ → ℝ≥0∞) (n : ℕ) :
    Measurable (a228143_picardIterate ν Ainv B n) := by
  cases n with
  | zero => exact measurable_const
  | succ n => exact a228143_volterra_measurable ν Ainv B _

noncomputable def a228143_picardLimit (ν : Measure ℝ) (Ainv B : ℝ → ℝ≥0∞) (s : ℝ) : ℝ≥0∞ :=
  ∑' n, a228143_picardIterate ν Ainv B n s

theorem a228143_picardLimit_fixed (ν : Measure ℝ) (Ainv B : ℝ → ℝ≥0∞)
    (hA : Measurable Ainv) (hB : Measurable B) (s : ℝ) :
    a228143_picardLimit ν Ainv B s =
      1 + a228143_volterra ν Ainv B (a228143_picardLimit ν Ainv B) s := by
  unfold a228143_picardLimit
  rw [a228143_volterra_tsum ν Ainv B hA hB _ (a228143_picardIterate_measurable ν Ainv B)]
  rw [tsum_eq_zero_add' ENNReal.summable]
  rfl

end OMA.S_oeis_a228143


namespace OMA.S_oeis_a228143
open MeasureTheory
open scoped ENNReal

private theorem a228143_lowerIntegral_const (ν : Measure ℝ) (s : ℝ) (x : ℝ≥0∞) :
    a228143_lowerIntegral ν (fun _ => x) s = x*ν (Set.Ioc 0 s) := by
  rw [a228143_lowerIntegral,lintegral_const,Measure.restrict_apply_univ]

/-- Local factorial majorant. The two geometric premises about ν are
Lebesgue's interval length and monomial integral. -/
theorem a228143_picardIterate_factorial_bound (ν : Measure ℝ) (Ainv B : ℝ → ℝ≥0∞)
    (b Amax Bmax : ℝ) (hAmax : 0≤Amax) (hBmax : 0≤Bmax)
    (hA : ∀ u∈Set.Ioc (0:ℝ) b, Ainv u≤ENNReal.ofReal (Amax/u))
    (hB : ∀ u∈Set.Ioc (0:ℝ) b, B u≤ENNReal.ofReal Bmax)
    (hLength : ∀ s≥(0:ℝ), ν (Set.Ioc 0 s)=ENNReal.ofReal s)
    (hPower : ∀ (n : ℕ) (s : ℝ), 0≤s →
      a228143_lowerIntegral ν (fun x=>ENNReal.ofReal (x^n)) s =
        ENNReal.ofReal (s^(n+1)/((n:ℝ)+1))) :
    ∀ (n : ℕ) (s : ℝ), 0≤s → s≤b →
      a228143_picardIterate ν Ainv B n s ≤
        ENNReal.ofReal ((Amax*Bmax)^n*s^n/(n.factorial:ℝ)) := by
  let C := Amax*Bmax
  have hC : 0≤C := mul_nonneg hAmax hBmax
  intro n
  induction n with
  | zero =>
    intro s hs _
    simp [a228143_picardIterate]
  | succ n ih =>
    intro s hs hsb
    let Q : ℝ → ℝ := fun u=> C^n*u^n/(n.factorial:ℝ)
    let W : ℝ := C^(n+1)/(n.factorial:ℝ)
    have hFac : (0:ℝ)≤(n.factorial:ℝ) := Nat.cast_nonneg _
    have hQ (u : ℝ) (hu : 0≤u) : 0≤Q u :=
      div_nonneg (mul_nonneg (pow_nonneg hC _) (pow_nonneg hu _)) hFac
    have hW : 0≤W := div_nonneg (pow_nonneg hC _) hFac
    have hinner (u : ℝ) (hu : u∈Set.Ioc 0 s) :
        a228143_lowerIntegral ν (fun t=>B t*a228143_picardIterate ν Ainv B n t) u
          ≤ ENNReal.ofReal (u*(Bmax*Q u)) := by
      calc
        _ ≤ a228143_lowerIntegral ν (fun _=>ENNReal.ofReal (Bmax*Q u)) u := by
          unfold a228143_lowerIntegral
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem (s:=Set.Ioc 0 u) measurableSet_Ioc] with t ht
          have htb : t≤b := ht.2.trans (hu.2.trans hsb)
          have htu : Q t≤Q u :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 _) (pow_nonneg hC _)) hFac
          refine (mul_le_mul' (hB t ⟨ht.1,htb⟩) (ih t ht.1.le htb)).trans ?_
          rw [← ENNReal.ofReal_mul hBmax]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left htu hBmax)
        _ = _ := by
          rw [a228143_lowerIntegral_const,hLength u hu.1.le,← ENNReal.ofReal_mul (mul_nonneg hBmax (hQ u hu.1.le)),mul_comm]
    have hmajor :
        a228143_volterra ν Ainv B (a228143_picardIterate ν Ainv B n) s
          ≤ a228143_lowerIntegral ν (fun u=>ENNReal.ofReal W * ENNReal.ofReal (u^n)) s := by
      unfold a228143_volterra a228143_lowerIntegral
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (s:=Set.Ioc 0 s) measurableSet_Ioc] with u hu
      have hub := hu.2.trans hsb
      have huf := hu.1.ne'
      have haU : 0≤Amax/u := div_nonneg hAmax hu.1.le
      change Ainv u * a228143_lowerIntegral ν
        (fun t=>B t*a228143_picardIterate ν Ainv B n t) u
          ≤ ENNReal.ofReal W*ENNReal.ofReal (u^n)
      refine (mul_le_mul' (hA u ⟨hu.1,hub⟩) (hinner u hu)).trans ?_
      rw [← ENNReal.ofReal_mul haU,← ENNReal.ofReal_mul hW]
      apply ENNReal.ofReal_le_ofReal
      change Amax/u*(u*(Bmax*Q u))≤W*u^n
      have hh : Amax/u*(u*(Bmax*Q u))=W*u^n := by
        calc
          _ = (Amax/u*u)*(Bmax*Q u) := by ring
          _ = _ := by rw [div_mul_cancel₀ _ huf]; dsimp [Q,W,C]; rw [pow_succ]; ring
      exact hh.le
    refine hmajor.trans ?_
    unfold a228143_lowerIntegral
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    change ENNReal.ofReal W*a228143_lowerIntegral ν (fun u=>ENNReal.ofReal (u^n)) s≤_
    rw [hPower n s hs,← ENNReal.ofReal_mul hW]
    apply ENNReal.ofReal_le_ofReal
    change W*(s^(n+1)/((n:ℝ)+1))≤C^(n+1)*s^(n+1)/((n+1).factorial:ℝ)
    simp only [W,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    have hn : ((n:ℝ)+1) ≠ 0 := by positivity
    have hf : (n.factorial:ℝ) ≠ 0 := by positivity
    apply le_of_eq
    field_simp
    <;> ring

end OMA.S_oeis_a228143


namespace OMA.S_oeis_a228143
open MeasureTheory Set Filter
open scoped ENNReal

lemma a228143_lowerIntegral_volume_pow (n : ℕ) (s : ℝ) (hs : 0≤s) :
    a228143_lowerIntegral volume (fun x => ENNReal.ofReal (x^n)) s =
      ENNReal.ofReal (s^(n+1)/((n:ℝ)+1)) := by
  have hInt : IntervalIntegrable (fun x : ℝ => x^n) volume 0 s := by
    exact (continuous_pow n).continuousOn.intervalIntegrable
  have hNon : 0≤ᵐ[volume.restrict (Set.Ioc 0 s)] (fun x : ℝ => x^n) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:= (0:ℝ)) (b:=s))]
      with x hx
    exact pow_nonneg hx.1.le n
  unfold a228143_lowerIntegral
  rw [← ofReal_integral_eq_lintegral_ofReal hInt.1 hNon,
    ← intervalIntegral.integral_of_le hs,integral_pow]
  simp

lemma a228143_picardLimit_lt_top_volume
    (Ainv B : ℝ → ℝ≥0∞) (b Amax Bmax : ℝ)
    (hAmax : 0≤Amax) (hBmax : 0≤Bmax)
    (hA : ∀ u ∈ Set.Ioc 0 b, Ainv u ≤ ENNReal.ofReal (Amax/u))
    (hB : ∀ u ∈ Set.Ioc 0 b, B u ≤ ENNReal.ofReal Bmax)
    (s : ℝ) (hs : 0≤s) (hsb : s≤b) :
    a228143_picardLimit volume Ainv B s<∞ := by
  unfold a228143_picardLimit
  apply lt_of_le_of_lt (ENNReal.tsum_le_tsum
    (fun n => a228143_picardIterate_factorial_bound volume Ainv B b Amax Bmax
      hAmax hBmax hA hB
      (fun s _ => by simpa using (Real.volume_Ioc (a:=0) (b:=s)))
      a228143_lowerIntegral_volume_pow n s hs hsb))
  simpa only [mul_pow,mul_assoc] using
    (Real.summable_pow_div_factorial ((Amax*Bmax)*s)).tsum_ofReal_lt_top

end OMA.S_oeis_a228143


namespace OMA.S_oeis_a228143
open MeasureTheory Set Filter
open scoped ENNReal

/-- Tonelli cancels the potentially unbounded factor near the terminal endpoint. -/
lemma a228143_endpoint_kernel_bound (a b s : ℝ) (_hbs : b≤s) (hsa : s≤a) :
    (∫⁻ t in Ioc b s, ∫⁻ u in Ioc b t, ENNReal.ofReal ((a-u)⁻¹))
      ≤ ENNReal.ofReal (s-b) := by
  let f : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal ((a-u)⁻¹)
  have hf : Measurable f := by fun_prop
  let Δ : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  have hΔ : MeasurableSet Δ := measurableSet_le measurable_snd measurable_fst
  let F : ℝ → ℝ → ℝ≥0∞ := fun t u => Δ.indicator (fun p => f p.2) (t,u)
  have hF : Measurable (Function.uncurry F) := by
    exact (hf.comp measurable_snd).indicator hΔ
  have h1 (t : ℝ) (ht : t ∈ Ioc b s) :
      (∫⁻ u in Ioc b t, f u) = ∫⁻ u in Ioc b s, F t u := by
    have hI : Iic t ∩ Ioc b s = Ioc b t := by
      ext u
      simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans ht.2⟩⟩
    have hFun : F t = (Iic t).indicator f := by
      ext u
      simp [F, Δ, indicator_apply]
    rw [hFun, lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,hI]
  have h2 (u : ℝ) (hu : u ∈ Ioc b s) :
      (∫⁻ t in Ioc b s, F t u) = f u * ENNReal.ofReal (s-u) := by
    have hI : Ici u ∩ Ioc b s = Icc u s := by
      ext t
      simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hu.1.trans_le h.1,h.2⟩⟩
    have hFun : (fun t => F t u) = (Ici u).indicator (fun _ => f u) := by
      ext t
      simp [F, Δ, indicator_apply]
    rw [hFun, lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,hI,
      setLIntegral_const,Real.volume_Icc]
  change (∫⁻ t in Ioc b s, ∫⁻ u in Ioc b t, f u) ≤ _
  calc
    _ = ∫⁻ t in Ioc b s, ∫⁻ u in Ioc b s, F t u := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=b) (b:=s))]
        with t ht
      exact h1 t ht
    _ = ∫⁻ u in Ioc b s, ∫⁻ t in Ioc b s, F t u :=
      lintegral_lintegral_swap hF.aemeasurable
    _ ≤ ∫⁻ _ in Ioc b s, (1 : ℝ≥0∞) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=b) (b:=s)),
          ae_restrict_le (Measure.ae_ne volume a)] with u hu hne
      have hus : u≤s := hu.2
      have hua : 0<a-u := sub_pos.mpr (lt_of_le_of_ne (hus.trans hsa) hne)
      rw [h2 u hu]
      dsimp [f]
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hua.le), ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by
        rw [mul_comm,← div_eq_mul_inv]
        exact (div_le_one hua).mpr (sub_le_sub_right hsa u))
    _ = _ := by simp [Real.volume_Ioc]

lemma a228143_lowerIntegral_split (f : ℝ → ℝ≥0∞) {b s : ℝ} (hb : 0≤b) (hs : b≤s) :
    a228143_lowerIntegral volume f s =
      a228143_lowerIntegral volume f b + ∫⁻ u in Ioc b s, f u := by
  unfold a228143_lowerIntegral
  rw [← Ioc_union_Ioc_eq_Ioc hb hs,
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]

noncomputable def a228143_picardFlux (Ainv B : ℝ → ℝ≥0∞) (s : ℝ) : ℝ≥0∞ :=
  a228143_lowerIntegral volume (fun t => B t*a228143_picardLimit volume Ainv B t) s

lemma a228143_picardFlux_tail_bound
    (Ainv B : ℝ → ℝ≥0∞) (hA : Measurable Ainv) (hB : Measurable B)
    (a b s : ℝ) (hb : 0≤b) (hbs : b≤s) (hsa : s<a)
    (C : ℝ≥0∞) (hC : C≠∞)
    (hInv : ∀ u ∈ Ioc b s, Ainv u≤ C*ENNReal.ofReal ((a-u)⁻¹))
    (hJfin : a228143_picardFlux Ainv B s≠∞) :
    (∫⁻ t in Ioc b s, a228143_picardLimit volume Ainv B t)
      ≤ (a228143_picardLimit volume Ainv B b
          + C*a228143_picardFlux Ainv B s)*ENNReal.ofReal (s-b) := by
  let H := a228143_picardLimit volume Ainv B
  let J := a228143_picardFlux Ainv B
  let K : ℝ → ℝ≥0∞ := fun t => ∫⁻ u in Ioc b t, ENNReal.ofReal ((a-u)⁻¹)
  have hmJ : Monotone J := a228143_lowerIntegral_monotone volume _
  have ht (t : ℝ) (htm : t∈Ioc b s) :
      H t ≤ H b+(C*J s)*K t := by
    calc
      H t = H b + ∫⁻ u in Ioc b t, Ainv u * J u := by
        change a228143_picardLimit volume Ainv B t = a228143_picardLimit volume Ainv B b + _
        rw [a228143_picardLimit_fixed volume Ainv B hA hB t,
          a228143_picardLimit_fixed volume Ainv B hA hB b]
        change 1 + a228143_lowerIntegral volume (fun u => Ainv u*J u) t
          = 1+a228143_lowerIntegral volume (fun u => Ainv u*J u) b + _
        rw [a228143_lowerIntegral_split _ hb htm.1.le, add_assoc]
      _ ≤ _ := by
        gcongr
        dsimp [K]
        rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top hC hJfin)]
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=b) (b:=t))]
          with u hu
        calc
          _ ≤ (C*ENNReal.ofReal ((a-u)⁻¹))*J s :=
            mul_le_mul' (hInv u ⟨hu.1,hu.2.trans htm.2⟩) (hmJ (hu.2.trans htm.2))
          _ = _ := by change (C*ENNReal.ofReal ((a-u)⁻¹))*J s = (C*J s)*_; ac_rfl
  calc
    _ ≤ ∫⁻ t in Ioc b s, H b+(C*J s)*K t := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=b) (b:=s))]
        with t htmem
      exact ht t htmem
    _ = H b*ENNReal.ofReal (s-b) + (C*J s)*(∫⁻ t in Ioc b s, K t) := by
      rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ioc,
        lintegral_const_mul' _ _ (ENNReal.mul_ne_top hC hJfin)]
    _ ≤ _ := by
      change _ ≤ (H b+C*J s)*_
      rw [add_mul]
      gcongr
      exact a228143_endpoint_kernel_bound a b s hbs hsa.le

lemma a228143_picardFlux_uniform_prebound
    (Ainv B : ℝ → ℝ≥0∞) (hA : Measurable Ainv) (hB : Measurable B)
    (a b s : ℝ) (hb : 0≤b) (hbs : b≤s) (hsa : s<a)
    (C D : ℝ≥0∞) (hC : C≠∞) (hD : D≠∞)
    (hInv : ∀ u ∈ Ioc b s, Ainv u≤ C*ENNReal.ofReal ((a-u)⁻¹))
    (hWeight : ∀ u ∈ Ioc b s, B u≤D)
    (hJfin : a228143_picardFlux Ainv B s≠∞) :
    a228143_picardFlux Ainv B s ≤
      a228143_picardFlux Ainv B b +
        D*(a228143_picardLimit volume Ainv B b+
           C*a228143_picardFlux Ainv B s)*ENNReal.ofReal (a-b) := by
  let H := a228143_picardLimit volume Ainv B
  let J := a228143_picardFlux Ainv B
  change J s ≤ J b + D*(H b+C*J s)*_
  calc
    J s = J b + ∫⁻ t in Ioc b s, B t*H t := a228143_lowerIntegral_split _ hb hbs
    _ ≤ J b + ∫⁻ t in Ioc b s, D*H t := by
      apply add_le_add le_rfl
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=b) (b:=s))]
        with t ht
      exact mul_le_mul' (hWeight t ht) le_rfl
    _ = J b + D * ∫⁻ t in Ioc b s, H t := by
      rw [lintegral_const_mul' _ _ hD]
    _ ≤ J b + D * ((H b+C*J s)*ENNReal.ofReal (s-b)) := by
      gcongr
      exact a228143_picardFlux_tail_bound Ainv B hA hB a b s hb hbs hsa C hC hInv hJfin
    _ ≤ _ := by
      rw [mul_assoc]
      gcongr

end OMA.S_oeis_a228143


namespace OMA.S_oeis_a228143
open MeasureTheory Set Filter
open scoped ENNReal

theorem a228143_picardFlux_absorb
    (Ainv B : ℝ → ℝ≥0∞) (hA : Measurable Ainv) (hB : Measurable B)
    (a b s : ℝ) (hb : 0≤b) (hbs : b≤s) (hsa : s<a)
    (C D : ℝ) (hC : 0≤C) (hD : 0≤D)
    (hInv : ∀ u ∈ Ioc b s, Ainv u≤ ENNReal.ofReal C*ENNReal.ofReal ((a-u)⁻¹))
    (hWeight : ∀ u ∈ Ioc b s, B u≤ENNReal.ofReal D)
    (hJfin : a228143_picardFlux Ainv B s≠∞)
    (hHfin : a228143_picardLimit volume Ainv B b≠∞)
    (hSmall : D*C*(a-b)≤1/2) :
    a228143_picardFlux Ainv B s ≤ ENNReal.ofReal
      (2*((a228143_picardFlux Ainv B b).toReal +
        D*(a228143_picardLimit volume Ainv B b).toReal*(a-b))) := by
  let H := a228143_picardLimit volume Ainv B
  let J := a228143_picardFlux Ainv B
  let c := ENNReal.ofReal C
  let d := ENNReal.ofReal D
  let L := ENNReal.ofReal (a-b)
  have hL : 0≤a-b := sub_nonneg.mpr (hbs.trans hsa.le)
  have hJb : J b≠∞ := ne_top_of_le_ne_top hJfin (a228143_lowerIntegral_monotone volume _ hbs)
  have hHc : H b+c*J s≠∞ :=
    ENNReal.add_ne_top.mpr ⟨hHfin,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJfin⟩
  have hProd : d*(H b+c*J s)*L≠∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hHc) ENNReal.ofReal_ne_top
  have h0 : J s ≤ J b+d*(H b+c*J s)*L :=
    a228143_picardFlux_uniform_prebound Ainv B hA hB a b s hb hbs hsa c d
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hInv hWeight hJfin
  have h1 : (J s).toReal ≤ (J b).toReal + D*((H b).toReal+C*(J s).toReal)*(a-b) := by
    have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hJb,hProd⟩) h0
    rw [ENNReal.toReal_add hJb hProd, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_add hHfin (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJfin),
      ENNReal.toReal_mul] at hh
    simpa only [c,d,L,ENNReal.toReal_ofReal hC,ENNReal.toReal_ofReal hD,ENNReal.toReal_ofReal hL] using hh
  change J s ≤ _
  have h2 : D*C*(a-b)*(J s).toReal ≤ 1/2*(J s).toReal :=
    mul_le_mul_of_nonneg_right hSmall ENNReal.toReal_nonneg
  calc
    J s = ENNReal.ofReal (J s).toReal := (ENNReal.ofReal_toReal hJfin).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith only [h1,h2])

end OMA.S_oeis_a228143


namespace OMA.S_oeis_a228143
open MeasureTheory Set Filter
open scoped ENNReal

lemma a228143_picardLimit_terminal_lintegral
    (Ainv B : ℝ → ℝ≥0∞) (hA : Measurable Ainv) (hB : Measurable B)
    (a b : ℝ) (hb : 0≤b) (hba : b≤a)
    (C Jmax : ℝ≥0∞) (hC : C≠∞) (hJmax : Jmax≠∞)
    (hInv : ∀ u ∈ Ioo b a, Ainv u≤ C*ENNReal.ofReal ((a-u)⁻¹))
    (hJ : ∀ u ∈ Ioo b a, a228143_picardFlux Ainv B u ≤ Jmax) :
    (∫⁻ t in Ioc b a, a228143_picardLimit volume Ainv B t)
      ≤ (a228143_picardLimit volume Ainv B b+C*Jmax)*ENNReal.ofReal (a-b) := by
  let H := a228143_picardLimit volume Ainv B
  let J := a228143_picardFlux Ainv B
  let K : ℝ → ℝ≥0∞ := fun t => ∫⁻ u in Ioc b t, ENNReal.ofReal ((a-u)⁻¹)
  have ht (t : ℝ) (htm : t∈Ioo b a) :
      H t ≤ H b+(C*Jmax)*K t := by
    calc
      H t = H b + ∫⁻ u in Ioc b t, Ainv u * J u := by
        change a228143_picardLimit volume Ainv B t = a228143_picardLimit volume Ainv B b + _
        rw [a228143_picardLimit_fixed volume Ainv B hA hB t,
          a228143_picardLimit_fixed volume Ainv B hA hB b]
        change 1 + a228143_lowerIntegral volume (fun u => Ainv u*J u) t
          = 1+a228143_lowerIntegral volume (fun u => Ainv u*J u) b + _
        rw [a228143_lowerIntegral_split _ hb htm.1.le, add_assoc]
      _ ≤ _ := by
        gcongr
        dsimp [K]
        rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top hC hJmax)]
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=b) (b:=t))]
          with u hu
        have hmem : u∈Ioo b a := ⟨hu.1,hu.2.trans_lt htm.2⟩
        calc
          _ ≤ (C*ENNReal.ofReal ((a-u)⁻¹))*Jmax := mul_le_mul' (hInv u hmem) (hJ u hmem)
          _ = _ := by ac_rfl
  calc
    _ ≤ ∫⁻ t in Ioc b a, H b+(C*Jmax)*K t := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=b) (b:=a)),
        ae_restrict_le (Measure.ae_ne volume a)] with t htm hne
      exact ht t ⟨htm.1,lt_of_le_of_ne htm.2 hne⟩
    _ = H b*ENNReal.ofReal (a-b) + (C*Jmax)*(∫⁻ t in Ioc b a, K t) := by
      rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ioc,
        lintegral_const_mul' _ _ (ENNReal.mul_ne_top hC hJmax)]
    _ ≤ _ := by
      change _ ≤ (H b+C*Jmax)*_
      rw [add_mul]
      gcongr
      exact a228143_endpoint_kernel_bound a b a hba le_rfl

lemma a228143_picardLimit_global_lintegral_ne_top
    (Ainv B : ℝ → ℝ≥0∞) (hA : Measurable Ainv) (hB : Measurable B)
    (a b : ℝ) (hb : 0≤b) (hba : b≤a)
    (C Jmax : ℝ≥0∞) (hC : C≠∞) (hJmax : Jmax≠∞)
    (hInv : ∀ u ∈ Ioo b a, Ainv u≤ C*ENNReal.ofReal ((a-u)⁻¹))
    (hJ : ∀ u ∈ Ioo b a, a228143_picardFlux Ainv B u ≤ Jmax)
    (hHb : a228143_picardLimit volume Ainv B b≠∞) :
    a228143_lowerIntegral volume (a228143_picardLimit volume Ainv B) a≠∞ := by
  let H := a228143_picardLimit volume Ainv B
  have hmH : Monotone H := by
    intro x y hxy
    change a228143_picardLimit volume Ainv B x ≤ a228143_picardLimit volume Ainv B y
    rw [a228143_picardLimit_fixed volume Ainv B hA hB x,
      a228143_picardLimit_fixed volume Ainv B hA hB y]
    exact add_le_add le_rfl (a228143_lowerIntegral_monotone volume _ hxy)
  have h1 : a228143_lowerIntegral volume H b≠∞ := by
    have ht : a228143_lowerIntegral volume H b ≤ H b*ENNReal.ofReal b := by
      unfold a228143_lowerIntegral
      calc
        _ ≤ ∫⁻ _ in Ioc 0 b, H b := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:= (0:ℝ)) (b:=b))]
            with t ht
          exact hmH ht.2
        _ = _ := by simp [Real.volume_Ioc]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hHb ENNReal.ofReal_ne_top) ht
  have h2 : (∫⁻ t in Ioc b a, H t)≠∞ :=
    ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨hHb,ENNReal.mul_ne_top hC hJmax⟩)
        ENNReal.ofReal_ne_top)
      (a228143_picardLimit_terminal_lintegral Ainv B hA hB a b hb hba C Jmax hC hJmax hInv hJ)
  rw [a228143_lowerIntegral_split _ hb hba]
  exact ENNReal.add_ne_top.mpr ⟨h1,h2⟩

end OMA.S_oeis_a228143


namespace OMA.S_oeis_a228143
open MeasureTheory Set Filter
open scoped ENNReal

lemma a228143_lowerIntegral_toReal
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) (s : ℝ) (hs : 0≤s)
    (hfin : ∀ᵐ x ∂volume.restrict (Ioc 0 s), f x<∞) :
    (a228143_lowerIntegral volume f s).toReal = ∫ t in 0..s, (f t).toReal := by
  rw [intervalIntegral.integral_of_le hs]
  exact (integral_toReal hf.aemeasurable hfin).symm

lemma a228143_lowerIntegral_continuous
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) (b : ℝ) (hb : 0≤b)
    (hfin : ∀ᵐ x ∂volume.restrict (Ioc 0 b), f x<∞)
    (hint : a228143_lowerIntegral volume f b≠∞) :
    ContinuousOn (fun s => (a228143_lowerIntegral volume f s).toReal) (Icc 0 b) := by
  have hi : IntegrableOn (fun t => (f t).toReal) (uIcc 0 b) := by
    unfold IntegrableOn
    rw [uIcc_of_le hb, ← restrict_Ioc_eq_restrict_Icc]
    exact integrable_toReal_of_lintegral_ne_top hf.aemeasurable hint
  rw [← uIcc_of_le hb]
  apply (intervalIntegral.continuousOn_primitive_interval hi).congr
  intro s hs
  rw [uIcc_of_le hb] at hs
  exact a228143_lowerIntegral_toReal f hf s hs.1
    (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl hs.2) le_rfl) hfin)

lemma a228143_lowerIntegral_hasDerivAt
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) (b s : ℝ) (hs : 0<s) (hsb : s<b)
    (hfin : ∀ᵐ x ∂volume.restrict (Ioc 0 b), f x<∞)
    (hint : a228143_lowerIntegral volume f b≠∞)
    (hc : ContinuousAt (fun t => (f t).toReal) s) :
    HasDerivAt (fun x => (a228143_lowerIntegral volume f x).toReal) (f s).toReal s := by
  have hi : IntegrableOn (fun t => (f t).toReal) (Ioc 0 b) :=
    integrable_toReal_of_lintegral_ne_top hf.aemeasurable hint
  have hInt : IntervalIntegrable (fun t => (f t).toReal) volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).mpr
      (hi.mono_set (Ioc_subset_Ioc le_rfl hsb.le))
  apply (intervalIntegral.integral_hasDerivAt_right hInt
    hf.ennreal_toReal.stronglyMeasurable.stronglyMeasurableAtFilter hc).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hs hsb] with t ht
  exact a228143_lowerIntegral_toReal f hf t ht.1.le
    (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl ht.2.le) le_rfl) hfin)

end OMA.S_oeis_a228143


namespace OMA.S_oeis_a228143
open MeasureTheory Set Filter
open scoped ENNReal

lemma a228143_picardLimit_monotone
    (Ainv B : ℝ → ℝ≥0∞) (hA : Measurable Ainv) (hB : Measurable B) :
    Monotone (a228143_picardLimit volume Ainv B) := by
  intro x y hxy
  rw [a228143_picardLimit_fixed volume Ainv B hA hB x,
    a228143_picardLimit_fixed volume Ainv B hA hB y]
  exact add_le_add le_rfl (a228143_lowerIntegral_monotone volume _ hxy)

lemma a228143_picardFlux_local_ne_top
    (Ainv B : ℝ → ℝ≥0∞) (hA : Measurable Ainv) (hB : Measurable B)
    (b : ℝ) (D : ℝ≥0∞) (hD : D≠∞)
    (hH : a228143_picardLimit volume Ainv B b≠∞) (hBD : ∀ t∈Ioc 0 b, B t≤D) :
    a228143_picardFlux Ainv B b≠∞ := by
  let C := D*a228143_picardLimit volume Ainv B b
  have hC : C≠∞ := ENNReal.mul_ne_top hD hH
  have hh : a228143_picardFlux Ainv B b ≤ C*ENNReal.ofReal b := by
    unfold a228143_picardFlux a228143_lowerIntegral
    calc
      _ ≤ ∫⁻ _ in Ioc 0 b, C := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:= (0:ℝ)) (b:=b))]
          with t ht
        exact mul_le_mul' (hBD t ht) (a228143_picardLimit_monotone Ainv B hA hB ht.2)
      _ = _ := by simp [Real.volume_Ioc]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) hh

theorem a228143_picardSystem_local
    (Ainv B : ℝ → ℝ≥0∞) (hA : Measurable Ainv) (hB : Measurable B)
    (b : ℝ) (hb : 0≤b) (D : ℝ≥0∞) (hD : D≠∞)
    (hH : a228143_picardLimit volume Ainv B b≠∞)
    (hBD : ∀ t∈Ioc 0 b, B t≤D)
    (hAfin : ∀ t∈Ioc 0 b, Ainv t≠∞)
    (hAc : ContinuousOn (fun t => (Ainv t).toReal) (Ioo 0 b))
    (hBc : ContinuousOn (fun t => (B t).toReal) (Ioo 0 b)) :
    let h := fun s => (a228143_picardLimit volume Ainv B s).toReal
    let j := fun s => (a228143_picardFlux Ainv B s).toReal
    ContinuousOn h (Icc 0 b) ∧ ContinuousOn j (Icc 0 b) ∧
      (∀ s∈Ioo 0 b, HasDerivAt h ((Ainv s).toReal*j s) s ∧
        HasDerivAt j ((B s).toReal*h s) s) := by
  dsimp only
  let H := a228143_picardLimit volume Ainv B
  let J := a228143_picardFlux Ainv B
  let G : ℝ → ℝ≥0∞ := fun u => B u*H u
  let F : ℝ → ℝ≥0∞ := fun u => Ainv u*J u
  let h : ℝ → ℝ := fun t => (H t).toReal
  let j : ℝ → ℝ := fun t => (J t).toReal
  change ContinuousOn h _ ∧ ContinuousOn j _ ∧ _
  have hHm : Monotone H := a228143_picardLimit_monotone Ainv B hA hB
  have hJb : J b≠∞ := a228143_picardFlux_local_ne_top Ainv B hA hB b D hD hH hBD
  have hJm : Monotone J := a228143_lowerIntegral_monotone volume _
  have hHfin (t : ℝ) (ht : t≤b) : H t≠∞ :=
    ne_top_of_le_ne_top hH (hHm ht)
  have hJfin (t : ℝ) (ht : t≤b) : J t≠∞ :=
    ne_top_of_le_ne_top hJb (hJm ht)
  have hFx (t : ℝ) : H t=1+a228143_lowerIntegral volume F t :=
    a228143_picardLimit_fixed volume Ainv B hA hB t
  have hFfin (t : ℝ) (ht : t≤b) : a228143_lowerIntegral volume F t≠∞ := by
    have he := hHfin t ht
    rw [hFx t] at he
    exact (ENNReal.add_ne_top.mp he).2
  have hF : Measurable F := hA.mul hJm.measurable
  have hG : Measurable G := hB.mul hHm.measurable
  have hFae : ∀ᵐ t ∂volume.restrict (Ioc 0 b), F t<∞ := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:= (0:ℝ)) (b:=b))]
      with t ht
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (hAfin t ht))
      (lt_top_iff_ne_top.mpr (hJfin t ht.2))
  have hGae : ∀ᵐ t ∂volume.restrict (Ioc 0 b), G t<∞ := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:= (0:ℝ)) (b:=b))]
      with t ht
    exact ENNReal.mul_lt_top ((hBD t ht).trans_lt (lt_top_iff_ne_top.mpr hD))
      (lt_top_iff_ne_top.mpr (hHfin t ht.2))
  have hFreal (t : ℝ) (ht : t≤b) :
      h t=1+(a228143_lowerIntegral volume F t).toReal := by
    change (H t).toReal=_
    rw [hFx t, ENNReal.toReal_add ENNReal.one_ne_top (hFfin t ht), ENNReal.toReal_one]
  have hJcont : ContinuousOn j (Icc 0 b) :=
    a228143_lowerIntegral_continuous G hG b hb hGae hJb
  have hHcont : ContinuousOn h (Icc 0 b) := by
    apply (continuousOn_const.add
      (a228143_lowerIntegral_continuous F hF b hb hFae (hFfin b le_rfl))).congr
    intro t ht
    exact hFreal t ht.2
  refine ⟨hHcont,hJcont,?_⟩
  intro s hs
  have hnhds : Ioo 0 b ∈ nhds s := Ioo_mem_nhds hs.1 hs.2
  have hhc : ContinuousAt h s :=
    (hHcont s ⟨hs.1.le,hs.2.le⟩).continuousAt (mem_of_superset hnhds Ioo_subset_Icc_self)
  have hjc : ContinuousAt j s :=
    (hJcont s ⟨hs.1.le,hs.2.le⟩).continuousAt (mem_of_superset hnhds Ioo_subset_Icc_self)
  have hFc : ContinuousAt (fun t => (F t).toReal) s := by
    simp only [F,ENNReal.toReal_mul]
    change ContinuousAt ((fun t => (Ainv t).toReal) * j) s
    exact ((hAc s hs).continuousAt hnhds).mul hjc
  have hGc : ContinuousAt (fun t => (G t).toReal) s := by
    simp only [G,ENNReal.toReal_mul]
    change ContinuousAt ((fun t => (B t).toReal) * h) s
    exact ((hBc s hs).continuousAt hnhds).mul hhc
  have hDer := a228143_lowerIntegral_hasDerivAt F hF b s hs.1 hs.2 hFae (hFfin b le_rfl) hFc
  have hjDer := a228143_lowerIntegral_hasDerivAt G hG b s hs.1 hs.2 hGae hJb hGc
  constructor
  · have hTmp := hDer.const_add 1
    change HasDerivAt h ((Ainv s).toReal*j s) s
    rw [← ENNReal.toReal_mul]
    apply hTmp.congr_of_eventuallyEq
    filter_upwards [hnhds] with t ht
    exact hFreal t ht.2.le
  · change HasDerivAt j ((B s).toReal*h s) s
    rw [← ENNReal.toReal_mul]
    exact hjDer

end OMA.S_oeis_a228143


namespace OMA.S_oeis_a228143
open MeasureTheory Set Filter
open scoped ENNReal

lemma a228143_picardFlux_endpoint_continuous
    (Ainv B : ℝ → ℝ≥0∞) (hA : Measurable Ainv) (hB : Measurable B)
    (a : ℝ) (ha : 0≤a) (D : ℝ≥0∞) (hD : D≠∞)
    (hBD : ∀ t∈Ioo 0 a, B t≤D)
    (hHlocal : ∀ t∈Ioo 0 a, a228143_picardLimit volume Ainv B t≠∞)
    (hHglobal : a228143_lowerIntegral volume (a228143_picardLimit volume Ainv B) a≠∞) :
    ContinuousOn (fun s => (a228143_picardFlux Ainv B s).toReal) (Icc 0 a) := by
  let H := a228143_picardLimit volume Ainv B
  let G : ℝ → ℝ≥0∞ := fun u => B u*H u
  have hGm : Measurable G :=
    hB.mul (a228143_picardLimit_monotone Ainv B hA hB).measurable
  have hGae : ∀ᵐ t ∂volume.restrict (Ioc 0 a), G t<∞ := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:= (0:ℝ)) (b:=a)),
      ae_restrict_le (Measure.ae_ne volume a)] with t ht hne
    have hmem : t∈Ioo 0 a := ⟨ht.1,lt_of_le_of_ne ht.2 hne⟩
    exact ENNReal.mul_lt_top ((hBD t hmem).trans_lt (lt_top_iff_ne_top.mpr hD))
      (lt_top_iff_ne_top.mpr (hHlocal t hmem))
  have hGint : a228143_lowerIntegral volume G a ≠ ∞ := by
    apply ne_top_of_le_ne_top (ENNReal.mul_ne_top hD hHglobal)
    unfold a228143_lowerIntegral
    rw [←lintegral_const_mul' _ _ hD]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:= (0:ℝ)) (b:=a)),
      ae_restrict_le (Measure.ae_ne volume a)] with t ht hne
    exact mul_le_mul' (hBD t ⟨ht.1,lt_of_le_of_ne ht.2 hne⟩) le_rfl
  exact a228143_lowerIntegral_continuous G hGm a ha hGae hGint

lemma a228143_picardLimit_endpoint_zero
    (Ainv B : ℝ → ℝ≥0∞) (hA : Measurable Ainv) (hB : Measurable B)
    (a : ℝ) (ha : 0≤a)
    (hHlocal : ∀ t∈Ioo 0 a, a228143_picardLimit volume Ainv B t≠∞)
    (hHglobal : a228143_lowerIntegral volume (a228143_picardLimit volume Ainv B) a≠∞) :
    Tendsto (fun s => (a-s)*(a228143_picardLimit volume Ainv B s).toReal)
      (nhdsWithin a (Ioo 0 a)) (nhds 0) := by
  let H := a228143_picardLimit volume Ainv B
  let h : ℝ → ℝ := fun s => (H s).toReal
  have hHm := a228143_picardLimit_monotone Ainv B hA hB
  have hI : IntegrableOn h (Ioc 0 a) :=
    integrable_toReal_of_lintegral_ne_top hHm.measurable.aemeasurable hHglobal
  have hI' : IntegrableOn h (uIcc 0 a) := by
    rw [uIcc_of_le ha]
    unfold IntegrableOn
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact hI
  let P : ℝ → ℝ := fun s => ∫ t in 0..s,h t
  have hPc : ContinuousWithinAt P (Ioo 0 a) a := by
    have h := intervalIntegral.continuousOn_primitive_interval hI'
    rw [uIcc_of_le ha] at h
    exact (h a ⟨ha,le_rfl⟩).mono Ioo_subset_Icc_self
  have hTail : Tendsto (fun s => ∫ t in s..a,h t) (nhdsWithin a (Ioo 0 a)) (nhds 0) := by
    have hu : Tendsto (fun s => P a-P s) (nhdsWithin a (Ioo 0 a)) (nhds 0) := by
      have htconst : Tendsto (fun _ : ℝ => P a) (nhdsWithin a (Ioo 0 a)) (nhds (P a)) :=
        tendsto_const_nhds
      simpa only [sub_self] using htconst.sub hPc.tendsto
    apply hu.congr'
    filter_upwards [self_mem_nhdsWithin (a:=a) (s:=Ioo 0 a)] with s hs
    have h0s := (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1.le).mpr
      (hI.mono_set (Ioc_subset_Ioc le_rfl hs.2.le))
    have hsa := (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2.le).mpr
      (hI.mono_set (Ioc_subset_Ioc hs.1.le le_rfl))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals h0s hsa
    have he : P s + (∫ t in s..a, h t) = P a := hsplit
    linarith
  have hUpper : ∀ᶠ s in nhdsWithin a (Ioo 0 a),
      (a-s)*h s≤ ∫ t in s..a,h t := by
    filter_upwards [self_mem_nhdsWithin (a:=a) (s:=Ioo 0 a)] with s hs
    have hgs : (∫ t in s..a,h s)=(a-s)*h s := intervalIntegral.integral_const _
    rw [←hgs,intervalIntegral.integral_of_le hs.2.le,intervalIntegral.integral_of_le hs.2.le]
    apply setIntegral_mono_ae_restrict
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2.le).mp intervalIntegrable_const)
      (hI.mono_set (Ioc_subset_Ioc hs.1.le le_rfl))
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=s) (b:=a)),
      ae_restrict_le (Measure.ae_ne volume a)] with t ht hne
    have hmem : t∈Ioo 0 a := ⟨hs.1.trans ht.1,lt_of_le_of_ne ht.2 hne⟩
    exact ENNReal.toReal_mono (hHlocal t hmem) (hHm ht.1.le)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTail _ hUpper
  filter_upwards [self_mem_nhdsWithin (a:=a) (s:=Ioo 0 a)] with s hs
  exact mul_nonneg (sub_nonneg.mpr hs.2.le) ENNReal.toReal_nonneg

end OMA.S_oeis_a228143


namespace OMA.S_oeis_a228143

/-- Coefficients after moving either regular endpoint to s=0. The endpoint
singularity is divided out in P(s) = A(s)/s before taking Picard iterates. -/
noncomputable def a228143_Pplus (α β s : ℝ) : ℝ :=
  (α-s)*(α-β-s)/(α-s+1/10)

noncomputable def a228143_Bplus (α s : ℝ) : ℝ :=
  let x := α-s
  (25*x^3-20*x^2+26*x+2)/(100*(x+1/10)^3)

noncomputable def a228143_Pminus (α β s : ℝ) : ℝ :=
  (-β-s)*(α-β-s)

noncomputable def a228143_Bminus (β s : ℝ) : ℝ :=
  3-(s+β)

theorem a228143_Pplus_pos (α β s : ℝ) (hα : 0<α) (hβ : β<0) (hs : 0≤s) (hsa : s<α) :
    0<a228143_Pplus α β s := by
  unfold a228143_Pplus
  exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)

theorem a228143_Pminus_pos (α β s : ℝ) (hα : 0<α) (hsb : s< -β) :
    0<a228143_Pminus α β s := by
  unfold a228143_Pminus
  exact mul_pos (by linarith) (by linarith)

theorem a228143_Bplus_pos (α s : ℝ) (hsa : s≤α) : 0<a228143_Bplus α s := by
  let x := α-s
  have hx : 0≤x := sub_nonneg.mpr hsa
  change 0<(25*x^3-20*x^2+26*x+2)/(100*(x+1/10)^3)
  apply div_pos _ (mul_pos (by norm_num) (pow_pos (by linarith) _))
  rw [show 25*x^3-20*x^2+26*x+2 = x*(25*(x-2/5)^2+22)+2 by ring]
  exact add_pos_of_nonneg_of_pos (mul_nonneg hx (by nlinarith [sq_nonneg (x-2/5)])) (by norm_num)

theorem a228143_Bminus_pos (β s : ℝ) (hsb : s≤ -β) : 0<a228143_Bminus β s := by
  unfold a228143_Bminus
  linarith

theorem a228143_Aplus_lower (α β s : ℝ) (hα : 0<α) (hβ : β<0)
    (hlo : α/2≤s) (hhi : s<α) :
    (α/2*(-β)/(α+1/10))*(α-s) ≤ s*a228143_Pplus α β s := by
  let x := α-s
  have hx : 0≤x := by dsimp [x]; linarith
  have hs : 0≤s := by linarith
  have hc : 0≤α/2*(-β) := mul_nonneg (by linarith) (by linarith)
  have hden : 0<x+1/10 := by linarith
  have hnum : α/2*(-β)≤s*(x-β) := by
    exact mul_le_mul hlo (by linarith) (by linarith) hs
  have hfrac : α/2*(-β)/(α+1/10)≤s*(x-β)/(x+1/10) := by
    calc
      _ ≤ α/2*(-β)/(x+1/10) := by
        apply div_le_div_of_nonneg_left hc hden
        dsimp [x]; linarith
      _ ≤ _ := div_le_div_of_nonneg_right hnum hden.le
  have h := mul_le_mul_of_nonneg_right hfrac hx
  calc
    _ ≤ (s*(x-β)/(x+1/10))*x := h
    _ = _ := by
      change (s*(x-β)/(x+1/10))*x = s*(x*(α-β-s)/(x+1/10))
      dsimp [x]
      ring

theorem a228143_Aminus_lower (α β s : ℝ) (hα : 0<α) (hβ : β<0)
    (hlo : (-β)/2≤s) (hhi : s< -β) :
    ((-β)/2*α)*(-β-s) ≤ s*a228143_Pminus α β s := by
  have h : ((-β)/2*α)≤s*(α-β-s) := by
    apply mul_le_mul hlo (by linarith) hα.le
    linarith
  calc
    _ ≤ (s*(α-β-s))*(-β-s) := mul_le_mul_of_nonneg_right h (by linarith)
    _ = _ := by unfold a228143_Pminus; ring

theorem a228143_Bplus_bounded (α s : ℝ) (hα : 0<α) (hs : 0≤s) (hsa : s≤α) :
    a228143_Bplus α s≤10*(25*α^3+26*α+2) := by
  let x := α-s
  have hx : 0≤x := sub_nonneg.mpr hsa
  have hxa : x≤α := by dsimp [x]; linarith
  have hn : 25*x^3-20*x^2+26*x+2 ≤ 25*α^3+26*α+2 := by
    have h3 := pow_le_pow_left₀ hx hxa 3
    nlinarith [sq_nonneg x]
  have hD₀ : (1:ℝ)/10≤100*(x+1/10)^3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/10)
      (show (1:ℝ)/10≤x+1/10 by linarith) 3
    nlinarith
  have hnum : 0≤25*α^3+26*α+2 := by
    have hα₃ := pow_nonneg hα.le 3
    nlinarith
  change (25*x^3-20*x^2+26*x+2)/(100*(x+1/10)^3)≤_
  calc
    _ ≤ (25*α^3+26*α+2)/(100*(x+1/10)^3) :=
      div_le_div_of_nonneg_right hn (by linarith)
    _ ≤ (25*α^3+26*α+2)/((1:ℝ)/10) :=
      div_le_div_of_nonneg_left hnum (by norm_num) hD₀
    _ = _ := by ring


end OMA.S_oeis_a228143


namespace OMA.S_oeis_a228143
open MeasureTheory Set Filter
open scoped ENNReal

structure A228143PositiveBranch (a : ℝ) (P B : ℝ → ℝ) where
  h : ℝ → ℝ
  j : ℝ → ℝ
  h_measurable : Measurable h
  h_integrable : IntegrableOn h (Ioc 0 a)
  h_one : h 0=1
  h_positive : ∀ s∈Ico 0 a, 1≤h s
  h_continuous : ContinuousOn h (Ico 0 a)
  j_continuous : ContinuousOn j (Icc 0 a)
  j_zero : j 0=0
  j_positive : 0<j a
  h_terminal : Tendsto (fun s => (a-s)*h s) (nhdsWithin a (Ioo 0 a)) (nhds 0)
  deriv : ∀ s∈Ioo 0 a, HasDerivAt h (j s/(s*P s)) s ∧ HasDerivAt j (B s*h s) s

theorem a228143_positiveBranch_of_coefficients
    (a : ℝ) (ha : 0<a) (P B : ℝ → ℝ)
    (hPm : Measurable P) (hBm : Measurable B)
    (hPc : ContinuousOn P (Icc 0 a)) (hBc : ContinuousOn B (Icc 0 a))
    (hPp : ∀ s∈Ico 0 a, 0<P s) (hBp : ∀ s∈Icc 0 a, 0<B s)
    (c : ℝ) (hc : 0<c) (hLinear : ∀ s∈Ico (a/2) a, c*(a-s)≤s*P s) :
    Nonempty (A228143PositiveBranch a P B) := by
  let AI : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal ((s*P s)⁻¹)
  let BE : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (B s)
  let H := a228143_picardLimit volume AI BE
  let J := a228143_picardFlux AI BE
  let h := fun s => (H s).toReal
  let j := fun s => (J s).toReal
  have hAIm : Measurable AI := by fun_prop
  have hBEm : Measurable BE := hBm.ennreal_ofReal
  have hHmon : Monotone H := a228143_picardLimit_monotone AI BE hAIm hBEm
  have hJmon : Monotone J := a228143_lowerIntegral_monotone volume _
  obtain ⟨v,hv,hvmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ha.le) hBc
  let D := B v
  have hD : 0<D := hBp v hv
  have hBupper (s : ℝ) (hs : s∈Icc 0 a) : BE s≤ENNReal.ofReal D :=
    ENNReal.ofReal_le_ofReal (hvmax hs)
  have hHlocal (s : ℝ) (hs : s∈Ico 0 a) : H s≠∞ := by
    obtain ⟨z,hz,hzmin⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hs.1) (hPc.mono (Icc_subset_Icc_right hs.2.le))
    have hpz := hPp z ⟨hz.1,hz.2.trans_lt hs.2⟩
    have hmajor (u : ℝ) (hu : u∈Ioc 0 s) : AI u≤ENNReal.ofReal ((P z)⁻¹/u) := by
      have pu := hPp u ⟨hu.1.le,hu.2.trans_lt hs.2⟩
      have hm : P z≤P u := hzmin ⟨hu.1.le,hu.2⟩
      apply ENNReal.ofReal_le_ofReal
      calc
        (u*P u)⁻¹ ≤ (u*P z)⁻¹ :=
          (inv_le_inv₀ (mul_pos hu.1 pu) (mul_pos hu.1 hpz)).mpr
            (mul_le_mul_of_nonneg_left hm hu.1.le)
        _ = _ := by rw [mul_inv_rev,div_eq_mul_inv]
    exact lt_top_iff_ne_top.mp (a228143_picardLimit_lt_top_volume AI BE s (P z)⁻¹ D
      (inv_nonneg.mpr hpz.le) hD.le hmajor
      (fun u hu => hBupper u ⟨hu.1.le,hu.2.trans hs.2.le⟩) s hs.1 le_rfl)
  have hJlocal (s : ℝ) (hs : s∈Ico 0 a) : J s≠∞ :=
    a228143_picardFlux_local_ne_top AI BE hAIm hBEm s (ENNReal.ofReal D)
      ENNReal.ofReal_ne_top (hHlocal s hs) (fun u hu => hBupper u ⟨hu.1.le,hu.2.trans hs.2.le⟩)
  let C := c⁻¹
  have hC : 0<C := inv_pos.mpr hc
  have hAupper (s : ℝ) (hs : s∈Ico (a/2) a) (hs0 : 0<s) :
      AI s≤ENNReal.ofReal C*ENNReal.ofReal ((a-s)⁻¹) := by
    have hsa : 0<a-s := sub_pos.mpr hs.2
    have hsP := mul_pos hs0 (hPp s ⟨hs0.le,hs.2⟩)
    rw [←ENNReal.ofReal_mul hC.le]
    apply ENNReal.ofReal_le_ofReal
    calc
      (s*P s)⁻¹ ≤ (c*(a-s))⁻¹ :=
        (inv_le_inv₀ hsP (mul_pos hc hsa)).mpr (hLinear s hs)
      _ = _ := by dsimp [C]; rw [mul_inv_rev,mul_comm]
  let b := max (a/2) (a-1/(2*(D*C+1)))
  have hcoef : 0< D*C+1 := by positivity
  have hW : 0<1/(2*(D*C+1)) := by positivity
  have hb : 0≤b := le_trans (by linarith : 0≤a/2) (le_max_left _ _)
  have hba : b<a := max_lt (by linarith) (by linarith)
  have hbmid : a/2≤b := le_max_left _ _
  have hSmall : D*C*(a-b)≤1/2 := by
    have hhl : a-1/(2*(D*C+1))≤b := le_max_right _ _
    have hd : a-b≤1/(2*(D*C+1)) := by linarith
    calc
      _ ≤ D*C*(1/(2*(D*C+1))) := mul_le_mul_of_nonneg_left hd (mul_nonneg hD.le hC.le)
      _ ≤ _ := by
        rw [mul_one_div]
        apply (div_le_iff₀ (show 0<2*(D*C+1) by positivity)).mpr
        ring_nf
        linarith
  let Jmax := ENNReal.ofReal (2*((J b).toReal+D*(H b).toReal*(a-b)))
  have hHb : H b≠∞ := hHlocal b ⟨hb,hba⟩
  have hJbound (s : ℝ) (hs : s∈Ioo b a) : J s≤Jmax := by
    apply a228143_picardFlux_absorb AI BE hAIm hBEm a b s hb hs.1.le hs.2 C D hC.le hD.le
    · intro t ht
      exact hAupper t ⟨hbmid.trans ht.1.le,ht.2.trans_lt hs.2⟩ (hb.trans_lt ht.1)
    · intro t ht
      exact hBupper t ⟨hb.trans ht.1.le,ht.2.trans hs.2.le⟩
    · exact hJlocal s ⟨hb.trans hs.1.le,hs.2⟩
    · exact hHb
    · exact hSmall
  have hHg : a228143_lowerIntegral volume H a≠∞ :=
    a228143_picardLimit_global_lintegral_ne_top AI BE hAIm hBEm a b hb hba.le
      (ENNReal.ofReal C) Jmax ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      (fun s hs => hAupper s ⟨hbmid.trans hs.1.le,hs.2⟩ (hb.trans_lt hs.1))
      hJbound hHb
  have hJct : ContinuousOn j (Icc 0 a) :=
    a228143_picardFlux_endpoint_continuous AI BE hAIm hBEm a ha.le (ENNReal.ofReal D)
      ENNReal.ofReal_ne_top (fun s hs => hBupper s ⟨hs.1.le,hs.2.le⟩)
      (fun s hs => hHlocal s ⟨hs.1.le,hs.2⟩) hHg
  have hHone (s : ℝ) : 1≤H s := by
    change 1≤a228143_picardLimit volume AI BE s
    rw [a228143_picardLimit_fixed volume AI BE hAIm hBEm s]
    exact le_self_add
  have hj0 : j 0=0 := by simp [j,J,a228143_picardFlux,a228143_lowerIntegral]
  have hh0 : h 0=1 := by
    change (a228143_picardLimit volume AI BE 0).toReal=1
    rw [a228143_picardLimit_fixed volume AI BE hAIm hBEm 0]
    simp [a228143_volterra,a228143_lowerIntegral]
  have hjp : 0<j a := by
    obtain ⟨z,hz,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ha.le) hBc
    have hzB : 0<B z := hBp z hz
    have hGfin : J a≠∞ := by
      apply ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hHg)
      change a228143_lowerIntegral volume (fun t => BE t*H t) a ≤ _
      unfold a228143_lowerIntegral
      rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:= (0:ℝ)) (b:=a))]
        with t ht
      exact mul_le_mul' (hBupper t ⟨ht.1.le,ht.2⟩) le_rfl
    have hlow : ENNReal.ofReal (B z)*ENNReal.ofReal a≤J a := by
      change _ ≤ a228143_lowerIntegral volume (fun t => BE t*H t) a
      unfold a228143_lowerIntegral
      calc
        _ = ∫⁻ _ in Ioc (0:ℝ) a, ENNReal.ofReal (B z) := by simp [Real.volume_Ioc]
        _ ≤ _ := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:= (0:ℝ)) (b:=a))]
            with t ht
          have hmin' : B z≤B t := hmin ⟨ht.1.le,ht.2⟩
          have := mul_le_mul' (ENNReal.ofReal_le_ofReal hmin') (hHone t)
          simpa only [mul_one] using this
    have hpos : 0<ENNReal.ofReal (B z)*ENNReal.ofReal a :=
      by rw [← ENNReal.ofReal_mul hzB.le]; exact ENNReal.ofReal_pos.mpr (mul_pos hzB ha)
    exact ENNReal.toReal_pos (ne_of_gt (hpos.trans_le hlow)) hGfin
  have hLocal (b0 : ℝ) (hb0 : b0∈Ico 0 a) :
      ContinuousOn h (Icc 0 b0) ∧ ContinuousOn j (Icc 0 b0) ∧
        (∀ s∈Ioo 0 b0, HasDerivAt h ((AI s).toReal*j s) s ∧
          HasDerivAt j ((BE s).toReal*h s) s) := by
    apply a228143_picardSystem_local AI BE hAIm hBEm b0 hb0.1 (ENNReal.ofReal D)
      ENNReal.ofReal_ne_top (hHlocal b0 hb0)
      (fun u hu => hBupper u ⟨hu.1.le,hu.2.trans hb0.2.le⟩)
      (fun _ _ => ENNReal.ofReal_ne_top)
    · have hcu : ContinuousOn (fun s => s*P s) (Ioo 0 b0) :=
        continuous_id.continuousOn.mul (hPc.mono (fun _ hs => ⟨hs.1.le,hs.2.le.trans hb0.2.le⟩))
      apply (hcu.inv₀ (fun s hs => (mul_pos hs.1 (hPp s ⟨hs.1.le,hs.2.trans hb0.2⟩)).ne')).congr
      intro s hs
      exact ENNReal.toReal_ofReal (inv_nonneg.mpr (mul_nonneg hs.1.le (hPp s ⟨hs.1.le,hs.2.trans hb0.2⟩).le))
    · apply (hBc.mono (fun _ hs => ⟨hs.1.le,hs.2.le.trans hb0.2.le⟩)).congr
      intro s hs
      exact ENNReal.toReal_ofReal (hBp s ⟨hs.1.le,hs.2.le.trans hb0.2.le⟩).le
  refine ⟨⟨h,j,hHmon.measurable.ennreal_toReal,?_,hh0,?_,?_,hJct,hj0,hjp,?_,?_⟩⟩
  · exact integrable_toReal_of_lintegral_ne_top hHmon.measurable.aemeasurable hHg
  · intro s hs
    change (1:ℝ)≤(H s).toReal
    have := ENNReal.toReal_mono (hHlocal s hs) (hHone s)
    simpa using this
  · intro s hs
    obtain ⟨b0,hb1,hb2⟩ := exists_between hs.2
    have hb0 : b0∈Ico 0 a := ⟨hs.1.trans hb1.le,hb2⟩
    have hsI : s∈Icc 0 b0 := ⟨hs.1,hb1.le⟩
    exact ((hLocal b0 hb0).1 s hsI).mono_of_mem_nhdsWithin
      (mem_of_superset (inter_mem (self_mem_nhdsWithin : Ico 0 a∈nhdsWithin s (Ico 0 a))
        (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb1)))
        (fun _ ht => ⟨ht.1.1,ht.2.le⟩))
  · exact a228143_picardLimit_endpoint_zero AI BE hAIm hBEm a ha.le
      (fun s hs => hHlocal s ⟨hs.1.le,hs.2⟩) hHg
  · intro s hs
    obtain ⟨b0,hb1,hb2⟩ := exists_between hs.2
    have hp := hPp s ⟨hs.1.le,hs.2⟩
    have hq := (hLocal b0 ⟨hs.1.le.trans hb1.le,hb2⟩).2.2 s ⟨hs.1,hb1⟩
    simpa only [AI,BE,ENNReal.toReal_ofReal (inv_nonneg.mpr (mul_nonneg hs.1.le hp.le)),
      ENNReal.toReal_ofReal (hBp s ⟨hs.1.le,hs.2.le⟩).le, div_eq_mul_inv,mul_comm (j s)] using hq

end OMA.S_oeis_a228143


namespace OMA.S_oeis_a228143
open Set

noncomputable def a228143_positiveBranchPlus (α β : ℝ) (hα : 0<α) (hβ : β<0) :
    A228143PositiveBranch α (a228143_Pplus α β) (a228143_Bplus α) := by
  apply Classical.choice
  refine a228143_positiveBranch_of_coefficients α hα _ _ ?_ ?_ ?_ ?_ ?_ ?_
    (α/2*(-β)/(α+1/10)) ?_ ?_
  · unfold a228143_Pplus; fun_prop
  · unfold a228143_Bplus; fun_prop
  · unfold a228143_Pplus
    change ContinuousOn ((fun s => (α-s)*(α-β-s))/(fun s => α-s+1/10)) (Icc 0 α)
    apply ContinuousOn.div (show Continuous (fun s => (α-s)*(α-β-s)) by fun_prop).continuousOn
      (show Continuous (fun s => α-s+1/10) by fun_prop).continuousOn
    intro s hs
    have h : s≤α := hs.2
    linarith
  · unfold a228143_Bplus
    change ContinuousOn ((fun s => 25*(α-s)^3-20*(α-s)^2+26*(α-s)+2)/
      (fun s => 100*(α-s+1/10)^3)) (Icc 0 α)
    apply ContinuousOn.div
      (show Continuous (fun s => 25*(α-s)^3-20*(α-s)^2+26*(α-s)+2) by fun_prop).continuousOn
      (show Continuous (fun s => 100*(α-s+1/10)^3) by fun_prop).continuousOn
    intro s hs
    have h : s≤α := hs.2
    have hpos : 0<α-s+1/10 := by linarith
    positivity
  · intro s hs
    exact a228143_Pplus_pos α β s hα hβ hs.1 hs.2
  · intro s hs
    exact a228143_Bplus_pos α s hs.2
  · exact div_pos (mul_pos (by linarith : 0<α/2) (neg_pos.mpr hβ)) (by linarith)
  · intro s hs
    exact a228143_Aplus_lower α β s hα hβ hs.1 hs.2

noncomputable def a228143_positiveBranchMinus (α β : ℝ) (hα : 0<α) (hβ : β<0) :
    A228143PositiveBranch (-β) (a228143_Pminus α β) (a228143_Bminus β) := by
  apply Classical.choice
  refine a228143_positiveBranch_of_coefficients (-β) (neg_pos.mpr hβ) _ _ ?_ ?_ ?_ ?_ ?_ ?_
    ((-β)/2*α) ?_ ?_
  · unfold a228143_Pminus; fun_prop
  · unfold a228143_Bminus; fun_prop
  · exact (show Continuous (a228143_Pminus α β) by unfold a228143_Pminus; fun_prop).continuousOn
  · exact (show Continuous (a228143_Bminus β) by unfold a228143_Bminus; fun_prop).continuousOn
  · intro s hs
    exact a228143_Pminus_pos α β s hα hs.2
  · intro s hs
    exact a228143_Bminus_pos β s hs.2
  · exact mul_pos (by linarith : 0<(-β)/2) hα
  · intro s hs
    exact a228143_Aminus_lower α β s hα hβ hs.1 hs.2

end OMA.S_oeis_a228143


namespace OMA.S_oeis_a228143
open MeasureTheory Set Filter

noncomputable def a228143_p (x : ℝ) : ℝ := x*(x^2-11*x-1)
noncomputable def a228143_p' (x : ℝ) : ℝ := 3*x^2-22*x-1
noncomputable def a228143_barrier (x : ℝ) : ℝ := (Real.sqrt (x+1/10))⁻¹
noncomputable def a228143_barrier' (x : ℝ) : ℝ := -((2*(Real.sqrt (x+1/10))^3)⁻¹)
noncomputable def a228143_barrier'' (x : ℝ) : ℝ := 3/(4*(Real.sqrt (x+1/10))^5)

lemma a228143_p_factor (α β x : ℝ) (hsum : α+β=11) (hprod : α*β= -1) :
    a228143_p x=x*(x-α)*(x-β) := by
  calc
    _ = x*(x^2-(α+β)*x+α*β) := by unfold a228143_p; rw [hsum,hprod]; ring
    _ = _ := by ring

lemma a228143_p_derivative (x : ℝ) : HasDerivAt a228143_p (a228143_p' x) x := by
  have h := (hasDerivAt_id x).mul
    (((hasDerivAt_id x).pow 2).sub ((hasDerivAt_id x).const_mul 11) |>.sub_const 1)
  convert h using 1 <;> try rfl
  simp [a228143_p'] <;> ring

lemma a228143_barrier_derivative (x : ℝ) (hx : -1/10<x) :
    HasDerivAt a228143_barrier (a228143_barrier' x) x := by
  have hx1 : 0<x+1/10 := by linarith
  let r := Real.sqrt (x+1/10)
  have hr : 0<r := Real.sqrt_pos.mpr hx1
  have hR := ((hasDerivAt_id x).add_const (1/10)).sqrt hx1.ne'
  have h := hR.inv hr.ne'
  change HasDerivAt (fun t => (Real.sqrt (t+1/10))⁻¹) (-((2*r^3)⁻¹)) x
  convert h using 1 <;> try rfl
  change -((2*r^3)⁻¹) = -(1/(2*r))/r^2
  field_simp
  <;> ring

lemma a228143_barrier_second_derivative (x : ℝ) (hx : -1/10<x) :
    HasDerivAt a228143_barrier' (a228143_barrier'' x) x := by
  have hx1 : 0<x+1/10 := by linarith
  let r := Real.sqrt (x+1/10)
  have hr : 0<r := Real.sqrt_pos.mpr hx1
  have hR := ((hasDerivAt_id x).add_const (1/10)).sqrt hx1.ne'
  have hpow := (hR.pow 3).const_mul 2
  have hne : 2*r^3≠0 := by positivity
  have h := (hpow.inv hne).neg
  change HasDerivAt (fun t => -((2*(Real.sqrt (t+1/10))^3)⁻¹)) (3/(4*r^5)) x
  convert h using 1 <;> try rfl
  change 3/(4*r^5) = - (-(2*(3*r^2*(1/(2*r))))/(2*r^3)^2)
  field_simp
  <;> ring

lemma a228143_barrier_equation (α x : ℝ) (hx : -1/10<x) :
    a228143_p x*a228143_barrier'' x+
      a228143_p' x*a228143_barrier' x+(x-3)*a228143_barrier x =
      a228143_Bplus α (α-x)/a228143_barrier x := by
  have hd : 0<x+1/10 := by linarith
  let r := Real.sqrt (x+1/10)
  have hr : 0<r := Real.sqrt_pos.mpr hd
  have hr2 : r^2=x+1/10 := Real.sq_sqrt hd.le
  have hshift : α-(α-x)=x := by ring
  unfold a228143_Bplus
  simp only [hshift]
  change a228143_p x*(3/(4*r^5))+a228143_p' x*(-((2*r^3)⁻¹))+(x-3)*r⁻¹ =
    ((25*x^3-20*x^2+26*x+2)/(100*(x+1/10)^3))/r⁻¹
  calc
    _ = (a228143_p x*(3/4)+a228143_p' x*(-1/2)*r^2+(x-3)*(r^2)^2)/r^5 := by
      field_simp
      <;> ring
    _ = ((25*x^3-20*x^2+26*x+2)/100)/r^5 := by
      rw [hr2]
      unfold a228143_p a228143_p'
      ring
    _ = _ := by
      rw [←hr2]
      field_simp
      <;> ring

lemma a228143_Aplus_identity (α β x : ℝ) (hx : -1/10<x)
    (hsum : α+β=11) (hprod : α*β= -1) :
    (α-x)*a228143_Pplus α β (α-x) =
      -a228143_p x*(a228143_barrier x)^2 := by
  have hd : 0<x+1/10 := by linarith
  have hshift : α-(α-x)=x := by ring
  have hshift' : α-β-(α-x)=x-β := by ring
  rw [a228143_p_factor α β x hsum hprod]
  unfold a228143_Pplus a228143_barrier
  rw [hshift,hshift',inv_pow,Real.sq_sqrt hd.le]
  ring

lemma a228143_Aminus_identity (α β x : ℝ)
    (hsum : α+β=11) (hprod : α*β= -1) :
    (x-β)*a228143_Pminus α β (x-β) = a228143_p x := by
  rw [a228143_p_factor α β x hsum hprod]
  unfold a228143_Pminus
  ring

end OMA.S_oeis_a228143


namespace OMA.S_oeis_a228143
open MeasureTheory Set Filter

noncomputable def a228143_wPlus (α β : ℝ) (S : A228143PositiveBranch α (a228143_Pplus α β) (a228143_Bplus α))
    (x : ℝ) : ℝ :=
  a228143_barrier x*S.h (α-x)

noncomputable def a228143_FPlus (α β : ℝ) (S : A228143PositiveBranch α (a228143_Pplus α β) (a228143_Bplus α))
    (x : ℝ) : ℝ :=
  a228143_p x*a228143_barrier' x*S.h (α-x)+S.j (α-x)/a228143_barrier x

noncomputable def a228143_wMinus (α β : ℝ) (S : A228143PositiveBranch (-β) (a228143_Pminus α β) (a228143_Bminus β))
    (x : ℝ) : ℝ :=
  S.h (x-β)

noncomputable def a228143_FMinus (α β : ℝ) (S : A228143PositiveBranch (-β) (a228143_Pminus α β) (a228143_Bminus β))
    (x : ℝ) : ℝ :=
  S.j (x-β)

lemma a228143_flux_deriv_scalar (px dp f df ddf w j B x : ℝ) (hp : px≠0) (hf : f≠0)
    (hbar : px*ddf+dp*df+(x-3)*f=B/f) :
    (dp*df+px*ddf)*w+(px*df)*(-(j/(-px*f^2)))+
      (-(B*w)*f-j*df)/f^2 = (3-x)*(f*w) := by
  calc
    _ = (dp*df+px*ddf-B/f)*w := by field_simp; ring
    _ = _ := by linear_combination w*hbar

lemma a228143_plus_chart_deriv (α β x : ℝ) (hα : 0<α) (hβ : β<0) (hx : x∈Ioo 0 α)
    (hsum : α+β=11) (hprod : α*β= -1)
    (S : A228143PositiveBranch α (a228143_Pplus α β) (a228143_Bplus α)) :
    HasDerivAt (a228143_wPlus α β S) (a228143_FPlus α β S x/a228143_p x) x ∧
      HasDerivAt (a228143_FPlus α β S) ((3-x)*a228143_wPlus α β S x) x := by
  let f := a228143_barrier
  let df := a228143_barrier'
  let ddf := a228143_barrier''
  let p := a228143_p
  let dp := a228143_p'
  let w := S.h (α-x)
  let j := S.j (α-x)
  let B := a228143_Bplus α (α-x)
  have hx' : -1/10<x := by linarith [hx.1]
  have hfpos : 0<f x := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hnp : p x≠0 := by
    unfold p
    rw [a228143_p_factor α β x hsum hprod]
    exact mul_ne_zero (mul_ne_zero hx.1.ne' (sub_ne_zero.mpr hx.2.ne))
      (sub_ne_zero.mpr (by linarith [hx.1]))
  have hd := S.deriv (α-x) ⟨sub_pos.mpr hx.2,by linarith [hx.1]⟩
  rw [a228143_Aplus_identity α β x hx' hsum hprod] at hd
  have hs' : HasDerivAt (fun t : ℝ => α-t) (-1) x :=
    (hasDerivAt_id x).const_sub α
  have hw' : HasDerivAt (fun t => S.h (α-t)) (-(j/(-p x*(f x)^2))) x := by
    simpa [Function.comp_def,j,p,f] using (hd.1.comp x hs')
  have hj' : HasDerivAt (fun t => S.j (α-t)) (-(B*w)) x := by
    simpa [Function.comp_def,B,w] using (hd.2.comp x hs')
  have hf := a228143_barrier_derivative x hx'
  have hdf := a228143_barrier_second_derivative x hx'
  have hp := a228143_p_derivative x
  constructor
  · have h := hf.mul hw'
    convert h using 1 <;> try rfl
    change (p x*df x*w+j/f x)/p x = df x*w+f x*(-(j/(-p x*(f x)^2)))
    field_simp [hnp,hfpos.ne']
    <;> ring
  · have h := ((hp.mul hdf).mul hw').add (hj'.div hf hfpos.ne')
    convert h using 1 <;> try rfl
    change (3-x)*(f x*w) =
      (dp x*df x+p x*ddf x)*w+(p x*df x)*(-(j/(-p x*(f x)^2)))+
        (-(B*w)*f x-j*df x)/(f x)^2
    symm
    exact a228143_flux_deriv_scalar (p x) (dp x) (f x) (df x) (ddf x) w j B x hnp hfpos.ne'
      (a228143_barrier_equation α x hx')

lemma a228143_minus_chart_deriv (α β x : ℝ) (hx : x∈Ioo β 0)
    (hsum : α+β=11) (hprod : α*β= -1)
    (S : A228143PositiveBranch (-β) (a228143_Pminus α β) (a228143_Bminus β)) :
    HasDerivAt (a228143_wMinus α β S) (a228143_FMinus α β S x/a228143_p x) x ∧
      HasDerivAt (a228143_FMinus α β S) ((3-x)*a228143_wMinus α β S x) x := by
  have hd := S.deriv (x-β) ⟨sub_pos.mpr hx.1,by linarith [hx.2]⟩
  rw [a228143_Aminus_identity α β x hsum hprod] at hd
  have hs' : HasDerivAt (fun t : ℝ => t-β) 1 x := (hasDerivAt_id x).sub_const β
  constructor
  · change HasDerivAt (fun t => S.h (t-β)) (S.j (x-β)/a228143_p x) x
    simpa [Function.comp_def] using (hd.1.comp x hs')
  · have hB : a228143_Bminus β (x-β)=3-x := by unfold a228143_Bminus; ring
    change HasDerivAt (fun t => S.j (t-β)) ((3-x)*S.h (x-β)) x
    simpa [Function.comp_def,hB] using (hd.2.comp x hs')

end OMA.S_oeis_a228143


namespace OMA.S_oeis_a228143
open MeasureTheory Set Filter

lemma a228143_weak_interval (l r : ℝ) (hlr : l≤r)
    (w F G q dq ddq : ℝ → ℝ)
    (hIw : IntervalIntegrable w volume l r)
    (hFc : ContinuousOn F (Icc l r)) (hGc : ContinuousOn G (Icc l r))
    (hG : ∀ x, G x=a228143_p x*w x)
    (hFd : ∀ x∈Ioo l r, HasDerivAt F ((3-x)*w x) x)
    (hGd : ∀ x∈Ioo l r, HasDerivAt G (a228143_p' x*w x+F x) x)
    (hq : ∀ x, HasDerivAt q (dq x) x) (hdq : ∀ x, HasDerivAt dq (ddq x) x)
    (hddqc : Continuous ddq) :
    (∫ x in l..r, (a228143_p' x*dq x+a228143_p x*ddq x+(x-3)*q x)*w x) =
      G r*dq r-G l*dq l-(F r*q r-F l*q l) := by
  let dF : ℝ → ℝ := fun x => (3-x)*w x
  let dG : ℝ → ℝ := fun x => a228143_p' x*w x+F x
  have hqc : Continuous q := continuous_iff_continuousAt.mpr (fun x => (hq x).continuousAt)
  have hdqc : Continuous dq := continuous_iff_continuousAt.mpr (fun x => (hdq x).continuousAt)
  have h3 : Continuous (fun x : ℝ => 3-x) := by fun_prop
  have hpc : Continuous a228143_p' := by unfold a228143_p'; fun_prop
  have hFc' : ContinuousOn F (uIcc l r) := by simpa only [uIcc_of_le hlr] using hFc
  have hGc' : ContinuousOn G (uIcc l r) := by simpa only [uIcc_of_le hlr] using hGc
  have hIdF : IntervalIntegrable dF volume l r := hIw.continuousOn_mul h3.continuousOn
  have hIdG : IntervalIntegrable dG volume l r :=
    (hIw.continuousOn_mul hpc.continuousOn).add hFc'.intervalIntegrable
  have hI1 : IntervalIntegrable (fun x => dG x*dq x+G x*ddq x) volume l r :=
    (hIdG.mul_continuousOn hdqc.continuousOn).add
      (hddqc.continuousOn.intervalIntegrable.continuousOn_mul hGc')
  have hI2 : IntervalIntegrable (fun x => dF x*q x+F x*dq x) volume l r :=
    (hIdF.mul_continuousOn hqc.continuousOn).add
      (hdqc.continuousOn.intervalIntegrable.continuousOn_mul hFc')
  have h1 := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt hGc'
    hdqc.continuousOn
    (fun x hx => hGd x (by simpa [min_eq_left hlr,max_eq_right hlr] using hx))
    (fun x _ => hdq x) hIdG hddqc.continuousOn.intervalIntegrable
  have h2 := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt hFc'
    hqc.continuousOn
    (fun x hx => hFd x (by simpa [min_eq_left hlr,max_eq_right hlr] using hx))
    (fun x _ => hq x) hIdF hdqc.continuousOn.intervalIntegrable
  calc
    _ = ∫ x in l..r, (dG x*dq x+G x*ddq x)-(dF x*q x+F x*dq x) := by
      congr 1
      ext x
      rw [hG x]
      unfold dG dF
      ring
    _ = _ := by rw [intervalIntegral.integral_sub hI1 hI2,h1,h2]

end OMA.S_oeis_a228143


namespace OMA.S_oeis_a228143
open MeasureTheory Set Filter

lemma a228143_left_continuous_closed
    (f : ℝ → ℝ) (l r : ℝ) (hlr : l<r) (h : ContinuousWithinAt f (Ioo l r) l) :
    ContinuousWithinAt f (Icc l r) l := by
  apply h.insert.mono_of_mem_nhdsWithin
  have hm : Icc l r ∩ Iio r ∈ nhdsWithin l (Icc l r) :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlr))
  apply mem_of_superset hm
  intro x hx
  rcases eq_or_lt_of_le hx.1.1 with he | hlt
  · exact Or.inl he.symm
  · exact Or.inr ⟨hlt,hx.2⟩

lemma a228143_right_continuous_closed
    (f : ℝ → ℝ) (l r : ℝ) (hlr : l<r) (h : ContinuousWithinAt f (Ioo l r) r) :
    ContinuousWithinAt f (Icc l r) r := by
  apply h.insert.mono_of_mem_nhdsWithin
  have hm : Icc l r ∩ Ioi l ∈ nhdsWithin r (Icc l r) :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlr))
  apply mem_of_superset hm
  intro x hx
  rcases eq_or_lt_of_le hx.1.2 with he | hlt
  · exact Or.inl he
  · exact Or.inr ⟨hx.2,hlt⟩

lemma a228143_chart_tendstoWithin
    (f : ℝ → ℝ) (hf : Continuous f) (x : ℝ) (s t : Set ℝ) (hmap : MapsTo f s t) :
    Tendsto f (nhdsWithin x s) (nhdsWithin (f x) t) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨(hf.continuousAt.continuousWithinAt : ContinuousWithinAt f s x).tendsto,
      mem_of_superset self_mem_nhdsWithin hmap⟩

lemma a228143_xhPlus_cont (α β : ℝ) (hα : 0<α)
    (S : A228143PositiveBranch α (a228143_Pplus α β) (a228143_Bplus α)) :
    ContinuousOn (fun x => x*S.h (α-x)) (Icc 0 α) := by
  let f : ℝ → ℝ := fun x => x*S.h (α-x)
  let g : ℝ → ℝ := fun x => α-x
  have hg : Continuous g := by fun_prop
  have hmap : MapsTo g (Ioo 0 α) (Ioo 0 α) := by
    intro x hx
    exact ⟨sub_pos.mpr hx.2,by dsimp [g]; linarith [hx.1]⟩
  have h0 : ContinuousWithinAt f (Icc 0 α) 0 := by
    apply a228143_left_continuous_closed f 0 α hα
    have h := a228143_chart_tendstoWithin g hg 0 (Ioo 0 α) (Ioo 0 α) hmap
    have h' : g 0=α := by simp [g]
    rw [h'] at h
    have hlim := S.h_terminal.comp h
    have hfzero : f 0=0 := by simp [f]
    change Tendsto f (nhdsWithin 0 (Ioo 0 α)) (nhds (f 0))
    rw [hfzero]
    convert hlim using 1
    ext x
    simp only [Function.comp_apply,f,g]
    ring
  have hmap' : MapsTo g (Ioc 0 α) (Ico 0 α) := by
    intro x hx
    exact ⟨sub_nonneg.mpr hx.2,by dsimp [g]; linarith [hx.1]⟩
  have hc : ContinuousOn f (Ioc 0 α) :=
    continuous_id.continuousOn.mul (S.h_continuous.comp hg.continuousOn hmap')
  intro x hx
  rcases eq_or_lt_of_le hx.1 with he | hlt
  · simpa only [← he] using h0
  · apply (hc x ⟨hlt,hx.2⟩).mono_of_mem_nhdsWithin
    have hm : Icc 0 α ∩ Ioi 0 ∈ nhdsWithin x (Icc 0 α) :=
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlt))
    exact mem_of_superset hm (fun _ ht => ⟨ht.2,ht.1.2⟩)

lemma a228143_xhMinus_cont (α β : ℝ) (hβ : β<0)
    (S : A228143PositiveBranch (-β) (a228143_Pminus α β) (a228143_Bminus β)) :
    ContinuousOn (fun x => x*S.h (x-β)) (Icc β 0) := by
  let f : ℝ → ℝ := fun x => x*S.h (x-β)
  let g : ℝ → ℝ := fun x => x-β
  have hg : Continuous g := by fun_prop
  have hmap : MapsTo g (Ioo β 0) (Ioo 0 (-β)) := by
    intro x hx
    exact ⟨sub_pos.mpr hx.1,by dsimp [g]; linarith [hx.2]⟩
  have h0 : ContinuousWithinAt f (Icc β 0) 0 := by
    apply a228143_right_continuous_closed f β 0 hβ
    have h := a228143_chart_tendstoWithin g hg 0 (Ioo β 0) (Ioo 0 (-β)) hmap
    have h' : g 0= -β := by simp [g]
    rw [h'] at h
    have hlim := (S.h_terminal.comp h).neg
    rw [neg_zero] at hlim
    have hfzero : f 0=0 := by simp [f]
    change Tendsto f (nhdsWithin 0 (Ioo β 0)) (nhds (f 0))
    rw [hfzero]
    convert hlim using 1
    ext x
    simp only [Function.comp_apply,f,g]
    ring
  have hmap' : MapsTo g (Ico β 0) (Ico 0 (-β)) := by
    intro x hx
    exact ⟨sub_nonneg.mpr hx.1,by dsimp [g]; linarith [hx.2]⟩
  have hc : ContinuousOn f (Ico β 0) :=
    continuous_id.continuousOn.mul (S.h_continuous.comp hg.continuousOn hmap')
  intro x hx
  rcases eq_or_lt_of_le hx.2 with he | hlt
  · simpa only [he] using h0
  · apply (hc x ⟨hx.1,hlt⟩).mono_of_mem_nhdsWithin
    have hm : Icc β 0 ∩ Iio 0 ∈ nhdsWithin x (Icc β 0) :=
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt))
    exact mem_of_superset hm (fun _ ht => ⟨ht.1.1,ht.2⟩)

end OMA.S_oeis_a228143


namespace OMA.S_oeis_a228143
open MeasureTheory Set Filter

structure A228143GoodChart (l r : ℝ) where
  w : ℝ → ℝ
  F : ℝ → ℝ
  w_measurable : Measurable w
  w_positive : ∀ x∈Ioo l r, 0<w x
  w_integrable : IntervalIntegrable w volume l r
  F_continuous : ContinuousOn F (Icc l r)
  G_continuous : ContinuousOn (fun x => a228143_p x*w x) (Icc l r)
  ode : ∀ x∈Ioo l r, HasDerivAt w (F x/a228143_p x) x ∧
    HasDerivAt F ((3-x)*w x) x

noncomputable def a228143_plusChart (α β : ℝ) (hα : 0<α) (hβ : β<0)
    (hsum : α+β=11) (hprod : α*β= -1)
    (S : A228143PositiveBranch α (a228143_Pplus α β) (a228143_Bplus α)) :
    A228143GoodChart 0 α := by
  let f := a228143_barrier
  let f1 := a228143_barrier'
  let w := a228143_wPlus α β S
  let F := a228143_FPlus α β S
  let g : ℝ → ℝ := fun x => α-x
  let xh : ℝ → ℝ := fun x => x*S.h (α-x)
  let Q : ℝ → ℝ := fun x => x^2-11*x-1
  have hQ : Continuous Q := by fun_prop
  have hg : Continuous g := by fun_prop
  have hfm : Measurable f := by unfold f a228143_barrier; fun_prop
  have hfc : ContinuousOn f (Icc 0 α) := by
    intro x hx
    exact (a228143_barrier_derivative x (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hf1c : ContinuousOn f1 (Icc 0 α) := by
    intro x hx
    exact (a228143_barrier_second_derivative x (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hfpos (x : ℝ) (hx : x∈Icc 0 α) : 0<f x :=
    inv_pos.mpr (Real.sqrt_pos.mpr (by linarith [hx.1]))
  have hJc : ContinuousOn (fun x => S.j (α-x)) (Icc 0 α) := by
    apply S.j_continuous.comp hg.continuousOn
    intro x hx
    exact ⟨sub_nonneg.mpr hx.2,by dsimp [g]; linarith [hx.1]⟩
  have hX : ContinuousOn xh (Icc 0 α) := a228143_xhPlus_cont α β hα S
  have hb : ContinuousOn f (uIcc 0 α) := by simpa only [uIcc_of_le hα.le] using hfc
  have hWint : IntervalIntegrable (fun x => S.h (α-x)) volume 0 α := by
    have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le hα.le).mpr S.h_integrable
    simpa only [sub_zero,sub_self] using (h.comp_sub_left α).symm
  refine ⟨w,F,?_,?_,?_,?_,?_, fun t ht => a228143_plus_chart_deriv α β t hα hβ ht hsum hprod S⟩
  · exact hfm.mul (S.h_measurable.comp hg.measurable)
  · intro x hx
    exact mul_pos (hfpos x ⟨hx.1.le,hx.2.le⟩) ((by norm_num : (0:ℝ)<1).trans_le
      (S.h_positive (α-x) ⟨(sub_pos.mpr hx.2).le,by linarith [hx.1]⟩))
  · exact hWint.continuousOn_mul hb
  · have hD : ContinuousOn (fun x => S.j (α-x)/f x) (Icc 0 α) := by
      apply hJc.div hfc
      intro x hx
      exact (hfpos x hx).ne'
    apply (((hQ.continuousOn.mul hf1c).mul hX).add hD).congr
    intro x hx
    change a228143_p x*f1 x*S.h (α-x)+S.j (α-x)/f x =
      Q x*f1 x*xh x+S.j (α-x)/f x
    unfold Q a228143_p xh
    ring
  · apply ((hQ.continuousOn.mul hfc).mul hX).congr
    intro x hx
    change a228143_p x*(f x*S.h (α-x)) = Q x*f x*xh x
    unfold Q a228143_p xh
    ring

noncomputable def a228143_minusChart (α β : ℝ) (hβ : β<0)
    (hsum : α+β=11) (hprod : α*β= -1)
    (S : A228143PositiveBranch (-β) (a228143_Pminus α β) (a228143_Bminus β)) :
    A228143GoodChart β 0 := by
  let w := a228143_wMinus α β S
  let F := a228143_FMinus α β S
  let g : ℝ → ℝ := fun x => x-β
  let xh : ℝ → ℝ := fun x => x*S.h (x-β)
  let Q : ℝ → ℝ := fun x => x^2-11*x-1
  have hg : Continuous g := by fun_prop
  have hQ : Continuous Q := by fun_prop
  have hxhc : ContinuousOn xh (Icc β 0) := a228143_xhMinus_cont α β hβ S
  refine ⟨w,F,S.h_measurable.comp hg.measurable,?_,?_,?_,?_,
    fun t ht => a228143_minus_chart_deriv α β t ht hsum hprod S⟩
  · intro x hx
    exact (by norm_num : (0:ℝ)<1).trans_le
      (S.h_positive (x-β) ⟨(sub_pos.mpr hx.1).le,by linarith [hx.2]⟩)
  · have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le (neg_nonneg.mpr hβ.le)).mpr
      S.h_integrable
    change IntervalIntegrable (fun x => S.h (x-β)) volume β 0
    simpa only [zero_add,neg_add_cancel] using h.comp_sub_right β
  · apply S.j_continuous.comp hg.continuousOn
    intro x hx
    exact ⟨sub_nonneg.mpr hx.1,by dsimp [g]; linarith [hx.2]⟩
  · apply (hQ.continuousOn.mul hxhc).congr
    intro x hx
    change a228143_p x*S.h (x-β) = Q x*xh x
    unfold a228143_p Q xh
    ring

lemma a228143_chart_weak {l r : ℝ} (C : A228143GoodChart l r) (hlr : l≤r)
    (hp : ∀ x∈Ioo l r, a228143_p x≠0)
    (q dq ddq : ℝ → ℝ)
    (hq : ∀ x, HasDerivAt q (dq x) x) (hdq : ∀ x, HasDerivAt dq (ddq x) x)
    (hddqc : Continuous ddq) :
    (∫ x in l..r, (a228143_p' x*dq x+a228143_p x*ddq x+(x-3)*q x)*C.w x) =
      (a228143_p r*C.w r)*dq r-(a228143_p l*C.w l)*dq l-
        (C.F r*q r-C.F l*q l) := by
  apply a228143_weak_interval l r hlr C.w C.F (fun x => a228143_p x*C.w x) q dq ddq
    C.w_integrable C.F_continuous C.G_continuous (fun _ => rfl)
    (fun x hx => (C.ode x hx).2) _ hq hdq hddqc
  intro x hx
  convert (a228143_p_derivative x).mul (C.ode x hx).1 using 1 <;> try rfl
  have he : a228143_p x*(C.F x/a228143_p x)=C.F x := by
    rw [mul_comm,div_mul_cancel₀ _ (hp x hx)]
  rw [he]

end OMA.S_oeis_a228143


namespace OMA.S_oeis_a228143
open MeasureTheory Set Filter
open scoped ENNReal

noncomputable def a228143_splice (β α cL cR : ℝ) (wL wR : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Ioo β 0).indicator (fun t => cL*wL t) x+
  (Ioo 0 α).indicator (fun t => cR*wR t) x

lemma a228143_splice_integral (β α : ℝ) (hβ : β≤0) (hα : 0≤α)
    (cL cR : ℝ) (wL wR q : ℝ → ℝ)
    (hL : IntervalIntegrable wL volume β 0) (hR : IntervalIntegrable wR volume 0 α)
    (hq : Continuous q) :
    Integrable (fun x => q x*a228143_splice β α cL cR wL wR x) ∧
      (∫ x, q x*a228143_splice β α cL cR wL wR x) =
        cL*(∫ x in β..0, q x*wL x)+cR*(∫ x in 0..α, q x*wR x) := by
  let fL : ℝ → ℝ := (Ioo β 0).indicator (fun x => cL*(q x*wL x))
  let fR : ℝ → ℝ := (Ioo 0 α).indicator (fun x => cR*(q x*wR x))
  have hX : (fun x => q x*a228143_splice β α cL cR wL wR x) = fun x => fL x+fR x := by
    ext x
    unfold a228143_splice fL fR
    by_cases hl : x∈Ioo β 0 <;> by_cases hr : x∈Ioo 0 α <;>
      simp [hl,hr,indicator_of_mem,indicator_of_notMem] <;> ring
  have hFL : Integrable fL := by
    apply (integrable_indicator_iff measurableSet_Ioo).mpr
    unfold IntegrableOn
    rw [restrict_Ioo_eq_restrict_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hβ).mp
      ((hL.continuousOn_mul hq.continuousOn).const_mul cL)
  have hFR : Integrable fR := by
    apply (integrable_indicator_iff measurableSet_Ioo).mpr
    unfold IntegrableOn
    rw [restrict_Ioo_eq_restrict_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hα).mp
      ((hR.continuousOn_mul hq.continuousOn).const_mul cR)
  rw [hX]
  refine ⟨hFL.add hFR,?_⟩
  rw [integral_add hFL hFR]
  have hIL : (∫ x, fL x)=cL*(∫ x in β..0,q x*wL x) := by
    unfold fL
    rw [integral_indicator measurableSet_Ioo, restrict_Ioo_eq_restrict_Ioc,
      integral_const_mul,intervalIntegral.integral_of_le hβ]
  have hIR : (∫ x, fR x)=cR*(∫ x in 0..α,q x*wR x) := by
    unfold fR
    rw [integral_indicator measurableSet_Ioo, restrict_Ioo_eq_restrict_Ioc,
      integral_const_mul,intervalIntegral.integral_of_le hα]
  rw [hIL,hIR]

lemma a228143_density_annihilates (α β : ℝ) (hα : 0<α) (hβ : β<0)
    (hsum : α+β=11) (hprod : α*β= -1) :
    ∃ w : ℝ → ℝ, Measurable w ∧ (∀ x, 0≤w x) ∧ 0<(∫ x, w x) ∧
      (∀ q : ℝ → ℝ, Continuous q → Integrable (fun x => q x*w x)) ∧
      ∀ q dq ddq : ℝ → ℝ, (∀ x, HasDerivAt q (dq x) x) →
        (∀ x, HasDerivAt dq (ddq x) x) → Continuous ddq →
        (∫ x, (a228143_p' x*dq x+a228143_p x*ddq x+(x-3)*q x)*w x)=0 := by
  let Splus := a228143_positiveBranchPlus α β hα hβ
  let Sminus := a228143_positiveBranchMinus α β hα hβ
  let L := a228143_minusChart α β hβ hsum hprod Sminus
  let R := a228143_plusChart α β hα hβ hsum hprod Splus
  let cL := R.F 0
  let cR := L.F 0
  let w := a228143_splice β α cL cR L.w R.w
  have hpr : a228143_p α=0 := by rw [a228143_p_factor α β α hsum hprod,sub_self]; ring
  have hpl : a228143_p β=0 := by rw [a228143_p_factor α β β hsum hprod,sub_self]; ring
  have hpz : a228143_p 0=0 := by simp [a228143_p]
  have hL0 : L.F β=0 := by
    change Sminus.j (β-β)=0
    rw [sub_self,Sminus.j_zero]
  have hR0 : R.F α=0 := by
    change a228143_p α*a228143_barrier' α*Splus.h (α-α) +
      Splus.j (α-α)/a228143_barrier α=0
    rw [hpr,sub_self,Splus.j_zero]
    simp
  have hcL : 0<cL := by
    change 0<a228143_p 0*a228143_barrier' 0*Splus.h (α-0)+
      Splus.j (α-0)/a228143_barrier 0
    simp only [hpz,zero_mul,zero_add,sub_zero]
    exact div_pos Splus.j_positive
      (inv_pos.mpr (Real.sqrt_pos.mpr (show 0<(0:ℝ)+1/10 by norm_num)))
  have hcR : 0<cR := by
    change 0<Sminus.j (0-β)
    simpa only [zero_sub] using Sminus.j_positive
  have hwm : Measurable w :=
    ((measurable_const.mul L.w_measurable).indicator measurableSet_Ioo).add
      ((measurable_const.mul R.w_measurable).indicator measurableSet_Ioo)
  have hwp (x : ℝ) : 0≤w x := by
    unfold w a228143_splice
    have hL : 0≤(Ioo β 0).indicator (fun t => cL*L.w t) x := by
      by_cases hx : x∈Ioo β 0
      · simp only [indicator_of_mem hx]
        exact (mul_pos hcL (L.w_positive x hx)).le
      · simp [hx]
    have hR : 0≤(Ioo 0 α).indicator (fun t => cR*R.w t) x := by
      by_cases hx : x∈Ioo 0 α
      · simp only [indicator_of_mem hx]
        exact (mul_pos hcR (R.w_positive x hx)).le
      · simp [hx]
    exact add_nonneg hL hR
  have hI (q : ℝ → ℝ) (hq : Continuous q) := a228143_splice_integral β α hβ.le hα.le
    cL cR L.w R.w q L.w_integrable R.w_integrable hq
  have hIw : Integrable w := by
    simpa only [one_mul] using (hI (fun _ => 1) continuous_const).1
  have hmass : 0<(∫ x, w x) := by
    apply (integral_pos_iff_support_of_nonneg hwp hIw).mpr
    have hsub : Ioo β 0⊆Function.support w := by
      intro x hx
      apply ne_of_gt
      have hnon : x∉Ioo 0 α := fun hz => (not_lt_of_ge hx.2.le) hz.1
      change 0<(Ioo β 0).indicator (fun t => cL*L.w t) x+
        (Ioo 0 α).indicator (fun t => cR*R.w t) x
      simp only [indicator_of_mem hx,indicator_of_notMem hnon,add_zero]
      exact mul_pos hcL (L.w_positive x hx)
    apply lt_of_lt_of_le _ (measure_mono hsub)
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hβ)
  refine ⟨w,hwm,hwp,hmass,fun q hq => (hI q hq).1,?_⟩
  intro q dq ddq hq hdq hddqc
  have hqc : Continuous q := continuous_iff_continuousAt.mpr (fun x => (hq x).continuousAt)
  have hdqc : Continuous dq := continuous_iff_continuousAt.mpr (fun x => (hdq x).continuousAt)
  have hpc : Continuous a228143_p := by unfold a228143_p; fun_prop
  have hpc' : Continuous a228143_p' := by unfold a228143_p'; fun_prop
  have hv : Continuous (fun x => a228143_p' x*dq x+a228143_p x*ddq x+(x-3)*q x) := by fun_prop
  have hL' (x : ℝ) (hx : x∈Ioo β 0) : a228143_p x≠0 := by
    rw [a228143_p_factor α β x hsum hprod]
    exact mul_ne_zero (mul_ne_zero hx.2.ne (sub_ne_zero.mpr (by linarith [hx.2])))
      (sub_ne_zero.mpr hx.1.ne')
  have hR' (x : ℝ) (hx : x∈Ioo 0 α) : a228143_p x≠0 := by
    rw [a228143_p_factor α β x hsum hprod]
    exact mul_ne_zero (mul_ne_zero hx.1.ne' (sub_ne_zero.mpr hx.2.ne))
      (sub_ne_zero.mpr (by linarith [hx.1]))
  have hLeq := a228143_chart_weak L hβ.le hL' q dq ddq hq hdq hddqc
  have hReq := a228143_chart_weak R hα.le hR' q dq ddq hq hdq hddqc
  rw [(hI _ hv).2,hLeq,hReq,hpl,hpz,hpr,hL0,hR0]
  change R.F 0*(0*L.w 0*dq 0-0*L.w β*dq β-(L.F 0*q 0-0*q β))+
    L.F 0*(0*R.w α*dq α-0*R.w 0*dq 0-(0*q α-R.F 0*q 0))=0
  ring

end OMA.S_oeis_a228143


namespace OMA.S_oeis_a228143
open MeasureTheory Filter
open scoped ENNReal

/-- A nonnegative Lebesgue density whose moments obey the right normalization
gives an actual atomless probability measure, not just a Gram inequality. -/
theorem a228143_moment_measure_of_density
    (a : ℕ → ℝ) (w : ℝ → ℝ)
    (hw : Measurable w) (hwpos : ∀ x, 0≤w x)
    (hwint : Integrable w) (hmass : 0 < ∫ x, w x)
    (hm : ∀ n : ℕ, Integrable (fun x : ℝ => x^n*w x) ∧
      (∫ x : ℝ, x^n*w x) = a n * (∫ x : ℝ, w x)) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧
      ∀ n : ℕ, Integrable (fun x : ℝ => x^n) μ ∧ (∫ x : ℝ, x^n ∂μ)=a n := by
  let M : ℝ := ∫ x, w x
  let v : ℝ → ℝ := fun x => M⁻¹*w x
  let g : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (v x)
  let μ := volume.withDensity g
  have hM : 0<M := hmass
  have hv : Measurable v := measurable_const.mul hw
  have hvpos (x : ℝ) : 0≤v x := mul_nonneg (inv_nonneg.mpr hM.le) (hwpos x)
  have hvint : Integrable v := hwint.const_mul M⁻¹
  have hv1 : (∫ x, v x)=1 := by
    change (∫ x, M⁻¹*w x)=1
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hM.ne'
  have hg : Measurable g := hv.ennreal_ofReal
  have hgfinite : ∀ᵐ x ∂volume, g x < ∞ :=
    Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  have hgreal (x : ℝ) : (g x).toReal=v x :=
    ENNReal.toReal_ofReal (hvpos x)
  have hP : IsProbabilityMeasure μ := by
    constructor
    change (volume.withDensity g) Set.univ = 1
    rw [withDensity_apply g MeasurableSet.univ, Measure.restrict_univ]
    change (∫⁻ x, ENNReal.ofReal (v x))=1
    rw [← ofReal_integral_eq_lintegral_ofReal hvint (Eventually.of_forall hvpos),
      hv1, ENNReal.ofReal_one]
  have hN : NullSingletonClass μ := by
    unfold μ
    infer_instance
  refine ⟨μ,hP,hN,?_⟩
  intro n
  have ht (x : ℝ) : v x * x^n=M⁻¹*(x^n*w x) := by
    change M⁻¹*w x*x^n=_
    ring
  constructor
  · change Integrable (fun x : ℝ => x^n) (volume.withDensity g)
    rw [integrable_withDensity_iff_integrable_smul' hg hgfinite]
    simpa only [hgreal,smul_eq_mul,ht] using ((hm n).1).const_mul M⁻¹
  · change (∫ x : ℝ, x^n ∂volume.withDensity g)=_
    rw [integral_withDensity_eq_integral_toReal_smul hg hgfinite]
    simp only [hgreal,smul_eq_mul,ht,integral_const_mul,(hm n).2]
    calc
      _ = a n * (M⁻¹*M) := by change M⁻¹*(a n * M)=_; ring
      _ = _ := by rw [inv_mul_cancel₀ hM.ne',mul_one]


end OMA.S_oeis_a228143


namespace OMA.S_oeis_a228143
open MeasureTheory Set Filter

lemma a228143_monomial_action (n : ℕ) (x : ℝ) :
    a228143_p' x*((n:ℝ)*x^(n-1))+
      a228143_p x*((n:ℝ)*((n-1:ℕ):ℝ)*x^(n-2))+(x-3)*x^n =
        ((n:ℝ)+1)^2*x^(n+1)-(11*(n:ℝ)*((n:ℝ)+1)+3)*x^n-
          (n:ℝ)^2*x^(n-1) := by
  cases n with
  | zero => simp [a228143_p,a228143_p'] <;> ring
  | succ n =>
    cases n with
    | zero => simp [a228143_p,a228143_p'] <;> ring
    | succ k =>
      simp [a228143_p,a228143_p',Nat.cast_succ,pow_succ] <;> ring

lemma a228143_deriv_monomial (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => t^n) ((n:ℝ)*x^(n-1)) x := by
  convert (hasDerivAt_id x).pow n using 1 <;> try rfl
  simp

lemma a228143_second_deriv_monomial (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (n:ℝ)*t^(n-1)) ((n:ℝ)*((n-1:ℕ):ℝ)*x^(n-2)) x := by
  convert (a228143_deriv_monomial (n-1) x).const_mul (n:ℝ) using 1 <;> try rfl
  rw [show n-1-1=n-2 by omega]
  ring

theorem a228143_atomless_of_apery_recurrence
    (a : ℕ → ℝ) (ha0 : a 0=1) (ha1 : a 1=3)
    (haRec : ∀ n : ℕ, 1≤n →
      ((n:ℝ)+1)^2*a (n+1)=(11*(n:ℝ)*((n:ℝ)+1)+3)*a n+(n:ℝ)^2*a (n-1)) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧
      (∀ k : ℕ, Integrable (fun t : ℝ => t^k) μ) ∧
      ∀ k : ℕ, (∫ t : ℝ, t^k ∂μ)=a k := by
  let d := Real.sqrt 125
  have hd0 : 0≤d := Real.sqrt_nonneg _
  have hd2 : d^2=125 := Real.sq_sqrt (by norm_num)
  have hdgt : 11<d := by
    by_contra! h
    have h' := pow_le_pow_left₀ hd0 h 2
    norm_num [hd2] at h'
  let α := (11+d)/2
  let β := (11-d)/2
  have hα : 0<α := by dsimp [α]; linarith
  have hβ : β<0 := by dsimp [β]; linarith
  have hsum : α+β=11 := by dsimp [α,β]; ring
  have hprod : α*β= -1 := by dsimp [α,β]; nlinarith [hd2]
  obtain ⟨w,hw,hwp,hmass,hI,ho⟩ := a228143_density_annihilates α β hα hβ hsum hprod
  let M : ℕ → ℝ := fun n => ∫ x : ℝ, x^n*w x
  have hM0 : M 0 = ∫ x,w x := by simp [M]
  have hPow (n : ℕ) : Integrable (fun x : ℝ => x^n*w x) :=
    hI _ (continuous_pow n)
  have hMrec (n : ℕ) :
      ((n:ℝ)+1)^2*M (n+1)=(11*(n:ℝ)*((n:ℝ)+1)+3)*M n+(n:ℝ)^2*M (n-1) := by
    let q : ℝ → ℝ := fun t => t^n
    let dq : ℝ → ℝ := fun t => (n:ℝ)*t^(n-1)
    let ddq : ℝ → ℝ := fun t => (n:ℝ)*((n-1:ℕ):ℝ)*t^(n-2)
    have hddqc : Continuous ddq := by fun_prop
    have hh := ho q dq ddq (a228143_deriv_monomial n) (a228143_second_deriv_monomial n) hddqc
    have he : (fun x : ℝ => (a228143_p' x*dq x+a228143_p x*ddq x+(x-3)*q x)*w x) =
        (fun x : ℝ => ((n:ℝ)+1)^2*(x^(n+1)*w x)-
          (11*(n:ℝ)*((n:ℝ)+1)+3)*(x^n*w x)-(n:ℝ)^2*(x^(n-1)*w x)) := by
      ext x
      dsimp [q,dq,ddq]
      rw [a228143_monomial_action]
      ring
    rw [he] at hh
    let f₁ : ℝ → ℝ := fun x => ((n:ℝ)+1)^2*(x^(n+1)*w x)
    let f₂ : ℝ → ℝ := fun x => (11*(n:ℝ)*((n:ℝ)+1)+3)*(x^n*w x)
    let f₃ : ℝ → ℝ := fun x => (n:ℝ)^2*(x^(n-1)*w x)
    have hI1 : Integrable f₁ := (hPow (n+1)).const_mul _
    have hI2 : Integrable f₂ := (hPow n).const_mul _
    have hI3 : Integrable f₃ := (hPow (n-1)).const_mul _
    change (∫ x, (f₁-f₂) x-f₃ x)=0 at hh
    rw [integral_sub (hI1.sub hI2) hI3] at hh
    change (∫ x, f₁ x-f₂ x)-(∫ x, f₃ x)=0 at hh
    rw [integral_sub hI1 hI2] at hh
    simp_rw [f₁,f₂,f₃,integral_const_mul] at hh
    change ((n:ℝ)+1)^2*M (n+1)-(11*(n:ℝ)*((n:ℝ)+1)+3)*M n-(n:ℝ)^2*M (n-1)=0 at hh
    linarith
  have hM1 : M 1=3*M 0 := by
    simpa using hMrec 0
  have hAll (n : ℕ) : M n=a n*M 0 := by
    induction n using Nat.twoStepInduction with
    | zero => simp [ha0]
    | one => simpa [ha1] using hM1
    | more n ih0 ih1 =>
      have hc : (((n+1:ℕ):ℝ)+1)^2≠0 := by positivity
      apply mul_left_cancel₀ hc
      calc
        _ = (11*((n+1:ℕ):ℝ)*(((n+1:ℕ):ℝ)+1)+3)*M (n+1)+
            ((n+1:ℕ):ℝ)^2*M n := by simpa only [Nat.add_sub_cancel] using hMrec (n+1)
        _ = (((11*((n+1:ℕ):ℝ)*(((n+1:ℕ):ℝ)+1)+3)*a (n+1)+
            ((n+1:ℕ):ℝ)^2*a n))*M 0 := by rw [ih0,ih1]; ring
        _ = _ := by
          have he := haRec (n+1) (by omega)
          rw [Nat.add_sub_cancel] at he
          rw [←he]
          ring
  have hIw : Integrable w := by simpa only [one_mul] using hI (fun _ => 1) continuous_const
  obtain ⟨μ,hμ,hN,hm⟩ := a228143_moment_measure_of_density a w hw hwp hIw hmass
    (fun n => ⟨hPow n,by simpa only [hM0] using hAll n⟩)
  exact ⟨μ,hμ,hN,fun k => (hm k).1,fun k => (hm k).2⟩

end OMA.S_oeis_a228143

namespace AperyHankelPieces

/-- Scalar polynomial in the backwards A005258 Zeilberger certificate. -/
def telescoperPoly {R : Type*} [CommRing R] (n k : R) : R :=
  k ^ 2 + (6*n-5)*k - 11*n^2 + 7*n

theorem recurrence_numerator {R : Type*} [CommRing R] (n k : R) :
    (n-k)^2*(n+k-1)*telescoperPoly n (k+1) - k^3*telescoperPoly n k
      = n^3*(n+k)*(n+k-1)
        - (11*n*(n-1)+3)*(n-k)^2*(n+k-1)
        - (n-1)*(n-k)^2*(n-k-1)^2 := by
  unfold telescoperPoly
  ring


end AperyHankelPieces

namespace OMA.S_oeis_a228143
def a228143_aperyZetaTwo (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n+1), n.choose k ^ 2 * (n+k).choose k
end OMA.S_oeis_a228143

-- Append after F-reversal-and-ODE and algebra-checked; import Mathlib.Tactic.FieldSimp at the top.

namespace OMA.S_oeis_a228143

private def a228143_aperySummand (n k : ℕ) : ℚ :=
  (n.choose k:ℚ)^2 * ((n+k).choose k:ℚ)

private theorem a228143_aperySummand_zero {n k : ℕ} (h : n<k) :
    a228143_aperySummand n k=0 := by
  simp [a228143_aperySummand, Nat.choose_eq_zero_of_lt h]

private theorem a228143_aperySummand_pred_cross (n k : ℕ) (hn : 0<n) :
    (n:ℚ)*((n:ℚ)+k)*a228143_aperySummand (n-1) k =
      ((n:ℚ)-k)^2*a228143_aperySummand n k := by
  by_cases hk : k≤n
  · have hc₁ := congrArg (fun x:ℕ => (x:ℚ)) (Nat.choose_mul_succ_eq (n-1) k)
    rw [show n-1+1=n by omega] at hc₁
    simp only [Nat.cast_mul, Nat.cast_sub hk] at hc₁
    have hc₂ := congrArg (fun x:ℕ => (x:ℚ)) (Nat.choose_mul_succ_eq (n-1+k) k)
    rw [show n-1+k+1=n+k by omega, Nat.add_sub_cancel] at hc₂
    simp only [Nat.cast_mul,Nat.cast_add] at hc₂
    have hn0 : (n:ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt hn)
    apply mul_left_cancel₀ hn0
    unfold a228143_aperySummand
    calc
      _ = (((n-1).choose k:ℚ)*(n:ℚ))^2 * (((n-1+k).choose k:ℚ)*((n:ℚ)+k)) := by ring
      _ = _ := by rw [hc₁,hc₂]; ring
  · rw [a228143_aperySummand_zero (show n-1<k by omega),
      a228143_aperySummand_zero (show n<k by omega)]
    ring

private theorem a228143_aperySummand_succ_cross (n k : ℕ) (hk : k≤n) :
    ((k:ℚ)+1)^3*a228143_aperySummand n (k+1) =
      ((n:ℚ)-k)^2*((n:ℚ)+k+1)*a228143_aperySummand n k := by
  have hc₁ := congrArg (fun x:ℕ => (x:ℚ)) (Nat.choose_succ_right_eq n k)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hk] at hc₁
  have hc₂ := congrArg (fun x:ℕ => (x:ℚ)) (Nat.add_one_mul_choose_eq (n+k) k)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hc₂
  unfold a228143_aperySummand
  rw [show n+(k+1)=n+k+1 by omega]
  calc
    _ = ((n.choose (k+1):ℚ)*((k:ℚ)+1))^2 *
      (((n+k+1).choose (k+1):ℚ)*((k:ℚ)+1)) := by ring
    _ = _ := by rw [hc₁, ← hc₂]; ring

end OMA.S_oeis_a228143

namespace OMA.S_oeis_a228143
open AperyHankelPieces

private def a228143_aperyTelescoper (n k : ℕ) : ℚ :=
  ((k:ℚ)^3*telescoperPoly (n:ℚ) (k:ℚ)/
    ((n:ℚ)*((n:ℚ)+k)*((n:ℚ)+k-1)))*a228143_aperySummand n k

theorem a228143_apery_telescoping_term (n k : ℕ) (hn : 2≤n) (hk : k≤n) :
    (n:ℚ)^2*a228143_aperySummand n k
      -(11*(n:ℚ)*((n:ℚ)-1)+3)*a228143_aperySummand (n-1) k
      -((n:ℚ)-1)^2*a228143_aperySummand (n-2) k
      = a228143_aperyTelescoper n (k+1)-a228143_aperyTelescoper n k := by
  let x : ℚ := n
  let y : ℚ := k
  let f := a228143_aperySummand
  let G := a228143_aperyTelescoper
  let D := x*(x+y)*(x+y-1)
  have hx : 2≤x := by
    change (2:ℚ)≤(n:ℚ)
    exact_mod_cast hn
  have hy : 0≤y := by
    change (0:ℚ)≤(k:ℚ)
    exact_mod_cast (Nat.zero_le k)
  have hx0 : x≠0 := by linarith
  have hxy : x+y≠0 := by linarith
  have hxy₁ : x+y-1≠0 := by linarith
  have hxy₂ : x+y+1≠0 := by linarith
  have hD : D≠0 := mul_ne_zero (mul_ne_zero hx0 hxy) hxy₁
  have h₁ : x*(x+y)*f (n-1) k = (x-y)^2*f n k :=
    a228143_aperySummand_pred_cross n k (by omega)
  have hprev₁ := a228143_aperySummand_pred_cross (n-1) k (by omega)
  rw [Nat.cast_sub (show 1≤n by omega), Nat.cast_one, show n-1-1=n-2 by omega] at hprev₁
  have h₂ : x*(x-1)*(x+y)*(x+y-1)*f (n-2) k =
      (x-y)^2*(x-y-1)^2*f n k := by
    change ((n:ℚ)-1)*((n:ℚ)-1+k)*f (n-2) k = ((n:ℚ)-1-k)^2*f (n-1) k at hprev₁
    change ((x-1)*(x-1+y))*f (n-2) k = ((x-1-y)^2)*f (n-1) k at hprev₁
    linear_combination (x*(x+y))*hprev₁+(x-1-y)^2*h₁
  have h₃ : (y+1)^3*f n (k+1)=(x-y)^2*(x+y+1)*f n k :=
    a228143_aperySummand_succ_cross n k hk
  have hG₀ : G n k*D = y^3*telescoperPoly x y*f n k := by
    change (y^3*telescoperPoly x y/D)*f n k*D=_
    field_simp [hD]
  have hG₁ : G n (k+1)*D =
      (x-y)^2*(x+y-1)*telescoperPoly x (y+1)*f n k := by
    have hcast : ((k+1:ℕ):ℚ)=y+1 := by simp [y]
    unfold G a228143_aperyTelescoper
    rw [hcast]
    change ((y+1)^3*telescoperPoly x (y+1)/(x*(x+(y+1))*(x+(y+1)-1)))*f n (k+1)*D=_
    have han : x+(y+1)≠0 := by linarith
    have han₁ : x+(y+1)-1≠0 := by linarith
    calc
      _ = ((y+1)^3*f n (k+1))*telescoperPoly x (y+1)*(x+y-1)/(x+y+1) := by
        dsimp only [D]
        field_simp [hx0,hxy₂,han,han₁]
        ring
      _ = _ := by rw [h₃]; field_simp [hxy₂]
  change x^2*f n k-(11*x*(x-1)+3)*f (n-1) k-(x-1)^2*f (n-2) k=G n (k+1)-G n k
  apply mul_right_cancel₀ hD
  simp only [sub_mul, hG₁, hG₀]
  have hP := recurrence_numerator x y
  dsimp only [D]
  linear_combination -(f n k)*hP-(11*x*(x-1)+3)*(x+y-1)*h₁-(x-1)*h₂

end OMA.S_oeis_a228143

namespace OMA.S_oeis_a228143

private theorem a228143_sum_aperySummand_cast (n m : ℕ) (h : m≤n) :
    (∑ k ∈ Finset.range (n+1), a228143_aperySummand m k) =
      (a228143_aperyZetaTwo m:ℚ) := by
  calc
    _ = ∑ k ∈ Finset.range (m+1), a228143_aperySummand m k := by
      symm
      apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h))
      intro k _ hk
      apply a228143_aperySummand_zero
      have hnot : ¬ k<m+1 := fun hlt => hk (Finset.mem_range.mpr hlt)
      omega
    _ = _ := by
      unfold a228143_aperyZetaTwo a228143_aperySummand
      simp only [Nat.cast_sum, Nat.cast_mul,Nat.cast_pow]

theorem a228143_apery_recurrence_rat (n : ℕ) (hn : 2≤n) :
    (n:ℚ)^2*(a228143_aperyZetaTwo n:ℚ)
      -(11*(n:ℚ)*((n:ℚ)-1)+3)*(a228143_aperyZetaTwo (n-1):ℚ)
      -((n:ℚ)-1)^2*(a228143_aperyZetaTwo (n-2):ℚ)=0 := by
  have hh := Finset.sum_congr (s₁ := Finset.range (n+1)) rfl (fun k hk =>
    a228143_apery_telescoping_term n k hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hh
  rw [a228143_sum_aperySummand_cast n n le_rfl,
    a228143_sum_aperySummand_cast n (n-1) (by omega),
    a228143_sum_aperySummand_cast n (n-2) (by omega)] at hh
  let G := a228143_aperyTelescoper n
  have h0 : G 0=0 := by simp [G,a228143_aperyTelescoper]
  have hN : G (n+1)=0 := by
    simp [G,a228143_aperyTelescoper,a228143_aperySummand_zero (Nat.lt_succ_self n)]
  have h₁ := Finset.sum_range_succ' G (n+1)
  have h₂ := Finset.sum_range_succ G (n+1)
  rw [h0,add_zero] at h₁
  rw [hN,add_zero] at h₂
  change _ = (∑ k ∈ Finset.range (n+1), G (k+1)) - (∑ k ∈ Finset.range (n+1), G k) at hh
  rw [h₁.symm.trans h₂, sub_self] at hh
  exact hh

theorem a228143_apery_recurrence_nat (n : ℕ) (hn : 1≤n) :
    (n+1)^2*a228143_aperyZetaTwo (n+1)
      =(11*n*(n+1)+3)*a228143_aperyZetaTwo n+n^2*a228143_aperyZetaTwo (n-1) := by
  have hr := a228143_apery_recurrence_rat (n+1) (by omega)
  rw [show n+1-1=n by omega, show n+1-2=n-1 by omega] at hr
  simp only [Nat.cast_add,Nat.cast_one] at hr
  have hh : (((n+1)^2*a228143_aperyZetaTwo (n+1):ℕ):ℚ) =
      (((11*n*(n+1)+3)*a228143_aperyZetaTwo n+n^2*a228143_aperyZetaTwo (n-1):ℕ):ℚ) := by
    push_cast
    linear_combination hr
  exact_mod_cast hh

theorem a228143_apery_recurrence_field {K : Type*} [Field K] (n : ℕ) (hn : 1≤n) :
    ((n:K)+1)^2*(a228143_aperyZetaTwo (n+1):K) =
      (11*(n:K)*((n:K)+1)+3)*(a228143_aperyZetaTwo n:K)
        +(n:K)^2*(a228143_aperyZetaTwo (n-1):K) := by
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using
    congrArg (fun q : ℕ => (q:K)) (a228143_apery_recurrence_nat n hn)

end OMA.S_oeis_a228143


namespace OMA.S_oeis_a228143
open MeasureTheory

/-- An atomless probability measure representing the Apéry ζ(2) sequence. -/
theorem a228143_aperyZetaTwo_atomless :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧
      (∀ k : ℕ, Integrable (fun t : ℝ => t^k) μ) ∧
      ∀ k : ℕ, (∫ t : ℝ, t^k ∂μ)=(a228143_aperyZetaTwo k : ℝ) := by
  apply a228143_atomless_of_apery_recurrence (fun k => (a228143_aperyZetaTwo k:ℝ))
  · have h : a228143_aperyZetaTwo 0=1 := by decide
    exact_mod_cast h
  · have h : a228143_aperyZetaTwo 1=3 := by decide
    exact_mod_cast h
  · exact a228143_apery_recurrence_field (K:=ℝ)

end OMA.S_oeis_a228143

open OMA.S_oeis_a228143 in
theorem OMA.solution : OMA.R_oeis_a228143_R1_H1_R1.H1 :=
  a228143_aperyZetaTwo_atomless
