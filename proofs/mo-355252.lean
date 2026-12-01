import OMAStatements.S_mo_355252

-- Problem: An inequality in harmonic analysis with the BMO flavour
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_355252.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

open MeasureTheory
open scoped ENNReal BigOperators

namespace MO355252

noncomputable def fcount {ι : Type} (I : ι → Set ℝ) (F : Finset ι) (x : ℝ) : ℝ≥0∞ := by
  classical
  exact ∑ i ∈ F, if x ∈ I i then 1 else 0

lemma measurable_fcount {ι : Type} (I : ι → Set ℝ) (hI : ∀ i, MeasurableSet (I i))
    (F : Finset ι) : Measurable (fcount I F) := by
  classical
  unfold fcount
  exact Finset.measurable_fun_sum _ fun i _ =>
    Measurable.ite (hI i) measurable_const measurable_const

private lemma fcount_le_at {ι : Type} (I : ι → Set ℝ) (F G : Finset ι) (x : ℝ)
    (h : ∀ i ∈ F, x ∈ I i → i ∈ G) : fcount I F x ≤ fcount I G x := by
  classical
  unfold fcount
  have hc : F.filter (fun i => x ∈ I i) ⊆ G.filter (fun i => x ∈ I i) := by
    intro i hi
    obtain ⟨hiF, hx⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨h i hiF hx, hx⟩
  have he (S : Finset ι) : (∑ i ∈ S, if x ∈ I i then (1 : ℝ≥0∞) else 0) =
      ((S.filter (fun i => x ∈ I i)).card : ℝ≥0∞) := by
    rw [← Finset.sum_filter]
    simp
  rw [he, he]
  exact_mod_cast Finset.card_le_card hc

private lemma power_inc (a : ℝ≥0∞) (k : ℕ) :
    (a + 1) ^ (k + 1) ≤ a ^ (k + 1) + ((k : ℝ≥0∞) + 1) * (a + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ha : a ≤ a + 1 := by simp
    calc
      (a + 1) ^ (k + 1 + 1) =
          (a + 1) ^ (k + 1) * a + (a + 1) ^ (k + 1) := by
            rw [pow_succ (a + 1) (k + 1), mul_add, mul_one]
      _ ≤ (a ^ (k + 1) + ((k : ℝ≥0∞) + 1) * (a + 1) ^ k) * a + (a + 1) ^ (k + 1) := by
            gcongr
      _ = a ^ (k + 1) * a + ((k : ℝ≥0∞) + 1) * (a + 1) ^ k * a + (a + 1) ^ (k + 1) := by
            rw [add_mul]
      _ ≤ a ^ (k + 1) * a + ((k : ℝ≥0∞) + 1) * (a + 1) ^ k * (a + 1) + (a + 1) ^ (k + 1) := by
            gcongr
      _ = _ := by push_cast; simp only [pow_succ]; ring

private lemma bounds_interval {s : Set ℝ} (hs : s.OrdConnected) (hu : s ⊆ Set.Icc 0 1)
    (hv : 0 < volume s) :
    s ⊆ Set.Icc (sInf s) (sSup s) ∧ volume s = ENNReal.ofReal (sSup s - sInf s) ∧
    sInf s < sSup s := by
  have hb : BddBelow s := ⟨0, fun _ hx => (hu hx).1⟩
  have ht : BddAbove s := ⟨1, fun _ hx => (hu hx).2⟩
  have hn : s.Nonempty := by
    by_contra! h
    simpa [h] using hv
  have hclosed : s ⊆ Set.Icc (sInf s) (sSup s) := fun _ hx => ⟨csInf_le hb hx, le_csSup ht hx⟩
  have hopen : Set.Ioo (sInf s) (sSup s) ⊆ s := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt hn hx.1
    obtain ⟨z, hz, hxz⟩ := exists_lt_of_lt_csSup hn hx.2
    exact hs.out hy hz ⟨hyx.le, hxz.le⟩
  have he : volume s = ENNReal.ofReal (sSup s - sInf s) := by
    apply le_antisymm
    · simpa only [Real.volume_Icc] using (measure_mono hclosed : volume s ≤ volume (Set.Icc (sInf s) (sSup s)))
    · simpa only [Real.volume_Ioo] using (measure_mono hopen : volume (Set.Ioo (sInf s) (sSup s)) ≤ volume s)
  refine ⟨hclosed, he, ?_⟩
  rw [he, ENNReal.ofReal_pos] at hv
  linarith

lemma finite_moment {ι : Type} (I : ι → Set ℝ) (K : ℝ) (hK : 0 < K)
    (hI : ∀ i, (I i).OrdConnected ∧ I i ⊆ Set.Icc 0 1 ∧ 0 < volume (I i))
    (hp : ∀ (a b : ℝ), a < b → ∀ F : Finset ι, (∀ i ∈ F, I i ⊆ Set.Icc a b) →
      ∑ i ∈ F, volume (I i) ≤ ENNReal.ofReal (K * (b - a)))
    (k : ℕ) (F : Finset ι) (a b : ℝ) (hab : a < b) (hF : ∀ i ∈ F, I i ⊆ Set.Icc a b) :
    ∫⁻ x in Set.Icc a b, (fcount I F x)^k ∂volume ≤
      (k.factorial : ℝ≥0∞) * (3 * ENNReal.ofReal K)^k * ENNReal.ofReal (b-a) := by
  classical
  let l (i : ι) := sInf (I i)
  let r (i : ι) := sSup (I i)
  let d (i : ι) := r i - l i
  have hb (i : ι) : I i ⊆ Set.Icc (l i) (r i) ∧ volume (I i) = ENNReal.ofReal (d i) ∧ l i < r i :=
    bounds_interval (hI i).1 (hI i).2.1 (hI i).2.2
  have hm (i : ι) : MeasurableSet (I i) := (hI i).1.measurableSet
  induction k generalizing F a b with
  | zero => simp [Real.volume_Icc]
  | succ k ih =>
    let A : ℝ≥0∞ := (k.factorial : ℝ≥0∞) * (3 * ENNReal.ofReal K)^k
    let C : ℝ≥0∞ := (k : ℝ≥0∞) + 1
    have H (S : Finset ι) : ∫⁻ x, (fcount I S x)^(k+1) ∂volume ≤
        (C * A * 3) * ∑ i ∈ S, volume (I i) := by
      refine Finset.strongInductionOn S ?_
      intro S recur
      by_cases hS : S.Nonempty
      · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image S d hS
        let T := Set.Icc (l i - d i) (r i + d i)
        let G := S.filter fun j => I j ⊆ T
        let R := S.erase i
        have hd : 0 < d i := sub_pos.mpr (hb i).2.2
        have hw : r i + d i - (l i - d i) = 3 * d i := by dsimp [d]; ring
        have hT : l i - d i < r i + d i := by linarith [(hb i).2.2]
        have hmT : MeasurableSet T := measurableSet_Icc
        have hsub (x : ℝ) (hx : x ∈ I i) : fcount I S x ≤ fcount I G x := by
          apply fcount_le_at
          intro j hj hxj
          refine Finset.mem_filter.mpr ⟨hj, ?_⟩
          intro y hy
          obtain ⟨hlx, hxr⟩ := (hb i).1 hx
          obtain ⟨hljx, hxjr⟩ := (hb j).1 hxj
          obtain ⟨hljy, hyjr⟩ := (hb j).1 hy
          have hh := hmax j hj
          change r j - l j ≤ r i - l i at hh
          constructor <;> dsimp only [d] <;> linarith
        have hfind (x : ℝ) : fcount I S x =
            fcount I R x + (if x ∈ I i then 1 else 0) := by
          unfold fcount
          exact (Finset.sum_erase_add _ _ hi).symm
        have hpoint (x : ℝ) : (fcount I S x)^(k+1) ≤
            (fcount I R x)^(k+1) + C * T.indicator (fun y => (fcount I G y)^k) x := by
          by_cases hx : x ∈ I i
          · have hxT : x ∈ T := by
              obtain ⟨h1,h2⟩ := (hb i).1 hx
              constructor <;> linarith
            rw [Set.indicator_of_mem hxT]
            have hstep := power_inc (fcount I R x) k
            have he : fcount I S x = fcount I R x + 1 := by simpa [hx] using hfind x
            rw [← he] at hstep
            apply hstep.trans
            gcongr <;> exact hsub x hx
          · have he : fcount I S x = fcount I R x := by simpa [hx] using hfind x
            rw [he]
            exact le_add_right le_rfl
        have hmeas : Measurable (fun x => (fcount I R x)^(k+1)) :=
          (measurable_fcount I hm R).pow_const _
        have hmeasG : Measurable (T.indicator (fun x => (fcount I G x)^k)) :=
          ((measurable_fcount I hm G).pow_const _).indicator hmT
        have hg : (∫⁻ x in T, (fcount I G x)^k ∂volume) ≤ A * (3 * volume (I i)) := by
          have hg' := ih G (l i - d i) (r i + d i) hT (fun j hj => (Finset.mem_filter.mp hj).2)
          change (∫⁻ x in T, (fcount I G x)^k ∂volume) ≤ A * ENNReal.ofReal _ at hg'
          rw [hw, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ← (hb i).2.1] at hg'
          simpa using hg'
        calc
          ∫⁻ x, (fcount I S x)^(k+1) ∂volume ≤ ∫⁻ x, (fcount I R x)^(k+1) +
              C * T.indicator (fun y => (fcount I G y)^k) x ∂volume := lintegral_mono hpoint
          _ = (∫⁻ x, (fcount I R x)^(k+1) ∂volume) +
              C * ∫⁻ x in T, (fcount I G x)^k ∂volume := by
                rw [lintegral_add_left hmeas, lintegral_const_mul C hmeasG, lintegral_indicator hmT]
          _ ≤ (C*A*3) * (∑ j ∈ R, volume (I j)) + C * (A * (3 * volume (I i))) := by
                apply add_le_add (recur R (Finset.erase_ssubset hi))
                gcongr
          _ = _ := by
                rw [← Finset.sum_erase_add S (fun j => volume (I j)) hi]
                dsimp only [R]
                ring
      · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
        simp [he, fcount]
    calc
      ∫⁻ x in Set.Icc a b, (fcount I F x)^(k+1) ∂volume ≤
          ∫⁻ x, (fcount I F x)^(k+1) ∂volume := setLIntegral_le_lintegral _ _
      _ ≤ C*A*3 * (∑ i ∈ F, volume (I i)) := H F
      _ ≤ C*A*3 * ENNReal.ofReal (K*(b-a)) := by
          gcongr <;> exact hp a b hab F hF
      _ = _ := by
        simp only [ENNReal.ofReal_mul hK.le, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
        dsimp only [C, A]
        ring

end MO355252


open MeasureTheory Set Filter
open scoped ENNReal BigOperators

namespace MO355252

private theorem fac_pow (k : ℕ) : k.factorial ≤ k ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ]
    calc
      (k + 1) * k.factorial ≤ (k + 1) * (k + 1)^k :=
        Nat.mul_le_mul_left _ (ih.trans (Nat.pow_le_pow_left (by omega) _))
      _ = _ := Nat.mul_comm _ _

private theorem realTail (B : ℝ) (hB : 0 < B) (n : ℕ) (t : ℝ) (ht : t ≤ 1)
    (hm : ∀ k : ℕ, (n : ℝ)^k * t ≤ (k.factorial : ℝ) * B^k) :
    t ≤ Real.exp 1 * Real.exp (-(1 / (B * Real.exp 1)) * (n : ℝ)) := by
  rcases n with _ | n
  · simpa using ht.trans (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1))
  let m : ℝ := ((n + 1 : ℕ) : ℝ)
  let d : ℝ := B * Real.exp 1
  have hd : 0 < d := mul_pos hB (Real.exp_pos _)
  have hmpos : 0 < m := by dsimp [m]; positivity
  let k := ⌊m / d⌋₊
  have hk : (k : ℝ) ≤ m / d := Nat.floor_le (by positivity)
  have hk' : m / d < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hx : (k : ℝ) * B ≤ m * Real.exp (-1) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_assoc]
    exact (le_div_iff₀ hd).mp hk
  have hfac : (k.factorial : ℝ) ≤ (k : ℝ)^k := by exact_mod_cast fac_pow k
  have hbound : m^k * t ≤ m^k * (Real.exp (-1))^k := calc
    m^k * t ≤ (k.factorial : ℝ) * B^k := hm k
    _ ≤ (k : ℝ)^k * B^k := by gcongr
    _ = ((k : ℝ) * B)^k := (mul_pow ..).symm
    _ ≤ (m * Real.exp (-1))^k := by gcongr
    _ = _ := mul_pow .. 
  have ht' := (mul_le_mul_iff_right₀ (pow_pos hmpos k)).mp hbound
  calc
    t ≤ (Real.exp (-1))^k := ht'
    _ = Real.exp ((k : ℝ) * (-1)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (1 + -(1 / d) * m) := by
      apply Real.exp_le_exp.mpr
      rw [show -(1/d) * m = -(m/d) by ring]
      linarith
    _ = _ := Real.exp_add .. 

end MO355252

namespace MO355252

private theorem indices_countable {ι : Type} (I : ι → Set ℝ)
    (hpos : ∀ i, 0 < volume (I i)) (K : ℝ)
    (h : (∑' i, volume (I i)) ≤ ENNReal.ofReal K) : Countable ι := by
  have hc := Summable.countable_support_ennreal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
  have he : Function.support (fun i => volume (I i)) = Set.univ :=
    Set.eq_univ_of_forall (fun i => (hpos i).ne')
  rwa [he, Set.countable_univ_iff] at hc

private theorem totalMoment {ι : Type} [Countable ι]
    (g : ι → ℝ → ℝ≥0∞) (hg : ∀ i, Measurable (g i))
    (ν : Measure ℝ) (k : ℕ) (D : ℝ≥0∞)
    (h : ∀ F : Finset ι, (∫⁻ x, (∑ i ∈ F, g i x)^k ∂ν) ≤ D) :
    (∫⁻ x, (∑' i, g i x)^k ∂ν) ≤ D := by
  classical
  let f (s : Finset ι) (x : ℝ) := (∑ i ∈ s, g i x)^k
  have hmono : Monotone f := fun s t hst x =>
    pow_le_pow_left' (Finset.sum_le_sum_of_subset_of_nonneg hst (fun _ _ _ => zero_le)) _
  have hx (x : ℝ) : (∑' i, g i x)^k = ⨆ s, f s x := by
    symm
    apply iSup_eq_of_tendsto (fun s t hst => hmono hst x)
    exact ENNReal.Tendsto.pow (ENNReal.summable.hasSum (f := fun i => g i x))
  have hmeas (s : Finset ι) : Measurable (f s) :=
    (ENNReal.continuous_pow k).measurable.comp (Finset.measurable_fun_sum s fun i _ => hg i)
  simp_rw [hx]
  rw [lintegral_iSup_directed_of_measurable hmeas hmono.directed_le]
  exact iSup_le h

private theorem moments_memLp (ν : Measure ℝ) [IsFiniteMeasure ν] (w : ℝ → ℝ≥0∞)
    (hw : Measurable w) (hm : ∀ k : ℕ, (∫⁻ x, (w x)^k ∂ν) < ⊤)
    (p : ℝ≥0∞) (hp : p < ⊤) : MemLp (fun x => (w x).toReal) p ν := by
  let q : ℕ := ⌈p.toReal⌉₊ + 1
  have hq : (q : ℝ≥0∞) ≠ 0 := by dsimp [q]; positivity
  have hpq : p ≤ (q : ℝ≥0∞) := by
    apply (ENNReal.toReal_le_toReal hp.ne (by simp)).mp
    simp only [ENNReal.toReal_natCast]
    have := Nat.le_ceil p.toReal
    dsimp [q]
    push_cast
    linarith
  apply MemLp.mono_exponent (q := (q : ℝ≥0∞)) _ hpq
  refine ⟨hw.ennreal_toReal.aestronglyMeasurable, ?_⟩
  apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hq (by simp)).mpr
  simp only [ENNReal.toReal_natCast, ENNReal.rpow_natCast]
  apply lt_of_le_of_lt (lintegral_mono (g := fun x => (w x)^q) ?_) (hm q)
  intro x
  apply pow_le_pow_left'
  rw [Real.enorm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

private theorem moment_markov (ν : Measure ℝ) (hν : ∀ s, ν s ≤ 1)
    (w : ℝ → ℝ≥0∞) (hw : Measurable w) (B : ℝ) (hB : 0 < B)
    (hm : ∀ k : ℕ, (∫⁻ x, (w x)^k ∂ν) ≤ (k.factorial : ℝ≥0∞) * (ENNReal.ofReal B)^k)
    (n : ℕ) :
    ν {x | (n : ℝ≥0∞) ≤ w x} ≤
      ENNReal.ofReal (Real.exp 1 * Real.exp (-(1/(B * Real.exp 1)) * (n : ℝ))) := by
  let s := {x | (n : ℝ≥0∞) ≤ w x}
  have hs := hν s
  have hst : ν s ≠ ⊤ := ne_top_of_le_ne_top (by simp) hs
  rw [← ENNReal.ofReal_toReal hst]
  apply ENNReal.ofReal_le_ofReal
  apply realTail B hB n
  · simpa using ENNReal.toReal_mono (by simp) hs
  intro k
  have hsub : s ⊆ {x | (n : ℝ≥0∞)^k ≤ (w x)^k} := by
    intro x hx
    change (n : ℝ≥0∞) ≤ w x at hx
    change (n : ℝ≥0∞)^k ≤ (w x)^k
    exact pow_le_pow_left' hx k
  have h1 : (n : ℝ≥0∞)^k * ν s ≤ (k.factorial : ℝ≥0∞) * (ENNReal.ofReal B)^k := calc
    _ ≤ (n : ℝ≥0∞)^k * ν {x | (n : ℝ≥0∞)^k ≤ (w x)^k} :=
      mul_le_mul_of_nonneg_left (measure_mono hsub) (by positivity)
    _ ≤ _ := (mul_meas_ge_le_lintegral (μ := ν) ((ENNReal.continuous_pow k).measurable.comp hw) _).trans (hm k)
  have h2 := ENNReal.toReal_mono (by finiteness) h1
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hB.le] using h2

end MO355252

open MO355252

theorem OMA.solution : type_of% @OMA.S_mo_355252.main := by
  classical
  intro ι I hI hP
  change ∀ i, (I i).OrdConnected ∧ I i ⊆ Set.Icc (0 : ℝ) 1 ∧ 0 < volume (I i) at hI
  change ∃ K : ℝ, 0 < K ∧ ∀ a b : ℝ, a < b →
    (∑' i, if I i ⊆ Set.Icc a b then volume (I i) else 0) ≤ ENNReal.ofReal (K*(b-a)) at hP
  obtain ⟨K, hK, pack⟩ := hP
  haveI : Countable ι := indices_countable I (fun i => (hI i).2.2) K (by
    simpa [fun i => (hI i).2.1] using pack 0 1 zero_lt_one)
  let U := Set.Icc (0 : ℝ) 1
  let ν : Measure ℝ := volume.restrict U
  have hunit : ν Set.univ = 1 := by simp [ν, U, Real.volume_Icc]
  haveI : IsFiniteMeasure ν := ⟨by simp [hunit]⟩
  let g (i : ι) (x : ℝ) : ℝ≥0∞ := if x ∈ I i then 1 else 0
  let w (x : ℝ) := ∑' i, g i x
  have hg (i : ι) : Measurable (g i) := by
    exact Measurable.ite (hI i).1.measurableSet measurable_const measurable_const
  have hw : Measurable w := Measurable.ennreal_tsum hg
  have hpF (a b : ℝ) (hab : a < b) (F : Finset ι) (hF : ∀ i ∈ F, I i ⊆ Set.Icc a b) :
      ∑ i ∈ F, volume (I i) ≤ ENNReal.ofReal (K*(b-a)) := calc
    _ = ∑ i ∈ F, (if I i ⊆ Set.Icc a b then volume (I i) else 0) :=
      Finset.sum_congr rfl fun i hi => (if_pos (hF i hi)).symm
    _ ≤ _ := (ENNReal.sum_le_tsum F).trans (pack a b hab)
  let B := 3 * K
  have hB : 0 < B := by dsimp [B]; positivity
  have hm (k : ℕ) : (∫⁻ x, (w x)^k ∂ν) ≤ (k.factorial : ℝ≥0∞) * (ENNReal.ofReal B)^k := by
    apply totalMoment g hg
    intro F
    have H := finite_moment I K hK hI hpF k F 0 1 zero_lt_one (fun i _ => (hI i).2.1)
    simpa [ν, U, g, fcount, B, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)] using H
  have hfin (k : ℕ) : (∫⁻ x, (w x)^k ∂ν) < ⊤ := (hm k).trans_lt (by finiteness)
  change (∀ᵐ x ∂ν, w x < ⊤) ∧ (∀ p : ℝ≥0∞, 1 ≤ p → p < ⊤ →
    MemLp (fun x => (w x).toReal) p ν) ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ,
    volume {x ∈ U | (n : ℝ≥0∞) ≤ w x} ≤ ENNReal.ofReal (C * Real.exp (-c * (n : ℝ)))
  refine ⟨ae_lt_top hw (by simpa using (hfin 1).ne), fun p _ hp => moments_memLp ν w hw hfin p hp,
    1/(B * Real.exp 1), Real.exp 1, by positivity, Real.exp_pos _, ?_⟩
  intro n
  have hn := moment_markov ν (fun s => (measure_mono (Set.subset_univ s)).trans hunit.le) w hw B hB hm n
  rw [show ν {x | (n : ℝ≥0∞) ≤ w x} = volume {x ∈ U | (n : ℝ≥0∞) ≤ w x} by
    change volume.restrict U _ = _
    rw [Measure.restrict_apply (measurableSet_le measurable_const hw)]
    exact congrArg volume (Set.inter_comm _ _)] at hn
  exact hn
