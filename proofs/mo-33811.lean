import OMAStatements.S_mo_33811
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.UniformOn
import Mathlib.Tactic
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base

-- Problem: mo-33811 (statement written in this run, statements/mo-33811.lean)
-- Credit: @julianibarz

open OMA.S_mo_33811 Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Topology ENNReal

namespace Mo33811

noncomputable def digitMeasure (b : ℕ) : Measure (Fin b) := uniformOn Set.univ

noncomputable def streamMeasure (b : ℕ) : Measure (ℕ → Fin b) :=
  Measure.infinitePi fun _ : ℕ => digitMeasure b

theorem window_law (b k : ℕ) (hb : 0 < b) (r : ℕ) :
    (streamMeasure b).map (fun s (i : ℕ) (j : Fin k) => s (k*i+r+j.val)) =
      Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : Fin k => digitMeasure b := by
  let : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  let : IsProbabilityMeasure (digitMeasure b) := by unfold digitMeasure; infer_instance
  let e : ((i : ℕ) × Fin k) → ℕ := fun p => k*p.1+r+p.2.val
  have he : Function.Injective e := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ (h : k*i+r+j.val = k*i'+r+j'.val)
    have hi : i = i' := by
      by_contra! hne
      rcases lt_or_gt_of_ne hne with hl | hl
      · have H := Nat.mul_le_mul_left k (show i+1 ≤ i' by omega)
        rw [Nat.mul_succ] at H
        omega
      · have H := Nat.mul_le_mul_left k (show i'+1 ≤ i by omega)
        rw [Nat.mul_succ] at H
        omega
    subst i'
    have hj : j = j' := Fin.ext (by omega)
    subst j'
    rfl
  let C := MeasurableEquiv.piCurry (fun (_ : ℕ) (_ : Fin k) => Fin b)
  change (Measure.infinitePi fun _ : ℕ => digitMeasure b).map
    (C ∘ fun s p => s (e p)) = _
  rw [← Measure.map_map C.measurable (by fun_prop), Measure.map_infinitePi_infinitePi_of_inj he]
  exact Measure.infinitePi_map_piCurry (fun _ : ℕ => fun _ : Fin k => digitMeasure b)

noncomputable def wordIndicator {b k : ℕ} (w : Fin k → Fin b) (v : Fin k → Fin b) : ℝ :=
  Set.indicator {w} 1 v

theorem word_law (b k : ℕ) (hb : 0 < b) (r : ℕ) (w : Fin k → Fin b) :
    ∀ᵐ s ∂streamMeasure b,
      Tendsto (fun N : ℕ =>
        (∑ i ∈ range N, wordIndicator w (fun j => s (k*i+r+j.val))) / (N : ℝ))
        atTop (𝓝 (((b : ℝ)^k)⁻¹)) := by
  classical
  let : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  let : IsProbabilityMeasure (digitMeasure b) := by unfold digitMeasure; infer_instance
  let μ := Measure.infinitePi fun _ : Fin k => digitMeasure b
  let ν := Measure.infinitePi fun _ : ℕ => μ
  let I := wordIndicator w
  have hmeas : Measurable I := by
    change Measurable (Set.indicator {w} (fun _ => (1 : ℝ)))
    exact measurable_const.indicator (measurableSet_singleton w)
  have hint : Integrable I μ := by
    change Integrable (Set.indicator {w} (fun _ => (1 : ℝ))) μ
    exact (integrable_const _).indicator (measurableSet_singleton w)
  have hmean : (∫ x, I x ∂μ) = ((b : ℝ)^k)⁻¹ := by
    rw [show I = Set.indicator {w} 1 by rfl, integral_indicator_one (measurableSet_singleton _)]
    unfold Measure.real
    have hset : ({w} : Set (Fin k → Fin b)) = Set.univ.pi (fun j => {w j}) := by
      ext v
      simp [funext_iff]
    rw [hset]
    have hμ : μ (Set.univ.pi fun j => {w j}) = ((b : ℝ≥0∞)⁻¹)^k := by
      dsimp [μ]
      rw [← Finset.coe_univ, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
      simp [digitMeasure, uniformOn_univ, div_eq_mul_inv]
    rw [hμ, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_pow]
  let X : ℕ → (ℕ → Fin k → Fin b) → ℝ := fun i x => I (x i)
  have hind : iIndepFun X ν := iIndepFun_infinitePi (fun _ => hmeas)
  have hident (i : ℕ) : IdentDistrib (X i) (X 0) ν ν := by
    have hmap (j : ℕ) : ν.map (X j) = μ.map I := by
      change ν.map (I ∘ fun x => x j) = _
      rw [← Measure.map_map hmeas (by fun_prop), Measure.infinitePi_map_eval]
    exact ⟨(hmeas.comp (measurable_pi_apply i)).aemeasurable,
      (hmeas.comp (measurable_pi_apply 0)).aemeasurable, (hmap i).trans (hmap 0).symm⟩
  have hint' : Integrable (X 0) ν := by
    apply Integrable.comp_measurable _ (measurable_pi_apply 0)
    rw [Measure.infinitePi_map_eval]
    exact hint
  have hmean' : (∫ x, X 0 x ∂ν) = ((b : ℝ)^k)⁻¹ := by
    let e : (ℕ → Fin k → Fin b) → (Fin k → Fin b) := fun v => v 0
    have hmap : ν.map e = μ := Measure.infinitePi_map_eval _ 0
    have hm : AEStronglyMeasurable I (ν.map e) := hmeas.aestronglyMeasurable
    have h := integral_map (μ := ν) (measurable_pi_apply 0).aemeasurable hm
    rw [hmap, hmean] at h
    exact h.symm
  have h := strong_law_ae_real X hint' (fun _ _ hne => hind.indepFun hne) hident
  rw [hmean'] at h
  let W : (ℕ → Fin b) → (ℕ → Fin k → Fin b) :=
    fun s i j => s (k*i+r+j.val)
  have hW : AEMeasurable W (streamMeasure b) := Measurable.aemeasurable (by fun_prop)
  have hmap : (streamMeasure b).map W = ν := window_law b k hb r
  rw [← hmap] at h
  exact ae_of_ae_map hW h

theorem sum_residues (k N : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range (k*N), f i) = ∑ j : Fin k, ∑ i ∈ range N, f (k*i+j.val) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, sum_range_add, ih, ← Fin.sum_univ_eq_sum_range]
    simp_rw [sum_range_succ, sum_add_distrib]

theorem normal_ae (b : ℕ) (hb : 0 < b) :
    ∀ᵐ s ∂streamMeasure b, IsNormal b s := by
  classical
  unfold IsNormal
  refine ae_all_iff.mpr fun k => ?_
  by_cases hk : 1 ≤ k
  · refine (ae_all_iff.mpr ?_).mono fun s hs _ w => hs w
    intro w
    filter_upwards [ae_all_iff.mpr fun j : Fin k => word_law b k hb j.val w] with s hs
    let f (n : ℕ) := wordIndicator w (fun j => s (n+j.val))
    let A (N : ℕ) := (∑ i ∈ range N, f i) / (N : ℝ)
    have hf0 (i : ℕ) : 0 ≤ f i := by simp [f, wordIndicator, Set.indicator]; split_ifs <;> norm_num
    have hf1 (i : ℕ) : f i ≤ 1 := by simp [f, wordIndicator, Set.indicator]; split_ifs <;> norm_num
    have hmul : Tendsto (fun N => A (k*N)) atTop (𝓝 (((b : ℝ)^k)⁻¹)) := by
      have hlim := (tendsto_finsetSum Finset.univ (fun j _ => hs j)).div_const (k : ℝ)
      have hk' : (k : ℝ) ≠ 0 := by positivity
      simp [hk'] at hlim
      apply hlim.congr
      intro N
      simp only [A, Nat.cast_mul, sum_residues, ← Finset.sum_div, div_div]
      rw [mul_comm (N : ℝ)]
    have hdiv : Tendsto (fun N : ℕ => N/k) atTop atTop := by
      refine tendsto_atTop.2 fun a => (eventually_ge_atTop (a*k)).mono fun N hN => ?_
      exact (Nat.le_div_iff_mul_le (by omega)).2 hN
    have hclose :
        Tendsto (fun N : ℕ => dist (A (k*(N/k))) (A N)) atTop (𝓝 0) := by
      have hbound : Tendsto (fun N : ℕ => (2*(k : ℝ)) / (N : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv, Function.comp_def] using
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2*(k : ℝ))
      refine squeeze_zero (fun _ => dist_nonneg) (fun N => ?_) hbound
      let M := k*(N/k)
      have hMN : M ≤ N := Nat.mul_div_le N k
      have hsmall : N-M < k := by
        have H := Nat.mod_add_div N k
        have H' := Nat.mod_lt N (show 0 < k by omega)
        omega
      change dist (A M) (A N) ≤ _
      by_cases hM : M = 0
      · have hNk : N ≤ k := by omega
        simp only [hM, A, sum_range_zero, Nat.cast_zero, zero_div, Real.dist_eq, zero_sub, abs_neg]
        rw [abs_of_nonneg (div_nonneg (sum_nonneg fun _ _ => hf0 _) (Nat.cast_nonneg N))]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
        calc
          (∑ i ∈ range N, f i) ≤ ∑ i ∈ range N, (1 : ℝ) := sum_le_sum fun i _ => hf1 i
          _ ≤ _ := by simp; exact_mod_cast (show N ≤ 2*k by omega)
      · let S := ∑ i ∈ range M, f i
        let T := ∑ i ∈ range (N-M), f (M+i)
        have hsplit : (∑ i ∈ range N, f i) = S + T := by
          rw [← Nat.add_sub_of_le hMN, sum_range_add]
        have hS₀ : 0 ≤ S := sum_nonneg fun _ _ => hf0 _
        have hS₁ : S ≤ (M : ℝ) := by
          calc
            S ≤ ∑ i ∈ range M, (1 : ℝ) := sum_le_sum fun i _ => hf1 i
            _ = _ := by simp
        have hT₀ : 0 ≤ T := sum_nonneg fun _ _ => hf0 _
        have hT₁ : T ≤ (k : ℝ) := by
          calc
            T ≤ ∑ i ∈ range (N-M), (1 : ℝ) := sum_le_sum fun i _ => hf1 _
            _ ≤ _ := by
              simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
              exact_mod_cast hsmall.le
        have hMp : 0 < (M : ℝ) := by positivity
        have hNp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
        have hratio : 0 ≤ S / (M : ℝ) ∧ S / (M : ℝ) ≤ 1 :=
          ⟨div_nonneg hS₀ hMp.le, (div_le_one hMp).2 hS₁⟩
        have hgap : 0 ≤ (N : ℝ) - M ∧ (N : ℝ) - M ≤ k := by
          refine ⟨sub_nonneg.mpr (by exact_mod_cast hMN), ?_⟩
          rw [sub_le_iff_le_add]
          exact_mod_cast (show N ≤ k + M by omega)
        rw [Real.dist_eq]
        dsimp only [A]
        rw [hsplit]
        have he : S / (M : ℝ) - (S + T) / (N : ℝ) =
            ((S / (M : ℝ))*((N : ℝ)-M)-T) / (N : ℝ) := by
          field_simp
          ring
        rw [he, abs_div, abs_of_nonneg hNp.le]
        apply div_le_div_of_nonneg_right _ hNp.le
        apply abs_le.mpr
        have hproduct := mul_le_mul hratio.2 hgap.2 hgap.1 (by norm_num : 0 ≤ (1 : ℝ))
        have hnonneg := mul_nonneg hratio.1 hgap.1
        norm_num at hproduct
        constructor <;> linarith
    have hA := (hmul.comp hdiv).congr_dist hclose
    convert hA using 1
    funext N
    simp [A, f, wordIndicator, Set.indicator, funext_iff]
  · exact Filter.Eventually.of_forall fun _ h => (hk h).elim

end Mo33811

open OMA.S_mo_33811 Filter Finset
open scoped BigOperators Topology

namespace Mo33811

def count (p : ℕ → Prop) [DecidablePred p] (N : ℕ) : ℝ :=
  ((range N).filter p).card

theorem count_eq_sum (p : ℕ → Prop) [DecidablePred p] (N : ℕ) :
    count p N = ∑ i ∈ range N, (if p i then (1 : ℝ) else 0) := by
  simp [count]

theorem count_shift_le {p : ℕ → Prop} [DecidablePred p] (N j : ℕ) :
    (∑ i ∈ range N, (if p (i+j) then (1 : ℝ) else 0)) ≤ count p (N+j) := by
  rw [count_eq_sum, add_comm N j, sum_range_add]
  simp_rw [add_comm j]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => by split_ifs <;> norm_num)

theorem normal_of_sparse_change {b : ℕ} (s t : ℕ → Fin b)
    (hs : IsNormal b s) (p : ℕ → Prop) [DecidablePred p]
    (h : ∀ i, s i ≠ t i → p i)
    (hp : Tendsto (fun N : ℕ => count p N / (N : ℝ)) atTop (𝓝 0)) :
    IsNormal b t := by
  classical
  intro k hk w
  let P (u : ℕ → Fin b) (i : ℕ) := ∀ j : Fin k, u (i + j.val) = w j
  change Tendsto (fun N : ℕ => count (P t) N / (N : ℝ)) atTop _
  have hst : Tendsto (fun N : ℕ => count (P s) N / (N : ℝ)) atTop _ := hs k hk w
  apply hst.congr_dist
  have hp' : Tendsto (fun N : ℕ => (k : ℝ) * count p (N+k) / (N : ℝ))
      atTop (𝓝 0) := by
    have hratio : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * k + 1) atTop (𝓝 (0 * k + 1)) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const _ |>.add_const _
    have hlim := ((hp.comp (tendsto_add_atTop_nat k)).mul hratio).const_mul (k : ℝ)
    simp only [zero_mul, zero_add, mul_one, mul_zero] at hlim
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    have hnk : ((N+k : ℕ) : ℝ) ≠ 0 := by positivity
    dsimp
    push_cast at hnk ⊢
    field_simp
    ring
  refine squeeze_zero (fun _ => dist_nonneg) (fun N => ?_) hp'
  have hdiff : ∀ i : ℕ,
      |((if P s i then 1 else 0) : ℝ) - (if P t i then 1 else 0)| ≤
        ∑ j : Fin k, if p (i+j.val) then (1 : ℝ) else 0 := by
    intro i
    by_cases heq : P s i ↔ P t i
    · have : (if P s i then (1 : ℝ) else 0) = (if P t i then 1 else 0) := by
        by_cases hs' : P s i
        · simp [hs', heq.mp hs']
        · simp [hs', mt heq.mpr hs']
      rw [this, sub_self, abs_zero]
      exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
    · have hex : ∃ j : Fin k, s (i+j.val) ≠ t (i+j.val) := by
        by_contra! hn
        exact heq (by simp only [P, hn])
      obtain ⟨j, hj⟩ := hex
      have hone : (1 : ℝ) ≤ ∑ l : Fin k, if p (i+l.val) then (1 : ℝ) else 0 := by
        have hh := single_le_sum (f := fun l : Fin k => if p (i+l.val) then (1 : ℝ) else 0)
          (fun l _ => by split_ifs <;> norm_num) (mem_univ j)
        simpa [h _ hj] using hh
      exact le_trans (by split_ifs <;> norm_num) hone
  change dist (count (P s) N / (N : ℝ)) (count (P t) N / (N : ℝ)) ≤ _
  rw [Real.dist_eq, ← sub_div, abs_div, show |(N : ℝ)| = (N : ℝ) from
    abs_of_nonneg (Nat.cast_nonneg N)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  calc
    |count (P s) N - count (P t) N| ≤
        ∑ i ∈ range N, |((if P s i then 1 else 0) : ℝ) - (if P t i then 1 else 0)| := by
      rw [count_eq_sum, count_eq_sum, ← sum_sub_distrib]
      exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range N, ∑ j : Fin k, if p (i+j.val) then (1 : ℝ) else 0 :=
      sum_le_sum fun i _ => hdiff i
    _ ≤ (k : ℝ) * count p (N+k) := by
      rw [sum_comm]
      calc
        _ ≤ ∑ j : Fin k, count p (N+k) := by
          apply sum_le_sum
          intro j _
          have hj := count_shift_le (p := p) N j.val
          apply hj.trans
          unfold count
          exact_mod_cast card_le_card (filter_subset_filter p (range_mono (by omega : N + j.val ≤ N + k)))
        _ = _ := by simp

theorem digits_length_pos (b n : ℕ) : 0 < (baseDigits b n).length := by
  by_cases hn : n = 0
  · simp [baseDigits, hn]
  simpa [baseDigits, hn] using List.length_pos_of_ne_nil (Nat.digits_ne_nil_iff_ne_zero.mpr hn :
    Nat.digits b n ≠ [])

theorem digits_head_ne_zero (b n : ℕ) (hn : n ≠ 0) :
    (baseDigits b n)[0]'(digits_length_pos b n) ≠ 0 := by
  unfold baseDigits
  simp only [if_neg hn]
  simpa only [List.getElem_reverse, Nat.sub_zero, List.getLast_eq_getElem] using
    Nat.getLast_digit_ne_zero b hn

def possible (b : ℕ) (s : ℕ → Fin b) (n : ℕ) : Prop :=
  ∀ (j : ℕ) (hj : j < (baseDigits b n).length),
    (baseDigits b n)[j] ≠ 0 → (s (n+j)).val = (baseDigits b n)[j]

noncomputable def avoid {b : ℕ} (hb : 2 ≤ b) (s : ℕ → Fin b) (n : ℕ) : Fin b :=
  by
    classical
    exact if n = 0 then ⟨1, by omega⟩ else
      if possible b s n then ⟨0, by omega⟩ else s n

theorem avoid_no_hits {b : ℕ} (hb : 2 ≤ b) (s : ℕ → Fin b) (n : ℕ) :
    ¬HasSelfPrefix b (avoid hb s) n := by
  classical
  intro h
  change ∀ (j : ℕ) (hj : j < (baseDigits b n).length), _ at h
  by_cases hn : n = 0
  · subst n
    simpa [baseDigits, avoid] using h 0 (digits_length_pos b 0)
  have hp : possible b s n := by
    intro j hj hj'
    have hx := h j hj
    have hz : n + j ≠ 0 := by omega
    by_cases hp' : possible b s (n+j)
    · simp [avoid, hn, hp'] at hx
      exact False.elim (hj' hx.symm)
    · simpa [avoid, hn, hp'] using hx
  have hx := h 0 (digits_length_pos b n)
  simp [avoid, hn, hp] at hx
  exact digits_head_ne_zero b n hn hx.symm

end Mo33811

open OMA.S_mo_33811 Filter Finset
open scoped BigOperators Topology

namespace Mo33811
open Classical

def hitStart (b m : ℕ) : ℕ := b^(m+2)

def hitInterval (b m i : ℕ) : Prop :=
  hitStart b m ≤ i ∧ i < hitStart b m + (m+3)

def hitEdit (b i : ℕ) : Prop := ∃ m, hitInterval b m i

theorem hit_length_le {b : ℕ} (hb : 2 ≤ b) (m : ℕ) : m+3 ≤ hitStart b m :=
  (Nat.lt_two_pow_self (n := m+2)).trans_le (Nat.pow_le_pow_left hb _)

theorem hitInterval_unique {b i m m' : ℕ} (hb : 2 ≤ b)
    (hm : hitInterval b m i) (hm' : hitInterval b m' i) : m = m' := by
  have hlt (u v : ℕ) (hu : hitInterval b u i) (hv : hitInterval b v i) : ¬ u < v := by
    intro huv
    have hlen := hit_length_le hb u
    have hnext : hitStart b u + hitStart b u ≤ hitStart b (u+1) := by
      calc
        _ = b^(u+2) * 2 := (Nat.mul_two _).symm
        _ ≤ b^(u+2) * b := Nat.mul_le_mul_left _ hb
        _ = _ := (pow_succ b (u+2)).symm
    have hpow : hitStart b (u+1) ≤ hitStart b v :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hupper := hu.2
    have hlower := hv.1
    omega
  exact le_antisymm (not_lt.mp (hlt m' m hm' hm)) (not_lt.mp (hlt m m' hm hm'))

noncomputable def forceHits {b : ℕ} (hb : 2 ≤ b) (s : ℕ → Fin b) (i : ℕ) : Fin b := by
  classical
  exact if hitEdit b i then
    if ∃ m, i = hitStart b m then ⟨1, by omega⟩ else ⟨0, by omega⟩
  else s i

theorem hit_digits {b : ℕ} (hb : 2 ≤ b) (m : ℕ) :
    baseDigits b (hitStart b m) = 1 :: List.replicate (m+2) 0 := by
  have hpos : 0 < hitStart b m := by unfold hitStart; positivity
  rw [baseDigits, if_neg hpos.ne']
  change (Nat.digits b (b^(m+2))).reverse = _
  have hh := Nat.digits_base_pow_mul (b := b) (k := m+2) (m := 1) (by omega) (by omega)
  rw [mul_one, Nat.digits_of_lt b 1 (by omega) (by omega)] at hh
  simp [hh]

theorem forceHits_hits {b : ℕ} (hb : 2 ≤ b) (s : ℕ → Fin b) (m : ℕ) :
    HasSelfPrefix b (forceHits hb s) (hitStart b m) := by
  classical
  intro j hj
  have hj' : j < m+3 := by
    have : j ≤ m+2 := by simpa [hit_digits hb m] using hj
    omega
  have hi : hitInterval b m (hitStart b m+j) := ⟨by omega, by omega⟩
  have he : hitEdit b (hitStart b m+j) := ⟨m, hi⟩
  have hstart : (∃ u, hitStart b m+j = hitStart b u) ↔ j = 0 := by
    constructor
    · rintro ⟨u, hu⟩
      have hu' : hitInterval b u (hitStart b m+j) := by unfold hitInterval; omega
      have hmu := hitInterval_unique hb hi hu'
      subst u
      omega
    · rintro rfl
      exact ⟨m, by omega⟩
  simp only [forceHits, if_pos he, hstart]
  generalize hd : baseDigits b (hitStart b m) = d at hj ⊢
  rw [hit_digits hb m] at hd
  subst d
  cases j with
  | zero => simp
  | succ j => simp

theorem forceHits_infinite {b : ℕ} (hb : 2 ≤ b) (s : ℕ → Fin b) :
    Set.Infinite {n : ℕ | HasSelfPrefix b (forceHits hb s) n} := by
  have hstrict : StrictMono (hitStart b) := by
    intro i j hij
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  exact (Set.infinite_range_of_injective hstrict.injective).mono
    (by rintro _ ⟨m, rfl⟩; exact forceHits_hits hb s m)

theorem hit_count_bound {b : ℕ} (hb : 2 ≤ b) (N : ℕ) :
    ((range N).filter (fun i => hitEdit b i)).card ≤ (Nat.log b N+3)^2 := by
  classical
  let S := (range N).filter (fun i => hitEdit b i)
  let L := Nat.log b N+3
  let f : ℕ → ℕ × ℕ := fun i =>
    if hi : hitEdit b i then (hi.choose, i - hitStart b hi.choose) else (0, 0)
  have hmaps : Set.MapsTo f (S : Set ℕ) ↑((range L) ×ˢ (range L)) := by
    intro i hi
    obtain ⟨hiN, h⟩ := mem_filter.mp hi
    have hr := h.choose_spec
    have hlog : h.choose + 2 ≤ Nat.log b N :=
      Nat.le_log_of_pow_le (by omega) (hr.1.trans (mem_range.mp hiN).le)
    have hgap := hr.2
    have hstart := hr.1
    simp only [f, dif_pos h, coe_product, Set.mem_prod, coe_range, Set.mem_Iio]
    constructor <;> omega
  have hinj : Set.InjOn f (S : Set ℕ) := by
    intro i hi j hj hij
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    have hi₀ := hi'.choose_spec.1
    have hj₀ := hj'.choose_spec.1
    simp only [f, dif_pos hi', dif_pos hj', Prod.mk.injEq] at hij
    rw [hij.1] at hi₀
    have hh := hij.2
    rw [hij.1] at hh
    omega
  simpa [S, L, pow_two] using card_le_card_of_injOn f hmaps hinj

theorem hit_sparse {b : ℕ} (hb : 2 ≤ b) :
    Tendsto (fun N : ℕ => (((range N).filter (fun i => hitEdit b i)).card : ℝ) / N)
      atTop (𝓝 0) := by
  classical
  have hlim := (Real.tendsto_pow_logb_div_mul_add_atTop (b := (b : ℝ)) 1 0 2 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop)
  simp only [Function.comp_def, one_mul, add_zero] at hlim
  have hone : Tendsto (fun N : ℕ => (18 : ℝ) / N) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (18 : ℝ)
  have hlim' := (hlim.const_mul 2).add hone
  simp only [mul_zero, zero_add] at hlim'
  refine squeeze_zero (fun N => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg N))
    (fun N => ?_) hlim'
  rw [← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  have hcard := hit_count_bound hb N
  have hreal : (((range N).filter (fun i => hitEdit b i)).card : ℝ) ≤
      ((Nat.log b N : ℝ)+3)^2 := by exact_mod_cast hcard
  apply hreal.trans
  have hlog := Real.natLog_le_logb N b
  have hsq : ((Nat.log b N : ℝ)+3)^2 ≤ (Real.logb b N+3)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  exact hsq.trans (by nlinarith [sq_nonneg (Real.logb b N-3)])

end Mo33811

namespace Mo33811
open Classical

noncomputable def digitFactor (b d : ℕ) : ℝ≥0∞ :=
  if d = 0 then 1 else (b : ℝ≥0∞)⁻¹

noncomputable def chance (b n : ℕ) : ℝ≥0∞ :=
  ((Nat.digits b n).map (digitFactor b)).prod

theorem possible_measurable (b n : ℕ) :
    MeasurableSet {s : ℕ → Fin b | possible b s n} := by
  have hset : {s : ℕ → Fin b | possible b s n} =
      ⋂ j : Fin (baseDigits b n).length,
        {s : ℕ → Fin b | (baseDigits b n)[j.val] ≠ 0 →
          (s (n+j.val)).val = (baseDigits b n)[j.val]} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, possible, Fin.forall_iff]
  rw [hset]
  apply MeasurableSet.iInter
  intro j
  exact (MeasurableSet.of_discrete (s :=
    {d : Fin b | (baseDigits b n)[j.val] ≠ 0 → d.val = (baseDigits b n)[j.val]})).preimage
      (measurable_pi_apply _)

theorem possible_measure (b n : ℕ) (hb : 1 < b) :
    streamMeasure b {s | possible b s n} = chance b n := by
  let : Nonempty (Fin b) := ⟨⟨0, by omega⟩⟩
  let : IsProbabilityMeasure (digitMeasure b) := by unfold digitMeasure; infer_instance
  let d := baseDigits b n
  let q (j : Fin d.length) : Set (Fin b) := {v | d[j.val] ≠ 0 → v.val = d[j.val]}
  let e (j : Fin d.length) := n+j.val
  let F : (ℕ → Fin b) → (Fin d.length → Fin b) := fun s j => s (e j)
  have he : Function.Injective e := fun i j h => Fin.ext (by simpa [e] using h)
  have hF : Measurable F := by fun_prop
  have hmeas : MeasurableSet (Set.univ.pi q) :=
    MeasurableSet.univ_pi (fun _ => MeasurableSet.of_discrete)
  have hset : {s : ℕ → Fin b | possible b s n} = F ⁻¹' (Set.univ.pi q) := by
    ext s
    simp [possible, F, q, e, d, Fin.forall_iff]
  rw [hset, ← Measure.map_apply hF hmeas, streamMeasure,
    Measure.map_infinitePi_infinitePi_of_inj he, ← Finset.coe_univ,
    Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)]
  have hq (j : Fin d.length) : digitMeasure b (q j) = digitFactor b d[j.val] := by
    by_cases hz : d[j.val] = 0
    · have h : q j = Set.univ := by ext; simp [q, hz]
      simp [h, digitFactor, hz]
    · have hlt : d[j.val] < b := by
        have hm : d[j.val] ∈ d := List.getElem_mem _
        by_cases hn : n = 0
        · have : d[j.val] = 0 := by simp [d, baseDigits, hn] at hm ⊢
          exact (hz this).elim
        · apply Nat.digits_lt_base (m := n) hb
          exact List.mem_reverse.mp (by simpa only [d, baseDigits, if_neg hn] using hm)
      have h : q j = {⟨d[j.val], hlt⟩} := by
        ext v
        simp [q, hz, Fin.ext_iff]
      simp [h, digitFactor, hz, digitMeasure, uniformOn_univ, div_eq_mul_inv]
  simp_rw [hq, Fin.prod_univ_fun_getElem]
  by_cases hn : n = 0 <;> simp [d, baseDigits, hn, chance, digitFactor, List.map_reverse]

theorem sum_blocksₑ (k N : ℕ) (f : ℕ → ℝ≥0∞) :
    (∑ i ∈ range (k*N), f i) = ∑ i ∈ range N, ∑ j ∈ range k, f (k*i+j) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

theorem chance_step (b i j : ℕ) (hb : 1 < b) (hj : j < b) :
    chance b (b*i+j) = digitFactor b j * chance b i := by
  by_cases h : b*i+j = 0
  · have hi : i = 0 := by
      have : 0 < b := by omega
      by_contra! hi
      have : 0 < b*i := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hi)
      omega
    have : j = 0 := by omega
    subst i
    subst j
    simp [chance, digitFactor]
  · have hm : (b*i+j) % b = j := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
    have hd : (b*i+j) / b = i := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hj, zero_add]
    rw [chance, Nat.digits_def' hb (Nat.pos_of_ne_zero h), hm, hd]
    rfl

theorem chance_partial (b : ℕ) (hb : 1 < b) (l : ℕ) :
    (∑ i ∈ range (b^l), chance b i) = (∑ j ∈ range b, digitFactor b j)^l := by
  induction l with
  | zero => simp [chance]
  | succ l ih =>
    rw [pow_succ', sum_blocksₑ]
    calc
      _ = ∑ i ∈ range (b^l), (∑ j ∈ range b, digitFactor b j) * chance b i := by
        apply sum_congr rfl
        intro i _
        rw [sum_mul]
        exact sum_congr rfl (fun j hj => chance_step b i j hb (mem_range.mp hj))
      _ = _ := by rw [← mul_sum, ih, pow_succ']

theorem chance_weight_finite (b : ℕ) (hb : 1 < b) :
    (∑' n : ℕ, ((n+1 : ℕ) : ℝ≥0∞)⁻¹ * chance b n) < ∞ := by
  let c := ∑ j ∈ range b, digitFactor b j
  let B : ℝ≥0∞ := b
  have hB0 : B ≠ 0 := by simp [B, show b ≠ 0 by omega]
  have hBtop : B ≠ ∞ := ENNReal.natCast_ne_top _
  have hB : 1 < B := by
    have h : ((1 : ℕ) : ℝ≥0∞) < (b : ℝ≥0∞) := by exact_mod_cast hb
    simpa only [Nat.cast_one] using h
  have hc : c < B := by
    change (∑ j ∈ range b, digitFactor b j) < B
    rw [show B = ∑ _j ∈ range b, (1 : ℝ≥0∞) by simp [B]]
    have hmem : 1 ∈ range b := mem_range.mpr hb
    rw [← sum_erase_add _ _ hmem, ← sum_erase_add _ _ hmem]
    have hh : (∑ j ∈ (range b).erase 1, digitFactor b j) ≤
        ∑ _j ∈ (range b).erase 1, (1 : ℝ≥0∞) := by
      apply sum_le_sum
      intro j _
      by_cases hj : j = 0
      · simp [digitFactor, hj]
      · simpa only [digitFactor, if_neg hj] using (ENNReal.inv_lt_one.mpr hB).le
    apply (add_le_add hh (le_refl (digitFactor b 1))).trans_lt
    apply ENNReal.add_lt_add_left (ENNReal.sum_ne_top.mpr (by simp))
    simpa only [digitFactor, one_ne_zero, if_false] using ENNReal.inv_lt_one.mpr hB
  have hgeo : (∑' l : ℕ, (B⁻¹*c)^l) < ∞ := by
    apply tsum_geometric_lt_top.mpr
    rw [mul_comm, ← div_eq_mul_inv, ENNReal.div_lt_iff (.inl hB0) (.inl hBtop), one_mul]
    exact hc
  let u (l n : ℕ) : ℝ≥0∞ := if n < b^(l+1) then B⁻¹^l * chance b n else 0
  calc
    _ ≤ ∑' n, ∑' l, u l n := by
      apply ENNReal.tsum_le_tsum
      intro n
      let l := Nat.log b n
      have hlow : b^l ≤ n+1 := by
        by_cases hn : n = 0
        · simp [l, hn]
        · exact (Nat.pow_log_le_self b hn).trans (Nat.le_succ n)
      have hhi : n < b^(l+1) := Nat.lt_pow_succ_log_self hb n
      apply le_trans _ (ENNReal.le_tsum l)
      simp only [u, if_pos hhi, ← ENNReal.inv_pow]
      have hle : B^l ≤ ((n+1 : ℕ) : ℝ≥0∞) := by
        dsimp [B]
        exact_mod_cast hlow
      gcongr
    _ = ∑' l, ∑' n, u l n := ENNReal.tsum_comm
    _ = c * ∑' l : ℕ, (B⁻¹*c)^l := by
      rw [← ENNReal.tsum_mul_left]
      congr 1
      funext l
      have hu : u l = (↑(range (b^(l+1))) : Set ℕ).indicator
          (fun n => B⁻¹^l * chance b n) := by
        funext n
        simp [u, Set.indicator]
      rw [hu, ← sum_eq_tsum_indicator, ← mul_sum, chance_partial b hb, ← show
        c = ∑ j ∈ range b, digitFactor b j from rfl, pow_succ, mul_pow]
      ac_rfl
    _ < ∞ := ENNReal.mul_lt_top (hc.trans hBtop.lt_top) hgeo

noncomputable def weightedEdit (b n : ℕ) (s : ℕ → Fin b) : ℝ≥0∞ :=
  {t | possible b t n}.indicator (fun _ => ((n+1 : ℕ) : ℝ≥0∞)⁻¹) s

theorem weightedEdit_ae (b : ℕ) (hb : 1 < b) :
    ∀ᵐ s ∂streamMeasure b, (∑' n, weightedEdit b n s) < ∞ := by
  have hm (n : ℕ) : Measurable (weightedEdit b n) :=
    measurable_const.indicator (possible_measurable b n)
  apply ae_lt_top (Measurable.tsum hm)
  rw [lintegral_tsum (fun n => (hm n).aemeasurable)]
  have hh (n : ℕ) : (∫⁻ s, weightedEdit b n s ∂streamMeasure b) =
      ((n+1 : ℕ) : ℝ≥0∞)⁻¹ * chance b n := by
    change (∫⁻ s, Set.indicator {t | possible b t n}
      (fun _ => ((n+1 : ℕ) : ℝ≥0∞)⁻¹) s ∂streamMeasure b) = _
    rw [lintegral_indicator (possible_measurable b n),
      setLIntegral_const, possible_measure b n hb]
  simp_rw [hh]
  exact (chance_weight_finite b hb).ne

theorem possible_sparse {b : ℕ} {s : ℕ → Fin b} (hs : (∑' n, weightedEdit b n s) < ∞) :
    Tendsto (fun N : ℕ => count (fun n => n = 0 ∨ possible b s n) N / (N : ℝ))
      atTop (𝓝 0) := by
  let f (n : ℕ) : ℝ := (weightedEdit b n s).toReal
  have hf (n : ℕ) : f n = if possible b s n then (((n+1 : ℕ) : ℝ))⁻¹ else 0 := by
    by_cases h : possible b s n
    · simp only [f, weightedEdit, Set.indicator, Set.mem_ofPred_eq, if_pos h,
        ENNReal.toReal_inv, ENNReal.toReal_natCast]
    · simp [f, weightedEdit, Set.indicator, h]
  have hsum : Summable f := ENNReal.summable_toReal hs.ne
  have hnon (n : ℕ) : 0 ≤ f n := ENNReal.toReal_nonneg
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htail := (tendsto_sum_nat_add f).comp (tendsto_add_atTop_nat 1)
  obtain ⟨K, hK⟩ := (htail.eventually_lt_const (show 0 < ε/2 by positivity)).exists
  change (∑' i, f (i+(K+1))) < ε/2 at hK
  have hlim : Tendsto (fun N : ℕ => (K+1 : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (K+1 : ℝ)
  filter_upwards [eventually_ge_atTop (K+1),
    hlim.eventually_lt_const (show 0 < ε/2 by positivity)] with N hN hsmall
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hterm (i : ℕ) (hi : i < N-(K+1)) :
      ((if (K+1+i = 0 ∨ possible b s (K+1+i)) then 1 else 0) : ℝ) / N ≤ f (i+(K+1)) := by
    have he : K+1+i+1 ≤ N := by omega
    rw [hf, add_comm i (K+1)]
    simp only [show K+1+i ≠ 0 by omega, false_or]
    split_ifs
    · rw [one_div]
      exact inv_anti₀ (by positivity) (by exact_mod_cast he)
    · simp
  have hcount : count (fun n => n = 0 ∨ possible b s n) N / (N : ℝ) ≤
      (K+1 : ℝ) / (N : ℝ) + ∑' i, f (i+(K+1)) := by
    rw [count_eq_sum, ← Nat.add_sub_of_le hN, sum_range_add, add_div]
    rw [Nat.add_sub_of_le hN]
    apply add_le_add
    · apply div_le_div_of_nonneg_right _ hpos.le
      calc
        _ ≤ ∑ _i ∈ range (K+1), (1 : ℝ) := sum_le_sum fun i _ => by split_ifs <;> norm_num
        _ = _ := by simp
    · rw [sum_div]
      have hshift : Summable (fun i => f (i+(K+1))) := (summable_nat_add_iff _).mpr hsum
      exact (sum_le_sum fun i hi => hterm i (mem_range.mp hi)).trans
        (hshift.sum_le_tsum _ (fun i _ => hnon _))
  have hnn : 0 ≤ count (fun n => n = 0 ∨ possible b s n) N / (N : ℝ) := by
    unfold count
    exact div_nonneg (Nat.cast_nonneg _) hpos.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

end Mo33811

open OMA.S_mo_33811 Mo33811 MeasureTheory Filter

theorem OMA.solution : type_of% @OMA.S_mo_33811.main := by
  classical
  intro b hb
  have hb₀ : 0 < b := by omega
  have hb₁ : 1 < b := by omega
  let : Nonempty (Fin b) := ⟨⟨0, hb₀⟩⟩
  let : IsProbabilityMeasure (digitMeasure b) := by
    unfold digitMeasure
    infer_instance
  let : IsProbabilityMeasure (streamMeasure b) := by
    unfold streamMeasure
    infer_instance
  obtain ⟨s, hs, hsum⟩ := ((normal_ae b hb₀).and (weightedEdit_ae b hb₁)).exists
  refine ⟨⟨avoid hb s, ?_, avoid_no_hits hb s⟩,
    ⟨forceHits hb s, ?_, forceHits_infinite hb s⟩⟩
  · apply normal_of_sparse_change s _ hs (fun i => i = 0 ∨ possible b s i)
      _ (possible_sparse hsum)
    intro i hi
    by_contra! h
    exact hi (by simp [avoid, h.1, h.2])
  · apply normal_of_sparse_change s _ hs (hitEdit b) _ (hit_sparse hb)
    intro i hi
    by_contra h
    exact hi (by simp [forceHits, h])
