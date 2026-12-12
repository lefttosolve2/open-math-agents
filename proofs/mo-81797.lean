import OMAStatements.S_mo_81797
import Mathlib

/-!
A fixed decoder uses the length n of its input to choose a center
and the payload to choose one of 2^n nearby rationals. Each of
infinitely many centers in [1,2] gets arbitrarily large samples with a
fixed positive fraction of observations concentrated there. If any
compact test has a nonzero limiting integral, successive cutoffs around
the centers must add a fixed positive amount to the limiting integral.
Yet all the cutoffs lie below one larger compact test.
-/

open OMA.S_mo_81797
open Filter Topology MeasureTheory
noncomputable section
namespace Complexity

def center (u : ℕ) : ℝ := 1 + 1 / ((u : ℝ) + 1)

private lemma index_bound {K bits : ℕ → ℕ} (hs : Monotone K)
    (hb : ∀ i, bits i < 2 ^ K i) (hin : Function.Injective (fun i => 2 ^ K i + bits i))
    {i m : ℕ} (hi : K i ≤ m) : i < 2 ^ (m + 1) := by
  let f := fun j => 2 ^ K j + bits j
  have hsub : (Finset.range (i+1)).image f ⊆ Finset.range (2 ^ (m+1)) := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    have hj' : K j ≤ m := (hs (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).trans hi
    have hpow : 2 ^ K j ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hj'
    have := hb j
    rw [Finset.mem_range, pow_succ]
    unfold f
    omega
  have h := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hin, Finset.card_range, Finset.card_range] at h
  exact h

-- A single decoder embeds all the clusters, so its additive overhead is uniform.
private def num (n k : ℕ) := (n.unpair.1 + 2) * 4 ^ n + k * (n.unpair.1 + 1)
private def den (n _k : ℕ) := (n.unpair.1 + 1) * 4 ^ n

private lemma decodable : Primrec₂ num ∧ Primrec₂ den := by
  have hp : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hu : Primrec (fun p : ℕ × ℕ => p.1.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp .fst)
  have h4 : Primrec (fun p : ℕ × ℕ => 4 ^ p.1) := hp.comp (.const 4) .fst
  have h1 := Primrec.nat_add.comp hu (Primrec.const 1)
  have h2 := Primrec.nat_add.comp hu (Primrec.const 2)
  exact ⟨(Primrec.nat_add.comp (Primrec.nat_mul.comp h2 h4)
    (Primrec.nat_mul.comp .snd h1)).to₂, (Primrec.nat_mul.comp h1 h4).to₂⟩

theorem cluster {x : ℕ → ℝ} (hx : PlainOrder x) :
    ∃ C : ℕ, ∀ u n : ℕ, n.unpair.1 = u →
      ∃ s : Finset ℕ, s ⊆ Finset.range (2 ^ (n+C+1)) ∧ s.card = 2^n ∧
        ∀ i ∈ s, |x i - center u| ≤ (1/2 : ℝ)^n := by
  obtain ⟨_, _, K, bits, hs, hb, hin, hall⟩ := hx
  obtain ⟨C, hc⟩ := hall num den decodable.1 decodable.2
  refine ⟨C, ?_⟩
  rintro _ n rfl
  have ht (k : ℕ) (hk : k < 2 ^ n) : ∃ i, i < 2 ^ (n+C+1) ∧
      x i = center n.unpair.1 + (k : ℝ) / 4 ^ n := by
    obtain ⟨i, hi, he⟩ := hc n k hk (by unfold num; positivity) (by unfold den; positivity)
    refine ⟨i, index_bound hs hb hin hi, ?_⟩
    rw [he]
    unfold num den center
    push_cast
    field_simp
    ring
  choose! a ha he using ht
  have hinj : Set.InjOn a (↑(Finset.range (2 ^ n)) : Set ℕ) := by
    intro k hk l hl hkl
    have hk' := he k (Finset.mem_range.mp hk)
    have hl' := he l (Finset.mem_range.mp hl)
    rw [hkl, hl'] at hk'
    have eq := (div_left_inj' (show (4 : ℝ)^n ≠ 0 by positivity)).mp (add_left_cancel hk')
    exact_mod_cast eq.symm
  refine ⟨(Finset.range (2 ^ n)).image a, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (ha k (Finset.mem_range.mp hk))
  · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  · intro i hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
    have hk' := Finset.mem_range.mp hk
    rw [he k hk', add_sub_cancel_left, abs_of_nonneg (by positivity), div_pow, one_pow]
    have hkn : (k : ℝ) ≤ 2 ^ n := by exact_mod_cast hk'.le
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc
      _ ≤ (2 : ℝ)^n * 2^n := mul_le_mul_of_nonneg_right hkn (by positivity)
      _ = 4^n := by rw [← mul_pow]; norm_num

def cap (a b x : ℝ) : ℝ := min (min 1 (max 0 ((x-a)/(b-a)))) (max 0 (4-x))

theorem cap_cont (a b : ℝ) : Continuous (cap a b) := by
  unfold cap
  fun_prop

theorem cap_support {a b : ℝ} (h : a < b) : HasCompactSupport (cap a b) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := 4)) ?_
  intro x hx
  change cap a b x ≠ 0 at hx
  constructor
  · by_contra! hg
    have hd := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hg.le) (sub_nonneg.mpr h.le)
    apply hx
    unfold cap
    rw [max_eq_left hd, min_eq_right zero_le_one, min_eq_left (le_max_left _ _)]
  · by_contra! hg
    apply hx
    unfold cap
    rw [max_eq_left (sub_nonpos.mpr hg.le), min_eq_right (le_min zero_le_one (le_max_left _ _))]

theorem cap_le {a b c d : ℝ} (h : a < b) (k : c < d) (hgap : d ≤ a) :
    cap a b ≤ cap c d := by
  intro x
  unfold cap
  apply min_le_min _ le_rfl
  by_cases hx : x ≤ a
  · have hd := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr h.le)
    rw [max_eq_left hd, min_eq_right zero_le_one]
    exact le_min zero_le_one (le_max_left _ _)
  · have hu : 1 ≤ (x-c)/(d-c) := by
      rw [le_div_iff₀ (by linarith : 0 < d-c)]
      linarith
    rw [min_eq_left (le_max_of_le_right hu)]
    exact min_le_left _ _

def lo (u : ℕ) := (2 * center (u+1) + center u)/3
def hi (u : ℕ) := (center (u+1) + 2 * center u)/3

theorem center_bounds (u : ℕ) : 1 < center u ∧ center u ≤ 2 := by
  unfold center
  have h : 1 / ((u:ℝ)+1) ≤ 1 := by
    rw [div_le_iff₀ (by positivity : 0 < (u:ℝ)+1)]
    linarith [(Nat.cast_nonneg (α := ℝ) u)]
  exact ⟨lt_add_of_pos_right _ (by positivity), by linarith⟩

theorem bounds (u : ℕ) : center (u+1) < lo u ∧ lo u < hi u ∧ hi u < center u := by
  have hh : center (u+1) < center u := by
    unfold center
    push_cast
    gcongr
    linarith
  unfold lo hi
  constructor
  · linarith
  constructor <;> linarith

theorem gap (u : ℕ) : ∃ r : ℝ, 0 < r ∧ ∀ y : ℝ, |y - center (u+1)| ≤ r →
    cap (lo (u+1)) (hi (u+1)) y = cap (lo u) (hi u) y + 1 := by
  obtain ⟨ha,hb,hc⟩ := bounds u
  obtain ⟨_,hd,he⟩ := bounds (u+1)
  refine ⟨min (lo u-center (u+1)) (center (u+1)-hi (u+1)), by positivity, ?_⟩
  intro y hy
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hy
  obtain ⟨_,h₃⟩ := abs_le.mp h₁
  obtain ⟨h₄,_⟩ := abs_le.mp h₂
  have hzero : (y-lo u)/(hi u-lo u) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hone : 1 ≤ (y-lo (u+1))/(hi (u+1)-lo (u+1)) := by
    rw [le_div_iff₀ (by linarith : 0 < hi (u+1)-lo (u+1))]
    linarith
  have htop : 1 ≤ max 0 (4-y) := le_max_of_le_right (by linarith [(center_bounds u).2])
  unfold cap
  rw [max_eq_left hzero, min_eq_right zero_le_one,
    min_eq_left (le_max_of_le_right hone), min_eq_left htop,
    min_eq_left (le_max_left _ _), zero_add]

variable {μ : ℕ → ℕ → Measure ℝ} {scale : ℕ → ℝ} {x : ℕ → ℝ}

theorem hist_bound (hb : ShrinkingBins x μ) (hs : ∀ N, 0 ≤ scale N)
    {f : ℝ → ℝ} {B : ℝ} (hf : ∀ x, ‖f x‖ ≤ B) (N : ℕ) :
    |histogram μ scale f N| ≤ scale N * (N * B) := by
  obtain ⟨_,_,hm⟩ := hb
  unfold histogram
  rw [abs_mul, abs_of_nonneg (hs N), ← Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (hs N)
  calc
    _ ≤ ∑ _i ∈ Finset.range N, B := by
      refine Finset.sum_le_sum ?_
      intro i hi
      have : IsProbabilityMeasure (μ N i) := (hm N i (Finset.mem_range.mp hi)).1
      simpa using norm_integral_le_of_norm_le_const (μ := μ N i) (f := f) (C := B)
        (Eventually.of_forall hf)
    _ = _ := by simp

theorem hist_mono (hb : ShrinkingBins x μ) (hs : ∀ N, 0 ≤ scale N)
    {f g : ℝ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hg : Continuous g) (hd : HasCompactSupport g) (hle : f ≤ g) (N : ℕ) :
    histogram μ scale f N ≤ histogram μ scale g N := by
  obtain ⟨_,_,hm⟩ := hb
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (hs N)
  intro i hi
  have : IsProbabilityMeasure (μ N i) := (hm N i (Finset.mem_range.mp hi)).1
  exact integral_mono (hf.integrable_of_hasCompactSupport hc)
    (hg.integrable_of_hasCompactSupport hd) hle

theorem hist_gap (hs : ∀ N, 0 ≤ scale N)
    {N : ℕ} {δ : ℝ} (hm : ∀ i, i < N → IsProbabilityMeasure (μ N i) ∧
      ∀ᵐ y ∂(μ N i), |y - x i| ≤ δ)
    {u : ℕ} {r d : ℝ} (hr : δ + d ≤ r)
    (hgap : ∀ y : ℝ, |y - center (u+1)| ≤ r →
      cap (lo (u+1)) (hi (u+1)) y = cap (lo u) (hi u) y + 1)
    {s : Finset ℕ} (hsub : s ⊆ Finset.range N)
    (hx : ∀ i ∈ s, |x i - center (u+1)| ≤ d) :
    scale N * s.card ≤ histogram μ scale (cap (lo (u+1)) (hi (u+1))) N -
      histogram μ scale (cap (lo u) (hi u)) N := by
  let G := cap (lo (u+1)) (hi (u+1))
  let F := cap (lo u) (hi u)
  have hle : F ≤ G := cap_le (bounds u).2.1 (bounds (u+1)).2.1
    ((bounds (u+1)).2.2.trans (bounds u).1).le
  have hgen (i : ℕ) (hi : i ∈ Finset.range N) :
      (∫ y, G y ∂(μ N i)) - (∫ y, F y ∂(μ N i)) = ∫ y, G y - F y ∂(μ N i) := by
    have : IsProbabilityMeasure (μ N i) := (hm i (Finset.mem_range.mp hi)).1
    exact (integral_sub ((cap_cont _ _).integrable_of_hasCompactSupport
      (cap_support (bounds (u+1)).2.1)) ((cap_cont _ _).integrable_of_hasCompactSupport
      (cap_support (bounds u).2.1))).symm
  unfold histogram
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ (hs N)
  let D := fun i => (∫ y, G y ∂(μ N i)) - (∫ y, F y ∂(μ N i))
  change (s.card : ℝ) ≤ ∑ i ∈ Finset.range N, D i
  calc
    _ = ∑ _i ∈ s, (1 : ℝ) := by simp
    _ = ∑ i ∈ s, D i := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      obtain ⟨hp,ha⟩ := hm i (Finset.mem_range.mp (hsub hi))
      have : IsProbabilityMeasure (μ N i) := hp
      unfold D
      rw [hgen i (hsub hi)]
      have he : (fun y => G y - F y) =ᵐ[μ N i] (fun _ => (1 : ℝ)) := by
        filter_upwards [ha] with y hy
        have h := (abs_sub_le y (x i) (center (u+1))).trans
          ((add_le_add hy (hx i hi)).trans hr)
        change G y - F y = 1
        exact sub_eq_iff_eq_add'.mpr (hgap y h)
      rw [integral_congr_ae he]
      simp
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro i hi _
      unfold D
      rw [hgen i hi]
      exact integral_nonneg (fun y => sub_nonneg.mpr (hle y))

theorem hist_step {f : ℝ → ℝ} {B : ℝ} (hf : ∀ x, ‖f x‖ ≤ B)
    (hb : ShrinkingBins x μ) (hs : ∀ N, 0 ≤ scale N)
    {C : ℕ} (hcluster : ∀ u n : ℕ, n.unpair.1 = u →
      ∃ s : Finset ℕ, s ⊆ Finset.range (2 ^ (n+C+1)) ∧ s.card = 2^n ∧
        ∀ i ∈ s, |x i - center u| ≤ (1/2 : ℝ)^n)
    {L : (ℝ → ℝ) → ℝ} (hlim : ∀ g, Continuous g → HasCompactSupport g →
      Tendsto (histogram μ scale g) atTop (𝓝 (L g)))
    (hflim : Tendsto (histogram μ scale f) atTop (𝓝 (L f))) (u : ℕ) :
    |L f| ≤ 2 ^ (C+1) * B *
      (L (cap (lo (u+1)) (hi (u+1))) - L (cap (lo u) (hi u))) := by
  obtain ⟨r,hr,hgap⟩ := gap u
  obtain ⟨δ,hδ,hm⟩ := hb
  let n := Nat.pair (u+1)
  let N := fun j => 2 ^ (n j+C+1)
  have hn : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.right_le_pair (u+1) j) tendsto_id
  have he : Tendsto (fun j => n j+C+1) atTop atTop :=
    tendsto_atTop_mono (fun j => by omega) hn
  have hN : Tendsto N atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).comp he
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).comp hn
  have hd := (hδ.comp hN).add hp
  have hu (v : ℕ) := (hlim _ (cap_cont _ _) (cap_support (bounds v).2.1)).comp hN
  apply le_of_tendsto_of_tendsto (hflim.comp hN).abs
    (((hu (u+1)).sub (hu u)).const_mul (2^(C+1) * B))
  filter_upwards [hd.eventually (gt_mem_nhds (show 0 + 0 < r by simpa))] with j hj
  obtain ⟨s,hsub,hcard,hx⟩ := hcluster (u+1) (n j) (by simp [n])
  have ht : δ (N j) + (1/2:ℝ) ^ n j ≤ r := le_of_lt hj
  have hgap' := hist_gap hs (hm (N j)) ht hgap hsub hx
  have hB := (norm_nonneg _).trans (hf 0)
  calc
    _ ≤ scale (N j) * (N j * B) := hist_bound ⟨δ,hδ,hm⟩ hs hf (N j)
    _ = 2^(C+1) * B * (scale (N j) * s.card) := by
      unfold N
      rw [hcard]
      push_cast
      rw [pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hgap' (by positivity)

end Complexity

open Complexity

theorem OMA.solution : type_of% @OMA.S_mo_81797.main := by
  intro x hx μ hb scale hs L hlim f hf hcf
  obtain ⟨C,hcluster⟩ := cluster hx
  obtain ⟨B,hB⟩ := hcf.exists_bound_of_continuous hf
  have hpos := (norm_nonneg _).trans (hB 0)
  let M := 2^(C+1) * B
  let F := fun u => cap (lo u) (hi u)
  have step (u : ℕ) : |L f| ≤ M * (L (F (u+1)) - L (F u)) :=
    hist_step hB hb hs hcluster hlim (hlim f hf hcf) u
  have growth (u : ℕ) : (u:ℝ) * |L f| ≤ M * (L (F u) - L (F 0)) := by
    induction u with
    | zero => simp
    | succ v ih =>
      push_cast
      linarith only [ih, step v]
  have upper (u : ℕ) : L (F u) ≤ L (cap 0 1) := by
    have hu := cap_support (bounds u).2.1
    have hv := cap_support (by norm_num : (0:ℝ) < 1)
    have hle : F u ≤ cap 0 1 := cap_le (bounds u).2.1 (by norm_num)
      ((center_bounds (u+1)).1.trans (bounds u).1).le
    exact le_of_tendsto_of_tendsto (hlim _ (cap_cont _ _) hu) (hlim _ (cap_cont _ _) hv)
      (Eventually.of_forall (hist_mono hb hs (cap_cont _ _) hu (cap_cont _ _) hv hle))
  by_contra hne
  obtain ⟨k,hk⟩ := exists_nat_gt (M * (L (cap 0 1) - L (F 0)) / |L f|)
  exact (not_lt_of_ge ((growth k).trans (mul_le_mul_of_nonneg_left
    (sub_le_sub (upper k) (le_refl (L (F 0)))) (show 0 ≤ M by unfold M; positivity))))
    ((div_lt_iff₀ (abs_pos.mpr hne)).mp hk)

end
