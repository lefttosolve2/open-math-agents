import OMAReductions.R_erdos_689_R1_H3_R1
import Mathlib

/- Formalization: Linmiao Xu (linrock/math-proofs, Palomar PALOMAR-2026-09-20-000002, commit 54f2725,
Apache-2.0), following Przemek Chojecki's manuscript; ported by @FarzanAhmedHossain. -/

section
section SWShims
open ArithmeticFunction Complex
end SWShims
open DirichletCharacter Complex
section ConjSymmetry
open Finset Filter Metric Topology
end ConjSymmetry
section ZetaWindow
open Finset Filter Topology Metric
end ZetaWindow
section TrivCharHeight
open Metric
end TrivCharHeight
section Quad341
open Metric
end Quad341
open PowerSeries ArithmeticFunction Finset Filter
section LandauCount
open Metric
end LandauCount
open DirichletCharacter Complex Metric
section CrossFileInputs
open DirichletCharacter Complex Metric MeasureTheory
open DirichletCharacter Complex Metric MeasureTheory
namespace GoldbachChain
open Finset
set_option maxHeartbeats 1000000 in
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)
set_option maxHeartbeats 1000000 in
lemma e_norm (x : ℝ) : ‖e x‖ = 1 := by
  rw [e, Complex.norm_exp]
  have : (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [this, Real.exp_zero]
set_option maxHeartbeats 1000000 in
lemma e_pow (α : ℝ) (n : ℕ) : e (n * α) = (e α) ^ n := by
  rw [e, e, ← Complex.exp_nat_mul]
  congr 1
  push_cast; ring
set_option maxHeartbeats 1000000 in
lemma e_add (x y : ℝ) : e x * e y = e (x + y) := by
  rw [e, e, e, ← Complex.exp_add]; congr 1; push_cast; ring
set_option maxHeartbeats 1000000 in
lemma e_conj (x : ℝ) : (starRingEnd ℂ) (e x) = e (-x) := by
  rw [e, e, ← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  push_cast; ring
set_option maxHeartbeats 1000000 in
lemma geom_exp_bound (z : ℂ) (hz : z ≠ 1) (hz1 : ‖z‖ = 1) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, z ^ n‖ ≤ 2 / ‖z - 1‖ := by
  have hzsub : (0 : ℝ) < ‖z - 1‖ := by
    rw [norm_pos_iff]; exact sub_ne_zero_of_ne hz
  rw [geom_sum_eq hz, norm_div]
  gcongr
  calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, hz1]; norm_num
set_option maxHeartbeats 1000000 in
lemma e_sub_one_norm (α : ℝ) : ‖e α - 1‖ = 2 * |Real.sin (Real.pi * α)| := by
  have harg : e α = Complex.exp ((↑(2 * Real.pi * α) : ℂ) * Complex.I) := by
    rw [e]; congr 1; push_cast; ring
  have hre : (e α).re = Real.cos (2 * Real.pi * α) := by
    rw [harg]; exact Complex.exp_ofReal_mul_I_re _
  have him : (e α).im = Real.sin (2 * Real.pi * α) := by
    rw [harg]; exact Complex.exp_ofReal_mul_I_im _
  have e1 : Real.cos (2 * Real.pi * α) = 2 * Real.cos (Real.pi * α) ^ 2 - 1 := by
    rw [show 2 * Real.pi * α = 2 * (Real.pi * α) by ring]; exact Real.cos_two_mul _
  have e2 : Real.sin (2 * Real.pi * α)
      = 2 * Real.sin (Real.pi * α) * Real.cos (Real.pi * α) := by
    rw [show 2 * Real.pi * α = 2 * (Real.pi * α) by ring]; exact Real.sin_two_mul _
  have hnn : (0 : ℝ) ≤ 2 * |Real.sin (Real.pi * α)| := by positivity
  rw [← Real.sqrt_sq (norm_nonneg (e α - 1)), ← Real.sqrt_sq hnn]
  congr 1
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hre, him]
  rw [e1, e2, mul_pow, sq_abs]
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi * α)]
set_option maxHeartbeats 1000000 in
lemma exp_sum_le_sin (α : ℝ) (hα : Real.sin (Real.pi * α) ≠ 0) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, e (n * α)‖ ≤ 1 / |Real.sin (Real.pi * α)| := by
  have hne : e α ≠ 1 := by
    intro h
    have h0 : ‖e α - 1‖ = 2 * |Real.sin (Real.pi * α)| := e_sub_one_norm α
    rw [h, sub_self, norm_zero] at h0
    have : |Real.sin (Real.pi * α)| = 0 := by linarith [abs_nonneg (Real.sin (Real.pi * α))]
    exact hα (abs_eq_zero.mp this)
  have hsum : ∑ n ∈ Finset.range N, e (n * α) = ∑ n ∈ Finset.range N, (e α) ^ n :=
    Finset.sum_congr rfl (fun n _ => e_pow α n)
  have key : ‖∑ n ∈ Finset.range N, e (n * α)‖ ≤ 2 / ‖e α - 1‖ := by
    rw [hsum]; exact geom_exp_bound (e α) hne (e_norm α) N
  rw [e_sub_one_norm α] at key
  have habs : (0 : ℝ) < |Real.sin (Real.pi * α)| := abs_pos.mpr hα
  calc ‖∑ n ∈ Finset.range N, e (n * α)‖ ≤ 2 / (2 * |Real.sin (Real.pi * α)|) := key
    _ = 1 / |Real.sin (Real.pi * α)| := by rw [div_mul_eq_div_div]; norm_num
set_option maxHeartbeats 1000000 in
lemma two_dist_le_abs_sin (α : ℝ) : 2 * |α - round α| ≤ |Real.sin (Real.pi * α)| := by
  set m : ℤ := round α with hm
  set r : ℝ := α - (m : ℝ) with hr
  have hrabs : |r| ≤ 1 / 2 := by rw [hr]; exact abs_sub_round α
  have hαsplit : Real.pi * α = Real.pi * r + (m : ℝ) * Real.pi := by
    rw [hr]; ring
  have hsin : Real.sin (Real.pi * α) = (-1) ^ m * Real.sin (Real.pi * r) := by
    rw [hαsplit, Real.sin_add_int_mul_pi]
  have habs1 : |Real.sin (Real.pi * α)| = |Real.sin (Real.pi * r)| := by
    rw [hsin, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hpr : |Real.sin (Real.pi * r)| = Real.sin (Real.pi * |r|) := by
    by_cases hrpos : 0 ≤ r
    · rw [abs_of_nonneg hrpos,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
          (by nlinarith [Real.pi_pos, (abs_le.mp hrabs).2]))]
    · replace hrpos : r < 0 := not_le.mp hrpos
      have hle0 : Real.sin (Real.pi * r) ≤ 0 := by
        have h1 : 0 ≤ Real.sin (Real.pi * (-r)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
            (by nlinarith [Real.pi_pos, (abs_le.mp hrabs).1])
        rw [show Real.pi * (-r) = -(Real.pi * r) by ring, Real.sin_neg] at h1
        linarith
      rw [abs_of_neg hrpos, abs_of_nonpos hle0,
        show Real.pi * -r = -(Real.pi * r) by ring, Real.sin_neg]
  have hjordan : 2 * |r| ≤ Real.sin (Real.pi * |r|) := by
    have hj := Real.le_sin_mul (x := 2 * |r|) (by positivity) (by nlinarith [hrabs])
    rwa [show Real.pi / 2 * (2 * |r|) = Real.pi * |r| by ring] at hj
  calc 2 * |α - round α| = 2 * |r| := by rw [hr]
    _ ≤ Real.sin (Real.pi * |r|) := hjordan
    _ = |Real.sin (Real.pi * r)| := hpr.symm
    _ = |Real.sin (Real.pi * α)| := habs1.symm
set_option maxHeartbeats 1000000 in
lemma exp_sum_bound (α : ℝ) (hα : Real.sin (Real.pi * α) ≠ 0) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, e (n * α)‖ ≤ 1 / (2 * |α - round α|) := by
  have h2 := two_dist_le_abs_sin α
  have hd : (0 : ℝ) < 2 * |α - round α| := by
    rcases (abs_nonneg (α - (round α : ℝ))).lt_or_eq with h | h
    · positivity
    · exfalso; apply hα
      have hz : α - (round α : ℝ) = 0 := abs_eq_zero.mp h.symm
      have hαeq : α = (round α : ℝ) := by linarith
      rw [hαeq, show Real.pi * (round α : ℝ) = (round α : ℝ) * Real.pi by ring,
        Real.sin_int_mul_pi]
  exact le_trans (exp_sum_le_sin α hα N) (one_div_le_one_div_of_le hd h2)
set_option maxHeartbeats 1000000 in
lemma exp_sum_trivial (α : ℝ) (N : ℕ) : ‖∑ n ∈ Finset.range N, e (n * α)‖ ≤ N := by
  calc ‖∑ n ∈ Finset.range N, e (n * α)‖
      ≤ ∑ n ∈ Finset.range N, ‖e (n * α)‖ := norm_sum_le _ _
    _ = N := by simp [e_norm]
set_option maxHeartbeats 1000000 in
lemma exp_sum_min_bound (β : ℝ) (M : ℕ) :
    ‖∑ n ∈ Finset.range M, e (n * β)‖
      ≤ (if β - round β = 0 then (M : ℝ)
         else min (M : ℝ) (1 / (2 * |β - round β|))) := by
  split
  · exact exp_sum_trivial β M
  · rename_i hne
    apply le_min (exp_sum_trivial β M)
    have hsin : Real.sin (Real.pi * β) ≠ 0 := by
      intro h0
      apply hne
      rw [Real.sin_eq_zero_iff] at h0
      obtain ⟨n, hn⟩ := h0
      have h2 : Real.pi * (n : ℝ) = Real.pi * β := by linear_combination hn
      have hβ : β = (n : ℝ) := (mul_left_cancel₀ Real.pi_ne_zero h2).symm
      rw [hβ, round_intCast]
      ring
    exact exp_sum_bound β hsin M
set_option maxHeartbeats 1000000 in
def MajorArcs (P Q : ℕ) : Set ℝ :=
  ⋃ q ∈ Set.Icc 1 P, ⋃ a : ℤ, Metric.closedBall ((a : ℝ) / q) (1 / (q * (Q + 1)))
set_option maxHeartbeats 1000000 in
noncomputable def minorCsup (N U V P Q : ℕ) : ℝ :=
  2 * Real.log (N + 1) * ((2 * (N : ℝ) / P) * (1 + Real.log U)
      + (16 * U + 4 * Q) * (2 + Real.log (2 * Q)) + U)
  + Real.log (U * V) * ((2 * (N : ℝ) / P) * (1 + Real.log (U * V))
      + (16 * (U * V) + 4 * Q) * (2 + Real.log (2 * Q)))
  + (V : ℝ) * Real.log V
  + Real.log N * (4 * Real.sqrt 10 * N / Real.sqrt (V + 1)
      + Real.sqrt 32 * N * ((Nat.log 2 N + 1 : ℕ) : ℝ) / Real.sqrt P
      + 64 * N * Real.sqrt (1 + Real.log (2 * Q)) / Real.sqrt U
      + 6 * ((Nat.log 2 N + 1 : ℕ) : ℝ) * Real.sqrt (N * Q * (1 + Real.log (2 * Q))))
namespace MinSum
open Finset
set_option maxHeartbeats 1000000 in
lemma dist_round_le (x y : ℝ) :
    |x - round x| ≤ |x - y| + |y - round y| := by
  calc |x - round x| ≤ |x - round y| := round_le x (round y)
    _ = |(x - y) + (y - round y)| := by ring_nf
    _ ≤ |x - y| + |y - round y| := abs_add_le _ _
set_option maxHeartbeats 1000000 in
lemma dist_int_div_ge (m : ℤ) (q : ℕ) (hq : 0 < q) (hnd : ¬ (q : ℤ) ∣ m) :
    1 / (q : ℝ) ≤ |(m : ℝ) / q - round ((m : ℝ) / q)| := by
  set r : ℤ := m - q * round ((m : ℝ) / q) with hr
  have hrne : r ≠ 0 := by
    intro h
    apply hnd
    refine ⟨round ((m : ℝ) / q), ?_⟩
    omega
  have h1 : (1 : ℤ) ≤ |r| := Int.one_le_abs hrne
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have heq : (m : ℝ) / q - round ((m : ℝ) / q) = (r : ℝ) / q := by
    rw [hr]
    push_cast
    field_simp
  rw [heq, abs_div, abs_of_nonneg hqR.le]
  gcongr
  · exact_mod_cast h1
set_option maxHeartbeats 1000000 in
lemma sum_one_div_le (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k ≤ 1 + Real.log n := by
  have h1 : ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k = ((harmonic n : ℚ) : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    simp [one_div]
  rw [h1]
  exact harmonic_le_one_add_log n
set_option maxHeartbeats 1000000 in
lemma spaced_floor_sign_injOn {ι : Type*} (s : Finset ι) (x : ι → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hspace : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |(x i - x j) - round (x i - x j)|) :
    Set.InjOn (fun i =>
      ((⌊2 * |x i - round (x i)| / δ⌋₊, decide (0 ≤ x i - round (x i))) : ℕ × Bool))
      (s : Set ι) := by
  intro i hi j hj hij
  by_contra hne
  have hsp := hspace i hi j hj hne
  set fi : ℝ := x i - round (x i) with hfi
  set fj : ℝ := x j - round (x j) with hfj
  have hk : ⌊2 * |fi| / δ⌋₊ = ⌊2 * |fj| / δ⌋₊ := by
    have := congrArg Prod.fst hij; simpa using this
  have hb : (0 ≤ fi) ↔ (0 ≤ fj) := by
    have := congrArg Prod.snd hij
    simp only [decide_eq_decide] at this
    exact this

  have ha0 : 0 ≤ 2 * |fi| / δ := by positivity
  have hb0 : 0 ≤ 2 * |fj| / δ := by positivity
  have habs : |(|fi| - |fj|)| < δ / 2 := by
    have h1 : 2 * |fi| / δ < ⌊2 * |fi| / δ⌋₊ + 1 := Nat.lt_floor_add_one _
    have h2 : (⌊2 * |fj| / δ⌋₊ : ℝ) ≤ 2 * |fj| / δ := Nat.floor_le hb0
    have h3 : 2 * |fj| / δ < ⌊2 * |fj| / δ⌋₊ + 1 := Nat.lt_floor_add_one _
    have h4 : (⌊2 * |fi| / δ⌋₊ : ℝ) ≤ 2 * |fi| / δ := Nat.floor_le ha0
    rw [hk] at h1 h4
    have hd1 : 2 * |fi| / δ - 2 * |fj| / δ < 1 := by linarith
    have hd2 : 2 * |fj| / δ - 2 * |fi| / δ < 1 := by linarith
    have hd1' : 2 * |fi| - 2 * |fj| < δ :=
      (div_lt_one hδ).mp (by rw [sub_div]; linarith [hd1])
    have hd2' : 2 * |fj| - 2 * |fi| < δ :=
      (div_lt_one hδ).mp (by rw [sub_div]; linarith [hd2])
    rw [abs_lt]
    constructor <;> linarith

  have hsame : |fi - fj| < δ := by
    by_cases hpos : 0 ≤ fi
    · have hpj : 0 ≤ fj := hb.mp hpos
      calc |fi - fj| = |(|fi| - |fj|)| := by rw [abs_of_nonneg hpos, abs_of_nonneg hpj]
        _ < δ / 2 := habs
        _ < δ := by linarith
    · have hneg : fi < 0 := not_le.mp hpos
      have hnj : fj < 0 := by
        by_contra hc
        exact absurd (hb.mpr (not_lt.mp hc)) hpos
      calc |fi - fj| = |(|fi| - |fj|)| := by
            rw [abs_of_neg hneg, abs_of_neg hnj, ← abs_neg]; ring_nf
        _ < δ / 2 := habs
        _ < δ := by linarith

  have hmin : |(x i - x j) - round (x i - x j)| ≤ |fi - fj| := by
    have heq : fi - fj = (x i - x j) - ((round (x i) - round (x j) : ℤ) : ℝ) := by
      push_cast; rw [hfi, hfj]; ring
    calc |(x i - x j) - round (x i - x j)|
        ≤ |(x i - x j) - ((round (x i) - round (x j) : ℤ) : ℝ)| :=
          round_le (x i - x j) (round (x i) - round (x j))
      _ = |fi - fj| := by rw [heq]
  linarith
set_option maxHeartbeats 1000000 in
lemma spaced_min_sum_le {ι : Type*} (s : Finset ι) (x : ι → ℝ) (δ V : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hV : 0 ≤ V)
    (hspace : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |(x i - x j) - round (x i - x j)|) :
    ∑ i ∈ s, (if x i - round (x i) = 0 then V
              else min V (1 / (2 * |x i - round (x i)|)))
      ≤ 2 * V + (2 / δ) * (1 + Real.log (1 / δ)) := by
  classical
  set K : ℕ := ⌊1 / δ⌋₊ with hK
  set φ : ι → ℕ × Bool := fun i =>
    (⌊2 * |x i - round (x i)| / δ⌋₊, decide (0 ≤ x i - round (x i))) with hφ
  set W : ℕ × Bool → ℝ := fun p => if p.1 = 0 then V else 1 / (p.1 * δ) with hW
  have hW0 : ∀ p, 0 ≤ W p := by
    intro p
    rw [hW]
    dsimp only
    split
    · exact hV
    · rename_i h
      have hp : (0 : ℝ) < p.1 := by exact_mod_cast Nat.pos_of_ne_zero h
      positivity

  have hterm : ∀ i ∈ s, (if x i - round (x i) = 0 then V
      else min V (1 / (2 * |x i - round (x i)|))) ≤ W (φ i) := by
    intro i _
    by_cases hf0 : x i - round (x i) = 0
    · rw [if_pos hf0, hW, hφ]
      dsimp only
      rw [hf0]
      simp
    · rw [if_neg hf0]
      by_cases hk : ⌊2 * |x i - round (x i)| / δ⌋₊ = 0
      · have : W (φ i) = V := by rw [hW, hφ]; dsimp only; rw [if_pos hk]
        rw [this]
        exact min_le_left _ _
      · have habs : 0 < |x i - round (x i)| := abs_pos.mpr hf0
        have hkle : (⌊2 * |x i - round (x i)| / δ⌋₊ : ℝ)
            ≤ 2 * |x i - round (x i)| / δ := Nat.floor_le (by positivity)
        have h1 : (⌊2 * |x i - round (x i)| / δ⌋₊ : ℝ) * δ ≤ 2 * |x i - round (x i)| := by
          have := mul_le_mul_of_nonneg_right hkle hδ.le
          rwa [div_mul_cancel₀ _ (ne_of_gt hδ)] at this
        have hkpos : (0 : ℝ) < (⌊2 * |x i - round (x i)| / δ⌋₊ : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero hk
        have h2 : 1 / (2 * |x i - round (x i)|)
            ≤ 1 / ((⌊2 * |x i - round (x i)| / δ⌋₊ : ℝ) * δ) :=
          one_div_le_one_div_of_le (by positivity) h1
        have h3 : W (φ i) = 1 / ((⌊2 * |x i - round (x i)| / δ⌋₊ : ℝ) * δ) := by
          rw [hW, hφ]; dsimp only; rw [if_neg hk]
        rw [h3]
        exact le_trans (min_le_right _ _) h2

  have himg : s.image φ ⊆ (Finset.range (K + 1)) ×ˢ (Finset.univ : Finset Bool) := by
    intro p hp
    simp only [Finset.mem_image] at hp
    obtain ⟨i, _, rfl⟩ := hp
    rw [Finset.mem_product]
    refine ⟨?_, Finset.mem_univ _⟩
    rw [Finset.mem_range, Nat.lt_succ_iff, hK]
    apply Nat.floor_mono
    have hhalf : |x i - round (x i)| ≤ 1 / 2 := abs_sub_round (x i)
    have : 2 * |x i - round (x i)| ≤ 1 := by linarith
    exact div_le_div_of_nonneg_right this hδ.le

  calc ∑ i ∈ s, (if x i - round (x i) = 0 then V
        else min V (1 / (2 * |x i - round (x i)|)))
      ≤ ∑ i ∈ s, W (φ i) := Finset.sum_le_sum hterm
    _ = ∑ p ∈ s.image φ, W p := by
        rw [Finset.sum_image]
        intro a ha b hb hab
        exact spaced_floor_sign_injOn s x δ hδ hspace ha hb hab
    _ ≤ ∑ p ∈ (Finset.range (K + 1)) ×ˢ (Finset.univ : Finset Bool), W p :=
        Finset.sum_le_sum_of_subset_of_nonneg himg (fun p _ _ => hW0 p)
    _ = ∑ k ∈ Finset.range (K + 1), ∑ b : Bool, W (k, b) := by rw [Finset.sum_product]
    _ = ∑ k ∈ Finset.range (K + 1), 2 * (if k = 0 then V else 1 / (k * δ)) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Fintype.sum_bool, hW]
        dsimp only
        ring
    _ = 2 * V + 2 * ∑ k ∈ Finset.Icc 1 K, 1 / ((k : ℝ) * δ) := by
        have hsplit : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
          ext k
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
          omega
        rw [hsplit, Finset.sum_insert (by simp)]
        rw [if_pos rfl]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        simp only [Finset.mem_Icc] at hk
        rw [if_neg (by omega)]
    _ ≤ 2 * V + (2 / δ) * (1 + Real.log (1 / δ)) := by
        have hδinv : (0 : ℝ) < 1 / δ := by positivity
        have hKle : (K : ℝ) ≤ 1 / δ := by
          rw [hK]; exact Nat.floor_le hδinv.le
        have hK1 : 1 ≤ K := by
          rw [hK]
          apply Nat.le_floor
          rw [Nat.cast_one]
          rw [le_div_iff₀ hδ]
          linarith
        have h1 : ∑ k ∈ Finset.Icc 1 K, 1 / ((k : ℝ) * δ)
            = (1 / δ) * ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / k := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          simp only [Finset.mem_Icc] at hk
          have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk.1
          field_simp
        have h2 := sum_one_div_le K
        have h3 : Real.log K ≤ Real.log (1 / δ) := by
          apply Real.log_le_log (by exact_mod_cast hK1) hKle
        have hlog0 : 0 ≤ Real.log (1 / δ) := by
          apply Real.log_nonneg
          rw [le_div_iff₀ hδ]
          linarith
        rw [h1]
        have h4 : ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / k ≤ 1 + Real.log (1 / δ) := by linarith
        have h5 : (1 / δ) * ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / k
            ≤ (1 / δ) * (1 + Real.log (1 / δ)) := by
          apply mul_le_mul_of_nonneg_left h4 hδinv.le
        have h6 : (2 : ℝ) / δ = 2 * (1 / δ) := by ring
        rw [h6]
        linarith
set_option maxHeartbeats 1000000 in
lemma block_spaced (a q : ℕ) (hq : 0 < q) (ha : Nat.Coprime a q) (α : ℝ)
    (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (M L : ℕ) (hL : 2 * L ≤ q) :
    ∀ i ∈ Finset.Ico M (M + L), ∀ j ∈ Finset.Ico M (M + L), i ≠ j →
      1 / (2 * (q : ℝ)) ≤
        |((i : ℝ) * α - (j : ℝ) * α) - round ((i : ℝ) * α - (j : ℝ) * α)| := by
  intro i hi j hj hij
  simp only [Finset.mem_Ico] at hi hj
  set d : ℤ := (i : ℤ) - j with hd
  have hdne : d ≠ 0 := by rw [hd]; omega
  have hdabs : |d| ≤ (L : ℤ) := abs_le.mpr ⟨by omega, by omega⟩

  have hnd : ¬ (q : ℤ) ∣ d * a := by
    intro hdvd
    have hu : IsUnit ((a : ZMod q)) := (ZMod.isUnit_iff_coprime a q).mpr ha
    have h0 : ((d * (a : ℤ) : ℤ) : ZMod q) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hdvd
    push_cast at h0
    have hd0 : ((d : ℤ) : ZMod q) = 0 := (hu.mul_left_eq_zero).mp h0
    have hqd : (q : ℤ) ∣ d := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hd0
    have hqle : (q : ℤ) ≤ |d| := Int.le_of_dvd (abs_pos.mpr hdne) ((dvd_abs _ _).mpr hqd)
    have : (q : ℤ) ≤ (L : ℤ) := le_trans hqle hdabs
    omega

  have hsep : 1 / (q : ℝ) ≤ |((d * a : ℤ) : ℝ) / q - round (((d * a : ℤ) : ℝ) / q)| :=
    dist_int_div_ge (d * a) q hq hnd

  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hpert : |((i : ℝ) * α - (j : ℝ) * α) - ((d * a : ℤ) : ℝ) / q| ≤ 1 / (2 * (q : ℝ)) := by
    have h1 : (i : ℝ) * α - (j : ℝ) * α = (d : ℝ) * α := by
      rw [hd]; push_cast; ring
    have h2 : ((d * a : ℤ) : ℝ) / q = (d : ℝ) * ((a : ℝ) / q) := by
      push_cast; ring
    rw [h1, h2, ← mul_sub, abs_mul]
    have h3 : |(d : ℝ)| ≤ (L : ℝ) := by
      rw [← Int.cast_abs]
      exact_mod_cast hdabs
    have hL' : (2 : ℝ) * L ≤ q := by exact_mod_cast hL
    calc |(d : ℝ)| * |α - (a : ℝ) / q| ≤ (L : ℝ) * (1 / (q : ℝ) ^ 2) := by
          apply mul_le_mul h3 hα (abs_nonneg _) (by positivity)
      _ ≤ 1 / (2 * (q : ℝ)) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith

  have hcomb := dist_round_le (((d * a : ℤ) : ℝ) / q) ((i : ℝ) * α - (j : ℝ) * α)
  rw [abs_sub_comm (((d * a : ℤ) : ℝ) / q) ((i : ℝ) * α - (j : ℝ) * α)] at hcomb
  have hq2R : 1 / (q : ℝ) - 1 / (2 * (q : ℝ)) = 1 / (2 * (q : ℝ)) := by
    field_simp
    ring
  linarith [hsep, hpert, hcomb, hq2R]
set_option maxHeartbeats 1000000 in
lemma range_min_sum_le (a q : ℕ) (hq : 2 ≤ q) (ha : Nat.Coprime a q) (α : ℝ)
    (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (V : ℝ) (hV : 0 ≤ V) (M R : ℕ) :
    ∑ h ∈ Finset.Ico M (M + R),
      (if (h : ℝ) * α - round ((h : ℝ) * α) = 0 then V
       else min V (1 / (2 * |(h : ℝ) * α - round ((h : ℝ) * α)|)))
      ≤ ((R / (q / 2) + 1 : ℕ) : ℝ) * (2 * V + 4 * q * (1 + Real.log (2 * q))) := by
  set L : ℕ := q / 2 with hLdef
  have hL0 : 0 < L := Nat.div_pos hq (by norm_num)
  have h2L : 2 * L ≤ q := by
    have := Nat.div_mul_le_self q 2
    omega
  set T : ℕ := R / L + 1 with hT
  set w : ℕ → ℝ := fun h =>
    (if (h : ℝ) * α - round ((h : ℝ) * α) = 0 then V
     else min V (1 / (2 * |(h : ℝ) * α - round ((h : ℝ) * α)|))) with hw
  have hw0 : ∀ h, 0 ≤ w h := by
    intro h
    rw [hw]
    dsimp only
    split
    · exact hV
    · exact le_min hV (by positivity)
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)

  have hcover : Finset.Ico M (M + R) ⊆
      (Finset.range T).biUnion (fun t => Finset.Ico (M + t * L) (M + t * L + L)) := by
    intro h hh
    simp only [Finset.mem_Ico] at hh
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hh.1
    have hnR : n < R := by omega
    rw [Finset.mem_biUnion]
    refine ⟨n / L, ?_, ?_⟩
    · rw [Finset.mem_range, hT]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hnR.le)
    · obtain ⟨P, hP⟩ : ∃ P, P = n / L * L := ⟨_, rfl⟩
      obtain ⟨m, hm⟩ : ∃ m, m = n % L := ⟨_, rfl⟩
      have h1 : P ≤ n := hP ▸ Nat.div_mul_le_self n L
      have hdm : P + m = n := by rw [hP, hm]; exact Nat.div_add_mod' n L
      have hmod : m < L := hm ▸ Nat.mod_lt n hL0
      rw [Finset.mem_Ico, ← hP]
      omega

  have hdisj : (↑(Finset.range T) : Set ℕ).PairwiseDisjoint
      (fun t => Finset.Ico (M + t * L) (M + t * L + L)) := by
    intro t₁ _ t₂ _ hne
    apply Finset.disjoint_left.mpr
    intro h h1 h2
    simp only [Finset.mem_Ico] at h1 h2
    obtain ⟨P₁, hP₁⟩ : ∃ P, P = t₁ * L := ⟨_, rfl⟩
    obtain ⟨P₂, hP₂⟩ : ∃ P, P = t₂ * L := ⟨_, rfl⟩
    rw [← hP₁] at h1
    rw [← hP₂] at h2
    rcases Nat.lt_or_ge t₁ t₂ with hlt | hge
    · have h5 : P₁ + L ≤ P₂ := by
        rw [hP₁, hP₂, ← Nat.succ_mul]
        exact Nat.mul_le_mul_right L (Nat.succ_le_of_lt hlt)
      omega
    · have hlt2 : t₂ < t₁ := lt_of_le_of_ne hge (Ne.symm hne)
      have h5 : P₂ + L ≤ P₁ := by
        rw [hP₁, hP₂, ← Nat.succ_mul]
        exact Nat.mul_le_mul_right L (Nat.succ_le_of_lt hlt2)
      omega

  have hblock : ∀ t : ℕ, ∑ h ∈ Finset.Ico (M + t * L) (M + t * L + L), w h
      ≤ 2 * V + 4 * (q : ℝ) * (1 + Real.log (2 * q)) := by
    intro t
    have hδpos : (0 : ℝ) < 1 / (2 * (q : ℝ)) := by positivity
    have hδ1 : 1 / (2 * (q : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    have hsp := block_spaced a q (by omega) ha α hα (M + t * L) L h2L
    have happ := spaced_min_sum_le (Finset.Ico (M + t * L) (M + t * L + L))
      (fun h : ℕ => (h : ℝ) * α) (1 / (2 * (q : ℝ))) V hδpos hδ1 hV hsp
    have e1 : (2 : ℝ) / (1 / (2 * (q : ℝ))) = 4 * q := by
      field_simp
      ring
    have e2 : (1 : ℝ) / (1 / (2 * (q : ℝ))) = 2 * q := by
      field_simp
    rw [e1, e2] at happ
    exact happ

  calc ∑ h ∈ Finset.Ico M (M + R), w h
      ≤ ∑ h ∈ (Finset.range T).biUnion
          (fun t => Finset.Ico (M + t * L) (M + t * L + L)), w h :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover (fun h _ _ => hw0 h)
    _ = ∑ t ∈ Finset.range T, ∑ h ∈ Finset.Ico (M + t * L) (M + t * L + L), w h :=
        Finset.sum_biUnion hdisj
    _ ≤ ∑ _t ∈ Finset.range T, (2 * V + 4 * (q : ℝ) * (1 + Real.log (2 * q))) :=
        Finset.sum_le_sum (fun t _ => hblock t)
    _ = (T : ℝ) * (2 * V + 4 * (q : ℝ) * (1 + Real.log (2 * q))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ((R / (q / 2) + 1 : ℕ) : ℝ) * (2 * V + 4 * q * (1 + Real.log (2 * q))) := by
        rw [hT, hLdef]
set_option maxHeartbeats 1000000 in
lemma exp_sum_Ico_min_bound (β : ℝ) (A B : ℕ) :
    ‖∑ d ∈ Finset.Ico A B, e (d * β)‖
      ≤ (if β - round β = 0 then ((B - A : ℕ) : ℝ)
         else min ((B - A : ℕ) : ℝ) (1 / (2 * |β - round β|))) := by
  have hshift : ∑ d ∈ Finset.Ico A B, e (d * β)
      = e (A * β) * ∑ k ∈ Finset.range (B - A), e (k * β) := by
    rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [e_add]
    congr 1
    push_cast
    ring
  rw [hshift, norm_mul, e_norm, one_mul]
  exact exp_sum_min_bound β (B - A)
set_option maxHeartbeats 1000000 in
lemma dist_round_neg (β : ℝ) : |(-β) - round (-β)| = |β - round β| := by
  apply le_antisymm
  · calc |(-β) - round (-β)| ≤ |(-β) - ((-(round β) : ℤ) : ℝ)| := round_le (-β) (-(round β))
      _ = |β - round β| := by push_cast; rw [← abs_neg]; ring_nf
  · calc |β - round β| ≤ |β - ((-(round (-β)) : ℤ) : ℝ)| := round_le β (-(round (-β)))
      _ = |(-β) - round (-β)| := by push_cast; rw [← abs_neg]; ring_nf
set_option maxHeartbeats 1000000 in
lemma diff_count_le (F : ℤ → ℝ) (hF : ∀ h, 0 ≤ F h) (M : ℕ) :
    ∑ m₁ ∈ Finset.range M, ∑ m₂ ∈ Finset.range M, F ((m₁ : ℤ) - m₂)
      ≤ (M : ℝ) * ∑ h ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1), F h := by
  classical
  have h1 : ∑ m₁ ∈ Finset.range M, ∑ m₂ ∈ Finset.range M, F ((m₁ : ℤ) - m₂)
      = ∑ p ∈ Finset.range M ×ˢ Finset.range M, F ((p.1 : ℤ) - p.2) := by
    rw [Finset.sum_product]
  rw [h1]
  calc ∑ p ∈ Finset.range M ×ˢ Finset.range M, F ((p.1 : ℤ) - p.2)
      = ∑ h ∈ (Finset.range M ×ˢ Finset.range M).image (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2),
          ((Finset.range M ×ˢ Finset.range M).filter
            (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2 = h)).card • F h :=
        Finset.sum_comp _ _
    _ ≤ ∑ h ∈ (Finset.range M ×ˢ Finset.range M).image (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2),
          (M : ℝ) * F h := by
        apply Finset.sum_le_sum
        intro h _
        rw [nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (hF h)
        have hcard : ((Finset.range M ×ˢ Finset.range M).filter
            (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2 = h)).card ≤ (Finset.range M).card := by
          apply Finset.card_le_card_of_injOn (fun p => p.1)
          · intro p hp
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
            exact hp.1.1
          · intro p hp p' hp' hpp
            rw [Finset.mem_coe, Finset.mem_filter] at hp hp'
            have hpp' : p.1 = p'.1 := hpp
            have e1 := hp.2
            have e2 := hp'.2
            have h2 : (p.2 : ℤ) = (p'.2 : ℤ) := by omega
            exact Prod.ext hpp' (by exact_mod_cast h2)
        rw [Finset.card_range] at hcard
        exact_mod_cast hcard
    _ ≤ ∑ h ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1), (M : ℝ) * F h := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro h hh
          simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range] at hh
          obtain ⟨p, ⟨hp1, hp2⟩, rfl⟩ := hh
          rw [Finset.mem_Icc]
          omega
        · intro h _ _
          exact mul_nonneg (by positivity) (hF h)
    _ = (M : ℝ) * ∑ h ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1), F h :=
        (Finset.mul_sum _ _ _).symm
set_option maxHeartbeats 1000000 in
lemma abel_exp_sum (w : ℕ → ℝ) (hw0 : ∀ m, 0 ≤ w m) (hwmono : Monotone w)
    (W : ℝ) (hW : ∀ m, w m ≤ W) (β : ℝ) (M : ℕ) :
    ‖∑ m ∈ Finset.range M, (w m : ℂ) * e (m * β)‖
      ≤ 2 * W * (if β - round β = 0 then (M : ℝ)
                 else min (M : ℝ) (1 / (2 * |β - round β|))) := by
  have hW0 : 0 ≤ W := le_trans (hw0 0) (hW 0)
  set cap : ℝ := (if β - round β = 0 then (M : ℝ)
                  else min (M : ℝ) (1 / (2 * |β - round β|))) with hcap
  have hcap0 : 0 ≤ cap := by
    rw [hcap]
    split
    · positivity
    · exact le_min (by positivity) (by positivity)
  have hZ : ∀ k, k ≤ M → ‖∑ j ∈ Finset.range k, e (j * β)‖ ≤ cap := by
    intro k hk
    have h1 := exp_sum_min_bound β k
    rw [hcap]
    have hkM : ((k : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk
    split
    · rename_i h0
      rw [if_pos h0] at h1
      linarith
    · rename_i h0
      rw [if_neg h0] at h1
      exact le_trans h1 (min_le_min hkM le_rfl)
  rcases Nat.eq_zero_or_pos M with hM0 | hM1
  · subst hM0
    simp only [Finset.range_zero, Finset.sum_empty, norm_zero]
    positivity
  have habel : ∑ m ∈ Finset.range M, (w m : ℂ) * e (m * β)
      = (w (M - 1) : ℂ) * ∑ j ∈ Finset.range M, e (j * β)
        - ∑ i ∈ Finset.range (M - 1),
            ((w (i + 1) : ℂ) - w i) * ∑ j ∈ Finset.range (i + 1), e (j * β) := by
    have := Finset.sum_range_by_parts (f := fun m => ((w m : ℝ) : ℂ))
      (g := fun m => e (m * β)) (n := M)
    simpa only [smul_eq_mul] using this
  rw [habel]
  calc ‖(w (M - 1) : ℂ) * ∑ j ∈ Finset.range M, e (j * β)
        - ∑ i ∈ Finset.range (M - 1),
            ((w (i + 1) : ℂ) - w i) * ∑ j ∈ Finset.range (i + 1), e (j * β)‖
      ≤ ‖(w (M - 1) : ℂ) * ∑ j ∈ Finset.range M, e (j * β)‖
        + ‖∑ i ∈ Finset.range (M - 1),
            ((w (i + 1) : ℂ) - w i) * ∑ j ∈ Finset.range (i + 1), e (j * β)‖ :=
        norm_sub_le _ _
    _ ≤ W * cap + ∑ i ∈ Finset.range (M - 1),
          (w (i + 1) - w i) * cap := by
        apply add_le_add
        · rw [norm_mul, Complex.norm_real]
          have h1 : |w (M - 1)| ≤ W := by rw [abs_of_nonneg (hw0 _)]; exact hW _
          exact mul_le_mul h1 (hZ M le_rfl) (norm_nonneg _) hW0
        · calc ‖∑ i ∈ Finset.range (M - 1),
                ((w (i + 1) : ℂ) - w i) * ∑ j ∈ Finset.range (i + 1), e (j * β)‖
              ≤ ∑ i ∈ Finset.range (M - 1),
                ‖((w (i + 1) : ℂ) - w i) * ∑ j ∈ Finset.range (i + 1), e (j * β)‖ :=
                norm_sum_le _ _
            _ ≤ ∑ i ∈ Finset.range (M - 1), (w (i + 1) - w i) * cap := by
                apply Finset.sum_le_sum
                intro i hi
                simp only [Finset.mem_range] at hi
                rw [norm_mul]
                have hcast : ((w (i + 1) : ℂ) - w i) = ((w (i + 1) - w i : ℝ) : ℂ) := by
                  push_cast; ring
                rw [hcast, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg (by linarith [hwmono (Nat.le_succ i)] : (0:ℝ) ≤ w (i+1) - w i)]
                apply mul_le_mul_of_nonneg_left _ (by linarith [hwmono (Nat.le_succ i)])
                exact hZ (i + 1) (by omega)
    _ = W * cap + (w (M - 1) - w 0) * cap := by
        congr 1
        rw [← Finset.sum_mul]
        congr 1
        exact Finset.sum_range_sub (fun i => w i) (M - 1)
    _ ≤ W * cap + W * cap := by
        have h4 : w (M - 1) - w 0 ≤ W := by linarith [hW (M - 1), hw0 0]
        have h5 := mul_le_mul_of_nonneg_right h4 hcap0
        linarith
    _ = 2 * W * cap := by ring
set_option maxHeartbeats 1000000 in
open ArithmeticFunction in
lemma sum_Ioc_mul_weight (f g : ArithmeticFunction ℝ) (w : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Finset.Ioc 0 N, ((f * g) n : ℂ) * w n
      = ∑ x ∈ (Finset.Ioc 0 N ×ˢ Finset.Ioc 0 N).filter (fun x => x.1 * x.2 ≤ N),
          (f x.1 : ℂ) * (g x.2 : ℂ) * w (x.1 * x.2) := by
  have step1 : ∑ n ∈ Finset.Ioc 0 N, ((f * g) n : ℂ) * w n
      = ∑ n ∈ Finset.Ioc 0 N,
          ∑ x ∈ (Finset.Ioc 0 N ×ˢ Finset.Ioc 0 N).filter (fun x => x.1 * x.2 = n),
            (f x.1 : ℂ) * (g x.2 : ℂ) * w (x.1 * x.2) := by
    apply Finset.sum_congr rfl
    intro n hn
    simp only [Finset.mem_Ioc] at hn
    have hexp : ((f * g) n : ℂ) * w n
        = ∑ x ∈ n.divisorsAntidiagonal, (f x.1 : ℂ) * (g x.2 : ℂ) * w n := by
      rw [ArithmeticFunction.mul_apply]
      push_cast
      rw [Finset.sum_mul]
    rw [hexp, Nat.divisorsAntidiagonal_eq_prod_filter_of_le hn.1.ne' hn.2]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [Finset.mem_filter] at hx
    rw [hx.2]
  rw [step1]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  simp only [Finset.mem_product, Finset.mem_Ioc] at hx
  have hpos : 0 < x.1 * x.2 := Nat.mul_pos hx.1.1 hx.2.1
  rw [Finset.sum_ite_eq (Finset.Ioc 0 N) (x.1 * x.2)
    (fun _ => (f x.1 : ℂ) * (g x.2 : ℂ) * w (x.1 * x.2))]
  simp only [Finset.mem_Ioc]
  congr 1
  simp only [eq_iff_iff]
  constructor
  · intro h; exact h.2
  · intro h; exact ⟨hpos, h⟩
set_option maxHeartbeats 1000000 in
lemma cap_symmetric_sum_le (a q : ℕ) (hq : 2 ≤ q) (ha : Nat.Coprime a q) (α : ℝ)
    (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) (W : ℝ) (hW : 0 ≤ W) (M : ℕ) :
    ∑ h ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
      (if (h : ℝ) * α - round ((h : ℝ) * α) = 0 then W
       else min W (1 / (2 * |(h : ℝ) * α - round ((h : ℝ) * α)|)))
      ≤ W + 2 * ((((M - 1 : ℕ)) / (q / 2) + 1 : ℕ) : ℝ)
          * (2 * W + 4 * q * (1 + Real.log (2 * q))) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hlog0 : (0 : ℝ) ≤ Real.log (2 * q) := by
    apply Real.log_nonneg
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  set w : ℤ → ℝ := fun h =>
    (if (h : ℝ) * α - round ((h : ℝ) * α) = 0 then W
     else min W (1 / (2 * |(h : ℝ) * α - round ((h : ℝ) * α)|))) with hw
  have hw0 : ∀ h, 0 ≤ w h := by
    intro h
    rw [hw]
    dsimp only
    split
    · exact hW
    · exact le_min hW (by positivity)
  have hweven : ∀ h : ℤ, w (-h) = w h := by
    intro h
    rw [hw]
    dsimp only
    have hcast : ((-h : ℤ) : ℝ) * α = -((h : ℝ) * α) := by push_cast; ring
    rw [hcast]
    have hd := dist_round_neg ((h : ℝ) * α)
    by_cases h0 : (h : ℝ) * α - round ((h : ℝ) * α) = 0
    · have h0' : -((h : ℝ) * α) - round (-((h : ℝ) * α)) = 0 := by
        have := hd
        rw [abs_eq_zero.mpr h0] at this
        exact abs_eq_zero.mp this
      rw [if_pos h0, if_pos h0']
    · have h0' : ¬ (-((h : ℝ) * α) - round (-((h : ℝ) * α)) = 0) := by
        intro hc
        apply h0
        have := hd
        rw [abs_eq_zero.mpr hc] at this
        exact abs_eq_zero.mp this.symm
      rw [if_neg h0, if_neg h0', hd]
  rcases Nat.eq_zero_or_pos M with hM0 | hM1
  · subst hM0
    simp only [Nat.cast_zero, neg_zero, zero_add, zero_sub]
    rw [show Finset.Icc (1 : ℤ) (-1) = ∅ from Finset.Icc_eq_empty (by omega)]
    simp only [Finset.sum_empty]
    have h1 : (0 : ℝ) ≤ 2 * W + 4 * q * (1 + Real.log (2 * q)) := by
      have : (0 : ℝ) ≤ 4 * q * (1 + Real.log (2 * q)) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    have h2 : (0 : ℝ) ≤ 2 * ((((0 - 1 : ℕ)) / (q / 2) + 1 : ℕ) : ℝ)
        * (2 * W + 4 * q * (1 + Real.log (2 * q))) := by
      apply mul_nonneg (by positivity) h1
    linarith
  have hsplit : Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1)
      = (Finset.Icc (-(M : ℤ) + 1) (-1)) ∪ insert 0 (Finset.Icc 1 ((M : ℤ) - 1)) := by
    ext h
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]
    omega
  have hdisj : Disjoint (Finset.Icc (-(M : ℤ) + 1) (-1))
      (insert 0 (Finset.Icc 1 ((M : ℤ) - 1))) := by
    rw [Finset.disjoint_left]
    intro h h1 h2
    simp only [Finset.mem_Icc] at h1
    simp only [Finset.mem_insert, Finset.mem_Icc] at h2
    omega
  have h0notin : (0 : ℤ) ∉ Finset.Icc 1 ((M : ℤ) - 1) := by
    simp only [Finset.mem_Icc]
    omega
  have hrefl : ∑ h ∈ Finset.Icc (-(M : ℤ) + 1) (-1), w h
      = ∑ h ∈ Finset.Icc 1 ((M : ℤ) - 1), w h := by
    apply Finset.sum_nbij' (i := fun h => -h) (j := fun h => -h)
    · intro h hh; simp only [Finset.mem_Icc] at *; omega
    · intro h hh; simp only [Finset.mem_Icc] at *; omega
    · intro h _; ring
    · intro h _; ring
    · intro h _
      rw [← hweven h]
  have hw0val : w 0 = W := by
    rw [hw]
    dsimp only
    rw [if_pos (by simp)]
  have hpos : ∑ h ∈ Finset.Icc 1 ((M : ℤ) - 1), w h
      ≤ ((((M - 1 : ℕ)) / (q / 2) + 1 : ℕ) : ℝ)
          * (2 * W + 4 * q * (1 + Real.log (2 * q))) := by
    have hreidx : ∑ h ∈ Finset.Icc 1 ((M : ℤ) - 1), w h
        = ∑ n ∈ Finset.Ico 1 (1 + (M - 1)),
            (if (n : ℝ) * α - round ((n : ℝ) * α) = 0 then W
             else min W (1 / (2 * |(n : ℝ) * α - round ((n : ℝ) * α)|))) := by
      apply Finset.sum_nbij' (i := fun h : ℤ => h.toNat) (j := fun n : ℕ => (n : ℤ))
      · intro h hh; simp only [Finset.mem_Icc] at hh; simp only [Finset.mem_Ico]; omega
      · intro n hn; simp only [Finset.mem_Ico] at hn; simp only [Finset.mem_Icc]; omega
      · intro h hh; simp only [Finset.mem_Icc] at hh; omega
      · intro n hn; simp only [Finset.mem_Ico] at hn; omega
      · intro h hh
        simp only [Finset.mem_Icc] at hh
        rw [hw]
        dsimp only
        have hcast : ((h.toNat : ℕ) : ℝ) = (h : ℝ) := by
          have := Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ h)
          exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) this
        rw [hcast]
    rw [hreidx]
    exact range_min_sum_le a q hq ha α hα W hW 1 (M - 1)
  calc ∑ h ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1), w h
      = ∑ h ∈ Finset.Icc (-(M : ℤ) + 1) (-1), w h
        + (w 0 + ∑ h ∈ Finset.Icc 1 ((M : ℤ) - 1), w h) := by
        rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert h0notin]
    _ = W + 2 * ∑ h ∈ Finset.Icc 1 ((M : ℤ) - 1), w h := by
        rw [hrefl, hw0val]; ring
    _ ≤ W + 2 * (((((M - 1 : ℕ)) / (q / 2) + 1 : ℕ) : ℝ)
          * (2 * W + 4 * q * (1 + Real.log (2 * q)))) := by
        linarith [hpos]
    _ = W + 2 * ((((M - 1 : ℕ)) / (q / 2) + 1 : ℕ) : ℝ)
          * (2 * W + 4 * q * (1 + Real.log (2 * q))) := by ring
set_option maxHeartbeats 1000000 in
lemma filtered_exp_sum_cap (β : ℝ) (N A B m₁ m₂ : ℕ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    ‖∑ d ∈ (Finset.Ico A B).filter (fun d => d * m₁ ≤ N ∧ d * m₂ ≤ N), e (d * β)‖
      ≤ (if β - round β = 0 then ((B - A : ℕ) : ℝ)
         else min ((B - A : ℕ) : ℝ) (1 / (2 * |β - round β|))) := by
  have hset : (Finset.Ico A B).filter (fun d => d * m₁ ≤ N ∧ d * m₂ ≤ N)
      = Finset.Ico A (min B (min (N / m₁) (N / m₂) + 1)) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Ico, lt_min_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨h1, h2, ?_⟩
      have e1 : d ≤ N / m₁ := Nat.le_div_iff_mul_le hm₁ |>.mpr h3
      have e2 : d ≤ N / m₂ := Nat.le_div_iff_mul_le hm₂ |>.mpr h4
      omega
    · rintro ⟨h1, h2, h3⟩
      have e1 : d ≤ N / m₁ := by omega
      have e2 : d ≤ N / m₂ := by omega
      exact ⟨⟨h1, h2⟩, (Nat.le_div_iff_mul_le hm₁).mp e1, (Nat.le_div_iff_mul_le hm₂).mp e2⟩
  rw [hset]
  have h1 := exp_sum_Ico_min_bound β A (min B (min (N / m₁) (N / m₂) + 1))
  have hsize : ((min B (min (N / m₁) (N / m₂) + 1) - A : ℕ) : ℝ) ≤ ((B - A : ℕ) : ℝ) := by
    have : (min B (min (N / m₁) (N / m₂) + 1) - A : ℕ) ≤ (B - A : ℕ) := by omega
    exact_mod_cast this
  split at h1 <;> rename_i hcase
  · rw [if_pos hcase]
    linarith
  · rw [if_neg hcase]
    exact le_trans h1 (min_le_min hsize le_rfl)
set_option maxHeartbeats 1000000 in
lemma hyperbola_second_moment_expand (g : ℕ → ℝ) (α : ℝ) (N A B V : ℕ) (hA : 0 < A) :
    ∑ d ∈ Finset.Ico A B,
      ‖∑ m ∈ Finset.Ioc V (N / d), (g m : ℂ) * e ((d : ℝ) * (m : ℝ) * α)‖ ^ 2
      ≤ ∑ m₁ ∈ Finset.Ioc V (N / A), ∑ m₂ ∈ Finset.Ioc V (N / A),
          |g m₁| * |g m₂| *
            ‖∑ d ∈ (Finset.Ico A B).filter (fun d => d * m₁ ≤ N ∧ d * m₂ ≤ N),
              e ((d : ℝ) * (((m₁ : ℝ) - m₂) * α))‖ := by

  have hext : ∀ d ∈ Finset.Ico A B,
      ∑ m ∈ Finset.Ioc V (N / d), (g m : ℂ) * e ((d : ℝ) * (m : ℝ) * α)
      = ∑ m ∈ Finset.Ioc V (N / A),
          ((if d * m ≤ N then g m else 0 : ℝ) : ℂ) * e ((d : ℝ) * (m : ℝ) * α) := by
    intro d hd
    simp only [Finset.mem_Ico] at hd
    have hd0 : 0 < d := lt_of_lt_of_le hA hd.1
    have hstep : ∑ m ∈ Finset.Ioc V (N / d), (g m : ℂ) * e ((d : ℝ) * (m : ℝ) * α)
        = ∑ m ∈ Finset.Ioc V (N / d),
            ((if d * m ≤ N then g m else 0 : ℝ) : ℂ) * e ((d : ℝ) * (m : ℝ) * α) := by
      apply Finset.sum_congr rfl
      intro m hm
      simp only [Finset.mem_Ioc] at hm
      rw [if_pos (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd0).mp hm.2)]
    rw [hstep]
    apply Finset.sum_subset
    · intro m hm
      simp only [Finset.mem_Ioc] at hm ⊢
      exact ⟨hm.1, le_trans hm.2 (Nat.div_le_div_left hd.1 hA)⟩
    · intro m hm hnot
      simp only [Finset.mem_Ioc] at hm hnot
      have hgt : N / d < m := by omega
      have hz : ¬ d * m ≤ N := by
        intro hc
        have : m ≤ N / d := (Nat.le_div_iff_mul_le hd0).mpr (by rwa [mul_comm] at hc)
        omega
      rw [if_neg hz]
      simp

  have hid : ∑ d ∈ Finset.Ico A B,
      ((∑ m ∈ Finset.Ioc V (N / A),
          ((if d * m ≤ N then g m else 0 : ℝ) : ℂ) * e ((d : ℝ) * (m : ℝ) * α)) *
        (starRingEnd ℂ) (∑ m ∈ Finset.Ioc V (N / A),
          ((if d * m ≤ N then g m else 0 : ℝ) : ℂ) * e ((d : ℝ) * (m : ℝ) * α)))
      = ∑ m₁ ∈ Finset.Ioc V (N / A), ∑ m₂ ∈ Finset.Ioc V (N / A),
          ((g m₁ * g m₂ : ℝ) : ℂ) *
            ∑ d ∈ (Finset.Ico A B).filter (fun d => d * m₁ ≤ N ∧ d * m₂ ≤ N),
              e ((d : ℝ) * (((m₁ : ℝ) - m₂) * α)) := by
    have hpt : ∀ d ∈ Finset.Ico A B,
        (∑ m ∈ Finset.Ioc V (N / A),
            ((if d * m ≤ N then g m else 0 : ℝ) : ℂ) * e ((d : ℝ) * (m : ℝ) * α)) *
          (starRingEnd ℂ) (∑ m ∈ Finset.Ioc V (N / A),
            ((if d * m ≤ N then g m else 0 : ℝ) : ℂ) * e ((d : ℝ) * (m : ℝ) * α))
        = ∑ m₁ ∈ Finset.Ioc V (N / A), ∑ m₂ ∈ Finset.Ioc V (N / A),
            (if d * m₁ ≤ N ∧ d * m₂ ≤ N then ((g m₁ * g m₂ : ℝ) : ℂ)
              * e ((d : ℝ) * (((m₁ : ℝ) - m₂) * α)) else 0) := by
      intro d _
      rw [map_sum, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl; intro m₁ _
      apply Finset.sum_congr rfl; intro m₂ _
      rw [map_mul, e_conj, Complex.conj_ofReal]
      have h1 : e ((d : ℝ) * (m₁ : ℝ) * α) * e (-((d : ℝ) * (m₂ : ℝ) * α))
          = e ((d : ℝ) * (((m₁ : ℝ) - m₂) * α)) := by
        rw [e_add]; congr 1; ring
      by_cases hc1 : d * m₁ ≤ N
      · by_cases hc2 : d * m₂ ≤ N
        · rw [if_pos hc1, if_pos hc2, if_pos ⟨hc1, hc2⟩]
          push_cast
          calc (g m₁ : ℂ) * e ((d : ℝ) * (m₁ : ℝ) * α)
                * ((g m₂ : ℂ) * e (-((d : ℝ) * (m₂ : ℝ) * α)))
              = ((g m₁ : ℂ) * g m₂)
                * (e ((d : ℝ) * (m₁ : ℝ) * α) * e (-((d : ℝ) * (m₂ : ℝ) * α))) := by ring
            _ = ((g m₁ : ℂ) * g m₂) * e ((d : ℝ) * (((m₁ : ℝ) - m₂) * α)) := by rw [h1]
        · have hcon : ¬ (d * m₁ ≤ N ∧ d * m₂ ≤ N) := fun h => hc2 h.2
          rw [if_pos hc1, if_neg hc2, if_neg hcon]
          push_cast
          ring
      · have hcon : ¬ (d * m₁ ≤ N ∧ d * m₂ ≤ N) := fun h => hc1 h.1
        rw [if_neg hc1, if_neg hcon]
        push_cast
        ring
    rw [Finset.sum_congr rfl hpt]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro m₁ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro m₂ _
    rw [Finset.mul_sum, Finset.sum_filter]

  have hre : ∑ d ∈ Finset.Ico A B,
      ‖∑ m ∈ Finset.Ioc V (N / d), (g m : ℂ) * e ((d : ℝ) * (m : ℝ) * α)‖ ^ 2
      = (∑ d ∈ Finset.Ico A B,
          ((∑ m ∈ Finset.Ioc V (N / A),
              ((if d * m ≤ N then g m else 0 : ℝ) : ℂ) * e ((d : ℝ) * (m : ℝ) * α)) *
            (starRingEnd ℂ) (∑ m ∈ Finset.Ioc V (N / A),
              ((if d * m ≤ N then g m else 0 : ℝ) : ℂ) * e ((d : ℝ) * (m : ℝ) * α)))).re := by
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [← hext d hd, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact (Complex.ofReal_re _).symm
  rw [hre, hid]
  calc (∑ m₁ ∈ Finset.Ioc V (N / A), ∑ m₂ ∈ Finset.Ioc V (N / A),
        ((g m₁ * g m₂ : ℝ) : ℂ) *
          ∑ d ∈ (Finset.Ico A B).filter (fun d => d * m₁ ≤ N ∧ d * m₂ ≤ N),
            e ((d : ℝ) * (((m₁ : ℝ) - m₂) * α))).re
      ≤ ‖∑ m₁ ∈ Finset.Ioc V (N / A), ∑ m₂ ∈ Finset.Ioc V (N / A),
          ((g m₁ * g m₂ : ℝ) : ℂ) *
            ∑ d ∈ (Finset.Ico A B).filter (fun d => d * m₁ ≤ N ∧ d * m₂ ≤ N),
              e ((d : ℝ) * (((m₁ : ℝ) - m₂) * α))‖ := Complex.re_le_norm _
    _ ≤ ∑ m₁ ∈ Finset.Ioc V (N / A), ‖∑ m₂ ∈ Finset.Ioc V (N / A),
          ((g m₁ * g m₂ : ℝ) : ℂ) *
            ∑ d ∈ (Finset.Ico A B).filter (fun d => d * m₁ ≤ N ∧ d * m₂ ≤ N),
              e ((d : ℝ) * (((m₁ : ℝ) - m₂) * α))‖ := norm_sum_le _ _
    _ ≤ ∑ m₁ ∈ Finset.Ioc V (N / A), ∑ m₂ ∈ Finset.Ioc V (N / A),
          ‖((g m₁ * g m₂ : ℝ) : ℂ) *
            ∑ d ∈ (Finset.Ico A B).filter (fun d => d * m₁ ≤ N ∧ d * m₂ ≤ N),
              e ((d : ℝ) * (((m₁ : ℝ) - m₂) * α))‖ :=
        Finset.sum_le_sum (fun m₁ _ => norm_sum_le _ _)
    _ = ∑ m₁ ∈ Finset.Ioc V (N / A), ∑ m₂ ∈ Finset.Ioc V (N / A),
          |g m₁| * |g m₂| *
            ‖∑ d ∈ (Finset.Ico A B).filter (fun d => d * m₁ ≤ N ∧ d * m₂ ≤ N),
              e ((d : ℝ) * (((m₁ : ℝ) - m₂) * α))‖ := by
        apply Finset.sum_congr rfl; intro m₁ _
        apply Finset.sum_congr rfl; intro m₂ _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
set_option maxHeartbeats 1000000 in
lemma S4_block_second_moment (a q : ℕ) (hq : 2 ≤ q) (ha : Nat.Coprime a q) (α : ℝ)
    (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (g : ℕ → ℝ) (G : ℝ) (hg0 : ∀ m, 0 ≤ g m) (hgG : ∀ m, g m ≤ G)
    (N A B V : ℕ) (hA : 0 < A) :
    ∑ d ∈ Finset.Ico A B,
      ‖∑ m ∈ Finset.Ioc V (N / d), (g m : ℂ) * e ((d : ℝ) * (m : ℝ) * α)‖ ^ 2
      ≤ G ^ 2 * (((N / A : ℕ) : ℝ) + 1) *
          (((B - A : ℕ) : ℝ) + 2 * ((((N / A : ℕ)) / (q / 2) + 1 : ℕ) : ℝ)
            * (2 * ((B - A : ℕ) : ℝ) + 4 * q * (1 + Real.log (2 * q)))) := by
  have hG0 : 0 ≤ G := le_trans (hg0 0) (hgG 0)
  set F : ℤ → ℝ := fun h =>
    (if (h : ℝ) * α - round ((h : ℝ) * α) = 0 then ((B - A : ℕ) : ℝ)
     else min ((B - A : ℕ) : ℝ) (1 / (2 * |(h : ℝ) * α - round ((h : ℝ) * α)|))) with hF
  have hF0 : ∀ h, 0 ≤ F h := by
    intro h
    rw [hF]
    dsimp only
    split
    · positivity
    · exact le_min (by positivity) (by positivity)

  have hpair : ∀ m₁ ∈ Finset.Ioc V (N / A), ∀ m₂ ∈ Finset.Ioc V (N / A),
      |g m₁| * |g m₂| *
        ‖∑ d ∈ (Finset.Ico A B).filter (fun d => d * m₁ ≤ N ∧ d * m₂ ≤ N),
          e ((d : ℝ) * (((m₁ : ℝ) - m₂) * α))‖
      ≤ G * G * F ((m₁ : ℤ) - m₂) := by
    intro m₁ hm₁ m₂ hm₂
    simp only [Finset.mem_Ioc] at hm₁ hm₂
    have hcapF : ‖∑ d ∈ (Finset.Ico A B).filter (fun d => d * m₁ ≤ N ∧ d * m₂ ≤ N),
        e ((d : ℝ) * (((m₁ : ℝ) - m₂) * α))‖ ≤ F ((m₁ : ℤ) - m₂) := by
      have h1 := filtered_exp_sum_cap (((m₁ : ℝ) - m₂) * α) N A B m₁ m₂
        (by omega) (by omega)
      have hcast : ((((m₁ : ℤ) - m₂) : ℤ) : ℝ) * α = ((m₁ : ℝ) - m₂) * α := by
        push_cast
        ring
      rw [hF]
      dsimp only
      rw [hcast]
      exact h1
    have hg1 : |g m₁| ≤ G := by rw [abs_of_nonneg (hg0 m₁)]; exact hgG m₁
    have hg2 : |g m₂| ≤ G := by rw [abs_of_nonneg (hg0 m₂)]; exact hgG m₂
    apply mul_le_mul _ hcapF (norm_nonneg _) (by positivity)
    exact mul_le_mul hg1 hg2 (abs_nonneg _) hG0

  have hIoc_sub : Finset.Ioc V (N / A) ⊆ Finset.range (N / A + 1) := by
    intro m hm
    simp only [Finset.mem_Ioc] at hm
    simp only [Finset.mem_range]
    omega
  calc ∑ d ∈ Finset.Ico A B,
      ‖∑ m ∈ Finset.Ioc V (N / d), (g m : ℂ) * e ((d : ℝ) * (m : ℝ) * α)‖ ^ 2
      ≤ ∑ m₁ ∈ Finset.Ioc V (N / A), ∑ m₂ ∈ Finset.Ioc V (N / A),
          |g m₁| * |g m₂| *
            ‖∑ d ∈ (Finset.Ico A B).filter (fun d => d * m₁ ≤ N ∧ d * m₂ ≤ N),
              e ((d : ℝ) * (((m₁ : ℝ) - m₂) * α))‖ :=
        hyperbola_second_moment_expand g α N A B V hA
    _ ≤ ∑ m₁ ∈ Finset.Ioc V (N / A), ∑ m₂ ∈ Finset.Ioc V (N / A),
          G * G * F ((m₁ : ℤ) - m₂) := by
        apply Finset.sum_le_sum
        intro m₁ hm₁
        exact Finset.sum_le_sum (fun m₂ hm₂ => hpair m₁ hm₁ m₂ hm₂)
    _ ≤ ∑ m₁ ∈ Finset.Ioc V (N / A), ∑ m₂ ∈ Finset.range (N / A + 1),
          G * G * F ((m₁ : ℤ) - m₂) := by
        apply Finset.sum_le_sum
        intro m₁ _
        apply Finset.sum_le_sum_of_subset_of_nonneg hIoc_sub
        intro m₂ _ _
        positivity
    _ ≤ ∑ m₁ ∈ Finset.range (N / A + 1), ∑ m₂ ∈ Finset.range (N / A + 1),
          G * G * F ((m₁ : ℤ) - m₂) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hIoc_sub
        intro m₁ _ _
        exact Finset.sum_nonneg (fun m₂ _ => by positivity)
    _ = G * G * ∑ m₁ ∈ Finset.range (N / A + 1), ∑ m₂ ∈ Finset.range (N / A + 1),
          F ((m₁ : ℤ) - m₂) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m₁ _
        rw [Finset.mul_sum]
    _ ≤ G * G * (((N / A + 1 : ℕ) : ℝ) *
          ∑ h ∈ Finset.Icc (-(N / A + 1 : ℕ) + 1 : ℤ) ((N / A + 1 : ℕ) - 1 : ℤ), F h) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast diff_count_le F hF0 (N / A + 1)
    _ ≤ G * G * (((N / A + 1 : ℕ) : ℝ) *
          (((B - A : ℕ) : ℝ) + 2 * ((((N / A + 1 - 1 : ℕ)) / (q / 2) + 1 : ℕ) : ℝ)
            * (2 * ((B - A : ℕ) : ℝ) + 4 * q * (1 + Real.log (2 * q))))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h5 := cap_symmetric_sum_le a q hq ha α hα ((B - A : ℕ) : ℝ)
          (by positivity) (N / A + 1)
        rw [hF]
        exact_mod_cast h5
    _ = G ^ 2 * (((N / A : ℕ) : ℝ) + 1) *
          (((B - A : ℕ) : ℝ) + 2 * ((((N / A : ℕ)) / (q / 2) + 1 : ℕ) : ℝ)
            * (2 * ((B - A : ℕ) : ℝ) + 4 * q * (1 + Real.log (2 * q)))) := by
        rw [Nat.add_sub_cancel]
        push_cast
        ring
section VaughanDecomposition
open ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta
set_option maxHeartbeats 1000000 in
lemma vaughan_identity (a b : ArithmeticFunction ℝ) :
    Λ = a * ArithmeticFunction.log - a * b * (ζ : ArithmeticFunction ℝ) + b
      + ((μ : ArithmeticFunction ℝ) - a) * (Λ - b) * (ζ : ArithmeticFunction ℝ) := by
  have hlog : (ζ : ArithmeticFunction ℝ) * Λ = ArithmeticFunction.log := zeta_mul_vonMangoldt
  have hμζ : ((μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) = 1 :=
    coe_moebius_mul_coe_zeta
  rw [← hlog]
  linear_combination (b - Λ) * hμζ
set_option maxHeartbeats 1000000 in
lemma vaughan_sum_decomposition (a b : ArithmeticFunction ℝ) (w : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Finset.Ioc 0 N, ((Λ n : ℝ) : ℂ) * w n
      = (∑ n ∈ Finset.Ioc 0 N, (((a * ArithmeticFunction.log) n : ℝ) : ℂ) * w n)
        - (∑ n ∈ Finset.Ioc 0 N, (((a * b * (ζ : ArithmeticFunction ℝ)) n : ℝ) : ℂ) * w n)
        + (∑ n ∈ Finset.Ioc 0 N, ((b n : ℝ) : ℂ) * w n)
        + (∑ n ∈ Finset.Ioc 0 N,
            (((((μ : ArithmeticFunction ℝ) - a) * (Λ - b) * (ζ : ArithmeticFunction ℝ)) n : ℝ) : ℂ)
              * w n) := by
  have hpt : ∀ n ∈ Finset.Ioc 0 N, ((Λ n : ℝ) : ℂ) * w n
      = (((a * ArithmeticFunction.log) n : ℝ) : ℂ) * w n
        - (((a * b * (ζ : ArithmeticFunction ℝ)) n : ℝ) : ℂ) * w n
        + ((b n : ℝ) : ℂ) * w n
        + (((((μ : ArithmeticFunction ℝ) - a) * (Λ - b) * (ζ : ArithmeticFunction ℝ)) n : ℝ) : ℂ)
            * w n := by
    intro n _
    have h1 : (Λ : ArithmeticFunction ℝ) n
        = (a * ArithmeticFunction.log) n - (a * b * (ζ : ArithmeticFunction ℝ)) n + b n
          + (((μ : ArithmeticFunction ℝ) - a) * (Λ - b) * (ζ : ArithmeticFunction ℝ)) n := by
      conv_lhs => rw [vaughan_identity a b]
      have e1 : (a * ArithmeticFunction.log - a * b * (ζ : ArithmeticFunction ℝ) + b
          + ((μ : ArithmeticFunction ℝ) - a) * (Λ - b) * (ζ : ArithmeticFunction ℝ))
          = ((a * ArithmeticFunction.log + -(a * b * (ζ : ArithmeticFunction ℝ))) + b)
            + ((μ : ArithmeticFunction ℝ) - a) * (Λ - b) * (ζ : ArithmeticFunction ℝ) := by
        ring
      rw [e1, ArithmeticFunction.add_apply, ArithmeticFunction.add_apply,
        ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply]
      ring
    rw [h1]
    push_cast
    ring
  rw [Finset.sum_congr rfl hpt]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
set_option maxHeartbeats 1000000 in
noncomputable def truncate (f : ArithmeticFunction ℝ) (U : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then f n else 0, by
    split
    · exact f.map_zero
    · rfl⟩
set_option maxHeartbeats 1000000 in
@[simp] lemma truncate_apply (f : ArithmeticFunction ℝ) (U n : ℕ) :
    truncate f U n = if n ≤ U then f n else 0 := rfl
set_option maxHeartbeats 1000000 in
lemma abs_truncate_moebius_le_one (U n : ℕ) :
    |truncate (μ : ArithmeticFunction ℝ) U n| ≤ 1 := by
  rw [truncate_apply]
  split
  · have h := abs_moebius_le_one (n := n)
    rw [ArithmeticFunction.intCoe_apply]
    calc |((μ n : ℤ) : ℝ)| = ((|μ n| : ℤ) : ℝ) := by rw [Int.cast_abs]
      _ ≤ 1 := by exact_mod_cast h
  · simp
set_option maxHeartbeats 1000000 in
lemma truncate_vonMangoldt_nonneg (V n : ℕ) : 0 ≤ truncate Λ V n := by
  rw [truncate_apply]
  split
  · exact vonMangoldt_nonneg
  · exact le_refl 0
set_option maxHeartbeats 1000000 in
lemma truncate_vonMangoldt_le (V n : ℕ) : truncate Λ V n ≤ Λ n := by
  rw [truncate_apply]
  split
  · exact le_refl _
  · exact vonMangoldt_nonneg
set_option maxHeartbeats 1000000 in
lemma abs_truncate_mul_le_log (U V t : ℕ) :
    |(truncate (μ : ArithmeticFunction ℝ) U * truncate Λ V) t| ≤ Real.log t := by
  rw [ArithmeticFunction.mul_apply]
  calc |∑ x ∈ t.divisorsAntidiagonal,
        truncate (μ : ArithmeticFunction ℝ) U x.1 * truncate Λ V x.2|
      ≤ ∑ x ∈ t.divisorsAntidiagonal,
        |truncate (μ : ArithmeticFunction ℝ) U x.1 * truncate Λ V x.2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ t.divisorsAntidiagonal, Λ x.2 := by
        apply Finset.sum_le_sum
        intro x _
        rw [abs_mul]
        have h1 := abs_truncate_moebius_le_one U x.1
        have h2 : |truncate Λ V x.2| = truncate Λ V x.2 :=
          abs_of_nonneg (truncate_vonMangoldt_nonneg V x.2)
        calc |truncate (μ : ArithmeticFunction ℝ) U x.1| * |truncate Λ V x.2|
            ≤ 1 * |truncate Λ V x.2| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
          _ = truncate Λ V x.2 := by rw [one_mul, h2]
          _ ≤ Λ x.2 := truncate_vonMangoldt_le V x.2
    _ = ∑ d ∈ t.divisors, Λ d := Nat.sum_divisorsAntidiagonal' (f := fun _ e => Λ e)
    _ = Real.log t := vonMangoldt_sum
set_option maxHeartbeats 1000000 in
lemma sum_Ioc_mul_weight_eq_sum_sum (f g : ArithmeticFunction ℝ) (w : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Finset.Ioc 0 N, ((f * g) n : ℂ) * w n
      = ∑ d ∈ Finset.Ioc 0 N, (f d : ℂ) *
          ∑ m ∈ Finset.Ioc 0 (N / d), (g m : ℂ) * w (d * m) := by
  rw [sum_Ioc_mul_weight, Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro d hd
  simp only [Finset.mem_Ioc] at hd
  have hset : (Finset.Ioc 0 N).filter (fun m => d * m ≤ N) = Finset.Ioc 0 (N / d) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      refine ⟨h1, ?_⟩
      rw [Nat.le_div_iff_mul_le hd.1]
      rwa [mul_comm]
    · rintro ⟨h1, h2⟩
      have h3 : m * d ≤ N := (Nat.le_div_iff_mul_le hd.1).mp h2
      refine ⟨⟨h1, ?_⟩, by rwa [mul_comm] at h3⟩
      calc m ≤ N / d := h2
        _ ≤ N := Nat.div_le_self N d
  calc ∑ m ∈ Finset.Ioc 0 N,
        (if d * m ≤ N then (f d : ℂ) * (g m : ℂ) * w (d * m) else 0)
      = ∑ m ∈ (Finset.Ioc 0 N).filter (fun m => d * m ≤ N),
          (f d : ℂ) * (g m : ℂ) * w (d * m) := (Finset.sum_filter _ _).symm
    _ = ∑ m ∈ Finset.Ioc 0 (N / d), (f d : ℂ) * (g m : ℂ) * w (d * m) := by rw [hset]
    _ = (f d : ℂ) * ∑ m ∈ Finset.Ioc 0 (N / d), (g m : ℂ) * w (d * m) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun m _ => by ring)
set_option maxHeartbeats 1000000 in
lemma truncate_mul_eq_zero_of_gt (f g : ArithmeticFunction ℝ) (U V t : ℕ) (ht : U * V < t) :
    (truncate f U * truncate g V) t = 0 := by
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Nat.mem_divisorsAntidiagonal] at hx
  by_cases h1 : x.1 ≤ U
  · have h2 : ¬ x.2 ≤ V := by
      intro h2
      have hle : x.1 * x.2 ≤ U * V := Nat.mul_le_mul h1 h2
      obtain ⟨P, hP⟩ : ∃ P, P = x.1 * x.2 := ⟨_, rfl⟩
      obtain ⟨Q, hQ⟩ : ∃ Q, Q = U * V := ⟨_, rfl⟩
      rw [← hP] at hle
      rw [← hP] at hx
      rw [← hQ] at hle ht
      omega
    rw [truncate_apply, truncate_apply, if_neg h2, mul_zero]
  · rw [truncate_apply, if_neg h1, zero_mul]
set_option maxHeartbeats 1000000 in
lemma sum_vonMangoldt_le (V : ℕ) :
    ∑ n ∈ Finset.Ioc 0 V, Λ n ≤ (V : ℝ) * Real.log V := by
  calc ∑ n ∈ Finset.Ioc 0 V, Λ n
      ≤ ∑ _n ∈ Finset.Ioc 0 V, Real.log V := by
        apply Finset.sum_le_sum
        intro n hn
        simp only [Finset.mem_Ioc] at hn
        calc Λ n ≤ Real.log n := vonMangoldt_le_log
          _ ≤ Real.log V := by
            apply Real.log_le_log (by exact_mod_cast hn.1)
            exact_mod_cast hn.2
    _ = (V : ℝ) * Real.log V := by
        rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
        norm_num
set_option maxHeartbeats 1000000 in
lemma sum_Ioc_zeta_mul (z : ℕ → ℂ) (M : ℕ) :
    ∑ m ∈ Finset.Ioc 0 M, (((ζ : ArithmeticFunction ℝ) m : ℝ) : ℂ) * z m
      = ∑ m ∈ Finset.Ioc 0 M, z m := by
  apply Finset.sum_congr rfl
  intro m hm
  simp only [Finset.mem_Ioc] at hm
  have h1 : ((ζ : ArithmeticFunction ℝ) m : ℝ) = 1 := by
    rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply,
      if_neg (by omega : ¬ m = 0)]
    norm_num
  rw [h1]
  norm_num
set_option maxHeartbeats 1000000 in
lemma exp_sum_Ioc_min_bound (β : ℝ) (M : ℕ) :
    ‖∑ m ∈ Finset.Ioc 0 M, e (m * β)‖
      ≤ (if β - round β = 0 then (M : ℝ)
         else min (M : ℝ) (1 / (2 * |β - round β|))) := by
  have hset : Finset.Ioc 0 M = Finset.Ico 1 (M + 1) := by
    ext m
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  rw [hset]
  have := exp_sum_Ico_min_bound β 1 (M + 1)
  have hM : (M + 1 - 1 : ℕ) = M := by omega
  rwa [hM] at this
set_option maxHeartbeats 1000000 in
lemma nearint_h_lower (a q : ℕ) (hq : 2 ≤ q) (ha : Nat.Coprime a q) (α : ℝ)
    (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (h : ℕ) (hh0 : 0 < h) (hhq : 2 * h ≤ q) :
    1 / (2 * (q : ℝ)) ≤ |(h : ℝ) * α - round ((h : ℝ) * α)| := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)

  have hnd : ¬ (q : ℤ) ∣ ((h * a : ℕ) : ℤ) := by
    rw [Int.natCast_dvd_natCast]
    intro hdvd
    have hqh : q ∣ h := (ha.symm).dvd_of_dvd_mul_right hdvd
    exact absurd (Nat.le_of_dvd hh0 hqh) (by omega)

  have hbase : 1 / (q : ℝ) ≤ |((h * a : ℕ) : ℝ) / q - round (((h * a : ℕ) : ℝ) / q)| :=
    dist_int_div_ge ((h * a : ℕ) : ℤ) q (by omega) hnd
  have hcast : (((h * a : ℕ) : ℝ) / q) = (h : ℝ) * ((a : ℝ) / q) := by
    push_cast
    ring
  rw [hcast] at hbase

  have hpert : |(h : ℝ) * ((a : ℝ) / q) - (h : ℝ) * α| ≤ 1 / (2 * (q : ℝ)) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (h:ℝ))]
    rw [abs_sub_comm]
    have h1 : (h : ℝ) * |α - (a : ℝ) / q| ≤ (h : ℝ) * (1 / (q : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hα (by positivity)
    have h2 : (h : ℝ) * (1 / (q : ℝ) ^ 2) ≤ 1 / (2 * (q : ℝ)) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : (2 : ℝ) * h ≤ q := by exact_mod_cast hhq
      nlinarith [hqR]
    linarith

  have hlip := dist_round_le ((h : ℝ) * ((a : ℝ) / q)) ((h : ℝ) * α)
  have hbridge : 1 / (2 * (q : ℝ)) = (1 / (q : ℝ)) - 1 / (2 * (q : ℝ)) := by
    field_simp
    ring
  linarith [hbase, hpert, hlip, hbridge]
set_option maxHeartbeats 1000000 in
lemma dist_round_sub_le (x y : ℝ) :
    |(x - y) - round (x - y)| ≤ |x - round x| + |y - round y| := by
  calc |(x - y) - round (x - y)|
      ≤ |(x - y) - ((round x : ℤ) - (round y : ℤ) : ℤ)| :=
        round_le (x - y) ((round x : ℤ) - (round y : ℤ))
    _ = |(x - round x) + (-(y - round y))| := by push_cast; ring_nf
    _ ≤ |x - round x| + |-(y - round y)| := abs_add_le _ _
    _ = |x - round x| + |y - round y| := by rw [abs_neg]
set_option maxHeartbeats 1000000 in
lemma resonant_spaced (a q : ℕ) (hq : 2 ≤ q) (ha : Nat.Coprime a q) (α : ℝ)
    (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (h h' : ℕ) (hh'0 : 0 < h') (hlt : h' < h)
    (hres : |(h : ℝ) * α - round ((h : ℝ) * α)| < 1 / (4 * (q : ℝ)))
    (hres' : |(h' : ℝ) * α - round ((h' : ℝ) * α)| < 1 / (4 * (q : ℝ))) :
    q < 2 * (h - h') := by
  by_contra hcon
  push_neg at hcon
  set d : ℕ := h - h' with hd
  have hd0 : 0 < d := by omega
  have hdq : 2 * d ≤ q := hcon
  have hdcast : (d : ℝ) * α = (h : ℝ) * α - (h' : ℝ) * α := by
    rw [hd, Nat.cast_sub hlt.le]
    ring
  have hsub := dist_round_sub_le ((h : ℝ) * α) ((h' : ℝ) * α)
  rw [← hdcast] at hsub
  have hlow := nearint_h_lower a q hq ha α hα d hd0 hdq
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hbridge : 1 / (2 * (q : ℝ)) = 1 / (4 * (q : ℝ)) + 1 / (4 * (q : ℝ)) := by
    field_simp
    ring
  linarith [hlow, hsub, hres, hres', hbridge]
set_option maxHeartbeats 1000000 in
lemma resonant_floor_sum_le (a q : ℕ) (hq : 2 ≤ q) (ha : Nat.Coprime a q) (α : ℝ)
    (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) (N H : ℕ) :
    ∑ h ∈ (Finset.Ioc 0 H).filter
        (fun h : ℕ => |(h : ℝ) * α - round ((h : ℝ) * α)| < 1 / (4 * (q : ℝ))),
        ((N / h : ℕ) : ℝ)
      ≤ (2 * (N : ℝ) / q) * (1 + Real.log H) := by
  classical
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  set R := (Finset.Ioc 0 H).filter
      (fun h : ℕ => |(h : ℝ) * α - round ((h : ℝ) * α)| < 1 / (4 * (q : ℝ))) with hR
  set φ : ℕ → ℕ := fun h => 2 * h / q with hφ
  have hφe : ∀ x : ℕ, φ x = 2 * x / q := fun _ => rfl

  have hmem : ∀ h ∈ R, 0 < h ∧ h ≤ H ∧
      |(h : ℝ) * α - round ((h : ℝ) * α)| < 1 / (4 * (q : ℝ)) := by
    intro h hh
    rw [hR, Finset.mem_filter, Finset.mem_Ioc] at hh
    exact ⟨hh.1.1, hh.1.2, hh.2⟩
  have hbig : ∀ h ∈ R, q < 2 * h := by
    intro h hh
    obtain ⟨hh0, _, hres⟩ := hmem h hh
    by_contra hc
    push_neg at hc
    have hlow := nearint_h_lower a q hq ha α hα h hh0 hc
    have : (1 : ℝ) / (2 * q) ≤ 1 / (4 * q) := le_trans hlow hres.le
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at this
    linarith
  have hφpos : ∀ h ∈ R, 1 ≤ φ h := by
    intro h hh
    have hh2 := hbig h hh
    rw [hφe]
    exact (Nat.one_le_div_iff (show 0 < q by omega)).mpr (by omega)

  have hinj : Set.InjOn φ (R : Set ℕ) := by
    intro h₁ hh₁ h₂ hh₂ hfe
    rcases lt_trichotomy h₁ h₂ with hlt | heq | hgt
    · exfalso
      obtain ⟨hh₁0, _, hr₁⟩ := hmem h₁ (Finset.mem_coe.mp hh₁)
      obtain ⟨_, _, hr₂⟩ := hmem h₂ (Finset.mem_coe.mp hh₂)
      have hsp := resonant_spaced a q hq ha α hα h₂ h₁ hh₁0 hlt hr₂ hr₁
      have hge : 2 * h₁ + q ≤ 2 * h₂ := by omega
      have hk : 2 * h₁ / q + 1 = (2 * h₁ + q) / q :=
        (Nat.add_div_right (2 * h₁) (show 0 < q by omega)).symm
      have hle : (2 * h₁ + q) / q ≤ 2 * h₂ / q := Nat.div_le_div_right hge
      have hbin : φ h₁ < φ h₂ := by rw [hφe, hφe]; omega
      omega
    · exact heq
    · exfalso
      obtain ⟨_, _, hr₁⟩ := hmem h₁ (Finset.mem_coe.mp hh₁)
      obtain ⟨hh₂0, _, hr₂⟩ := hmem h₂ (Finset.mem_coe.mp hh₂)
      have hsp := resonant_spaced a q hq ha α hα h₁ h₂ hh₂0 hgt hr₁ hr₂
      have hge : 2 * h₂ + q ≤ 2 * h₁ := by omega
      have hk : 2 * h₂ / q + 1 = (2 * h₂ + q) / q :=
        (Nat.add_div_right (2 * h₂) (show 0 < q by omega)).symm
      have hle : (2 * h₂ + q) / q ≤ 2 * h₁ / q := Nat.div_le_div_right hge
      have hbin : φ h₂ < φ h₁ := by rw [hφe, hφe]; omega
      omega

  have hterm : ∀ h ∈ R, ((N / h : ℕ) : ℝ) ≤ (2 * (N : ℝ) / q) * (1 / (φ h : ℝ)) := by
    intro h hh
    obtain ⟨hh0, _, _⟩ := hmem h hh
    have hφ1 := hφpos h hh
    have hφ0 : (0 : ℝ) < (φ h : ℝ) := by exact_mod_cast hφ1
    have hqφ : (q : ℝ) * (φ h : ℝ) ≤ 2 * (h : ℝ) := by
      have := Nat.div_mul_le_self (2 * h) q
      rw [hφe]
      have hcast : ((2 * h / q : ℕ) * q : ℕ) ≤ 2 * h := this
      have : ((2 * h / q : ℕ) : ℝ) * (q : ℝ) ≤ 2 * (h : ℝ) := by exact_mod_cast hcast
      nlinarith [this]
    have hNh : ((N / h : ℕ) : ℝ) ≤ (N : ℝ) / (h : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hh0)]
      have := Nat.div_mul_le_self N h
      have : ((N / h : ℕ) * h : ℕ) ≤ N := this
      exact_mod_cast this
    have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh0
    have hNn : (0:ℝ) ≤ (N:ℝ) := by positivity
    have hbound : (N : ℝ) / (h : ℝ) ≤ (2 * (N : ℝ) / q) * (1 / (φ h : ℝ)) := by
      rw [show (2 * (N : ℝ) / q) * (1 / (φ h : ℝ)) = (2 * (N:ℝ)) / (q * (φ h : ℝ)) from by
        field_simp, div_le_div_iff₀ hhpos (by positivity)]
      nlinarith [hqφ, hNn, hhpos, hqR, hφ0]
    linarith
  calc ∑ h ∈ R, ((N / h : ℕ) : ℝ)
      ≤ ∑ h ∈ R, (2 * (N : ℝ) / q) * (1 / (φ h : ℝ)) := Finset.sum_le_sum hterm
    _ = (2 * (N : ℝ) / q) * ∑ h ∈ R, (1 / (φ h : ℝ)) := by rw [Finset.mul_sum]
    _ = (2 * (N : ℝ) / q) * ∑ b ∈ R.image φ, (1 / (b : ℝ)) := by
        rw [Finset.sum_image (fun x hx y hy => hinj (Finset.mem_coe.mpr hx)
          (Finset.mem_coe.mpr hy))]
    _ ≤ (2 * (N : ℝ) / q) * ∑ b ∈ Finset.Icc 1 H, (1 / (b : ℝ)) := by
        apply mul_le_mul_of_nonneg_left ?_ (by positivity)
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro b hb
          rw [Finset.mem_image] at hb
          obtain ⟨h, hhR, rfl⟩ := hb
          obtain ⟨hh0, hhH, _⟩ := hmem h hhR
          rw [Finset.mem_Icc]
          refine ⟨hφpos h hhR, ?_⟩
          rw [hφe]
          have hhle : 2 * h / q ≤ h :=
            Nat.div_le_of_le_mul (by nlinarith [hq])
          omega
        · intro b _ _
          positivity
    _ ≤ (2 * (N : ℝ) / q) * (1 + Real.log H) := by
        apply mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (sum_one_div_le H : ∑ b ∈ Finset.Icc 1 H, (1 / (b : ℝ)) ≤ 1 + Real.log H)
set_option maxHeartbeats 1000000 in
lemma min_sum_tight (a q : ℕ) (hq : 2 ≤ q) (ha : Nat.Coprime a q) (α : ℝ)
    (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) (N H : ℕ) :
    ∑ h ∈ Finset.Ioc 0 H,
      (if (h : ℝ) * α - round ((h : ℝ) * α) = 0 then ((N / h : ℕ) : ℝ)
       else min ((N / h : ℕ) : ℝ) (1 / (2 * |(h : ℝ) * α - round ((h : ℝ) * α)|)))
      ≤ (2 * (N : ℝ) / q) * (1 + Real.log H)
        + ((H / (q / 2) + 1 : ℕ) : ℝ) * (2 * (2 * (q : ℝ)) + 4 * q * (1 + Real.log (2 * q))) := by
  classical
  set res : ℕ → Prop := fun h => |(h : ℝ) * α - round ((h : ℝ) * α)| < 1 / (4 * (q : ℝ))
    with hres
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 H) res]
  apply add_le_add
  ·
    refine le_trans (Finset.sum_le_sum ?_)
      (resonant_floor_sum_le a q hq ha α hα N H)
    intro h _
    split
    · exact le_refl _
    · exact min_le_left _ _
  ·
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hIoc : Finset.Ioc 0 H = Finset.Ico 1 (1 + H) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
    have hrange := range_min_sum_le a q hq ha α hα (2 * (q : ℝ)) (by positivity) 1 H
    rw [show (1 : ℕ) + H = 1 + H from rfl] at hrange

    calc ∑ h ∈ (Finset.Ioc 0 H).filter (fun h => ¬ res h),
          (if (h : ℝ) * α - round ((h : ℝ) * α) = 0 then ((N / h : ℕ) : ℝ)
           else min ((N / h : ℕ) : ℝ) (1 / (2 * |(h : ℝ) * α - round ((h : ℝ) * α)|)))
        ≤ ∑ h ∈ (Finset.Ioc 0 H).filter (fun h => ¬ res h),
            (if (h : ℝ) * α - round ((h : ℝ) * α) = 0 then 2 * (q : ℝ)
             else min (2 * (q : ℝ)) (1 / (2 * |(h : ℝ) * α - round ((h : ℝ) * α)|))) := by
          apply Finset.sum_le_sum
          intro h hh
          rw [Finset.mem_filter] at hh
          have hnr : ¬ res h := hh.2
          rw [hres] at hnr
          push_neg at hnr

          have habs : 1 / (4 * (q : ℝ)) ≤ |(h : ℝ) * α - round ((h : ℝ) * α)| := hnr
          have hne : (h : ℝ) * α - round ((h : ℝ) * α) ≠ 0 := by
            intro h0
            rw [h0, abs_zero] at habs
            have : (0:ℝ) < 1 / (4 * (q : ℝ)) := by positivity
            linarith
          rw [if_neg hne, if_neg hne]
          have hcaple : 1 / (2 * |(h : ℝ) * α - round ((h : ℝ) * α)|) ≤ 2 * (q : ℝ) := by
            rw [div_le_iff₀ (by positivity)]
            have habspos : 0 < |(h : ℝ) * α - round ((h : ℝ) * α)| := by
              rw [abs_pos]; exact hne
            rw [div_le_iff₀ (by positivity)] at habs
            nlinarith [habs, hqR]
          calc min ((N / h : ℕ) : ℝ) (1 / (2 * |(h : ℝ) * α - round ((h : ℝ) * α)|))
              ≤ 1 / (2 * |(h : ℝ) * α - round ((h : ℝ) * α)|) := min_le_right _ _
            _ = min (2 * (q : ℝ)) (1 / (2 * |(h : ℝ) * α - round ((h : ℝ) * α)|)) := by
                rw [min_eq_right hcaple]
      _ ≤ ∑ h ∈ Finset.Ioc 0 H,
            (if (h : ℝ) * α - round ((h : ℝ) * α) = 0 then 2 * (q : ℝ)
             else min (2 * (q : ℝ)) (1 / (2 * |(h : ℝ) * α - round ((h : ℝ) * α)|))) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro h _ _
          split
          · positivity
          · exact le_min (by positivity) (by positivity)
      _ = ∑ h ∈ Finset.Ico 1 (1 + H),
            (if (h : ℝ) * α - round ((h : ℝ) * α) = 0 then 2 * (q : ℝ)
             else min (2 * (q : ℝ)) (1 / (2 * |(h : ℝ) * α - round ((h : ℝ) * α)|))) := by
          rw [hIoc]
      _ ≤ ((H / (q / 2) + 1 : ℕ) : ℝ)
            * (2 * (2 * (q : ℝ)) + 4 * q * (1 + Real.log (2 * q))) := hrange
set_option maxHeartbeats 1000000 in
lemma log_natCast_nonneg (m : ℕ) : 0 ≤ Real.log m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp
  · rcases Nat.eq_or_lt_of_le h with h1 | h1
    · rw [← h1]; simp
    · exact Real.log_nonneg (by exact_mod_cast h1.le)
set_option maxHeartbeats 1000000 in
lemma log_natCast_monotone : Monotone (fun m : ℕ => Real.log m) := by
  intro m₁ m₂ h
  rcases Nat.eq_zero_or_pos m₁ with h1 | h1
  · subst h1
    simp only [Nat.cast_zero, Real.log_zero]
    exact log_natCast_nonneg m₂
  · exact Real.log_le_log (by exact_mod_cast h1) (by exact_mod_cast h)
set_option maxHeartbeats 1000000 in
lemma cap_succ_le (β : ℝ) (M : ℕ) :
    (if β - round β = 0 then ((M + 1 : ℕ) : ℝ)
     else min ((M + 1 : ℕ) : ℝ) (1 / (2 * |β - round β|)))
    ≤ (if β - round β = 0 then (M : ℝ)
       else min (M : ℝ) (1 / (2 * |β - round β|))) + 1 := by
  split
  · push_cast; linarith
  · have h1 : min ((M + 1 : ℕ) : ℝ) (1 / (2 * |β - round β|))
        ≤ min ((M : ℝ) + 1) (1 / (2 * |β - round β|) + 1) := by
      apply min_le_min _ (by linarith)
      push_cast
      linarith
    calc min ((M + 1 : ℕ) : ℝ) (1 / (2 * |β - round β|))
        ≤ min ((M : ℝ) + 1) (1 / (2 * |β - round β|) + 1) := h1
      _ = min (M : ℝ) (1 / (2 * |β - round β|)) + 1 := by
          rw [← min_add_add_right]
set_option maxHeartbeats 1000000 in
lemma sub_apply' (f g : ArithmeticFunction ℝ) (n : ℕ) : (f - g) n = f n - g n := by
  have h : f - g = f + -g := sub_eq_add_neg f g
  rw [h, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply]
  ring
set_option maxHeartbeats 1000000 in
lemma tail_conv_nonneg (V m : ℕ) :
    0 ≤ ((Λ - truncate Λ V) * (ζ : ArithmeticFunction ℝ)) m := by
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_nonneg
  intro x _
  apply mul_nonneg
  · rw [sub_apply']
    have h1 : truncate Λ V x.1 ≤ Λ x.1 := by
      rw [truncate_apply]
      split
      · exact le_refl _
      · exact vonMangoldt_nonneg
    linarith
  · rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply]
    split
    · norm_num
    · norm_num
set_option maxHeartbeats 1000000 in
lemma tail_conv_le_log (V m : ℕ) :
    ((Λ - truncate Λ V) * (ζ : ArithmeticFunction ℝ)) m ≤ Real.log m := by
  rw [ArithmeticFunction.mul_apply]
  calc ∑ x ∈ m.divisorsAntidiagonal, (Λ - truncate Λ V) x.1 * (ζ : ArithmeticFunction ℝ) x.2
      ≤ ∑ x ∈ m.divisorsAntidiagonal, Λ x.1 := by
        apply Finset.sum_le_sum
        intro x hx
        rw [Nat.mem_divisorsAntidiagonal] at hx
        have hz : ((ζ : ArithmeticFunction ℝ) x.2) = 1 := by
          rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply,
            if_neg (by
              intro hc
              apply hx.2
              rw [← hx.1, hc, mul_zero])]
          norm_num
        rw [hz, mul_one, sub_apply']
        have h1 : 0 ≤ truncate Λ V x.1 := by
          rw [truncate_apply]
          split
          · exact vonMangoldt_nonneg
          · exact le_refl 0
        linarith
    _ = ∑ d ∈ m.divisors, Λ d := Nat.sum_divisorsAntidiagonal (f := fun d _ => Λ d)
    _ = Real.log m := vonMangoldt_sum
set_option maxHeartbeats 1000000 in
lemma tail_conv_eq_zero_of_le (V m : ℕ) (hm : m ≤ V) :
    ((Λ - truncate Λ V) * (ζ : ArithmeticFunction ℝ)) m = 0 := by
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Nat.mem_divisorsAntidiagonal] at hx
  have hle : x.1 ≤ V := by
    have h1 : x.1 ∣ m := ⟨x.2, hx.1.symm⟩
    have h2 : x.1 ≤ m := Nat.le_of_dvd (by omega) h1
    omega
  rw [sub_apply', truncate_apply, if_pos hle, sub_self, zero_mul]
set_option maxHeartbeats 1000000 in
lemma moebius_tail_eq_zero_of_le (U d : ℕ) (hd : d ≤ U) :
    ((μ : ArithmeticFunction ℝ) - truncate (μ : ArithmeticFunction ℝ) U) d = 0 := by
  rw [sub_apply', truncate_apply, if_pos hd, sub_self]
set_option maxHeartbeats 1000000 in
lemma abs_moebius_tail_le_one (U d : ℕ) :
    |((μ : ArithmeticFunction ℝ) - truncate (μ : ArithmeticFunction ℝ) U) d| ≤ 1 := by
  rw [sub_apply', truncate_apply]
  split
  · rw [sub_self]
    norm_num
  · rw [sub_zero]
    have h := abs_moebius_le_one (n := d)
    rw [ArithmeticFunction.intCoe_apply]
    calc |((μ d : ℤ) : ℝ)| = ((|μ d| : ℤ) : ℝ) := by rw [Int.cast_abs]
      _ ≤ 1 := by exact_mod_cast h
set_option maxHeartbeats 1000000 in
lemma geom_sqrt2_up (t₀ T : ℕ) :
    ∑ t ∈ Finset.Icc t₀ T, (Real.sqrt 2) ^ t ≤ 4 * (Real.sqrt 2) ^ T := by
  have hr1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from (Real.sqrt_one).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr0 : (0 : ℝ) < Real.sqrt 2 := by linarith

  have hsub : ∑ t ∈ Finset.Icc t₀ T, (Real.sqrt 2) ^ t
      ≤ ∑ t ∈ Finset.range (T + 1), (Real.sqrt 2) ^ t := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro t ht
      rw [Finset.mem_Icc] at ht
      rw [Finset.mem_range]
      omega
    · intro t _ _
      positivity
  have hgeom : ∑ t ∈ Finset.range (T + 1), (Real.sqrt 2) ^ t
      = ((Real.sqrt 2) ^ (T + 1) - 1) / (Real.sqrt 2 - 1) :=
    geom_sum_eq (by linarith) (T + 1)
  rw [hgeom] at hsub
  refine hsub.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have hpow : (Real.sqrt 2) ^ (T + 1) = Real.sqrt 2 * (Real.sqrt 2) ^ T := by
    rw [pow_succ]; ring

  have hsqrt2ge : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (4 / 3 : ℝ) = Real.sqrt ((4/3)^2) from by
      rw [Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_le_sqrt
    norm_num
  have hpowpos : (0 : ℝ) < (Real.sqrt 2) ^ T := by positivity
  rw [hpow]
  nlinarith [hpowpos, hsqrt2ge,
    mul_nonneg hpowpos.le (show (0:ℝ) ≤ 3 * Real.sqrt 2 - 4 by nlinarith [hsqrt2ge])]
set_option maxHeartbeats 1000000 in
lemma geom_sqrt2_down (t₀ T : ℕ) :
    ∑ t ∈ Finset.Icc t₀ T, (1 / Real.sqrt 2) ^ t ≤ 4 * (1 / Real.sqrt 2) ^ t₀ := by
  have hr1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from (Real.sqrt_one).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr0 : (0 : ℝ) < Real.sqrt 2 := by linarith
  have hlt1 : (1 / Real.sqrt 2) < 1 := by
    rw [div_lt_one hr0]; exact hr1
  have hnn : (0 : ℝ) ≤ 1 / Real.sqrt 2 := by positivity

  by_cases hle : t₀ ≤ T
  · have hIccIco : Finset.Icc t₀ T = Finset.Ico t₀ (T + 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    have hshift : ∑ t ∈ Finset.Icc t₀ T, (1 / Real.sqrt 2) ^ t
        = (1 / Real.sqrt 2) ^ t₀ * ∑ k ∈ Finset.range (T + 1 - t₀), (1 / Real.sqrt 2) ^ k := by
      rw [hIccIco, Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_add]
    rw [hshift]
    have hsqrt2ge : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
      rw [show (4 / 3 : ℝ) = Real.sqrt ((4/3)^2) from by
        rw [Real.sqrt_sq (by norm_num)]]
      apply Real.sqrt_le_sqrt
      norm_num
    have hinvle : 1 / Real.sqrt 2 ≤ 3 / 4 := by
      rw [div_le_div_iff₀ hr0 (by norm_num)]
      linarith
    have hgeomle : ∑ k ∈ Finset.range (T + 1 - t₀), (1 / Real.sqrt 2) ^ k ≤ 4 := by
      have heq := geom_sum_eq (show (1 / Real.sqrt 2) ≠ 1 from ne_of_lt hlt1) (T + 1 - t₀)
      rw [heq]

      have hden : (0:ℝ) < 1 - 1 / Real.sqrt 2 := by linarith
      have hrw : ((1 / Real.sqrt 2) ^ (T + 1 - t₀) - 1) / (1 / Real.sqrt 2 - 1)
          = (1 - (1 / Real.sqrt 2) ^ (T + 1 - t₀)) / (1 - 1 / Real.sqrt 2) := by
        rw [div_eq_div_iff (ne_of_lt (by linarith : 1 / Real.sqrt 2 - 1 < 0))
          (ne_of_gt hden)]; ring
      rw [hrw, div_le_iff₀ hden]
      have hp : (0:ℝ) ≤ (1 / Real.sqrt 2) ^ (T + 1 - t₀) := by positivity
      linarith
    calc (1 / Real.sqrt 2) ^ t₀ * ∑ k ∈ Finset.range (T + 1 - t₀), (1 / Real.sqrt 2) ^ k
        ≤ (1 / Real.sqrt 2) ^ t₀ * 4 :=
          mul_le_mul_of_nonneg_left hgeomle (by positivity)
      _ = 4 * (1 / Real.sqrt 2) ^ t₀ := by ring
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity
set_option maxHeartbeats 1000000 in
lemma sqrt_add_le' (a b : ℝ) : Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have h : Real.sqrt (a + b) ≤ Real.sqrt (Real.sqrt a ^ 2 + Real.sqrt b ^ 2 + 2 * (Real.sqrt a * Real.sqrt b)) := by
    apply Real.sqrt_le_sqrt
    by_cases ha : 0 ≤ a
    · by_cases hb : 0 ≤ b
      · rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
        nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
      · rw [Real.sqrt_eq_zero_of_nonpos (le_of_lt (not_le.mp hb))]
        rw [Real.sq_sqrt ha]
        simp only [Real.sqrt_zero, mul_zero, add_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true]
        nlinarith [Real.sqrt_nonneg a]
    · have : Real.sqrt a = 0 := Real.sqrt_eq_zero_of_nonpos (le_of_lt (not_le.mp ha))
      rw [this]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, mul_zero,
        add_zero, zero_mul]
      by_cases hb : 0 ≤ b
      · rw [Real.sq_sqrt hb]; nlinarith [Real.sqrt_nonneg b]
      · rw [Real.sqrt_eq_zero_of_nonpos (le_of_lt (not_le.mp hb))]; simp; linarith
  refine h.trans (le_of_eq ?_)
  rw [show Real.sqrt a ^ 2 + Real.sqrt b ^ 2 + 2 * (Real.sqrt a * Real.sqrt b)
      = (Real.sqrt a + Real.sqrt b) ^ 2 from by ring,
    Real.sqrt_sq (by positivity)]
set_option maxHeartbeats 1000000 in
lemma sqrt_add4_le (a b c d : ℝ) :
    Real.sqrt (a + b + c + d) ≤ Real.sqrt a + Real.sqrt b + Real.sqrt c + Real.sqrt d := by
  calc Real.sqrt (a + b + c + d)
      ≤ Real.sqrt (a + b + c) + Real.sqrt d := sqrt_add_le' _ _
    _ ≤ (Real.sqrt (a + b) + Real.sqrt c) + Real.sqrt d := by
        gcongr; exact sqrt_add_le' _ _
    _ ≤ ((Real.sqrt a + Real.sqrt b) + Real.sqrt c) + Real.sqrt d := by
        gcongr; exact sqrt_add_le' _ _
    _ = Real.sqrt a + Real.sqrt b + Real.sqrt c + Real.sqrt d := by ring
set_option maxHeartbeats 1000000 in
lemma sqrt_two_pow (t : ℕ) : Real.sqrt ((2 : ℝ) ^ t) = (Real.sqrt 2) ^ t := by
  rw [show ((2 : ℝ) ^ t) = ((Real.sqrt 2) ^ t) ^ 2 from by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)],
    Real.sqrt_sq (by positivity)]
set_option maxHeartbeats 1000000 in
lemma sqrt_two_pow_inv (t : ℕ) : (1 / Real.sqrt 2) ^ t = Real.sqrt (1 / (2 : ℝ) ^ t) := by
  rw [div_pow, one_pow, ← sqrt_two_pow, one_div, ← Real.sqrt_inv, one_div]
set_option maxHeartbeats 1000000 in
lemma sqrt_const_mul_sq (c : ℝ) (hc : 0 ≤ c) (N : ℕ) :
    Real.sqrt (c * (N:ℝ)^2) = Real.sqrt c * N := by
  rw [Real.sqrt_mul hc, Real.sqrt_sq (by positivity)]
set_option maxHeartbeats 1000000 in
lemma s4_dyadic_assembly (N q V U t₀ Tmax : ℕ) (hq : 2 ≤ q) (hN1 : 1 ≤ N) (hU1 : 1 ≤ U)
    (ht0T : t₀ ≤ Tmax)
    (hUt0 : (U : ℝ) ≤ 2 * (2 : ℝ) ^ t₀)
    (hTmaxN : (2 : ℝ) ^ Tmax ≤ (N : ℝ) / (V + 1))
    (blk : ℕ → ℝ) (hblk0 : ∀ t, 0 ≤ blk t)
    (hbnd : ∀ t ∈ Finset.Icc t₀ Tmax,
        blk t ^ 2 ≤ (Real.log N) ^ 2 *
          (10 * N * (2:ℝ)^t + 32 * N^2 / q + 64 * N^2 * (1 + Real.log (2*q)) / (2:ℝ)^t
            + 36 * N * q * (1 + Real.log (2*q)))) :
    ∑ t ∈ Finset.Icc t₀ Tmax, blk t
      ≤ Real.log N * (4 * Real.sqrt 10 * N / Real.sqrt (V + 1)
          + Real.sqrt 32 * N * ((Tmax - t₀ + 1 : ℕ) : ℝ) / Real.sqrt q
          + 64 * N * Real.sqrt (1 + Real.log (2*q)) / Real.sqrt U
          + 6 * ((Tmax - t₀ + 1 : ℕ) : ℝ) * Real.sqrt (N * q * (1 + Real.log (2*q)))) := by
  have hqR : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hNR : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hUR : (0:ℝ) < U := by exact_mod_cast (by omega : 0 < U)
  have hlogN0 : (0:ℝ) ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
  have hL0 : (0:ℝ) ≤ 1 + Real.log (2*q) := by
    have : (0:ℝ) ≤ Real.log (2*q) := Real.log_nonneg (by
      have : (2:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq
      linarith)
    linarith

  have hper : ∀ t ∈ Finset.Icc t₀ Tmax,
      blk t ≤ Real.log N * (Real.sqrt (10 * N) * (Real.sqrt 2)^t
        + Real.sqrt (32 * N^2 / q)
        + Real.sqrt (64 * N^2 * (1 + Real.log (2*q))) * (1 / Real.sqrt 2)^t
        + Real.sqrt (36 * N * q * (1 + Real.log (2*q)))) := by
    intro t ht
    have hb := hbnd t ht
    have hsq : blk t ≤ Real.sqrt ((Real.log N) ^ 2 *
        (10 * N * (2:ℝ)^t + 32 * N^2 / q + 64 * N^2 * (1 + Real.log (2*q)) / (2:ℝ)^t
          + 36 * N * q * (1 + Real.log (2*q)))) := by
      rw [← Real.sqrt_sq (hblk0 t)]
      exact Real.sqrt_le_sqrt hb
    refine hsq.trans ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hlogN0]
    apply mul_le_mul_of_nonneg_left ?_ hlogN0
    have e1 : Real.sqrt (10 * N * (2:ℝ)^t) = Real.sqrt (10 * N) * (Real.sqrt 2)^t := by
      rw [show (10 * (N:ℝ) * (2:ℝ)^t) = (10 * N) * (2:ℝ)^t from by ring,
        Real.sqrt_mul (by positivity), sqrt_two_pow]
    have e3 : Real.sqrt (64 * N^2 * (1 + Real.log (2*q)) / (2:ℝ)^t)
        = Real.sqrt (64 * N^2 * (1 + Real.log (2*q))) * (1 / Real.sqrt 2)^t := by
      rw [show (64 * (N:ℝ)^2 * (1 + Real.log (2*q)) / (2:ℝ)^t)
          = (64 * N^2 * (1 + Real.log (2*q))) * (1 / (2:ℝ)^t) from by ring,
        Real.sqrt_mul (by positivity), ← sqrt_two_pow_inv]
    calc Real.sqrt (10 * N * (2:ℝ)^t + 32 * N^2 / q
          + 64 * N^2 * (1 + Real.log (2*q)) / (2:ℝ)^t + 36 * N * q * (1 + Real.log (2*q)))
        ≤ Real.sqrt (10 * N * (2:ℝ)^t) + Real.sqrt (32 * N^2 / q)
          + Real.sqrt (64 * N^2 * (1 + Real.log (2*q)) / (2:ℝ)^t)
          + Real.sqrt (36 * N * q * (1 + Real.log (2*q))) := sqrt_add4_le _ _ _ _
      _ = Real.sqrt (10 * N) * (Real.sqrt 2)^t + Real.sqrt (32 * N^2 / q)
          + Real.sqrt (64 * N^2 * (1 + Real.log (2*q))) * (1 / Real.sqrt 2)^t
          + Real.sqrt (36 * N * q * (1 + Real.log (2*q))) := by rw [e1, e3]
  refine (Finset.sum_le_sum hper).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left ?_ hlogN0
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.sum_const,
    Nat.card_Icc, nsmul_eq_mul, nsmul_eq_mul]
  have hcard : ((Tmax + 1 - t₀ : ℕ) : ℝ) = ((Tmax - t₀ + 1 : ℕ) : ℝ) := by
    congr 1; omega
  rw [hcard]

  have hP1 : Real.sqrt (10 * N) * (∑ t ∈ Finset.Icc t₀ Tmax, (Real.sqrt 2)^t)
      ≤ 4 * Real.sqrt 10 * N / Real.sqrt (V + 1) := by
    refine (mul_le_mul_of_nonneg_left (geom_sqrt2_up t₀ Tmax) (Real.sqrt_nonneg _)).trans ?_
    rw [← sqrt_two_pow]
    have h2 : Real.sqrt ((2:ℝ)^Tmax) ≤ Real.sqrt ((N:ℝ)/(V+1)) := Real.sqrt_le_sqrt hTmaxN
    have hVpos : (0:ℝ) < (V:ℝ) + 1 := by positivity
    calc Real.sqrt (10 * N) * (4 * Real.sqrt ((2:ℝ)^Tmax))
        ≤ Real.sqrt (10 * N) * (4 * Real.sqrt ((N:ℝ)/(V+1))) := by
          apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by norm_num))
            (Real.sqrt_nonneg _)
      _ = 4 * Real.sqrt (10 * N * ((N:ℝ)/(V+1))) := by
          rw [show Real.sqrt (10 * N) * (4 * Real.sqrt ((N:ℝ)/(V+1)))
              = 4 * (Real.sqrt (10 * N) * Real.sqrt ((N:ℝ)/(V+1))) from by ring,
            ← Real.sqrt_mul (by positivity)]
      _ = 4 * Real.sqrt 10 * N / Real.sqrt (V + 1) := by
          rw [show (10 * (N:ℝ) * ((N:ℝ)/(V+1))) = (10 * N^2) / (V+1) from by ring,
            Real.sqrt_div (by positivity), sqrt_const_mul_sq 10 (by norm_num) N]
          ring

  have hP3 : Real.sqrt (64 * N^2 * (1 + Real.log (2*q))) * (∑ t ∈ Finset.Icc t₀ Tmax, (1/Real.sqrt 2)^t)
      ≤ 64 * N * Real.sqrt (1 + Real.log (2*q)) / Real.sqrt U := by
    have hs64 : Real.sqrt (64 * N^2 * (1 + Real.log (2*q)))
        = 8 * N * Real.sqrt (1 + Real.log (2*q)) := by
      rw [show (64 * (N:ℝ)^2 * (1 + Real.log (2*q))) = (8 * N)^2 * (1 + Real.log (2*q)) from by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [hs64]
    refine (mul_le_mul_of_nonneg_left (geom_sqrt2_down t₀ Tmax) (by positivity)).trans ?_
    rw [sqrt_two_pow_inv]
    have hkey : Real.sqrt (1 / (2:ℝ)^t₀) ≤ 2 / Real.sqrt U := by
      have hle : (1:ℝ) / (2:ℝ)^t₀ ≤ 4 / U := by
        rw [div_le_div_iff₀ (by positivity) hUR]
        nlinarith [hUt0]
      have h4U : Real.sqrt (4 / U) = 2 / Real.sqrt U := by
        rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 from by
          rw [show (4:ℝ) = 2^2 from by norm_num, Real.sqrt_sq (by norm_num)]]
      calc Real.sqrt (1 / (2:ℝ)^t₀) ≤ Real.sqrt (4 / U) := Real.sqrt_le_sqrt hle
        _ = 2 / Real.sqrt U := h4U
    calc 8 * N * Real.sqrt (1 + Real.log (2*q)) * (4 * Real.sqrt (1 / (2:ℝ)^t₀))
        = (32 * N * Real.sqrt (1 + Real.log (2*q))) * Real.sqrt (1 / (2:ℝ)^t₀) := by ring
      _ ≤ (32 * N * Real.sqrt (1 + Real.log (2*q))) * (2 / Real.sqrt U) :=
          mul_le_mul_of_nonneg_left hkey (by positivity)
      _ = 64 * N * Real.sqrt (1 + Real.log (2*q)) / Real.sqrt U := by ring

  have hT2 : ((Tmax - t₀ + 1 : ℕ) : ℝ) * Real.sqrt (32 * N^2 / q)
      = Real.sqrt 32 * N * ((Tmax - t₀ + 1 : ℕ) : ℝ) / Real.sqrt q := by
    rw [show (32 * (N:ℝ)^2 / q) = (32 * N^2) / q from by ring,
      Real.sqrt_div (by positivity), sqrt_const_mul_sq 32 (by norm_num) N]
    ring
  have hT4 : ((Tmax - t₀ + 1 : ℕ) : ℝ) * Real.sqrt (36 * N * q * (1 + Real.log (2*q)))
      = 6 * ((Tmax - t₀ + 1 : ℕ) : ℝ) * Real.sqrt (N * q * (1 + Real.log (2*q))) := by
    rw [show (36 * (N:ℝ) * q * (1 + Real.log (2*q)))
        = 36 * (N * q * (1 + Real.log (2*q))) from by ring,
      Real.sqrt_mul (by norm_num), show Real.sqrt 36 = 6 from by
        rw [show (36:ℝ) = 6^2 from by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  rw [hT2, hT4]
  exact add_le_add (add_le_add (add_le_add hP1 (le_of_eq rfl)) hP3) (le_of_eq rfl)
set_option maxHeartbeats 1000000 in
lemma s4_block_absorb (D x y q L N : ℝ)
    (hD1 : 1 ≤ D) (hq2 : 2 ≤ q) (hL0 : 0 ≤ L) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hN0 : 0 ≤ N)
    (hDx : D * x ≤ N) (hDN : D ≤ N) (hyx : y ≤ x) (hqy : q * y ≤ 4 * x) :
    D * (x + 1) * (D + 2 * (y + 1) * (2 * D + 4 * q * L))
      ≤ 10 * N * D + 32 * N ^ 2 / q + 64 * N ^ 2 * L / D + 36 * N * q * L := by
  have hD0 : (0:ℝ) ≤ D := by linarith
  have hq0 : (0:ℝ) < q := by linarith
  have hDpos : (0:ℝ) < D := by linarith
  have hDDx : D * (D * x) ≤ D * N := mul_le_mul_of_nonneg_left hDx hD0
  have hDD : D * D ≤ D * N := mul_le_mul_of_nonneg_left hDN hD0
  have hDy : D * y ≤ N := le_trans (mul_le_mul_of_nonneg_left hyx hD0) hDx
  have hG_ND : 5 * D ^ 2 * x + 5 * D ^ 2 ≤ 10 * N * D := by nlinarith [hDDx, hDD]
  have hG_Nq : 4 * D ^ 2 * x * y + 4 * D ^ 2 * y ≤ 32 * N ^ 2 / q := by
    rw [le_div_iff₀ hq0]
    have e1 : (4 * D ^ 2 * x * y + 4 * D ^ 2 * y) * q
        = 4 * D ^ 2 * x * (q * y) + 4 * D ^ 2 * (q * y) := by ring
    rw [e1]
    have h1 : 4 * D ^ 2 * x * (q * y) ≤ 4 * D ^ 2 * x * (4 * x) :=
      mul_le_mul_of_nonneg_left hqy (by positivity)
    have h2 : 4 * D ^ 2 * (q * y) ≤ 4 * D ^ 2 * (4 * x) :=
      mul_le_mul_of_nonneg_left hqy (by positivity)
    have hDx2 : (D * x) ^ 2 ≤ N ^ 2 := by nlinarith [hDx, mul_nonneg hD0 hx0, hN0]
    have hDxN : D * (D * x) ≤ N ^ 2 := le_trans hDDx (by nlinarith [hDN, hN0])
    nlinarith [h1, h2, hDx2, hDxN, mul_nonneg (mul_nonneg hD0 hD0) hx0, hN0]
  have hG_ND2 : 8 * D * q * L * x * y ≤ 64 * N ^ 2 * L / D := by
    rw [le_div_iff₀ hDpos]
    have e1 : 8 * D * q * L * x * y * D = L * (8 * D ^ 2 * x * (q * y)) := by ring
    rw [e1]
    have h1 : 8 * D ^ 2 * x * (q * y) ≤ 8 * D ^ 2 * x * (4 * x) :=
      mul_le_mul_of_nonneg_left hqy (by positivity)
    have hDx2 : (D * x) ^ 2 ≤ N ^ 2 := by nlinarith [hDx, mul_nonneg hD0 hx0, hN0]
    have h2 : 8 * D ^ 2 * x * (4 * x) ≤ 64 * N ^ 2 := by nlinarith [hDx2]
    have h3 : 8 * D ^ 2 * x * (q * y) ≤ 64 * N ^ 2 := le_trans h1 h2
    calc L * (8 * D ^ 2 * x * (q * y)) ≤ L * (64 * N ^ 2) :=
          mul_le_mul_of_nonneg_left h3 hL0
      _ = 64 * N ^ 2 * L := by ring
  have hG_NqL : 8 * D * q * L * x + 8 * D * q * L * y + 8 * D * q * L
      ≤ 36 * N * q * L := by
    have hqL0 : (0:ℝ) ≤ q * L := mul_nonneg (le_of_lt hq0) hL0
    have t1 : 8 * D * q * L * x = 8 * (q * L) * (D * x) := by ring
    have t2 : 8 * D * q * L * y = 8 * (q * L) * (D * y) := by ring
    have t3 : 8 * D * q * L = 8 * (q * L) * D := by ring
    have b1 : 8 * (q * L) * (D * x) ≤ 8 * (q * L) * N :=
      mul_le_mul_of_nonneg_left hDx (by positivity)
    have b2 : 8 * (q * L) * (D * y) ≤ 8 * (q * L) * N :=
      mul_le_mul_of_nonneg_left hDy (by positivity)
    have b3 : 8 * (q * L) * D ≤ 8 * (q * L) * N :=
      mul_le_mul_of_nonneg_left hDN (by positivity)
    nlinarith [b1, b2, b3, t1, t2, t3, mul_nonneg hqL0 hN0]
  have hEexp : D * (x + 1) * (D + 2 * (y + 1) * (2 * D + 4 * q * L))
      = (5 * D ^ 2 * x + 5 * D ^ 2) + (4 * D ^ 2 * x * y + 4 * D ^ 2 * y)
        + (8 * D * q * L * x * y)
        + (8 * D * q * L * x + 8 * D * q * L * y + 8 * D * q * L) := by ring
  rw [hEexp]
  linarith [hG_ND, hG_Nq, hG_ND2, hG_NqL]
set_option maxHeartbeats 1000000 in
lemma s4_block_hbnd (a q N V t : ℕ) (hq : 2 ≤ q) (ha : Nat.Coprime a q) (α : ℝ)
    (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) (g : ℕ → ℝ) (G : ℝ)
    (hg0 : ∀ m, 0 ≤ g m) (hgG : ∀ m, g m ≤ G)
    (hN1 : 1 ≤ N) (h2tN : (2:ℕ) ^ t ≤ N) :
    (∑ d ∈ Finset.Ico (2 ^ t) (2 ^ t + 2 ^ t),
        ‖∑ m ∈ Finset.Ioc V (N / d), (g m : ℂ) * e ((d : ℝ) * (m : ℝ) * α)‖) ^ 2
      ≤ G ^ 2 * (10 * N * (2:ℝ) ^ t + 32 * N ^ 2 / q
          + 64 * N ^ 2 * (1 + Real.log (2 * q)) / (2:ℝ) ^ t
          + 36 * N * q * (1 + Real.log (2 * q))) := by
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.Ico (2 ^ t) (2 ^ t + 2 ^ t))
    (f := fun d => ‖∑ m ∈ Finset.Ioc V (N / d), (g m : ℂ) * e ((d : ℝ) * (m : ℝ) * α)‖)
  rw [Nat.card_Ico] at hcs
  have hmom := S4_block_second_moment a q hq ha α hα g G hg0 hgG N (2 ^ t) (2 ^ t + 2 ^ t) V
    (by positivity)
  have hcard : ((2 ^ t + 2 ^ t - 2 ^ t : ℕ) : ℝ) = (2:ℝ) ^ t := by
    have h : (2 ^ t + 2 ^ t - 2 ^ t : ℕ) = 2 ^ t := Nat.add_sub_cancel _ _
    rw [h]; push_cast; ring
  have hL0 : (0:ℝ) ≤ 1 + Real.log (2 * q) := by
    have : (0:ℝ) ≤ Real.log (2 * q) := Real.log_nonneg (by nlinarith [hq2])
    linarith
  have hx0 : (0:ℝ) ≤ ((N / 2 ^ t : ℕ) : ℝ) := by positivity
  have hy0 : (0:ℝ) ≤ (((N / 2 ^ t) / (q / 2) : ℕ) : ℝ) := by positivity
  have hN0 : (0:ℝ) ≤ (N:ℝ) := by positivity
  have hD1 : (1:ℝ) ≤ (2:ℝ) ^ t := one_le_pow₀ (by norm_num)
  have hDx : (2:ℝ) ^ t * ((N / 2 ^ t : ℕ) : ℝ) ≤ N := by
    have hnat : (N / 2 ^ t) * 2 ^ t ≤ N := Nat.div_mul_le_self N (2 ^ t)
    calc (2:ℝ) ^ t * ((N / 2 ^ t : ℕ) : ℝ)
        = (((N / 2 ^ t) * 2 ^ t : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (N:ℝ) := by exact_mod_cast hnat
  have hDN : (2:ℝ) ^ t ≤ N := by exact_mod_cast h2tN
  have hyx : (((N / 2 ^ t) / (q / 2) : ℕ) : ℝ) ≤ ((N / 2 ^ t : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_le_self _ _
  have hqy : (q:ℝ) * (((N / 2 ^ t) / (q / 2) : ℕ) : ℝ) ≤ 4 * ((N / 2 ^ t : ℕ) : ℝ) := by
    have h2 : q ≤ 4 * (q / 2) := by omega
    have h1 : ((N / 2 ^ t) / (q / 2)) * (q / 2) ≤ N / 2 ^ t := Nat.div_mul_le_self _ _
    have hnat : q * ((N / 2 ^ t) / (q / 2)) ≤ 4 * (N / 2 ^ t) := by
      calc q * ((N / 2 ^ t) / (q / 2))
          ≤ 4 * (q / 2) * ((N / 2 ^ t) / (q / 2)) := Nat.mul_le_mul_right _ h2
        _ = 4 * (((N / 2 ^ t) / (q / 2)) * (q / 2)) := by ring
        _ ≤ 4 * (N / 2 ^ t) := Nat.mul_le_mul_left _ h1
    exact_mod_cast hnat
  have habs := s4_block_absorb ((2:ℝ) ^ t) ((N / 2 ^ t : ℕ) : ℝ)
    (((N / 2 ^ t) / (q / 2) : ℕ) : ℝ) q (1 + Real.log (2 * q)) N
    hD1 hq2 hL0 hx0 hy0 hN0 hDx hDN hyx hqy
  have hmomeq : G ^ 2 * (((N / 2 ^ t : ℕ) : ℝ) + 1) *
      (((2 ^ t + 2 ^ t - 2 ^ t : ℕ) : ℝ) + 2 * ((((N / 2 ^ t) / (q / 2) + 1 : ℕ) : ℝ))
        * (2 * ((2 ^ t + 2 ^ t - 2 ^ t : ℕ) : ℝ) + 4 * q * (1 + Real.log (2 * q))))
      = G ^ 2 * ((((N / 2 ^ t : ℕ) : ℝ) + 1) * ((2:ℝ) ^ t
          + 2 * ((((N / 2 ^ t) / (q / 2) : ℕ) : ℝ) + 1)
            * (2 * (2:ℝ) ^ t + 4 * q * (1 + Real.log (2 * q))))) := by
    rw [hcard]; push_cast; ring
  calc (∑ d ∈ Finset.Ico (2 ^ t) (2 ^ t + 2 ^ t),
          ‖∑ m ∈ Finset.Ioc V (N / d), (g m : ℂ) * e ((d : ℝ) * (m : ℝ) * α)‖) ^ 2
      ≤ ((2 ^ t + 2 ^ t - 2 ^ t : ℕ) : ℝ) *
          ∑ d ∈ Finset.Ico (2 ^ t) (2 ^ t + 2 ^ t),
            ‖∑ m ∈ Finset.Ioc V (N / d), (g m : ℂ) * e ((d : ℝ) * (m : ℝ) * α)‖ ^ 2 := by
        exact_mod_cast hcs
    _ = (2:ℝ) ^ t *
          ∑ d ∈ Finset.Ico (2 ^ t) (2 ^ t + 2 ^ t),
            ‖∑ m ∈ Finset.Ioc V (N / d), (g m : ℂ) * e ((d : ℝ) * (m : ℝ) * α)‖ ^ 2 := by
        rw [hcard]
    _ ≤ (2:ℝ) ^ t * (G ^ 2 * ((((N / 2 ^ t : ℕ) : ℝ) + 1) * ((2:ℝ) ^ t
          + 2 * ((((N / 2 ^ t) / (q / 2) : ℕ) : ℝ) + 1)
            * (2 * (2:ℝ) ^ t + 4 * q * (1 + Real.log (2 * q)))))) :=
        mul_le_mul_of_nonneg_left (hmom.trans_eq hmomeq) (by positivity)
    _ = G ^ 2 * ((2:ℝ) ^ t * (((N / 2 ^ t : ℕ) : ℝ) + 1) * ((2:ℝ) ^ t
          + 2 * ((((N / 2 ^ t) / (q / 2) : ℕ) : ℝ) + 1)
            * (2 * (2:ℝ) ^ t + 4 * q * (1 + Real.log (2 * q))))) := by ring
    _ ≤ G ^ 2 * (10 * N * (2:ℝ) ^ t + 32 * N ^ 2 / q
          + 64 * N ^ 2 * (1 + Real.log (2 * q)) / (2:ℝ) ^ t
          + 36 * N * q * (1 + Real.log (2 * q))) :=
        mul_le_mul_of_nonneg_left habs (by positivity)
set_option maxHeartbeats 1000000 in
lemma S4_bound_tight (a q : ℕ) (hq : 2 ≤ q) (ha : Nat.Coprime a q) (α : ℝ)
    (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) (U V N : ℕ)
    (hU1 : 1 ≤ U) (hN1 : 1 ≤ N) :
    ‖∑ n ∈ Finset.Ioc 0 N,
        (((((μ : ArithmeticFunction ℝ) - truncate (μ : ArithmeticFunction ℝ) U)
            * ((Λ - truncate Λ V) * (ζ : ArithmeticFunction ℝ))) n : ℝ) : ℂ)
          * e ((n : ℝ) * α)‖
      ≤ Real.log N * (4 * Real.sqrt 10 * N / Real.sqrt (V + 1)
          + Real.sqrt 32 * N
              * ((Nat.log 2 (N / (V + 1)) - Nat.log 2 (U + 1) + 1 : ℕ) : ℝ) / Real.sqrt q
          + 64 * N * Real.sqrt (1 + Real.log (2 * q)) / Real.sqrt U
          + 6 * ((Nat.log 2 (N / (V + 1)) - Nat.log 2 (U + 1) + 1 : ℕ) : ℝ)
              * Real.sqrt (N * q * (1 + Real.log (2 * q)))) := by
  set c : ArithmeticFunction ℝ :=
    (μ : ArithmeticFunction ℝ) - truncate (μ : ArithmeticFunction ℝ) U with hc
  set gAF : ArithmeticFunction ℝ := (Λ - truncate Λ V) * (ζ : ArithmeticFunction ℝ) with hgAF
  set ghat : ℕ → ℝ := fun m => if m ≤ N then gAF m else 0 with hghat
  set t₀ : ℕ := Nat.log 2 (U + 1) with ht₀
  set Nmax : ℕ := N / (V + 1) with hNmax
  set Tmax : ℕ := Nat.log 2 Nmax with hTmax
  have hL0 : (0 : ℝ) ≤ 1 + Real.log (2 * q) := by
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have : (0 : ℝ) ≤ Real.log (2 * q) := Real.log_nonneg (by linarith)
    linarith
  have hN0 : 0 < N := hN1
  have hghat0 : ∀ m, 0 ≤ ghat m := by
    intro m
    rw [hghat]
    dsimp only
    split
    · exact tail_conv_nonneg V m
    · exact le_refl 0
  have hghatG : ∀ m, ghat m ≤ Real.log N := by
    intro m
    rw [hghat]
    dsimp only
    split
    · rename_i hm
      calc gAF m ≤ Real.log m := tail_conv_le_log V m
        _ ≤ Real.log N := log_natCast_monotone hm
    · exact log_natCast_nonneg N
  rw [show c * gAF = c * gAF from rfl,
    sum_Ioc_mul_weight_eq_sum_sum c gAF (fun n => e ((n : ℝ) * α)) N]
  have hinner : ∀ d ∈ Finset.Ioc 0 N,
      ∑ m ∈ Finset.Ioc 0 (N / d), (gAF m : ℂ) * e (((d * m : ℕ) : ℝ) * α)
      = ∑ m ∈ Finset.Ioc V (N / d), (ghat m : ℂ) * e ((d : ℝ) * (m : ℝ) * α) := by
    intro d hd
    simp only [Finset.mem_Ioc] at hd
    have step1 : ∑ m ∈ Finset.Ioc 0 (N / d), (gAF m : ℂ) * e (((d * m : ℕ) : ℝ) * α)
        = ∑ m ∈ Finset.Ioc 0 (N / d), (ghat m : ℂ) * e ((d : ℝ) * (m : ℝ) * α) := by
      apply Finset.sum_congr rfl
      intro m hm
      simp only [Finset.mem_Ioc] at hm
      have hmN : m ≤ N := le_trans hm.2 (Nat.div_le_self N d)
      rw [hghat]
      dsimp only
      rw [if_pos hmN]
      congr 1
      exact congrArg e (by push_cast; ring)
    rw [step1]
    symm
    apply Finset.sum_subset
    · intro m hm
      simp only [Finset.mem_Ioc] at hm ⊢
      omega
    · intro m hm hnot
      simp only [Finset.mem_Ioc] at hm hnot
      have hmV : m ≤ V := by omega
      have hz : ghat m = 0 := by
        rw [hghat]
        dsimp only
        split
        · exact tail_conv_eq_zero_of_le V m hmV
        · rfl
      rw [hz]
      simp
  rw [Finset.sum_congr rfl (fun d hd => by rw [hinner d hd])]
  have hterm : ∀ d ∈ Finset.Ioc 0 N,
      ‖(c d : ℂ) * ∑ m ∈ Finset.Ioc V (N / d), (ghat m : ℂ) * e ((d : ℝ) * (m : ℝ) * α)‖
      ≤ (if U < d then
          ‖∑ m ∈ Finset.Ioc V (N / d), (ghat m : ℂ) * e ((d : ℝ) * (m : ℝ) * α)‖ else 0) := by
    intro d _
    by_cases hdU : U < d
    · rw [if_pos hdU, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have := abs_moebius_tail_le_one U d
      rw [hc]
      calc |(((μ : ArithmeticFunction ℝ) - truncate (μ : ArithmeticFunction ℝ) U) d)| *
            ‖∑ m ∈ Finset.Ioc V (N / d), (ghat m : ℂ) * e ((d : ℝ) * (m : ℝ) * α)‖
          ≤ 1 * ‖∑ m ∈ Finset.Ioc V (N / d), (ghat m : ℂ) * e ((d : ℝ) * (m : ℝ) * α)‖ :=
            mul_le_mul_of_nonneg_right this (norm_nonneg _)
        _ = _ := one_mul _
    · rw [if_neg hdU]
      have hz : c d = 0 := by
        rw [hc]
        exact moebius_tail_eq_zero_of_le U d (by omega)
      rw [hz]
      simp
  calc ‖∑ d ∈ Finset.Ioc 0 N, (c d : ℂ) *
        ∑ m ∈ Finset.Ioc V (N / d), (ghat m : ℂ) * e ((d : ℝ) * (m : ℝ) * α)‖
      ≤ ∑ d ∈ Finset.Ioc 0 N,
          ‖(c d : ℂ) * ∑ m ∈ Finset.Ioc V (N / d), (ghat m : ℂ) * e ((d : ℝ) * (m : ℝ) * α)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ d ∈ Finset.Ioc 0 N, (if U < d then
          ‖∑ m ∈ Finset.Ioc V (N / d), (ghat m : ℂ) * e ((d : ℝ) * (m : ℝ) * α)‖ else 0) :=
        Finset.sum_le_sum hterm
    _ = ∑ d ∈ Finset.Ioc U N,
          ‖∑ m ∈ Finset.Ioc V (N / d), (ghat m : ℂ) * e ((d : ℝ) * (m : ℝ) * α)‖ := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr _ (fun d _ => rfl)
        ext d
        simp only [Finset.mem_filter, Finset.mem_Ioc]
        omega
    _ = ∑ d ∈ Finset.Ioc U Nmax,
          ‖∑ m ∈ Finset.Ioc V (N / d), (ghat m : ℂ) * e ((d : ℝ) * (m : ℝ) * α)‖ := by
        refine (Finset.sum_subset
          (Finset.Ioc_subset_Ioc_right (Nat.div_le_self N (V + 1))) ?_).symm
        intro d hd hnotin
        simp only [Finset.mem_Ioc] at hd hnotin
        have hdNmax : Nmax < d := by
          by_contra hcon
          push_neg at hcon
          exact hnotin ⟨hd.1, hcon⟩
        have hd0 : 0 < d := by omega
        have hNlt : N < d * (V + 1) :=
          (Nat.div_lt_iff_lt_mul (by omega : 0 < V + 1)).mp hdNmax
        have hNdV : N / d ≤ V := by
          have : N / d < V + 1 :=
            (Nat.div_lt_iff_lt_mul hd0).mpr (by rw [Nat.mul_comm]; exact hNlt)
          omega
        have hempty : Finset.Ioc V (N / d) = ∅ := Finset.Ioc_eq_empty (by omega)
        rw [hempty, Finset.sum_empty, norm_zero]
    _ ≤ Real.log N * (4 * Real.sqrt 10 * N / Real.sqrt (V + 1)
          + Real.sqrt 32 * N * ((Tmax - t₀ + 1 : ℕ) : ℝ) / Real.sqrt q
          + 64 * N * Real.sqrt (1 + Real.log (2 * q)) / Real.sqrt U
          + 6 * ((Tmax - t₀ + 1 : ℕ) : ℝ) * Real.sqrt (N * q * (1 + Real.log (2 * q)))) := by
        by_cases hcase : t₀ ≤ Tmax
        · have ht0pos : 1 ≤ t₀ := by
            rw [ht₀]
            exact Nat.log_pos (by norm_num) (by omega)
          have hNmaxpos : 0 < Nmax := by
            rcases Nat.eq_zero_or_pos Nmax with h0 | h0
            · exfalso
              have hT0 : Tmax = 0 := by rw [hTmax, h0]; simp
              omega
            · exact h0
          have hUt0 : (U : ℝ) ≤ 2 * (2 : ℝ) ^ t₀ := by
            have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (U + 1)
            rw [← ht₀] at h
            have hUle : U ≤ 2 ^ (t₀ + 1) := by omega
            calc (U : ℝ) ≤ ((2 ^ (t₀ + 1) : ℕ) : ℝ) := by exact_mod_cast hUle
              _ = 2 * (2 : ℝ) ^ t₀ := by push_cast; ring
          have hTmaxN : (2 : ℝ) ^ Tmax ≤ (N : ℝ) / (V + 1) := by
            have h1 : (2 : ℕ) ^ Tmax ≤ Nmax := by
              rw [hTmax]; exact Nat.pow_log_le_self 2 (by omega)
            have hVR : (0 : ℝ) < (V : ℝ) + 1 := by positivity
            rw [le_div_iff₀ hVR]
            have h3 : Nmax * (V + 1) ≤ N := by rw [hNmax]; exact Nat.div_mul_le_self N (V + 1)
            calc (2 : ℝ) ^ Tmax * ((V : ℝ) + 1)
                ≤ (Nmax : ℝ) * ((V : ℝ) + 1) := by
                  apply mul_le_mul_of_nonneg_right _ (by positivity)
                  calc (2 : ℝ) ^ Tmax = ((2 ^ Tmax : ℕ) : ℝ) := by push_cast; ring
                    _ ≤ (Nmax : ℝ) := by exact_mod_cast h1
              _ = (((Nmax * (V + 1) : ℕ)) : ℝ) := by push_cast; ring
              _ ≤ (N : ℝ) := by exact_mod_cast h3
          have hcover : Finset.Ioc U Nmax ⊆
              (Finset.Icc t₀ Tmax).biUnion (fun t => Finset.Ico (2 ^ t) (2 ^ t + 2 ^ t)) := by
            intro d hd
            simp only [Finset.mem_Ioc] at hd
            rw [Finset.mem_biUnion]
            refine ⟨Nat.log 2 d, ?_, ?_⟩
            · rw [Finset.mem_Icc, ht₀, hTmax]
              exact ⟨Nat.log_mono_right (by omega), Nat.log_mono_right hd.2⟩
            · rw [Finset.mem_Ico]
              refine ⟨Nat.pow_log_le_self 2 (by omega), ?_⟩
              have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) d
              rw [pow_succ] at this
              omega
          have hdisj : (↑(Finset.Icc t₀ Tmax) : Set ℕ).PairwiseDisjoint
              (fun t => Finset.Ico (2 ^ t) (2 ^ t + 2 ^ t)) := by
            intro t₁ _ t₂ _ hne
            apply Finset.disjoint_left.mpr
            intro h h1 h2
            simp only [Finset.mem_Ico] at h1 h2
            rcases Nat.lt_or_ge t₁ t₂ with hlt | hge
            · have : (2 : ℕ) ^ (t₁ + 1) ≤ 2 ^ t₂ := Nat.pow_le_pow_right (by norm_num) hlt
              rw [pow_succ] at this; omega
            · have hlt2 : t₂ < t₁ := lt_of_le_of_ne hge (Ne.symm hne)
              have : (2 : ℕ) ^ (t₂ + 1) ≤ 2 ^ t₁ := Nat.pow_le_pow_right (by norm_num) hlt2
              rw [pow_succ] at this; omega
          calc ∑ d ∈ Finset.Ioc U Nmax,
                ‖∑ m ∈ Finset.Ioc V (N / d), (ghat m : ℂ) * e ((d : ℝ) * (m : ℝ) * α)‖
              ≤ ∑ d ∈ (Finset.Icc t₀ Tmax).biUnion
                  (fun t => Finset.Ico (2 ^ t) (2 ^ t + 2 ^ t)),
                  ‖∑ m ∈ Finset.Ioc V (N / d), (ghat m : ℂ) * e ((d : ℝ) * (m : ℝ) * α)‖ :=
                Finset.sum_le_sum_of_subset_of_nonneg hcover (fun d _ _ => norm_nonneg _)
            _ = ∑ t ∈ Finset.Icc t₀ Tmax, ∑ d ∈ Finset.Ico (2 ^ t) (2 ^ t + 2 ^ t),
                  ‖∑ m ∈ Finset.Ioc V (N / d), (ghat m : ℂ) * e ((d : ℝ) * (m : ℝ) * α)‖ :=
                Finset.sum_biUnion hdisj
            _ ≤ _ :=
                s4_dyadic_assembly N q V U t₀ Tmax hq hN1 hU1 hcase hUt0 hTmaxN
                  (fun t => ∑ d ∈ Finset.Ico (2 ^ t) (2 ^ t + 2 ^ t),
                    ‖∑ m ∈ Finset.Ioc V (N / d), (ghat m : ℂ) * e ((d : ℝ) * (m : ℝ) * α)‖)
                  (fun t => Finset.sum_nonneg (fun d _ => norm_nonneg _))
                  (fun t ht => by
                    simp only [Finset.mem_Icc] at ht
                    have h2tN : (2 : ℕ) ^ t ≤ N := by
                      calc (2 : ℕ) ^ t ≤ 2 ^ Tmax := Nat.pow_le_pow_right (by norm_num) ht.2
                        _ ≤ Nmax := by rw [hTmax]; exact Nat.pow_log_le_self 2 (by omega)
                        _ ≤ N := Nat.div_le_self N (V + 1)
                    exact s4_block_hbnd a q N V t hq ha α hα ghat (Real.log N)
                      hghat0 hghatG hN1 h2tN)
        · have hle : Nmax ≤ U := by
            by_contra hcon
            push_neg at hcon
            exact hcase (by rw [ht₀, hTmax]; exact Nat.log_mono_right (by omega))
          rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
          apply mul_nonneg (Real.log_nonneg (by exact_mod_cast hN1))
          positivity
set_option maxHeartbeats 1000000 in
lemma S3_bound (V N : ℕ) (α : ℝ) :
    ‖∑ n ∈ Finset.Ioc 0 N, ((truncate Λ V n : ℝ) : ℂ) * e ((n : ℝ) * α)‖
      ≤ (V : ℝ) * Real.log V := by
  calc ‖∑ n ∈ Finset.Ioc 0 N, ((truncate Λ V n : ℝ) : ℂ) * e ((n : ℝ) * α)‖
      ≤ ∑ n ∈ Finset.Ioc 0 N, ‖((truncate Λ V n : ℝ) : ℂ) * e ((n : ℝ) * α)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Ioc 0 N, (if n ≤ V then Λ n else 0) := by
        apply Finset.sum_le_sum
        intro n _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (truncate_vonMangoldt_nonneg V n)]
        have he : ‖e ((n : ℝ) * α)‖ = 1 := by
          rw [e, Complex.norm_exp]
          have : (2 * (Real.pi : ℂ) * Complex.I * (((n : ℝ) * α : ℝ) : ℂ)).re = 0 := by
            simp [Complex.mul_re, Complex.mul_im]
          rw [this, Real.exp_zero]
        rw [he, mul_one, truncate_apply]
    _ ≤ ∑ n ∈ Finset.Ioc 0 V, Λ n := by
        rw [← Finset.sum_filter]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn
          simp only [Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
          omega
        · intro n _ _
          exact vonMangoldt_nonneg
    _ ≤ (V : ℝ) * Real.log V := sum_vonMangoldt_le V
set_option maxHeartbeats 1000000 in
lemma vinogradov_sup_skeleton (U V N : ℕ) (α : ℝ) :
    ‖∑ n ∈ Finset.Ioc 0 N, ((Λ n : ℝ) : ℂ) * e ((n : ℝ) * α)‖
      ≤ ‖∑ n ∈ Finset.Ioc 0 N,
            (((truncate (μ : ArithmeticFunction ℝ) U * ArithmeticFunction.log) n : ℝ) : ℂ)
              * e ((n : ℝ) * α)‖
        + ‖∑ n ∈ Finset.Ioc 0 N,
            (((truncate (μ : ArithmeticFunction ℝ) U * truncate Λ V
                * (ζ : ArithmeticFunction ℝ)) n : ℝ) : ℂ) * e ((n : ℝ) * α)‖
        + ‖∑ n ∈ Finset.Ioc 0 N, ((truncate Λ V n : ℝ) : ℂ) * e ((n : ℝ) * α)‖
        + ‖∑ n ∈ Finset.Ioc 0 N,
            (((((μ : ArithmeticFunction ℝ) - truncate (μ : ArithmeticFunction ℝ) U)
                * ((Λ - truncate Λ V) * (ζ : ArithmeticFunction ℝ))) n : ℝ) : ℂ)
              * e ((n : ℝ) * α)‖ := by
  rw [vaughan_sum_decomposition (truncate (μ : ArithmeticFunction ℝ) U) (truncate Λ V)
    (fun n => e ((n : ℝ) * α)) N]
  have hassoc : ((μ : ArithmeticFunction ℝ) - truncate (μ : ArithmeticFunction ℝ) U)
      * (Λ - truncate Λ V) * (ζ : ArithmeticFunction ℝ)
      = ((μ : ArithmeticFunction ℝ) - truncate (μ : ArithmeticFunction ℝ) U)
      * ((Λ - truncate Λ V) * (ζ : ArithmeticFunction ℝ)) := mul_assoc _ _ _
  rw [hassoc]
  set S1 : ℂ := ∑ n ∈ Finset.Ioc 0 N,
      (((truncate (μ : ArithmeticFunction ℝ) U * ArithmeticFunction.log) n : ℝ) : ℂ)
        * e ((n : ℝ) * α) with hS1
  set S2 : ℂ := ∑ n ∈ Finset.Ioc 0 N,
      (((truncate (μ : ArithmeticFunction ℝ) U * truncate Λ V
          * (ζ : ArithmeticFunction ℝ)) n : ℝ) : ℂ) * e ((n : ℝ) * α) with hS2
  set S3 : ℂ := ∑ n ∈ Finset.Ioc 0 N, ((truncate Λ V n : ℝ) : ℂ) * e ((n : ℝ) * α) with hS3
  set S4 : ℂ := ∑ n ∈ Finset.Ioc 0 N,
      (((((μ : ArithmeticFunction ℝ) - truncate (μ : ArithmeticFunction ℝ) U)
          * ((Λ - truncate Λ V) * (ζ : ArithmeticFunction ℝ))) n : ℝ) : ℂ)
        * e ((n : ℝ) * α) with hS4
  calc ‖S1 - S2 + S3 + S4‖
      ≤ ‖S1 - S2 + S3‖ + ‖S4‖ := norm_add_le _ _
    _ ≤ (‖S1 - S2‖ + ‖S3‖) + ‖S4‖ := by
        have := norm_add_le (S1 - S2) S3
        linarith
    _ ≤ ((‖S1‖ + ‖S2‖) + ‖S3‖) + ‖S4‖ := by
        have := norm_sub_le S1 S2
        linarith
    _ = ‖S1‖ + ‖S2‖ + ‖S3‖ + ‖S4‖ := by ring
set_option maxHeartbeats 1000000 in
lemma S2_bound_tight (a q : ℕ) (hq : 2 ≤ q) (ha : Nat.Coprime a q) (α : ℝ)
    (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) (U V N : ℕ)
    (hUV : U * V ≤ N) (hUV1 : 1 ≤ U * V) :
    ‖∑ n ∈ Finset.Ioc 0 N,
        (((truncate (μ : ArithmeticFunction ℝ) U * truncate Λ V
            * (ζ : ArithmeticFunction ℝ)) n : ℝ) : ℂ) * e ((n : ℝ) * α)‖
      ≤ Real.log (U * V) *
          ((2 * (N : ℝ) / q) * (1 + Real.log (U * V))
            + ((U * V / (q / 2) + 1 : ℕ) : ℝ)
              * (2 * (2 * (q : ℝ)) + 4 * q * (1 + Real.log (2 * q)))) := by
  set c : ArithmeticFunction ℝ := truncate (μ : ArithmeticFunction ℝ) U * truncate Λ V with hc
  have hlogUV0 : (0 : ℝ) ≤ Real.log (U * V) := by
    apply Real.log_nonneg
    exact_mod_cast hUV1

  have hre : ∑ n ∈ Finset.Ioc 0 N,
      ((c * (ζ : ArithmeticFunction ℝ)) n : ℂ) * e ((n : ℝ) * α)
      = ∑ t ∈ Finset.Ioc 0 N, (c t : ℂ) *
          ∑ m ∈ Finset.Ioc 0 (N / t), e ((m : ℝ) * ((t : ℝ) * α)) := by
    rw [sum_Ioc_mul_weight_eq_sum_sum c (ζ : ArithmeticFunction ℝ)
      (fun n => e ((n : ℝ) * α)) N]
    apply Finset.sum_congr rfl
    intro t _
    congr 1
    rw [sum_Ioc_zeta_mul (fun m => e (((t * m : ℕ) : ℝ) * α)) (N / t)]
    apply Finset.sum_congr rfl
    intro m _
    exact congrArg e (by push_cast; ring)
  rw [hre]

  set cap : ℕ → ℝ := fun t =>
    (if (t : ℝ) * α - round ((t : ℝ) * α) = 0 then ((N / t : ℕ) : ℝ)
     else min ((N / t : ℕ) : ℝ) (1 / (2 * |(t : ℝ) * α - round ((t : ℝ) * α)|))) with hcap
  have hcap0 : ∀ t, 0 ≤ cap t := by
    intro t
    rw [hcap]
    dsimp only
    split
    · positivity
    · exact le_min (by positivity) (by positivity)
  have hterm : ∀ t ∈ Finset.Ioc 0 N,
      ‖(c t : ℂ) * ∑ m ∈ Finset.Ioc 0 (N / t), e ((m : ℝ) * ((t : ℝ) * α))‖
      ≤ (if t ≤ U * V then Real.log (U * V) * cap t else 0) := by
    intro t ht
    simp only [Finset.mem_Ioc] at ht
    by_cases htuv : t ≤ U * V
    · rw [if_pos htuv, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |c t| ≤ Real.log (U * V) := by
        calc |c t| ≤ Real.log t := abs_truncate_mul_le_log U V t
          _ ≤ Real.log (U * V) := by
            apply Real.log_le_log (by exact_mod_cast ht.1)
            exact_mod_cast htuv
      have h2 : ‖∑ m ∈ Finset.Ioc 0 (N / t), e ((m : ℝ) * ((t : ℝ) * α))‖ ≤ cap t := by
        rw [hcap]
        exact exp_sum_Ioc_min_bound ((t : ℝ) * α) (N / t)
      exact mul_le_mul h1 h2 (norm_nonneg _) hlogUV0
    · rw [if_neg htuv]
      push_neg at htuv
      have hz : c t = 0 := truncate_mul_eq_zero_of_gt _ _ U V t htuv
      rw [hz]
      simp
  calc ‖∑ t ∈ Finset.Ioc 0 N, (c t : ℂ) *
        ∑ m ∈ Finset.Ioc 0 (N / t), e ((m : ℝ) * ((t : ℝ) * α))‖
      ≤ ∑ t ∈ Finset.Ioc 0 N,
          ‖(c t : ℂ) * ∑ m ∈ Finset.Ioc 0 (N / t), e ((m : ℝ) * ((t : ℝ) * α))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ t ∈ Finset.Ioc 0 N, (if t ≤ U * V then Real.log (U * V) * cap t else 0) :=
        Finset.sum_le_sum hterm
    _ = ∑ t ∈ Finset.Ioc 0 (U * V), Real.log (U * V) * cap t := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr _ (fun t _ => rfl)
        ext t
        simp only [Finset.mem_filter, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨h1, _⟩, h3⟩
          exact ⟨h1, h3⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨h1, le_trans h2 hUV⟩, h2⟩
    _ = Real.log (U * V) * ∑ t ∈ Finset.Ioc 0 (U * V), cap t := (Finset.mul_sum _ _ _).symm
    _ ≤ Real.log (U * V) *
        ((2 * (N : ℝ) / q) * (1 + Real.log (U * V))
          + ((U * V / (q / 2) + 1 : ℕ) : ℝ)
            * (2 * (2 * (q : ℝ)) + 4 * q * (1 + Real.log (2 * q)))) := by
        apply mul_le_mul_of_nonneg_left _ hlogUV0
        have := min_sum_tight a q hq ha α hα N (U * V)
        rw [hcap]
        push_cast at this ⊢
        exact this
set_option maxHeartbeats 1000000 in
lemma S1_bound_tight (a q : ℕ) (hq : 2 ≤ q) (ha : Nat.Coprime a q) (α : ℝ)
    (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) (U N : ℕ) (hU : U ≤ N) :
    ‖∑ n ∈ Finset.Ioc 0 N,
        (((truncate (μ : ArithmeticFunction ℝ) U * ArithmeticFunction.log) n : ℝ) : ℂ)
          * e ((n : ℝ) * α)‖
      ≤ 2 * Real.log (N + 1) *
          (((2 * (N : ℝ) / q) * (1 + Real.log U)
            + ((U / (q / 2) + 1 : ℕ) : ℝ)
              * (2 * (2 * (q : ℝ)) + 4 * q * (1 + Real.log (2 * q)))) + U) := by
  have hlogN0 : (0 : ℝ) ≤ Real.log (N + 1) := by
    apply Real.log_nonneg
    push_cast
    linarith
  set cap : ℕ → ℝ := fun t =>
    (if (t : ℝ) * α - round ((t : ℝ) * α) = 0 then ((N / t : ℕ) : ℝ)
     else min ((N / t : ℕ) : ℝ) (1 / (2 * |(t : ℝ) * α - round ((t : ℝ) * α)|))) with hcap
  have hcap0 : ∀ t, 0 ≤ cap t := by
    intro t
    rw [hcap]
    dsimp only
    split
    · positivity
    · exact le_min (by positivity) (by positivity)

  rw [sum_Ioc_mul_weight_eq_sum_sum (truncate (μ : ArithmeticFunction ℝ) U)
    ArithmeticFunction.log (fun n => e ((n : ℝ) * α)) N]

  have hinner : ∀ d ∈ Finset.Ioc 0 N,
      ‖∑ m ∈ Finset.Ioc 0 (N / d), ((ArithmeticFunction.log m : ℝ) : ℂ)
          * e (((d * m : ℕ) : ℝ) * α)‖
      ≤ 2 * Real.log (N + 1) * (cap d + 1) := by
    intro d hd
    simp only [Finset.mem_Ioc] at hd
    set M : ℕ := N / d with hM
    set β : ℝ := (d : ℝ) * α with hβ

    have hstep1 : ∑ m ∈ Finset.Ioc 0 M, ((ArithmeticFunction.log m : ℝ) : ℂ)
          * e (((d * m : ℕ) : ℝ) * α)
        = ∑ m ∈ Finset.Ioc 0 M, ((Real.log m : ℝ) : ℂ) * e ((m : ℝ) * β) := by
      apply Finset.sum_congr rfl
      intro m _
      rw [ArithmeticFunction.log_apply]
      congr 1
      exact congrArg e (by rw [hβ]; push_cast; ring)

    have hstep2 : ∑ m ∈ Finset.Ioc 0 M, ((Real.log m : ℝ) : ℂ) * e ((m : ℝ) * β)
        = ∑ m ∈ Finset.range (M + 1), ((Real.log m : ℝ) : ℂ) * e ((m : ℝ) * β) := by
      apply Finset.sum_subset
      · intro m hm
        simp only [Finset.mem_Ioc] at hm
        simp only [Finset.mem_range]
        omega
      · intro m hm hnotm
        simp only [Finset.mem_range] at hm
        simp only [Finset.mem_Ioc] at hnotm
        have hm0 : m = 0 := by omega
        subst hm0
        simp

    have hstep3 : ∑ m ∈ Finset.range (M + 1), ((Real.log m : ℝ) : ℂ) * e ((m : ℝ) * β)
        = ∑ m ∈ Finset.range (M + 1),
            ((Real.log ((min m (M + 1) : ℕ) : ℝ) : ℝ) : ℂ) * e ((m : ℝ) * β) := by
      apply Finset.sum_congr rfl
      intro m hm
      simp only [Finset.mem_range] at hm
      rw [min_eq_left (by omega : m ≤ M + 1)]
    have habel := abel_exp_sum (fun m => Real.log ((min m (M + 1) : ℕ) : ℝ))
      (fun m => log_natCast_nonneg _)
      (by
        intro x y h
        exact log_natCast_monotone (by omega : min x (M + 1) ≤ min y (M + 1)))
      (Real.log ((M + 1 : ℕ) : ℝ))
      (fun m => by exact log_natCast_monotone (min_le_right m (M + 1)))
      β (M + 1)
    have hlogM : Real.log ((M + 1 : ℕ) : ℝ) ≤ Real.log (N + 1) := by
      have h1 : (M : ℕ) + 1 ≤ N + 1 := by
        have : M ≤ N := hM ▸ Nat.div_le_self N d
        omega
      have := log_natCast_monotone (show (M + 1 : ℕ) ≤ (N + 1 : ℕ) from h1)
      push_cast at this ⊢
      exact this
    have hcapd : (if β - round β = 0 then ((M + 1 : ℕ) : ℝ)
        else min ((M + 1 : ℕ) : ℝ) (1 / (2 * |β - round β|))) ≤ cap d + 1 := by
      have h1 := cap_succ_le β M
      have h2 : (if β - round β = 0 then (M : ℝ)
          else min (M : ℝ) (1 / (2 * |β - round β|))) = cap d := by
        rw [hcap, hβ, hM]
      rw [h2] at h1
      exact h1
    have hcapnn : (0 : ℝ) ≤ (if β - round β = 0 then ((M + 1 : ℕ) : ℝ)
        else min ((M + 1 : ℕ) : ℝ) (1 / (2 * |β - round β|))) := by
      split
      · positivity
      · exact le_min (by positivity) (by positivity)
    calc ‖∑ m ∈ Finset.Ioc 0 M, ((ArithmeticFunction.log m : ℝ) : ℂ)
          * e (((d * m : ℕ) : ℝ) * α)‖
        = ‖∑ m ∈ Finset.range (M + 1),
            ((Real.log ((min m (M + 1) : ℕ) : ℝ) : ℝ) : ℂ) * e ((m : ℝ) * β)‖ := by
          rw [hstep1, hstep2, hstep3]
      _ ≤ 2 * Real.log ((M + 1 : ℕ) : ℝ)
            * (if β - round β = 0 then ((M + 1 : ℕ) : ℝ)
               else min ((M + 1 : ℕ) : ℝ) (1 / (2 * |β - round β|))) := by
          have := habel
          push_cast at this ⊢
          exact this
      _ ≤ 2 * Real.log (N + 1) * (cap d + 1) := by
          apply mul_le_mul
          · have : (0:ℝ) ≤ 2 := by norm_num
            nlinarith [hlogM]
          · exact hcapd
          · exact hcapnn
          · positivity

  have hterm : ∀ d ∈ Finset.Ioc 0 N,
      ‖(truncate (μ : ArithmeticFunction ℝ) U d : ℂ) *
        ∑ m ∈ Finset.Ioc 0 (N / d), ((ArithmeticFunction.log m : ℝ) : ℂ)
          * e (((d * m : ℕ) : ℝ) * α)‖
      ≤ (if d ≤ U then 2 * Real.log (N + 1) * (cap d + 1) else 0) := by
    intro d hd
    by_cases hdU : d ≤ U
    · rw [if_pos hdU, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |truncate (μ : ArithmeticFunction ℝ) U d| *
            ‖∑ m ∈ Finset.Ioc 0 (N / d), ((ArithmeticFunction.log m : ℝ) : ℂ)
              * e (((d * m : ℕ) : ℝ) * α)‖
          ≤ 1 * (2 * Real.log (N + 1) * (cap d + 1)) := by
            apply mul_le_mul (abs_truncate_moebius_le_one U d) (hinner d hd)
              (norm_nonneg _) (by norm_num)
        _ = 2 * Real.log (N + 1) * (cap d + 1) := one_mul _
    · rw [if_neg hdU]
      have hz : truncate (μ : ArithmeticFunction ℝ) U d = 0 := by
        rw [truncate_apply, if_neg hdU]
      rw [hz]
      simp
  calc ‖∑ d ∈ Finset.Ioc 0 N, (truncate (μ : ArithmeticFunction ℝ) U d : ℂ) *
        ∑ m ∈ Finset.Ioc 0 (N / d), ((ArithmeticFunction.log m : ℝ) : ℂ)
          * e (((d * m : ℕ) : ℝ) * α)‖
      ≤ ∑ d ∈ Finset.Ioc 0 N,
          ‖(truncate (μ : ArithmeticFunction ℝ) U d : ℂ) *
            ∑ m ∈ Finset.Ioc 0 (N / d), ((ArithmeticFunction.log m : ℝ) : ℂ)
              * e (((d * m : ℕ) : ℝ) * α)‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ Finset.Ioc 0 N, (if d ≤ U then 2 * Real.log (N + 1) * (cap d + 1) else 0) :=
        Finset.sum_le_sum hterm
    _ = ∑ d ∈ Finset.Ioc 0 U, 2 * Real.log (N + 1) * (cap d + 1) := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr _ (fun t _ => rfl)
        ext t
        simp only [Finset.mem_filter, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨h1, _⟩, h3⟩
          exact ⟨h1, h3⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨h1, le_trans h2 hU⟩, h2⟩
    _ = 2 * Real.log (N + 1) * (∑ d ∈ Finset.Ioc 0 U, cap d + U) := by
        have hsplit : ∀ d ∈ Finset.Ioc 0 U,
            2 * Real.log (N + 1) * (cap d + 1)
            = 2 * Real.log (N + 1) * cap d + 2 * Real.log (N + 1) := fun d _ => by ring
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ 2 * Real.log (N + 1) *
        (((2 * (N : ℝ) / q) * (1 + Real.log U)
          + ((U / (q / 2) + 1 : ℕ) : ℝ)
            * (2 * (2 * (q : ℝ)) + 4 * q * (1 + Real.log (2 * q)))) + U) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        have hd := min_sum_tight a q hq ha α hα N U
        have hsum : ∑ d ∈ Finset.Ioc 0 U, cap d
            ≤ (2 * (N : ℝ) / q) * (1 + Real.log U)
              + ((U / (q / 2) + 1 : ℕ) : ℝ)
                * (2 * (2 * (q : ℝ)) + 4 * q * (1 + Real.log (2 * q))) := by
          calc ∑ d ∈ Finset.Ioc 0 U, cap d
              = ∑ h ∈ Finset.Ioc 0 U,
                  (if (h : ℝ) * α - round ((h : ℝ) * α) = 0 then ((N / h : ℕ) : ℝ)
                   else min ((N / h : ℕ) : ℝ)
                     (1 / (2 * |(h : ℝ) * α - round ((h : ℝ) * α)|))) := by
                apply Finset.sum_congr rfl
                intro h _
                rw [hcap]
            _ ≤ _ := hd
        linarith
set_option maxHeartbeats 1000000 in
theorem vinogradov_sup_tight2 (a q : ℕ) (hq : 2 ≤ q) (ha : Nat.Coprime a q) (α : ℝ)
    (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) (U V N : ℕ)
    (hU : U ≤ N) (hUV : U * V ≤ N) (hUV1 : 1 ≤ U * V) :
    ‖∑ n ∈ Finset.Ioc 0 N, ((Λ n : ℝ) : ℂ) * e ((n : ℝ) * α)‖
      ≤ 2 * Real.log (N + 1) *
          (((2 * (N : ℝ) / q) * (1 + Real.log U)
            + ((U / (q / 2) + 1 : ℕ) : ℝ)
              * (2 * (2 * (q : ℝ)) + 4 * q * (1 + Real.log (2 * q)))) + U)
        + Real.log (U * V) *
          ((2 * (N : ℝ) / q) * (1 + Real.log (U * V))
            + ((U * V / (q / 2) + 1 : ℕ) : ℝ)
              * (2 * (2 * (q : ℝ)) + 4 * q * (1 + Real.log (2 * q))))
        + (V : ℝ) * Real.log V
        + Real.log N * (4 * Real.sqrt 10 * N / Real.sqrt (V + 1)
            + Real.sqrt 32 * N
                * ((Nat.log 2 (N / (V + 1)) - Nat.log 2 (U + 1) + 1 : ℕ) : ℝ) / Real.sqrt q
            + 64 * N * Real.sqrt (1 + Real.log (2 * q)) / Real.sqrt U
            + 6 * ((Nat.log 2 (N / (V + 1)) - Nat.log 2 (U + 1) + 1 : ℕ) : ℝ)
                * Real.sqrt (N * q * (1 + Real.log (2 * q)))) := by
  have hN1 : 1 ≤ N := le_trans hUV1 hUV
  have hU1 : 1 ≤ U := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hUV1)
  refine le_trans (vinogradov_sup_skeleton U V N α) ?_
  have h1 := S1_bound_tight a q hq ha α hα U N hU
  have h2 := S2_bound_tight a q hq ha α hα U V N hUV hUV1
  have h3 := S3_bound V N α
  have h4 := S4_bound_tight a q hq ha α hα U V N hU1 hN1
  linarith
end VaughanDecomposition
end MinSum
open MinSum
open Finset
namespace MinorArc
set_option maxHeartbeats 4000000 in
lemma natlog2_le_two_log (N : ℕ) (hN : 2 ≤ N) : ((Nat.log 2 N : ℕ) : ℝ) ≤ 2 * Real.log N := by
  have hself : (2 : ℕ) ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hlog : ((Nat.log 2 N : ℝ)) * Real.log 2 ≤ Real.log N := by
    have h1 : Real.log ((2 : ℝ) ^ Nat.log 2 N) ≤ Real.log N :=
      Real.log_le_log (by positivity) (by exact_mod_cast hself)
    rwa [Real.log_pow] at h1
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hk0 : (0:ℝ) ≤ ((Nat.log 2 N : ℕ) : ℝ) := by positivity
  nlinarith [hlog, hlog2, hk0, mul_nonneg hk0 (show (0:ℝ) ≤ Real.log 2 - 1/2 by linarith)]
set_option maxHeartbeats 4000000 in
lemma csup_g1 (a b c d p q Z L : ℝ)
    (ha : a ≤ L) (ha0 : 0 ≤ a) (hb : b ≤ 2 * Z) (hc : 1 + c ≤ L) (hc0 : 0 ≤ 1 + c)
    (hpq : 16 * p + 4 * q ≤ 20 * Z) (hd : 2 + d ≤ 2 * L) (hd0 : 0 ≤ 2 + d) (hp : p ≤ Z * L)
    (hZ0 : 0 ≤ Z) (hL1 : 1 ≤ L) :
    2 * a * (b * (1 + c) + (16 * p + 4 * q) * (2 + d) + p) ≤ 90 * (Z * L ^ 3) := by
  have hA : b * (1 + c) ≤ 2 * (Z * L) := by
    calc b * (1 + c) ≤ (2 * Z) * L := mul_le_mul hb hc hc0 (by linarith)
      _ = 2 * (Z * L) := by ring
  have hBb : (16 * p + 4 * q) * (2 + d) ≤ 40 * (Z * L) := by
    calc (16 * p + 4 * q) * (2 + d) ≤ (20 * Z) * (2 * L) := mul_le_mul hpq hd hd0 (by linarith)
      _ = 40 * (Z * L) := by ring
  have hin : b * (1 + c) + (16 * p + 4 * q) * (2 + d) + p ≤ 43 * (Z * L) := by
    nlinarith [hA, hBb, hp]
  calc 2 * a * (b * (1 + c) + (16 * p + 4 * q) * (2 + d) + p)
      ≤ 2 * a * (43 * (Z * L)) := by apply mul_le_mul_of_nonneg_left hin (by linarith)
    _ ≤ (2 * L) * (43 * (Z * L)) := by apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 86 * (Z * L ^ 2) := by ring
    _ ≤ 90 * (Z * L ^ 3) := by
        nlinarith [mul_nonneg (mul_nonneg hZ0 (sq_nonneg L)) (show (0:ℝ) ≤ 90 * L - 86 by linarith)]
set_option maxHeartbeats 4000000 in
lemma csup_g2 (b cc d p q Z L : ℝ)
    (hf : cc ≤ 2 * L) (hf0 : 0 ≤ cc) (hb : b ≤ 2 * Z) (hc : 1 + cc ≤ 2 * L) (hc0 : 0 ≤ 1 + cc)
    (hpq : 16 * (p * p) + 4 * q ≤ 20 * Z) (hd : 2 + d ≤ 2 * L) (hd0 : 0 ≤ 2 + d)
    (hZ0 : 0 ≤ Z) (hL1 : 1 ≤ L) :
    cc * (b * (1 + cc) + (16 * (p * p) + 4 * q) * (2 + d)) ≤ 90 * (Z * L ^ 3) := by
  have hA : b * (1 + cc) ≤ 4 * (Z * L) := by
    calc b * (1 + cc) ≤ (2 * Z) * (2 * L) := mul_le_mul hb hc hc0 (by linarith)
      _ = 4 * (Z * L) := by ring
  have hBb : (16 * (p * p) + 4 * q) * (2 + d) ≤ 40 * (Z * L) := by
    calc (16 * (p * p) + 4 * q) * (2 + d) ≤ (20 * Z) * (2 * L) := mul_le_mul hpq hd hd0 (by linarith)
      _ = 40 * (Z * L) := by ring
  have hin : b * (1 + cc) + (16 * (p * p) + 4 * q) * (2 + d) ≤ 44 * (Z * L) := by
    nlinarith [hA, hBb]
  calc cc * (b * (1 + cc) + (16 * (p * p) + 4 * q) * (2 + d))
      ≤ cc * (44 * (Z * L)) := by apply mul_le_mul_of_nonneg_left hin hf0
    _ ≤ (2 * L) * (44 * (Z * L)) := by apply mul_le_mul_of_nonneg_right hf (by positivity)
    _ = 88 * (Z * L ^ 2) := by ring
    _ ≤ 90 * (Z * L ^ 3) := by
        nlinarith [mul_nonneg (mul_nonneg hZ0 (sq_nonneg L)) (show (0:ℝ) ≤ 90 * L - 88 by linarith)]
set_option maxHeartbeats 4000000 in
lemma csup_g4 (a t1 t2 t3 t4 Z L : ℝ)
    (ha : a ≤ L) (ha0 : 0 ≤ a) (h1 : t1 ≤ 16 * Z) (h2 : t2 ≤ 12 * (Z * L))
    (h3 : t3 ≤ 64 * (Z * L)) (h4 : t4 ≤ 12 * (Z * L ^ 2)) (hZ0 : 0 ≤ Z) (hL1 : 1 ≤ L) :
    a * (t1 + t2 + t3 + t4) ≤ 110 * (Z * L ^ 3) := by
  have hin : t1 + t2 + t3 + t4 ≤ 110 * (Z * L ^ 2) := by
    nlinarith [h1, h2, h3, h4, mul_nonneg hZ0 (show (0:ℝ) ≤ L ^ 2 - 1 by nlinarith [hL1]),
      mul_nonneg (mul_nonneg hZ0 (show (0:ℝ) ≤ L by linarith)) (show (0:ℝ) ≤ L - 1 by linarith)]
  calc a * (t1 + t2 + t3 + t4) ≤ a * (110 * (Z * L ^ 2)) := mul_le_mul_of_nonneg_left hin ha0
    _ ≤ L * (110 * (Z * L ^ 2)) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = 110 * (Z * L ^ 3) := by ring
set_option maxHeartbeats 4000000 in
lemma minorCsup_bound (N P Q : ℕ) (hP2 : 2 ≤ P) (hPN : P ^ 3 ≤ N) (hPQ : P * Q ≤ N) :
    minorCsup N P P P Q ≤ 300 * (N : ℝ) * (Real.log N + 2) ^ 3 / Real.sqrt P := by
  have hP1 : 1 ≤ P := by omega
  have hPR : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP2
  have hN8 : 8 ≤ N := le_trans (by norm_num : (8:ℕ) ≤ 2^3) (le_trans (Nat.pow_le_pow_left hP2 3) hPN)
  have hNR : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN8
  have hPcube : (P : ℝ) ≤ (P : ℝ) ^ 3 := by
    have h1 : (1 : ℝ) ≤ (P : ℝ) ^ 2 := by nlinarith [hPR]
    calc (P : ℝ) = P * 1 := by ring
      _ ≤ P * P ^ 2 := by apply mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = P ^ 3 := by ring
  have hPNR : (P : ℝ) ≤ (N : ℝ) := le_trans hPcube (by exact_mod_cast hPN)
  have hPQR : (P : ℝ) * Q ≤ N := by exact_mod_cast hPQ
  have hQ0R : (0:ℝ) ≤ (Q:ℝ) := by positivity
  have hQR : (Q : ℝ) ≤ N := by
    nlinarith [hPQR, hPR, hQ0R, mul_nonneg (show (0:ℝ) ≤ (P:ℝ) - 1 by linarith) hQ0R]
  have hsP1 : (1 : ℝ) ≤ Real.sqrt P := by
    rw [show (1:ℝ) = Real.sqrt 1 from (Real.sqrt_one).symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsPpos : (0 : ℝ) < Real.sqrt P := by linarith
  have hlogN0 : (0 : ℝ) ≤ Real.log N := Real.log_nonneg (by linarith)
  have hlogNP : Real.log P ≤ Real.log N := Real.log_le_log (by linarith) hPNR
  have hlogQN : Real.log Q ≤ Real.log N := by
    rcases Nat.eq_zero_or_pos Q with hQ0 | hQ0
    · simp [hQ0]; positivity
    · exact Real.log_le_log (by exact_mod_cast hQ0) hQR
  have hlog2QN : Real.log (2 * (Q:ℝ)) ≤ Real.log N + 1 := by
    rcases Nat.eq_zero_or_pos Q with hQ0 | hQ0
    · simp [hQ0]; linarith
    · have : Real.log (2 * (Q:ℝ)) = Real.log 2 + Real.log Q := Real.log_mul (by norm_num) (by
        exact_mod_cast hQ0.ne')
      rw [this]
      nlinarith [hlogQN, Real.log_two_lt_d9]

  have hPcubeR : (P : ℝ) ^ 3 ≤ N := by exact_mod_cast hPN
  have hsqrtN : Real.sqrt N ≤ N := by
    have h : Real.sqrt (N : ℝ) ≤ Real.sqrt ((N : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [hNR])
    rwa [Real.sqrt_sq (by positivity)] at h
  have hPsP : (P : ℝ) * Real.sqrt P ≤ N := by
    have h : (P : ℝ) * Real.sqrt P = Real.sqrt ((P : ℝ) ^ 3) := by
      rw [show (P : ℝ) ^ 3 = (P : ℝ) ^ 2 * P by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
    rw [h]
    exact le_trans (Real.sqrt_le_sqrt hPcubeR) hsqrtN
  have hP2sP : (P : ℝ) ^ 2 * Real.sqrt P ≤ N := by
    have h : (P : ℝ) ^ 2 * Real.sqrt P = Real.sqrt ((P : ℝ) ^ 5) := by
      rw [show (P : ℝ) ^ 5 = ((P : ℝ) ^ 2) ^ 2 * P by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
    rw [h]
    have hP5 : (P : ℝ) ^ 5 ≤ (N : ℝ) ^ 2 := by
      have h6 : ((P : ℝ) ^ 3) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hPcubeR 2
      nlinarith [h6, mul_nonneg (pow_nonneg (show (0:ℝ) ≤ (P:ℝ) by linarith) 5)
        (show (0:ℝ) ≤ (P:ℝ) - 1 by linarith)]
    calc Real.sqrt ((P : ℝ) ^ 5) ≤ Real.sqrt ((N : ℝ) ^ 2) := Real.sqrt_le_sqrt hP5
      _ = N := Real.sqrt_sq (by positivity)
  have hsqrtPsq : Real.sqrt P / P = 1 / Real.sqrt P := by
    rw [div_eq_div_iff (ne_of_gt (show (0:ℝ) < (P:ℝ) by linarith)) (ne_of_gt hsPpos), one_mul]
    exact Real.mul_self_sqrt (by linarith)
  have hQsP : (Q : ℝ) * Real.sqrt P ≤ N := by
    have hQle : (Q : ℝ) ≤ N / P := by rw [le_div_iff₀ (by linarith)]; nlinarith [hPQR]
    calc (Q : ℝ) * Real.sqrt P ≤ (N / P) * Real.sqrt P :=
          mul_le_mul_of_nonneg_right hQle (Real.sqrt_nonneg _)
      _ = N * (Real.sqrt P / P) := by ring
      _ = N * (1 / Real.sqrt P) := by rw [hsqrtPsq]
      _ ≤ N * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          rw [div_le_one hsPpos]; exact hsP1
      _ = N := by ring

  set L : ℝ := Real.log N + 2 with hLdef
  have hL2 : (2 : ℝ) ≤ L := by rw [hLdef]; linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hL0 : (0 : ℝ) ≤ L := by linarith
  set Y : ℝ := (N : ℝ) * L ^ 3 / Real.sqrt P with hYdef
  have hYpos : (0 : ℝ) ≤ Y := by rw [hYdef]; positivity

  have hbnd : ∀ (X c : ℝ), 0 ≤ c → X * Real.sqrt P ≤ c * (N * L ^ 3) → X ≤ c * Y := by
    intro X c hc hX
    rw [hYdef, show c * ((N : ℝ) * L ^ 3 / Real.sqrt P) = c * (N * L ^ 3) / Real.sqrt P by ring,
      le_div_iff₀ hsPpos]
    exact hX
  have hlog1P : (1 : ℝ) + Real.log P ≤ L := by rw [hLdef]; linarith [hlogNP]
  have hlogN1 : Real.log (↑N + 1) ≤ L := by
    rw [hLdef]
    have : Real.log (↑N + 1) ≤ Real.log (2 * N) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by positivity)] at this
    nlinarith [this, Real.log_two_lt_d9]
  have hlog2Q_L : (2 : ℝ) + Real.log (2 * (Q : ℝ)) ≤ 2 * L := by rw [hLdef]; linarith [hlog2QN]
  have hlogPP : (1 : ℝ) + Real.log (↑P * ↑P) ≤ 2 * L := by
    rw [Real.log_mul (by positivity) (by positivity)]; rw [hLdef]; linarith [hlogNP]
  have hlogPP2 : Real.log (↑P * ↑P) ≤ 2 * L := by
    rw [Real.log_mul (by positivity) (by positivity)]; rw [hLdef]; linarith [hlogNP]
  have hlogN_L : Real.log N ≤ L := by rw [hLdef]; linarith
  have hlogP_L : Real.log P ≤ L := by rw [hLdef]; linarith [hlogNP]
  have hk_L : ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 2 * L := by
    push_cast
    have := natlog2_le_two_log N (by omega)
    rw [hLdef]; linarith

  set Z : ℝ := (N : ℝ) / Real.sqrt P with hZdef
  have hZ0 : (0 : ℝ) ≤ Z := by rw [hZdef]; positivity
  have hYZ : Y = Z * L ^ 3 := by rw [hYdef, hZdef]; ring
  have hsPP : Real.sqrt P ≤ P := by
    nlinarith [Real.mul_self_sqrt (show (0:ℝ) ≤ (P:ℝ) by linarith), hsP1]
  have hlog2Q_nonneg : (0 : ℝ) ≤ Real.log (2 * (Q : ℝ)) := by
    rcases Nat.eq_zero_or_pos Q with hQ0 | hQ0
    · simp [hQ0]
    · have hq1 : (1:ℝ) ≤ (Q:ℝ) := by exact_mod_cast hQ0
      exact Real.log_nonneg (by linarith)
  have h2NP : 2 * (N : ℝ) / P ≤ 2 * Z := by
    rw [hZdef, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) hsPpos hsPP) (by norm_num)
  have hPZ : (P : ℝ) ≤ Z := by rw [hZdef, le_div_iff₀ hsPpos]; exact hPsP
  have hP2Z : (P : ℝ) ^ 2 ≤ Z := by rw [hZdef, le_div_iff₀ hsPpos]; exact hP2sP
  have hQZ : (Q : ℝ) ≤ Z := by rw [hZdef, le_div_iff₀ hsPpos]; exact hQsP
  have hlogP0 : (0 : ℝ) ≤ Real.log P := Real.log_nonneg (by linarith)
  have h2Q0 : (0 : ℝ) ≤ 2 + Real.log (2 * (Q : ℝ)) := by linarith [hlog2Q_nonneg]
  have hLL2 : L ≤ L ^ 2 := by nlinarith [hL1]
  have hZL : Z ≤ Z * L := by nlinarith [hZ0, hL1]
  have hZL2 : Z * L ^ 2 ≤ Y := by
    rw [hYZ]
    have : L ^ 2 ≤ L ^ 3 := by nlinarith [hL1, sq_nonneg L]
    nlinarith [hZ0, this]
  have hZL1 : Z * L ≤ Y := le_trans (by nlinarith [hZ0, hLL2]) hZL2

  have hsqNQL : Real.sqrt ((N : ℝ) * Q * (1 + Real.log (2 * (Q : ℝ)))) ≤ Z * L := by
    have harg : (N : ℝ) * Q * (1 + Real.log (2 * (Q : ℝ))) ≤ (Z * L) ^ 2 := by
      have hNQ : (N : ℝ) * Q ≤ Z ^ 2 := by
        rw [hZdef, div_pow, le_div_iff₀ (by positivity), Real.sq_sqrt (by linarith)]
        nlinarith [mul_le_mul_of_nonneg_left hPQR (show (0:ℝ) ≤ (N:ℝ) by positivity)]
      have h1L : (1 : ℝ) + Real.log (2 * (Q : ℝ)) ≤ L ^ 2 := by
        have h1 : (1 : ℝ) + Real.log (2 * (Q : ℝ)) ≤ L := by rw [hLdef]; linarith [hlog2QN]
        linarith [h1, hLL2]
      have hpos1 : (0:ℝ) ≤ 1 + Real.log (2 * (Q:ℝ)) := by linarith [hlog2Q_nonneg]
      calc (N : ℝ) * Q * (1 + Real.log (2 * (Q : ℝ)))
          ≤ Z ^ 2 * L ^ 2 := mul_le_mul hNQ h1L hpos1 (by positivity)
        _ = (Z * L) ^ 2 := by ring
    calc Real.sqrt ((N : ℝ) * Q * (1 + Real.log (2 * (Q : ℝ))))
        ≤ Real.sqrt ((Z * L) ^ 2) := Real.sqrt_le_sqrt harg
      _ = Z * L := Real.sqrt_sq (by positivity)

  have hsqP1 : (N : ℝ) / Real.sqrt (↑P + 1) ≤ Z := by
    rw [hZdef]
    exact div_le_div_of_nonneg_left (by positivity) hsPpos (Real.sqrt_le_sqrt (by linarith))

  have hsq1L : Real.sqrt (1 + Real.log (2 * (Q : ℝ))) ≤ L := by
    rw [show L = Real.sqrt (L ^ 2) from (Real.sqrt_sq (by linarith)).symm]
    apply Real.sqrt_le_sqrt
    have h1 : (1 : ℝ) + Real.log (2 * (Q : ℝ)) ≤ L := by rw [hLdef]; linarith [hlog2QN]
    linarith [h1, hLL2]

  have hlogN10 : (0 : ℝ) ≤ Real.log (↑N + 1) := by
    have hn1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    exact Real.log_nonneg (by linarith)
  have hlogPP0 : (0 : ℝ) ≤ Real.log (↑P * ↑P) := Real.log_nonneg (by nlinarith [hPR])
  have hZL3 : (0 : ℝ) ≤ Z * L ^ 3 := by rw [← hYZ]; exact hYpos
  have hk0 : (0 : ℝ) ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) := by positivity
  have hs10 : Real.sqrt 10 ≤ 4 := by
    rw [show (4 : ℝ) = Real.sqrt 16 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hs32 : Real.sqrt 32 ≤ 6 := by
    rw [show (6 : ℝ) = Real.sqrt 36 by rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hB1 := csup_g1 (Real.log (↑N + 1)) (2 * ↑N / ↑P) (Real.log ↑P) (Real.log (2 * ↑Q)) ↑P ↑Q Z L
    hlogN1 hlogN10 h2NP hlog1P (by linarith [hlogP0]) (by linarith [hPZ, hQZ]) hlog2Q_L h2Q0
    (le_trans hPZ hZL) hZ0 hL1
  have hB2 := csup_g2 (2 * ↑N / ↑P) (Real.log (↑P * ↑P)) (Real.log (2 * ↑Q)) ↑P ↑Q Z L
    hlogPP2 hlogPP0 h2NP hlogPP (by linarith [hlogPP0]) (by nlinarith [hP2Z, hQZ]) hlog2Q_L h2Q0
    hZ0 hL1
  have hB3 : (↑P : ℝ) * Real.log ↑P ≤ 4 * (Z * L ^ 3) := by
    have h1 : (↑P : ℝ) * Real.log ↑P ≤ Z * L := mul_le_mul hPZ hlogP_L hlogP0 hZ0
    nlinarith [h1, hZ0, hL1,
      mul_nonneg (mul_nonneg hZ0 (show (0:ℝ) ≤ L by linarith)) (show (0:ℝ) ≤ 4 * L ^ 2 - 1 by nlinarith [hL1])]
  have hT1 : 4 * Real.sqrt 10 * ↑N / Real.sqrt (↑P + 1) ≤ 16 * Z := by
    rw [show 4 * Real.sqrt 10 * ↑N / Real.sqrt (↑P + 1)
        = (4 * Real.sqrt 10) * ((N : ℝ) / Real.sqrt (↑P + 1)) by ring]
    calc (4 * Real.sqrt 10) * ((N : ℝ) / Real.sqrt (↑P + 1))
        ≤ (4 * Real.sqrt 10) * Z := mul_le_mul_of_nonneg_left hsqP1 (by positivity)
      _ ≤ 16 * Z := by nlinarith [hs10, hZ0]
  have hT2 : Real.sqrt 32 * ↑N * ((Nat.log 2 N + 1 : ℕ) : ℝ) / Real.sqrt ↑P ≤ 12 * (Z * L) := by
    rw [show Real.sqrt 32 * ↑N * ((Nat.log 2 N + 1 : ℕ) : ℝ) / Real.sqrt ↑P
        = (Real.sqrt 32 * ((Nat.log 2 N + 1 : ℕ) : ℝ)) * Z by rw [hZdef]; ring]
    calc (Real.sqrt 32 * ((Nat.log 2 N + 1 : ℕ) : ℝ)) * Z ≤ (6 * (2 * L)) * Z := by
          apply mul_le_mul_of_nonneg_right _ hZ0
          calc Real.sqrt 32 * ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 6 * ((Nat.log 2 N + 1 : ℕ) : ℝ) := by
                nlinarith [hs32, hk0]
            _ ≤ 6 * (2 * L) := by nlinarith [hk_L]
      _ = 12 * (Z * L) := by ring
  have hT3 : 64 * ↑N * Real.sqrt (1 + Real.log (2 * ↑Q)) / Real.sqrt ↑P ≤ 64 * (Z * L) := by
    rw [show 64 * ↑N * Real.sqrt (1 + Real.log (2 * ↑Q)) / Real.sqrt ↑P
        = (64 * Real.sqrt (1 + Real.log (2 * ↑Q))) * Z by rw [hZdef]; ring]
    calc (64 * Real.sqrt (1 + Real.log (2 * ↑Q))) * Z ≤ (64 * L) * Z := by
          apply mul_le_mul_of_nonneg_right _ hZ0; nlinarith [hsq1L]
      _ = 64 * (Z * L) := by ring
  have hT4 : 6 * ((Nat.log 2 N + 1 : ℕ) : ℝ) * Real.sqrt (↑N * ↑Q * (1 + Real.log (2 * ↑Q)))
      ≤ 12 * (Z * L ^ 2) := by
    calc 6 * ((Nat.log 2 N + 1 : ℕ) : ℝ) * Real.sqrt (↑N * ↑Q * (1 + Real.log (2 * ↑Q)))
        ≤ 6 * (2 * L) * (Z * L) :=
          mul_le_mul (by nlinarith [hk_L]) hsqNQL (Real.sqrt_nonneg _) (by positivity)
      _ = 12 * (Z * L ^ 2) := by ring
  have hB4 := csup_g4 (Real.log ↑N) (4 * Real.sqrt 10 * ↑N / Real.sqrt (↑P + 1))
    (Real.sqrt 32 * ↑N * ((Nat.log 2 N + 1 : ℕ) : ℝ) / Real.sqrt ↑P)
    (64 * ↑N * Real.sqrt (1 + Real.log (2 * ↑Q)) / Real.sqrt ↑P)
    (6 * ((Nat.log 2 N + 1 : ℕ) : ℝ) * Real.sqrt (↑N * ↑Q * (1 + Real.log (2 * ↑Q)))) Z L
    hlogN_L hlogN0 hT1 hT2 hT3 hT4 hZ0 hL1
  unfold minorCsup
  rw [show (300 : ℝ) * ↑N * L ^ 3 / Real.sqrt ↑P = 300 * (Z * L ^ 3) by rw [hZdef]; ring]
  refine (add_le_add (add_le_add (add_le_add hB1 hB2) hB3) hB4).trans ?_
  linarith [hZL3]
end MinorArc
namespace MinorArc
open Finset
section VonMangoldtParseval
open ArithmeticFunction
open scoped ArithmeticFunction
end VonMangoldtParseval
section ArcDecomposition
set_option maxHeartbeats 1000000 in
lemma arc_decomposition (α : ℝ) (Q : ℕ) (hQ : 0 < Q) :
    ∃ (a : ℤ) (q : ℕ), 0 < q ∧ q ≤ Q ∧ Int.gcd a q = 1 ∧
      |α - a / q| ≤ 1 / (q * (Q + 1)) ∧ |α - a / q| ≤ 1 / (q : ℝ) ^ 2 := by
  obtain ⟨r, hr, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le α hQ
  have hqpos : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hbound : |α - (r.num : ℝ) / (r.den : ℝ)| ≤ 1 / (r.den * (Q + 1)) := by
    calc |α - (r.num : ℝ) / (r.den : ℝ)| = |α - (r : ℝ)| := by rw [Rat.cast_def]
      _ ≤ 1 / ((Q + 1) * r.den) := hr
      _ = 1 / (r.den * (Q + 1)) := by ring
  refine ⟨r.num, r.den, r.pos, hden, by simpa [Int.gcd] using r.reduced, hbound, ?_⟩
  refine le_trans hbound ?_
  apply one_div_le_one_div_of_le (by positivity)
  have hle : (r.den : ℝ) ≤ Q := by exact_mod_cast hden
  nlinarith [hqpos]
set_option maxHeartbeats 1000000 in
lemma arc_dichotomy (α : ℝ) (P Q : ℕ) (hP : 0 < P) (hPQ : P ≤ Q) :
    (∃ (a : ℤ) (q : ℕ), 0 < q ∧ q ≤ P ∧ Int.gcd a q = 1 ∧
        |α - a / q| ≤ 1 / (q * (Q + 1)))
    ∨ (∃ (a : ℤ) (q : ℕ), P < q ∧ q ≤ Q ∧ Int.gcd a q = 1 ∧
        |α - a / q| ≤ 1 / (q : ℝ) ^ 2) := by
  obtain ⟨a, q, hq0, hqQ, hgcd, hnear, hsq⟩ :=
    arc_decomposition α Q (lt_of_lt_of_le hP hPQ)
  by_cases hqP : q ≤ P
  · exact Or.inl ⟨a, q, hq0, hqP, hgcd, hnear⟩
  · exact Or.inr ⟨a, q, lt_of_not_ge hqP, hqQ, hgcd, hsq⟩
set_option maxHeartbeats 1000000 in
lemma minorSet_property (P Q : ℕ) (hP : 0 < P) (hPQ : P ≤ Q) (α : ℝ)
    (hα : α ∈ Set.Ioc (0:ℝ) 1 \ MajorArcs P Q) :
    ∃ (a : ℤ) (q : ℕ), P < q ∧ q ≤ Q ∧ Int.gcd a q = 1 ∧
      |α - a / q| ≤ 1 / (q : ℝ) ^ 2 := by
  obtain ⟨_, hnot⟩ := hα
  rcases arc_dichotomy α P Q hP hPQ with ⟨a, q, hq0, hqP, _, hnear⟩ | h
  · exfalso
    apply hnot
    refine Set.mem_biUnion ⟨hq0, hqP⟩ ?_
    refine Set.mem_iUnion.mpr ⟨a, ?_⟩
    rw [Metric.mem_closedBall, Real.dist_eq]
    exact hnear
  · exact h
set_option maxHeartbeats 1000000 in
lemma minor_anchor_nat (α : ℝ) (a : ℤ) (q : ℕ) (hq2 : 2 ≤ q) (hpos : 0 < α)
    (hgcd : Int.gcd a q = 1) (hsq : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    Nat.Coprime a.toNat q ∧ |α - (a.toNat : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
  have hqR : (0 : ℝ) < (q : ℝ) := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    linarith
  have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqR
  have hane : a ≠ 0 := by
    rintro rfl
    simp at hgcd
    omega
  have ha1 : 1 ≤ a := by
    rcases lt_or_ge a 1 with h | h
    · exfalso
      have hcast : (a : ℝ) ≤ -1 := by exact_mod_cast (by omega : a ≤ -1)
      have hq2R : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
      have habs := abs_le.mp hsq
      have hm := mul_le_mul_of_nonneg_right habs.2 (sq_nonneg (q : ℝ))
      rw [one_div_mul_cancel (show (q : ℝ) ^ 2 ≠ 0 by positivity)] at hm
      have hlhs : (α - (a : ℝ) / q) * (q : ℝ) ^ 2 = α * (q : ℝ) ^ 2 - (a : ℝ) * q := by
        field_simp
      rw [hlhs] at hm
      nlinarith [hm, mul_le_mul_of_nonneg_right hcast (le_of_lt hqR),
        mul_pos hpos (by positivity : (0 : ℝ) < (q : ℝ) ^ 2), hq2R]
    · exact h
  have hcop : Nat.Coprime a.toNat q := by
    have h1 : a.toNat = a.natAbs := by omega
    have h2 : Int.gcd a (q : ℤ) = a.natAbs.gcd q := by simp [Int.gcd]
    unfold Nat.Coprime
    rw [h1]
    omega
  refine ⟨hcop, ?_⟩
  have hcast2 : (a.toNat : ℝ) = (a : ℝ) := by
    have : ((a.toNat : ℤ) : ℝ) = (a : ℝ) := by rw [Int.toNat_of_nonneg (by omega)]
    exact_mod_cast this
  rw [hcast2]
  exact hsq
open ArithmeticFunction
open scoped ArithmeticFunction
set_option maxHeartbeats 1000000 in
noncomputable def tightSupRHS (q U V N : ℕ) : ℝ :=
  2 * Real.log (N + 1) *
      (((2 * (N : ℝ) / q) * (1 + Real.log U)
        + ((U / (q / 2) + 1 : ℕ) : ℝ)
          * (2 * (2 * (q : ℝ)) + 4 * q * (1 + Real.log (2 * q)))) + U)
    + Real.log (U * V) *
      ((2 * (N : ℝ) / q) * (1 + Real.log (U * V))
        + ((U * V / (q / 2) + 1 : ℕ) : ℝ)
          * (2 * (2 * (q : ℝ)) + 4 * q * (1 + Real.log (2 * q))))
    + (V : ℝ) * Real.log V
    + Real.log N * (4 * Real.sqrt 10 * N / Real.sqrt (V + 1)
        + Real.sqrt 32 * N
            * ((Nat.log 2 (N / (V + 1)) - Nat.log 2 (U + 1) + 1 : ℕ) : ℝ) / Real.sqrt q
        + 64 * N * Real.sqrt (1 + Real.log (2 * q)) / Real.sqrt U
        + 6 * ((Nat.log 2 (N / (V + 1)) - Nat.log 2 (U + 1) + 1 : ℕ) : ℝ)
            * Real.sqrt (N * q * (1 + Real.log (2 * q))))
set_option maxHeartbeats 1000000 in
lemma minor_sup_uniform (N P Q U V : ℕ) (hP : 0 < P) (hPQ : P ≤ Q)
    (hU : U ≤ N) (hUV : U * V ≤ N) (hUV1 : 1 ≤ U * V) (Csup : ℝ)
    (henv : ∀ q, P < q → q ≤ Q → tightSupRHS q U V N ≤ Csup) :
    ∀ α ∈ Set.Ioc (0 : ℝ) 1 \ MajorArcs P Q,
      ‖∑ n ∈ Finset.Ioc 0 N, ((Λ n : ℝ) : ℂ) * e ((n : ℝ) * α)‖ ≤ Csup := by
  intro α hα
  obtain ⟨a, q, hPq, hqQ, hgcd, hsq⟩ := minorSet_property P Q hP hPQ α hα
  have hq2 : 2 ≤ q := by omega
  have hpos : (0 : ℝ) < α := hα.1.1
  obtain ⟨hcop, hanchor⟩ := minor_anchor_nat α a q hq2 hpos hgcd hsq
  have hb := vinogradov_sup_tight2 a.toNat q hq2 hcop α hanchor U V N hU hUV hUV1
  exact le_trans hb (henv q hPq hqQ)
set_option maxHeartbeats 1000000 in
lemma env_natdiv_bound (U q Q : ℕ) (hq2 : 2 ≤ q) (hqQ : q ≤ Q) :
    ((U / (q / 2) + 1 : ℕ) : ℝ) * (2 * (2 * (q : ℝ)) + 4 * q * (1 + Real.log (2 * q)))
      ≤ (16 * U + 4 * Q) * (2 + Real.log (2 * Q)) := by
  have hqRle : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hqR : (0 : ℝ) < (q : ℝ) := by linarith
  have hQ2 : 2 ≤ Q := le_trans hq2 hqQ
  have hQRle : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ2
  have hqQR : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ
  have hlogq0 : (0 : ℝ) ≤ Real.log (2 * q) := Real.log_nonneg (by linarith)
  have hlogmono : Real.log (2 * (q : ℝ)) ≤ Real.log (2 * (Q : ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hnd : ((U / (q / 2) : ℕ) : ℝ) ≤ 4 * (U : ℝ) / q := by
    have h2 : q ≤ 4 * (q / 2) := by omega
    have h1 : (U / (q / 2)) * (q / 2) ≤ U := Nat.div_mul_le_self _ _
    have hnat : q * (U / (q / 2)) ≤ 4 * U := by
      calc q * (U / (q / 2)) ≤ 4 * (q / 2) * (U / (q / 2)) := Nat.mul_le_mul_right _ h2
        _ = 4 * ((U / (q / 2)) * (q / 2)) := by ring
        _ ≤ 4 * U := Nat.mul_le_mul_left _ h1
    rw [le_div_iff₀ hqR]
    calc ((U / (q / 2) : ℕ) : ℝ) * q = ((q * (U / (q / 2)) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ ((4 * U : ℕ) : ℝ) := by exact_mod_cast hnat
      _ = 4 * U := by push_cast; ring
  have hfac : (2 * (2 * (q : ℝ)) + 4 * q * (1 + Real.log (2 * q)))
      = 4 * q * (2 + Real.log (2 * q)) := by ring
  rw [hfac]
  have hcast : ((U / (q / 2) + 1 : ℕ) : ℝ) = ((U / (q / 2) : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  have hLog2q : (0 : ℝ) ≤ 2 + Real.log (2 * q) := by linarith
  calc (((U / (q / 2) : ℕ) : ℝ) + 1) * (4 * q * (2 + Real.log (2 * q)))
      ≤ (4 * U / q + 1) * (4 * q * (2 + Real.log (2 * q))) := by
        apply mul_le_mul_of_nonneg_right (by linarith [hnd]) (by positivity)
    _ = (16 * U + 4 * q) * (2 + Real.log (2 * q)) := by field_simp; ring
    _ ≤ (16 * U + 4 * Q) * (2 + Real.log (2 * Q)) := by
        apply mul_le_mul (by linarith) (by linarith) hLog2q (by positivity)
set_option maxHeartbeats 1000000 in
lemma tightSupRHS_le (N U V P Q q : ℕ)
    (hN1 : 1 ≤ N) (hP1 : 1 ≤ P) (hU1 : 1 ≤ U) (hV1 : 1 ≤ V)
    (hPq : P < q) (hqQ : q ≤ Q) :
    tightSupRHS q U V N ≤
      2 * Real.log (N + 1) * ((2 * (N : ℝ) / P) * (1 + Real.log U)
          + (16 * U + 4 * Q) * (2 + Real.log (2 * Q)) + U)
      + Real.log (U * V) * ((2 * (N : ℝ) / P) * (1 + Real.log (U * V))
          + (16 * (U * V) + 4 * Q) * (2 + Real.log (2 * Q)))
      + (V : ℝ) * Real.log V
      + Real.log N * (4 * Real.sqrt 10 * N / Real.sqrt (V + 1)
          + Real.sqrt 32 * N * ((Nat.log 2 N + 1 : ℕ) : ℝ) / Real.sqrt P
          + 64 * N * Real.sqrt (1 + Real.log (2 * Q)) / Real.sqrt U
          + 6 * ((Nat.log 2 N + 1 : ℕ) : ℝ) * Real.sqrt (N * Q * (1 + Real.log (2 * Q)))) := by
  have hq2 : 2 ≤ q := by omega
  have hqRle : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hPR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP1
  have hqR : (0 : ℝ) < (q : ℝ) := by linarith
  have hQ2 : 2 ≤ Q := le_trans hq2 hqQ
  have hQRle : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ2
  have hPqR : (P : ℝ) ≤ (q : ℝ) := by exact_mod_cast le_of_lt hPq
  have hqQR : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ
  have hUV1 : 1 ≤ U * V := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hlogU0 : (0 : ℝ) ≤ Real.log U := Real.log_nonneg (by exact_mod_cast hU1)
  have hlogUV0 : (0 : ℝ) ≤ Real.log (U * V) := Real.log_nonneg (by exact_mod_cast hUV1)
  have hlogN0 : (0 : ℝ) ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
  have hlogN10 : (0 : ℝ) ≤ Real.log (↑N + 1) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    linarith)
  have hlogmono : Real.log (2 * (q : ℝ)) ≤ Real.log (2 * (Q : ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog2q0 : (0 : ℝ) ≤ Real.log (2 * (q : ℝ)) := Real.log_nonneg (by linarith)
  have hk : ((Nat.log 2 (N / (V + 1)) - Nat.log 2 (U + 1) + 1 : ℕ) : ℝ)
      ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) := by
    have h := Nat.log_mono_right (b := 2) (Nat.div_le_self N (V + 1))
    exact_mod_cast (by omega :
      Nat.log 2 (N / (V + 1)) - Nat.log 2 (U + 1) + 1 ≤ Nat.log 2 N + 1)
  have h2NqP : (2 * (N : ℝ) / q) ≤ (2 * (N : ℝ) / P) := by
    gcongr
  unfold tightSupRHS
  have hB1 : 2 * Real.log (↑N + 1) *
        (((2 * (N : ℝ) / q) * (1 + Real.log U)
          + ((U / (q / 2) + 1 : ℕ) : ℝ) * (2 * (2 * (q : ℝ)) + 4 * q * (1 + Real.log (2 * q))))
          + U)
      ≤ 2 * Real.log (↑N + 1) * ((2 * (N : ℝ) / P) * (1 + Real.log U)
          + (16 * U + 4 * Q) * (2 + Real.log (2 * Q)) + U) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith [hlogN10])
    refine add_le_add (add_le_add ?_ (env_natdiv_bound U q Q hq2 hqQ)) (le_refl _)
    exact mul_le_mul_of_nonneg_right h2NqP (by linarith [hlogU0])
  have hB2 : Real.log (↑U * ↑V) *
        ((2 * (N : ℝ) / q) * (1 + Real.log (U * V))
          + ((U * V / (q / 2) + 1 : ℕ) : ℝ) * (2 * (2 * (q : ℝ)) + 4 * q * (1 + Real.log (2 * q))))
      ≤ Real.log (↑U * ↑V) * ((2 * (N : ℝ) / P) * (1 + Real.log (U * V))
          + (16 * (U * V) + 4 * Q) * (2 + Real.log (2 * Q))) := by
    apply mul_le_mul_of_nonneg_left _ hlogUV0
    have henv2 := env_natdiv_bound (U * V) q Q hq2 hqQ
    rw [Nat.cast_mul] at henv2
    refine add_le_add ?_ henv2
    exact mul_le_mul_of_nonneg_right h2NqP (by linarith [hlogUV0])
  have hB4 : Real.log N * (4 * Real.sqrt 10 * N / Real.sqrt (V + 1)
        + Real.sqrt 32 * N * ((Nat.log 2 (N / (V + 1)) - Nat.log 2 (U + 1) + 1 : ℕ) : ℝ)
            / Real.sqrt q
        + 64 * N * Real.sqrt (1 + Real.log (2 * q)) / Real.sqrt U
        + 6 * ((Nat.log 2 (N / (V + 1)) - Nat.log 2 (U + 1) + 1 : ℕ) : ℝ)
            * Real.sqrt (N * q * (1 + Real.log (2 * q))))
      ≤ Real.log N * (4 * Real.sqrt 10 * N / Real.sqrt (V + 1)
          + Real.sqrt 32 * N * ((Nat.log 2 N + 1 : ℕ) : ℝ) / Real.sqrt P
          + 64 * N * Real.sqrt (1 + Real.log (2 * Q)) / Real.sqrt U
          + 6 * ((Nat.log 2 N + 1 : ℕ) : ℝ) * Real.sqrt (N * Q * (1 + Real.log (2 * Q)))) := by
    apply mul_le_mul_of_nonneg_left _ hlogN0
    gcongr <;>
      first
      | exact hk
      | exact hPqR
      | exact hqQR
      | exact hqRle
      | exact Real.sqrt_nonneg _
      | exact Real.sqrt_pos.mpr hPR
      | positivity
      | linarith [hlogmono]
      | linarith [hlog2q0]
  linarith [hB1, hB2, hB4]
end ArcDecomposition
end MinorArc
open MinorArc
open scoped ArithmeticFunction
section CrossFileInputs
end CrossFileInputs
section CrossFileInputsD
end CrossFileInputsD
section CrossFileInputsE
end CrossFileInputsE
section CrossFileInputsMinor
end CrossFileInputsMinor
open scoped ArithmeticFunction
open Finset
section CrossFileInputs
end CrossFileInputs
namespace MajorArcMainTerm
end MajorArcMainTerm
open MajorArcMainTerm
open Finset
section B1
open MeasureTheory
end B1
section B2
open MeasureTheory
end B2
section B3
end B3
section B4
open MeasureTheory
end B4
open MeasureTheory
section Inputs
end Inputs
open Finset
section Inputs
end Inputs
section TruncationMinkowski
end TruncationMinkowski
section EpsSmall
open Filter Topology
end EpsSmall
section TruncFinal
open Filter Topology
end TruncFinal
section SingSeriesBridge
end SingSeriesBridge
section HabB
open MeasureTheory Finset
end HabB
open Finset
namespace GoldbachReduction
variable (Bad : ℕ → Prop) [DecidablePred Bad]
open ArithmeticFunction
open scoped ArithmeticFunction
section PhaseF
open scoped ArithmeticFunction
open ArithmeticFunction
end PhaseF
end GoldbachReduction
namespace GoldbachReduction
end GoldbachReduction
end GoldbachChain
end CrossFileInputs
end

section
open Finset MeasureTheory
open scoped BigOperators
namespace Erdos689
theorem ternary_minor_arc_vonMangoldt_sup
    (N P Q : ℕ)
    (hP : 2 ≤ P)
    (hPN : P ^ 3 ≤ N)
    (hPQcut : P ≤ Q)
    (hPQ : P * Q ≤ N)
    (α : ℝ)
    (hα : α ∈ Set.Ioc (0 : ℝ) 1 \ GoldbachChain.MajorArcs P Q) :
    ‖∑ n ∈ Finset.Ioc 0 N,
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          GoldbachChain.e ((n : ℝ) * α)‖ ≤
      300 * (N : ℝ) * (Real.log N + 2) ^ 3 / Real.sqrt P := by
  have hPone : 1 ≤ P := by omega
  have hNone : 1 ≤ N := by
    have : 1 ≤ P ^ 3 := one_le_pow₀ hPone
    omega
  have hPbound : P ≤ N := by
    calc
      P ≤ P ^ 3 := Nat.le_self_pow (by omega) P
      _ ≤ N := hPN
  have hPPbound : P * P ≤ N := by
    calc
      P * P = P ^ 2 := by ring
      _ ≤ P ^ 3 := Nat.pow_le_pow_right hPone (by omega)
      _ ≤ N := hPN
  have hPPone : 1 ≤ P * P := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hsup := GoldbachChain.MinorArc.minor_sup_uniform
    N P Q P P (by omega) hPQcut hPbound hPPbound
    hPPone
    (GoldbachChain.minorCsup N P P P Q)
    (fun q hPq hqQ =>
      GoldbachChain.MinorArc.tightSupRHS_le
        N P P P Q q hNone hPone hPone hPone hPq hqQ)
    α hα
  exact hsup.trans
    (GoldbachChain.MinorArc.minorCsup_bound N P Q hP hPN hPQ)
end Erdos689
end

/-- Step H3 of reductions/erdos-689.R1.H3.R1.lean: the minor-arc sup bound
(Palomar 54f2725, TernaryFourier433.lean:696; `GoldbachChain.e`, `GoldbachChain.MajorArcs` unfold to the step's text). -/
theorem OMA.solution : OMA.R_erdos_689_R1_H3_R1.H3 :=
  fun N P Q hP hPN hPQcut hPQ α hα => Erdos689.ternary_minor_arc_vonMangoldt_sup N P Q hP hPN hPQcut hPQ α hα
