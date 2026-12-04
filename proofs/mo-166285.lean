import OMAStatements.S_mo_166285
import Mathlib

namespace OMA.S_mo_166285.Pf

open Filter OMA.S_mo_166285
open scoped Topology

theorem radius_spec (a : ℕ → ℝ) (n : ℕ) :
    ∀ k > n, |a k| * (2 * (radius a n : ℝ)) ^ k ≤ 1 := by
  classical
  have h0 : (0 : ℕ) ∈ (Finset.range (n + 1)).filter fun (r : ℕ) =>
      ∀ k > n, |a k| * (2 * (r : ℝ)) ^ k ≤ 1 := by
    rw [Finset.mem_filter]
    refine ⟨by simp, fun k hk => ?_⟩
    have : k ≠ 0 := by omega
    simp [zero_pow this]
  obtain ⟨r, hr, hreq⟩ := Finset.exists_mem_eq_sup _ ⟨0, h0⟩ id
  have : radius a n = r := by
    unfold radius
    convert hreq
    rfl
  rw [this]
  exact (Finset.mem_filter.1 hr).2

theorem le_radius (a : ℕ → ℝ) (n R : ℕ) (hRn : R ≤ n)
    (hR : ∀ k > n, |a k| * (2 * (R : ℝ)) ^ k ≤ 1) : R ≤ radius a n := by
  classical
  unfold radius
  exact Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hR⟩)

theorem radius_tendsto (a : ℕ → ℝ) (hs : ∀ x : ℝ, Summable fun k => a k * x ^ k) :
    Tendsto (fun n => (radius a n : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  set R : ℕ := ⌈b⌉₊
  have ht := (hs (2 * (R : ℝ))).tendsto_atTop_zero
  have hev : ∀ᶠ k in atTop, |a k * (2 * (R : ℝ)) ^ k| < 1 := by
    have := ht.eventually (Metric.ball_mem_nhds (0 : ℝ) one_pos)
    filter_upwards [this] with k hk
    simpa [Real.dist_eq] using hk
  obtain ⟨K, hK⟩ := eventually_atTop.1 hev
  refine ⟨max K R, fun n hn => ?_⟩
  have hle : R ≤ radius a n := by
    refine le_radius a n R (le_trans (le_max_right _ _) hn) fun k hk => ?_
    have := hK k (by omega)
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * (R : ℝ)) ^ k)] at this
    exact this.le
  calc b ≤ (R : ℝ) := Nat.le_ceil b
    _ ≤ (radius a n : ℝ) := by exact_mod_cast hle

theorem tail_bound (a : ℕ → ℝ) (hs : ∀ x : ℝ, Summable fun k => a k * x ^ k) (n : ℕ) :
    |(∑' k, a k * (radius a n : ℝ) ^ k) - approximation a n| ≤ (1 / 2 : ℝ) ^ n := by
  set r : ℝ := (radius a n : ℝ) with hr
  have hsum := hs r
  have hsplit := hsum.sum_add_tsum_nat_add (n + 1)
  have heq : (∑' k, a k * r ^ k) - approximation a n = ∑' i, a (i + (n + 1)) * r ^ (i + (n + 1)) := by
    rw [← hsplit]
    unfold approximation
    ring
  rw [heq]
  have hbd : ∀ i, ‖a (i + (n + 1)) * r ^ (i + (n + 1))‖ ≤ (1 / 2 : ℝ) ^ (n + 1) * (1 / 2) ^ i := by
    intro i
    have h1 := radius_spec a n (i + (n + 1)) (by omega)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r ^ (i + (n + 1)))]
    rw [mul_pow] at h1
    have h2 : (0 : ℝ) < 2 ^ (i + (n + 1)) := by positivity
    calc |a (i + (n + 1))| * r ^ (i + (n + 1))
        = (|a (i + (n + 1))| * (2 ^ (i + (n + 1)) * r ^ (i + (n + 1)))) / 2 ^ (i + (n + 1)) := by
          field_simp
      _ ≤ 1 / 2 ^ (i + (n + 1)) := by gcongr
      _ = (1 / 2 : ℝ) ^ (n + 1) * (1 / 2) ^ i := by
          rw [div_pow, one_pow, div_pow, one_pow, div_mul_div_comm, one_mul, ← pow_add,
            add_comm i]
  have hgeo : Summable fun i : ℕ => (1 / 2 : ℝ) ^ (n + 1) * (1 / 2) ^ i :=
    (summable_geometric_two).mul_left _
  calc |∑' i, a (i + (n + 1)) * r ^ (i + (n + 1))|
      = ‖∑' i, a (i + (n + 1)) * r ^ (i + (n + 1))‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' i, (1 / 2 : ℝ) ^ (n + 1) * (1 / 2) ^ i := tsum_of_norm_bounded hgeo.hasSum hbd
    _ = (1 / 2 : ℝ) ^ n := by
      rw [tsum_mul_left, tsum_geometric_two, pow_succ]
      ring

end OMA.S_mo_166285.Pf

open Filter OMA.S_mo_166285 OMA.S_mo_166285.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_166285.main := by
  intro a L hs hL
  have h1 : Tendsto (fun n => ∑' k, a k * (radius a n : ℝ) ^ k) atTop (nhds L) :=
    hL.comp (radius_tendsto a hs)
  have h2 : Tendsto (fun n => (∑' k, a k * (radius a n : ℝ) ^ k) - approximation a n)
      atTop (nhds 0) := by
    refine squeeze_zero_norm (fun n => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
    rw [Real.norm_eq_abs]
    exact tail_bound a hs n
  have := h1.sub h2
  simp only [sub_sub_cancel, sub_zero] at this
  exact this
