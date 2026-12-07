import OMAStatements.S_mo_166080
import Mathlib

open OMA.S_mo_166080 Filter Topology
open scoped ENNReal

namespace OMA.mo166080

theorem S_add (n : ℕ) (f g : X → ℝ) (x : X) : S n (f + g) x = S n f x + S n g x := by
  simp [S, Finset.sum_add_distrib]

theorem S_sub (n : ℕ) (f g : X → ℝ) (x : X) : S n (f - g) x = S n f x - S n g x := by
  simp [S, Finset.sum_sub_distrib]

theorem S_smul (n : ℕ) (c : ℝ) (f : X → ℝ) (x : X) : S n (c • f) x = c * S n f x := by
  simp [S, Finset.mul_sum]

theorem le_var {f : X → ℝ} {n : ℕ} {x y : X} (h : close n x y) :
    ‖S n f x - S n f y‖ₑ ≤ var f :=
  le_iSup_of_le n (le_iSup_of_le x (le_iSup_of_le y (le_iSup_of_le h le_rfl)))

theorem var_le {f : X → ℝ} {c : ℝ≥0∞}
    (h : ∀ n x y, close n x y → ‖S n f x - S n f y‖ₑ ≤ c) : var f ≤ c :=
  iSup_le fun n => iSup_le fun x => iSup_le fun y => iSup_le fun hc => h n x y hc

theorem le_supE (f : X → ℝ) (x : X) : ‖f x‖ₑ ≤ supE f := le_iSup (fun x => ‖f x‖ₑ) x

theorem supE_le {f : X → ℝ} {c : ℝ≥0∞} (h : ∀ x, ‖f x‖ₑ ≤ c) : supE f ≤ c := iSup_le h

theorem var_add (f g : X → ℝ) : var (f + g) ≤ var f + var g := by
  refine var_le fun n x y hc => ?_
  rw [S_add, S_add]
  calc ‖S n f x + S n g x - (S n f y + S n g y)‖ₑ
      = ‖(S n f x - S n f y) + (S n g x - S n g y)‖ₑ := by ring_nf
    _ ≤ ‖S n f x - S n f y‖ₑ + ‖S n g x - S n g y‖ₑ := enorm_add_le _ _
    _ ≤ var f + var g := add_le_add (le_var hc) (le_var hc)

theorem supE_add (f g : X → ℝ) : supE (f + g) ≤ supE f + supE g :=
  supE_le fun x => (enorm_add_le _ _).trans (add_le_add (le_supE f x) (le_supE g x))

theorem var_smul (c : ℝ) (f : X → ℝ) : var (c • f) = ‖c‖ₑ * var f := by
  unfold var
  simp only [S_smul, ← mul_sub, enorm_mul, ENNReal.mul_iSup]

theorem supE_smul (c : ℝ) (f : X → ℝ) : supE (c • f) = ‖c‖ₑ * supE f := by
  unfold supE
  simp only [Pi.smul_apply, smul_eq_mul, enorm_mul, ENNReal.mul_iSup]

theorem var_neg (f : X → ℝ) : var (-f) = var f := by
  have : -f = (-1 : ℝ) • f := by ext; simp
  rw [this, var_smul]; simp

theorem supE_lt_top {f : X → ℝ} (hf : Continuous f) : supE f < ⊤ := by
  obtain ⟨C, hC⟩ := (isCompact_univ.image hf).isBounded.exists_norm_le
  refine lt_of_le_of_lt (supE_le (c := ENNReal.ofReal C) fun x => ?_) ENNReal.ofReal_lt_top
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hC _ ⟨x, trivial, rfl⟩)

end OMA.mo166080

open OMA.mo166080 in
theorem OMA.solution : type_of% @OMA.S_mo_166080.main := by
  refine ⟨⟨⟨continuous_const, ?_⟩, fun f hf g hg => ⟨hf.1.add hg.1, ?_⟩, fun c f hf => ⟨?_, ?_⟩⟩,
    ⟨fun f hf => ?_, fun f g => ?_, fun c f => ?_, fun f hf => ?_⟩, ?_⟩
  · have : var (0 : X → ℝ) ≤ 0 := var_le fun n x y _ => by simp [S]
    exact lt_of_le_of_lt this ENNReal.zero_lt_top
  · exact lt_of_le_of_lt (var_add f g) (ENNReal.add_lt_top.mpr ⟨hf.2, hg.2⟩)
  · exact continuous_const.smul hf.1
  · rw [var_smul]; exact ENNReal.mul_lt_top enorm_lt_top hf.2
  · exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) (supE_lt_top hf.1), hf.2⟩
  · unfold bowNorm
    calc 2 * supE (f + g) + var (f + g) ≤ 2 * (supE f + supE g) + (var f + var g) :=
          add_le_add (by gcongr; exact supE_add f g) (var_add f g)
      _ = 2 * supE f + var f + (2 * supE g + var g) := by ring
  · unfold bowNorm
    rw [supE_smul, var_smul]; ring
  · unfold bowNorm at hf
    have h1 : 2 * supE f = 0 := by
      have := add_eq_zero.mp hf
      exact this.1
    have h2 : supE f = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · simp at h
      · exact h
    funext x
    have := le_supE f x
    rw [h2, nonpos_iff_eq_zero, enorm_eq_zero] at this
    exact this
  · -- completeness
    intro u hu hcau
    -- auxiliary bounds from the Cauchy hypothesis
    have hsupv : ∀ ε : ℝ, 0 < ε → ∃ K, ∀ k ≥ K, ∀ m ≥ K,
        supE (u k - u m) ≤ ENNReal.ofReal ε ∧ var (u k - u m) ≤ ENNReal.ofReal ε := by
      intro ε hε
      obtain ⟨K, hK⟩ := hcau ε hε
      refine ⟨K, fun k hk m hm => ?_⟩
      have h := (hK k hk m hm).le
      unfold bowNorm at h
      constructor
      · calc supE (u k - u m) ≤ 2 * supE (u k - u m) := by
              calc supE (u k - u m) = 1 * supE (u k - u m) := (one_mul _).symm
                _ ≤ 2 * supE (u k - u m) := by gcongr; norm_num
          _ ≤ 2 * supE (u k - u m) + var (u k - u m) := le_self_add
          _ ≤ _ := h
      · exact le_trans le_add_self h
    have hpt : ∀ ε : ℝ, 0 < ε → ∃ K, ∀ k ≥ K, ∀ m ≥ K, ∀ x, |u k x - u m x| ≤ ε := by
      intro ε hε
      obtain ⟨K, hK⟩ := hsupv ε hε
      refine ⟨K, fun k hk m hm x => ?_⟩
      have := (le_supE (u k - u m) x).trans (hK k hk m hm).1
      rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hε.le] at this
      simpa using this
    have hcs : ∀ x, CauchySeq (fun k => u k x) := by
      intro x
      rw [Metric.cauchySeq_iff']
      intro ε hε
      obtain ⟨K, hK⟩ := hpt (ε / 2) (by linarith)
      exact ⟨K, fun k hk => by
        rw [Real.dist_eq]; linarith [hK k hk K le_rfl x]⟩
    choose f hf using fun x => cauchySeq_tendsto_of_complete (hcs x)
    have hunif : ∀ ε : ℝ, 0 < ε → ∃ K, ∀ k ≥ K, ∀ x, |u k x - f x| ≤ ε := by
      intro ε hε
      obtain ⟨K, hK⟩ := hpt ε hε
      refine ⟨K, fun k hk x => ?_⟩
      have ht : Tendsto (fun m => |u k x - u m x|) atTop (𝓝 |u k x - f x|) :=
        ((tendsto_const_nhds).sub (hf x)).abs
      exact le_of_tendsto ht (eventually_atTop.mpr ⟨K, fun m hm => hK k hk m hm x⟩)
    have hvar : ∀ ε : ℝ, 0 < ε → ∃ K, ∀ k ≥ K, var (u k - f) ≤ ENNReal.ofReal ε := by
      intro ε hε
      obtain ⟨K, hK⟩ := hsupv ε hε
      refine ⟨K, fun k hk => var_le fun n x y hc => ?_⟩
      have hlim : ∀ z, Tendsto (fun m => S n (u k - u m) z) atTop (𝓝 (S n (u k - f) z)) := by
        intro z
        simp only [S, Pi.sub_apply]
        exact tendsto_finsetSum _ (fun j _ => tendsto_const_nhds.sub (hf _))
      have ht : Tendsto (fun m => ‖S n (u k - u m) x - S n (u k - u m) y‖ₑ) atTop
          (𝓝 ‖S n (u k - f) x - S n (u k - f) y‖ₑ) :=
        (continuous_enorm.tendsto _).comp ((hlim x).sub (hlim y))
      exact le_of_tendsto ht (eventually_atTop.mpr ⟨K, fun m hm => (le_var hc).trans (hK k hk m hm).2⟩)
    have hsupf : ∀ ε : ℝ, 0 < ε → ∃ K, ∀ k ≥ K, supE (u k - f) ≤ ENNReal.ofReal ε := by
      intro ε hε
      obtain ⟨K, hK⟩ := hunif ε hε
      refine ⟨K, fun k hk => supE_le fun x => ?_⟩
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (by simpa using hK k hk x)
    have hfc : Continuous f := by
      have hTU : TendstoUniformly u f atTop := by
        rw [Metric.tendstoUniformly_iff]
        intro ε hε
        obtain ⟨K, hK⟩ := hunif (ε / 2) (by linarith)
        exact eventually_atTop.mpr ⟨K, fun k hk x => by
          rw [Real.dist_eq, abs_sub_comm]; linarith [hK k hk x]⟩
      exact hTU.continuous (Eventually.of_forall fun k => (hu k).1).frequently
    obtain ⟨K1, hK1⟩ := hvar 1 one_pos
    have hfB : f ∈ Bow := by
      refine ⟨hfc, ?_⟩
      have : f = u K1 + -(u K1 - f) := by abel
      rw [this]
      refine lt_of_le_of_lt (var_add _ _) (ENNReal.add_lt_top.mpr ⟨(hu K1).2, ?_⟩)
      rw [var_neg]
      exact lt_of_le_of_lt (hK1 K1 le_rfl) ENNReal.ofReal_lt_top
    refine ⟨f, hfB, fun ε hε => ?_⟩
    obtain ⟨K2, hK2⟩ := hvar (ε / 4) (by linarith)
    obtain ⟨K3, hK3⟩ := hsupf (ε / 4) (by linarith)
    refine ⟨max K2 K3, fun k hk => ?_⟩
    unfold bowNorm
    calc 2 * supE (u k - f) + var (u k - f)
        ≤ 2 * ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) :=
          add_le_add (by gcongr; exact hK3 k (le_of_max_le_right hk)) (hK2 k (le_of_max_le_left hk))
      _ = ENNReal.ofReal (3 * ε / 4) := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf
      _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith)
