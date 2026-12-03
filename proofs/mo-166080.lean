import OMAStatements.S_mo_166080
import Mathlib

open OMA.S_mo_166080 Filter Topology
open scoped ENNReal

theorem W_Sadd (n : ℕ) (f g : X → ℝ) (x : X) : S n (f + g) x = S n f x + S n g x := by
  simp [S, Finset.sum_add_distrib]

theorem W_Ssmul (n : ℕ) (c : ℝ) (f : X → ℝ) (x : X) : S n (c • f) x = c * S n f x := by
  simp [S, Finset.mul_sum]

theorem W_Ssub (n : ℕ) (f g : X → ℝ) (x : X) : S n (f - g) x = S n f x - S n g x := by
  simp [S, Finset.sum_sub_distrib]

theorem W_var_term (f : X → ℝ) (n : ℕ) (x y : X) (h : close n x y) :
    ‖S n f x - S n f y‖ₑ ≤ var f :=
  le_iSup_of_le n (le_iSup_of_le x (le_iSup_of_le y (le_iSup_of_le h le_rfl)))

theorem W_var_add (f g : X → ℝ) : var (f + g) ≤ var f + var g := by
  refine iSup_le fun n => iSup_le fun x => iSup_le fun y => iSup_le fun h => ?_
  rw [W_Sadd, W_Sadd]
  calc ‖S n f x + S n g x - (S n f y + S n g y)‖ₑ
      = ‖(S n f x - S n f y) + (S n g x - S n g y)‖ₑ := by congr 1; ring
    _ ≤ ‖S n f x - S n f y‖ₑ + ‖S n g x - S n g y‖ₑ := enorm_add_le _ _
    _ ≤ var f + var g := add_le_add (W_var_term f n x y h) (W_var_term g n x y h)

theorem W_var_smul (c : ℝ) (f : X → ℝ) : var (c • f) = ‖c‖ₑ * var f := by
  simp only [var, ENNReal.mul_iSup, W_Ssmul, ← mul_sub, enorm_mul]

theorem W_supE_add (f g : X → ℝ) : supE (f + g) ≤ supE f + supE g :=
  iSup_le fun x => (enorm_add_le (f x) (g x)).trans
    (add_le_add (le_iSup (fun x => ‖f x‖ₑ) x) (le_iSup (fun x => ‖g x‖ₑ) x))

theorem W_supE_smul (c : ℝ) (f : X → ℝ) : supE (c • f) = ‖c‖ₑ * supE f := by
  simp only [supE, ENNReal.mul_iSup, Pi.smul_apply, smul_eq_mul, enorm_mul]

theorem W_supE_le_bow (g : X → ℝ) : supE g ≤ bowNorm g :=
  le_add_right (le_mul_of_one_le_left bot_le (by norm_num))

theorem W_abs_lt (g : X → ℝ) (x : X) (ε : ℝ) (h : bowNorm g < ENNReal.ofReal ε) : |g x| < ε := by
  have : ‖g x‖ₑ < ENNReal.ofReal ε :=
    lt_of_le_of_lt ((le_iSup (fun x => ‖g x‖ₑ) x).trans (W_supE_le_bow g)) h
  rw [Real.enorm_eq_ofReal_abs] at this
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)).1 this

theorem W_var_lt (g : X → ℝ) (n : ℕ) (x y : X) (hxy : close n x y) (ε : ℝ)
    (h : bowNorm g < ENNReal.ofReal ε) : |S n g x - S n g y| < ε := by
  have : ‖S n g x - S n g y‖ₑ < ENNReal.ofReal ε :=
    lt_of_le_of_lt ((W_var_term g n x y hxy).trans le_add_self) h
  rw [Real.enorm_eq_ofReal_abs] at this
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)).1 this

theorem W_supE_le (g : X → ℝ) (δ : ℝ) (h : ∀ x, |g x| ≤ δ) : supE g ≤ ENNReal.ofReal δ :=
  iSup_le fun x => by rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (h x)

theorem W_var_le (g : X → ℝ) (δ : ℝ)
    (h : ∀ n x y, close n x y → |S n g x - S n g y| ≤ δ) : var g ≤ ENNReal.ofReal δ :=
  iSup_le fun n => iSup_le fun x => iSup_le fun y => iSup_le fun hxy => by
    rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (h n x y hxy)

theorem W_supE_fin (f : X → ℝ) (hf : Continuous f) : supE f < ⊤ := by
  obtain ⟨x0, -, hx0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (hf.norm.continuousOn (s := Set.univ))
  refine lt_of_le_of_lt (W_supE_le f ‖f x0‖ fun x => ?_) ENNReal.ofReal_lt_top
  exact hx0 (Set.mem_univ x)

theorem OMA.solution : type_of% @OMA.S_mo_166080.main := by
  refine ⟨⟨⟨continuous_const, ?_⟩, fun f hf g hg => ⟨hf.1.add hg.1, ?_⟩,
    fun c f hf => ⟨hf.1.const_smul c, ?_⟩⟩, ⟨fun f hf => ?_, fun f g => ?_, fun c f => ?_,
    fun f hf => ?_⟩, ?_⟩
  · have : var (0 : X → ℝ) = 0 := by simp [var, S]
    rw [this]; exact ENNReal.zero_lt_top
  · exact lt_of_le_of_lt (W_var_add f g) (ENNReal.add_lt_top.2 ⟨hf.2, hg.2⟩)
  · rw [W_var_smul]; exact ENNReal.mul_lt_top enorm_lt_top hf.2
  · exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by norm_num) (W_supE_fin f hf.1), hf.2⟩
  · unfold bowNorm
    calc 2 * supE (f + g) + var (f + g) ≤ 2 * (supE f + supE g) + (var f + var g) := by
          gcongr
          · exact W_supE_add f g
          · exact W_var_add f g
      _ = 2 * supE f + var f + (2 * supE g + var g) := by ring
  · unfold bowNorm
    rw [W_supE_smul, W_var_smul]; ring
  · unfold bowNorm at hf
    have h1 : supE f = 0 := by
      have := (add_eq_zero.1 hf).1
      simpa using this
    funext x
    have : ‖f x‖ₑ = 0 := le_antisymm (h1 ▸ le_iSup (fun x => ‖f x‖ₑ) x) bot_le
    simpa using this
  · intro u hu hC
    have hcau : ∀ x, CauchySeq fun k => u k x := fun x => Metric.cauchySeq_iff.2 fun ε hε => by
      obtain ⟨K, hK⟩ := hC ε hε
      exact ⟨K, fun k hk m hm => by rw [Real.dist_eq]; exact W_abs_lt _ x ε (hK k hk m hm)⟩
    choose f hf using fun x => cauchySeq_tendsto_of_complete (hcau x)
    have key : ∀ ε > 0, ∃ K, ∀ k ≥ K, (∀ x, |(u k - f) x| ≤ ε) ∧
        ∀ n x y, close n x y → |S n (u k - f) x - S n (u k - f) y| ≤ ε := by
      intro ε hε
      obtain ⟨K, hK⟩ := hC ε hε
      refine ⟨K, fun k hk => ⟨fun x => ?_, fun n x y hxy => ?_⟩⟩
      · have ht : Tendsto (fun m => |u k x - u m x|) atTop (𝓝 |u k x - f x|) :=
          (tendsto_const_nhds.sub (hf x)).abs
        exact le_of_tendsto ht (eventually_atTop.2 ⟨K, fun m hm => (W_abs_lt _ x ε (hK k hk m hm)).le⟩)
      · have hS : ∀ z, Tendsto (fun m => S n (u m) z) atTop (𝓝 (S n f z)) :=
          fun z => tendsto_finsetSum _ fun j _ => hf _
        have ht : Tendsto (fun m => |S n (u k - u m) x - S n (u k - u m) y|) atTop
            (𝓝 |S n (u k - f) x - S n (u k - f) y|) := by
          simp only [W_Ssub]
          exact ((tendsto_const_nhds.sub (hS x)).sub (tendsto_const_nhds.sub (hS y))).abs
        exact le_of_tendsto ht
          (eventually_atTop.2 ⟨K, fun m hm => (W_var_lt _ n x y hxy ε (hK k hk m hm)).le⟩)
    have hunif : TendstoUniformly u f atTop := Metric.tendstoUniformly_iff.2 fun ε hε => by
      obtain ⟨K, hK⟩ := key (ε / 2) (by positivity)
      refine eventually_atTop.2 ⟨K, fun k hk x => ?_⟩
      have := (hK k hk).1 x
      rw [Real.dist_eq, abs_sub_comm]
      simp only [Pi.sub_apply] at this
      linarith
    have hfc : Continuous f := hunif.continuous (Frequently.of_forall fun k => (hu k).1)
    have hbound : ∀ ε > 0, ∃ K, ∀ k ≥ K, bowNorm (u k - f) < ENNReal.ofReal ε := by
      intro ε hε
      obtain ⟨K, hK⟩ := key (ε / 4) (by positivity)
      refine ⟨K, fun k hk => ?_⟩
      have h1 := W_supE_le _ _ (hK k hk).1
      have h2 := W_var_le _ _ (hK k hk).2
      calc bowNorm (u k - f) ≤ 2 * ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) := by
            unfold bowNorm; gcongr
        _ = ENNReal.ofReal (2 * (ε / 4) + ε / 4) := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
              ENNReal.ofReal_ofNat]
        _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith)
    refine ⟨f, ⟨hfc, ?_⟩, hbound⟩
    obtain ⟨K, hK⟩ := hbound 1 one_pos
    have hvar : var (u K - f) < ⊤ := lt_of_le_of_lt le_add_self (lt_of_lt_of_le (hK K le_rfl) le_top |>.trans_le le_rfl)
    have hfe : f = u K + (-1 : ℝ) • (u K - f) := by funext x; simp
    rw [hfe]
    refine lt_of_le_of_lt (W_var_add _ _) (ENNReal.add_lt_top.2 ⟨(hu K).2, ?_⟩)
    rw [W_var_smul]; exact ENNReal.mul_lt_top enorm_lt_top hvar
