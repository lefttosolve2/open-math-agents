import OMAStatements.S_mo_167902

open Filter Topology Cardinal
open scoped ComplexOrder

namespace OMA.S_mo_167902.Proof

open OMA.S_mo_167902

lemma doubleDual_le_opNorm {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Φ : StrongDual ℂ (StrongDual ℂ E)) (f : StrongDual ℂ E) :
    ‖Φ f‖ ≤ ‖Φ‖ * ‖f‖ :=
  Φ.le_opNorm f

lemma doubleDualMk_norm_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : StrongDual ℂ E →ₗ[ℂ] ℂ) (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ f, ‖L f‖ ≤ C * ‖f‖) :
    ‖doubleDualMk L C hC‖ ≤ C :=
  LinearMap.mkContinuous_norm_le L hC0 hC

lemma doubleDual_opNorm_le_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Φ : StrongDual ℂ (StrongDual ℂ E)) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ f : StrongDual ℂ E, ‖Φ f‖ ≤ M * ‖f‖) : ‖Φ‖ ≤ M :=
  ContinuousLinearMap.opNorm_le_bound Φ hM0 hM

lemma leftActionDual_apply (f : Dual) (a b : Op) :
    leftActionDual f a b = f (a.comp b) := rfl

lemma leftActionBidual_apply (Ψ : Bidual) (f : Dual) (a : Op) :
    leftActionBidual Ψ f a = Ψ (leftActionDual f a) := rfl

lemma arensMul_apply (Φ Ψ : Bidual) (f : Dual) :
    arensMul Φ Ψ f = Φ (leftActionBidual Ψ f) := rfl

lemma norm_arensMul_le (Φ Ψ : Bidual) : ‖arensMul Φ Ψ‖ ≤ ‖Φ‖ * ‖Ψ‖ :=
  doubleDualMk_norm_le _ _ (mul_nonneg (norm_nonneg Φ) (norm_nonneg Ψ)) _

lemma leftActionDual_comp (f : Dual) (a b : Op) :
    leftActionDual (leftActionDual f a) b = leftActionDual f (a.comp b) := by
  ext c; rfl

lemma leftActionDual_leftActionBidual (Θ : Bidual) (f : Dual) (a : Op) :
    leftActionDual (leftActionBidual Θ f) a = leftActionBidual Θ (leftActionDual f a) := by
  ext b
  change leftActionBidual Θ f (a.comp b) = Θ (leftActionDual (leftActionDual f a) b)
  rw [leftActionBidual_apply, leftActionDual_comp]

lemma leftActionBidual_arensMul (Ψ Θ : Bidual) (f : Dual) :
    leftActionBidual (arensMul Ψ Θ) f = leftActionBidual Ψ (leftActionBidual Θ f) := by
  ext a
  rw [leftActionBidual_apply, arensMul_apply, leftActionBidual_apply,
    leftActionDual_leftActionBidual]

lemma arensMul_assoc (Φ Ψ Θ : Bidual) :
    arensMul (arensMul Φ Ψ) Θ = arensMul Φ (arensMul Ψ Θ) := by
  ext f
  rw [arensMul_apply, arensMul_apply, arensMul_apply, leftActionBidual_arensMul]

lemma arensMul_add_left (Φ₁ Φ₂ Ψ : Bidual) :
    arensMul (Φ₁ + Φ₂) Ψ = arensMul Φ₁ Ψ + arensMul Φ₂ Ψ := by
  ext f; rfl

lemma arensMul_add_right (Φ Ψ₁ Ψ₂ : Bidual) :
    arensMul Φ (Ψ₁ + Ψ₂) = arensMul Φ Ψ₁ + arensMul Φ Ψ₂ := by
  ext f
  have h : leftActionBidual (Ψ₁ + Ψ₂) f = leftActionBidual Ψ₁ f + leftActionBidual Ψ₂ f := by
    ext a; rfl
  rw [arensMul_apply, h, Φ.map_add]; rfl

lemma arensMul_sub_left (Φ₁ Φ₂ Ψ : Bidual) :
    arensMul (Φ₁ - Φ₂) Ψ = arensMul Φ₁ Ψ - arensMul Φ₂ Ψ := by
  ext f; rfl

lemma arensMul_sub_right (Φ Ψ₁ Ψ₂ : Bidual) :
    arensMul Φ (Ψ₁ - Ψ₂) = arensMul Φ Ψ₁ - arensMul Φ Ψ₂ := by
  ext f
  have h : leftActionBidual (Ψ₁ - Ψ₂) f = leftActionBidual Ψ₁ f - leftActionBidual Ψ₂ f := by
    ext a; rfl
  rw [arensMul_apply, h, Φ.map_sub]; rfl

lemma arensMul_zero_left (Ψ : Bidual) : arensMul 0 Ψ = 0 := by
  ext f; rfl

lemma arensMul_zero_right (Φ : Bidual) : arensMul Φ 0 = 0 := by
  ext f
  have h : leftActionBidual 0 f = 0 := by ext a; rfl
  rw [arensMul_apply, h, Φ.map_zero]; rfl

lemma arensMul_smul_left (c : ℂ) (Φ Ψ : Bidual) :
    arensMul (c • Φ) Ψ = c • arensMul Φ Ψ := by
  ext f; rfl

lemma arensMul_smul_right (c : ℂ) (Φ Ψ : Bidual) :
    arensMul Φ (c • Ψ) = c • arensMul Φ Ψ := by
  ext f
  have h : leftActionBidual (c • Ψ) f = c • leftActionBidual Ψ f := by ext a; rfl
  rw [arensMul_apply, h, Φ.map_smul]; rfl

noncomputable def evalBidual (a : Op) : Bidual :=
  NormedSpace.inclusionInDoubleDual ℂ Op a

lemma evalBidual_apply (a : Op) (f : Dual) : evalBidual a f = f a := rfl

noncomputable def bidualOne : Bidual := evalBidual (ContinuousLinearMap.id ℂ Ell2)

lemma bidualOne_apply (f : Dual) : bidualOne f = f (ContinuousLinearMap.id ℂ Ell2) := rfl

lemma one_arensMul (Φ : Bidual) : arensMul bidualOne Φ = Φ := by
  ext f
  rw [arensMul_apply, bidualOne_apply, leftActionBidual_apply]
  congr 1

lemma arensMul_one (Φ : Bidual) : arensMul Φ bidualOne = Φ := by
  ext f
  rw [arensMul_apply]
  congr 1

noncomputable def arensPow (r : Bidual) : ℕ → Bidual
  | 0 => bidualOne
  | n + 1 => arensMul (arensPow r n) r

lemma arensPow_succ_left (r : Bidual) (n : ℕ) :
    arensPow r (n + 1) = arensMul r (arensPow r n) := by
  induction n with
  | zero => simp [arensPow, one_arensMul, arensMul_one]
  | succ k ih =>
    calc arensPow r (k + 2)
        = arensMul (arensPow r (k + 1)) r := rfl
      _ = arensMul (arensMul r (arensPow r k)) r := by rw [ih]
      _ = arensMul r (arensMul (arensPow r k) r) := arensMul_assoc r _ r
      _ = arensMul r (arensPow r (k + 1)) := rfl

lemma norm_bidualOne_le : ‖bidualOne‖ ≤ 1 := by
  refine doubleDual_opNorm_le_bound _ zero_le_one (fun f => ?_)
  rw [bidualOne_apply, one_mul]
  calc ‖f (ContinuousLinearMap.id ℂ Ell2)‖
      ≤ ‖f‖ * ‖ContinuousLinearMap.id ℂ Ell2‖ := f.le_opNorm _
    _ ≤ ‖f‖ * 1 := mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg f)
    _ = ‖f‖ := mul_one _

lemma norm_arensPow_le (r : Bidual) (n : ℕ) : ‖arensPow r n‖ ≤ ‖r‖ ^ n := by
  induction n with
  | zero => simp [arensPow, norm_bidualOne_le]
  | succ k ih =>
    calc ‖arensPow r (k + 1)‖
        = ‖arensMul (arensPow r k) r‖ := rfl
      _ ≤ ‖arensPow r k‖ * ‖r‖ := norm_arensMul_le _ _
      _ ≤ ‖r‖ ^ k * ‖r‖ := mul_le_mul_of_nonneg_right ih (norm_nonneg r)
      _ = ‖r‖ ^ (k + 1) := (pow_succ _ _).symm

lemma arensMul_sum_right (a : Bidual) (g : ℕ → Bidual) (s : Finset ℕ) :
    arensMul a (∑ k ∈ s, g k) = ∑ k ∈ s, arensMul a (g k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [arensMul_zero_right]
  | insert k s hk ih => simp [Finset.sum_insert hk, arensMul_add_right, ih]

lemma arensMul_sum_left (b : Bidual) (g : ℕ → Bidual) (s : Finset ℕ) :
    arensMul (∑ k ∈ s, g k) b = ∑ k ∈ s, arensMul (g k) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [arensMul_zero_left]
  | insert k s hk ih => simp [Finset.sum_insert hk, arensMul_add_left, ih]

lemma arens_telescope_left (r : Bidual) (N : ℕ) :
    arensMul (bidualOne - r) (∑ k ∈ Finset.range N, arensPow r k) = bidualOne - arensPow r N := by
  induction N with
  | zero => simp [arensPow, arensMul_zero_right, sub_self]
  | succ n ih =>
    rw [Finset.sum_range_succ, arensMul_add_right, ih, arensMul_sub_left, one_arensMul,
      ← arensPow_succ_left]
    abel

lemma arens_telescope_right (r : Bidual) (N : ℕ) :
    arensMul (∑ k ∈ Finset.range N, arensPow r k) (bidualOne - r) = bidualOne - arensPow r N := by
  induction N with
  | zero => simp [arensPow, arensMul_zero_left, sub_self]
  | succ n ih =>
    rw [Finset.sum_range_succ, arensMul_add_left, ih, arensMul_sub_right, arensMul_one]
    change bidualOne - arensPow r n + (arensPow r n - arensPow r (n + 1)) =
      bidualOne - arensPow r (n + 1)
    abel

lemma exists_arens_inv_of_norm_lt_one {x : Bidual} (hx : ‖bidualOne - x‖ < 1) :
    ∃ y : Bidual, arensMul x y = bidualOne ∧ arensMul y x = bidualOne := by
  set r := bidualOne - x with hr_def
  have hr1 : ‖r‖ < 1 := hx
  have h1r : 0 < 1 - ‖r‖ := sub_pos.mpr hr1
  let S : ℕ → Bidual := fun N => ∑ k ∈ Finset.range N, arensPow r k
  have hS_bound : ∀ m n : ℕ, m ≤ n → ‖S n - S m‖ ≤ ‖r‖ ^ m / (1 - ‖r‖) := by
    intro m n hmn
    have hsub : S n - S m = ∑ k ∈ Finset.Ico m n, arensPow r k := by
      simp only [S]
      rw [← Finset.sum_range_add_sum_Ico (arensPow r) hmn, add_sub_cancel_left]
    rw [hsub]
    calc ‖∑ k ∈ Finset.Ico m n, arensPow r k‖
        ≤ ∑ k ∈ Finset.Ico m n, ‖arensPow r k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Ico m n, ‖r‖ ^ k := Finset.sum_le_sum (fun k _ => norm_arensPow_le r k)
      _ ≤ ∑' k : ℕ, ‖r‖ ^ (k + m) := by
          have hsum_m : Summable (fun k : ℕ => ‖r‖ ^ (k + m)) := by
            have := (summable_geometric_of_lt_one (norm_nonneg r) hr1).mul_right (‖r‖ ^ m)
            simpa [pow_add] using this
          have hfin : ∑ k ∈ Finset.Ico m n, ‖r‖ ^ k =
              ∑ j ∈ Finset.range (n - m), ‖r‖ ^ (j + m) := by
            refine Finset.sum_nbij (fun k => k - m) ?_ ?_ ?_ ?_
            · intro k hk
              simp only [Finset.mem_Ico] at hk
              simp only [Finset.mem_range]; omega
            · intro k₁ hk₁ k₂ hk₂ heq
              dsimp only at heq
              simp only [Finset.mem_coe, Finset.mem_Ico] at hk₁ hk₂; omega
            · intro j hj
              simp only [Finset.mem_coe, Finset.mem_range] at hj
              refine ⟨j + m, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩),
                by dsimp only; omega⟩
            · intro k hk
              simp only [Finset.mem_Ico] at hk
              congr 1; omega
          rw [hfin]
          exact hsum_m.sum_le_tsum _ (fun k _ => pow_nonneg (norm_nonneg r) _)
      _ = ‖r‖ ^ m / (1 - ‖r‖) := by
          have hts : (∑' k : ℕ, ‖r‖ ^ (k + m)) = (∑' k : ℕ, ‖r‖ ^ k) * ‖r‖ ^ m := by
            simp_rw [pow_add]
            exact tsum_mul_right
          rw [hts, tsum_geometric_of_lt_one (norm_nonneg r) hr1, div_eq_mul_inv, mul_comm]
  have hpow0 : Tendsto (fun m : ℕ => ‖r‖ ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg r) hr1
  have hCauchy : CauchySeq S := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hdiv : Tendsto (fun m : ℕ => ‖r‖ ^ m / (1 - ‖r‖)) atTop (𝓝 0) := by
      simpa using hpow0.div_const (1 - ‖r‖)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hdiv) ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rcases le_total m n with hle | hle
    · rw [dist_comm, dist_eq_norm]
      calc ‖S n - S m‖ ≤ ‖r‖ ^ m / (1 - ‖r‖) := hS_bound m n hle
        _ < ε := by
            have := hN m hm
            rw [Real.dist_eq, sub_zero,
              abs_of_nonneg (div_nonneg (pow_nonneg (norm_nonneg r) _) h1r.le)] at this
            exact this
    · rw [dist_eq_norm]
      calc ‖S m - S n‖ ≤ ‖r‖ ^ n / (1 - ‖r‖) := hS_bound n m hle
        _ < ε := by
            have := hN n hn
            rw [Real.dist_eq, sub_zero,
              abs_of_nonneg (div_nonneg (pow_nonneg (norm_nonneg r) _) h1r.le)] at this
            exact this
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hlim : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ‖S n - y‖ < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hy) ε hε
    exact ⟨N, fun n hn => by simpa [dist_eq_norm] using hN n hn⟩
  have hx_eq : x = bidualOne - r := by simp [hr_def]
  refine ⟨y, ?_, ?_⟩
  · apply eq_of_sub_eq_zero
    rw [← norm_eq_zero]
    apply le_antisymm _ (norm_nonneg _)
    refine le_of_forall_pos_le_add (fun ε hε => ?_)
    rw [zero_add]
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨N₁, hN₁⟩ := hlim (ε / (2 * (‖x‖ + 1))) (div_pos hε (by positivity))
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hpow0) (ε / 2) hε2
    let N := max N₁ N₂
    have h1 : ‖y - S N‖ < ε / (2 * (‖x‖ + 1)) := by
      rw [norm_sub_rev]; exact hN₁ N (le_max_left _ _)
    have h2 : ‖r‖ ^ N < ε / 2 := by
      have := hN₂ N (le_max_right _ _)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (norm_nonneg r) _)] at this
    calc ‖arensMul x y - bidualOne‖
        = ‖arensMul x (y - S N) + (arensMul x (S N) - bidualOne)‖ := by
            rw [arensMul_sub_right]; abel_nf
      _ ≤ ‖arensMul x (y - S N)‖ + ‖arensMul x (S N) - bidualOne‖ := norm_add_le _ _
      _ ≤ ‖x‖ * ‖y - S N‖ + ‖arensPow r N‖ := by
            refine add_le_add (norm_arensMul_le _ _) ?_
            rw [hx_eq, arens_telescope_left]
            simp
      _ ≤ (‖x‖ + 1) * (ε / (2 * (‖x‖ + 1))) + ‖r‖ ^ N := by
            refine add_le_add ?_ (norm_arensPow_le r N)
            calc ‖x‖ * ‖y - S N‖ ≤ (‖x‖ + 1) * ‖y - S N‖ :=
                  mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
              _ ≤ (‖x‖ + 1) * (ε / (2 * (‖x‖ + 1))) :=
                  mul_le_mul_of_nonneg_left h1.le (by positivity)
      _ ≤ ε / 2 + ε / 2 := by
            have hcancel : (‖x‖ + 1) * (ε / (2 * (‖x‖ + 1))) = ε / 2 := by
              have hne : ‖x‖ + 1 ≠ 0 := by positivity
              field_simp
            linarith
      _ = ε := add_halves ε
  · apply eq_of_sub_eq_zero
    rw [← norm_eq_zero]
    apply le_antisymm _ (norm_nonneg _)
    refine le_of_forall_pos_le_add (fun ε hε => ?_)
    rw [zero_add]
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨N₁, hN₁⟩ := hlim (ε / (2 * (‖x‖ + 1))) (div_pos hε (by positivity))
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hpow0) (ε / 2) hε2
    let N := max N₁ N₂
    have h1 : ‖y - S N‖ < ε / (2 * (‖x‖ + 1)) := by
      rw [norm_sub_rev]; exact hN₁ N (le_max_left _ _)
    have h2 : ‖r‖ ^ N < ε / 2 := by
      have := hN₂ N (le_max_right _ _)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (norm_nonneg r) _)] at this
    calc ‖arensMul y x - bidualOne‖
        = ‖arensMul (y - S N) x + (arensMul (S N) x - bidualOne)‖ := by
            rw [arensMul_sub_left]; abel_nf
      _ ≤ ‖arensMul (y - S N) x‖ + ‖arensMul (S N) x - bidualOne‖ := norm_add_le _ _
      _ ≤ ‖y - S N‖ * ‖x‖ + ‖arensPow r N‖ := by
            refine add_le_add (norm_arensMul_le _ _) ?_
            rw [hx_eq, arens_telescope_right]
            simp
      _ ≤ (ε / (2 * (‖x‖ + 1))) * (‖x‖ + 1) + ‖r‖ ^ N := by
            refine add_le_add ?_ (norm_arensPow_le r N)
            calc ‖y - S N‖ * ‖x‖ ≤ ‖y - S N‖ * (‖x‖ + 1) :=
                  mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
              _ ≤ (ε / (2 * (‖x‖ + 1))) * (‖x‖ + 1) :=
                  mul_le_mul_of_nonneg_right h1.le (by positivity)
      _ ≤ ε / 2 + ε / 2 := by
            have hcancel : (ε / (2 * (‖x‖ + 1))) * (‖x‖ + 1) = ε / 2 := by
              have hne : ‖x‖ + 1 ≠ 0 := by positivity
              field_simp
            linarith
      _ = ε := add_halves ε

lemma ideal_eq_univ_of_one_mem {I : Set Bidual} (hI : IsClosedTwoSidedIdeal I)
    (h1 : bidualOne ∈ I) : I = Set.univ := by
  ext a
  simp only [Set.mem_univ, iff_true]
  simpa [arensMul_one] using hI.2.2.2.2.1 a h1

lemma proper_ideal_norm_ge_one {I : Set Bidual} (hI : IsClosedTwoSidedIdeal I)
    (h1 : bidualOne ∉ I) {x : Bidual} (hxI : x ∈ I) : 1 ≤ ‖bidualOne - x‖ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨y, hy, _⟩ := exists_arens_inv_of_norm_lt_one hlt
  exact h1 (hy ▸ hI.2.2.2.2.2 hxI y)

def normClosure (I : Set Bidual) : Set Bidual :=
  {x : Bidual | ∀ ε : ℝ, 0 < ε → ∃ y ∈ I, ‖x - y‖ < ε}

lemma subset_normClosure (I : Set Bidual) : I ⊆ normClosure I :=
  fun x hx ε hε => ⟨x, hx, by simpa using hε⟩

lemma normClosure_isNormClosed (I : Set Bidual) : IsNormClosed (normClosure I) := by
  intro x hx ε hε
  obtain ⟨y, hy, hxy⟩ := hx (ε / 2) (half_pos hε)
  obtain ⟨z, hz, hyz⟩ := hy (ε / 2) (half_pos hε)
  refine ⟨z, hz, ?_⟩
  calc ‖x - z‖ = ‖(x - y) + (y - z)‖ := by abel_nf
    _ ≤ ‖x - y‖ + ‖y - z‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hxy hyz
    _ = ε := add_halves ε

lemma normClosure_ideal_isClosedTwoSidedIdeal {I : Set Bidual}
    (h0 : (0 : Bidual) ∈ I)
    (hadd : ∀ ⦃x y : Bidual⦄, x ∈ I → y ∈ I → x + y ∈ I)
    (hsmul : ∀ (c : ℂ) ⦃x : Bidual⦄, x ∈ I → c • x ∈ I)
    (hlmul : ∀ (a : Bidual) ⦃x : Bidual⦄, x ∈ I → arensMul a x ∈ I)
    (hrmul : ∀ ⦃x : Bidual⦄, x ∈ I → ∀ (a : Bidual), arensMul x a ∈ I) :
    IsClosedTwoSidedIdeal (normClosure I) := by
  refine ⟨normClosure_isNormClosed I, subset_normClosure I h0, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy ε hε
    obtain ⟨x', hx', hxx'⟩ := hx (ε / 2) (half_pos hε)
    obtain ⟨y', hy', hyy'⟩ := hy (ε / 2) (half_pos hε)
    refine ⟨x' + y', hadd hx' hy', ?_⟩
    calc ‖x + y - (x' + y')‖ = ‖(x - x') + (y - y')‖ := by abel_nf
      _ ≤ ‖x - x'‖ + ‖y - y'‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hxx' hyy'
      _ = ε := add_halves ε
  · intro c x hx ε hε
    obtain ⟨x', hx', hxx'⟩ := hx (ε / (‖c‖ + 1)) (div_pos hε (by positivity))
    refine ⟨c • x', hsmul c hx', ?_⟩
    calc ‖c • x - c • x'‖ = ‖c • (x - x')‖ := by rw [smul_sub]
      _ = ‖c‖ * ‖x - x'‖ := norm_smul c _
      _ ≤ (‖c‖ + 1) * ‖x - x'‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (‖c‖ + 1) * (ε / (‖c‖ + 1)) := mul_lt_mul_of_pos_left hxx' (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  · intro a x hx ε hε
    obtain ⟨x', hx', hxx'⟩ := hx (ε / (‖a‖ + 1)) (div_pos hε (by positivity))
    refine ⟨arensMul a x', hlmul a hx', ?_⟩
    calc ‖arensMul a x - arensMul a x'‖ = ‖arensMul a (x - x')‖ := by rw [arensMul_sub_right]
      _ ≤ ‖a‖ * ‖x - x'‖ := norm_arensMul_le _ _
      _ ≤ (‖a‖ + 1) * ‖x - x'‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (‖a‖ + 1) * (ε / (‖a‖ + 1)) := mul_lt_mul_of_pos_left hxx' (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  · intro x hx a ε hε
    obtain ⟨x', hx', hxx'⟩ := hx (ε / (‖a‖ + 1)) (div_pos hε (by positivity))
    refine ⟨arensMul x' a, hrmul hx' a, ?_⟩
    calc ‖arensMul x a - arensMul x' a‖ = ‖arensMul (x - x') a‖ := by rw [arensMul_sub_left]
      _ ≤ ‖x - x'‖ * ‖a‖ := norm_arensMul_le _ _
      _ ≤ ‖x - x'‖ * (‖a‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < (ε / (‖a‖ + 1)) * (‖a‖ + 1) := mul_lt_mul_of_pos_right hxx' (by positivity)
      _ = ε := div_mul_cancel₀ ε (by positivity)

lemma exists_maximal_closedIdeal {I : Set Bidual} (hI : IsClosedTwoSidedIdeal I)
    (h1 : bidualOne ∉ I) : ∃ M : Set Bidual, I ⊆ M ∧ IsMaximalClosedIdeal M := by
  let S : Set (Set Bidual) := {J | IsClosedTwoSidedIdeal J ∧ bidualOne ∉ J}
  have hIS : I ∈ S := ⟨hI, h1⟩
  obtain ⟨M, hIM, hMmax⟩ := zorn_le_nonempty₀ S (fun c hcS hchain y hyc => by
    let U := ⋃₀ c
    have hU0 : (0 : Bidual) ∈ U := ⟨y, hyc, (hcS hyc).1.2.1⟩
    have hUadd : ∀ ⦃a b : Bidual⦄, a ∈ U → b ∈ U → a + b ∈ U := by
      rintro a b ⟨Ja, hJac, ha⟩ ⟨Jb, hJbc, hb⟩
      rcases hchain.total hJac hJbc with hle | hle
      · exact ⟨Jb, hJbc, (hcS hJbc).1.2.2.1 (hle ha) hb⟩
      · exact ⟨Ja, hJac, (hcS hJac).1.2.2.1 ha (hle hb)⟩
    have hUsmul : ∀ (r : ℂ) ⦃a : Bidual⦄, a ∈ U → r • a ∈ U := by
      rintro r a ⟨Ja, hJac, ha⟩; exact ⟨Ja, hJac, (hcS hJac).1.2.2.2.1 r ha⟩
    have hUlmul : ∀ (a : Bidual) ⦃x : Bidual⦄, x ∈ U → arensMul a x ∈ U := by
      rintro a x ⟨Jx, hJxc, hx⟩; exact ⟨Jx, hJxc, (hcS hJxc).1.2.2.2.2.1 a hx⟩
    have hUrmul : ∀ ⦃x : Bidual⦄, x ∈ U → ∀ (a : Bidual), arensMul x a ∈ U := by
      rintro x ⟨Jx, hJxc, hx⟩ a; exact ⟨Jx, hJxc, (hcS hJxc).1.2.2.2.2.2 hx a⟩
    have hcl_not_mem : bidualOne ∉ normClosure U := by
      intro hmem
      obtain ⟨x, ⟨Jx, hJxc, hx⟩, hxd⟩ := hmem 1 zero_lt_one
      linarith [proper_ideal_norm_ge_one (hcS hJxc).1 (hcS hJxc).2 hx]
    refine ⟨normClosure U,
      ⟨normClosure_ideal_isClosedTwoSidedIdeal hU0 hUadd hUsmul hUlmul hUrmul, hcl_not_mem⟩,
      fun z hzc => (Set.subset_sUnion_of_mem hzc).trans (subset_normClosure U)⟩) I hIS
  refine ⟨M, hIM, hMmax.prop.1, fun hMu => hMmax.prop.2 (hMu ▸ Set.mem_univ _), ?_⟩
  intro J hJ hMJ
  by_cases h1J : bidualOne ∈ J
  · exact Or.inr (ideal_eq_univ_of_one_mem hJ h1J)
  · exact Or.inl (Set.Subset.antisymm (hMmax.le_of_ge ⟨hJ, h1J⟩ hMJ) hMJ)

/-! ### Section 2: Cardinality Upper Bounds and Hausdorff's Independent Family -/

lemma card_ell2_le : #Ell2 ≤ Cardinal.continuum := by
  have hinj : Function.Injective (fun ξ : Ell2 => (ξ : ℕ → ℂ)) := Subtype.val_injective
  calc #Ell2 ≤ #(ℕ → ℂ) := Cardinal.mk_le_of_injective hinj
    _ = Cardinal.continuum ^ Cardinal.aleph0 := by simp [Cardinal.mk_complex]
    _ = Cardinal.continuum := by
      rw [← Cardinal.two_power_aleph0, ← Cardinal.power_mul, Cardinal.aleph0_mul_aleph0]

lemma card_op_le : #Op ≤ Cardinal.continuum := by
  let e : ℕ → Ell2 := fun n => lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ)
  let evalBasis : Op → (ℕ → Ell2) := fun T n => T (e n)
  have hinj : Function.Injective evalBasis := by
    intro T₁ T₂ h
    refine ContinuousLinearMap.ext fun ξ => ?_
    have hsum : HasSum (fun n : ℕ => lp.single (E := fun _ : ℕ => ℂ) 2 n (ξ n)) ξ :=
      lp.hasSum_single (by norm_num) ξ
    have h1 : HasSum (fun n : ℕ => T₁ (lp.single (E := fun _ : ℕ => ℂ) 2 n (ξ n))) (T₁ ξ) :=
      hsum.mapL T₁
    have h2 : HasSum (fun n : ℕ => T₂ (lp.single (E := fun _ : ℕ => ℂ) 2 n (ξ n))) (T₂ ξ) :=
      hsum.mapL T₂
    have heq : (fun n : ℕ => T₁ (lp.single (E := fun _ : ℕ => ℂ) 2 n (ξ n))) =
        (fun n : ℕ => T₂ (lp.single (E := fun _ : ℕ => ℂ) 2 n (ξ n))) := by
      funext n
      have hsingle : lp.single (E := fun _ : ℕ => ℂ) 2 n (ξ n) = (ξ n) • e n := by
        ext m
        by_cases hmn : m = n
        · subst hmn; simp [e, lp.single_apply]
        · simp [e, lp.single_apply, hmn]
      rw [hsingle, T₁.map_smul, T₂.map_smul]
      have hn : T₁ (e n) = T₂ (e n) := congrFun h n
      rw [hn]
    exact h1.unique (heq ▸ h2)
  calc #Op ≤ #(ℕ → Ell2) := Cardinal.mk_le_of_injective hinj
    _ = #Ell2 ^ Cardinal.aleph0 := by simp
    _ ≤ Cardinal.continuum ^ Cardinal.aleph0 := Cardinal.power_le_power_right card_ell2_le
    _ = Cardinal.continuum := by
      rw [← Cardinal.two_power_aleph0, ← Cardinal.power_mul, Cardinal.aleph0_mul_aleph0]

lemma card_dual_le : #Dual ≤ (2 : Cardinal) ^ Cardinal.continuum := by
  have hinj : Function.Injective (fun f : Dual => (f : Op → ℂ)) := DFunLike.coe_injective
  calc #Dual ≤ #(Op → ℂ) := Cardinal.mk_le_of_injective hinj
    _ = Cardinal.continuum ^ #Op := by simp [Cardinal.mk_complex]
    _ ≤ Cardinal.continuum ^ Cardinal.continuum :=
      Cardinal.power_le_power_left Cardinal.continuum_pos.ne' card_op_le
    _ = (2 : Cardinal) ^ Cardinal.continuum := by
      rw [← Cardinal.two_power_aleph0, ← Cardinal.power_mul]
      rw [Cardinal.aleph0_mul_eq
        (by rw [Cardinal.two_power_aleph0]; exact Cardinal.aleph0_le_continuum)]

lemma card_bidual_le : #Bidual ≤ (2 : Cardinal) ^ ((2 : Cardinal) ^ Cardinal.continuum) := by
  have hinj : Function.Injective (fun Φ : Bidual => (Φ : Dual → ℂ)) := DFunLike.coe_injective
  calc #Bidual ≤ #(Dual → ℂ) := Cardinal.mk_le_of_injective hinj
    _ = Cardinal.continuum ^ #Dual := by simp [Cardinal.mk_complex]
    _ ≤ Cardinal.continuum ^ ((2 : Cardinal) ^ Cardinal.continuum) :=
      Cardinal.power_le_power_left Cardinal.continuum_pos.ne' card_dual_le
    _ = (2 : Cardinal) ^ ((2 : Cardinal) ^ Cardinal.continuum) := by
      rw [← Cardinal.two_power_aleph0, ← Cardinal.power_mul]
      have hle : Cardinal.aleph0 ≤ (2 : Cardinal) ^ ((2 : Cardinal) ^ Cardinal.aleph0) :=
        (Cardinal.cantor _).le.trans (Cardinal.cantor _).le
      rw [Cardinal.aleph0_mul_eq hle]

lemma card_closedIdeals_le :
    #{I : Set Bidual // IsClosedTwoSidedIdeal I} ≤
      (2 : Cardinal) ^ ((2 : Cardinal) ^ ((2 : Cardinal) ^ Cardinal.continuum)) := by
  calc #{I : Set Bidual // IsClosedTwoSidedIdeal I}
      ≤ #(Set Bidual) := Cardinal.mk_le_of_injective Subtype.val_injective
    _ = (2 : Cardinal) ^ #Bidual := Cardinal.mk_set
    _ ≤ (2 : Cardinal) ^ ((2 : Cardinal) ^ ((2 : Cardinal) ^ Cardinal.continuum)) :=
      Cardinal.power_le_power_left (by norm_num) card_bidual_le

lemma exists_independent_family (α : Type) [Infinite α] :
    ∃ T : Set α → Set α, ∀ (F G : Finset (Set α)), Disjoint F G →
      ((⋂ A ∈ F, T A) ∩ (⋂ B ∈ G, (T B)ᶜ)).Nonempty := by
  classical
  let J := Finset α × Finset (Finset α)
  have hJ_card : #J = #α := by
    have h1 : #(Finset α) = #α := Cardinal.mk_finset_of_infinite α
    have : Infinite (Finset α) :=
      Cardinal.aleph0_le_mk_iff.mp (h1.symm ▸ Cardinal.aleph0_le_mk α)
    have h2 : #(Finset (Finset α)) = #α := by
      rw [Cardinal.mk_finset_of_infinite, h1]
    simp only [J, Cardinal.mk_prod, h1, h2, Cardinal.lift_id]
    exact Cardinal.mul_eq_self (Cardinal.aleph0_le_mk α)
  obtain ⟨e⟩ := Cardinal.eq.mp hJ_card
  let T : Set α → Set α := fun A =>
    {x : α | (e.symm x).1.filter (fun a => a ∈ A) ∈ (e.symm x).2}
  refine ⟨T, fun F G hFG => ?_⟩
  have hdiff : ∀ (A : Set α) (B : Set α), A ∈ F → B ∈ G → ∃ a : α, (a ∈ A) ≠ (a ∈ B) := by
    intro A B hA hB
    have hne : A ≠ B := fun h => Finset.disjoint_left.mp hFG hA (h ▸ hB)
    by_contra hall
    push Not at hall
    apply hne
    ext a
    exact eq_iff_iff.mp (hall a)
  let pts : Finset α :=
    (F ×ˢ G).attach.image (fun p =>
      Classical.choose (hdiff p.1.1 p.1.2 (Finset.mem_product.mp p.2).1
        (Finset.mem_product.mp p.2).2))
  let Gs : Finset (Finset α) := F.image (fun A => pts.filter (fun a => a ∈ A))
  refine ⟨e (pts, Gs), ?_, ?_⟩
  · simp only [Set.mem_iInter]
    intro A hA
    change (e.symm (e (pts, Gs))).1.filter (fun a => a ∈ A) ∈ (e.symm (e (pts, Gs))).2
    rw [Equiv.symm_apply_apply]
    exact Finset.mem_image_of_mem _ hA
  · simp only [Set.mem_iInter, Set.mem_compl_iff]
    intro B hB hmem
    change (e.symm (e (pts, Gs))).1.filter (fun a => a ∈ B) ∈ (e.symm (e (pts, Gs))).2 at hmem
    rw [Equiv.symm_apply_apply] at hmem
    obtain ⟨A, hA, hAB⟩ := Finset.mem_image.mp hmem
    let p : {q // q ∈ F ×ˢ G} := ⟨(A, B), Finset.mem_product.mpr ⟨hA, hB⟩⟩
    let a := Classical.choose (hdiff A B hA hB)
    have ha_spec : (a ∈ A) ≠ (a ∈ B) := Classical.choose_spec (hdiff A B hA hB)
    have ha_pts : a ∈ pts := Finset.mem_image.mpr ⟨p, Finset.mem_attach _ p, rfl⟩
    have ha_eq : a ∈ pts.filter (fun x => x ∈ A) ↔ a ∈ pts.filter (fun x => x ∈ B) := by
      rw [hAB]
    simp only [Finset.mem_filter, ha_pts, true_and] at ha_eq
    exact ha_spec (propext ha_eq)

lemma exists_ultrafilter_of_fip {α : Type} {S : Set (Set α)}
    (hfip : ∀ F : Finset (Set α), (↑F : Set (Set α)) ⊆ S → (⋂ s ∈ F, s).Nonempty) :
    ∃ W : Ultrafilter α, ∀ s ∈ S, s ∈ W := by
  let f : Filter α := Filter.generate S
  have : f.NeBot := by
    rw [Filter.generate_neBot_iff]
    intro t ht hfin
    lift t to Finset (Set α) using hfin
    simpa [Set.sInter_eq_biInter] using hfip t ht
  obtain ⟨W, hW⟩ := Filter.exists_ultrafilter_le f
  exact ⟨W, fun s hs => hW (Filter.mem_generate_of_mem hs)⟩

lemma card_ultrafilter_eq (α : Type) [Infinite α] :
    #(Ultrafilter α) = (2 : Cardinal) ^ ((2 : Cardinal) ^ #α) := by
  classical
  apply le_antisymm
  · have hinj : Function.Injective (fun W : Ultrafilter α => W.sets) := by
      intro W₁ W₂ h
      ext s
      exact Set.ext_iff.mp h s
    calc #(Ultrafilter α) ≤ #(Set (Set α)) := Cardinal.mk_le_of_injective hinj
      _ = (2 : Cardinal) ^ ((2 : Cardinal) ^ #α) := by simp [Cardinal.mk_set]
  · obtain ⟨T, hT⟩ := exists_independent_family α
    have hex : ∀ σ : Set α → Bool,
        ∃ W : Ultrafilter α, ∀ A : Set α, (if σ A then T A else (T A)ᶜ) ∈ W := by
      intro σ
      let S : Set (Set α) := Set.range (fun A => if σ A then T A else (T A)ᶜ)
      obtain ⟨W, hW⟩ := exists_ultrafilter_of_fip (S := S) (fun F hFS => by
        let pre : Set α → Set α := fun s =>
          if hs : s ∈ S then Classical.choose hs else ∅
        have hpre : ∀ s ∈ F, (if σ (pre s) then T (pre s) else (T (pre s))ᶜ) = s := by
          intro s hs
          have hsS : s ∈ S := hFS hs
          simp only [pre, hsS, dite_true]
          exact Classical.choose_spec hsS
        let F₁ := (F.image pre).filter (fun A => σ A = true)
        let F₂ := (F.image pre).filter (fun A => σ A = false)
        have hdisj : Disjoint F₁ F₂ := by
          rw [Finset.disjoint_left]
          intro A h1 h2
          have h1' := (Finset.mem_filter.mp h1).2
          have h2' := (Finset.mem_filter.mp h2).2
          rw [h1'] at h2'; exact Bool.false_ne_true h2'.symm
        obtain ⟨x, hx1, hx2⟩ := hT F₁ F₂ hdisj
        refine ⟨x, ?_⟩
        simp only [Set.mem_iInter]
        intro s hs
        rw [← hpre s hs]
        cases hσ : σ (pre s)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hmem : pre s ∈ F₂ :=
            Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem pre hs, hσ⟩
          exact (Set.mem_iInter₂.mp hx2) (pre s) hmem
        · simp only [↓reduceIte]
          have hmem : pre s ∈ F₁ :=
            Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem pre hs, hσ⟩
          exact (Set.mem_iInter₂.mp hx1) (pre s) hmem)
      exact ⟨W, fun A => hW _ ⟨A, rfl⟩⟩
    let Φ : (Set α → Bool) → Ultrafilter α := fun σ => Classical.choose (hex σ)
    have hinj : Function.Injective Φ := by
      intro σ₁ σ₂ h
      funext A
      by_contra hne
      have h1 : (if σ₁ A then T A else (T A)ᶜ) ∈ Φ σ₁ := Classical.choose_spec (hex σ₁) A
      have h2 : (if σ₂ A then T A else (T A)ᶜ) ∈ Φ σ₂ := Classical.choose_spec (hex σ₂) A
      rw [h] at h1
      cases hσ1 : σ₁ A <;> cases hσ2 : σ₂ A
      · exact hne (hσ1.trans hσ2.symm)
      · simp only [hσ1, hσ2, Bool.false_eq_true, ↓reduceIte] at h1 h2
        exact (Ultrafilter.compl_mem_iff_notMem.mp h1) h2
      · simp only [hσ1, hσ2, Bool.false_eq_true, ↓reduceIte] at h1 h2
        exact (Ultrafilter.compl_mem_iff_notMem.mp h2) h1
      · exact hne (hσ1.trans hσ2.symm)
    calc (2 : Cardinal) ^ ((2 : Cardinal) ^ #α)
        = #(Set α → Bool) := by simp [Cardinal.mk_set]
      _ ≤ #(Ultrafilter α) := Cardinal.mk_le_of_injective hinj

lemma exists_separated_ultrafilters (α : Type) [Infinite α] :
    ∃ (T : Set α → Set α) (W : Set α → Ultrafilter α),
      (∀ A, T A ∈ W A) ∧ (∀ A B, A ≠ B → (T A)ᶜ ∈ W B) := by
  classical
  obtain ⟨T, hT⟩ := exists_independent_family α
  have hex : ∀ B : Set α, ∃ w : Ultrafilter α,
      T B ∈ w ∧ ∀ A : Set α, A ≠ B → (T A)ᶜ ∈ w := by
    intro B
    let S : Set (Set α) := insert (T B) {s | ∃ A, A ≠ B ∧ s = (T A)ᶜ}
    obtain ⟨w, hw⟩ := exists_ultrafilter_of_fip (S := S) (fun F hFS => by
      let G : Finset (Set α) :=
        (F.erase (T B)).image (fun s =>
          if hs : ∃ A, A ≠ B ∧ s = (T A)ᶜ then Classical.choose hs else B)
      have hG_ne : ∀ A ∈ G, A ≠ B := by
        intro A hA
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hA
        have hs' : s ∈ S := hFS (Finset.mem_of_mem_erase hs)
        have hne : s ≠ T B := Finset.ne_of_mem_erase hs
        have hexA : ∃ A, A ≠ B ∧ s = (T A)ᶜ := by
          rcases Set.mem_insert_iff.mp hs' with rfl | h
          · exact absurd rfl hne
          · exact h
        simp only [hexA, dite_true]
        exact (Classical.choose_spec hexA).1
      have hdisj : Disjoint ({B} : Finset (Set α)) G := by
        rw [Finset.disjoint_singleton_left]
        intro hBG; exact hG_ne B hBG rfl
      obtain ⟨x, hx1, hx2⟩ := hT {B} G hdisj
      refine ⟨x, ?_⟩
      simp only [Set.mem_iInter]
      intro s hs
      by_cases hsB : s = T B
      · rw [hsB]
        exact (Set.mem_iInter₂.mp hx1) B (Finset.mem_singleton_self B)
      · have hs' : s ∈ S := hFS hs
        have hexA : ∃ A, A ≠ B ∧ s = (T A)ᶜ := by
          rcases Set.mem_insert_iff.mp hs' with h | h
          · exact absurd h hsB
          · exact h
        let A := Classical.choose hexA
        have hAG : A ∈ G := by
          refine Finset.mem_image.mpr ⟨s, Finset.mem_erase.mpr ⟨hsB, hs⟩, ?_⟩
          simp only [hexA, dite_true, A]
        have hs_eq : s = (T A)ᶜ := (Classical.choose_spec hexA).2
        rw [hs_eq]
        exact (Set.mem_iInter₂.mp hx2) A hAG)
    exact ⟨w, hw (T B) (Set.mem_insert _ _), fun A hAB =>
      hw (T A)ᶜ (Set.mem_insert_of_mem _ ⟨A, hAB, rfl⟩)⟩
  exact ⟨T, fun B => Classical.choose (hex B),
    fun A => (Classical.choose_spec (hex A)).1,
    fun A B hAB => (Classical.choose_spec (hex B)).2 A hAB⟩

abbrev EllInf : Type := lp (fun _ : ℕ => ℂ) ⊤

noncomputable def adj (a : Op) : Op := ContinuousLinearMap.adjoint a

lemma adj_inner_left (a : Op) (ξ η : Ell2) :
    inner ℂ (adj a η) ξ = inner ℂ η (a ξ) :=
  ContinuousLinearMap.adjoint_inner_left a ξ η

lemma adj_inner_right (a : Op) (ξ η : Ell2) :
    inner ℂ ξ (adj a η) = inner ℂ (a ξ) η :=
  ContinuousLinearMap.adjoint_inner_right a ξ η

lemma adj_id : adj (ContinuousLinearMap.id ℂ Ell2) = ContinuousLinearMap.id ℂ Ell2 := by
  refine ContinuousLinearMap.ext fun ξ => ?_
  refine ext_inner_right ℂ fun η => ?_
  rw [adj_inner_left]; rfl

lemma adj_comp (a b : Op) : adj (a.comp b) = (adj b).comp (adj a) := by
  simp [adj, ContinuousLinearMap.adjoint_comp]

lemma adj_adj (a : Op) : adj (adj a) = a := by
  simp [adj]

lemma adj_add (a b : Op) : adj (a + b) = adj a + adj b := by
  simp [adj]

lemma adj_sub (a b : Op) : adj (a - b) = adj a - adj b := by
  simp [adj]

lemma adj_smul (c : ℂ) (a : Op) : adj (c • a) = (starRingEnd ℂ c) • adj a :=
  ContinuousLinearMap.adjoint.map_smulₛₗ c a

def IsState (φ : Dual) : Prop :=
  φ (ContinuousLinearMap.id ℂ Ell2) = 1 ∧ ‖φ‖ ≤ 1

def IsPureState (φ : Dual) : Prop :=
  IsState φ ∧ ∀ (ψ₁ ψ₂ : Dual) (t : ℝ), 0 < t → t < 1 →
    IsState ψ₁ → IsState ψ₂ → φ = t • ψ₁ + (1 - t) • ψ₂ → ψ₁ = φ

def IsPositiveOp (q : Op) : Prop :=
  adj q = q ∧ ∀ ξ : Ell2, 0 ≤ (inner ℂ ξ (q ξ)).re

lemma inner_selfAdjoint_im_zero {h : Op} (hh : adj h = h) (ξ : Ell2) :
    (inner ℂ ξ (h ξ)).im = 0 := by
  have hconj : starRingEnd ℂ (inner ℂ ξ (h ξ)) = inner ℂ ξ (h ξ) := by
    rw [inner_conj_symm, ← adj_inner_right, hh]
  have him := congrArg Complex.im hconj
  simp only [Complex.conj_im] at him
  linarith

lemma norm_selfAdjoint_add_I_smul_sq {h : Op} (hh : adj h = h) (t : ℝ) :
    ‖h + ((t : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ Ell2‖ ^ 2 ≤ ‖h‖ ^ 2 + t ^ 2 := by
  have hle : ‖h + ((t : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ Ell2‖ ≤
      Real.sqrt (‖h‖ ^ 2 + t ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (fun ξ => ?_)
    have hsq : ‖(h + ((t : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ Ell2) ξ‖ ^ 2 ≤
        (‖h‖ ^ 2 + t ^ 2) * ‖ξ‖ ^ 2 := by
      have happ : (h + ((t : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ Ell2) ξ =
          h ξ + ((t : ℂ) * Complex.I) • ξ := rfl
      rw [happ, norm_add_sq (𝕜 := ℂ)]
      have hre : (inner ℂ (h ξ) (((t : ℂ) * Complex.I) • ξ)).re = 0 := by
        rw [inner_smul_right]
        have h1 : inner ℂ (h ξ) ξ = inner ℂ ξ (h ξ) := by
          rw [← adj_inner_right, hh]
        rw [h1]
        simp [inner_selfAdjoint_im_zero hh ξ]
      rw [RCLike.re_to_complex, hre, mul_zero, add_zero, norm_smul, Complex.norm_mul,
        Complex.norm_real, Complex.norm_I, mul_one, mul_pow, Real.norm_eq_abs, sq_abs]
      have hbound : ‖h ξ‖ ^ 2 ≤ ‖h‖ ^ 2 * ‖ξ‖ ^ 2 := by
        calc ‖h ξ‖ ^ 2 ≤ (‖h‖ * ‖ξ‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (h.le_opNorm ξ) 2
          _ = ‖h‖ ^ 2 * ‖ξ‖ ^ 2 := mul_pow _ _ _
      nlinarith
    have h1 : ‖(h + ((t : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ Ell2) ξ‖ ≤
        Real.sqrt ((‖h‖ ^ 2 + t ^ 2) * ‖ξ‖ ^ 2) :=
      Real.le_sqrt_of_sq_le hsq
    rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg ξ)] at h1
  calc ‖h + ((t : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ Ell2‖ ^ 2
      ≤ (Real.sqrt (‖h‖ ^ 2 + t ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = ‖h‖ ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)

lemma state_selfAdjoint_im_zero {φ : Dual} (hφ : IsState φ) {h : Op} (hh : adj h = h) :
    (φ h).im = 0 := by
  have hbound : ∀ t : ℝ, 2 * (φ h).im * t ≤ ‖h‖ ^ 2 := by
    intro t
    let T := h + ((t : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ Ell2
    have hval : φ T = φ h + (t : ℂ) * Complex.I := by
      simp [T, hφ.1]
    have hnorm : ‖φ T‖ ^ 2 ≤ ‖h‖ ^ 2 + t ^ 2 := by
      calc ‖φ T‖ ^ 2 ≤ (‖φ‖ * ‖T‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (φ.le_opNorm T) 2
        _ ≤ (1 * ‖T‖) ^ 2 := by
            refine pow_le_pow_left₀ (by positivity) ?_ 2
            exact mul_le_mul_of_nonneg_right hφ.2 (norm_nonneg T)
        _ = ‖T‖ ^ 2 := by ring
        _ ≤ ‖h‖ ^ 2 + t ^ 2 := norm_selfAdjoint_add_I_smul_sq hh t
    rw [hval, Complex.sq_norm, Complex.normSq_apply] at hnorm
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero] at hnorm
    nlinarith [sq_nonneg (φ h).re, sq_nonneg (φ h).im]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hbound (-(‖h‖ ^ 2 + 1) / (2 * (-(φ h).im)))
    have hpos : 0 < 2 * (-(φ h).im) := by linarith
    have heq : 2 * (φ h).im * (-(‖h‖ ^ 2 + 1) / (2 * (-(φ h).im))) = ‖h‖ ^ 2 + 1 := by
      field_simp
    linarith
  · have := hbound ((‖h‖ ^ 2 + 1) / (2 * (φ h).im))
    have hpos : 0 < 2 * (φ h).im := by linarith
    have heq : 2 * (φ h).im * ((‖h‖ ^ 2 + 1) / (2 * (φ h).im)) = ‖h‖ ^ 2 + 1 := by
      field_simp
    linarith

lemma state_adj {φ : Dual} (hφ : IsState φ) (a : Op) :
    φ (adj a) = starRingEnd ℂ (φ a) := by
  let h₁ : Op := (1 / 2 : ℂ) • (a + adj a)
  let h₂ : Op := (-(Complex.I / 2)) • (a - adj a)
  have hh₁ : adj h₁ = h₁ := by
    simp only [h₁, adj_smul, adj_add, adj_adj]
    have hc : starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
      rw [map_div₀, map_one, map_ofNat]
    rw [hc, add_comm]
  have hh₂ : adj h₂ = h₂ := by
    simp only [h₂, adj_smul, adj_sub, adj_adj]
    have hc : starRingEnd ℂ (-(Complex.I / 2)) = Complex.I / 2 := by
      rw [map_neg, map_div₀, Complex.conj_I, map_ofNat, neg_div, neg_neg]
    rw [hc, ← neg_sub, smul_neg, ← neg_smul]
  have ha : a = h₁ + Complex.I • h₂ := by
    refine ContinuousLinearMap.ext fun ξ => ?_
    change a ξ = (1 / 2 : ℂ) • (a ξ + adj a ξ) + Complex.I • (-(Complex.I / 2) • (a ξ - adj a ξ))
    rw [smul_smul]
    have hI : Complex.I * -(Complex.I / 2) = (1 / 2 : ℂ) := by
      calc Complex.I * -(Complex.I / 2) = -(Complex.I * Complex.I) / 2 := by ring
        _ = 1 / 2 := by simp
    rw [hI]
    module
  have hadj : adj a = h₁ - Complex.I • h₂ := by
    have hstep : adj (h₁ + Complex.I • h₂) = adj h₁ + adj (Complex.I • h₂) := adj_add h₁ _
    rw [← ha] at hstep
    rw [hstep, hh₁, adj_smul, hh₂, Complex.conj_I, neg_smul, ← sub_eq_add_neg]
  have him1 : (φ h₁).im = 0 := state_selfAdjoint_im_zero hφ hh₁
  have him2 : (φ h₂).im = 0 := state_selfAdjoint_im_zero hφ hh₂
  have hφa : φ a = φ h₁ + Complex.I * φ h₂ := by
    rw [ha, φ.map_add, φ.map_smul Complex.I h₂, smul_eq_mul]
  have hφadj : φ (adj a) = φ h₁ - Complex.I * φ h₂ := by
    rw [hadj, φ.map_sub, φ.map_smul Complex.I h₂, smul_eq_mul]
  apply Complex.ext
  · rw [hφadj, hφa, Complex.conj_re]
    simp [him2]
  · rw [hφadj, hφa, Complex.conj_im]
    simp [him1, him2]

lemma positiveOp_norm_sq_le {q : Op} (hq : IsPositiveOp q) (ξ : Ell2) :
    ‖q ξ‖ ^ 2 ≤ ‖q‖ * (inner ℂ ξ (q ξ)).re := by
  have hquad : ∀ t : ℝ, 0 ≤ (inner ℂ (q ξ) (q (q ξ))).re + 2 * t * ‖q ξ‖ ^ 2 +
      t ^ 2 * (inner ℂ ξ (q ξ)).re := by
    intro t
    have h0 := hq.2 (q ξ + (t : ℂ) • ξ)
    have hexp : inner ℂ (q ξ + (t : ℂ) • ξ) (q (q ξ + (t : ℂ) • ξ)) =
        inner ℂ (q ξ) (q (q ξ)) + (t : ℂ) * inner ℂ (q ξ) (q ξ) +
        (t : ℂ) * inner ℂ ξ (q (q ξ)) + ((t ^ 2 : ℝ) : ℂ) * inner ℂ ξ (q ξ) := by
      rw [q.map_add, q.map_smul, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right]
      simp only [Complex.conj_ofReal, Complex.ofReal_pow]
      ring
    have hmid : inner ℂ ξ (q (q ξ)) = inner ℂ (q ξ) (q ξ) := by
      rw [← adj_inner_left, hq.1]
    have hself : inner ℂ (q ξ) (q ξ) = ((‖q ξ‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
    rw [hexp, hmid, hself] at h0
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero] at h0
    linarith
  have hB : (inner ℂ (q ξ) (q (q ξ))).re ≤ ‖q‖ * ‖q ξ‖ ^ 2 := by
    calc (inner ℂ (q ξ) (q (q ξ))).re ≤ ‖inner ℂ (q ξ) (q (q ξ))‖ := Complex.re_le_norm _
      _ ≤ ‖q ξ‖ * ‖q (q ξ)‖ := norm_inner_le_norm _ _
      _ ≤ ‖q ξ‖ * (‖q‖ * ‖q ξ‖) := mul_le_mul_of_nonneg_left (q.le_opNorm _) (norm_nonneg _)
      _ = ‖q‖ * ‖q ξ‖ ^ 2 := by ring
  by_cases hzero : ‖q ξ‖ = 0
  · rw [hzero, zero_pow (by norm_num)]
    exact mul_nonneg (norm_nonneg q) (hq.2 ξ)
  · have hpos : 0 < ‖q ξ‖ ^ 2 := pow_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)) 2
    by_cases hre0 : (inner ℂ ξ (q ξ)).re = 0
    · exfalso
      have := hquad (-((inner ℂ (q ξ) (q (q ξ))).re + 1) / (2 * ‖q ξ‖ ^ 2))
      rw [hre0, mul_zero, add_zero] at this
      have hne : 2 * ‖q ξ‖ ^ 2 ≠ 0 := by positivity
      have heq : 2 * (-((inner ℂ (q ξ) (q (q ξ))).re + 1) / (2 * ‖q ξ‖ ^ 2)) * ‖q ξ‖ ^ 2 =
          -((inner ℂ (q ξ) (q (q ξ))).re + 1) := by field_simp
      linarith
    · have hrepos : 0 < (inner ℂ ξ (q ξ)).re := lt_of_le_of_ne (hq.2 ξ) (Ne.symm hre0)
      have hmin := hquad (-(‖q ξ‖ ^ 2 / (inner ℂ ξ (q ξ)).re))
      have hdisc : ‖q ξ‖ ^ 4 ≤ (inner ℂ (q ξ) (q (q ξ))).re * (inner ℂ ξ (q ξ)).re := by
        have hne : (inner ℂ ξ (q ξ)).re ≠ 0 := hrepos.ne'
        have hmul := mul_nonneg hmin hrepos.le
        have halg : ((inner ℂ (q ξ) (q (q ξ))).re +
            2 * -(‖q ξ‖ ^ 2 / (inner ℂ ξ (q ξ)).re) * ‖q ξ‖ ^ 2 +
            (-(‖q ξ‖ ^ 2 / (inner ℂ ξ (q ξ)).re)) ^ 2 * (inner ℂ ξ (q ξ)).re) *
            (inner ℂ ξ (q ξ)).re =
            (inner ℂ (q ξ) (q (q ξ))).re * (inner ℂ ξ (q ξ)).re - ‖q ξ‖ ^ 4 := by
          field_simp; ring
        linarith
      have hstep : ‖q ξ‖ ^ 2 * ‖q ξ‖ ^ 2 ≤ (‖q‖ * (inner ℂ ξ (q ξ)).re) * ‖q ξ‖ ^ 2 := by
        calc ‖q ξ‖ ^ 2 * ‖q ξ‖ ^ 2 = ‖q ξ‖ ^ 4 := by ring
          _ ≤ (inner ℂ (q ξ) (q (q ξ))).re * (inner ℂ ξ (q ξ)).re := hdisc
          _ ≤ (‖q‖ * ‖q ξ‖ ^ 2) * (inner ℂ ξ (q ξ)).re :=
              mul_le_mul_of_nonneg_right hB hrepos.le
          _ = (‖q‖ * (inner ℂ ξ (q ξ)).re) * ‖q ξ‖ ^ 2 := by ring
      exact le_of_mul_le_mul_right hstep hpos

lemma positiveOp_norm_sub_le {q : Op} (hq : IsPositiveOp q) :
    ‖(‖q‖ : ℂ) • ContinuousLinearMap.id ℂ Ell2 - q‖ ≤ ‖q‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg q) (fun ξ => ?_)
  have hsq : ‖((‖q‖ : ℂ) • ContinuousLinearMap.id ℂ Ell2 - q) ξ‖ ^ 2 ≤ (‖q‖ * ‖ξ‖) ^ 2 := by
    have happ : ((‖q‖ : ℂ) • ContinuousLinearMap.id ℂ Ell2 - q) ξ = (‖q‖ : ℂ) • ξ - q ξ := rfl
    rw [happ, norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, inner_smul_left]
    simp only [Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg q),
      mul_pow]
    have h1 := positiveOp_norm_sq_le hq ξ
    have h2 := hq.2 ξ
    nlinarith [norm_nonneg q]
  have := Real.le_sqrt_of_sq_le hsq
  rwa [Real.sqrt_sq (mul_nonneg (norm_nonneg q) (norm_nonneg ξ))] at this

lemma state_positive_nonneg {φ : Dual} (hφ : IsState φ) {q : Op} (hq : IsPositiveOp q) :
    0 ≤ (φ q).re := by
  have hdiff : ‖φ ((‖q‖ : ℂ) • ContinuousLinearMap.id ℂ Ell2 - q)‖ ≤ ‖q‖ := by
    calc ‖φ ((‖q‖ : ℂ) • ContinuousLinearMap.id ℂ Ell2 - q)‖
        ≤ ‖φ‖ * ‖(‖q‖ : ℂ) • ContinuousLinearMap.id ℂ Ell2 - q‖ := φ.le_opNorm _
      _ ≤ 1 * ‖q‖ := mul_le_mul hφ.2 (positiveOp_norm_sub_le hq) (norm_nonneg _) zero_le_one
      _ = ‖q‖ := one_mul _
  have hval : φ ((‖q‖ : ℂ) • ContinuousLinearMap.id ℂ Ell2 - q) = (‖q‖ : ℂ) - φ q := by
    simp [hφ.1]
  rw [hval] at hdiff
  have hre : ((‖q‖ : ℂ) - φ q).re ≤ ‖q‖ := (Complex.re_le_norm _).trans hdiff
  simp only [Complex.sub_re, Complex.ofReal_re] at hre
  linarith

lemma isPositiveOp_adj_comp (a : Op) : IsPositiveOp ((adj a).comp a) := by
  refine ⟨by rw [adj_comp, adj_adj], fun ξ => ?_⟩
  simp only [ContinuousLinearMap.comp_apply, adj_inner_right]
  rw [inner_self_eq_norm_sq_to_K]
  exact_mod_cast sq_nonneg ‖a ξ‖

lemma state_adj_comp_nonneg {φ : Dual} (hφ : IsState φ) (a : Op) :
    0 ≤ (φ ((adj a).comp a)).re :=
  state_positive_nonneg hφ (isPositiveOp_adj_comp a)

lemma state_adj_comp_im_zero {φ : Dual} (hφ : IsState φ) (a : Op) :
    (φ ((adj a).comp a)).im = 0 :=
  state_selfAdjoint_im_zero hφ (isPositiveOp_adj_comp a).1

lemma state_cauchy_schwarz {φ : Dual} (hφ : IsState φ) (a b : Op) :
    ‖φ ((adj a).comp b)‖ ^ 2 ≤
      (φ ((adj a).comp a)).re * (φ ((adj b).comp b)).re := by
  have hquad : ∀ z : ℂ, 0 ≤ (φ ((adj a).comp a)).re +
      2 * (z * φ ((adj a).comp b)).re + ‖z‖ ^ 2 * (φ ((adj b).comp b)).re := by
    intro z
    have h0 := state_adj_comp_nonneg hφ (a + z • b)
    have hexp : (adj (a + z • b)).comp (a + z • b) =
        (adj a).comp a + z • ((adj a).comp b) +
        (starRingEnd ℂ z) • ((adj b).comp a) +
        ((starRingEnd ℂ z) * z) • ((adj b).comp b) := by
      refine ContinuousLinearMap.ext fun ξ => ?_
      rw [adj_add, adj_smul]
      change adj a (a ξ + z • b ξ) + (starRingEnd ℂ z) • adj b (a ξ + z • b ξ) =
        adj a (a ξ) + z • adj a (b ξ) + (starRingEnd ℂ z) • adj b (a ξ) +
        ((starRingEnd ℂ z) * z) • adj b (b ξ)
      rw [map_add, map_smul, map_add, map_smul]
      module
    rw [hexp, φ.map_add, φ.map_add, φ.map_add, φ.map_smul, φ.map_smul, φ.map_smul] at h0
    have hsym : φ ((adj b).comp a) = starRingEnd ℂ (φ ((adj a).comp b)) := by
      have h := state_adj hφ ((adj a).comp b)
      rw [adj_comp, adj_adj] at h
      exact h
    rw [hsym] at h0
    have hconj_re : ((starRingEnd ℂ z) * starRingEnd ℂ (φ ((adj a).comp b))).re =
        (z * φ ((adj a).comp b)).re := by
      rw [← map_mul, Complex.conj_re]
    have hzz : (starRingEnd ℂ z) * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, hzz] at h0
    simp only [Complex.add_re] at h0
    rw [hconj_re] at h0
    have hmul_re : (((‖z‖ ^ 2 : ℝ) : ℂ) * φ ((adj b).comp b)).re =
        ‖z‖ ^ 2 * (φ ((adj b).comp b)).re := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hmul_re] at h0
    linarith
  set w := φ ((adj a).comp b)
  set A := (φ ((adj a).comp a)).re
  set B := (φ ((adj b).comp b)).re
  have hA : 0 ≤ A := state_adj_comp_nonneg hφ a
  have hB : 0 ≤ B := state_adj_comp_nonneg hφ b
  by_cases hw : w = 0
  · simp [hw, mul_nonneg hA hB]
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hreal_quad : ∀ t : ℝ, 0 ≤ A + 2 * t * ‖w‖ + t ^ 2 * B := by
      intro t
      let z : ℂ := ((t / ‖w‖ : ℝ) : ℂ) * starRingEnd ℂ w
      have hz_norm : ‖z‖ ^ 2 = t ^ 2 := by
        simp only [z, Complex.norm_mul, Complex.norm_real, Complex.norm_conj,
          Real.norm_eq_abs, abs_div, abs_of_pos hw_pos]
        rw [div_mul_cancel₀ _ hw_pos.ne', sq_abs]
      have hzw : (z * w).re = t * ‖w‖ := by
        have h1 : z * w = ((t / ‖w‖ : ℝ) : ℂ) * (starRingEnd ℂ w * w) := by ring
        rw [h1, mul_comm (starRingEnd ℂ w) w, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        norm_cast
        field_simp
      have := hquad z
      rw [hz_norm, hzw] at this
      linarith
    by_cases hB0 : B = 0
    · exfalso
      have := hreal_quad (-(A + 1) / (2 * ‖w‖))
      rw [hB0, mul_zero, add_zero] at this
      have heq : 2 * (-(A + 1) / (2 * ‖w‖)) * ‖w‖ = -(A + 1) := by field_simp
      linarith
    · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      have := hreal_quad (-(‖w‖ / B))
      have hmul := mul_nonneg this hBpos.le
      have halg : (A + 2 * -(‖w‖ / B) * ‖w‖ + (-(‖w‖ / B)) ^ 2 * B) * B = A * B - ‖w‖ ^ 2 := by
        field_simp; ring
      linarith

lemma state_mul_le {φ : Dual} (hφ : IsState φ) (a b : Op) :
    (φ ((adj (a.comp b)).comp (a.comp b))).re ≤ ‖a‖ ^ 2 * (φ ((adj b).comp b)).re := by
  let mid : Op := ((‖a‖ ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ Ell2 - (adj a).comp a
  let q : Op := ((adj b).comp mid).comp b
  have hmid_adj : adj mid = mid := by
    simp only [mid, adj_sub, adj_smul, adj_id, adj_comp, adj_adj, Complex.conj_ofReal]
  have hq : IsPositiveOp q := by
    refine ⟨?_, fun ξ => ?_⟩
    · simp only [q, adj_comp, hmid_adj, adj_adj]
      exact ContinuousLinearMap.ext fun ξ => rfl
    · change 0 ≤ (inner ℂ ξ (adj b (mid (b ξ)))).re
      rw [adj_inner_right]
      change 0 ≤ (inner ℂ (b ξ) (((‖a‖ ^ 2 : ℝ) : ℂ) • b ξ - adj a (a (b ξ)))).re
      rw [inner_sub_right, inner_smul_right, adj_inner_right, inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K]
      have hre : (((‖a‖ ^ 2 : ℝ) : ℂ) * ((‖b ξ‖ : ℂ) ^ 2) - ((‖a (b ξ)‖ : ℂ) ^ 2)).re =
          ‖a‖ ^ 2 * ‖b ξ‖ ^ 2 - ‖a (b ξ)‖ ^ 2 := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
          Complex.ofReal_re]
      change 0 ≤ (((‖a‖ ^ 2 : ℝ) : ℂ) * ((‖b ξ‖ : ℂ) ^ 2) - ((‖a (b ξ)‖ : ℂ) ^ 2)).re
      rw [hre]
      have hle : ‖a (b ξ)‖ ≤ ‖a‖ * ‖b ξ‖ := a.le_opNorm (b ξ)
      have hsq : ‖a (b ξ)‖ ^ 2 ≤ (‖a‖ * ‖b ξ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
      rw [mul_pow] at hsq
      linarith
  have hpos := state_positive_nonneg hφ hq
  have hq_eq : q = ((‖a‖ ^ 2 : ℝ) : ℂ) • ((adj b).comp b) -
      (adj (a.comp b)).comp (a.comp b) := by
    refine ContinuousLinearMap.ext fun ξ => ?_
    rw [adj_comp]
    change adj b (((‖a‖ ^ 2 : ℝ) : ℂ) • b ξ - adj a (a (b ξ))) =
      ((‖a‖ ^ 2 : ℝ) : ℂ) • adj b (b ξ) - adj b (adj a (a (b ξ)))
    rw [map_sub, map_smul]
  rw [hq_eq, φ.map_sub, φ.map_smul, smul_eq_mul] at hpos
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hpos
  linarith

/-! ### Diagonal Subalgebra and Pure States Extending Ultrafilters -/

lemma memℓp_diagMul (x : EllInf) (ξ : Ell2) :
    Memℓp (fun n : ℕ => x n * ξ n) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  have hξ := (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mp ξ.2
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (hξ.mul_left (‖x‖ ^ (2 : ℝ)))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Complex.norm_mul]
  rw [mul_pow]
  have hx : ‖x n‖ ≤ ‖x‖ := lp.norm_apply_le_norm (by simp) x n
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx 2) (sq_nonneg _)

noncomputable def diagApply (x : EllInf) (ξ : Ell2) : Ell2 :=
  ⟨fun n => x n * ξ n, memℓp_diagMul x ξ⟩

lemma norm_diagApply_le (x : EllInf) (ξ : Ell2) :
    ‖diagApply x ξ‖ ≤ ‖x‖ * ‖ξ‖ := by
  have hξ := (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mp ξ.2
  have hd := (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mp (memℓp_diagMul x ξ)
  have hsq : ‖diagApply x ξ‖ ^ 2 ≤ (‖x‖ * ‖ξ‖) ^ 2 := by
    have hrpow2 : ∀ s : ℝ, 0 ≤ s → (s ^ ((1 : ℝ) / 2)) ^ 2 = s := fun s hs => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs]; norm_num
    rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal),
      lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [mul_pow, hrpow2 _ (tsum_nonneg fun _ => sq_nonneg _),
      hrpow2 _ (tsum_nonneg fun _ => sq_nonneg _)]
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n => ?_) ?_ ?_
    · change ‖x n * ξ n‖ ^ 2 ≤ ‖x‖ ^ 2 * ‖ξ n‖ ^ 2
      rw [Complex.norm_mul, mul_pow]
      have hx : ‖x n‖ ≤ ‖x‖ := lp.norm_apply_le_norm (by simp) x n
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx 2) (sq_nonneg _)
    · simpa [diagApply, ENNReal.toReal_ofNat, Real.rpow_two, Complex.norm_mul] using hd
    · simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hξ.mul_left (‖x‖ ^ 2)
  have := Real.le_sqrt_of_sq_le hsq
  rwa [Real.sqrt_sq (mul_nonneg (norm_nonneg x) (norm_nonneg ξ))] at this

noncomputable def diagOp (x : EllInf) : Op :=
  LinearMap.mkContinuous
    { toFun := diagApply x
      map_add' := fun ξ η => by
        refine lp.ext (funext fun n => ?_)
        change x n * (ξ n + η n) = x n * ξ n + x n * η n
        ring
      map_smul' := fun c ξ => by
        refine lp.ext (funext fun n => ?_)
        change x n * (c * ξ n) = c * (x n * ξ n)
        ring }
    ‖x‖
    (norm_diagApply_le x)

lemma diagOp_apply (x : EllInf) (ξ : Ell2) (n : ℕ) : (diagOp x ξ) n = x n * ξ n := rfl

lemma norm_diagOp (x : EllInf) : ‖diagOp x‖ = ‖x‖ := by
  apply le_antisymm
  · exact LinearMap.mkContinuous_norm_le _ (norm_nonneg x) _
  · refine lp.norm_le_of_forall_le (norm_nonneg (diagOp x)) (fun n => ?_)
    let en : Ell2 := lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ)
    have hen_norm : ‖en‖ = 1 := by simp [en, lp.norm_single]
    have hval : diagOp x en = lp.single (E := fun _ : ℕ => ℂ) 2 n (x n) := by
      refine lp.ext (funext fun m => ?_)
      by_cases hmn : m = n
      · subst hmn; simp [diagOp_apply, en, lp.single_apply]
      · simp [diagOp_apply, en, lp.single_apply, hmn]
    calc ‖x n‖ = ‖lp.single (E := fun _ : ℕ => ℂ) 2 n (x n)‖ := by simp [lp.norm_single]
      _ = ‖diagOp x en‖ := by rw [← hval]
      _ ≤ ‖diagOp x‖ * ‖en‖ := (diagOp x).le_opNorm en
      _ = ‖diagOp x‖ := by rw [hen_norm, mul_one]

noncomputable def diagOpLM : EllInf →ₗ[ℂ] Op where
  toFun := diagOp
  map_add' x y := ContinuousLinearMap.ext fun ξ => lp.ext (funext fun n => by
    change (x n + y n) * ξ n = x n * ξ n + y n * ξ n; ring)
  map_smul' c x := ContinuousLinearMap.ext fun ξ => lp.ext (funext fun n => by
    change (c * x n) * ξ n = c * (x n * ξ n); ring)

noncomputable def diagSubspace : Subspace ℂ Op := LinearMap.range diagOpLM

lemma diagOp_injective : Function.Injective diagOp := by
  intro x y h
  have : ‖x - y‖ = 0 := by
    rw [← norm_diagOp]
    have hsub : diagOp (x - y) = diagOp x - diagOp y := diagOpLM.map_sub x y
    rw [hsub, h, sub_self, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

open Classical in
noncomputable def indEllInf (E : Set ℕ) : EllInf :=
  ⟨fun n => if n ∈ E then (1 : ℂ) else 0, by
    refine memℓp_infty ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    split_ifs <;> simp⟩

lemma indEllInf_apply (E : Set ℕ) (n : ℕ) [Decidable (n ∈ E)] :
    indEllInf E n = if n ∈ E then (1 : ℂ) else 0 := by
  by_cases h : n ∈ E
  · simp [indEllInf, h]
  · simp [indEllInf, h]

lemma ell2_inner_eq_tsum (ξ η : Ell2) :
    inner ℂ ξ η = ∑' n : ℕ, inner ℂ (ξ n) (η n) :=
  lp.inner_eq_tsum ξ η

lemma diagOp_ind_positive (E : Set ℕ) : IsPositiveOp (diagOp (indEllInf E)) := by
  classical
  have hadj : adj (diagOp (indEllInf E)) = diagOp (indEllInf E) := by
    refine ContinuousLinearMap.ext fun ξ => ?_
    refine ext_inner_right ℂ fun η => ?_
    rw [adj_inner_left, ell2_inner_eq_tsum, ell2_inner_eq_tsum]
    congr 1; funext n
    simp only [diagOp_apply, indEllInf_apply, RCLike.inner_apply]
    split_ifs <;> simp
  refine ⟨hadj, fun ξ => ?_⟩
  rw [ell2_inner_eq_tsum]
  have hsum : Summable (fun n : ℕ => inner ℂ (ξ n) ((diagOp (indEllInf E) ξ) n)) :=
    lp.hasSum_inner ξ (diagOp (indEllInf E) ξ) |>.summable
  rw [Complex.re_tsum hsum]
  refine tsum_nonneg fun n => ?_
  simp only [diagOp_apply, indEllInf_apply, RCLike.inner_apply]
  split_ifs
  · simp [Complex.mul_conj, Complex.normSq_nonneg]
  · simp

lemma diagOp_one : diagOp (indEllInf Set.univ) = ContinuousLinearMap.id ℂ Ell2 :=
  ContinuousLinearMap.ext fun ξ => lp.ext (funext fun n => by
    classical simp [diagOp_apply, indEllInf_apply])

lemma diagOp_compl (E : Set ℕ) :
    ContinuousLinearMap.id ℂ Ell2 - diagOp (indEllInf E) = diagOp (indEllInf Eᶜ) :=
  ContinuousLinearMap.ext fun ξ => lp.ext (funext fun n => by
    classical
    change ξ n - (indEllInf E n) * ξ n = (indEllInf Eᶜ n) * ξ n
    simp only [indEllInf_apply, Set.mem_compl_iff]
    split_ifs <;> ring)

lemma chiU_exists (U : Ultrafilter ℕ) (x : EllInf) :
    ∃ z ∈ Metric.closedBall (0 : ℂ) ‖x‖,
      Tendsto (fun n => x n) (U : Filter ℕ) (𝓝 z) := by
  have hle : (↑(U.map (fun n => x n)) : Filter ℂ) ≤ Filter.principal (Metric.closedBall 0 ‖x‖) := by
    rw [Filter.le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
    refine Filter.mem_of_superset Filter.univ_mem fun n _ => ?_
    change x n ∈ Metric.closedBall (0 : ℂ) ‖x‖
    rw [Metric.mem_closedBall, dist_zero_right]
    exact lp.norm_apply_le_norm (by simp) x n
  exact (isCompact_closedBall (0 : ℂ) ‖x‖).ultrafilter_le_nhds (U.map (fun n => x n)) hle

noncomputable def chiU (U : Ultrafilter ℕ) (x : EllInf) : ℂ :=
  Classical.choose (chiU_exists U x)

lemma chiU_tendsto (U : Ultrafilter ℕ) (x : EllInf) :
    Tendsto (fun n => x n) (U : Filter ℕ) (𝓝 (chiU U x)) :=
  (Classical.choose_spec (chiU_exists U x)).2

lemma norm_chiU_le (U : Ultrafilter ℕ) (x : EllInf) : ‖chiU U x‖ ≤ ‖x‖ := by
  have h := (Classical.choose_spec (chiU_exists U x)).1
  rwa [Metric.mem_closedBall, dist_zero_right] at h

lemma chiU_add (U : Ultrafilter ℕ) (x y : EllInf) :
    chiU U (x + y) = chiU U x + chiU U y :=
  tendsto_nhds_unique (chiU_tendsto U (x + y)) ((chiU_tendsto U x).add (chiU_tendsto U y))

lemma chiU_smul (U : Ultrafilter ℕ) (c : ℂ) (x : EllInf) :
    chiU U (c • x) = c * chiU U x :=
  tendsto_nhds_unique (chiU_tendsto U (c • x)) ((chiU_tendsto U x).const_mul c)

lemma chiU_ind (U : Ultrafilter ℕ) (E : Set ℕ) [Decidable (E ∈ U)] :
    chiU U (indEllInf E) = if E ∈ U then 1 else 0 := by
  classical
  have ht := chiU_tendsto U (indEllInf E)
  by_cases hE : E ∈ U
  · simp only [hE, ↓reduceIte]
    have hconst : Tendsto (fun n => indEllInf E n) (U : Filter ℕ) (𝓝 (1 : ℂ)) := by
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [hE] with n hn
      simp [indEllInf_apply, hn]
    exact tendsto_nhds_unique ht hconst
  · simp only [hE, ↓reduceIte]
    have hEc : Eᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr hE
    have hconst : Tendsto (fun n => indEllInf E n) (U : Filter ℕ) (𝓝 (0 : ℂ)) := by
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [hEc] with n hn
      have hnot : n ∉ E := hn
      simp [indEllInf_apply, hnot]
    exact tendsto_nhds_unique ht hconst

lemma ellInf_sum_apply (s : Finset ℕ) (f : ℕ → EllInf) (n : ℕ) :
    (∑ k ∈ s, f k) n = ∑ k ∈ s, f k n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, lp.coeFn_add, Pi.add_apply, ih]

lemma real_approx_by_indicators (f : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hf : ∀ n, |f n| ≤ M)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (K : ℕ) (c : ℕ → ℝ) (E : ℕ → Set ℕ),
      ∀ n, |f n - ∑ k ∈ Finset.range K, c k * Set.indicator (E k) (fun _ => (1 : ℝ)) n| ≤ δ := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * M + 1) / δ)
  let K : ℕ := N + 1
  have hK_pos : (0 : ℝ) < K := by positivity
  let step : ℝ := (2 * M + 1) / K
  have hstep_pos : 0 < step := by positivity
  have hstep_le : step ≤ δ := by
    have h1 : (2 * M + 1) / δ < (K : ℝ) := lt_trans hN (by exact_mod_cast Nat.lt_succ_self N)
    have h2 : 2 * M + 1 < K * δ := (div_lt_iff₀ hδ).mp h1
    exact ((div_le_iff₀ hK_pos).mpr (by linarith)).trans (le_refl _)
  let c : ℕ → ℝ := fun k => -M + (k : ℝ) * step
  let E : ℕ → Set ℕ := fun k => {n : ℕ | c k ≤ f n ∧ f n < c (k + 1)}
  refine ⟨K, c, E, fun n => ?_⟩
  have hfn_lo : -M ≤ f n := (abs_le.mp (hf n)).1
  have hfn_hi : f n ≤ M := (abs_le.mp (hf n)).2
  have hshift_nonneg : 0 ≤ (f n + M) / step := div_nonneg (by linarith) hstep_pos.le
  have hshift_lt : (f n + M) / step < (K : ℝ) := by
    rw [div_lt_iff₀ hstep_pos]
    have hKs : (K : ℝ) * step = 2 * M + 1 := by
      simp only [step]; field_simp
    linarith
  let k₀ : ℕ := Nat.floor ((f n + M) / step)
  have hk₀_lt : k₀ < K := (Nat.floor_lt hshift_nonneg).mpr hshift_lt
  have hk₀_mem : k₀ ∈ Finset.range K := Finset.mem_range.mpr hk₀_lt
  have hk₀_lo : c k₀ ≤ f n := by
    have h1 : (k₀ : ℝ) ≤ (f n + M) / step := Nat.floor_le hshift_nonneg
    have h2 : (k₀ : ℝ) * step ≤ f n + M := (le_div_iff₀ hstep_pos).mp h1
    simp only [c]; linarith
  have hk₀_hi : f n < c (k₀ + 1) := by
    have h1 : (f n + M) / step < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : f n + M < ((k₀ : ℝ) + 1) * step := (div_lt_iff₀ hstep_pos).mp h1
    simp only [c, Nat.cast_add, Nat.cast_one]; linarith
  have hn_in : n ∈ E k₀ := ⟨hk₀_lo, hk₀_hi⟩
  have hsum_eq : ∑ k ∈ Finset.range K, c k * Set.indicator (E k) (fun _ => (1 : ℝ)) n = c k₀ := by
    rw [Finset.sum_eq_single k₀]
    · simp [Set.indicator_of_mem hn_in]
    · intro k _ hkne
      have hnot : n ∉ E k := by
        rintro ⟨hlo, hhi⟩
        rcases lt_or_gt_of_ne hkne with hlt | hgt
        · have hle : (k + 1 : ℕ) ≤ k₀ := hlt
          have hck : c (k + 1) ≤ c k₀ := by
            simp only [c]
            have : ((k + 1 : ℕ) : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hle
            nlinarith
          linarith
        · have hle : (k₀ + 1 : ℕ) ≤ k := hgt
          have hck : c (k₀ + 1) ≤ c k := by
            simp only [c]
            have : ((k₀ + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
            nlinarith
          linarith
      simp [Set.indicator_of_notMem hnot]
    · intro habs; exact absurd hk₀_mem habs
  rw [hsum_eq, abs_of_nonneg (by linarith)]
  have hdiff : c (k₀ + 1) - c k₀ = step := by
    simp only [c, Nat.cast_add, Nat.cast_one]; ring
  linarith

lemma eq_on_diagOp_of_eq_on_ind {ψ₁ ψ₂ : Dual}
    (h : ∀ E : Set ℕ, ψ₁ (diagOp (indEllInf E)) = ψ₂ (diagOp (indEllInf E)))
    (x : EllInf) : ψ₁ (diagOp x) = ψ₂ (diagOp x) := by
  classical
  apply eq_of_sub_eq_zero
  rw [← norm_eq_zero]
  apply le_antisymm _ (norm_nonneg _)
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  rw [zero_add]
  let C : ℝ := ‖ψ₁‖ + ‖ψ₂‖ + 1
  have hC_pos : 0 < C := by positivity
  let δ : ℝ := ε / (2 * C)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hre_bd : ∀ n, |(x n).re| ≤ ‖x‖ := fun n =>
    (Complex.abs_re_le_norm (x n)).trans (lp.norm_apply_le_norm (by simp) x n)
  have him_bd : ∀ n, |(x n).im| ≤ ‖x‖ := fun n =>
    (Complex.abs_im_le_norm (x n)).trans (lp.norm_apply_le_norm (by simp) x n)
  obtain ⟨K₁, c₁, E₁, h1⟩ :=
    real_approx_by_indicators (fun n => (x n).re) ‖x‖ (norm_nonneg x) hre_bd δ hδ
  obtain ⟨K₂, c₂, E₂, h2⟩ :=
    real_approx_by_indicators (fun n => (x n).im) ‖x‖ (norm_nonneg x) him_bd δ hδ
  let g : EllInf :=
    (∑ k ∈ Finset.range K₁, (c₁ k : ℂ) • indEllInf (E₁ k)) +
    (∑ k ∈ Finset.range K₂, ((c₂ k : ℂ) * Complex.I) • indEllInf (E₂ k))
  have hψ_eq : ψ₁ (diagOp g) = ψ₂ (diagOp g) := by
    have hd : diagOp g =
        (∑ k ∈ Finset.range K₁, (c₁ k : ℂ) • diagOp (indEllInf (E₁ k))) +
        (∑ k ∈ Finset.range K₂, ((c₂ k : ℂ) * Complex.I) • diagOp (indEllInf (E₂ k))) := by
      change diagOpLM g = _
      simp only [g, map_add, map_sum, map_smul]; rfl
    rw [hd, ψ₁.map_add, ψ₂.map_add, map_sum, map_sum, map_sum, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [ψ₁.map_smul, ψ₂.map_smul, h (E₁ k)]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [ψ₁.map_smul, ψ₂.map_smul, h (E₂ k)]
  have hnorm_sub : ‖x - g‖ ≤ 2 * δ := by
    refine lp.norm_le_of_forall_le (by positivity) fun n => ?_
    have hgre : (g n).re =
        ∑ k ∈ Finset.range K₁, c₁ k * Set.indicator (E₁ k) (fun _ => (1 : ℝ)) n := by
      simp only [g, lp.coeFn_add, Pi.add_apply, Complex.add_re, ellInf_sum_apply, Complex.re_sum]
      have hzero : ∑ k ∈ Finset.range K₂,
          ((((c₂ k : ℂ) * Complex.I) • indEllInf (E₂ k)) n).re = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        change (((c₂ k : ℂ) * Complex.I) * indEllInf (E₂ k) n).re = 0
        rw [indEllInf_apply]; split_ifs <;> simp
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      change ((c₁ k : ℂ) * indEllInf (E₁ k) n).re = _
      rw [indEllInf_apply, Set.indicator_apply]
      split_ifs <;> simp
    have hgim : (g n).im =
        ∑ k ∈ Finset.range K₂, c₂ k * Set.indicator (E₂ k) (fun _ => (1 : ℝ)) n := by
      simp only [g, lp.coeFn_add, Pi.add_apply, Complex.add_im, ellInf_sum_apply, Complex.im_sum]
      have hzero : ∑ k ∈ Finset.range K₁, (((c₁ k : ℂ) • indEllInf (E₁ k)) n).im = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        change ((c₁ k : ℂ) * indEllInf (E₁ k) n).im = 0
        rw [indEllInf_apply]; split_ifs <;> simp
      rw [hzero, zero_add]
      refine Finset.sum_congr rfl fun k _ => ?_
      change (((c₂ k : ℂ) * Complex.I) * indEllInf (E₂ k) n).im = _
      rw [indEllInf_apply, Set.indicator_apply]
      split_ifs <;> simp
    have hsub_n : (x - g) n = x n - g n := rfl
    rw [hsub_n]
    calc ‖x n - g n‖ ≤ |(x n - g n).re| + |(x n - g n).im| := Complex.norm_le_abs_re_add_abs_im _
      _ = |(x n).re - (g n).re| + |(x n).im - (g n).im| := by simp
      _ ≤ δ + δ := add_le_add (hgre ▸ h1 n) (hgim ▸ h2 n)
      _ = 2 * δ := by ring
  calc ‖ψ₁ (diagOp x) - ψ₂ (diagOp x)‖
      = ‖ψ₁ (diagOp (x - g)) - ψ₂ (diagOp (x - g))‖ := by
          have hd : diagOp (x - g) = diagOp x - diagOp g := diagOpLM.map_sub x g
          rw [hd, ψ₁.map_sub, ψ₂.map_sub, hψ_eq]
          congr 1; ring
    _ ≤ ‖ψ₁ (diagOp (x - g))‖ + ‖ψ₂ (diagOp (x - g))‖ := norm_sub_le _ _
    _ ≤ ‖ψ₁‖ * ‖diagOp (x - g)‖ + ‖ψ₂‖ * ‖diagOp (x - g)‖ :=
        add_le_add (ψ₁.le_opNorm _) (ψ₂.le_opNorm _)
    _ = (‖ψ₁‖ + ‖ψ₂‖) * ‖x - g‖ := by rw [norm_diagOp]; ring
    _ ≤ C * (2 * δ) := by
        calc (‖ψ₁‖ + ‖ψ₂‖) * ‖x - g‖ ≤ C * ‖x - g‖ :=
              mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg _)
          _ ≤ C * (2 * δ) := mul_le_mul_of_nonneg_left hnorm_sub hC_pos.le
    _ = ε := by dsimp [δ]; field_simp

noncomputable def chiSub (U : Ultrafilter ℕ) : StrongDual ℂ diagSubspace :=
  LinearMap.mkContinuous
    { toFun := fun d => chiU U (Classical.choose d.2)
      map_add' := fun d₁ d₂ => by
        have h1 : diagOp (Classical.choose d₁.2) = d₁.1 := Classical.choose_spec d₁.2
        have h2 : diagOp (Classical.choose d₂.2) = d₂.1 := Classical.choose_spec d₂.2
        have h12 : diagOp (Classical.choose (d₁ + d₂).2) = (d₁ + d₂).1 :=
          Classical.choose_spec (d₁ + d₂).2
        have heq : Classical.choose (d₁ + d₂).2 =
            Classical.choose d₁.2 + Classical.choose d₂.2 := by
          apply diagOp_injective
          change diagOp _ = diagOpLM (_ + _)
          rw [map_add, h12]; exact (congrArg₂ (· + ·) h1 h2).symm
        rw [heq, chiU_add]
      map_smul' := fun c d => by
        have h1 : diagOp (Classical.choose d.2) = d.1 := Classical.choose_spec d.2
        have h2 : diagOp (Classical.choose (c • d).2) = (c • d).1 :=
          Classical.choose_spec (c • d).2
        have heq : Classical.choose (c • d).2 = c • Classical.choose d.2 := by
          apply diagOp_injective
          change diagOp _ = diagOpLM (c • _)
          rw [map_smul, h2]; exact (congrArg (c • ·) h1).symm
        rw [heq, chiU_smul]; rfl }
    1
    (fun d => by
      rw [one_mul]
      have h1 : diagOp (Classical.choose d.2) = d.1 := Classical.choose_spec d.2
      calc ‖chiU U (Classical.choose d.2)‖ ≤ ‖Classical.choose d.2‖ := norm_chiU_le U _
        _ = ‖diagOp (Classical.choose d.2)‖ := (norm_diagOp _).symm
        _ = ‖d‖ := by rw [h1]; rfl)

lemma chiSub_apply_diagOp (U : Ultrafilter ℕ) (x : EllInf) :
    chiSub U ⟨diagOp x, ⟨x, rfl⟩⟩ = chiU U x := by
  change chiU U (Classical.choose (⟨x, rfl⟩ : diagOp x ∈ diagSubspace)) = chiU U x
  congr 1
  exact diagOp_injective (Classical.choose_spec (⟨x, rfl⟩ : diagOp x ∈ diagSubspace))

lemma isCompact_weakDual_slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} (f : ι → E) (c : ι → ℂ) :
    IsCompact {φ : WeakDual ℂ E | ‖WeakDual.toStrongDual φ‖ ≤ 1 ∧ ∀ i, φ (f i) = c i} := by
  have hK_eq : {φ : WeakDual ℂ E | ‖WeakDual.toStrongDual φ‖ ≤ 1 ∧ ∀ i, φ (f i) = c i} =
      (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ E) 1) ∩
      ⋂ i : ι, {φ : WeakDual ℂ E | φ (f i) = c i} := by
    ext φ
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq,
      mem_closedBall_zero_iff]
  rw [hK_eq]
  refine (WeakDual.isCompact_closedBall (𝕜 := ℂ) (E := E) 0 1).inter_right
    (isClosed_iInter fun i => isClosed_eq (WeakDual.eval_continuous (f i)) continuous_const)

lemma exists_pure_state_extending (U : Ultrafilter ℕ) :
    ∃ φ : Dual, IsPureState φ ∧ ∀ x : EllInf, φ (diagOp x) = chiU U x := by
  classical
  let K : Set (WeakDual ℂ Op) :=
    {φ | ‖WeakDual.toStrongDual φ‖ ≤ 1 ∧ ∀ x : EllInf, φ (diagOp x) = chiU U x}
  have hK_nonempty : K.Nonempty := by
    obtain ⟨g, hg_ext, hg_norm⟩ := exists_extension_norm_eq diagSubspace (chiSub U)
    have hnorm_le : ‖g‖ ≤ 1 := by
      rw [hg_norm]
      exact LinearMap.mkContinuous_norm_le _ zero_le_one _
    refine ⟨WeakDual.toStrongDual.symm g, hnorm_le, fun x => ?_⟩
    change g (diagOp x) = chiU U x
    rw [hg_ext ⟨diagOp x, ⟨x, rfl⟩⟩, chiSub_apply_diagOp]
  have hK_convex : Convex ℝ K := by
    intro φ₁ hφ₁ φ₂ hφ₂ a b ha hb hab
    refine ⟨?_, fun x => ?_⟩
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun T => ?_)
      rw [one_mul]
      change ‖(a : ℂ) * WeakDual.toStrongDual φ₁ T + (b : ℂ) * WeakDual.toStrongDual φ₂ T‖ ≤ ‖T‖
      calc ‖(a : ℂ) * WeakDual.toStrongDual φ₁ T + (b : ℂ) * WeakDual.toStrongDual φ₂ T‖
          ≤ ‖(a : ℂ) * WeakDual.toStrongDual φ₁ T‖ + ‖(b : ℂ) * WeakDual.toStrongDual φ₂ T‖ :=
            norm_add_le _ _
        _ = a * ‖WeakDual.toStrongDual φ₁ T‖ + b * ‖WeakDual.toStrongDual φ₂ T‖ := by
            rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * (‖WeakDual.toStrongDual φ₁‖ * ‖T‖) + b * (‖WeakDual.toStrongDual φ₂‖ * ‖T‖) :=
            add_le_add (mul_le_mul_of_nonneg_left ((WeakDual.toStrongDual φ₁).le_opNorm T) ha)
              (mul_le_mul_of_nonneg_left ((WeakDual.toStrongDual φ₂).le_opNorm T) hb)
        _ ≤ a * (1 * ‖T‖) + b * (1 * ‖T‖) :=
            add_le_add
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hφ₁.1 (norm_nonneg T)) ha)
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hφ₂.1 (norm_nonneg T)) hb)
        _ = (a + b) * ‖T‖ := by ring
        _ = ‖T‖ := by rw [hab, one_mul]
    · change (a : ℂ) * φ₁ (diagOp x) + (b : ℂ) * φ₂ (diagOp x) = chiU U x
      rw [hφ₁.2 x, hφ₂.2 x, ← add_mul]
      have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      rw [habC, one_mul]
  have hK_compact : IsCompact K := isCompact_weakDual_slice (E := Op) diagOp (chiU U)
  have hlc : LocallyConvexSpace ℝ (WeakDual ℂ Op) :=
    WeakBilin.locallyConvexSpace (B := topDualPairing ℂ Op)
  have hext_ne : (K.extremePoints ℝ).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hkm : closure (convexHull ℝ (K.extremePoints ℝ)) = K :=
      @closure_convexHull_extremePoints (WeakDual ℂ Op) inferInstance inferInstance inferInstance
        inferInstance inferInstance inferInstance hlc K hK_compact hK_convex
    rw [hemp, convexHull_empty, closure_empty] at hkm
    exact hK_nonempty.ne_empty hkm.symm
  obtain ⟨φw, hφw_ext⟩ := hext_ne
  let φ : Dual := WeakDual.toStrongDual φw
  have hφK : φw ∈ K := hφw_ext.1
  have hφ_state : IsState φ := by
    refine ⟨?_, hφK.1⟩
    rw [← diagOp_one]
    change φw (diagOp (indEllInf Set.univ)) = 1
    rw [hφK.2 (indEllInf Set.univ), chiU_ind]
    exact if_pos Filter.univ_mem
  refine ⟨φ, ⟨hφ_state, fun ψ₁ ψ₂ t ht0 ht1 hψ₁ hψ₂ hconv => ?_⟩, fun x => hφK.2 x⟩
  have hψ_ind : ∀ E : Set ℕ, ψ₁ (diagOp (indEllInf E)) = chiU U (indEllInf E) ∧
      ψ₂ (diagOp (indEllInf E)) = chiU U (indEllInf E) := by
    intro E
    let p : Op := diagOp (indEllInf E)
    have hp1 : IsPositiveOp p := diagOp_ind_positive E
    have hp2 : IsPositiveOp (ContinuousLinearMap.id ℂ Ell2 - p) := by
      rw [diagOp_compl]; exact diagOp_ind_positive Eᶜ
    have him1 : (ψ₁ p).im = 0 := state_selfAdjoint_im_zero hψ₁ hp1.1
    have him2 : (ψ₂ p).im = 0 := state_selfAdjoint_im_zero hψ₂ hp1.1
    have hlo1 : 0 ≤ (ψ₁ p).re := state_positive_nonneg hψ₁ hp1
    have hlo2 : 0 ≤ (ψ₂ p).re := state_positive_nonneg hψ₂ hp1
    have hhi1 : (ψ₁ p).re ≤ 1 := by
      have := state_positive_nonneg hψ₁ hp2
      rw [ψ₁.map_sub, hψ₁.1, Complex.sub_re, Complex.one_re] at this; linarith
    have hhi2 : (ψ₂ p).re ≤ 1 := by
      have := state_positive_nonneg hψ₂ hp2
      rw [ψ₂.map_sub, hψ₂.1, Complex.sub_re, Complex.one_re] at this; linarith
    have hcomb : t * (ψ₁ p).re + (1 - t) * (ψ₂ p).re = (chiU U (indEllInf E)).re := by
      have h := congrArg (fun f : Dual => (f p).re) hconv
      have hφp : φ p = chiU U (indEllInf E) := hφK.2 (indEllInf E)
      rw [hφp] at h
      simpa using h.symm
    by_cases hE : E ∈ U
    · have hchi : chiU U (indEllInf E) = 1 := by simp [chiU_ind, hE]
      rw [hchi, Complex.one_re] at hcomb
      have hr1 : (ψ₁ p).re = 1 := by nlinarith
      have hr2 : (ψ₂ p).re = 1 := by nlinarith
      exact ⟨Complex.ext (by change (ψ₁ p).re = _; simp [hchi, hr1])
          (by change (ψ₁ p).im = _; simp [hchi, him1]),
        Complex.ext (by change (ψ₂ p).re = _; simp [hchi, hr2])
          (by change (ψ₂ p).im = _; simp [hchi, him2])⟩
    · have hchi : chiU U (indEllInf E) = 0 := by simp [chiU_ind, hE]
      rw [hchi, Complex.zero_re] at hcomb
      have hr1 : (ψ₁ p).re = 0 := by nlinarith
      have hr2 : (ψ₂ p).re = 0 := by nlinarith
      exact ⟨Complex.ext (by change (ψ₁ p).re = _; simp [hchi, hr1])
          (by change (ψ₁ p).im = _; simp [hchi, him1]),
        Complex.ext (by change (ψ₂ p).re = _; simp [hchi, hr2])
          (by change (ψ₂ p).im = _; simp [hchi, him2])⟩
  have hψ₁K : WeakDual.toStrongDual.symm ψ₁ ∈ K := by
    refine ⟨hψ₁.2, fun x => ?_⟩
    change ψ₁ (diagOp x) = chiU U x
    rw [← hφK.2 x]
    exact eq_on_diagOp_of_eq_on_ind (fun E => (hψ_ind E).1.trans (hφK.2 (indEllInf E)).symm) x
  have hψ₂K : WeakDual.toStrongDual.symm ψ₂ ∈ K := by
    refine ⟨hψ₂.2, fun x => ?_⟩
    change ψ₂ (diagOp x) = chiU U x
    rw [← hφK.2 x]
    exact eq_on_diagOp_of_eq_on_ind (fun E => (hψ_ind E).2.trans (hφK.2 (indEllInf E)).symm) x
  have hmem_seg : φw ∈ openSegment ℝ (WeakDual.toStrongDual.symm ψ₁)
      (WeakDual.toStrongDual.symm ψ₂) := by
    refine ⟨t, 1 - t, ht0, sub_pos.mpr ht1, by ring, ?_⟩
    exact hconv.symm
  have heq := hφw_ext.2 hψ₁K hψ₂K hmem_seg
  exact congrArg WeakDual.toStrongDual heq

lemma exists_pure_state_family :
    ∃ φ : Ultrafilter ℕ → Dual, (∀ U, IsPureState (φ U)) ∧ Function.Injective φ := by
  classical
  refine ⟨fun U => Classical.choose (exists_pure_state_extending U),
    fun U => (Classical.choose_spec (exists_pure_state_extending U)).1,
    fun U V hUV => ?_⟩
  ext E
  have hU := (Classical.choose_spec (exists_pure_state_extending U)).2 (indEllInf E)
  have hV := (Classical.choose_spec (exists_pure_state_extending V)).2 (indEllInf E)
  have heq : chiU U (indEllInf E) = chiU V (indEllInf E) := by
    dsimp only at hUV
    rw [← hU, ← hV, hUV]
  simp only [chiU_ind] at heq
  by_cases h1 : E ∈ U <;> by_cases h2 : E ∈ V <;> simp [h1, h2] at heq ⊢

lemma norm_adj (a : Op) : ‖adj a‖ = ‖a‖ := ContinuousLinearMap.adjoint.norm_map a

/-! ### Section 4: GNS Construction, Irreducibility, Schur's Lemma -/

-- State axioms bundled for the GNS construction
structure StateData (φ : Dual) : Prop where
  isState : IsState φ
  adj_eq : ∀ a : Op, φ (adj a) = starRingEnd ℂ (φ a)
  nonneg : ∀ a : Op, 0 ≤ (φ ((adj a).comp a)).re
  im_zero : ∀ a : Op, (φ ((adj a).comp a)).im = 0
  cs : ∀ a b : Op, ‖φ ((adj a).comp b)‖ ^ 2 ≤
      (φ ((adj a).comp a)).re * (φ ((adj b).comp b)).re
  mul_le : ∀ a b : Op, (φ ((adj (a.comp b)).comp (a.comp b))).re ≤
      ‖a‖ ^ 2 * (φ ((adj b).comp b)).re

lemma state_cs_zero_left {φ : Dual} (hφ : StateData φ) {a : Op}
    (ha : (φ ((adj a).comp a)).re = 0) (b : Op) : φ ((adj a).comp b) = 0 := by
  have h := hφ.cs a b
  rw [ha, zero_mul] at h
  have h0 : ‖φ ((adj a).comp b)‖ = 0 := by
    nlinarith [sq_nonneg ‖φ ((adj a).comp b)‖, norm_nonneg (φ ((adj a).comp b))]
  exact norm_eq_zero.mp h0

lemma state_cs_zero_right {φ : Dual} (hφ : StateData φ) (a : Op) {b : Op}
    (hb : (φ ((adj b).comp b)).re = 0) : φ ((adj a).comp b) = 0 := by
  have h := hφ.cs a b
  rw [hb, mul_zero] at h
  have h0 : ‖φ ((adj a).comp b)‖ = 0 := by
    nlinarith [sq_nonneg ‖φ ((adj a).comp b)‖, norm_nonneg (φ ((adj a).comp b))]
  exact norm_eq_zero.mp h0

def gnsLeftKernel {φ : Dual} (hφ : StateData φ) : Submodule ℂ Op where
  carrier := {a : Op | (φ ((adj a).comp a)).re = 0}
  zero_mem' := by simp [adj]
  add_mem' {a b} ha hb := by
    have hexp : (adj (a + b)).comp (a + b) =
        (adj a).comp a + (adj a).comp b + (adj b).comp a + (adj b).comp b := by
      refine ContinuousLinearMap.ext fun ξ => ?_
      rw [adj_add]
      change adj a (a ξ + b ξ) + adj b (a ξ + b ξ) =
        adj a (a ξ) + adj a (b ξ) + adj b (a ξ) + adj b (b ξ)
      rw [map_add, map_add]; abel
    change (φ ((adj (a + b)).comp (a + b))).re = 0
    rw [hexp, φ.map_add, φ.map_add, φ.map_add, state_cs_zero_left hφ ha b,
      state_cs_zero_right hφ b ha]
    simp only [Complex.add_re, Complex.zero_re]
    change (φ ((adj a).comp a)).re + 0 + 0 + (φ ((adj b).comp b)).re = 0
    rw [ha, hb]; ring
  smul_mem' c {a} ha := by
    have hexp : (adj (c • a)).comp (c • a) = ((starRingEnd ℂ c) * c) • ((adj a).comp a) := by
      refine ContinuousLinearMap.ext fun ξ => ?_
      rw [adj_smul]
      change (starRingEnd ℂ c) • adj a (c • a ξ) = ((starRingEnd ℂ c) * c) • adj a (a ξ)
      rw [map_smul, smul_smul]
    change (φ ((adj (c • a)).comp (c • a))).re = 0
    rw [hexp, φ.map_smul, smul_eq_mul, mul_comm (starRingEnd ℂ c) c, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    change ‖c‖ ^ 2 * (φ ((adj a).comp a)).re = 0
    rw [ha, mul_zero]

structure GNSPre {φ : Dual} (hφ : StateData φ) : Type where
  val : Op ⧸ gnsLeftKernel hφ

lemma gnsPre_ext {φ : Dual} {hφ : StateData φ} {x y : GNSPre hφ} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

noncomputable def gnsMk {φ : Dual} (hφ : StateData φ) (a : Op) : GNSPre hφ :=
  ⟨Submodule.Quotient.mk a⟩

noncomputable instance gnsPreAddCommGroup {φ : Dual} (hφ : StateData φ) :
    AddCommGroup (GNSPre hφ) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc a b c := gnsPre_ext (add_assoc a.val b.val c.val)
  zero_add a := gnsPre_ext (zero_add a.val)
  add_zero a := gnsPre_ext (add_zero a.val)
  add_comm a b := gnsPre_ext (add_comm a.val b.val)
  neg_add_cancel a := gnsPre_ext (neg_add_cancel a.val)
  sub_eq_add_neg a b := gnsPre_ext (sub_eq_add_neg a.val b.val)
  nsmul_zero a := gnsPre_ext (zero_nsmul a.val)
  nsmul_succ n a := gnsPre_ext (succ_nsmul a.val n)
  zsmul_zero' a := gnsPre_ext (zero_zsmul a.val)
  zsmul_succ' n a := gnsPre_ext (by
    change ((n + 1 : ℕ) : ℤ) • a.val = (n : ℤ) • a.val + a.val
    push_cast; rw [add_zsmul, one_zsmul])
  zsmul_neg' n a := gnsPre_ext (by
    change Int.negSucc n • a.val = -(((n + 1 : ℕ) : ℤ) • a.val)
    rw [Int.negSucc_eq, neg_zsmul]; push_cast; rfl)

noncomputable instance gnsPreModule {φ : Dual} (hφ : StateData φ) : Module ℂ (GNSPre hφ) where
  smul c x := ⟨c • x.val⟩
  one_smul x := gnsPre_ext (one_smul ℂ x.val)
  mul_smul c d x := gnsPre_ext (mul_smul c d x.val)
  smul_zero c := gnsPre_ext (smul_zero c)
  smul_add c x y := gnsPre_ext (smul_add c x.val y.val)
  add_smul c d x := gnsPre_ext (add_smul c d x.val)
  zero_smul x := gnsPre_ext (zero_smul ℂ x.val)

lemma gnsMk_add {φ : Dual} (hφ : StateData φ) (a b : Op) :
    gnsMk hφ (a + b) = gnsMk hφ a + gnsMk hφ b := rfl

lemma gnsMk_smul {φ : Dual} (hφ : StateData φ) (c : ℂ) (a : Op) :
    gnsMk hφ (c • a) = c • gnsMk hφ a := rfl

lemma gnsMk_surjective {φ : Dual} (hφ : StateData φ) :
    Function.Surjective (gnsMk hφ) := fun ⟨q⟩ => by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact ⟨a, rfl⟩

noncomputable def gnsPreInner {φ : Dual} (hφ : StateData φ) (x y : GNSPre hφ) : ℂ :=
  Quotient.liftOn₂ x.val y.val (fun a b : Op => φ ((adj a).comp b)) (fun a₁ b₁ a₂ b₂ ha hb => by
    have ha' : (φ ((adj (a₁ - a₂)).comp (a₁ - a₂))).re = 0 := by
      have hmem : a₁ - a₂ ∈ gnsLeftKernel hφ :=
        (Submodule.quotientRel_def (gnsLeftKernel hφ)).mp ha
      exact hmem
    have hb' : (φ ((adj (b₁ - b₂)).comp (b₁ - b₂))).re = 0 := by
      have hmem : b₁ - b₂ ∈ gnsLeftKernel hφ :=
        (Submodule.quotientRel_def (gnsLeftKernel hφ)).mp hb
      exact hmem
    apply eq_of_sub_eq_zero
    have hsplit : (adj a₁).comp b₁ - (adj a₂).comp b₂ =
        (adj (a₁ - a₂)).comp b₁ + (adj a₂).comp (b₁ - b₂) := by
      refine ContinuousLinearMap.ext fun ξ => ?_
      rw [adj_sub]
      change adj a₁ (b₁ ξ) - adj a₂ (b₂ ξ) =
        (adj a₁ (b₁ ξ) - adj a₂ (b₁ ξ)) + adj a₂ (b₁ ξ - b₂ ξ)
      rw [map_sub]; abel
    rw [← φ.map_sub, hsplit, φ.map_add, state_cs_zero_left hφ ha' b₁,
      state_cs_zero_right hφ a₂ hb', add_zero])

lemma gnsPreInner_mk {φ : Dual} (hφ : StateData φ) (a b : Op) :
    gnsPreInner hφ (gnsMk hφ a) (gnsMk hφ b) = φ ((adj a).comp b) := rfl

noncomputable abbrev gnsPreCore {φ : Dual} (hφ : StateData φ) :
    InnerProductSpace.Core ℂ (GNSPre hφ) where
  inner := gnsPreInner hφ
  conj_inner_symm x y := by
    obtain ⟨a, rfl⟩ := gnsMk_surjective hφ x
    obtain ⟨b, rfl⟩ := gnsMk_surjective hφ y
    change starRingEnd ℂ (φ ((adj b).comp a)) = φ ((adj a).comp b)
    rw [← hφ.adj_eq, adj_comp, adj_adj]
  re_inner_nonneg x := by
    obtain ⟨a, rfl⟩ := gnsMk_surjective hφ x
    exact hφ.nonneg a
  definite x hx := by
    obtain ⟨a, rfl⟩ := gnsMk_surjective hφ x
    apply gnsPre_ext
    change (Submodule.Quotient.mk a : Op ⧸ gnsLeftKernel hφ) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    change (φ ((adj a).comp a)).re = 0
    have h0 : φ ((adj a).comp a) = 0 := hx
    rw [h0, Complex.zero_re]
  add_left x y z := by
    obtain ⟨a, rfl⟩ := gnsMk_surjective hφ x
    obtain ⟨b, rfl⟩ := gnsMk_surjective hφ y
    obtain ⟨c, rfl⟩ := gnsMk_surjective hφ z
    change φ ((adj (a + b)).comp c) = φ ((adj a).comp c) + φ ((adj b).comp c)
    have h : (adj (a + b)).comp c = (adj a).comp c + (adj b).comp c := by
      refine ContinuousLinearMap.ext fun ξ => ?_
      rw [adj_add]; rfl
    rw [h, φ.map_add]
  smul_left x y r := by
    obtain ⟨a, rfl⟩ := gnsMk_surjective hφ x
    obtain ⟨b, rfl⟩ := gnsMk_surjective hφ y
    change φ ((adj (r • a)).comp b) = starRingEnd ℂ r * φ ((adj a).comp b)
    have h : (adj (r • a)).comp b = (starRingEnd ℂ r) • ((adj a).comp b) := by
      refine ContinuousLinearMap.ext fun ξ => ?_
      rw [adj_smul]; rfl
    rw [h, φ.map_smul, smul_eq_mul]

noncomputable local instance gnsPreNormed {φ : Dual} (hφ : StateData φ) :
    NormedAddCommGroup (GNSPre hφ) :=
  (gnsPreCore hφ).toNormedAddCommGroup

noncomputable local instance gnsPreIPS {φ : Dual} (hφ : StateData φ) :
    InnerProductSpace ℂ (GNSPre hφ) :=
  InnerProductSpace.ofCore (gnsPreCore hφ).toCore

abbrev GNSHilb {φ : Dual} (hφ : StateData φ) : Type :=
  UniformSpace.Completion (GNSPre hφ)

lemma gnsPre_norm_sq_mk {φ : Dual} (hφ : StateData φ) (a : Op) :
    ‖gnsMk hφ a‖ ^ 2 = (φ ((adj a).comp a)).re := by
  rw [← @inner_self_eq_norm_sq ℂ (GNSPre hφ) _ _ _]
  rfl

noncomputable def gnsPreMulLM {φ : Dual} (hφ : StateData φ) (a : Op) :
    GNSPre hφ →ₗ[ℂ] GNSPre hφ where
  toFun x := ⟨Submodule.liftQ (gnsLeftKernel hφ)
    ((Submodule.mkQ (gnsLeftKernel hφ)).comp
      ({ toFun := fun b : Op => a.comp b
         map_add' := fun b₁ b₂ => ContinuousLinearMap.ext fun ξ => by
           change a (b₁ ξ + b₂ ξ) = a (b₁ ξ) + a (b₂ ξ); exact a.map_add _ _
         map_smul' := fun c b => ContinuousLinearMap.ext fun ξ => by
           change a (c • b ξ) = c • a (b ξ); exact a.map_smul _ _ } : Op →ₗ[ℂ] Op))
    (fun b hb => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      change (φ ((adj (a.comp b)).comp (a.comp b))).re = 0
      have h1 := hφ.mul_le a b
      have hb0 : (φ ((adj b).comp b)).re = 0 := hb
      rw [hb0, mul_zero] at h1
      exact le_antisymm h1 (hφ.nonneg _)) x.val⟩
  map_add' x y := gnsPre_ext (map_add _ x.val y.val)
  map_smul' c x := gnsPre_ext (map_smul _ c x.val)

noncomputable def gnsPreMul {φ : Dual} (hφ : StateData φ) (a : Op) :
    GNSPre hφ →L[ℂ] GNSPre hφ :=
  LinearMap.mkContinuous (gnsPreMulLM hφ a) ‖a‖ (fun x => by
    obtain ⟨b, rfl⟩ := gnsMk_surjective hφ x
    have hsq : ‖gnsMk hφ (a.comp b)‖ ^ 2 ≤ (‖a‖ * ‖gnsMk hφ b‖) ^ 2 := by
      rw [mul_pow, gnsPre_norm_sq_mk, gnsPre_norm_sq_mk]
      exact hφ.mul_le a b
    have h1 := Real.le_sqrt_of_sq_le hsq
    rwa [Real.sqrt_sq (mul_nonneg (norm_nonneg a) (norm_nonneg _))] at h1)

noncomputable def coeGNS {φ : Dual} (hφ : StateData φ) :
    GNSPre hφ →L[ℂ] GNSHilb hφ :=
  UniformSpace.Completion.toComplL

noncomputable def gnsRep {φ : Dual} (hφ : StateData φ) (a : Op) :
    GNSHilb hφ →L[ℂ] GNSHilb hφ :=
  ((coeGNS hφ).comp (gnsPreMul hφ a)).extend (coeGNS hφ)

lemma gnsRep_coe {φ : Dual} (hφ : StateData φ) (a b : Op) :
    gnsRep hφ a (coeGNS hφ (gnsMk hφ b)) = coeGNS hφ (gnsMk hφ (a.comp b)) :=
  ContinuousLinearMap.extend_eq ((coeGNS hφ).comp (gnsPreMul hφ a))
    UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe (GNSPre hφ))
    (gnsMk hφ b)

noncomputable def gnsVec {φ : Dual} (hφ : StateData φ) : GNSHilb hφ :=
  coeGNS hφ (gnsMk hφ (ContinuousLinearMap.id ℂ Ell2))

lemma gnsRep_vec {φ : Dual} (hφ : StateData φ) (a : Op) :
    gnsRep hφ a (gnsVec hφ) = coeGNS hφ (gnsMk hφ a) := by
  rw [gnsVec, gnsRep_coe]
  rfl

lemma gns_denseRange {φ : Dual} (hφ : StateData φ) :
    DenseRange (fun a : Op => gnsRep hφ a (gnsVec hφ)) := by
  have h1 : (fun a : Op => gnsRep hφ a (gnsVec hφ)) = (coeGNS hφ) ∘ (gnsMk hφ) := by
    funext a; exact gnsRep_vec hφ a
  rw [h1]
  exact UniformSpace.Completion.denseRange_coe.comp
    (gnsMk_surjective hφ).denseRange (coeGNS hφ).continuous

lemma gns_inner_coe {φ : Dual} (hφ : StateData φ) (a b : Op) :
    inner ℂ (coeGNS hφ (gnsMk hφ a)) (coeGNS hφ (gnsMk hφ b)) = φ ((adj a).comp b) :=
  UniformSpace.Completion.inner_coe _ _

lemma gns_inner_vec {φ : Dual} (hφ : StateData φ) (a : Op) :
    inner ℂ (gnsVec hφ) (gnsRep hφ a (gnsVec hφ)) = φ a := by
  rw [gnsRep_vec, gnsVec, gns_inner_coe]
  have hid : (adj (ContinuousLinearMap.id ℂ Ell2)).comp a = a := by
    refine ContinuousLinearMap.ext fun ξ => ?_
    have hadj : adj (ContinuousLinearMap.id ℂ Ell2) = ContinuousLinearMap.id ℂ Ell2 := by
      refine ContinuousLinearMap.ext fun η => ext_inner_right ℂ fun ζ => ?_
      rw [adj, ContinuousLinearMap.adjoint_inner_left]; rfl
    rw [hadj]; rfl
  rw [hid]

lemma gnsVec_norm {φ : Dual} (hφ : StateData φ) : ‖gnsVec hφ‖ = 1 := by
  have hsq : ‖gnsVec hφ‖ ^ 2 = 1 := by
    rw [← @inner_self_eq_norm_sq ℂ (GNSHilb hφ) _ _ _]
    have h1 := gns_inner_vec hφ (ContinuousLinearMap.id ℂ Ell2)
    rw [gnsRep_vec, ← gnsVec, hφ.isState.1] at h1
    simpa using congrArg Complex.re h1
  nlinarith [norm_nonneg (gnsVec hφ)]

lemma gns_ext_clm {φ : Dual} (hφ : StateData φ) {T₁ T₂ : GNSHilb hφ →L[ℂ] GNSHilb hφ}
    (h : ∀ a : Op, T₁ (gnsRep hφ a (gnsVec hφ)) = T₂ (gnsRep hφ a (gnsVec hφ))) :
    T₁ = T₂ := by
  refine ContinuousLinearMap.ext fun v => ?_
  exact congrFun ((gns_denseRange hφ).equalizer T₁.continuous T₂.continuous (funext h)) v

lemma gnsRep_id {φ : Dual} (hφ : StateData φ) :
    gnsRep hφ (ContinuousLinearMap.id ℂ Ell2) = ContinuousLinearMap.id ℂ (GNSHilb hφ) := by
  refine gns_ext_clm hφ fun a => ?_
  rw [gnsRep_vec, gnsRep_coe]; rfl

lemma gnsRep_comp {φ : Dual} (hφ : StateData φ) (a b : Op) :
    gnsRep hφ (a.comp b) = (gnsRep hφ a).comp (gnsRep hφ b) := by
  refine gns_ext_clm hφ fun c => ?_
  rw [ContinuousLinearMap.comp_apply, gnsRep_vec, gnsRep_coe, gnsRep_coe, gnsRep_coe]
  rfl

lemma gnsRep_add {φ : Dual} (hφ : StateData φ) (a b : Op) :
    gnsRep hφ (a + b) = gnsRep hφ a + gnsRep hφ b := by
  refine gns_ext_clm hφ fun c => ?_
  change gnsRep hφ (a + b) (gnsRep hφ c (gnsVec hφ)) =
    gnsRep hφ a (gnsRep hφ c (gnsVec hφ)) + gnsRep hφ b (gnsRep hφ c (gnsVec hφ))
  rw [gnsRep_vec, gnsRep_coe, gnsRep_coe, gnsRep_coe, ← (coeGNS hφ).map_add]
  rfl

lemma gnsRep_smul {φ : Dual} (hφ : StateData φ) (r : ℂ) (a : Op) :
    gnsRep hφ (r • a) = r • gnsRep hφ a := by
  refine gns_ext_clm hφ fun c => ?_
  change gnsRep hφ (r • a) (gnsRep hφ c (gnsVec hφ)) =
    r • gnsRep hφ a (gnsRep hφ c (gnsVec hφ))
  rw [gnsRep_vec, gnsRep_coe, gnsRep_coe, ← (coeGNS hφ).map_smul]
  rfl

lemma gnsRep_adjoint {φ : Dual} (hφ : StateData φ) (a : Op) :
    ContinuousLinearMap.adjoint (gnsRep hφ a) = gnsRep hφ (adj a) := by
  refine gns_ext_clm hφ fun b => ?_
  refine ext_inner_left ℂ fun v => ?_
  have hdense : ∀ c : Op,
      inner ℂ (gnsRep hφ c (gnsVec hφ))
        (ContinuousLinearMap.adjoint (gnsRep hφ a) (gnsRep hφ b (gnsVec hφ))) =
      inner ℂ (gnsRep hφ c (gnsVec hφ)) (gnsRep hφ (adj a) (gnsRep hφ b (gnsVec hφ))) := by
    intro c
    rw [ContinuousLinearMap.adjoint_inner_right, gnsRep_vec, gnsRep_vec, gnsRep_coe, gnsRep_coe,
      gns_inner_coe, gns_inner_coe, adj_comp]
    rfl
  exact congrFun ((gns_denseRange hφ).equalizer
    (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
    (funext hdense)) v

lemma norm_gnsRep_le {φ : Dual} (hφ : StateData φ) (a : Op) :
    ‖gnsRep hφ a‖ ≤ ‖a‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) (fun v => ?_)
  have hclosed : IsClosed {w : GNSHilb hφ | ‖gnsRep hφ a w‖ ≤ ‖a‖ * ‖w‖} :=
    isClosed_le (gnsRep hφ a).continuous.norm (continuous_const.mul continuous_norm)
  have hsub : Set.range (fun b : Op => gnsRep hφ b (gnsVec hφ)) ⊆
      {w : GNSHilb hφ | ‖gnsRep hφ a w‖ ≤ ‖a‖ * ‖w‖} := by
    rintro _ ⟨b, rfl⟩
    change ‖gnsRep hφ a (gnsRep hφ b (gnsVec hφ))‖ ≤ ‖a‖ * ‖gnsRep hφ b (gnsVec hφ)‖
    rw [gnsRep_vec, gnsRep_coe]
    change ‖((gnsMk hφ (a.comp b)) : GNSHilb hφ)‖ ≤ ‖a‖ * ‖((gnsMk hφ b) : GNSHilb hφ)‖
    rw [UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
    change ‖gnsPreMul hφ a (gnsMk hφ b)‖ ≤ ‖a‖ * ‖gnsMk hφ b‖
    exact (gnsPreMul hφ a).le_opNorm _ |>.trans
      (mul_le_mul_of_nonneg_right
        (LinearMap.mkContinuous_norm_le _ (norm_nonneg a) _) (norm_nonneg _))
  have hmem : v ∈ closure (Set.range (fun b : Op => gnsRep hφ b (gnsVec hφ))) :=
    (gns_denseRange hφ) v
  exact (closure_minimal hsub hclosed) hmem

/-! ### Irreducibility & Schur's Lemma for Pure States -/

lemma positive_op_cauchy_schwarz {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {S : H →L[ℂ] H} (hSadj : ContinuousLinearMap.adjoint S = S)
    (hSpos : ∀ v : H, 0 ≤ (inner ℂ v (S v)).re) (u w : H) :
    ‖inner ℂ u (S w)‖ ^ 2 ≤ (inner ℂ u (S u)).re * (inner ℂ w (S w)).re := by
  have hquad : ∀ z : ℂ, 0 ≤ (inner ℂ u (S u)).re + 2 * (z * inner ℂ u (S w)).re +
      ‖z‖ ^ 2 * (inner ℂ w (S w)).re := by
    intro z
    have h0 := hSpos (u + z • w)
    have hexp : inner ℂ (u + z • w) (S (u + z • w)) =
        inner ℂ u (S u) + z * inner ℂ u (S w) +
        (starRingEnd ℂ z) * inner ℂ w (S u) +
        ((starRingEnd ℂ z) * z) * inner ℂ w (S w) := by
      rw [S.map_add, S.map_smul, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right]
      ring
    have hsym : inner ℂ w (S u) = starRingEnd ℂ (inner ℂ u (S w)) := by
      rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right, hSadj]
    rw [hexp, hsym, mul_comm (starRingEnd ℂ z) z, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h0
    have hconj_re : ((starRingEnd ℂ z) * starRingEnd ℂ (inner ℂ u (S w))).re =
        (z * inner ℂ u (S w)).re := by
      rw [← map_mul, Complex.conj_re]
    simp only [Complex.add_re] at h0
    rw [hconj_re] at h0
    have hmul_re : (((‖z‖ ^ 2 : ℝ) : ℂ) * inner ℂ w (S w)).re = ‖z‖ ^ 2 * (inner ℂ w (S w)).re := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hmul_re] at h0
    linarith
  set y := inner ℂ u (S w)
  set A := (inner ℂ u (S u)).re
  set B := (inner ℂ w (S w)).re
  have hA : 0 ≤ A := hSpos u
  have hB : 0 ≤ B := hSpos w
  by_cases hy : y = 0
  · simp [hy, mul_nonneg hA hB]
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hreal : ∀ t : ℝ, 0 ≤ A + 2 * t * ‖y‖ + t ^ 2 * B := by
      intro t
      let z : ℂ := ((t / ‖y‖ : ℝ) : ℂ) * starRingEnd ℂ y
      have hz_norm : ‖z‖ ^ 2 = t ^ 2 := by
        simp only [z, Complex.norm_mul, Complex.norm_real, Complex.norm_conj,
          Real.norm_eq_abs, abs_div, abs_of_pos hy_pos]
        rw [div_mul_cancel₀ _ hy_pos.ne', sq_abs]
      have hzy : (z * y).re = t * ‖y‖ := by
        have h1 : z * y = ((t / ‖y‖ : ℝ) : ℂ) * (starRingEnd ℂ y * y) := by ring
        rw [h1, mul_comm (starRingEnd ℂ y) y, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        norm_cast; field_simp
      have := hquad z
      rw [hz_norm, hzy] at this
      linarith
    by_cases hB0 : B = 0
    · exfalso
      have := hreal (-(A + 1) / (2 * ‖y‖))
      rw [hB0, mul_zero, add_zero] at this
      have heq : 2 * (-(A + 1) / (2 * ‖y‖)) * ‖y‖ = -(A + 1) := by field_simp
      linarith
    · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      have := hreal (-(‖y‖ / B))
      have hmul := mul_nonneg this hBpos.le
      have halg : (A + 2 * -(‖y‖ / B) * ‖y‖ + (-(‖y‖ / B)) ^ 2 * B) * B = A * B - ‖y‖ ^ 2 := by
        field_simp; ring
      linarith

lemma pow_two_pow_unbounded {r : ℝ} (hr : 1 < r) (B : ℝ) : ∃ k : ℕ, B < r ^ (2 ^ k) := by
  have ht : Tendsto (fun n : ℕ => r ^ n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hr
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_atTop.mp ht) (B + 1))
  refine ⟨N, ?_⟩
  have hle : N ≤ 2 ^ N := (Nat.lt_two_pow_self (n := N)).le
  linarith [hN (2 ^ N) hle]

lemma gns_pos_functional_norm_le {φ : Dual} (hφ : StateData φ)
    {S : GNSHilb hφ →L[ℂ] GNSHilb hφ}
    (hcomm : ∀ a : Op, S.comp (gnsRep hφ a) = (gnsRep hφ a).comp S)
    (hSadj : ContinuousLinearMap.adjoint S = S)
    (hSlo : ∀ v : GNSHilb hφ, 0 ≤ (inner ℂ v (S v)).re)
    (a : Op) :
    ‖inner ℂ (gnsVec hφ) (S (gnsRep hφ a (gnsVec hφ)))‖ ≤
      (inner ℂ (gnsVec hφ) (S (gnsVec hφ))).re * ‖a‖ := by
  let ξ := gnsVec hφ
  have hξ1 : ‖ξ‖ = 1 := gnsVec_norm hφ
  let ψ : Op → ℂ := fun b => inner ℂ ξ (S (gnsRep hφ b ξ))
  let c : ℝ := (inner ℂ ξ (S ξ)).re
  have hc0 : 0 ≤ c := hSlo ξ
  let M : ℝ := ‖S‖ + 1
  have hM0 : 0 < M := by positivity
  have hψ_bd : ∀ b : Op, ‖ψ b‖ ≤ M * ‖b‖ := fun b => by
    calc ‖inner ℂ ξ (S (gnsRep hφ b ξ))‖
        ≤ ‖ξ‖ * ‖S (gnsRep hφ b ξ)‖ := norm_inner_le_norm _ _
      _ = ‖S (gnsRep hφ b ξ)‖ := by rw [hξ1, one_mul]
      _ ≤ ‖S‖ * ‖gnsRep hφ b ξ‖ := S.le_opNorm _
      _ ≤ ‖S‖ * (‖gnsRep hφ b‖ * ‖ξ‖) :=
          mul_le_mul_of_nonneg_left ((gnsRep hφ b).le_opNorm ξ) (norm_nonneg S)
      _ ≤ ‖S‖ * (‖b‖ * 1) := by
          rw [hξ1]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (norm_gnsRep_le hφ b) zero_le_one) (norm_nonneg S)
      _ = ‖S‖ * ‖b‖ := by ring
      _ ≤ M * ‖b‖ := mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg b)
  have hψ_cs : ∀ b : Op, ‖ψ b‖ ^ 2 ≤ c * ‖ψ ((adj b).comp b)‖ := fun b => by
    have hcs := positive_op_cauchy_schwarz hSadj hSlo ξ (gnsRep hφ b ξ)
    have hbb : inner ℂ (gnsRep hφ b ξ) (S (gnsRep hφ b ξ)) = ψ ((adj b).comp b) := by
      dsimp only [ψ]
      rw [gnsRep_comp, ContinuousLinearMap.comp_apply, ← gnsRep_adjoint]
      have hc1 : S (ContinuousLinearMap.adjoint (gnsRep hφ b) (gnsRep hφ b ξ)) =
          ContinuousLinearMap.adjoint (gnsRep hφ b) (S (gnsRep hφ b ξ)) := by
        have := congrArg (fun T : GNSHilb hφ →L[ℂ] GNSHilb hφ => T (gnsRep hφ b ξ)) (hcomm (adj b))
        rwa [← gnsRep_adjoint] at this
      rw [hc1, ContinuousLinearMap.adjoint_inner_right]
    rw [hbb] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hc0)
  have hind : ∀ (k : ℕ) (b : Op), ‖ψ b‖ ^ (2 ^ k) ≤ c ^ (2 ^ k - 1) * M * ‖b‖ ^ (2 ^ k) := by
    intro k
    induction k with
    | zero =>
      intro b
      simpa using hψ_bd b
    | succ k ih =>
      intro b
      have hpow_eq : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have hsub_eq : 2 ^ (k + 1) - 1 = 2 ^ k + (2 ^ k - 1) := by
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        omega
      calc ‖ψ b‖ ^ (2 ^ (k + 1))
          = (‖ψ b‖ ^ 2) ^ (2 ^ k) := by rw [hpow_eq, pow_mul]
        _ ≤ (c * ‖ψ ((adj b).comp b)‖) ^ (2 ^ k) :=
            pow_le_pow_left₀ (sq_nonneg _) (hψ_cs b) _
        _ = c ^ (2 ^ k) * ‖ψ ((adj b).comp b)‖ ^ (2 ^ k) := mul_pow _ _ _
        _ ≤ c ^ (2 ^ k) * (c ^ (2 ^ k - 1) * M * ‖(adj b).comp b‖ ^ (2 ^ k)) :=
            mul_le_mul_of_nonneg_left (ih ((adj b).comp b)) (pow_nonneg hc0 _)
        _ ≤ c ^ (2 ^ k) * (c ^ (2 ^ k - 1) * M * (‖b‖ ^ 2) ^ (2 ^ k)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
              (pow_nonneg hc0 _)
            refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
            calc ‖(adj b).comp b‖ ≤ ‖adj b‖ * ‖b‖ := (adj b).opNorm_comp_le b
              _ = ‖b‖ ^ 2 := by rw [norm_adj, sq]
        _ = c ^ (2 ^ (k + 1) - 1) * M * ‖b‖ ^ (2 ^ (k + 1)) := by
            rw [hsub_eq, pow_add, ← pow_mul, ← hpow_eq]; ring
  by_cases ha0 : ‖a‖ = 0
  · have ha : a = 0 := norm_eq_zero.mp ha0
    have h0 := hψ_bd a
    rw [ha0, mul_zero] at h0
    exact le_antisymm h0 (norm_nonneg _) |>.le.trans (by simp [ha0])
  · by_cases hc_zero : c = 0
    · have h1 := hind 1 a
      simp only [pow_one, Nat.reduceSub, hc_zero, zero_mul] at h1
      have : ‖ψ a‖ = 0 := by nlinarith [norm_nonneg (ψ a)]
      change ‖ψ a‖ ≤ c * ‖a‖
      rw [this, hc_zero, zero_mul]
    · have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc_zero)
      have ha_pos : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg a) (Ne.symm ha0)
      by_contra hgt
      push Not at hgt
      have hca_pos : 0 < c * ‖a‖ := mul_pos hc_pos ha_pos
      have hr : 1 < ‖ψ a‖ / (c * ‖a‖) := (one_lt_div hca_pos).mpr hgt
      obtain ⟨k, hk⟩ := pow_two_pow_unbounded hr (M / c)
      have hbound : (‖ψ a‖ / (c * ‖a‖)) ^ (2 ^ k) ≤ M / c := by
        rw [div_pow, mul_pow, div_le_iff₀ (mul_pos (pow_pos hc_pos _) (pow_pos ha_pos _))]
        have hstep := hind k a
        have hpow_c : c ^ (2 ^ k) = c * c ^ (2 ^ k - 1) := by
          have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          conv_lhs => rw [show 2 ^ k = (2 ^ k - 1) + 1 by omega, pow_succ, mul_comm]
        calc ‖ψ a‖ ^ (2 ^ k)
            ≤ c ^ (2 ^ k - 1) * M * ‖a‖ ^ (2 ^ k) := hstep
          _ = M / c * (c ^ (2 ^ k) * ‖a‖ ^ (2 ^ k)) := by
              rw [hpow_c]; field_simp
      linarith

lemma gns_commutant_pos_scalar {φ : Dual} (hφ : StateData φ) (hpure : IsPureState φ)
    {S : GNSHilb hφ →L[ℂ] GNSHilb hφ}
    (hcomm : ∀ a : Op, S.comp (gnsRep hφ a) = (gnsRep hφ a).comp S)
    (hSadj : ContinuousLinearMap.adjoint S = S)
    (hSlo : ∀ v : GNSHilb hφ, 0 ≤ (inner ℂ v (S v)).re)
    (hShi : ∀ v : GNSHilb hφ, (inner ℂ v (S v)).re ≤ ‖v‖ ^ 2) :
    ∃ c : ℝ, S = (c : ℂ) • ContinuousLinearMap.id ℂ (GNSHilb hφ) := by
  let ξ := gnsVec hφ
  have hξ1 : ‖ξ‖ = 1 := gnsVec_norm hφ
  let c : ℝ := (inner ℂ ξ (S ξ)).re
  have hc_im : (inner ℂ ξ (S ξ)).im = 0 := by
    have hconj : starRingEnd ℂ (inner ℂ ξ (S ξ)) = inner ℂ ξ (S ξ) := by
      rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right, hSadj]
    have him := congrArg Complex.im hconj
    simp only [Complex.conj_im] at him; linarith
  have hc_eq : inner ℂ ξ (S ξ) = (c : ℂ) := Complex.ext rfl (by simp [hc_im])
  have hc_lo : 0 ≤ c := hSlo ξ
  have hc_hi : c ≤ 1 := by simpa [hξ1] using hShi ξ
  let T : GNSHilb hφ →L[ℂ] GNSHilb hφ := ContinuousLinearMap.id ℂ (GNSHilb hφ) - S
  have hTcomm : ∀ a : Op, T.comp (gnsRep hφ a) = (gnsRep hφ a).comp T := fun a => by
    refine ContinuousLinearMap.ext fun v => ?_
    have h := congrArg (fun L : GNSHilb hφ →L[ℂ] GNSHilb hφ => L v) (hcomm a)
    change gnsRep hφ a v - S (gnsRep hφ a v) = gnsRep hφ a (v - S v)
    rw [map_sub]; exact congrArg (gnsRep hφ a v - ·) h
  have hTadj : ContinuousLinearMap.adjoint T = T := by
    simp only [T, map_sub, hSadj]
    have hid : ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℂ (GNSHilb hφ)) =
        ContinuousLinearMap.id ℂ (GNSHilb hφ) := by
      refine ContinuousLinearMap.ext fun v => ext_inner_right ℂ fun w => ?_
      rw [ContinuousLinearMap.adjoint_inner_left]; rfl
    rw [hid]
  have hTlo : ∀ v : GNSHilb hφ, 0 ≤ (inner ℂ v (T v)).re := fun v => by
    change 0 ≤ (inner ℂ v (v - S v)).re
    rw [inner_sub_right, Complex.sub_re, inner_self_eq_norm_sq_to_K]
    have hre : ((‖v‖ : ℂ) ^ 2).re = ‖v‖ ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    change 0 ≤ ((‖v‖ : ℂ) ^ 2).re - (inner ℂ v (S v)).re
    rw [hre]; linarith [hShi v]
  let ψ₁ : Dual := LinearMap.mkContinuous
    { toFun := fun a => inner ℂ ξ (S (gnsRep hφ a ξ))
      map_add' := fun a b => by
        rw [gnsRep_add]; change inner ℂ ξ (S (gnsRep hφ a ξ + gnsRep hφ b ξ)) = _
        rw [S.map_add, inner_add_right]
      map_smul' := fun r a => by
        rw [gnsRep_smul]; change inner ℂ ξ (S (r • gnsRep hφ a ξ)) = r * _
        rw [S.map_smul, inner_smul_right] }
    c
    (gns_pos_functional_norm_le hφ hcomm hSadj hSlo)
  let ψ₂ : Dual := LinearMap.mkContinuous
    { toFun := fun a => inner ℂ ξ (T (gnsRep hφ a ξ))
      map_add' := fun a b => by
        rw [gnsRep_add]; change inner ℂ ξ (T (gnsRep hφ a ξ + gnsRep hφ b ξ)) = _
        rw [T.map_add, inner_add_right]
      map_smul' := fun r a => by
        rw [gnsRep_smul]; change inner ℂ ξ (T (r • gnsRep hφ a ξ)) = r * _
        rw [T.map_smul, inner_smul_right] }
    (1 - c)
    (fun a => by
      have h := gns_pos_functional_norm_le hφ hTcomm hTadj hTlo a
      have hTξ : (inner ℂ ξ (T ξ)).re = 1 - c := by
        change (inner ℂ ξ (ξ - S ξ)).re = 1 - c
        rw [inner_sub_right, Complex.sub_re, inner_self_eq_norm_sq_to_K, hξ1]
        simp [c]
      rwa [hTξ] at h)
  have hsum : ψ₁ + ψ₂ = φ := by
    refine ContinuousLinearMap.ext fun a => ?_
    change inner ℂ ξ (S (gnsRep hφ a ξ)) + inner ℂ ξ (gnsRep hφ a ξ - S (gnsRep hφ a ξ)) = φ a
    rw [← inner_add_right, add_sub_cancel, gns_inner_vec]
  have hψ₁_eq : ψ₁ = (c : ℂ) • φ := by
    by_cases hc0 : c = 0
    · refine ContinuousLinearMap.ext fun a => ?_
      have hbd := gns_pos_functional_norm_le hφ hcomm hSadj hSlo a
      change ‖ψ₁ a‖ ≤ c * ‖a‖ at hbd
      rw [hc0, zero_mul] at hbd
      have h0 : ψ₁ a = 0 := norm_eq_zero.mp (le_antisymm hbd (norm_nonneg _))
      simp [hc0, h0]
    · by_cases hc1 : c = 1
      · have hψ₂_0 : ψ₂ = 0 := by
          refine ContinuousLinearMap.ext fun a => ?_
          have h := gns_pos_functional_norm_le hφ hTcomm hTadj hTlo a
          have hTξ : (inner ℂ ξ (T ξ)).re = 1 - c := by
            change (inner ℂ ξ (ξ - S ξ)).re = 1 - c
            rw [inner_sub_right, Complex.sub_re, inner_self_eq_norm_sq_to_K, hξ1]
            simp [c]
          rw [hTξ, hc1, sub_self, zero_mul] at h
          exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
        rw [hψ₂_0, add_zero] at hsum
        simp [hc1, hsum]
      · have hcp : 0 < c := lt_of_le_of_ne hc_lo (Ne.symm hc0)
        have hlt1 : c < 1 := lt_of_le_of_ne hc_hi hc1
        have h1cp : 0 < 1 - c := sub_pos.mpr hlt1
        let η₁ : Dual := ((c⁻¹ : ℝ) : ℂ) • ψ₁
        let η₂ : Dual := (((1 - c)⁻¹ : ℝ) : ℂ) • ψ₂
        have hη₁ : IsState η₁ := by
          refine ⟨?_, ?_⟩
          · change ((c⁻¹ : ℝ) : ℂ) * inner ℂ ξ (S (gnsRep hφ (ContinuousLinearMap.id ℂ Ell2) ξ)) = 1
            rw [gnsRep_id, ContinuousLinearMap.id_apply, hc_eq]
            exact_mod_cast inv_mul_cancel₀ hcp.ne'
          · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => ?_
            rw [one_mul]
            change ‖((c⁻¹ : ℝ) : ℂ) * ψ₁ a‖ ≤ ‖a‖
            rw [Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hcp.le)]
            have hbd := gns_pos_functional_norm_le hφ hcomm hSadj hSlo a
            calc c⁻¹ * ‖ψ₁ a‖ ≤ c⁻¹ * (c * ‖a‖) :=
                  mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hcp.le)
              _ = ‖a‖ := by field_simp
        have hη₂ : IsState η₂ := by
          refine ⟨?_, ?_⟩
          · change (((1 - c)⁻¹ : ℝ) : ℂ) *
              inner ℂ ξ (T (gnsRep hφ (ContinuousLinearMap.id ℂ Ell2) ξ)) = 1
            rw [gnsRep_id, ContinuousLinearMap.id_apply]
            have hTξ : inner ℂ ξ (T ξ) = ((1 - c : ℝ) : ℂ) := by
              change inner ℂ ξ (ξ - S ξ) = _
              rw [inner_sub_right, inner_self_eq_norm_sq_to_K, hξ1, hc_eq]
              simp
            rw [hTξ]
            exact_mod_cast inv_mul_cancel₀ h1cp.ne'
          · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => ?_
            rw [one_mul]
            change ‖(((1 - c)⁻¹ : ℝ) : ℂ) * ψ₂ a‖ ≤ ‖a‖
            rw [Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr h1cp.le)]
            have hbd : ‖ψ₂ a‖ ≤ (1 - c) * ‖a‖ := by
              have h := gns_pos_functional_norm_le hφ hTcomm hTadj hTlo a
              have hTξ : (inner ℂ ξ (T ξ)).re = 1 - c := by
                change (inner ℂ ξ (ξ - S ξ)).re = 1 - c
                rw [inner_sub_right, Complex.sub_re, inner_self_eq_norm_sq_to_K, hξ1]
                simp [c]
              rwa [hTξ] at h
            calc (1 - c)⁻¹ * ‖ψ₂ a‖ ≤ (1 - c)⁻¹ * ((1 - c) * ‖a‖) :=
                  mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr h1cp.le)
              _ = ‖a‖ := by field_simp
        have hconv : φ = c • η₁ + (1 - c) • η₂ := by
          rw [← hsum]
          refine ContinuousLinearMap.ext fun a => ?_
          change ψ₁ a + ψ₂ a = (c : ℂ) * (((c⁻¹ : ℝ) : ℂ) * ψ₁ a) +
            ((1 - c : ℝ) : ℂ) * ((((1 - c)⁻¹ : ℝ) : ℂ) * ψ₂ a)
          have h1 : (c : ℂ) * ((c⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ hcp.ne'
          have h2 : ((1 - c : ℝ) : ℂ) * (((1 - c)⁻¹ : ℝ) : ℂ) = 1 := by
            exact_mod_cast mul_inv_cancel₀ h1cp.ne'
          rw [← mul_assoc, h1, one_mul, ← mul_assoc, h2, one_mul]
        have hη₁_eq : η₁ = φ := hpure.2 η₁ η₂ c hcp hlt1 hη₁ hη₂ hconv
        refine ContinuousLinearMap.ext fun a => ?_
        have h := congrArg (fun f : Dual => (c : ℂ) * f a) hη₁_eq
        dsimp only [η₁] at h
        change (c : ℂ) * (((c⁻¹ : ℝ) : ℂ) * ψ₁ a) = (c : ℂ) * φ a at h
        have h1 : (c : ℂ) * ((c⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ hcp.ne'
        rw [← mul_assoc, h1, one_mul] at h
        exact h
  refine ⟨c, gns_ext_clm hφ fun b => ?_⟩
  refine ext_inner_left ℂ fun v => ?_
  have hdense : ∀ a : Op,
      inner ℂ (gnsRep hφ a ξ) (S (gnsRep hφ b ξ)) =
      inner ℂ (gnsRep hφ a ξ)
        (((c : ℂ) • ContinuousLinearMap.id ℂ (GNSHilb hφ)) (gnsRep hφ b ξ)) := by
    intro a
    have h1 : inner ℂ (gnsRep hφ a ξ) (S (gnsRep hφ b ξ)) = ψ₁ ((adj a).comp b) := by
      change inner ℂ (gnsRep hφ a ξ) (S (gnsRep hφ b ξ)) =
        inner ℂ ξ (S (gnsRep hφ ((adj a).comp b) ξ))
      rw [gnsRep_comp, ContinuousLinearMap.comp_apply, ← gnsRep_adjoint]
      have hc1 := congrArg
        (fun L : GNSHilb hφ →L[ℂ] GNSHilb hφ => L (gnsRep hφ b ξ)) (hcomm (adj a))
      rw [← gnsRep_adjoint] at hc1
      change S (ContinuousLinearMap.adjoint (gnsRep hφ a) (gnsRep hφ b ξ)) =
        ContinuousLinearMap.adjoint (gnsRep hφ a) (S (gnsRep hφ b ξ)) at hc1
      change inner ℂ (gnsRep hφ a ξ) (S (gnsRep hφ b ξ)) =
        inner ℂ ξ (S (ContinuousLinearMap.adjoint (gnsRep hφ a) (gnsRep hφ b ξ)))
      rw [hc1, ContinuousLinearMap.adjoint_inner_right]
    have h2 : inner ℂ (gnsRep hφ a ξ) (gnsRep hφ b ξ) = φ ((adj a).comp b) := by
      rw [gnsRep_vec, gnsRep_vec, gns_inner_coe]
    rw [h1, hψ₁_eq]
    change (c : ℂ) * φ ((adj a).comp b) = inner ℂ (gnsRep hφ a ξ) ((c : ℂ) • gnsRep hφ b ξ)
    rw [inner_smul_right, h2]
  exact congrFun ((gns_denseRange hφ).equalizer
    (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
    (funext hdense)) v

lemma gns_commutant_eq_scalar {φ : Dual} (hφ : StateData φ) (hpure : IsPureState φ)
    {S : GNSHilb hφ →L[ℂ] GNSHilb hφ}
    (hcomm : ∀ a : Op, S.comp (gnsRep hφ a) = (gnsRep hφ a).comp S) :
    ∃ c : ℂ, S = c • ContinuousLinearMap.id ℂ (GNSHilb hφ) := by
  have hcomm_adj : ∀ a : Op,
      (ContinuousLinearMap.adjoint S).comp (gnsRep hφ a) =
      (gnsRep hφ a).comp (ContinuousLinearMap.adjoint S) := fun a => by
    have h := congrArg ContinuousLinearMap.adjoint (hcomm (adj a))
    simp only [ContinuousLinearMap.adjoint_comp, gnsRep_adjoint, adj_adj] at h
    exact h.symm
  have hsa : ∀ R : GNSHilb hφ →L[ℂ] GNSHilb hφ,
      (∀ a : Op, R.comp (gnsRep hφ a) = (gnsRep hφ a).comp R) →
      ContinuousLinearMap.adjoint R = R →
      ∃ r : ℝ, R = (r : ℂ) • ContinuousLinearMap.id ℂ (GNSHilb hφ) := by
    intro R hRc hRadj
    let d : ℝ := 2 * ‖R‖ + 1
    have hd_pos : 0 < d := by positivity
    let U : GNSHilb hφ →L[ℂ] GNSHilb hφ :=
      ((d⁻¹ : ℝ) : ℂ) • (R + (‖R‖ : ℂ) • ContinuousLinearMap.id ℂ (GNSHilb hφ))
    have hUc : ∀ a : Op, U.comp (gnsRep hφ a) = (gnsRep hφ a).comp U := fun a => by
      refine ContinuousLinearMap.ext fun v => ?_
      have h := congrArg (fun L : GNSHilb hφ →L[ℂ] GNSHilb hφ => L v) (hRc a)
      change R (gnsRep hφ a v) = gnsRep hφ a (R v) at h
      change ((d⁻¹ : ℝ) : ℂ) • (R (gnsRep hφ a v) + (‖R‖ : ℂ) • gnsRep hφ a v) =
        gnsRep hφ a (((d⁻¹ : ℝ) : ℂ) • (R v + (‖R‖ : ℂ) • v))
      rw [map_smul, map_add, map_smul, ← h]
    have hUadj : ContinuousLinearMap.adjoint U = U := by
      have hid : ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℂ (GNSHilb hφ)) =
          ContinuousLinearMap.id ℂ (GNSHilb hφ) := by
        refine ContinuousLinearMap.ext fun v => ext_inner_right ℂ fun w => ?_
        rw [ContinuousLinearMap.adjoint_inner_left]; rfl
      simp only [U, ContinuousLinearMap.adjoint.map_smulₛₗ, map_add, hRadj, hid,
        Complex.conj_ofReal]
    have hRbd : ∀ v : GNSHilb hφ, |(inner ℂ v (R v)).re| ≤ ‖R‖ * ‖v‖ ^ 2 := fun v => by
      calc |(inner ℂ v (R v)).re| ≤ ‖inner ℂ v (R v)‖ := Complex.abs_re_le_norm _
        _ ≤ ‖v‖ * ‖R v‖ := norm_inner_le_norm _ _
        _ ≤ ‖v‖ * (‖R‖ * ‖v‖) := mul_le_mul_of_nonneg_left (R.le_opNorm v) (norm_nonneg v)
        _ = ‖R‖ * ‖v‖ ^ 2 := by ring
    have hUre : ∀ v : GNSHilb hφ,
        (inner ℂ v (U v)).re = d⁻¹ * ((inner ℂ v (R v)).re + ‖R‖ * ‖v‖ ^ 2) := fun v => by
      change (inner ℂ v (((d⁻¹ : ℝ) : ℂ) • (R v + (‖R‖ : ℂ) • v))).re = _
      rw [inner_smul_right, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
      simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      have hsq : ((‖v‖ : ℂ) ^ 2).re = ‖v‖ ^ 2 := by
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      change d⁻¹ * ((inner ℂ v (R v)).re + ‖R‖ * ((‖v‖ : ℂ) ^ 2).re) = _
      rw [hsq]
    obtain ⟨c, hc⟩ := gns_commutant_pos_scalar hφ hpure hUc hUadj
      (fun v => by
        rw [hUre]
        exact mul_nonneg (inv_nonneg.mpr hd_pos.le) (by linarith [(abs_le.mp (hRbd v)).1]))
      (fun v => by
        rw [hUre]
        have h1 : (inner ℂ v (R v)).re + ‖R‖ * ‖v‖ ^ 2 ≤ d * ‖v‖ ^ 2 := by
          have := (abs_le.mp (hRbd v)).2
          dsimp [d]; nlinarith [sq_nonneg ‖v‖]
        calc d⁻¹ * ((inner ℂ v (R v)).re + ‖R‖ * ‖v‖ ^ 2)
            ≤ d⁻¹ * (d * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hd_pos.le)
          _ = ‖v‖ ^ 2 := by field_simp)
    refine ⟨d * c - ‖R‖, ContinuousLinearMap.ext fun v => ?_⟩
    have hv := congrArg (fun L : GNSHilb hφ →L[ℂ] GNSHilb hφ => (d : ℂ) • L v) hc
    change (d : ℂ) • (((d⁻¹ : ℝ) : ℂ) • (R v + (‖R‖ : ℂ) • v)) = (d : ℂ) • ((c : ℂ) • v) at hv
    rw [smul_smul, smul_smul] at hv
    have hd1 : (d : ℂ) * ((d⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ hd_pos.ne'
    rw [hd1, one_smul] at hv
    change R v = ((d * c - ‖R‖ : ℝ) : ℂ) • v
    have hsub : R v = ((d : ℂ) * (c : ℂ)) • v - (‖R‖ : ℂ) • v := eq_sub_of_add_eq hv
    rw [hsub, ← sub_smul]; push_cast; rfl
  let R₁ : GNSHilb hφ →L[ℂ] GNSHilb hφ := (1 / 2 : ℂ) • (S + ContinuousLinearMap.adjoint S)
  let R₂ : GNSHilb hφ →L[ℂ] GNSHilb hφ := (-(Complex.I / 2)) • (S - ContinuousLinearMap.adjoint S)
  have hR₁c : ∀ a : Op, R₁.comp (gnsRep hφ a) = (gnsRep hφ a).comp R₁ := fun a => by
    refine ContinuousLinearMap.ext fun v => ?_
    have h1 := congrArg (fun L : GNSHilb hφ →L[ℂ] GNSHilb hφ => L v) (hcomm a)
    have h2 := congrArg (fun L : GNSHilb hφ →L[ℂ] GNSHilb hφ => L v) (hcomm_adj a)
    change S (gnsRep hφ a v) = gnsRep hφ a (S v) at h1
    change ContinuousLinearMap.adjoint S (gnsRep hφ a v) =
      gnsRep hφ a (ContinuousLinearMap.adjoint S v) at h2
    change (1 / 2 : ℂ) • (S (gnsRep hφ a v) + ContinuousLinearMap.adjoint S (gnsRep hφ a v)) =
      gnsRep hφ a ((1 / 2 : ℂ) • (S v + ContinuousLinearMap.adjoint S v))
    rw [map_smul, map_add, ← h1, ← h2]
  have hR₂c : ∀ a : Op, R₂.comp (gnsRep hφ a) = (gnsRep hφ a).comp R₂ := fun a => by
    refine ContinuousLinearMap.ext fun v => ?_
    have h1 := congrArg (fun L : GNSHilb hφ →L[ℂ] GNSHilb hφ => L v) (hcomm a)
    have h2 := congrArg (fun L : GNSHilb hφ →L[ℂ] GNSHilb hφ => L v) (hcomm_adj a)
    change S (gnsRep hφ a v) = gnsRep hφ a (S v) at h1
    change ContinuousLinearMap.adjoint S (gnsRep hφ a v) =
      gnsRep hφ a (ContinuousLinearMap.adjoint S v) at h2
    change (-(Complex.I / 2)) •
        (S (gnsRep hφ a v) - ContinuousLinearMap.adjoint S (gnsRep hφ a v)) =
      gnsRep hφ a ((-(Complex.I / 2)) • (S v - ContinuousLinearMap.adjoint S v))
    rw [map_smul, map_sub, ← h1, ← h2]
  have hR₁adj : ContinuousLinearMap.adjoint R₁ = R₁ := by
    simp only [R₁, ContinuousLinearMap.adjoint.map_smulₛₗ, map_add,
      ContinuousLinearMap.adjoint_adjoint]
    have hc : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by rw [map_div₀, map_one, map_ofNat]
    rw [hc, add_comm]
  have hR₂adj : ContinuousLinearMap.adjoint R₂ = R₂ := by
    simp only [R₂, ContinuousLinearMap.adjoint.map_smulₛₗ, map_sub,
      ContinuousLinearMap.adjoint_adjoint]
    have hc : starRingEnd ℂ (-(Complex.I / 2)) = Complex.I / 2 := by
      rw [map_neg, map_div₀, Complex.conj_I, map_ofNat, neg_div, neg_neg]
    rw [hc, ← neg_sub, smul_neg, ← neg_smul]
  obtain ⟨r₁, hr₁⟩ := hsa R₁ hR₁c hR₁adj
  obtain ⟨r₂, hr₂⟩ := hsa R₂ hR₂c hR₂adj
  refine ⟨(r₁ : ℂ) + Complex.I * (r₂ : ℂ), ContinuousLinearMap.ext fun v => ?_⟩
  have hS : S v = R₁ v + Complex.I • R₂ v := by
    change S v = (1 / 2 : ℂ) • (S v + ContinuousLinearMap.adjoint S v) +
      Complex.I • (-(Complex.I / 2) • (S v - ContinuousLinearMap.adjoint S v))
    rw [smul_smul]
    have hI : Complex.I * -(Complex.I / 2) = 1 / 2 := by
      calc Complex.I * -(Complex.I / 2) = -(Complex.I * Complex.I) / 2 := by ring
        _ = 1 / 2 := by simp
    rw [hI]; module
  rw [hS, hr₁, hr₂]
  change (r₁ : ℂ) • v + Complex.I • ((r₂ : ℂ) • v) = ((r₁ : ℂ) + Complex.I * (r₂ : ℂ)) • v
  rw [smul_smul, ← add_smul]

def RepEquiv {φ ψ : Dual} (hφ : StateData φ) (hψ : StateData ψ) : Prop :=
  ∃ W : GNSHilb hφ ≃ₗᵢ[ℂ] GNSHilb hψ,
    ∀ (a : Op) (v : GNSHilb hφ), W (gnsRep hφ a v) = gnsRep hψ a (W v)

lemma gns_intertwiner_eq_zero {φ ψ : Dual} (hφ : StateData φ) (hψ : StateData ψ)
    (hpureφ : IsPureState φ) (hpureψ : IsPureState ψ)
    (hne : ¬ RepEquiv hφ hψ)
    {U : GNSHilb hφ →L[ℂ] GNSHilb hψ}
    (hU : ∀ a : Op, U.comp (gnsRep hφ a) = (gnsRep hψ a).comp U) :
    U = 0 := by
  have hUadj : ∀ a : Op, (ContinuousLinearMap.adjoint U).comp (gnsRep hψ a) =
      (gnsRep hφ a).comp (ContinuousLinearMap.adjoint U) := fun a => by
    have h := congrArg ContinuousLinearMap.adjoint (hU (adj a))
    simp only [ContinuousLinearMap.adjoint_comp, gnsRep_adjoint, adj_adj] at h
    exact h.symm
  have hcomm1 : ∀ a : Op,
      ((ContinuousLinearMap.adjoint U).comp U).comp (gnsRep hφ a) =
      (gnsRep hφ a).comp ((ContinuousLinearMap.adjoint U).comp U) := fun a => by
    rw [ContinuousLinearMap.comp_assoc, hU a, ← ContinuousLinearMap.comp_assoc, hUadj a,
      ContinuousLinearMap.comp_assoc]
  have hcomm2 : ∀ a : Op,
      (U.comp (ContinuousLinearMap.adjoint U)).comp (gnsRep hψ a) =
      (gnsRep hψ a).comp (U.comp (ContinuousLinearMap.adjoint U)) := fun a => by
    rw [ContinuousLinearMap.comp_assoc, hUadj a, ← ContinuousLinearMap.comp_assoc, hU a,
      ContinuousLinearMap.comp_assoc]
  obtain ⟨c₁, hc₁⟩ := gns_commutant_eq_scalar hφ hpureφ hcomm1
  obtain ⟨c₂, hc₂⟩ := gns_commutant_eq_scalar hψ hpureψ hcomm2
  by_cases hc₁0 : c₁ = 0
  · rw [hc₁0, zero_smul] at hc₁
    refine ContinuousLinearMap.ext fun v => ?_
    have h0 : ‖U v‖ ^ 2 = 0 := by
      have h1 : inner ℂ (U v) (U v) = (0 : ℂ) := by
        rw [← ContinuousLinearMap.adjoint_inner_right]
        have := congrArg (fun L : GNSHilb hφ →L[ℂ] GNSHilb hφ => L v) hc₁
        change ContinuousLinearMap.adjoint U (U v) = 0 at this
        rw [this, inner_zero_right]
      rw [inner_self_eq_norm_sq_to_K] at h1
      have := congrArg Complex.re h1
      have hre : ((‖U v‖ : ℂ) ^ 2).re = ‖U v‖ ^ 2 := by
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      change ((‖U v‖ : ℂ) ^ 2).re = 0 at this
      linarith
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (U v)])
  · exfalso
    have hnorm_U : ∀ v : GNSHilb hφ, ((‖U v‖ ^ 2 : ℝ) : ℂ) = c₁ * ((‖v‖ ^ 2 : ℝ) : ℂ) := fun v => by
      have h1 : inner ℂ (U v) (U v) = c₁ * inner ℂ v v := by
        rw [← ContinuousLinearMap.adjoint_inner_right]
        have := congrArg (fun L : GNSHilb hφ →L[ℂ] GNSHilb hφ => L v) hc₁
        change ContinuousLinearMap.adjoint U (U v) = c₁ • v at this
        rw [this, inner_smul_right]
      simpa [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow] using h1
    have hc₁_eq : c₁ = ((‖U (gnsVec hφ)‖ ^ 2 : ℝ) : ℂ) := by
      have := hnorm_U (gnsVec hφ)
      rw [gnsVec_norm, one_pow, Complex.ofReal_one, mul_one] at this
      exact this.symm
    let r : ℝ := ‖U (gnsVec hφ)‖
    have hr_pos : 0 < r := by
      by_contra hr0
      have : r = 0 := le_antisymm (not_lt.mp hr0) (norm_nonneg _)
      apply hc₁0; rw [hc₁_eq, show ‖U (gnsVec hφ)‖ = 0 from this]; simp
    have hU_norm_eq : ∀ v : GNSHilb hφ, ‖U v‖ = r * ‖v‖ := fun v => by
      have h := congrArg Complex.re (hnorm_U v)
      rw [hc₁_eq] at h
      simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at h
      have hsq : ‖U v‖ ^ 2 = (r * ‖v‖) ^ 2 := by rw [mul_pow]; exact h
      nlinarith [norm_nonneg (U v), mul_nonneg hr_pos.le (norm_nonneg v)]
    have hc₂_eq : c₂ = c₁ := by
      have h1 : U (ContinuousLinearMap.adjoint U (U (gnsVec hφ))) = c₂ • U (gnsVec hφ) :=
        congrArg (fun L : GNSHilb hψ →L[ℂ] GNSHilb hψ => L (U (gnsVec hφ))) hc₂
      have h2 : ContinuousLinearMap.adjoint U (U (gnsVec hφ)) = c₁ • gnsVec hφ :=
        congrArg (fun L : GNSHilb hφ →L[ℂ] GNSHilb hφ => L (gnsVec hφ)) hc₁
      rw [h2, U.map_smul] at h1
      have hne0 : U (gnsVec hφ) ≠ 0 := norm_pos_iff.mp hr_pos
      exact smul_left_injective ℂ hne0 h1.symm
    let V : GNSHilb hφ →ₗ[ℂ] GNSHilb hψ := (((r⁻¹ : ℝ) : ℂ) • U).toLinearMap
    let Vinv : GNSHilb hψ →ₗ[ℂ] GNSHilb hφ :=
      (((r⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.adjoint U).toLinearMap
    have hV_norm : ∀ v : GNSHilb hφ, ‖V v‖ = ‖v‖ := fun v => by
      change ‖((r⁻¹ : ℝ) : ℂ) • U v‖ = ‖v‖
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), hU_norm_eq]
      field_simp
    have hleft : ∀ v : GNSHilb hφ, Vinv (V v) = v := fun v => by
      change ((r⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.adjoint U (((r⁻¹ : ℝ) : ℂ) • U v) = v
      rw [map_smul, smul_smul]
      have h := congrArg (fun L : GNSHilb hφ →L[ℂ] GNSHilb hφ => L v) hc₁
      change ContinuousLinearMap.adjoint U (U v) = c₁ • v at h
      rw [h, smul_smul, hc₁_eq]
      have h1 : ((r⁻¹ : ℝ) : ℂ) * ((r⁻¹ : ℝ) : ℂ) * ((r ^ 2 : ℝ) : ℂ) = 1 := by
        exact_mod_cast (by field_simp : r⁻¹ * r⁻¹ * r ^ 2 = 1)
      change (((r⁻¹ : ℝ) : ℂ) * ((r⁻¹ : ℝ) : ℂ) * ((r ^ 2 : ℝ) : ℂ)) • v = v
      rw [h1, one_smul]
    have hright : ∀ w : GNSHilb hψ, V (Vinv w) = w := fun w => by
      change ((r⁻¹ : ℝ) : ℂ) • U (((r⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.adjoint U w) = w
      rw [map_smul, smul_smul]
      have h := congrArg (fun L : GNSHilb hψ →L[ℂ] GNSHilb hψ => L w) hc₂
      change U (ContinuousLinearMap.adjoint U w) = c₂ • w at h
      rw [h, smul_smul, hc₂_eq, hc₁_eq]
      have h1 : ((r⁻¹ : ℝ) : ℂ) * ((r⁻¹ : ℝ) : ℂ) * ((r ^ 2 : ℝ) : ℂ) = 1 := by
        exact_mod_cast (by field_simp : r⁻¹ * r⁻¹ * r ^ 2 = 1)
      change (((r⁻¹ : ℝ) : ℂ) * ((r⁻¹ : ℝ) : ℂ) * ((r ^ 2 : ℝ) : ℂ)) • w = w
      rw [h1, one_smul]
    let W : GNSHilb hφ ≃ₗᵢ[ℂ] GNSHilb hψ :=
      { toLinearEquiv := LinearEquiv.ofLinearMap V Vinv
          (LinearMap.ext hright) (LinearMap.ext hleft)
        norm_map' := hV_norm }
    refine hne ⟨W, fun a v => ?_⟩
    change ((r⁻¹ : ℝ) : ℂ) • U (gnsRep hφ a v) = gnsRep hψ a (((r⁻¹ : ℝ) : ℂ) • U v)
    have h := congrArg (fun L : GNSHilb hφ →L[ℂ] GNSHilb hψ => L v) (hU a)
    change U (gnsRep hφ a v) = gnsRep hψ a (U v) at h
    rw [h, map_smul]

lemma card_gnsHilb_le (hOp : #Op ≤ Cardinal.continuum) {φ : Dual} (hφ : StateData φ) :
    #(GNSHilb hφ) ≤ Cardinal.continuum := by
  classical
  have hex : ∀ v : GNSHilb hφ, ∃ s : ℕ → Op,
      Tendsto (fun n => gnsRep hφ (s n) (gnsVec hφ)) atTop (𝓝 v) := by
    intro v
    have hmem : ∀ n : ℕ, ∃ a : Op, dist (gnsRep hφ a (gnsVec hφ)) v < (1 : ℝ) / (n + 1) := by
      intro n
      have hd := Metric.mem_closure_iff.mp ((gns_denseRange hφ) v) (1 / (n + 1)) (by positivity)
      obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hd
      exact ⟨a, by rwa [dist_comm]⟩
    refine ⟨fun n => Classical.choose (hmem n), ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    calc dist (gnsRep hφ (Classical.choose (hmem n)) (gnsVec hφ)) v
        < 1 / ((n : ℝ) + 1) := Classical.choose_spec (hmem n)
      _ ≤ 1 / ((N : ℝ) + 1) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          exact_mod_cast Nat.add_le_add_right hn 1
      _ < ε := hN
  let seqOf : GNSHilb hφ → (ℕ → Op) := fun v => Classical.choose (hex v)
  have hinj : Function.Injective seqOf := by
    intro v₁ v₂ h
    have h1 := Classical.choose_spec (hex v₁)
    have h2 := Classical.choose_spec (hex v₂)
    change Tendsto (fun n => gnsRep hφ (seqOf v₁ n) (gnsVec hφ)) atTop (𝓝 v₁) at h1
    change Tendsto (fun n => gnsRep hφ (seqOf v₂ n) (gnsVec hφ)) atTop (𝓝 v₂) at h2
    rw [h] at h1
    exact tendsto_nhds_unique h1 h2
  calc #(GNSHilb hφ) ≤ #(ℕ → Op) := Cardinal.mk_le_of_injective hinj
    _ = #Op ^ Cardinal.aleph0 := by simp
    _ ≤ Cardinal.continuum ^ Cardinal.aleph0 := Cardinal.power_le_power_right hOp
    _ = Cardinal.continuum := by
      rw [← Cardinal.two_power_aleph0, ← Cardinal.power_mul, Cardinal.aleph0_mul_aleph0]

lemma exists_inequiv_pure_state_family (hOp : #Op ≤ Cardinal.continuum)
    (hUltra : #(Ultrafilter ℕ) = 2 ^ Cardinal.continuum)
    (φ₀ : Ultrafilter ℕ → Dual) (hφ₀ : ∀ U, StateData (φ₀ U))
    (hpure₀ : ∀ U, IsPureState (φ₀ U)) (hinj₀ : Function.Injective φ₀) :
    ∃ (Λ : Type) (φ : Λ → Dual) (hφ : ∀ α, StateData (φ α)),
      (∀ α, IsPureState (φ α)) ∧
      (∀ α β, α ≠ β → ¬ RepEquiv (hφ α) (hφ β)) ∧
      Nonempty (Λ ≃ Ultrafilter ℕ) := by
  classical
  let s : Setoid (Ultrafilter ℕ) :=
    { r := fun U V => RepEquiv (hφ₀ U) (hφ₀ V)
      iseqv :=
        { refl := fun U => ⟨LinearIsometryEquiv.refl ℂ (GNSHilb (hφ₀ U)), fun _ _ => rfl⟩
          symm := fun {U V} ⟨W, hW⟩ => ⟨W.symm, fun a v => by
            have h := congrArg W.symm (hW a (W.symm v))
            simp only [LinearIsometryEquiv.symm_apply_apply,
              LinearIsometryEquiv.apply_symm_apply] at h
            exact h.symm⟩
          trans := fun {U V Z} ⟨W₁, h₁⟩ ⟨W₂, h₂⟩ => ⟨W₁.trans W₂, fun a v => by
            change W₂ (W₁ (gnsRep (hφ₀ U) a v)) = gnsRep (hφ₀ Z) a (W₂ (W₁ v))
            rw [h₁, h₂]⟩ } }
  let Λ : Type := Quotient s
  let rep : Λ → Ultrafilter ℕ := fun α => Quotient.out α
  have hfib : ∀ α : Λ, #{V : Ultrafilter ℕ // Quotient.mk s V = α} ≤ Cardinal.continuum := by
    intro α
    have heqv : ∀ V : {V : Ultrafilter ℕ // Quotient.mk s V = α},
        RepEquiv (hφ₀ V.1) (hφ₀ (rep α)) := fun V => by
      have h1 : Quotient.mk s V.1 = Quotient.mk s (rep α) := by
        rw [V.2, Quotient.out_eq]
      exact Quotient.exact h1
    let emb : {V : Ultrafilter ℕ // Quotient.mk s V = α} → GNSHilb (hφ₀ (rep α)) :=
      fun V => (Classical.choose (heqv V)) (gnsVec (hφ₀ V.1))
    have hemb_inj : Function.Injective emb := by
      intro V₁ V₂ h
      apply Subtype.ext
      apply hinj₀
      refine ContinuousLinearMap.ext fun a => ?_
      have hval : ∀ V : {V : Ultrafilter ℕ // Quotient.mk s V = α},
          φ₀ V.1 a = inner ℂ (emb V) (gnsRep (hφ₀ (rep α)) a (emb V)) := fun V => by
        let W := Classical.choose (heqv V)
        have hW := Classical.choose_spec (heqv V)
        rw [← gns_inner_vec (hφ₀ V.1) a, ← W.inner_map_map, hW]
      rw [hval V₁, hval V₂, h]
    exact (Cardinal.mk_le_of_injective hemb_inj).trans (card_gnsHilb_le hOp (hφ₀ (rep α)))
  have hle : #Λ ≤ 2 ^ Cardinal.continuum := by
    rw [← hUltra]
    exact Cardinal.mk_quotient_le
  have hge : 2 ^ Cardinal.continuum ≤ #Λ := by
    have hsum : 2 ^ Cardinal.continuum ≤ #Λ * Cardinal.continuum := by
      rw [← hUltra]
      have h1 : #(Ultrafilter ℕ) = Cardinal.sum (fun α : Λ =>
          #{V : Ultrafilter ℕ // Quotient.mk s V = α}) := by
        rw [← Cardinal.mk_sigma]
        exact Cardinal.mk_congr (Equiv.sigmaFiberEquiv (Quotient.mk s)).symm
      rw [h1]
      calc Cardinal.sum (fun α : Λ => #{V : Ultrafilter ℕ // Quotient.mk s V = α})
          ≤ Cardinal.sum (fun _ : Λ => Cardinal.continuum) := Cardinal.sum_le_sum _ _ hfib
        _ = #Λ * Cardinal.continuum := by simp
    by_contra hlt
    push Not at hlt
    by_cases hle_c : #Λ ≤ Cardinal.continuum
    · have hbad : 2 ^ Cardinal.continuum ≤ Cardinal.continuum := by
        calc 2 ^ Cardinal.continuum ≤ #Λ * Cardinal.continuum := hsum
          _ ≤ Cardinal.continuum * Cardinal.continuum :=
              mul_le_mul_of_nonneg_right hle_c zero_le
          _ = Cardinal.continuum := by
              rw [Cardinal.mul_eq_self Cardinal.aleph0_le_continuum]
      exact not_lt_of_ge hbad (Cardinal.cantor Cardinal.continuum)
    · push Not at hle_c
      have hinf : Cardinal.aleph0 ≤ #Λ := Cardinal.aleph0_le_continuum.trans hle_c.le
      have hmul : #Λ * Cardinal.continuum = #Λ :=
        Cardinal.mul_eq_left hinf hle_c.le
          (Cardinal.aleph0_pos.trans_le Cardinal.aleph0_le_continuum).ne'
      rw [hmul] at hsum
      exact not_lt_of_ge hsum hlt
  have hcard : #Λ = #(Ultrafilter ℕ) := (le_antisymm hle hge).trans hUltra.symm
  refine ⟨Λ, fun α => φ₀ (rep α), fun α => hφ₀ (rep α), fun α => hpure₀ (rep α), ?_,
    Cardinal.eq.mp hcard⟩
  intro α β hne hrep
  apply hne
  have h1 : Quotient.mk s (rep α) = Quotient.mk s (rep β) := Quotient.sound hrep
  simpa [rep] using h1


/-! ### Section 5A: Rational-Resolvent Unit-Ball Contraction `2 h (1 + h²)^{-1}` -/

lemma exists_inv_one_add_sq {h : Op} (hh : adj h = h) :
    ∃ r : Op,
      (ContinuousLinearMap.id ℂ Ell2 + h.comp h).comp r = ContinuousLinearMap.id ℂ Ell2 ∧
      r.comp (ContinuousLinearMap.id ℂ Ell2 + h.comp h) = ContinuousLinearMap.id ℂ Ell2 := by
  let B : Op := ContinuousLinearMap.id ℂ Ell2 + h.comp h
  have hB_lower : ∀ ξ : Ell2, ‖ξ‖ ≤ ‖B ξ‖ := fun ξ => by
    have hre : ‖ξ‖ ^ 2 ≤ (inner ℂ ξ (B ξ)).re := by
      change ‖ξ‖ ^ 2 ≤ (inner ℂ ξ (ξ + h (h ξ))).re
      rw [inner_add_right, ← adj_inner_left, hh, inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K]
      have h1 : (((‖ξ‖ : ℂ) ^ 2) + ((‖h ξ‖ : ℂ) ^ 2)).re = ‖ξ‖ ^ 2 + ‖h ξ‖ ^ 2 := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, Complex.ofReal_re]
      change ‖ξ‖ ^ 2 ≤ (((‖ξ‖ : ℂ) ^ 2) + ((‖h ξ‖ : ℂ) ^ 2)).re
      rw [h1]; linarith [sq_nonneg ‖h ξ‖]
    have hcs : (inner ℂ ξ (B ξ)).re ≤ ‖ξ‖ * ‖B ξ‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm ξ (B ξ))
    by_cases hξ : ‖ξ‖ = 0
    · rw [hξ]; exact norm_nonneg _
    · have hpos : 0 < ‖ξ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hξ)
      nlinarith
  have hker : LinearMap.ker B.toLinearMap = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro ξ hξ
    have h0 : B ξ = 0 := hξ
    have hle := hB_lower ξ
    rw [h0, norm_zero] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  have hclosed : IsClosed (LinearMap.range B.toLinearMap : Set Ell2) := by
    rw [← closure_eq_iff_isClosed]
    ext y
    constructor
    · intro hy
      have hex : ∀ n : ℕ, ∃ x : Ell2, dist (B x) y < (1 : ℝ) / (n + 1) := fun n => by
        obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.mp hy (1 / (n + 1)) (by positivity)
        exact ⟨x, by rwa [dist_comm]⟩
      let seq : ℕ → Ell2 := fun n => Classical.choose (hex n)
      have hseq : Tendsto (fun n => B (seq n)) atTop (𝓝 y) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun n hn => ?_⟩
        calc dist (B (seq n)) y < 1 / ((n : ℝ) + 1) := Classical.choose_spec (hex n)
          _ ≤ 1 / ((N : ℝ) + 1) :=
              one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
          _ < ε := hN
      have hCauchy : CauchySeq seq := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hseq.cauchySeq) ε hε
        refine ⟨N, fun m hm n hn => ?_⟩
        rw [dist_eq_norm]
        calc ‖seq m - seq n‖ ≤ ‖B (seq m - seq n)‖ := hB_lower _
          _ = dist (B (seq m)) (B (seq n)) := by rw [B.map_sub, dist_eq_norm]
          _ < ε := hN m hm n hn
      obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hCauchy
      have hBx : B x = y := tendsto_nhds_unique (B.continuous.continuousAt.tendsto.comp hx) hseq
      exact ⟨x, hBx⟩
    · exact fun hy => subset_closure hy
  have hrange : LinearMap.range B.toLinearMap = ⊤ := by
    have : CompleteSpace (LinearMap.range B.toLinearMap) := hclosed.completeSpace_coe
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro z hz
    have h0 : inner ℂ (B z) z = 0 := hz (B z) ⟨z, rfl⟩
    have hre : (inner ℂ (B z) z).re = ‖z‖ ^ 2 + ‖h z‖ ^ 2 := by
      change (inner ℂ (z + h (h z)) z).re = _
      rw [inner_add_left, ← adj_inner_right, hh, inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K]
      change ((‖z‖ : ℂ) ^ 2 + (‖h z‖ : ℂ) ^ 2).re = ‖z‖ ^ 2 + ‖h z‖ ^ 2
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, Complex.ofReal_re]
    rw [h0, Complex.zero_re] at hre
    have : ‖z‖ = 0 := by nlinarith [norm_nonneg z, sq_nonneg ‖h z‖]
    exact norm_eq_zero.mp this
  let e : Ell2 ≃L[ℂ] Ell2 := ContinuousLinearEquiv.ofBijective B hker hrange
  refine ⟨e.symm.toContinuousLinearMap, ?_, ?_⟩
  · exact ContinuousLinearMap.ext fun ξ => e.apply_symm_apply ξ
  · exact ContinuousLinearMap.ext fun ξ => e.symm_apply_apply ξ

lemma norm_rational_contraction_le_one {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {h r : H →L[ℂ] H}
    (hh : ContinuousLinearMap.adjoint h = h)
    (hBr : (ContinuousLinearMap.id ℂ H + h.comp h).comp r = ContinuousLinearMap.id ℂ H) :
    ‖r‖ ≤ 1 ∧ ‖(2 : ℂ) • (h.comp r)‖ ≤ 1 := by
  have hident : ∀ ξ : H, let η := r ξ
      ‖ξ‖ ^ 2 = ‖η‖ ^ 2 + 2 * ‖h η‖ ^ 2 + ‖h (h η)‖ ^ 2 := fun ξ => by
    dsimp only
    have hξ : ξ = r ξ + h (h (r ξ)) := by
      have := congrArg (fun L : H →L[ℂ] H => L ξ) hBr
      exact this.symm
    conv_lhs => rw [hξ]
    rw [norm_add_sq (𝕜 := ℂ), RCLike.re_to_complex, ← ContinuousLinearMap.adjoint_inner_left, hh,
      inner_self_eq_norm_sq_to_K]
    have hsq : ((‖h (r ξ)‖ : ℂ) ^ 2).re = ‖h (r ξ)‖ ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    change ‖r ξ‖ ^ 2 + 2 * ((‖h (r ξ)‖ : ℂ) ^ 2).re + ‖h (h (r ξ))‖ ^ 2 = _
    rw [hsq]
  constructor
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => ?_
    rw [one_mul]
    have hi := hident ξ
    dsimp only at hi
    nlinarith [norm_nonneg ξ, norm_nonneg (r ξ), sq_nonneg ‖h (r ξ)‖, sq_nonneg ‖h (h (r ξ))‖]
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => ?_
    rw [one_mul]
    have hi := hident ξ
    dsimp only at hi
    have hsub : ‖r ξ - h (h (r ξ))‖ ^ 2 = ‖r ξ‖ ^ 2 - 2 * ‖h (r ξ)‖ ^ 2 + ‖h (h (r ξ))‖ ^ 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, ← ContinuousLinearMap.adjoint_inner_left, hh,
        inner_self_eq_norm_sq_to_K]
      have hsq : ((‖h (r ξ)‖ : ℂ) ^ 2).re = ‖h (r ξ)‖ ^ 2 := by
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      change ‖r ξ‖ ^ 2 - 2 * ((‖h (r ξ)‖ : ℂ) ^ 2).re + ‖h (h (r ξ))‖ ^ 2 = _
      rw [hsq]
    have hnorm2 : ‖((2 : ℂ) • (h.comp r)) ξ‖ ^ 2 = 4 * ‖h (r ξ)‖ ^ 2 := by
      change ‖(2 : ℂ) • h (r ξ)‖ ^ 2 = _
      rw [norm_smul, Complex.norm_ofNat, mul_pow]; norm_num
    nlinarith [sq_nonneg ‖r ξ - h (h (r ξ))‖, norm_nonneg ξ, norm_nonneg (((2 : ℂ) • (h.comp r)) ξ)]

lemma rational_contraction_approx_proj {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {h r P : H →L[ℂ] H}
    (hh : ContinuousLinearMap.adjoint h = h)
    (hBr : (ContinuousLinearMap.id ℂ H + h.comp h).comp r = ContinuousLinearMap.id ℂ H)
    (hrB : r.comp (ContinuousLinearMap.id ℂ H + h.comp h) = ContinuousLinearMap.id ℂ H)
    (hPidem : P.comp P = P) (v : H) :
    ‖((2 : ℂ) • (h.comp r) - P) v‖ ≤ 2 * ‖(h - P) v‖ + (3 / 2 : ℝ) * ‖(h - P) (P v)‖ := by
  obtain ⟨hr_le, h2hr_le⟩ := norm_rational_contraction_le_one hh hBr
  have hr_comm : h.comp r = r.comp h := by
    have hcommB : h.comp (ContinuousLinearMap.id ℂ H + h.comp h) =
        (ContinuousLinearMap.id ℂ H + h.comp h).comp h := by
      refine ContinuousLinearMap.ext fun u => ?_
      change h (u + h (h u)) = h u + h (h (h u))
      rw [h.map_add]
    calc h.comp r = (r.comp (ContinuousLinearMap.id ℂ H + h.comp h)).comp (h.comp r) := by
            rw [hrB]; rfl
      _ = r.comp (((ContinuousLinearMap.id ℂ H + h.comp h).comp h).comp r) := rfl
      _ = r.comp ((h.comp (ContinuousLinearMap.id ℂ H + h.comp h)).comp r) := by rw [← hcommB]
      _ = r.comp (h.comp ((ContinuousLinearMap.id ℂ H + h.comp h).comp r)) := rfl
      _ = r.comp h := by rw [hBr]; rfl
  have hhr_le : ‖h.comp r‖ ≤ 1 / 2 := by
    have hnorm : ‖(2 : ℂ) • (h.comp r)‖ = 2 * ‖h.comp r‖ := by
      rw [norm_smul, Complex.norm_ofNat]
    linarith
  have hPv : P (P v) = P v := congrArg (fun L : H →L[ℂ] H => L v) hPidem
  have hid : ((2 : ℂ) • (h.comp r) - P) v =
      (2 : ℂ) • r ((h - P) v) - r ((h - P) (P v)) - (h.comp r) ((h - P) (P v)) := by
    have hstep1 : r ((2 : ℂ) • (h v - P v) - (h (P v) - P (P v)) - h (h (P v) - P (P v))) =
        (2 : ℂ) • r (h v - P v) - r (h (P v) - P (P v)) - r (h (h (P v) - P (P v))) := by
      rw [r.map_sub, r.map_sub, r.map_smul]
    have hstep2 : (2 : ℂ) • (h v - P v) - (h (P v) - P (P v)) - h (h (P v) - P (P v)) =
        (2 : ℂ) • h v - (P v + h (h (P v))) := by
      rw [hPv, h.map_sub]
      module
    have hrP : r (P v + h (h (P v))) = P v :=
      congrArg (fun L : H →L[ℂ] H => L (P v)) hrB
    have hr2h : r ((2 : ℂ) • h v) = (2 : ℂ) • h (r v) := by
      rw [r.map_smul]
      exact congrArg ((2 : ℂ) • ·) (congrArg (fun L : H →L[ℂ] H => L v) hr_comm.symm)
    have hrh : r (h (h (P v) - P (P v))) = (h.comp r) (h (P v) - P (P v)) :=
      congrArg (fun L : H →L[ℂ] H => L (h (P v) - P (P v))) hr_comm.symm
    change (2 : ℂ) • h (r v) - P v =
      (2 : ℂ) • r (h v - P v) - r (h (P v) - P (P v)) - (h.comp r) (h (P v) - P (P v))
    rw [← hrh, ← hstep1, hstep2, r.map_sub, hr2h, hrP]
  rw [hid]
  calc ‖(2 : ℂ) • r ((h - P) v) - r ((h - P) (P v)) - (h.comp r) ((h - P) (P v))‖
      ≤ ‖(2 : ℂ) • r ((h - P) v) - r ((h - P) (P v))‖ + ‖(h.comp r) ((h - P) (P v))‖ :=
        norm_sub_le _ _
    _ ≤ ‖(2 : ℂ) • r ((h - P) v)‖ + ‖r ((h - P) (P v))‖ + ‖(h.comp r) ((h - P) (P v))‖ :=
        add_le_add (norm_sub_le _ _) le_rfl
    _ = 2 * ‖r ((h - P) v)‖ + ‖r ((h - P) (P v))‖ + ‖(h.comp r) ((h - P) (P v))‖ := by
        rw [norm_smul, Complex.norm_ofNat]
    _ ≤ 2 * (‖r‖ * ‖(h - P) v‖) + ‖r‖ * ‖(h - P) (P v)‖ + ‖h.comp r‖ * ‖(h - P) (P v)‖ :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left (r.le_opNorm _) zero_le_two)
          (r.le_opNorm _)) ((h.comp r).le_opNorm _)
    _ ≤ 2 * (1 * ‖(h - P) v‖) + 1 * ‖(h - P) (P v)‖ + (1 / 2 : ℝ) * ‖(h - P) (P v)‖ := by
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hr_le (norm_nonneg _)) zero_le_two
        · exact mul_le_mul_of_nonneg_right hr_le (norm_nonneg _)
        · exact mul_le_mul_of_nonneg_right hhr_le (norm_nonneg _)
    _ = 2 * ‖(h - P) v‖ + (3 / 2 : ℝ) * ‖(h - P) (P v)‖ := by ring

/-! ### Section 5B: Abstract Family of Pairwise Inequivalent Irreducible `*`-Representations -/

structure RepFamily (Λ : Type) where
  H : Λ → Type
  [normed : ∀ α, NormedAddCommGroup (H α)]
  [ips : ∀ α, InnerProductSpace ℂ (H α)]
  [complete : ∀ α, CompleteSpace (H α)]
  π : ∀ α, Op → (H α →L[ℂ] H α)
  π_id : ∀ α, π α (ContinuousLinearMap.id ℂ Ell2) = ContinuousLinearMap.id ℂ (H α)
  π_comp : ∀ α a b, π α (a.comp b) = (π α a).comp (π α b)
  π_add : ∀ α a b, π α (a + b) = π α a + π α b
  π_smul : ∀ α (c : ℂ) a, π α (c • a) = c • π α a
  π_adj : ∀ α a, ContinuousLinearMap.adjoint (π α a) = π α (adj a)
  norm_π_le : ∀ α a, ‖π α a‖ ≤ ‖a‖
  commutant_scalar : ∀ (α : Λ) (T : H α →L[ℂ] H α),
    (∀ a : Op, T.comp (π α a) = (π α a).comp T) →
    ∃ c : ℂ, T = c • ContinuousLinearMap.id ℂ (H α)
  intertwiner_zero : ∀ (α β : Λ), α ≠ β → ∀ (U : H α →L[ℂ] H β),
    (∀ a : Op, U.comp (π α a) = (π β a).comp U) → U = 0

local instance repFamilyNormed {Λ : Type} (R : RepFamily Λ) (α : Λ) :
    NormedAddCommGroup (R.H α) := R.normed α
local instance repFamilyIPS {Λ : Type} (R : RepFamily Λ) (α : Λ) :
    InnerProductSpace ℂ (R.H α) := R.ips α
local instance repFamilyComplete {Λ : Type} (R : RepFamily Λ) (α : Λ) :
    CompleteSpace (R.H α) := R.complete α

lemma RepFamily.π_zero {Λ : Type} (R : RepFamily Λ) (α : Λ) : R.π α 0 = 0 := by
  have h := R.π_smul α 0 0
  simpa using h

noncomputable def matCoeff {Λ : Type} (R : RepFamily Λ) (α : Λ) (ξ η : R.H α) : Dual :=
  LinearMap.mkContinuous
    { toFun := fun a => inner ℂ η (R.π α a ξ)
      map_add' := fun a b => by
        rw [R.π_add]; change inner ℂ η (R.π α a ξ + R.π α b ξ) = _
        rw [inner_add_right]
      map_smul' := fun c a => by
        rw [R.π_smul]; change inner ℂ η (c • R.π α a ξ) = c * _
        rw [inner_smul_right] }
    (‖η‖ * ‖ξ‖)
    (fun a => by
      calc ‖inner ℂ η (R.π α a ξ)‖ ≤ ‖η‖ * ‖R.π α a ξ‖ := norm_inner_le_norm _ _
        _ ≤ ‖η‖ * (‖R.π α a‖ * ‖ξ‖) :=
            mul_le_mul_of_nonneg_left ((R.π α a).le_opNorm ξ) (norm_nonneg η)
        _ ≤ ‖η‖ * (‖a‖ * ‖ξ‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (R.norm_π_le α a) (norm_nonneg ξ)) (norm_nonneg η)
        _ = ‖η‖ * ‖ξ‖ * ‖a‖ := by ring)

lemma matCoeff_apply {Λ : Type} (R : RepFamily Λ) (α : Λ) (ξ η : R.H α) (a : Op) :
    matCoeff R α ξ η a = inner ℂ η (R.π α a ξ) := rfl

lemma norm_matCoeff_le {Λ : Type} (R : RepFamily Λ) (α : Λ) (ξ η : R.H α) :
    ‖matCoeff R α ξ η‖ ≤ ‖η‖ * ‖ξ‖ :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg η) (norm_nonneg ξ)) _

lemma matCoeff_add_right {Λ : Type} (R : RepFamily Λ) (α : Λ) (ξ η₁ η₂ : R.H α) :
    matCoeff R α ξ (η₁ + η₂) = matCoeff R α ξ η₁ + matCoeff R α ξ η₂ :=
  ContinuousLinearMap.ext fun a => by
    simp only [matCoeff_apply, inner_add_left]; rfl

lemma matCoeff_smul_right {Λ : Type} (R : RepFamily Λ) (α : Λ) (ξ : R.H α) (c : ℂ) (η : R.H α) :
    matCoeff R α ξ (c • η) = (starRingEnd ℂ c) • matCoeff R α ξ η :=
  ContinuousLinearMap.ext fun a => by
    simp only [matCoeff_apply, inner_smul_left]; rfl

lemma matCoeff_add_left {Λ : Type} (R : RepFamily Λ) (α : Λ) (ξ₁ ξ₂ η : R.H α) :
    matCoeff R α (ξ₁ + ξ₂) η = matCoeff R α ξ₁ η + matCoeff R α ξ₂ η :=
  ContinuousLinearMap.ext fun a => by
    simp only [matCoeff_apply, (R.π α a).map_add, inner_add_right]; rfl

lemma matCoeff_smul_left {Λ : Type} (R : RepFamily Λ) (α : Λ) (c : ℂ) (ξ η : R.H α) :
    matCoeff R α (c • ξ) η = c • matCoeff R α ξ η :=
  ContinuousLinearMap.ext fun a => by
    simp only [matCoeff_apply, (R.π α a).map_smul, inner_smul_right]; rfl

noncomputable def bidualRepVec {Λ : Type} (R : RepFamily Λ) (α : Λ) (Φ : Bidual) (ξ : R.H α) :
    R.H α :=
  (InnerProductSpace.toDual ℂ (R.H α)).symm
    (LinearMap.mkContinuous
      { toFun := fun η => starRingEnd ℂ (Φ (matCoeff R α ξ η))
        map_add' := fun η₁ η₂ => by
          rw [matCoeff_add_right, Φ.map_add, map_add]
        map_smul' := fun c η => by
          rw [matCoeff_smul_right, Φ.map_smul, smul_eq_mul, map_mul,
            Complex.conj_conj]; rfl }
      (‖Φ‖ * ‖ξ‖)
      (fun η => by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [Complex.norm_conj]
        calc ‖Φ (matCoeff R α ξ η)‖ ≤ ‖Φ‖ * ‖matCoeff R α ξ η‖ := doubleDual_le_opNorm Φ _
          _ ≤ ‖Φ‖ * (‖η‖ * ‖ξ‖) :=
              mul_le_mul_of_nonneg_left (norm_matCoeff_le R α ξ η) (norm_nonneg Φ)
          _ = ‖Φ‖ * ‖ξ‖ * ‖η‖ := by ring))

lemma inner_bidualRepVec {Λ : Type} (R : RepFamily Λ) (α : Λ) (Φ : Bidual) (ξ η : R.H α) :
    inner ℂ η (bidualRepVec R α Φ ξ) = Φ (matCoeff R α ξ η) := by
  have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (E := R.H α) (x := η)
    (y := LinearMap.mkContinuous
      { toFun := fun η => starRingEnd ℂ (Φ (matCoeff R α ξ η))
        map_add' := fun η₁ η₂ => by rw [matCoeff_add_right, Φ.map_add, map_add]
        map_smul' := fun c η => by
          rw [matCoeff_smul_right, Φ.map_smul, smul_eq_mul, map_mul, Complex.conj_conj]; rfl }
      (‖Φ‖ * ‖ξ‖)
      (fun η => by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [Complex.norm_conj]
        calc ‖Φ (matCoeff R α ξ η)‖ ≤ ‖Φ‖ * ‖matCoeff R α ξ η‖ := doubleDual_le_opNorm Φ _
          _ ≤ ‖Φ‖ * (‖η‖ * ‖ξ‖) :=
              mul_le_mul_of_nonneg_left (norm_matCoeff_le R α ξ η) (norm_nonneg Φ)
          _ = ‖Φ‖ * ‖ξ‖ * ‖η‖ := by ring))
  change inner ℂ (bidualRepVec R α Φ ξ) η = starRingEnd ℂ (Φ (matCoeff R α ξ η)) at h
  rw [← inner_conj_symm, h, Complex.conj_conj]

noncomputable def bidualRep {Λ : Type} (R : RepFamily Λ) (α : Λ) (Φ : Bidual) :
    R.H α →L[ℂ] R.H α :=
  LinearMap.mkContinuous
    { toFun := bidualRepVec R α Φ
      map_add' := fun ξ₁ ξ₂ => ext_inner_left ℂ fun η => by
        rw [inner_add_right, inner_bidualRepVec, inner_bidualRepVec, inner_bidualRepVec,
          matCoeff_add_left, Φ.map_add]
      map_smul' := fun c ξ => ext_inner_left ℂ fun η => by
        rw [inner_smul_right, inner_bidualRepVec, inner_bidualRepVec, matCoeff_smul_left,
          Φ.map_smul, smul_eq_mul]; rfl }
    ‖Φ‖
    (fun ξ => by
      change ‖bidualRepVec R α Φ ξ‖ ≤ ‖Φ‖ * ‖ξ‖
      dsimp only [bidualRepVec]
      rw [(InnerProductSpace.toDual ℂ (R.H α)).symm.norm_map]
      exact LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg Φ) (norm_nonneg ξ)) _)

lemma inner_bidualRep {Λ : Type} (R : RepFamily Λ) (α : Λ) (Φ : Bidual) (ξ η : R.H α) :
    inner ℂ η (bidualRep R α Φ ξ) = Φ (matCoeff R α ξ η) :=
  inner_bidualRepVec R α Φ ξ η

lemma norm_bidualRep_le {Λ : Type} (R : RepFamily Λ) (α : Λ) (Φ : Bidual) :
    ‖bidualRep R α Φ‖ ≤ ‖Φ‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg Φ) _

lemma bidualRep_zero {Λ : Type} (R : RepFamily Λ) (α : Λ) :
    bidualRep R α 0 = 0 :=
  ContinuousLinearMap.ext fun ξ => ext_inner_left ℂ fun η => by
    rw [inner_bidualRep]; simp

lemma bidualRep_add {Λ : Type} (R : RepFamily Λ) (α : Λ) (Φ Ψ : Bidual) :
    bidualRep R α (Φ + Ψ) = bidualRep R α Φ + bidualRep R α Ψ :=
  ContinuousLinearMap.ext fun ξ => ext_inner_left ℂ fun η => by
    change inner ℂ η (bidualRep R α (Φ + Ψ) ξ) =
      inner ℂ η (bidualRep R α Φ ξ + bidualRep R α Ψ ξ)
    rw [inner_add_right, inner_bidualRep, inner_bidualRep, inner_bidualRep]; rfl

lemma bidualRep_sub {Λ : Type} (R : RepFamily Λ) (α : Λ) (Φ Ψ : Bidual) :
    bidualRep R α (Φ - Ψ) = bidualRep R α Φ - bidualRep R α Ψ :=
  ContinuousLinearMap.ext fun ξ => ext_inner_left ℂ fun η => by
    change inner ℂ η (bidualRep R α (Φ - Ψ) ξ) =
      inner ℂ η (bidualRep R α Φ ξ - bidualRep R α Ψ ξ)
    rw [inner_sub_right, inner_bidualRep, inner_bidualRep, inner_bidualRep]; rfl

lemma bidualRep_smul {Λ : Type} (R : RepFamily Λ) (α : Λ) (c : ℂ) (Φ : Bidual) :
    bidualRep R α (c • Φ) = c • bidualRep R α Φ :=
  ContinuousLinearMap.ext fun ξ => ext_inner_left ℂ fun η => by
    change inner ℂ η (bidualRep R α (c • Φ) ξ) = inner ℂ η (c • bidualRep R α Φ ξ)
    rw [inner_smul_right, inner_bidualRep, inner_bidualRep]; rfl

lemma bidualRep_one {Λ : Type} (R : RepFamily Λ) (α : Λ) :
    bidualRep R α bidualOne = ContinuousLinearMap.id ℂ (R.H α) :=
  ContinuousLinearMap.ext fun ξ => ext_inner_left ℂ fun η => by
    rw [inner_bidualRep]
    change matCoeff R α ξ η (ContinuousLinearMap.id ℂ Ell2) = inner ℂ η ξ
    rw [matCoeff_apply, R.π_id, ContinuousLinearMap.id_apply]

lemma bidualRep_arensMul {Λ : Type} (R : RepFamily Λ) (α : Λ) (Φ Ψ : Bidual) :
    bidualRep R α (arensMul Φ Ψ) = (bidualRep R α Φ).comp (bidualRep R α Ψ) :=
  ContinuousLinearMap.ext fun ξ => ext_inner_left ℂ fun η => by
    rw [inner_bidualRep, ContinuousLinearMap.comp_apply, inner_bidualRep]
    change Φ (leftActionBidual Ψ (matCoeff R α ξ η)) = Φ (matCoeff R α (bidualRep R α Ψ ξ) η)
    congr 1
    refine ContinuousLinearMap.ext fun a => ?_
    change Ψ (leftActionDual (matCoeff R α ξ η) a) = inner ℂ η (R.π α a (bidualRep R α Ψ ξ))
    have hld : leftActionDual (matCoeff R α ξ η) a =
        matCoeff R α ξ (ContinuousLinearMap.adjoint (R.π α a) η) :=
      ContinuousLinearMap.ext fun b => by
        change inner ℂ η (R.π α (a.comp b) ξ) =
          inner ℂ (ContinuousLinearMap.adjoint (R.π α a) η) (R.π α b ξ)
        rw [R.π_comp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
    rw [hld, ← inner_bidualRep, ContinuousLinearMap.adjoint_inner_left]

/-! ### Section 5C: Finite Direct Sum, Double Commutant, Self-Adjoint SOT, and Hahn-Banach `Φ_S` -/

abbrev DirHilb {Λ : Type} (R : RepFamily Λ) (F : Finset Λ) : Type :=
  PiLp 2 (fun i : F => R.H i.1)

open Classical in
noncomputable def dirIncl {Λ : Type} (R : RepFamily Λ) (F : Finset Λ) (i : F) :
    R.H i.1 →L[ℂ] DirHilb R F :=
  LinearMap.mkContinuous
    { toFun := fun v => WithLp.toLp 2 (fun j : F => if h : j = i then h ▸ v else 0)
      map_add' := fun u v => by
        refine PiLp.ext fun j => ?_
        simp only [WithLp.ofLp_add, Pi.add_apply]
        split_ifs with h
        · subst h; rfl
        · simp
      map_smul' := fun c v => by
        refine PiLp.ext fun j => ?_
        simp only [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply]
        split_ifs with h
        · subst h; rfl
        · simp }
    1
    (fun v => by
      change ‖WithLp.toLp 2 (fun j : F => if h : j = i then h ▸ v else 0)‖ ≤ 1 * ‖v‖
      rw [one_mul]
      have hsq : ‖WithLp.toLp 2 (fun j : F => if h : j = i then h ▸ v else 0)‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      nlinarith [norm_nonneg v,
        norm_nonneg (WithLp.toLp 2 (fun j : F => if h : j = i then h ▸ v else 0))])

open Classical in
lemma dirIncl_ofLp {Λ : Type} (R : RepFamily Λ) (F : Finset Λ) (i j : F) (v : R.H i.1) :
    (dirIncl R F i v).ofLp j = if h : j = i then h ▸ v else 0 := rfl

noncomputable def dirProj {Λ : Type} (R : RepFamily Λ) (F : Finset Λ) (i : F) :
    DirHilb R F →L[ℂ] R.H i.1 :=
  LinearMap.mkContinuous
    { toFun := fun v => v.ofLp i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun v => by
      change ‖v.ofLp i‖ ≤ 1 * ‖v‖
      rw [one_mul]
      have hsq : ‖v.ofLp i‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        exact Finset.single_le_sum (fun j _ => sq_nonneg ‖v.ofLp j‖) (Finset.mem_univ i)
      nlinarith [norm_nonneg v, norm_nonneg (v.ofLp i)])

lemma dirProj_apply {Λ : Type} (R : RepFamily Λ) (F : Finset Λ) (i : F) (v : DirHilb R F) :
    dirProj R F i v = v.ofLp i := rfl

lemma dirSum_decomp {Λ : Type} (R : RepFamily Λ) (F : Finset Λ) (v : DirHilb R F) :
    v = ∑ i : F, dirIncl R F i (dirProj R F i v) := by
  classical
  refine PiLp.ext fun j => ?_
  change dirProj R F j v = dirProj R F j (∑ i : F, dirIncl R F i (dirProj R F i v))
  rw [map_sum, Finset.sum_eq_single j]
  · simp [dirProj_apply, dirIncl_ofLp]
  · intro i _ hij; simp [dirProj_apply, dirIncl_ofLp, Ne.symm hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

noncomputable def dirRep {Λ : Type} (R : RepFamily Λ) (F : Finset Λ) (a : Op) :
    DirHilb R F →L[ℂ] DirHilb R F :=
  LinearMap.mkContinuous
    { toFun := fun v => WithLp.toLp 2 (fun i : F => R.π i.1 a (v.ofLp i))
      map_add' := fun u v => PiLp.ext fun i => by
        simp only [WithLp.ofLp_add, Pi.add_apply, (R.π i.1 a).map_add]
      map_smul' := fun c v => PiLp.ext fun i => by
        simp only [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply,
          (R.π i.1 a).map_smul] }
    ‖a‖
    (fun v => by
      change ‖WithLp.toLp 2 (fun i : F => R.π i.1 a (v.ofLp i))‖ ≤ ‖a‖ * ‖v‖
      have hsq : ‖WithLp.toLp 2 (fun i : F => R.π i.1 a (v.ofLp i))‖ ^ 2 ≤ (‖a‖ * ‖v‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hle : ‖R.π i.1 a (v.ofLp i)‖ ≤ ‖a‖ * ‖v.ofLp i‖ :=
          ((R.π i.1 a).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (R.norm_π_le i.1 a) (norm_nonneg _))
        calc ‖R.π i.1 a (v.ofLp i)‖ ^ 2 ≤ (‖a‖ * ‖v.ofLp i‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hle 2
          _ = ‖a‖ ^ 2 * ‖v.ofLp i‖ ^ 2 := mul_pow _ _ _
      have := Real.le_sqrt_of_sq_le hsq
      rwa [Real.sqrt_sq (mul_nonneg (norm_nonneg a) (norm_nonneg v))] at this)

lemma dirRep_ofLp {Λ : Type} (R : RepFamily Λ) (F : Finset Λ) (a : Op) (v : DirHilb R F) (i : F) :
    (dirRep R F a v).ofLp i = R.π i.1 a (v.ofLp i) := rfl

open Classical in
noncomputable def projS {Λ : Type} (R : RepFamily Λ) (F : Finset Λ) (S : Set Λ) :
    DirHilb R F →L[ℂ] DirHilb R F :=
  LinearMap.mkContinuous
    { toFun := fun v => WithLp.toLp 2 (fun i : F => if i.1 ∈ S then 0 else v.ofLp i)
      map_add' := fun u v => PiLp.ext fun i => by
        simp only [WithLp.ofLp_add, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c v => PiLp.ext fun i => by
        simp only [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }
    1
    (fun v => by
      change ‖WithLp.toLp 2 (fun i : F => if i.1 ∈ S then 0 else v.ofLp i)‖ ≤ 1 * ‖v‖
      rw [one_mul]
      have hsq : ‖WithLp.toLp 2 (fun i : F => if i.1 ∈ S then 0 else v.ofLp i)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_le_sum fun i _ => ?_
        change ‖if i.1 ∈ S then 0 else v.ofLp i‖ ^ 2 ≤ ‖v.ofLp i‖ ^ 2
        split_ifs
        · simp
        · exact le_refl _
      nlinarith [norm_nonneg v,
        norm_nonneg (WithLp.toLp 2 (fun i : F => if i.1 ∈ S then 0 else v.ofLp i))])

open Classical in
lemma projS_ofLp {Λ : Type} (R : RepFamily Λ) (F : Finset Λ) (S : Set Λ) (v : DirHilb R F)
    (i : F) : (projS R F S v).ofLp i = if i.1 ∈ S then 0 else v.ofLp i := rfl

lemma dirRep_zero {Λ : Type} (R : RepFamily Λ) (F : Finset Λ) :
    dirRep R F 0 = 0 :=
  ContinuousLinearMap.ext fun v => PiLp.ext fun i => by
    rw [dirRep_ofLp, R.π_zero]; rfl

lemma dirRep_id {Λ : Type} (R : RepFamily Λ) (F : Finset Λ) :
    dirRep R F (ContinuousLinearMap.id ℂ Ell2) = ContinuousLinearMap.id ℂ (DirHilb R F) :=
  ContinuousLinearMap.ext fun v => PiLp.ext fun i => by
    rw [dirRep_ofLp, R.π_id]; rfl

lemma dirRep_comp {Λ : Type} (R : RepFamily Λ) (F : Finset Λ) (a b : Op) :
    dirRep R F (a.comp b) = (dirRep R F a).comp (dirRep R F b) :=
  ContinuousLinearMap.ext fun v => PiLp.ext fun i => by
    rw [dirRep_ofLp, ContinuousLinearMap.comp_apply, dirRep_ofLp, dirRep_ofLp, R.π_comp]; rfl

lemma dirRep_add {Λ : Type} (R : RepFamily Λ) (F : Finset Λ) (a b : Op) :
    dirRep R F (a + b) = dirRep R F a + dirRep R F b :=
  ContinuousLinearMap.ext fun v => PiLp.ext fun i => by
    change (dirRep R F (a + b) v).ofLp i = (dirRep R F a v + dirRep R F b v).ofLp i
    rw [dirRep_ofLp, WithLp.ofLp_add, Pi.add_apply, dirRep_ofLp, dirRep_ofLp, R.π_add]; rfl

lemma dirRep_smul {Λ : Type} (R : RepFamily Λ) (F : Finset Λ) (c : ℂ) (a : Op) :
    dirRep R F (c • a) = c • dirRep R F a :=
  ContinuousLinearMap.ext fun v => PiLp.ext fun i => by
    change (dirRep R F (c • a) v).ofLp i = (c • dirRep R F a v).ofLp i
    rw [dirRep_ofLp, WithLp.ofLp_smul, Pi.smul_apply, dirRep_ofLp, R.π_smul]; rfl

lemma dirRep_adjoint {Λ : Type} (R : RepFamily Λ) (F : Finset Λ) (a : Op) :
    ContinuousLinearMap.adjoint (dirRep R F a) = dirRep R F (adj a) :=
  ContinuousLinearMap.ext fun u => ext_inner_right ℂ fun v => by
    rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dirRep_ofLp, dirRep_ofLp, ← R.π_adj, ContinuousLinearMap.adjoint_inner_left]

lemma projS_adjoint {Λ : Type} (R : RepFamily Λ) (F : Finset Λ) (S : Set Λ) :
    ContinuousLinearMap.adjoint (projS R F S) = projS R F S := by
  classical
  refine ContinuousLinearMap.ext fun u => ext_inner_right ℂ fun v => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [projS_ofLp, projS_ofLp]
  split_ifs <;> simp

lemma projS_idem {Λ : Type} (R : RepFamily Λ) (F : Finset Λ) (S : Set Λ) :
    (projS R F S).comp (projS R F S) = projS R F S := by
  classical
  refine ContinuousLinearMap.ext fun v => PiLp.ext fun i => ?_
  rw [ContinuousLinearMap.comp_apply, projS_ofLp, projS_ofLp]
  split_ifs <;> rfl

lemma dirRep_dirIncl {Λ : Type} (R : RepFamily Λ) (F : Finset Λ) (a : Op) (i : F) (u : R.H i.1) :
    dirRep R F a (dirIncl R F i u) = dirIncl R F i (R.π i.1 a u) := by
  classical
  refine PiLp.ext fun k => ?_
  rw [dirRep_ofLp, dirIncl_ofLp, dirIncl_ofLp]
  split_ifs with hk
  · subst hk; rfl
  · simp

lemma projS_comm_commutant {Λ : Type} (R : RepFamily Λ) (F : Finset Λ) (S : Set Λ)
    {T : DirHilb R F →L[ℂ] DirHilb R F}
    (hT : ∀ a : Op, T.comp (dirRep R F a) = (dirRep R F a).comp T) :
    (projS R F S).comp T = T.comp (projS R F S) := by
  classical
  have hoff : ∀ (i j : F), i ≠ j → ∀ u : R.H j.1, (T (dirIncl R F j u)).ofLp i = 0 := by
    intro i j hij u
    have h0 : (dirProj R F i).comp (T.comp (dirIncl R F j)) = 0 := by
      refine R.intertwiner_zero j.1 i.1 (fun h => hij (Subtype.ext h.symm)) _ (fun a => ?_)
      refine ContinuousLinearMap.ext fun w => ?_
      have h1 := congrArg (fun L : DirHilb R F →L[ℂ] DirHilb R F => (L (dirIncl R F j w)).ofLp i)
        (hT a)
      change (T (dirRep R F a (dirIncl R F j w))).ofLp i =
        (dirRep R F a (T (dirIncl R F j w))).ofLp i at h1
      rw [dirRep_dirIncl, dirRep_ofLp] at h1
      exact h1
    exact congrArg (fun L : R.H j.1 →L[ℂ] R.H i.1 => L u) h0
  refine ContinuousLinearMap.ext fun v => PiLp.ext fun i => ?_
  have hTv : (T v).ofLp i = (T (dirIncl R F i (v.ofLp i))).ofLp i := by
    conv_lhs => rw [dirSum_decomp R F v]
    change dirProj R F i (T (∑ j : F, dirIncl R F j (dirProj R F j v))) = _
    rw [map_sum, map_sum, Finset.sum_eq_single i]
    · rfl
    · intro j _ hji; exact hoff i j (Ne.symm hji) _
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hTPv : (T (projS R F S v)).ofLp i =
      (T (dirIncl R F i ((projS R F S v).ofLp i))).ofLp i := by
    conv_lhs => rw [dirSum_decomp R F (projS R F S v)]
    change dirProj R F i (T (∑ j : F, dirIncl R F j (dirProj R F j (projS R F S v)))) = _
    rw [map_sum, map_sum, Finset.sum_eq_single i]
    · rfl
    · intro j _ hji; exact hoff i j (Ne.symm hji) _
    · intro hi; exact absurd (Finset.mem_univ i) hi
  change (projS R F S (T v)).ofLp i = (T (projS R F S v)).ofLp i
  rw [projS_ofLp, hTPv, projS_ofLp, hTv]
  split_ifs with hiS
  · simp
  · rfl

abbrev DirHilbM {Λ : Type} (R : RepFamily Λ) (F : Finset Λ) (m : ℕ) : Type :=
  PiLp 2 (fun _ : Fin m => DirHilb R F)

lemma double_commutant_sot {Λ : Type} (R : RepFamily Λ) (F : Finset Λ) (S : Set Λ)
    (m : ℕ) (v : Fin m → DirHilb R F) (ε : ℝ) (hε : 0 < ε) :
    ∃ a : Op, ∀ r : Fin m, ‖dirRep R F a (v r) - projS R F S (v r)‖ < ε := by
  classical
  let vvec : DirHilbM R F m := WithLp.toLp 2 v
  let pvec : DirHilbM R F m := WithLp.toLp 2 (fun r => projS R F S (v r))
  let M : Submodule ℂ (DirHilbM R F m) :=
    { carrier := {w : DirHilbM R F m | ∃ a : Op, w = WithLp.toLp 2 (fun r => dirRep R F a (v r))}
      add_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        refine ⟨a + b, PiLp.ext fun r => ?_⟩
        change dirRep R F a (v r) + dirRep R F b (v r) = dirRep R F (a + b) (v r)
        rw [dirRep_add]; rfl
      zero_mem' := ⟨0, PiLp.ext fun r => by
        change (0 : DirHilb R F) = dirRep R F 0 (v r)
        rw [dirRep_zero]; rfl⟩
      smul_mem' := by
        rintro c _ ⟨a, rfl⟩
        refine ⟨c • a, PiLp.ext fun r => ?_⟩
        change c • dirRep R F a (v r) = dirRep R F (c • a) (v r)
        rw [dirRep_smul]; rfl }
  let L : Submodule ℂ (DirHilbM R F m) := M.topologicalClosure
  have hL_closed : IsClosed (L : Set (DirHilbM R F m)) := Submodule.isClosed_topologicalClosure M
  have : CompleteSpace L := hL_closed.completeSpace_coe
  let Q : DirHilbM R F m →L[ℂ] DirHilbM R F m := L.starProjection
  have hQ_adj : ContinuousLinearMap.adjoint Q = Q := by
    refine ContinuousLinearMap.ext fun x => ext_inner_right ℂ fun y => ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    have hx : x - Q x ∈ Lᗮ := L.sub_starProjection_mem_orthogonal x
    have hy : y - Q y ∈ Lᗮ := L.sub_starProjection_mem_orthogonal y
    have h1 : inner ℂ (Q x) (y - Q y) = 0 :=
      (Submodule.mem_orthogonal L (y - Q y)).mp hy (Q x) (L.starProjection_apply_mem x)
    have h2 : inner ℂ (x - Q x) (Q y) = 0 := by
      have := (Submodule.mem_orthogonal L (x - Q x)).mp hx (Q y) (L.starProjection_apply_mem y)
      rw [← inner_conj_symm, this, map_zero]
    rw [inner_sub_right, sub_eq_zero] at h1
    rw [inner_sub_left, sub_eq_zero] at h2
    exact h2.trans h1.symm
  let diagM : (DirHilb R F →L[ℂ] DirHilb R F) → (DirHilbM R F m →L[ℂ] DirHilbM R F m) := fun T =>
    LinearMap.mkContinuous
      { toFun := fun w => WithLp.toLp 2 (fun r => T (w.ofLp r))
        map_add' := fun u w => PiLp.ext fun r => by
          change T (u.ofLp r + w.ofLp r) = T (u.ofLp r) + T (w.ofLp r)
          exact T.map_add _ _
        map_smul' := fun c w => PiLp.ext fun r => by
          change T (c • w.ofLp r) = c • T (w.ofLp r)
          exact T.map_smul _ _ }
      ‖T‖
      (fun w => by
        change ‖WithLp.toLp 2 (fun r => T (w.ofLp r))‖ ≤ ‖T‖ * ‖w‖
        have hsq : ‖WithLp.toLp 2 (fun r => T (w.ofLp r))‖ ^ 2 ≤ (‖T‖ * ‖w‖) ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
          refine Finset.sum_le_sum fun r _ => ?_
          calc ‖T (w.ofLp r)‖ ^ 2 ≤ (‖T‖ * ‖w.ofLp r‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2
            _ = ‖T‖ ^ 2 * ‖w.ofLp r‖ ^ 2 := mul_pow _ _ _
        have := Real.le_sqrt_of_sq_le hsq
        rwa [Real.sqrt_sq (mul_nonneg (norm_nonneg T) (norm_nonneg w))] at this)
  have hdiagM_ofLp : ∀ (T : DirHilb R F →L[ℂ] DirHilb R F) (w : DirHilbM R F m) (r : Fin m),
      (diagM T w).ofLp r = T (w.ofLp r) := fun _ _ _ => rfl
  have hdiagM_adj : ∀ T : DirHilb R F →L[ℂ] DirHilb R F,
      ContinuousLinearMap.adjoint (diagM T) = diagM (ContinuousLinearMap.adjoint T) := fun T =>
    ContinuousLinearMap.ext fun u => ext_inner_right ℂ fun w => by
      rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hdiagM_ofLp, hdiagM_ofLp, ContinuousLinearMap.adjoint_inner_left]
  have hL_inv : ∀ (a : Op) (w : DirHilbM R F m), w ∈ L → diagM (dirRep R F a) w ∈ L := by
    intro a w hw
    have hsub : diagM (dirRep R F a) '' (M : Set (DirHilbM R F m)) ⊆
        (M : Set (DirHilbM R F m)) := by
      rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
      refine ⟨a.comp b, PiLp.ext fun r => ?_⟩
      rw [hdiagM_ofLp, WithLp.ofLp_toLp, WithLp.ofLp_toLp, dirRep_comp]; rfl
    exact closure_mono hsub
      (image_closure_subset_closure_image (diagM (dirRep R F a)).continuous ⟨w, hw, rfl⟩)
  have hQ_comm : ∀ a : Op, Q.comp (diagM (dirRep R F a)) = (diagM (dirRep R F a)).comp Q := by
    intro a
    have hstep : ∀ (b : Op) (w : DirHilbM R F m),
        Q (diagM (dirRep R F b) (Q w)) = diagM (dirRep R F b) (Q w) := fun b w =>
      L.starProjection_eq_self_iff.mpr (hL_inv b (Q w) (L.starProjection_apply_mem w))
    have h1 : Q.comp ((diagM (dirRep R F a)).comp Q) = (diagM (dirRep R F a)).comp Q :=
      ContinuousLinearMap.ext fun w => hstep a w
    have h2 : Q.comp ((diagM (dirRep R F (adj a))).comp Q) =
        (diagM (dirRep R F (adj a))).comp Q :=
      ContinuousLinearMap.ext fun w => hstep (adj a) w
    have h2adj := congrArg ContinuousLinearMap.adjoint h2
    simp only [ContinuousLinearMap.adjoint_comp, hQ_adj, hdiagM_adj, dirRep_adjoint,
      adj_adj] at h2adj
    calc Q.comp (diagM (dirRep R F a))
        = (Q.comp (diagM (dirRep R F a))).comp Q := h2adj.symm
      _ = Q.comp ((diagM (dirRep R F a)).comp Q) := rfl
      _ = (diagM (dirRep R F a)).comp Q := h1
  let inclM : Fin m → DirHilb R F →L[ℂ] DirHilbM R F m := fun s =>
    LinearMap.mkContinuous
      { toFun := fun u => WithLp.toLp 2 (fun r : Fin m => if r = s then u else 0)
        map_add' := fun u₁ u₂ => PiLp.ext fun r => by
          change (if r = s then u₁ + u₂ else 0) =
            (if r = s then u₁ else 0) + (if r = s then u₂ else 0)
          split_ifs <;> simp
        map_smul' := fun c u => PiLp.ext fun r => by
          change (if r = s then c • u else 0) = c • (if r = s then u else 0)
          split_ifs <;> simp }
      1
      (fun u => by
        change ‖WithLp.toLp 2 (fun r : Fin m => if r = s then u else 0)‖ ≤ 1 * ‖u‖
        rw [one_mul]
        have hsq : ‖WithLp.toLp 2 (fun r : Fin m => if r = s then u else 0)‖ ^ 2 = ‖u‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single s]
          · simp
          · intro r _ hrs; simp [hrs]
          · intro hs; exact absurd (Finset.mem_univ s) hs
        nlinarith [norm_nonneg u,
          norm_nonneg (WithLp.toLp 2 (fun r : Fin m => if r = s then u else 0))])
  have hinclM_ofLp : ∀ (s r : Fin m) (u : DirHilb R F),
      (inclM s u).ofLp r = if r = s then u else 0 := fun _ _ _ => rfl
  let projM : Fin m → DirHilbM R F m →L[ℂ] DirHilb R F := fun r =>
    LinearMap.mkContinuous
      { toFun := fun w => w.ofLp r
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1
      (fun w => by
        change ‖w.ofLp r‖ ≤ 1 * ‖w‖
        rw [one_mul]
        have hsq : ‖w.ofLp r‖ ^ 2 ≤ ‖w‖ ^ 2 := by
          conv_rhs => rw [PiLp.norm_sq_eq_of_L2]
          exact Finset.single_le_sum (fun j _ => sq_nonneg ‖w.ofLp j‖) (Finset.mem_univ r)
        nlinarith [norm_nonneg w, norm_nonneg (w.ofLp r)])
  have hprojM_apply : ∀ (r : Fin m) (w : DirHilbM R F m), projM r w = w.ofLp r := fun _ _ => rfl
  have hdiag_incl : ∀ (T : DirHilb R F →L[ℂ] DirHilb R F) (s : Fin m) (u : DirHilb R F),
      diagM T (inclM s u) = inclM s (T u) := fun T s u => PiLp.ext fun k => by
    rw [hdiagM_ofLp, hinclM_ofLp, hinclM_ofLp]
    split_ifs <;> simp
  have hQ_block_comm : ∀ (r s : Fin m),
      (projS R F S).comp ((projM r).comp (Q.comp (inclM s))) =
      ((projM r).comp (Q.comp (inclM s))).comp (projS R F S) := fun r s =>
    projS_comm_commutant R F S (fun a => ContinuousLinearMap.ext fun u => by
      have h1 := congrArg
        (fun L : DirHilbM R F m →L[ℂ] DirHilbM R F m => (L (inclM s u)).ofLp r) (hQ_comm a)
      change (Q (diagM (dirRep R F a) (inclM s u))).ofLp r =
        (diagM (dirRep R F a) (Q (inclM s u))).ofLp r at h1
      rw [hdiag_incl, hdiagM_ofLp] at h1
      exact h1)
  have hQ_comm_P : (diagM (projS R F S)).comp Q = Q.comp (diagM (projS R F S)) := by
    refine ContinuousLinearMap.ext fun w => ?_
    have hw : w = ∑ s : Fin m, inclM s (w.ofLp s) := by
      refine PiLp.ext fun k => ?_
      change projM k w = projM k (∑ s : Fin m, inclM s (w.ofLp s))
      rw [map_sum, Finset.sum_eq_single k]
      · simp [hprojM_apply, hinclM_ofLp]
      · intro s _ hsk; simp [hprojM_apply, hinclM_ofLp, Ne.symm hsk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    refine PiLp.ext fun r => ?_
    change projS R F S (projM r (Q w)) = projM r (Q (diagM (projS R F S) w))
    conv_lhs => rw [hw, map_sum, map_sum, map_sum]
    conv_rhs => rw [hw, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hdiag_incl]
    exact congrArg (fun L : DirHilb R F →L[ℂ] DirHilb R F => L (w.ofLp s)) (hQ_block_comm r s)
  have hv_mem : vvec ∈ L := subset_closure ⟨ContinuousLinearMap.id ℂ Ell2, PiLp.ext fun r => by
    change v r = dirRep R F (ContinuousLinearMap.id ℂ Ell2) (v r)
    rw [dirRep_id]; rfl⟩
  have hQv : Q vvec = vvec := L.starProjection_eq_self_iff.mpr hv_mem
  have hp_eq : Q pvec = pvec := by
    have hp : pvec = diagM (projS R F S) vvec := rfl
    rw [hp]
    have h := congrArg (fun L : DirHilbM R F m →L[ℂ] DirHilbM R F m => L vvec) hQ_comm_P.symm
    change Q (diagM (projS R F S) vvec) = diagM (projS R F S) (Q vvec) at h
    rw [h, hQv]
  have hp_mem : pvec ∈ L := L.starProjection_eq_self_iff.mp hp_eq
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Metric.mem_closure_iff.mp hp_mem ε hε
  refine ⟨a, fun r => ?_⟩
  rw [dist_comm, dist_eq_norm] at ha
  have hcoord : ‖dirRep R F a (v r) - projS R F S (v r)‖ ≤
      ‖WithLp.toLp 2 (fun k => dirRep R F a (v k)) - pvec‖ := by
    have hsq : ‖dirRep R F a (v r) - projS R F S (v r)‖ ^ 2 ≤
        ‖WithLp.toLp 2 (fun k => dirRep R F a (v k)) - pvec‖ ^ 2 := by
      conv_rhs => rw [PiLp.norm_sq_eq_of_L2]
      let diff : DirHilbM R F m := WithLp.toLp 2 (fun k => dirRep R F a (v k)) - pvec
      change ‖diff.ofLp r‖ ^ 2 ≤ ∑ k : Fin m, ‖diff.ofLp k‖ ^ 2
      exact Finset.single_le_sum (fun k _ => sq_nonneg ‖diff.ofLp k‖) (Finset.mem_univ r)
    nlinarith [norm_nonneg (dirRep R F a (v r) - projS R F S (v r)),
      norm_nonneg (WithLp.toLp 2 (fun k => dirRep R F a (v k)) - pvec)]
  exact hcoord.trans_lt ha

lemma selfAdjoint_sot_approx {Λ : Type} (R : RepFamily Λ) (F : Finset Λ) (S : Set Λ)
    (m : ℕ) (v : Fin m → DirHilb R F) (δ : ℝ) (hδ : 0 < δ) :
    ∃ h : Op, adj h = h ∧ ∀ r : Fin m, ‖dirRep R F h (v r) - projS R F S (v r)‖ < δ := by
  classical
  let pvec : DirHilbM R F m := WithLp.toLp 2 (fun r => projS R F S (v r))
  let C : Set (DirHilbM R F m) :=
    {w : DirHilbM R F m | ∃ h : Op, adj h = h ∧ w = WithLp.toLp 2 (fun r => dirRep R F h (v r))}
  have hC_zero : (0 : DirHilbM R F m) ∈ C :=
    ⟨0, by simp [adj], PiLp.ext fun r => by
      change (0 : DirHilb R F) = dirRep R F 0 (v r)
      rw [dirRep_zero]; rfl⟩
  have hC_add : ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C := by
    rintro _ ⟨h₁, hh₁, rfl⟩ _ ⟨h₂, hh₂, rfl⟩
    refine ⟨h₁ + h₂, by rw [adj_add, hh₁, hh₂], PiLp.ext fun r => ?_⟩
    change dirRep R F h₁ (v r) + dirRep R F h₂ (v r) = dirRep R F (h₁ + h₂) (v r)
    rw [dirRep_add]; rfl
  have hC_smul : ∀ (t : ℝ), ∀ x ∈ C, (t : ℂ) • x ∈ C := by
    rintro t _ ⟨h, hh, rfl⟩
    refine ⟨(t : ℂ) • h, by rw [adj_smul, Complex.conj_ofReal, hh], PiLp.ext fun r => ?_⟩
    change (t : ℂ) • dirRep R F h (v r) = dirRep R F ((t : ℂ) • h) (v r)
    rw [dirRep_smul]; rfl
  let L : Set (DirHilbM R F m) := closure C
  have hL_closed : IsClosed L := isClosed_closure
  have hL_zero : (0 : DirHilbM R F m) ∈ L := subset_closure hC_zero
  have hL_add : ∀ x ∈ L, ∀ y ∈ L, x + y ∈ L := by
    intro x hx y hy
    have hstep1 : ∀ c ∈ C, c + y ∈ L := by
      intro c hc
      have hsub : (fun z : DirHilbM R F m => c + z) '' C ⊆ C := by
        rintro _ ⟨z, hz, rfl⟩; exact hC_add c hc z hz
      exact closure_mono hsub
        (image_closure_subset_closure_image (continuous_const.add continuous_id) ⟨y, hy, rfl⟩)
    have hsub2 : (fun z : DirHilbM R F m => z + y) '' C ⊆ L := by
      rintro _ ⟨c, hc, rfl⟩; exact hstep1 c hc
    have hmem : x + y ∈ closure L := closure_mono hsub2
      (image_closure_subset_closure_image (continuous_id.add continuous_const) ⟨x, hx, rfl⟩)
    rwa [hL_closed.closure_eq] at hmem
  have hL_smul : ∀ (t : ℝ), ∀ x ∈ L, (t : ℂ) • x ∈ L := by
    intro t x hx
    have hsub : (fun z : DirHilbM R F m => (t : ℂ) • z) '' C ⊆ C := by
      rintro _ ⟨z, hz, rfl⟩; exact hC_smul t z hz
    exact closure_mono hsub
      (image_closure_subset_closure_image (continuous_const_smul (t : ℂ)) ⟨x, hx, rfl⟩)
  have hp_mem : pvec ∈ L := by
    by_contra hp_not
    let D : Set ℝ := (fun u : DirHilbM R F m => ‖pvec - u‖) '' L
    have hD_ne : D.Nonempty := ⟨‖pvec - 0‖, 0, hL_zero, rfl⟩
    have hD_bdd : BddBelow D := ⟨0, by rintro _ ⟨u, _, rfl⟩; exact norm_nonneg _⟩
    let d : ℝ := sInf D
    have hd_le : ∀ u ∈ L, d ≤ ‖pvec - u‖ := fun u hu => csInf_le hD_bdd ⟨u, hu, rfl⟩
    have hd_nonneg : 0 ≤ d := le_csInf hD_ne (by rintro _ ⟨u, _, rfl⟩; exact norm_nonneg _)
    have hex_seq : ∀ n : ℕ, ∃ u ∈ L, ‖pvec - u‖ < d + 1 / ((n : ℝ) + 1) := by
      intro n
      obtain ⟨r, ⟨u, hu, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hD_ne
        (lt_add_of_pos_right d (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
      exact ⟨u, hu, hr⟩
    let u : ℕ → DirHilbM R F m := fun n => Classical.choose (hex_seq n)
    have hu_mem : ∀ n, u n ∈ L := fun n => (Classical.choose_spec (hex_seq n)).1
    have hu_lt : ∀ n, ‖pvec - u n‖ < d + 1 / ((n : ℝ) + 1) :=
      fun n => (Classical.choose_spec (hex_seq n)).2
    have hCauchy : CauchySeq u := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      let K : ℝ := 4 * (2 * d + 1)
      have hK_pos : 0 < K := by dsimp [K]; linarith
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos (pow_pos hε 2) hK_pos)
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [dist_eq_norm]
      have hmid : ((1 / 2 : ℝ) : ℂ) • (u m + u n) ∈ L :=
        hL_smul (1 / 2) _ (hL_add _ (hu_mem m) _ (hu_mem n))
      have hd_mid : d ≤ ‖pvec - ((1 / 2 : ℝ) : ℂ) • (u m + u n)‖ := hd_le _ hmid
      have hpar : ‖(pvec - u m) - (pvec - u n)‖ ^ 2 + ‖(pvec - u m) + (pvec - u n)‖ ^ 2 =
          2 * ‖pvec - u m‖ ^ 2 + 2 * ‖pvec - u n‖ ^ 2 := by
        rw [norm_sub_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ)]; ring
      have hdiff_eq : (pvec - u m) - (pvec - u n) = u n - u m := by abel
      have hsum_eq : (pvec - u m) + (pvec - u n) =
          (2 : ℂ) • (pvec - ((1 / 2 : ℝ) : ℂ) • (u m + u n)) := by
        rw [smul_sub, smul_smul]
        have h2 : (2 : ℂ) * ((1 / 2 : ℝ) : ℂ) = 1 := by norm_num
        rw [h2, one_smul, two_smul]; abel
      have hsum_norm : 4 * d ^ 2 ≤ ‖(pvec - u m) + (pvec - u n)‖ ^ 2 := by
        rw [hsum_eq, norm_smul, Complex.norm_ofNat, mul_pow]
        nlinarith [sq_nonneg d, pow_le_pow_left₀ hd_nonneg hd_mid 2]
      have hN1 : (1 : ℝ) / ((N : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) N]
      have hm_lt : ‖pvec - u m‖ < d + 1 / ((N : ℝ) + 1) :=
        (hu_lt m).trans_le (add_le_add le_rfl (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hm 1)))
      have hn_lt : ‖pvec - u n‖ < d + 1 / ((N : ℝ) + 1) :=
        (hu_lt n).trans_le (add_le_add le_rfl (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hn 1)))
      have hsq_lt : ‖u m - u n‖ ^ 2 < ε ^ 2 := by
        rw [norm_sub_rev, ← hdiff_eq]
        have h1 : ‖(pvec - u m) - (pvec - u n)‖ ^ 2 ≤
            2 * ‖pvec - u m‖ ^ 2 + 2 * ‖pvec - u n‖ ^ 2 - 4 * d ^ 2 := by linarith
        have h2 : 2 * ‖pvec - u m‖ ^ 2 + 2 * ‖pvec - u n‖ ^ 2 - 4 * d ^ 2 <
            4 * (2 * d + 1 / ((N : ℝ) + 1)) * (1 / ((N : ℝ) + 1)) := by
          have hpm := pow_lt_pow_left₀ hm_lt (norm_nonneg _) (by norm_num : 2 ≠ 0)
          have hpn := pow_lt_pow_left₀ hn_lt (norm_nonneg _) (by norm_num : 2 ≠ 0)
          linarith
        have h3 : 4 * (2 * d + 1 / ((N : ℝ) + 1)) * (1 / ((N : ℝ) + 1)) ≤
            K * (1 / ((N : ℝ) + 1)) := by
          dsimp [K]
          refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h4 : K * (1 / ((N : ℝ) + 1)) < ε ^ 2 := by
          have := mul_lt_mul_of_pos_left hN hK_pos
          rwa [mul_div_cancel₀ _ hK_pos.ne'] at this
        linarith
      nlinarith [norm_nonneg (u m - u n), hε]
    obtain ⟨u₀, hu₀⟩ := cauchySeq_tendsto_of_complete hCauchy
    have hu₀_mem : u₀ ∈ L := hL_closed.mem_of_tendsto hu₀ (Eventually.of_forall hu_mem)
    have hnorm_u₀ : ‖pvec - u₀‖ = d := by
      refine le_antisymm ?_ (hd_le u₀ hu₀_mem)
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hconv : Tendsto (fun n => ‖pvec - u n‖) atTop (𝓝 ‖pvec - u₀‖) :=
        ((continuous_const.sub continuous_id).norm.continuousAt.tendsto).comp hu₀
      rw [Metric.tendsto_atTop] at hconv
      obtain ⟨N₁, hN₁⟩ := hconv (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (half_pos hε)
      let N := max N₁ N₂
      have h1 := hN₁ N (le_max_left _ _)
      rw [Real.dist_eq] at h1
      have h2 := hu_lt N
      have h3 : 1 / ((N : ℝ) + 1) ≤ 1 / ((N₂ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (le_max_right N₁ N₂) 1)
      have h4 := (abs_lt.mp h1).1
      linarith
    let w : DirHilbM R F m := pvec - u₀
    have hw_ne : w ≠ 0 := fun h0 => hp_not ((sub_eq_zero.mp h0) ▸ hu₀_mem)
    have hw_pos : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.mpr hw_ne) 2
    have hw_orth : ∀ z ∈ L, (inner ℂ w z).re = 0 := by
      intro z hz
      have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * ‖z‖ ^ 2 - 2 * t * (inner ℂ w z).re := by
        intro t
        have hmem : u₀ + (t : ℂ) • z ∈ L := hL_add u₀ hu₀_mem _ (hL_smul t z hz)
        have hge : ‖w‖ ^ 2 ≤ ‖pvec - (u₀ + (t : ℂ) • z)‖ ^ 2 := by
          have := hd_le _ hmem
          rw [← hnorm_u₀] at this
          exact pow_le_pow_left₀ (norm_nonneg _) this 2
        have hsub : pvec - (u₀ + (t : ℂ) • z) = w - (t : ℂ) • z := by dsimp [w]; abel
        have hexp : ‖w - (t : ℂ) • z‖ ^ 2 =
            ‖w‖ ^ 2 - 2 * (t * (inner ℂ w z).re) + t ^ 2 * ‖z‖ ^ 2 := by
          rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, inner_smul_right,
            norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
          have hre : ((t : ℂ) * inner ℂ w z).re = t * (inner ℂ w z).re := by
            simp [Complex.mul_re]
          rw [hre]
        rw [hsub, hexp] at hge
        linarith
      let r := (inner ℂ w z).re
      have h0 := hquad (r / (‖z‖ ^ 2 + 1))
      have hden : 0 < ‖z‖ ^ 2 + 1 := by positivity
      have hmul : 0 ≤ (‖z‖ ^ 2 + 1) ^ 2 *
          ((r / (‖z‖ ^ 2 + 1)) ^ 2 * ‖z‖ ^ 2 - 2 * (r / (‖z‖ ^ 2 + 1)) * r) :=
        mul_nonneg (sq_nonneg _) h0
      have hsimp : (‖z‖ ^ 2 + 1) ^ 2 *
          ((r / (‖z‖ ^ 2 + 1)) ^ 2 * ‖z‖ ^ 2 - 2 * (r / (‖z‖ ^ 2 + 1)) * r) =
          -(r ^ 2 * (‖z‖ ^ 2 + 2)) := by
        field_simp; ring
      rw [hsimp] at hmul
      nlinarith [sq_nonneg r, sq_nonneg ‖z‖]
    have hwp : (inner ℂ w pvec).re = ‖w‖ ^ 2 := by
      have hp_eq : pvec = w + u₀ := by dsimp [w]; abel
      rw [hp_eq, inner_add_right, Complex.add_re, hw_orth u₀ hu₀_mem, add_zero,
        inner_self_eq_norm_sq_to_K]
      change ((‖w‖ : ℂ) ^ 2).re = ‖w‖ ^ 2
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    let M : ℝ := (∑ r : Fin m, (‖w.ofLp r‖ + ‖v r‖)) + 1
    have hM_pos : 0 < M := by
      have : 0 ≤ ∑ r : Fin m, (‖w.ofLp r‖ + ‖v r‖) :=
        Finset.sum_nonneg fun r _ => add_nonneg (norm_nonneg _) (norm_nonneg _)
      linarith
    let ε : ℝ := ‖w‖ ^ 2 / (2 * M)
    have hε : 0 < ε := div_pos hw_pos (by positivity)
    let both : Fin (m + m) → DirHilb R F := fun k =>
      if h : k.1 < m then v ⟨k.1, h⟩ else w.ofLp ⟨k.1 - m, by omega⟩
    obtain ⟨a, ha⟩ := double_commutant_sot R F S (m + m) both ε hε
    let h : Op := (1 / 2 : ℂ) • (a + adj a)
    have hh : adj h = h := by
      simp only [h, adj_smul, adj_add, adj_adj]
      have hc : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by rw [map_div₀, map_one, map_ofNat]
      rw [hc, add_comm]
    let hvec : DirHilbM R F m := WithLp.toLp 2 (fun r => dirRep R F h (v r))
    have hh_mem : hvec ∈ L := subset_closure ⟨h, hh, rfl⟩
    have hwh0 : (inner ℂ w hvec).re = 0 := hw_orth hvec hh_mem
    have hdiff : |(inner ℂ w hvec).re - (inner ℂ w pvec).re| ≤
        (∑ r : Fin m, (‖w.ofLp r‖ + ‖v r‖)) * ε := by
      have hre_eq : (inner ℂ w hvec).re - (inner ℂ w pvec).re =
          ∑ r : Fin m,
            ((1 / 2 : ℝ) * (inner ℂ (w.ofLp r) (dirRep R F a (v r) - projS R F S (v r))).re +
             (1 / 2 : ℝ) * (inner ℂ (dirRep R F a (w.ofLp r) - projS R F S (w.ofLp r))
               (v r)).re) := by
        rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum, Complex.re_sum,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        change (inner ℂ (w.ofLp r) (dirRep R F h (v r))).re -
          (inner ℂ (w.ofLp r) (projS R F S (v r))).re = _
        have h1 : inner ℂ (w.ofLp r) (dirRep R F h (v r)) =
            (1 / 2 : ℂ) * inner ℂ (w.ofLp r) (dirRep R F a (v r)) +
            (1 / 2 : ℂ) * inner ℂ (dirRep R F a (w.ofLp r)) (v r) := by
          simp only [h, dirRep_smul, dirRep_add]
          change inner ℂ (w.ofLp r)
            ((1 / 2 : ℂ) • (dirRep R F a (v r) + dirRep R F (adj a) (v r))) = _
          rw [inner_smul_right, inner_add_right, ← dirRep_adjoint,
            ContinuousLinearMap.adjoint_inner_right, mul_add]
        have h2 : inner ℂ (w.ofLp r) (projS R F S (v r)) =
            (1 / 2 : ℂ) * inner ℂ (w.ofLp r) (projS R F S (v r)) +
            (1 / 2 : ℂ) * inner ℂ (projS R F S (w.ofLp r)) (v r) := by
          have hsym : inner ℂ (projS R F S (w.ofLp r)) (v r) =
              inner ℂ (w.ofLp r) (projS R F S (v r)) := by
            conv_lhs => rw [← projS_adjoint R F S]
            rw [ContinuousLinearMap.adjoint_inner_left]
          rw [hsym]; ring
        rw [h1, h2, inner_sub_right, inner_sub_left]
        simp only [Complex.add_re, Complex.sub_re, Complex.mul_re]
        norm_num; ring
      rw [hre_eq]
      calc |∑ r : Fin m,
            ((1 / 2 : ℝ) * (inner ℂ (w.ofLp r) (dirRep R F a (v r) - projS R F S (v r))).re +
             (1 / 2 : ℝ) * (inner ℂ (dirRep R F a (w.ofLp r) - projS R F S (w.ofLp r)) (v r)).re)|
          ≤ ∑ r : Fin m,
            |(1 / 2 : ℝ) * (inner ℂ (w.ofLp r) (dirRep R F a (v r) - projS R F S (v r))).re +
             (1 / 2 : ℝ) * (inner ℂ (dirRep R F a (w.ofLp r) - projS R F S (w.ofLp r)) (v r)).re| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r : Fin m, (‖w.ofLp r‖ + ‖v r‖) * ε := by
            refine Finset.sum_le_sum fun r _ => ?_
            have hav : ‖dirRep R F a (v r) - projS R F S (v r)‖ < ε := by
              have := ha ⟨r.1, by omega⟩
              simpa [both, r.2] using this
            have haw : ‖dirRep R F a (w.ofLp r) - projS R F S (w.ofLp r)‖ < ε := by
              have := ha ⟨r.1 + m, by omega⟩
              have hnot : ¬ (r.1 + m < m) := by omega
              have hsub : r.1 + m - m = r.1 := by omega
              simpa [both, hnot, hsub] using this
            have hb1 : |(inner ℂ (w.ofLp r) (dirRep R F a (v r) - projS R F S (v r))).re| ≤
                ‖w.ofLp r‖ * ε := by
              calc |(inner ℂ (w.ofLp r) (dirRep R F a (v r) - projS R F S (v r))).re|
                  ≤ ‖inner ℂ (w.ofLp r) (dirRep R F a (v r) - projS R F S (v r))‖ :=
                    Complex.abs_re_le_norm _
                _ ≤ ‖w.ofLp r‖ * ‖dirRep R F a (v r) - projS R F S (v r)‖ := norm_inner_le_norm _ _
                _ ≤ ‖w.ofLp r‖ * ε := mul_le_mul_of_nonneg_left hav.le (norm_nonneg _)
            have hb2 : |(inner ℂ (dirRep R F a (w.ofLp r) - projS R F S (w.ofLp r)) (v r)).re| ≤
                ‖v r‖ * ε := by
              calc |(inner ℂ (dirRep R F a (w.ofLp r) - projS R F S (w.ofLp r)) (v r)).re|
                  ≤ ‖inner ℂ (dirRep R F a (w.ofLp r) - projS R F S (w.ofLp r)) (v r)‖ :=
                    Complex.abs_re_le_norm _
                _ ≤ ‖dirRep R F a (w.ofLp r) - projS R F S (w.ofLp r)‖ * ‖v r‖ :=
                    norm_inner_le_norm _ _
                _ ≤ ε * ‖v r‖ := mul_le_mul_of_nonneg_right haw.le (norm_nonneg _)
                _ = ‖v r‖ * ε := mul_comm _ _
            calc |(1 / 2 : ℝ) * (inner ℂ (w.ofLp r) (dirRep R F a (v r) - projS R F S (v r))).re +
                  (1 / 2 : ℝ) *
                    (inner ℂ (dirRep R F a (w.ofLp r) - projS R F S (w.ofLp r)) (v r)).re|
                ≤ (1 / 2 : ℝ) * |(inner ℂ (w.ofLp r) (dirRep R F a (v r) - projS R F S (v r))).re| +
                  (1 / 2 : ℝ) *
                    |(inner ℂ (dirRep R F a (w.ofLp r) - projS R F S (w.ofLp r)) (v r)).re| := by
                  have htri := abs_add_le
                    ((1 / 2 : ℝ) * (inner ℂ (w.ofLp r) (dirRep R F a (v r) - projS R F S (v r))).re)
                    ((1 / 2 : ℝ) *
                      (inner ℂ (dirRep R F a (w.ofLp r) - projS R F S (w.ofLp r)) (v r)).re)
                  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
                  exact htri
              _ ≤ (1 / 2 : ℝ) * (‖w.ofLp r‖ * ε) + (1 / 2 : ℝ) * (‖v r‖ * ε) := by linarith
              _ ≤ (‖w.ofLp r‖ + ‖v r‖) * ε := by
                  nlinarith [norm_nonneg (w.ofLp r), norm_nonneg (v r), hε]
        _ = (∑ r : Fin m, (‖w.ofLp r‖ + ‖v r‖)) * ε := (Finset.sum_mul _ _ _).symm
    rw [hwh0, hwp, zero_sub, abs_neg, abs_of_pos hw_pos] at hdiff
    have hstrict : (∑ r : Fin m, (‖w.ofLp r‖ + ‖v r‖)) * ε < ‖w‖ ^ 2 := by
      calc (∑ r : Fin m, (‖w.ofLp r‖ + ‖v r‖)) * ε
          < M * ε := mul_lt_mul_of_pos_right (by dsimp [M]; linarith) hε
        _ = ‖w‖ ^ 2 / 2 := by dsimp [ε]; field_simp
        _ < ‖w‖ ^ 2 := half_lt_self hw_pos
    linarith
  obtain ⟨_, ⟨h, hh, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hp_mem δ hδ
  refine ⟨h, hh, fun r => ?_⟩
  rw [dist_comm, dist_eq_norm] at hdist
  have hcoord : ‖dirRep R F h (v r) - projS R F S (v r)‖ ≤
      ‖WithLp.toLp 2 (fun k => dirRep R F h (v k)) - pvec‖ := by
    have hsq : ‖dirRep R F h (v r) - projS R F S (v r)‖ ^ 2 ≤
        ‖WithLp.toLp 2 (fun k => dirRep R F h (v k)) - pvec‖ ^ 2 := by
      conv_rhs => rw [PiLp.norm_sq_eq_of_L2]
      let diff : DirHilbM R F m := WithLp.toLp 2 (fun k => dirRep R F h (v k)) - pvec
      change ‖diff.ofLp r‖ ^ 2 ≤ ∑ k : Fin m, ‖diff.ofLp k‖ ^ 2
      exact Finset.single_le_sum (fun k _ => sq_nonneg ‖diff.ofLp k‖) (Finset.mem_univ r)
    nlinarith [norm_nonneg (dirRep R F h (v r) - projS R F S (v r)),
      norm_nonneg (WithLp.toLp 2 (fun k => dirRep R F h (v k)) - pvec)]
  exact hcoord.trans_lt hdist

lemma unit_ball_sot_approx {Λ : Type} (R : RepFamily Λ) (F : Finset Λ) (S : Set Λ)
    (m : ℕ) (v : Fin m → DirHilb R F) (ε : ℝ) (hε : 0 < ε) :
    ∃ a : Op, ‖a‖ ≤ 1 ∧ ∀ r : Fin m, ‖dirRep R F a (v r) - projS R F S (v r)‖ < ε := by
  let δ : ℝ := ε / 4
  have hδ : 0 < δ := by positivity
  let both : Fin (m + m) → DirHilb R F := fun k =>
    if h : k.1 < m then v ⟨k.1, h⟩ else projS R F S (v ⟨k.1 - m, by omega⟩)
  obtain ⟨h, hh, happrox⟩ := selfAdjoint_sot_approx R F S (m + m) both δ hδ
  obtain ⟨r, hBr, hrB⟩ := exists_inv_one_add_sq hh
  let a : Op := (2 : ℂ) • (h.comp r)
  have ha_norm : ‖a‖ ≤ 1 := (norm_rational_contraction_le_one hh hBr).2
  have hHadj : ContinuousLinearMap.adjoint (dirRep R F h) = dirRep R F h := by
    rw [dirRep_adjoint, hh]
  have hHBr : (ContinuousLinearMap.id ℂ (DirHilb R F) +
      (dirRep R F h).comp (dirRep R F h)).comp (dirRep R F r) =
      ContinuousLinearMap.id ℂ (DirHilb R F) := by
    rw [← dirRep_id, ← dirRep_comp, ← dirRep_add, ← dirRep_comp, hBr, dirRep_id]
  have hrHB : (dirRep R F r).comp (ContinuousLinearMap.id ℂ (DirHilb R F) +
      (dirRep R F h).comp (dirRep R F h)) =
      ContinuousLinearMap.id ℂ (DirHilb R F) := by
    rw [← dirRep_id, ← dirRep_comp, ← dirRep_add, ← dirRep_comp, hrB, dirRep_id]
  have hdira : dirRep R F a = (2 : ℂ) • ((dirRep R F h).comp (dirRep R F r)) := by
    simp only [a, dirRep_smul, dirRep_comp]
  refine ⟨a, ha_norm, fun k => ?_⟩
  have hk1 : ‖(dirRep R F h - projS R F S) (v k)‖ < δ := by
    have := happrox ⟨k.1, by omega⟩
    simpa [both, k.2] using this
  have hk2 : ‖(dirRep R F h - projS R F S) (projS R F S (v k))‖ < δ := by
    have := happrox ⟨k.1 + m, by omega⟩
    have hnot : ¬ (k.1 + m < m) := by omega
    have hsub : k.1 + m - m = k.1 := by omega
    simpa [both, hnot, hsub] using this
  have hbd := rational_contraction_approx_proj hHadj hHBr hrHB (projS_idem R F S) (v k)
  rw [← hdira] at hbd
  change ‖(dirRep R F a - projS R F S) (v k)‖ < ε
  dsimp only [δ] at hk1 hk2
  linarith

/-! ### Hahn-Banach Construction of Separating Elements `Φ_S ∈ Bidual` -/

noncomputable def repSpan {Λ : Type} (R : RepFamily Λ) (α : Λ) : Subspace ℂ Dual :=
  Submodule.span ℂ {f : Dual | ∃ (ξ η : R.H α), f = matCoeff R α ξ η}

open Classical in
lemma repSpan_norm_bound {Λ : Type} (R : RepFamily Λ) (F : Finset Λ) (S : Set Λ)
    (f : Λ → Dual) (hf : ∀ α ∈ F, f α ∈ repSpan R α) :
    ‖∑ α ∈ F.filter (fun α => α ∉ S), f α (ContinuousLinearMap.id ℂ Ell2)‖ ≤
      ‖∑ α ∈ F, f α‖ := by
  -- Express each f α as a finite sum of matCoeff R α ξ η
  have hdecomp : ∀ α ∈ F, ∃ (n : ℕ) (ξ η : Fin n → R.H α),
      f α = ∑ k : Fin n, matCoeff R α (ξ k) (η k) := by
    intro α hα
    refine Submodule.span_induction (p := fun g _ => ∃ (n : ℕ) (ξ η : Fin n → R.H α),
      g = ∑ k : Fin n, matCoeff R α (ξ k) (η k)) ?_ ?_ ?_ ?_ (hf α hα)
    · rintro g ⟨ξ, η, rfl⟩
      exact ⟨1, fun _ => ξ, fun _ => η, by simp⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
    · rintro g₁ g₂ _ _ ⟨n₁, ξ₁, η₁, rfl⟩ ⟨n₂, ξ₂, η₂, rfl⟩
      refine ⟨n₁ + n₂, Fin.append ξ₁ ξ₂, Fin.append η₁ η₂, ?_⟩
      rw [Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => by simp [Fin.append_left]
      · refine Finset.sum_congr rfl fun k _ => by simp [Fin.append_right]
    · rintro c g _ ⟨n, ξ, η, rfl⟩
      refine ⟨n, fun k => c • ξ k, η, ?_⟩
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => (matCoeff_smul_left R α c (ξ k) (η k)).symm
  -- Flatten all pairs across α ∈ F into a single Finset of pairs (i : F, ξ : R.H i.1, η : R.H i.1)
  let N : F → ℕ := fun i => Classical.choose (hdecomp i.1 i.2)
  let Ξ : ∀ i : F, Fin (N i) → R.H i.1 := fun i =>
    Classical.choose (Classical.choose_spec (hdecomp i.1 i.2))
  let Η : ∀ i : F, Fin (N i) → R.H i.1 := fun i =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hdecomp i.1 i.2)))
  have hfeq : ∀ i : F, f i.1 = ∑ k : Fin (N i), matCoeff R i.1 (Ξ i k) (Η i k) := fun i =>
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hdecomp i.1 i.2)))
  let Idx := Σ i : F, Fin (N i)
  let m := Fintype.card Idx
  let eIdx : Fin m ≃ Idx := (Fintype.equivFin Idx).symm
  let v : Fin m → DirHilb R F := fun r => dirIncl R F (eIdx r).1 (Ξ (eIdx r).1 (eIdx r).2)
  let w : Fin m → DirHilb R F := fun r => dirIncl R F (eIdx r).1 (Η (eIdx r).1 (eIdx r).2)
  have hsum_eval : ∀ a : Op,
      (∑ α ∈ F, f α) a = ∑ r : Fin m, inner ℂ (w r) (dirRep R F a (v r)) := by
    intro a
    rw [sum_apply, ← Finset.sum_coe_sort F (fun α => f α a)]
    have h1 : ∑ i : F, f i.1 a =
        ∑ idx : Idx, inner ℂ (Η idx.1 idx.2) (R.π idx.1.1 a (Ξ idx.1 idx.2)) := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hfeq i, sum_apply]
      rfl
    rw [h1]
    refine (Equiv.sum_comp eIdx (fun idx : Idx =>
      inner ℂ (Η idx.1 idx.2) (R.π idx.1.1 a (Ξ idx.1 idx.2)))).symm.trans ?_
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [v, w, PiLp.inner_apply]
    rw [Finset.sum_eq_single (eIdx r).1]
    · simp only [dirRep_ofLp, dirIncl_ofLp, ↓reduceDIte]
    · intro j _ hj; simp [dirIncl_ofLp, hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsum_proj : ∑ α ∈ F.filter (fun α => α ∉ S), f α (ContinuousLinearMap.id ℂ Ell2) =
      ∑ r : Fin m, inner ℂ (w r) (projS R F S (v r)) := by
    have h1 : ∑ α ∈ F.filter (fun α => α ∉ S), f α (ContinuousLinearMap.id ℂ Ell2) =
        ∑ i : F, if i.1 ∈ S then 0 else f i.1 (ContinuousLinearMap.id ℂ Ell2) := by
      rw [Finset.sum_filter, ← Finset.sum_coe_sort F
        (fun α => if α ∉ S then f α (ContinuousLinearMap.id ℂ Ell2) else 0)]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> rfl
    rw [h1]
    have h2 : (∑ i : F, if i.1 ∈ S then 0 else f i.1 (ContinuousLinearMap.id ℂ Ell2)) =
        ∑ idx : Idx, if idx.1.1 ∈ S then 0 else inner ℂ (Η idx.1 idx.2) (Ξ idx.1 idx.2) := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hi
      · simp
      · rw [hfeq i, sum_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [matCoeff_apply, R.π_id, ContinuousLinearMap.id_apply]
    rw [h2]
    refine (Equiv.sum_comp eIdx (fun idx : Idx =>
      if idx.1.1 ∈ S then 0 else inner ℂ (Η idx.1 idx.2) (Ξ idx.1 idx.2))).symm.trans ?_
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [v, w, PiLp.inner_apply]
    rw [Finset.sum_eq_single (eIdx r).1]
    · simp only [projS_ofLp, dirIncl_ofLp, ↓reduceDIte]
      split_ifs <;> simp
    · intro j _ hj; simp [dirIncl_ofLp, hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let Wsum : ℝ := (∑ r : Fin m, ‖w r‖) + 1
  have hW_pos : 0 < Wsum := by
    have : 0 ≤ ∑ r : Fin m, ‖w r‖ := Finset.sum_nonneg fun r _ => norm_nonneg _
    linarith
  obtain ⟨a, ha_norm, ha_approx⟩ := unit_ball_sot_approx R F S m v (ε / Wsum) (div_pos hε hW_pos)
  have hdiff : ‖∑ α ∈ F.filter (fun α => α ∉ S), f α (ContinuousLinearMap.id ℂ Ell2) -
      (∑ α ∈ F, f α) a‖ ≤ ε := by
    rw [hsum_proj, hsum_eval a, ← Finset.sum_sub_distrib]
    calc ‖∑ r : Fin m, (inner ℂ (w r) (projS R F S (v r)) - inner ℂ (w r) (dirRep R F a (v r)))‖
        ≤ ∑ r : Fin m, ‖inner ℂ (w r) (projS R F S (v r)) - inner ℂ (w r) (dirRep R F a (v r))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ r : Fin m, ‖w r‖ * (ε / Wsum) := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [← inner_sub_right]
          calc ‖inner ℂ (w r) (projS R F S (v r) - dirRep R F a (v r))‖
              ≤ ‖w r‖ * ‖projS R F S (v r) - dirRep R F a (v r)‖ := norm_inner_le_norm _ _
            _ = ‖w r‖ * ‖dirRep R F a (v r) - projS R F S (v r)‖ := by rw [norm_sub_rev]
            _ ≤ ‖w r‖ * (ε / Wsum) := mul_le_mul_of_nonneg_left (ha_approx r).le (norm_nonneg _)
      _ = (∑ r : Fin m, ‖w r‖) * (ε / Wsum) := (Finset.sum_mul _ _ _).symm
      _ ≤ Wsum * (ε / Wsum) :=
          mul_le_mul_of_nonneg_right (by dsimp [Wsum]; linarith) (by positivity)
      _ = ε := mul_div_cancel₀ ε hW_pos.ne'
  calc ‖∑ α ∈ F.filter (fun α => α ∉ S), f α (ContinuousLinearMap.id ℂ Ell2)‖
      ≤ ‖∑ α ∈ F.filter (fun α => α ∉ S), f α (ContinuousLinearMap.id ℂ Ell2) -
          (∑ α ∈ F, f α) a‖ + ‖(∑ α ∈ F, f α) a‖ := by
        have := norm_add_le
          (∑ α ∈ F.filter (fun α => α ∉ S), f α (ContinuousLinearMap.id ℂ Ell2) - (∑ α ∈ F, f α) a)
          ((∑ α ∈ F, f α) a)
        rwa [sub_add_cancel] at this
    _ ≤ ε + ‖∑ α ∈ F, f α‖ * ‖a‖ := add_le_add hdiff ((∑ α ∈ F, f α).le_opNorm a)
    _ ≤ ε + ‖∑ α ∈ F, f α‖ * 1 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left ha_norm
          (ContinuousLinearMap.opNorm_nonneg (∑ α ∈ F, f α)))
    _ = ‖∑ α ∈ F, f α‖ + ε := by ring

lemma exists_dual_extension_le {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (V : Subspace ℂ F) (Ψ : StrongDual ℂ V) (C : ℝ) (hC : 0 ≤ C)
    (hΨ : ∀ x : V, ‖Ψ x‖ ≤ C * ‖(x : F)‖) :
    ∃ Φ : StrongDual ℂ F, (∀ x : V, Φ x = Ψ x) ∧ ‖Φ‖ ≤ C := by
  obtain ⟨Φ, hΦ_ext, hΦ_norm⟩ := exists_extension_norm_eq V Ψ
  refine ⟨Φ, hΦ_ext, ?_⟩
  rw [hΦ_norm]
  exact ContinuousLinearMap.opNorm_le_bound Ψ hC hΨ

lemma exists_separating_bidual {Λ : Type} (R : RepFamily Λ) (S : Set Λ) :
    ∃ Φ : Bidual, ‖Φ‖ ≤ 1 ∧
      (∀ α ∈ S, bidualRep R α Φ = 0) ∧
      (∀ α, α ∉ S → bidualRep R α Φ = ContinuousLinearMap.id ℂ (R.H α)) := by
  classical
  let V : Subspace ℂ Dual := ⨆ α : Λ, repSpan R α
  have hmem_V : ∀ g ∈ V, ∃ (F : Finset Λ) (f : Λ → Dual),
      (∀ α ∈ F, f α ∈ repSpan R α) ∧ g = ∑ α ∈ F, f α := by
    intro g hg
    have hV_eq : V = Submodule.span ℂ (⋃ α : Λ, (repSpan R α : Set Dual)) := by
      simp [V, Submodule.iSup_eq_span]
    rw [hV_eq] at hg
    refine Submodule.span_induction (p := fun x _ => ∃ (F : Finset Λ) (f : Λ → Dual),
      (∀ α ∈ F, f α ∈ repSpan R α) ∧ x = ∑ α ∈ F, f α) ?_ ?_ ?_ ?_ hg
    · rintro x hx
      obtain ⟨α, hα⟩ := Set.mem_iUnion.mp hx
      refine ⟨{α}, fun β => if β = α then x else 0, fun β hβ => ?_, by simp⟩
      simp only [Finset.mem_singleton] at hβ; subst hβ; simpa using hα
    · exact ⟨∅, fun _ => 0, fun _ h => absurd h (Finset.notMem_empty _), by simp⟩
    · rintro x y _ _ ⟨F₁, f₁, hf₁, rfl⟩ ⟨F₂, f₂, hf₂, rfl⟩
      refine ⟨F₁ ∪ F₂, fun α => (if α ∈ F₁ then f₁ α else 0) + (if α ∈ F₂ then f₂ α else 0),
        fun α _ => ?_, ?_⟩
      · refine (repSpan R α).add_mem ?_ ?_
        · split_ifs with h; exact hf₁ α h; exact (repSpan R α).zero_mem
        · split_ifs with h; exact hf₂ α h; exact (repSpan R α).zero_mem
      · rw [Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.sum_subset Finset.subset_union_left]
          · refine Finset.sum_congr rfl fun α hα => by simp [hα]
          · intro α _ hα; simp [hα]
        · rw [← Finset.sum_subset Finset.subset_union_right]
          · refine Finset.sum_congr rfl fun α hα => by simp [hα]
          · intro α _ hα; simp [hα]
    · rintro c x _ ⟨F, f, hf, rfl⟩
      refine ⟨F, fun α => c • f α, fun α hα => (repSpan R α).smul_mem c (hf α hα), ?_⟩
      rw [Finset.smul_sum]
  have hwell : ∀ (F₁ F₂ : Finset Λ) (f₁ f₂ : Λ → Dual),
      (∀ α ∈ F₁, f₁ α ∈ repSpan R α) → (∀ α ∈ F₂, f₂ α ∈ repSpan R α) →
      ∑ α ∈ F₁, f₁ α = ∑ α ∈ F₂, f₂ α →
      ∑ α ∈ F₁.filter (fun α => α ∉ S), f₁ α (ContinuousLinearMap.id ℂ Ell2) =
      ∑ α ∈ F₂.filter (fun α => α ∉ S), f₂ α (ContinuousLinearMap.id ℂ Ell2) := by
    intro F₁ F₂ f₁ f₂ hf₁ hf₂ heq
    let F := F₁ ∪ F₂
    let d : Λ → Dual := fun α => (if α ∈ F₁ then f₁ α else 0) - (if α ∈ F₂ then f₂ α else 0)
    have hd : ∀ α ∈ F, d α ∈ repSpan R α := fun α _ =>
      (repSpan R α).sub_mem
        (by split_ifs with h; exact hf₁ α h; exact (repSpan R α).zero_mem)
        (by split_ifs with h; exact hf₂ α h; exact (repSpan R α).zero_mem)
    have hd_sum : ∑ α ∈ F, d α = 0 := by
      simp only [d, Finset.sum_sub_distrib]
      have h1 : ∑ α ∈ F, (if α ∈ F₁ then f₁ α else 0) = ∑ α ∈ F₁, f₁ α := by
        rw [← Finset.sum_subset Finset.subset_union_left]
        · exact Finset.sum_congr rfl fun α hα => if_pos hα
        · intro α _ hα; exact if_neg hα
      have h2 : ∑ α ∈ F, (if α ∈ F₂ then f₂ α else 0) = ∑ α ∈ F₂, f₂ α := by
        rw [← Finset.sum_subset Finset.subset_union_right]
        · exact Finset.sum_congr rfl fun α hα => if_pos hα
        · intro α _ hα; exact if_neg hα
      rw [h1, h2, heq, sub_self]
    have hbd := repSpan_norm_bound R F S d hd
    have h0n : ‖(0 : Dual)‖ = 0 := ContinuousLinearMap.opNorm_zero
    rw [hd_sum, h0n] at hbd
    have h0 : ∑ α ∈ F.filter (fun α => α ∉ S), d α (ContinuousLinearMap.id ℂ Ell2) = 0 :=
      norm_eq_zero.mp (le_antisymm hbd (norm_nonneg _))
    apply eq_of_sub_eq_zero
    rw [← h0]
    simp only [d, sub_apply, Finset.sum_sub_distrib]
    congr 1
    · rw [← Finset.sum_subset (Finset.filter_subset_filter _ Finset.subset_union_left)]
      · refine Finset.sum_congr rfl fun α hα => by simp [(Finset.mem_filter.mp hα).1]
      · intro α hαF hα
        have hnot : α ∉ F₁ := fun h => hα (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp hαF).2⟩)
        simp [hnot]
    · rw [← Finset.sum_subset (Finset.filter_subset_filter _ Finset.subset_union_right)]
      · refine Finset.sum_congr rfl fun α hα => by simp [(Finset.mem_filter.mp hα).1]
      · intro α hαF hα
        have hnot : α ∉ F₂ := fun h => hα (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp hαF).2⟩)
        simp [hnot]
  let valS : V → ℂ := fun g =>
    let F := Classical.choose (hmem_V g.1 g.2)
    let f := Classical.choose (Classical.choose_spec (hmem_V g.1 g.2))
    ∑ α ∈ F.filter (fun α => α ∉ S), f α (ContinuousLinearMap.id ℂ Ell2)
  have hvalS_eq : ∀ (g : V) (F : Finset Λ) (f : Λ → Dual),
      (∀ α ∈ F, f α ∈ repSpan R α) → g.1 = ∑ α ∈ F, f α →
      valS g = ∑ α ∈ F.filter (fun α => α ∉ S), f α (ContinuousLinearMap.id ℂ Ell2) := by
    intro g F f hf hg
    exact hwell _ F _ f
      (Classical.choose_spec (Classical.choose_spec (hmem_V g.1 g.2))).1 hf
      ((Classical.choose_spec (Classical.choose_spec (hmem_V g.1 g.2))).2.symm.trans hg)
  let ΨS : StrongDual ℂ V :=
    LinearMap.mkContinuous
      { toFun := valS
        map_add' := fun g₁ g₂ => by
          obtain ⟨F₁, f₁, hf₁, hg₁⟩ := hmem_V g₁.1 g₁.2
          obtain ⟨F₂, f₂, hf₂, hg₂⟩ := hmem_V g₂.1 g₂.2
          let F := F₁ ∪ F₂
          let f : Λ → Dual := fun α => (if α ∈ F₁ then f₁ α else 0) + (if α ∈ F₂ then f₂ α else 0)
          have hf : ∀ α ∈ F, f α ∈ repSpan R α := fun α _ =>
            (repSpan R α).add_mem
              (by split_ifs with h; exact hf₁ α h; exact (repSpan R α).zero_mem)
              (by split_ifs with h; exact hf₂ α h; exact (repSpan R α).zero_mem)
          have hg12 : (g₁ + g₂).1 = ∑ α ∈ F, f α := by
            change g₁.1 + g₂.1 = _
            rw [hg₁, hg₂]
            simp only [f, Finset.sum_add_distrib]
            congr 1
            · rw [← Finset.sum_subset Finset.subset_union_left]
              · exact (Finset.sum_congr rfl fun α hα => if_pos hα).symm
              · intro α _ hα; exact if_neg hα
            · rw [← Finset.sum_subset Finset.subset_union_right]
              · exact (Finset.sum_congr rfl fun α hα => if_pos hα).symm
              · intro α _ hα; exact if_neg hα
          rw [hvalS_eq (g₁ + g₂) F f hf hg12, hvalS_eq g₁ F₁ f₁ hf₁ hg₁,
            hvalS_eq g₂ F₂ f₂ hf₂ hg₂]
          simp only [f, add_apply, Finset.sum_add_distrib]
          congr 1
          · rw [← Finset.sum_subset (Finset.filter_subset_filter _ Finset.subset_union_left)]
            · exact Finset.sum_congr rfl fun α hα => by simp [(Finset.mem_filter.mp hα).1]
            · intro α hαF hα
              have hnot : α ∉ F₁ := fun h =>
                hα (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp hαF).2⟩)
              simp [hnot]
          · rw [← Finset.sum_subset (Finset.filter_subset_filter _ Finset.subset_union_right)]
            · exact Finset.sum_congr rfl fun α hα => by simp [(Finset.mem_filter.mp hα).1]
            · intro α hαF hα
              have hnot : α ∉ F₂ := fun h =>
                hα (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp hαF).2⟩)
              simp [hnot]
        map_smul' := fun c g => by
          obtain ⟨F, f, hf, hg⟩ := hmem_V g.1 g.2
          have hcg : (c • g).1 = ∑ α ∈ F, c • f α := by
            change c • g.1 = _; rw [hg, Finset.smul_sum]
          rw [hvalS_eq (c • g) F (fun α => c • f α)
            (fun α hα => (repSpan R α).smul_mem c (hf α hα)) hcg,
            hvalS_eq g F f hf hg, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
          rfl }
      1
      (fun g => by
        change ‖valS g‖ ≤ 1 * ‖g‖
        rw [one_mul]
        obtain ⟨F, f, hf, hg⟩ := hmem_V g.1 g.2
        rw [hvalS_eq g F f hf hg]
        change _ ≤ ‖g.1‖
        rw [hg]
        exact repSpan_norm_bound R F S f hf)
  obtain ⟨Φ, hΦ_ext, hΦ_le⟩ := exists_dual_extension_le (F := Dual) V ΨS 1 zero_le_one (fun g => by
    change ‖valS g‖ ≤ 1 * ‖g.1‖
    rw [one_mul]
    obtain ⟨F, f, hf, hg⟩ := hmem_V g.1 g.2
    rw [hvalS_eq g F f hf hg, hg]
    exact repSpan_norm_bound R F S f hf)
  have hΦ_mat : ∀ (α : Λ) (ξ η : R.H α),
      Φ (matCoeff R α ξ η) = if α ∈ S then 0 else inner ℂ η ξ := by
    intro α ξ η
    have hmem : matCoeff R α ξ η ∈ V :=
      Submodule.mem_iSup_of_mem α (Submodule.subset_span ⟨ξ, η, rfl⟩)
    rw [hΦ_ext ⟨matCoeff R α ξ η, hmem⟩]
    change valS ⟨matCoeff R α ξ η, hmem⟩ = _
    rw [hvalS_eq ⟨matCoeff R α ξ η, hmem⟩ {α} (fun _ => matCoeff R α ξ η)
      (fun β hβ => by
        simp only [Finset.mem_singleton] at hβ; subst hβ
        exact Submodule.subset_span ⟨ξ, η, rfl⟩)
      (by simp)]
    by_cases hα : α ∈ S
    · simp [hα]
    · simp [hα, Finset.filter_singleton, matCoeff_apply, R.π_id]
  refine ⟨Φ, hΦ_le, ?_, ?_⟩
  · intro α hα
    refine ContinuousLinearMap.ext fun ξ => ext_inner_left ℂ fun η => ?_
    rw [inner_bidualRep, hΦ_mat, if_pos hα]; simp
  · intro α hα
    refine ContinuousLinearMap.ext fun ξ => ext_inner_left ℂ fun η => ?_
    rw [inner_bidualRep, hΦ_mat, if_neg hα]; rfl


/-! ### Section 6: Ultrafilter Ideals, Maximal Ideal Cardinality, and Lattice Embedding -/

lemma mkStateData {φ : Dual} (hφ : IsState φ) : StateData φ :=
  ⟨hφ, state_adj hφ, state_adj_comp_nonneg hφ, state_adj_comp_im_zero hφ,
   state_cauchy_schwarz hφ, state_mul_le hφ⟩

lemma exists_gns_repFamily :
    ∃ (Λ : Type) (R : RepFamily Λ),
      Nonempty (Λ ≃ Ultrafilter ℕ) ∧ ∀ α : Λ, ∃ v : R.H α, ‖v‖ = 1 := by
  obtain ⟨φ₀, hpure₀, hinj₀⟩ := exists_pure_state_family
  have hUltra : #(Ultrafilter ℕ) = (2 : Cardinal) ^ Cardinal.continuum := by
    rw [card_ultrafilter_eq ℕ, Cardinal.mk_nat, Cardinal.two_power_aleph0]
  obtain ⟨Λ, φ, hφ, hpure, hineqv, hEq⟩ := exists_inequiv_pure_state_family card_op_le hUltra
    φ₀ (fun U => mkStateData (hpure₀ U).1) hpure₀ hinj₀
  let R : RepFamily Λ :=
    { H := fun α => GNSHilb (hφ α)
      normed := fun _ => inferInstance
      ips := fun _ => inferInstance
      complete := fun _ => inferInstance
      π := fun α => gnsRep (hφ α)
      π_id := fun α => gnsRep_id (hφ α)
      π_comp := fun α => gnsRep_comp (hφ α)
      π_add := fun α => gnsRep_add (hφ α)
      π_smul := fun α => gnsRep_smul (hφ α)
      π_adj := fun α => gnsRep_adjoint (hφ α)
      norm_π_le := fun α => norm_gnsRep_le (hφ α)
      commutant_scalar := fun α _ hcomm => gns_commutant_eq_scalar (hφ α) (hpure α) hcomm
      intertwiner_zero := fun α β hne _ hU =>
        gns_intertwiner_eq_zero (hφ α) (hφ β) (hpure α) (hpure β) (hineqv α β hne) hU }
  exact ⟨Λ, R, hEq, fun α => ⟨gnsVec (hφ α), gnsVec_norm (hφ α)⟩⟩

def ultraIdeal {Λ : Type} (R : RepFamily Λ) (W : Ultrafilter Λ) : Set Bidual :=
  {Φ : Bidual | ∀ ε : ℝ, 0 < ε → {α : Λ | ‖bidualRep R α Φ‖ < ε} ∈ W}

lemma ultraIdeal_isClosedTwoSidedIdeal {Λ : Type} (R : RepFamily Λ) (W : Ultrafilter Λ) :
    IsClosedTwoSidedIdeal (ultraIdeal R W) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Φ hΦ ε hε
    obtain ⟨Ψ, hΨ, hdist⟩ := hΦ (ε / 2) (half_pos hε)
    refine W.sets_of_superset (hΨ (ε / 2) (half_pos hε)) (fun α hα => ?_)
    change ‖bidualRep R α Ψ‖ < ε / 2 at hα
    change ‖bidualRep R α Φ‖ < ε
    have hsplit : bidualRep R α Φ = bidualRep R α (Φ - Ψ) + bidualRep R α Ψ := by
      rw [bidualRep_sub, sub_add_cancel]
    calc ‖bidualRep R α Φ‖
        ≤ ‖bidualRep R α (Φ - Ψ)‖ + ‖bidualRep R α Ψ‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ ‖Φ - Ψ‖ + ‖bidualRep R α Ψ‖ :=
          add_le_add (norm_bidualRep_le R α (Φ - Ψ)) le_rfl
      _ < ε / 2 + ε / 2 := add_lt_add hdist hα
      _ = ε := add_halves ε
  · intro ε hε
    have huniv : {α : Λ | ‖bidualRep R α 0‖ < ε} = Set.univ := by
      ext α; simp [bidualRep_zero, hε]
    rw [huniv]; exact W.univ_sets
  · intro Φ Ψ hΦ hΨ ε hε
    refine W.sets_of_superset
      (W.inter_sets (hΦ (ε / 2) (half_pos hε)) (hΨ (ε / 2) (half_pos hε)))
      (fun α ⟨hα1, hα2⟩ => ?_)
    change ‖bidualRep R α Φ‖ < ε / 2 at hα1
    change ‖bidualRep R α Ψ‖ < ε / 2 at hα2
    change ‖bidualRep R α (Φ + Ψ)‖ < ε
    rw [bidualRep_add]
    calc ‖bidualRep R α Φ + bidualRep R α Ψ‖
        ≤ ‖bidualRep R α Φ‖ + ‖bidualRep R α Ψ‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hα1 hα2
      _ = ε := add_halves ε
  · intro c Φ hΦ ε hε
    have hpos : 0 < ‖c‖ + 1 := by positivity
    refine W.sets_of_superset (hΦ (ε / (‖c‖ + 1)) (div_pos hε hpos)) (fun α hα => ?_)
    change ‖bidualRep R α Φ‖ < ε / (‖c‖ + 1) at hα
    change ‖bidualRep R α (c • Φ)‖ < ε
    rw [bidualRep_smul, norm_smul]
    calc ‖c‖ * ‖bidualRep R α Φ‖
        ≤ (‖c‖ + 1) * ‖bidualRep R α Φ‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (‖c‖ + 1) * (ε / (‖c‖ + 1)) := mul_lt_mul_of_pos_left hα hpos
      _ = ε := mul_div_cancel₀ ε hpos.ne'
  · intro Θ Φ hΦ ε hε
    have hpos : 0 < ‖Θ‖ + 1 := by positivity
    refine W.sets_of_superset (hΦ (ε / (‖Θ‖ + 1)) (div_pos hε hpos)) (fun α hα => ?_)
    change ‖bidualRep R α Φ‖ < ε / (‖Θ‖ + 1) at hα
    change ‖bidualRep R α (arensMul Θ Φ)‖ < ε
    rw [bidualRep_arensMul]
    calc ‖(bidualRep R α Θ).comp (bidualRep R α Φ)‖
        ≤ ‖bidualRep R α Θ‖ * ‖bidualRep R α Φ‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖Θ‖ + 1) * ‖bidualRep R α Φ‖ :=
          mul_le_mul_of_nonneg_right
            ((norm_bidualRep_le R α Θ).trans (by linarith)) (norm_nonneg _)
      _ < (‖Θ‖ + 1) * (ε / (‖Θ‖ + 1)) := mul_lt_mul_of_pos_left hα hpos
      _ = ε := mul_div_cancel₀ ε hpos.ne'
  · intro Φ hΦ Θ ε hε
    have hpos : 0 < ‖Θ‖ + 1 := by positivity
    refine W.sets_of_superset (hΦ (ε / (‖Θ‖ + 1)) (div_pos hε hpos)) (fun α hα => ?_)
    change ‖bidualRep R α Φ‖ < ε / (‖Θ‖ + 1) at hα
    change ‖bidualRep R α (arensMul Φ Θ)‖ < ε
    rw [bidualRep_arensMul]
    calc ‖(bidualRep R α Φ).comp (bidualRep R α Θ)‖
        ≤ ‖bidualRep R α Φ‖ * ‖bidualRep R α Θ‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖bidualRep R α Φ‖ * (‖Θ‖ + 1) :=
          mul_le_mul_of_nonneg_left
            ((norm_bidualRep_le R α Θ).trans (by linarith)) (norm_nonneg _)
      _ < (ε / (‖Θ‖ + 1)) * (‖Θ‖ + 1) := mul_lt_mul_of_pos_right hα hpos
      _ = ε := div_mul_cancel₀ ε hpos.ne'

lemma norm_id_eq_one_of_unit {Λ : Type} (R : RepFamily Λ) (α : Λ)
    (hv : ∃ v : R.H α, ‖v‖ = 1) : ‖ContinuousLinearMap.id ℂ (R.H α)‖ = 1 := by
  refine le_antisymm ContinuousLinearMap.norm_id_le ?_
  obtain ⟨v, hv1⟩ := hv
  have h := (ContinuousLinearMap.id ℂ (R.H α)).le_opNorm v
  rw [ContinuousLinearMap.id_apply, hv1, mul_one] at h
  exact h

lemma bidualOne_notMem_ultraIdeal {Λ : Type} (R : RepFamily Λ)
    (hunit : ∀ α : Λ, ∃ v : R.H α, ‖v‖ = 1) (W : Ultrafilter Λ) :
    bidualOne ∉ ultraIdeal R W := by
  intro h1
  have hmem := h1 (1 / 2) (by norm_num)
  have hemp : {α : Λ | ‖bidualRep R α bidualOne‖ < (1 / 2 : ℝ)} = ∅ := by
    ext α
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    rw [bidualRep_one, norm_id_eq_one_of_unit R α (hunit α)]
    norm_num
  rw [hemp] at hmem
  exact W.empty_notMem hmem

lemma mem_ultraIdeal_of_rep_zero {Λ : Type} (R : RepFamily Λ) (W : Ultrafilter Λ)
    {S : Set Λ} (hSW : S ∈ W) {Φ : Bidual} (hzero : ∀ α ∈ S, bidualRep R α Φ = 0) :
    Φ ∈ ultraIdeal R W := by
  intro ε hε
  refine W.sets_of_superset hSW (fun α hα => ?_)
  change ‖bidualRep R α Φ‖ < ε
  rw [hzero α hα, norm_zero]
  exact hε

lemma notMem_ultraIdeal_of_rep_id {Λ : Type} (R : RepFamily Λ)
    (hunit : ∀ α : Λ, ∃ v : R.H α, ‖v‖ = 1) (W : Ultrafilter Λ)
    {S : Set Λ} (hSW : S ∈ W) {Φ : Bidual}
    (hid : ∀ α ∈ S, bidualRep R α Φ = ContinuousLinearMap.id ℂ (R.H α)) :
    Φ ∉ ultraIdeal R W := by
  intro hΦ
  have hinter : S ∩ {α : Λ | ‖bidualRep R α Φ‖ < (1 / 2 : ℝ)} ∈ W :=
    W.inter_sets hSW (hΦ (1 / 2) (by norm_num))
  have hemp : S ∩ {α : Λ | ‖bidualRep R α Φ‖ < (1 / 2 : ℝ)} = ∅ := by
    ext α
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
      not_lt]
    intro hα
    rw [hid α hα, norm_id_eq_one_of_unit R α (hunit α)]
    norm_num
  rw [hemp] at hinter
  exact W.empty_notMem hinter

lemma isClosedTwoSidedIdeal_iInter {ι : Type} {p : ι → Prop} {I : ι → Set Bidual}
    (hI : ∀ i, p i → IsClosedTwoSidedIdeal (I i)) :
    IsClosedTwoSidedIdeal (⋂ (i : ι) (_ : p i), I i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Set.mem_iInter]
    intro i hi
    refine (hI i hi).1 x (fun ε hε => ?_)
    obtain ⟨y, hy, hxy⟩ := hx ε hε
    exact ⟨y, (Set.mem_iInter₂.mp hy) i hi, hxy⟩
  · simp only [Set.mem_iInter]
    intro i hi
    exact (hI i hi).2.1
  · intro x y hx hy
    simp only [Set.mem_iInter] at hx hy ⊢
    intro i hi
    exact (hI i hi).2.2.1 (hx i hi) (hy i hi)
  · intro c x hx
    simp only [Set.mem_iInter] at hx ⊢
    intro i hi
    exact (hI i hi).2.2.2.1 c (hx i hi)
  · intro a x hx
    simp only [Set.mem_iInter] at hx ⊢
    intro i hi
    exact (hI i hi).2.2.2.2.1 a (hx i hi)
  · intro x hx a
    simp only [Set.mem_iInter] at hx ⊢
    intro i hi
    exact (hI i hi).2.2.2.2.2 (hx i hi) a

lemma main_proof :
    Cardinal.mk {I : Set Bidual // IsClosedTwoSidedIdeal I} =
      (2 : Cardinal) ^ ((2 : Cardinal) ^ ((2 : Cardinal) ^ Cardinal.continuum)) ∧
    Cardinal.mk {I : Set Bidual // IsMaximalClosedIdeal I} =
      (2 : Cardinal) ^ ((2 : Cardinal) ^ ((2 : Cardinal) ^ Cardinal.continuum)) ∧
    Nonempty ((Set (Set (Ultrafilter ℕ))) ↪o {I : Set Bidual // IsClosedTwoSidedIdeal I}) := by
  classical
  obtain ⟨Λ, R, ⟨eΛ⟩, hunit⟩ := exists_gns_repFamily
  have hInfUltra : Infinite (Ultrafilter ℕ) :=
    Infinite.of_injective pure Ultrafilter.pure_injective
  have hInfΛ : Infinite Λ := (Equiv.infinite_iff eΛ).mpr hInfUltra
  have hcard_ultra_Λ :
      #(Ultrafilter Λ) =
        (2 : Cardinal) ^ ((2 : Cardinal) ^ ((2 : Cardinal) ^ Cardinal.continuum)) := by
    rw [card_ultrafilter_eq Λ, Cardinal.mk_congr eΛ, card_ultrafilter_eq ℕ,
      Cardinal.mk_nat, Cardinal.two_power_aleph0]
  -- Part 1 & 2: Inject Ultrafilter Λ into maximal closed two-sided ideals
  have hex_max : ∀ W : Ultrafilter Λ,
      ∃ M : {I : Set Bidual // IsMaximalClosedIdeal I}, ultraIdeal R W ⊆ M.1 := by
    intro W
    obtain ⟨M, hsub, hmax⟩ :=
      exists_maximal_closedIdeal (ultraIdeal_isClosedTwoSidedIdeal R W)
        (bidualOne_notMem_ultraIdeal R hunit W)
    exact ⟨⟨M, hmax⟩, hsub⟩
  let maxOf : Ultrafilter Λ → {I : Set Bidual // IsMaximalClosedIdeal I} :=
    fun W => Classical.choose (hex_max W)
  have hmaxOf_sub : ∀ W : Ultrafilter Λ, ultraIdeal R W ⊆ (maxOf W).1 :=
    fun W => Classical.choose_spec (hex_max W)
  have hmaxOf_inj : Function.Injective maxOf := by
    intro W₁ W₂ hEq
    by_contra hne
    have hex_sep : ∃ S : Set Λ, S ∈ W₁ ∧ Sᶜ ∈ W₂ := by
      by_contra hnone
      push Not at hnone
      apply hne
      ext S
      constructor
      · intro hS
        have hnc : Sᶜ ∉ W₂ := hnone S hS
        exact (Ultrafilter.compl_mem_iff_notMem.not.mp hnc) |> not_not.mp
      · intro hS
        by_contra hS1
        have hSc1 : Sᶜ ∈ W₁ := Ultrafilter.compl_mem_iff_notMem.mpr hS1
        have hScc2 : Sᶜᶜ ∉ W₂ := hnone Sᶜ hSc1
        rw [compl_compl] at hScc2
        exact hScc2 hS
    obtain ⟨S, hS1, hSc2⟩ := hex_sep
    obtain ⟨Φ, _, hΦ0, hΦ1⟩ := exists_separating_bidual R S
    have hΦ_in_1 : Φ ∈ (maxOf W₁).1 :=
      hmaxOf_sub W₁ (mem_ultraIdeal_of_rep_zero R W₁ hS1 hΦ0)
    have h1mΦ_in_2 : bidualOne - Φ ∈ (maxOf W₂).1 := by
      refine hmaxOf_sub W₂ (mem_ultraIdeal_of_rep_zero R W₂ hSc2 fun α hα => ?_)
      rw [bidualRep_sub, bidualRep_one, hΦ1 α hα, sub_self]
    rw [← hEq] at h1mΦ_in_2
    have hone_in : bidualOne ∈ (maxOf W₁).1 := by
      have hadd := (maxOf W₁).2.1.2.2.1 hΦ_in_1 h1mΦ_in_2
      simpa using hadd
    exact (maxOf W₁).2.2.1 (ideal_eq_univ_of_one_mem (maxOf W₁).2.1 hone_in)
  have hcard_max_ge :
      (2 : Cardinal) ^ ((2 : Cardinal) ^ ((2 : Cardinal) ^ Cardinal.continuum)) ≤
        #{I : Set Bidual // IsMaximalClosedIdeal I} := by
    rw [← hcard_ultra_Λ]
    exact Cardinal.mk_le_of_injective hmaxOf_inj
  have hcard_max_le_all :
      #{I : Set Bidual // IsMaximalClosedIdeal I} ≤
        #{I : Set Bidual // IsClosedTwoSidedIdeal I} := by
    refine Cardinal.mk_le_of_injective
      (f := fun M : {I : Set Bidual // IsMaximalClosedIdeal I} => ⟨M.1, M.2.1⟩) ?_
    intro M₁ M₂ h
    exact Subtype.ext (congrArg (fun x : {I : Set Bidual // IsClosedTwoSidedIdeal I} => x.1) h)
  have hcard_all_eq :
      #{I : Set Bidual // IsClosedTwoSidedIdeal I} =
        (2 : Cardinal) ^ ((2 : Cardinal) ^ ((2 : Cardinal) ^ Cardinal.continuum)) :=
    le_antisymm card_closedIdeals_le (hcard_max_ge.trans hcard_max_le_all)
  have hcard_max_eq :
      #{I : Set Bidual // IsMaximalClosedIdeal I} =
        (2 : Cardinal) ^ ((2 : Cardinal) ^ ((2 : Cardinal) ^ Cardinal.continuum)) :=
    le_antisymm (hcard_max_le_all.trans card_closedIdeals_le) hcard_max_ge
  -- Part 3: Order-embedding of Set (Set (Ultrafilter ℕ)) into the ideal lattice
  obtain ⟨T, W, hTW_mem, hTW_sep⟩ := exists_separated_ultrafilters Λ
  let eSub : Set (Ultrafilter ℕ) ≃ Set Λ :=
    { toFun := fun B => eΛ ⁻¹' B
      invFun := fun A => eΛ.symm ⁻¹' A
      left_inv := fun B => by ext x; simp
      right_inv := fun A => by ext x; simp }
  let embed : Set (Set (Ultrafilter ℕ)) → {I : Set Bidual // IsClosedTwoSidedIdeal I} :=
    fun Z =>
      ⟨⋂ (B : Set (Ultrafilter ℕ)) (_ : B ∉ Z), ultraIdeal R (W (eSub B)),
       isClosedTwoSidedIdeal_iInter (fun B _ => ultraIdeal_isClosedTwoSidedIdeal R (W (eSub B)))⟩
  have hembed_iff : ∀ Z₁ Z₂ : Set (Set (Ultrafilter ℕ)), Z₁ ≤ Z₂ ↔ embed Z₁ ≤ embed Z₂ := by
    intro Z₁ Z₂
    constructor
    · intro hle Φ hΦ
      simp only [embed, Set.mem_iInter] at hΦ ⊢
      intro B hB2
      exact hΦ B (fun hB1 => hB2 (hle hB1))
    · intro hle B₀ hB₀1
      by_contra hB₀2
      let A₀ : Set Λ := eSub B₀
      obtain ⟨Φ, _, hΦ0, hΦ1⟩ := exists_separating_bidual R (T A₀)ᶜ
      have hΦ_in_1 : Φ ∈ (embed Z₁).1 := by
        simp only [embed, Set.mem_iInter]
        intro B hB1
        have hneB : B ≠ B₀ := fun h => hB1 (h ▸ hB₀1)
        have hneA : A₀ ≠ eSub B := fun h => hneB (eSub.injective h.symm)
        exact mem_ultraIdeal_of_rep_zero R (W (eSub B)) (hTW_sep A₀ (eSub B) hneA) hΦ0
      have hΦ_in_2 : Φ ∈ (embed Z₂).1 := hle hΦ_in_1
      have hΦ_in_WA₀ : Φ ∈ ultraIdeal R (W A₀) := by
        simp only [embed, Set.mem_iInter] at hΦ_in_2
        exact hΦ_in_2 B₀ hB₀2
      have hnot : Φ ∉ ultraIdeal R (W A₀) :=
        notMem_ultraIdeal_of_rep_id R hunit (W A₀) (hTW_mem A₀)
          (fun α hα => hΦ1 α (fun h => h hα))
      exact hnot hΦ_in_WA₀
  exact ⟨hcard_all_eq, hcard_max_eq,
    ⟨OrderEmbedding.ofMapLEIff embed (fun Z₁ Z₂ => (hembed_iff Z₁ Z₂).symm)⟩⟩

end OMA.S_mo_167902.Proof

theorem OMA.solution : type_of% @OMA.S_mo_167902.main :=
  OMA.S_mo_167902.Proof.main_proof
