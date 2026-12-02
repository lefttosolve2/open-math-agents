import OMAStatements.S_mo_200668
import Mathlib

open scoped Pointwise

namespace OMA.W208

theorem greedy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (w : Fin n → E) (s : Finset (Fin n)) :
    ∃ ε : Fin n → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ‖∑ i ∈ s, ε i • w i‖ ^ 2 ≤ ∑ i ∈ s, ‖w i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => Or.inl rfl, by simp⟩
  | insert a s ha ih =>
    obtain ⟨ε, hε, hle⟩ := ih
    set v := ∑ i ∈ s, ε i • w i with hv
    let σ : ℝ := if inner ℝ v (w a) ≤ 0 then 1 else -1
    have hσ : σ = 1 ∨ σ = -1 := by
      by_cases h : inner ℝ v (w a) ≤ 0 <;> simp [σ, h]
    have hσi : σ * inner ℝ v (w a) ≤ 0 := by
      by_cases h : inner ℝ v (w a) ≤ 0
      · simp [σ, h]
      · simp only [σ, h, if_false]; linarith [not_le.mp h]
    have hσsq : σ ^ 2 = 1 := by rcases hσ with h | h <;> simp [h]
    refine ⟨Function.update ε a σ, ?_, ?_⟩
    · intro i
      by_cases h : i = a
      · subst h; simpa using hσ
      · simpa [Function.update_of_ne h] using hε i
    · rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hs : ∑ i ∈ s, Function.update ε a σ i • w i = v := by
        rw [hv]
        apply Finset.sum_congr rfl
        intro i hi
        have : i ≠ a := fun h => ha (h ▸ hi)
        simp [Function.update_of_ne this]
      rw [hs, Function.update_self]
      have : ‖σ • w a + v‖ ^ 2 = ‖v‖ ^ 2 + 2 * (σ * inner ℝ v (w a)) + ‖w a‖ ^ 2 := by
        rw [add_comm, @norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hσsq,
          inner_smul_right]
        ring
      rw [this]
      nlinarith

end OMA.W208

open OMA.W208 in
theorem OMA.solution : type_of% @OMA.S_mo_200668.main := by
  intro n
  let L : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] PiLp 1 (fun _ : Fin n => ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).trans (WithLp.linearEquiv 1 ℝ (Fin n → ℝ)).symm
  have hL : ∀ x, ‖L x‖ = ∑ i, |x i| := by
    intro x
    rw [PiLp.norm_eq_of_L1]
    simp [L]
  let Lc := L.toContinuousLinearEquiv
  have hLc : ∀ x, Lc x = L x := fun _ => rfl
  refine ⟨Lc ⁻¹' Metric.closedBall 0 1, ?_, ?_, ?_, ?_, ?_⟩
  · exact (convex_closedBall _ _).linear_preimage L.toLinearMap
  · intro x hx
    simpa using hx
  · exact Lc.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)
  · refine ⟨0, ?_⟩
    have hopen : IsOpen (Lc ⁻¹' Metric.ball 0 1) := Metric.isOpen_ball.preimage Lc.continuous
    apply interior_mono (Set.preimage_mono Metric.ball_subset_closedBall)
    rw [hopen.interior_eq]
    simp
  · intro S T c hc h1 h2
    have memK : ∀ x, x ∈ Lc ⁻¹' Metric.closedBall 0 1 ↔ ∑ i, |x i| ≤ 1 := by
      intro x
      simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, hLc, hL]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simpa using hc
    let w : Fin n → EuclideanSpace ℝ (Fin n) := fun i => S.symm (T (EuclideanSpace.single i 1))
    obtain ⟨ε, hε, hle⟩ := greedy w Finset.univ
    have hw : ∀ i, ‖w i‖ ≤ c := by
      intro i
      have hk : EuclideanSpace.single i (1 : ℝ) ∈ Lc ⁻¹' Metric.closedBall 0 1 := by
        rw [memK]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [hj]
        · simp
      obtain ⟨y, ⟨b, hb, rfl⟩, hy⟩ := h2 ⟨_, hk, rfl⟩
      have : w i = c • b := by
        simp only [w, ← hy, map_smul, LinearEquiv.symm_apply_apply]
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
      have : ‖b‖ ≤ 1 := by simpa using hb
      nlinarith [norm_nonneg b]
    let x : EuclideanSpace ℝ (Fin n) := ∑ i, ε i • EuclideanSpace.single i 1
    have hxi : ∀ j, x j = ε j := by
      intro j
      simp [x, Pi.single_apply]
    have hAx : S.symm (T x) = ∑ i, ε i • w i := by
      simp [x, w, map_sum, map_smul]
    set lam := ‖S.symm (T x)‖ with hlam
    have habs : ∀ i, |ε i| = 1 := by
      intro i; rcases hε i with h | h <;> simp [h]
    have hx0 : x ≠ 0 := by
      intro h0
      have := hxi ⟨0, hn⟩
      rw [h0] at this
      have h1' := habs ⟨0, hn⟩
      rw [← this] at h1'
      simp at h1'
    have hlpos : 0 < lam := by
      rw [hlam, norm_pos_iff]
      intro h0
      apply hx0
      have : T x = 0 := by simpa using congrArg S h0
      simpa using this
    have hnl : (n : ℝ) ≤ lam := by
      have hy : lam⁻¹ • S.symm (T x) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hlpos), ← hlam, inv_mul_cancel₀ hlpos.ne']
      obtain ⟨k, hk, hTk⟩ := h1 ⟨_, hy, rfl⟩
      have : k = lam⁻¹ • x := by
        apply T.injective
        rw [hTk, map_smul, LinearEquiv.apply_symm_apply, map_smul]
      rw [this, memK] at hk
      have : ∑ i, |(lam⁻¹ • x) i| = n * lam⁻¹ := by
        simp [hxi, abs_mul, habs, abs_of_pos (inv_pos.mpr hlpos)]
      rw [this] at hk
      rw [← div_eq_mul_inv, div_le_one hlpos] at hk
      exact hk
    have hsum : ∑ i, ‖w i‖ ^ 2 ≤ n * c ^ 2 := by
      calc ∑ i, ‖w i‖ ^ 2 ≤ ∑ _i : Fin n, c ^ 2 :=
            Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hw i) 2
        _ = n * c ^ 2 := by simp
    rw [← hAx, ← hlam] at hle
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have key : (n : ℝ) ≤ c ^ 2 := by
      have : (n : ℝ) ^ 2 ≤ n * c ^ 2 := by nlinarith
      nlinarith
    calc Real.sqrt n ≤ Real.sqrt (c ^ 2) := Real.sqrt_le_sqrt key
      _ = c := Real.sqrt_sq hc
