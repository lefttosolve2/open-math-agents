import OMAStatements.S_mo_17712

open Set OMA.S_mo_17712
open scoped BigOperators

private theorem quartic_scale {n : ℕ} (Q : Fin n → Fin n → Fin n → Fin n → ℝ)
    (t : ℝ) (x : Fin n → ℝ) : quartic Q (fun i => t * x i) = t ^ 4 * quartic Q x := by
  unfold quartic
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem OMA.solution : type_of% @OMA.S_mo_17712.main := by
  intro n Q
  have hcast (z : Fin n → ℚ) :
      quartic Q (fun i => (z i : ℝ)) =
        ∑ i, ∑ j, ∑ k, ∑ l, Q i j k l * ((z i * z j * z k * z l : ℚ) : ℝ) := by
    simp [quartic]
  constructor
  · rintro ⟨b, hb⟩ z
    rw [← hcast]
    by_contra! hn
    let x : Fin n → ℝ := fun i => z i
    let t := 1 + |b| / (-quartic Q x)
    change quartic Q x < 0 at hn
    have hp : 0 < -quartic Q x := neg_pos.mpr hn
    have ht : 1 ≤ t := le_add_of_nonneg_right (div_nonneg (abs_nonneg _) hp.le)
    have hmul : t * (-quartic Q x) = -quartic Q x + |b| := by
      dsimp [t]
      rw [add_mul, one_mul, div_mul_cancel₀ _ hp.ne']
    have ht' : t ≤ t ^ 4 := by
      simpa using pow_le_pow_right₀ ht (show 1 ≤ 4 by decide)
    have hb' := hb (mem_range_self (fun i => t * x i))
    rw [quartic_scale] at hb'
    have := mul_le_mul_of_nonneg_right ht' (show 0 ≤ -quartic Q x by linarith)
    linarith [neg_abs_le b]
  · intro h
    let R : Set (Fin n → ℝ) := univ.pi fun _ => range (fun q : ℚ => (q : ℝ))
    have hd : Dense R := (dense_pi univ fun _ _ => Rat.denseRange_cast)
    have hcont : Continuous (quartic Q) := by unfold quartic; fun_prop
    have hc : IsClosed {x | 0 ≤ quartic Q x} := isClosed_le continuous_const hcont
    have hsub : R ⊆ {x | 0 ≤ quartic Q x} := by
      intro x hx
      classical
      choose z hz using (show ∀ i, ∃ q : ℚ, (q : ℝ) = x i from
        fun i => hx i trivial)
      rw [show x = fun i => (z i : ℝ) from (funext hz).symm, mem_ofPred_eq, hcast]
      exact h z
    exact ⟨0, fun _ ⟨x, hx⟩ => hx ▸ (hc.closure_subset_iff.mpr hsub (hd x))⟩
