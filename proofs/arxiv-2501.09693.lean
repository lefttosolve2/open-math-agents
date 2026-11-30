import OMAStatements.S_arxiv_2501_09693

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2501_09693.main := by
  intro α ℓ hmono hbd μ hμ0 hμ β hβ
  have hβ' : ∀ n, β n = ∑' j, μ (j + n) := fun n => by
    rw [hβ]; exact tsum_congr fun j => by rw [add_comm]
  have hb : ∀ n, |α n| ≤ max |α 0| |ℓ| := fun n => by
    rw [abs_le]; constructor
    · have := hmono (Nat.zero_le n)
      have := neg_abs_le (α 0)
      have := le_max_left |α 0| |ℓ|
      linarith
    · have := le_abs_self ℓ
      have := le_max_right |α 0| |ℓ|
      linarith [hbd n]
  have hbn : ∀ n, 0 ≤ β n := fun n => by rw [hβ]; exact tsum_nonneg fun j => hμ0 _
  have hsm : Summable (fun n => μ n * α n) :=
    Summable.of_norm_bounded (g := fun n => μ n * max |α 0| |ℓ|) (hμ.mul_right _)
      (fun n => by
        rw [norm_mul, Real.norm_of_nonneg (hμ0 n)]
        exact mul_le_mul_of_nonneg_left (by simpa using hb n) (hμ0 n))
  have hstep : ∀ n, β n = μ n + β (n + 1) := fun n => by
    have hs : Summable (fun j => μ (j + n)) := (summable_nat_add_iff n).2 hμ
    rw [hβ', hs.tsum_eq_zero_add, hβ']
    simp only [zero_add]
    congr 1
    exact tsum_congr fun j => by congr 1; omega
  have hS : ∀ N, α 0 * β 0 + ∑ n ∈ Finset.range N, (α (n + 1) - α n) * β (n + 1)
      = α N * β N + ∑ n ∈ Finset.range N, μ n * α n := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc, ih, hstep N]
      ring
  have hlim : Tendsto (fun N => α N * β N) atTop (𝓝 0) := by
    have h0 : Tendsto β atTop (𝓝 0) := by
      exact (tendsto_sum_nat_add μ).congr fun n => (hβ' n).symm
    refine squeeze_zero_norm (a := fun N => max |α 0| |ℓ| * β N) (fun N => ?_) (by simpa using h0.const_mul _)
    rw [norm_mul, Real.norm_of_nonneg (hbn N)]
    exact mul_le_mul_of_nonneg_right (by simpa using hb N) (hbn N)
  have hnn : ∀ n, 0 ≤ (α (n + 1) - α n) * β (n + 1) := fun n =>
    mul_nonneg (sub_nonneg.2 (hmono (Nat.le_succ n))) (hbn _)
  have hT : Tendsto (fun N => ∑ n ∈ Finset.range N, μ n * α n) atTop (𝓝 (∑' n, μ n * α n)) :=
    hsm.hasSum.tendsto_sum_nat
  have hP : Tendsto (fun N => ∑ n ∈ Finset.range N, (α (n + 1) - α n) * β (n + 1)) atTop
      (𝓝 (∑' n, μ n * α n - α 0 * β 0)) := by
    have := (hlim.add hT).sub_const (α 0 * β 0)
    simp only [zero_add] at this
    refine this.congr fun N => ?_
    have := hS N
    linarith
  have hH := (hasSum_iff_tendsto_nat_of_nonneg hnn _).2 hP
  exact ⟨hH.summable, by rw [hH.tsum_eq]; ring⟩
