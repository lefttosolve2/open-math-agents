import OMAStatements.S_mo_50156
import Mathlib

namespace OMA.P50156

open OMA.S_mo_50156

theorem exists_max (x : Vec) (W : Submodule ℝ Vec)
    (h : ‖x‖ = sSup (pairing x '' testBall W)) :
    ∃ y ∈ testBall W, pairing x y = ‖x‖ := by
  have hcl : IsClosed (testBall W) := by
    have h1 : IsClosed (W : Set Vec) := Submodule.closed_of_finiteDimensional W
    have h2 : IsClosed {y : Vec | ∑ j, |y j| ≤ 1} :=
      isClosed_le (continuous_finsetSum _ (fun j _ => (continuous_apply j).abs))
        continuous_const
    exact h1.inter h2
  have hbd : Bornology.IsBounded (testBall W) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun y hy => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun j => ?_)
    rw [Real.norm_eq_abs]
    exact le_trans (Finset.single_le_sum (f := fun j => |y j|)
      (fun i _ => abs_nonneg (y i)) (Finset.mem_univ j)) hy.2
  have hK : IsCompact (testBall W) := Metric.isCompact_of_isClosed_isBounded hcl hbd
  have hc : Continuous (pairing x) := by
    unfold pairing
    exact continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_apply j))
  have hne : (pairing x '' testBall W).Nonempty := by
    refine ⟨pairing x 0, 0, ⟨W.zero_mem, ?_⟩, rfl⟩
    simp
  obtain ⟨y, hy, hxy⟩ := (hK.image hc).sSup_mem hne
  exact ⟨y, hy, hxy.trans h.symm⟩

theorem alg (a b c : ℝ) (h : |a| + |b| + |c| ≤ 1) (h2 : 2 * a - b - c = 2) :
    a = 1 ∧ b = 0 ∧ c = 0 := by
  have ha := le_abs_self a
  have hb := neg_abs_le b
  have hc := neg_abs_le c
  have hb0 := abs_nonneg b
  have hc0 := abs_nonneg c
  have hb' : |b| = 0 := by linarith
  have hc' : |c| = 0 := by linarith
  rw [abs_eq_zero] at hb' hc'
  subst hb' hc'
  refine ⟨by linarith, rfl, rfl⟩

end OMA.P50156

open OMA.S_mo_50156 OMA.P50156 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_50156.main) := by
  intro H
  let v1 : Vec := ![2, -1, -1]
  let v2 : Vec := ![-1, 2, -1]
  let v3 : Vec := ![-1, -1, 2]
  have hli : LinearIndependent ℝ ![v1, v2] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have e0 := congrFun hst 0
    have e1 := congrFun hst 1
    simp [v1, v2] at e0 e1
    constructor <;> linarith
  set V := Submodule.span ℝ (Set.range ![v1, v2]) with hV
  have hVr : Module.finrank ℝ V = 2 := by
    rw [hV, finrank_span_eq_card hli]
    simp
  have hv1 : v1 ∈ V := Submodule.subset_span ⟨0, rfl⟩
  have hv2 : v2 ∈ V := Submodule.subset_span ⟨1, rfl⟩
  have hv3 : v3 ∈ V := by
    have : v3 = -(v1 + v2) := by
      funext j
      fin_cases j <;> simp [v1, v2, v3] <;> norm_num
    rw [this]
    exact V.neg_mem (V.add_mem hv1 hv2)
  obtain ⟨W, hW, hWx⟩ := H V hVr
  have norm2 : ∀ x : Vec, (∀ j, |x j| ≤ 2) → (∃ j, |x j| = 2) → ‖x‖ = 2 := by
    intro x hx ⟨j, hj⟩
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 (fun i => ?_)
      rw [Real.norm_eq_abs]; exact hx i
    · have := norm_le_pi_norm x j
      rw [Real.norm_eq_abs, hj] at this
      exact this
  have key : ∀ x ∈ V, ∀ j : Fin 3, x j = 2 → (∀ k, k ≠ j → x k = -1) →
      (Pi.single j 1 : Vec) ∈ W := by
    intro x hx j hj hk
    have hn : ‖x‖ = 2 := by
      apply norm2
      · intro i
        by_cases hij : i = j
        · subst hij; rw [hj]; norm_num
        · rw [hk i hij]; norm_num
      · exact ⟨j, by rw [hj]; norm_num⟩
    obtain ⟨y, ⟨hyW, hy1⟩, hxy⟩ := exists_max x W (hWx x hx)
    rw [hn] at hxy
    unfold pairing at hxy
    rw [Fin.sum_univ_three] at hxy hy1
    have hyeq : y = Pi.single j 1 := by
      fin_cases j
      · simp at hj hk
        rw [hj, hk 1 (by decide), hk 2 (by decide)] at hxy
        obtain ⟨a, b, c⟩ := alg (y 0) (y 1) (y 2) (by linarith) (by linarith)
        funext i; fin_cases i <;> simp [a, b, c]
      · simp at hj hk
        rw [hj, hk 0 (by decide), hk 2 (by decide)] at hxy
        obtain ⟨a, b, c⟩ := alg (y 1) (y 0) (y 2) (by linarith) (by linarith)
        funext i; fin_cases i <;> simp [a, b, c]
      · simp at hj hk
        rw [hj, hk 0 (by decide), hk 1 (by decide)] at hxy
        obtain ⟨a, b, c⟩ := alg (y 2) (y 0) (y 1) (by linarith) (by linarith)
        funext i; fin_cases i <;> simp [a, b, c]
    rw [← hyeq]; exact hyW
  have h0 := key v1 hv1 0 (by simp [v1]) (by intro k hk; fin_cases k <;> simp [v1] at hk ⊢)
  have h1 := key v2 hv2 1 (by simp [v2]) (by intro k hk; fin_cases k <;> simp [v2] at hk ⊢)
  have h2 := key v3 hv3 2 (by simp [v3]) (by intro k hk; fin_cases k <;> simp [v3] at hk ⊢)
  have htop : W = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = v 0 • (Pi.single 0 1 : Vec) + v 1 • (Pi.single 1 1 : Vec) +
        v 2 • (Pi.single 2 1 : Vec) := by
      funext i; fin_cases i <;> simp
    rw [hv]
    exact W.add_mem (W.add_mem (W.smul_mem _ h0) (W.smul_mem _ h1)) (W.smul_mem _ h2)
  rw [htop, finrank_top] at hW
  simp at hW
