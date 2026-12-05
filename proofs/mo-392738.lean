import OMAStatements.S_mo_392738
import Mathlib

-- Credit: @menelikbaye-digitalmethod

open Filter Set Topology

/-- Every retained odd term is offset by the even term immediately after it. -/
private theorem even_sum (w : ℕ → ℝ) (h0 : w 0 = 1) (m : ℕ)
    (hw : ∀ j ≤ 2*m, 1/2 ≤ w j ∧ w j ≤ 1) :
    1 ≤ ∑ j ∈ Finset.range (2*m+1), w j * (-2 : ℝ)^j := by
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    have prev := ih (fun j hj => hw j (by omega))
    have odd := (hw (2*m+1) (by omega)).2
    have even := (hw (2*m+2) (by omega)).1
    have pair := mul_nonneg (show 0 ≤ 2*w (2*m+2) - w (2*m+1) by linarith) (show 0 ≤ (4:ℝ)^m by positivity)
    rw [show 2*(m+1)+1 = (2*m+1)+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [pow_succ, pow_mul, show (-2:ℝ)^2 = 4 by norm_num]
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_392738.main := by
  let outer : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let inner : ContDiffBump (0 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩
  let ψ : ℝ → ℝ := fun t => (3/4 : ℝ) * outer t + (1/4 : ℝ) * inner t
  have ho (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : outer t = 1 := by
    apply outer.one_of_mem_closedBall
    simpa [outer, Real.dist_eq, abs_of_nonneg ht.1] using ht.2
  have hi (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1/2)) : inner t = 1 := by
    apply inner.one_of_mem_closedBall
    simpa [inner, Real.dist_eq, abs_of_nonneg ht.1] using ht.2
  have bounds (t : ℝ) : 0 ≤ ψ t ∧ ψ t ≤ 1 := by
    dsimp [ψ]; constructor <;> linarith [outer.nonneg' t, inner.nonneg' t, outer.le_one (x := t), inner.le_one (x := t)]
  have flat (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1/2)) : ψ t = 1 := by
    simp [ψ, ho t ⟨ht.1, by linarith [ht.2]⟩, hi t ht]; norm_num
  let G := fun ε : ℝ => ⌊1/ε⌋₊
  let U := {z : ℂ | z.re < 1}
  refine ⟨ψ, G, fun _ => 1, U, fun z => (1-z)⁻¹, -2, ?_, ?_, bounds, flat,
    fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (contDiff_const.mul outer.contDiff).add (contDiff_const.mul inner.contDiff)
  · exact (outer.hasCompactSupport.mul_left (f := fun _ => (3/4 : ℝ))).add
      (inner.hasCompactSupport.mul_left (f := fun _ => (1/4 : ℝ)))
  · simpa [G, one_div, Function.comp_def] using tendsto_nat_floor_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  · exact isOpen_lt Complex.continuous_re continuous_const
  · exact ((convex_halfSpace_re_lt 1).isPathConnected ⟨0, by norm_num⟩).isConnected
  · intro z hz; exact (Complex.re_le_norm z).trans_lt hz
  · intro z hz; apply (analyticAt_const.sub analyticAt_id).inv
    intro h; have : z = 1 := (sub_eq_zero.mp h).symm
    subst z; exact (lt_irrefl (1:ℝ)) hz
  · intro z hz; simpa using hasSum_geometric_of_norm_lt_one hz
  · change (-2 : ℂ).re < 1; norm_num
  · norm_num
  · intro limit
    let N := fun m : ℕ => 2*(m+1)
    let ε := fun m : ℕ => ((N m : ℝ))⁻¹
    have hN : Tendsto N atTop atTop := by
      apply tendsto_atTop_atTop_of_monotone (fun i j h => by dsimp [N]; omega)
      exact fun k => ⟨k, by dsimp [N]; omega⟩
    have hε : Tendsto ε atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
    have hpoint (m : ℕ) : 1 ≤ (∑ j ∈ Finset.range (G (ε m)+1),
        ((ψ (ε m * j) : ℝ) : ℂ) * (1:ℂ) * (-2)^j).re := by
      have floor_eq : G (ε m) = N m := by simp [G, ε, one_div]
      rw [floor_eq]
      have h := even_sum (fun j => ψ (ε m * j)) (by simp [flat]) (m+1) (by
        intro j hj
        have pos : 0 < (N m : ℝ) := by dsimp [N]; positivity
        have le : (j : ℝ) ≤ (N m : ℝ) := by exact_mod_cast hj
        have ht : ε m * j ∈ Icc (0 : ℝ) 1 := by
          constructor
          · dsimp [ε]; positivity
          · change (N m : ℝ)⁻¹ * j ≤ 1
            rw [← div_eq_inv_mul]; exact (div_le_one pos).mpr le
        exact ⟨by dsimp [ψ]; rw [ho _ ht]; linarith [inner.nonneg' (ε m*j)], (bounds _).2⟩)
      simpa [N, ← Complex.ofReal_ofNat, ← Complex.ofReal_neg, ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, ← Complex.ofReal_sum] using h
    have hl := Complex.continuous_re.continuousAt.tendsto.comp (limit.comp hε)
    have bad := ge_of_tendsto hl (Eventually.of_forall hpoint)
    norm_num at bad
