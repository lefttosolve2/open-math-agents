import OMAStatements.S_mo_50156
import Mathlib

/-!
Counterexample: V is the plane x 0 + x 1 + x 2 = 0 (kernel of the coordinate sum).
If W of dimension 2 norms V, the compactness of the test ball gives, for x = (2,-1,-1)
and its permutations, a test vector y attaining the sup norm 2, and linear arithmetic
forces y to be a standard basis vector. So W contains the three basis vectors,
hence W = ⊤ of dimension 3, a contradiction.
-/

open OMA.S_mo_50156 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_50156.main) := by
  intro h
  let φ : Vec →ₗ[ℝ] ℝ :=
    { toFun := fun x => x 0 + x 1 + x 2
      map_add' := fun x y => by simp only [Pi.add_apply]; ring
      map_smul' := fun m x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hrange : LinearMap.range φ = ⊤ :=
    LinearMap.range_eq_top.mpr fun r => ⟨fun _ => r / 3, by show r / 3 + r / 3 + r / 3 = r; ring⟩
  have hV : Module.finrank ℝ (LinearMap.ker φ) = 2 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h1
    omega
  obtain ⟨W, hW, hnorm⟩ := h _ hV
  have key : ∀ x : Vec, x ∈ LinearMap.ker φ → ∃ y ∈ W,
      |y 0| + |y 1| + |y 2| ≤ 1 ∧ x 0 * y 0 + x 1 * y 1 + x 2 * y 2 = ‖x‖ := by
    intro x hx
    have hcl : IsClosed (testBall W) := by
      show IsClosed ((W : Set Vec) ∩ {y : Vec | ∑ j, |y j| ≤ 1})
      exact W.closed_of_finiteDimensional.inter (isClosed_le (by fun_prop) continuous_const)
    have hsub : testBall W ⊆ Metric.closedBall 0 1 := by
      intro y hy
      obtain ⟨_, hy1⟩ : y ∈ W ∧ ∑ j, |y j| ≤ 1 := hy
      rw [mem_closedBall_zero_iff]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
      rw [Real.norm_eq_abs]
      exact (Finset.single_le_sum (f := fun j => |y j|) (fun j _ => abs_nonneg (y j))
        (Finset.mem_univ i)).trans hy1
    have hK : IsCompact (testBall W) := (isCompact_closedBall 0 1).of_isClosed_subset hcl hsub
    have hcont : Continuous (pairing x) :=
      continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
    have h0 : (0 : Vec) ∈ testBall W := ⟨W.zero_mem, by simp⟩
    obtain ⟨y, hy, hxy⟩ := (hK.image hcont).sSup_mem ⟨_, Set.mem_image_of_mem _ h0⟩
    obtain ⟨hyW, hy1⟩ : y ∈ W ∧ ∑ j, |y j| ≤ 1 := hy
    refine ⟨y, hyW, ?_, ?_⟩
    · rw [Fin.sum_univ_three] at hy1
      exact hy1
    · rw [hnorm x hx, ← hxy, pairing, Fin.sum_univ_three]
  have e0 : (![1, 0, 0] : Vec) ∈ W := by
    have c0 : (![2, -1, -1] : Vec) 0 = 2 := rfl
    have c1 : (![2, -1, -1] : Vec) 1 = -1 := rfl
    have c2 : (![2, -1, -1] : Vec) 2 = -1 := rfl
    obtain ⟨y, hyW, hy1, hxy⟩ := key ![2, -1, -1] (by
      rw [LinearMap.mem_ker]
      show (![2, -1, -1] : Vec) 0 + ![2, -1, -1] 1 + ![2, -1, -1] 2 = 0
      rw [c0, c1, c2]
      norm_num)
    have hn : ‖(![2, -1, -1] : Vec)‖ = 2 := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_) ?_
      · fin_cases i <;> norm_num
      · have := norm_le_pi_norm (![2, -1, -1] : Vec) 0
        norm_num at this
        exact this
    rw [hn, c0, c1, c2] at hxy
    have a0 := le_abs_self (y 0)
    have a1 := neg_abs_le (y 1)
    have a2 := neg_abs_le (y 2)
    have b0 := abs_nonneg (y 0)
    have b1 := abs_nonneg (y 1)
    have b2 := abs_nonneg (y 2)
    have z1 : y 1 = 0 := abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))
    have z2 : y 2 = 0 := abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))
    have z0 : y 0 = 1 := by linarith
    convert hyW using 1
    funext i
    fin_cases i <;> simp [z0, z1, z2]
  have e1 : (![0, 1, 0] : Vec) ∈ W := by
    have c0 : (![-1, 2, -1] : Vec) 0 = -1 := rfl
    have c1 : (![-1, 2, -1] : Vec) 1 = 2 := rfl
    have c2 : (![-1, 2, -1] : Vec) 2 = -1 := rfl
    obtain ⟨y, hyW, hy1, hxy⟩ := key ![-1, 2, -1] (by
      rw [LinearMap.mem_ker]
      show (![-1, 2, -1] : Vec) 0 + ![-1, 2, -1] 1 + ![-1, 2, -1] 2 = 0
      rw [c0, c1, c2]
      norm_num)
    have hn : ‖(![-1, 2, -1] : Vec)‖ = 2 := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_) ?_
      · fin_cases i <;> norm_num
      · have := norm_le_pi_norm (![-1, 2, -1] : Vec) 1
        norm_num at this
        exact this
    rw [hn, c0, c1, c2] at hxy
    have a0 := neg_abs_le (y 0)
    have a1 := le_abs_self (y 1)
    have a2 := neg_abs_le (y 2)
    have b0 := abs_nonneg (y 0)
    have b1 := abs_nonneg (y 1)
    have b2 := abs_nonneg (y 2)
    have z0 : y 0 = 0 := abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))
    have z2 : y 2 = 0 := abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))
    have z1 : y 1 = 1 := by linarith
    convert hyW using 1
    funext i
    fin_cases i <;> simp [z0, z1, z2]
  have e2 : (![0, 0, 1] : Vec) ∈ W := by
    have c0 : (![-1, -1, 2] : Vec) 0 = -1 := rfl
    have c1 : (![-1, -1, 2] : Vec) 1 = -1 := rfl
    have c2 : (![-1, -1, 2] : Vec) 2 = 2 := rfl
    obtain ⟨y, hyW, hy1, hxy⟩ := key ![-1, -1, 2] (by
      rw [LinearMap.mem_ker]
      show (![-1, -1, 2] : Vec) 0 + ![-1, -1, 2] 1 + ![-1, -1, 2] 2 = 0
      rw [c0, c1, c2]
      norm_num)
    have hn : ‖(![-1, -1, 2] : Vec)‖ = 2 := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_) ?_
      · fin_cases i <;> norm_num
      · have := norm_le_pi_norm (![-1, -1, 2] : Vec) 2
        rw [c2] at this
        norm_num at this
        exact this
    rw [hn, c0, c1, c2] at hxy
    have a0 := neg_abs_le (y 0)
    have a1 := neg_abs_le (y 1)
    have a2 := le_abs_self (y 2)
    have b0 := abs_nonneg (y 0)
    have b1 := abs_nonneg (y 1)
    have b2 := abs_nonneg (y 2)
    have z0 : y 0 = 0 := abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))
    have z1 : y 1 = 0 := abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))
    have z2 : y 2 = 1 := by linarith
    convert hyW using 1
    funext i
    fin_cases i <;> simp [z0, z1, z2]
  have htop : W = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun v => ?_
    have hv : v = v 0 • (![1, 0, 0] : Vec) + v 1 • ![0, 1, 0] + v 2 • ![0, 0, 1] := by
      funext i
      fin_cases i <;> simp
    rw [hv]
    exact W.add_mem (W.add_mem (W.smul_mem _ e0) (W.smul_mem _ e1)) (W.smul_mem _ e2)
  rw [htop, finrank_top, Module.finrank_fin_fun] at hW
  omega
