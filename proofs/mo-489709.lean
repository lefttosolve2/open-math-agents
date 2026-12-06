import OMAStatements.S_mo_489709
import Mathlib

/-!
# Proof of mo-489709: Exact isometric embedding of k-point metric spaces into l_infinity^(k-1)

For `k = 1`, we embed into `Fin 1 → ℝ` via the zero vector. For `k ≥ 2`, we take `N = k - 1`
and map `x : Fin k` to the Fréchet vector `j ↦ dist (u x) (u j)` for `j < k - 1`; the `ℓ_∞`
triangle inequality bounds `dist (φ x) (φ y) ≤ dist (u x) (u y)`, while at least one of `x, y`
has index `< k - 1` when `x ≠ y`, giving equality.
-/

namespace OMA.P_mo_489709

theorem main_proof : type_of% @OMA.S_mo_489709.main := by
  intro X _ k hk u hu D hD
  by_cases hk1 : k = 1
  · subst hk1
    refine ⟨1, by norm_num, by norm_num, fun _ _ => 0, ?_, ?_⟩
    · intro x y _
      exact Subsingleton.elim x y
    · intro x y
      have hxy : x = y := Subsingleton.elim x y
      subst hxy
      simp
  · have hk2 : 2 ≤ k := by omega
    refine ⟨k - 1, by omega, le_max_right _ _,
      fun x (j : Fin (k - 1)) => dist (u x) (u ⟨j.1, by omega⟩), ?_, ?_⟩
    · intro x y hxy
      by_contra hne
      have hdist_le : dist (u x) (u y) ≤
          dist (fun (j : Fin (k - 1)) => dist (u x) (u ⟨j.1, by omega⟩))
               (fun (j : Fin (k - 1)) => dist (u y) (u ⟨j.1, by omega⟩)) := by
        have hlt : x.1 < k - 1 ∨ y.1 < k - 1 := by
          by_contra hnot
          push Not at hnot
          apply hne
          ext
          omega
        rcases hlt with hx | hy
        · let j : Fin (k - 1) := ⟨x.1, hx⟩
          have hj := dist_le_pi_dist
            (fun (i : Fin (k - 1)) => dist (u x) (u ⟨i.1, by omega⟩))
            (fun (i : Fin (k - 1)) => dist (u y) (u ⟨i.1, by omega⟩)) j
          have hxj : (⟨j.1, by omega⟩ : Fin k) = x := by ext; rfl
          simpa [j, hxj, dist_self, Real.dist_eq, abs_neg, abs_of_nonneg dist_nonneg,
            dist_comm] using hj
        · let j : Fin (k - 1) := ⟨y.1, hy⟩
          have hj := dist_le_pi_dist
            (fun (i : Fin (k - 1)) => dist (u x) (u ⟨i.1, by omega⟩))
            (fun (i : Fin (k - 1)) => dist (u y) (u ⟨i.1, by omega⟩)) j
          have hyj : (⟨j.1, by omega⟩ : Fin k) = y := by ext; rfl
          simpa [j, hyj, dist_self, Real.dist_eq, abs_of_nonneg dist_nonneg] using hj
      have hxy' : (fun j : Fin (k - 1) => dist (u x) (u ⟨j.1, by omega⟩)) =
          (fun j : Fin (k - 1) => dist (u y) (u ⟨j.1, by omega⟩)) := hxy
      rw [hxy', dist_self] at hdist_le
      exact hne (hu (dist_le_zero.mp hdist_le))
    · intro x y
      have h_upper : dist (fun (j : Fin (k - 1)) => dist (u x) (u ⟨j.1, by omega⟩))
          (fun (j : Fin (k - 1)) => dist (u y) (u ⟨j.1, by omega⟩)) ≤ dist (u x) (u y) := by
        rw [dist_pi_le_iff dist_nonneg]
        intro j
        rw [Real.dist_eq]
        exact abs_dist_sub_le (u x) (u y) (u ⟨j.1, by omega⟩)
      have h_lower : dist (u x) (u y) ≤
          dist (fun (j : Fin (k - 1)) => dist (u x) (u ⟨j.1, by omega⟩))
               (fun (j : Fin (k - 1)) => dist (u y) (u ⟨j.1, by omega⟩)) := by
        by_cases hxy : x = y
        · subst hxy
          simp
        · have hlt : x.1 < k - 1 ∨ y.1 < k - 1 := by
            by_contra hnot
            push Not at hnot
            apply hxy
            ext
            omega
          rcases hlt with hx | hy
          · let j : Fin (k - 1) := ⟨x.1, hx⟩
            have hj := dist_le_pi_dist
              (fun (i : Fin (k - 1)) => dist (u x) (u ⟨i.1, by omega⟩))
              (fun (i : Fin (k - 1)) => dist (u y) (u ⟨i.1, by omega⟩)) j
            have hxj : (⟨j.1, by omega⟩ : Fin k) = x := by ext; rfl
            simpa [j, hxj, dist_self, Real.dist_eq, abs_neg, abs_of_nonneg dist_nonneg,
              dist_comm] using hj
          · let j : Fin (k - 1) := ⟨y.1, hy⟩
            have hj := dist_le_pi_dist
              (fun (i : Fin (k - 1)) => dist (u x) (u ⟨i.1, by omega⟩))
              (fun (i : Fin (k - 1)) => dist (u y) (u ⟨i.1, by omega⟩)) j
            have hyj : (⟨j.1, by omega⟩ : Fin k) = y := by ext; rfl
            simpa [j, hyj, dist_self, Real.dist_eq, abs_of_nonneg dist_nonneg] using hj
      refine ⟨h_lower, h_upper.trans ?_⟩
      exact le_mul_of_one_le_left dist_nonneg hD.le

end OMA.P_mo_489709

theorem OMA.solution : type_of% @OMA.S_mo_489709.main := OMA.P_mo_489709.main_proof
