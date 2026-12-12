import OMAStatements.S_mo_426155
import Mathlib

namespace OMA.P426155
open Finset

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

lemma telescope (F : ℕ → V) (n : ℕ) :
    ∑ i ∈ range n, ((i:ℂ) • F (i+1) - (i:ℂ) • F i) =
      (n:ℂ) • F n - ∑ i ∈ range n, F (i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,ih,Nat.cast_succ,add_smul,one_smul]
    abel

end OMA.P426155

open OMA.P426155 Finset
theorem OMA.solution : type_of% @OMA.S_mo_426155.main := by
  intro V W _ _ _ _ n hn G C hG
  let Y := fun i : ℕ => C.comp (G^i)
  let D := (n:ℂ)⁻¹ • ∑ i ∈ range n, Y i
  let L := (n:ℂ)⁻¹ • ∑ i ∈ range n, (i:ℂ) • Y i
  have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have shift (i : ℕ) (w : W) : Y i (G w) = Y (i+1) w := by simp [Y,pow_succ]
  have cy (w) : ∑ i ∈ range n, Y (i+1) w = ∑ i ∈ range n, Y i w := by
    apply sub_eq_zero.mp
    rw [← sum_sub_distrib, sum_range_sub (fun i => Y i w)]
    simp [Y,hG]
  have eq (w) : C w = D w + L (G w) - L w := by
    simp only [D,L,LinearMap.smul_apply,LinearMap.sum_apply,shift]
    rw [add_sub_assoc,← smul_sub,← sum_sub_distrib,telescope (fun i => Y i w),
      cy,← smul_add, add_sub_cancel, inv_smul_smul₀ hn0]
    simp [Y,hG]
  refine ⟨D,L,?_,eq,?_,?_⟩
  · intro w
    simp only [D,LinearMap.smul_apply,LinearMap.sum_apply,shift,cy]
  · constructor
    · rintro ⟨v,w⟩ ⟨a,b⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h,rfl⟩ := h
      rw [add_right_cancel h]
    · rintro ⟨v,w⟩
      exact ⟨(v-L w,w),by simp⟩
  · intro v w
    dsimp
    rw [eq w]
    abel
