import OMAStatements.S_mo_292173
import Mathlib

open OMA.S_mo_292173

private lemma aux {F X : Type*} [Field F] [DecidableEq X] {V : X → Type*}
    [∀ x, AddCommGroup (V x)] [∀ x, Module F (V x)] (x y : X) (h : y = x)
    (f : V y →ₗ[F] V x) (v : V x) :
    f ((Pi.single x v : ∀ x, V x) y) =
      (f.comp (cast (congrArg (fun y => V x →ₗ[F] V y) h.symm)
        (LinearMap.id : V x →ₗ[F] V x))) v := by
  subst h
  simp

theorem OMA.solution : type_of% @OMA.S_mo_292173.main := by
  intro F G X _ _ _ _ _ V _ _ _ g stalk T hT
  have hid : (LinearMap.id : (∀ x, V x) →ₗ[F] (∀ x, V x)) =
      ∑ x, (LinearMap.single F V x) ∘ₗ (LinearMap.proj x) := by
    ext s y
    simp [Finset.sum_apply]
  have hT' : T = ∑ x, (T ∘ₗ LinearMap.single F V x) ∘ₗ (LinearMap.proj x) := by
    refine LinearMap.ext fun s => ?_
    have h := congrArg (fun f : (∀ x, V x) →ₗ[F] (∀ x, V x) => T (f s)) hid
    simpa [LinearMap.sum_apply, map_sum] using h
  conv_lhs => rw [hT', map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [LinearMap.trace_comp_comm']
  split_ifs with hx
  · congr 1
    ext v
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply, hT]
    exact aux x _ hx (stalk x) v
  · have : (LinearMap.proj x) ∘ₗ (T ∘ₗ LinearMap.single F V x) = 0 := by
      ext v
      simp [hT, Pi.single_eq_of_ne hx]
    rw [this, map_zero]
