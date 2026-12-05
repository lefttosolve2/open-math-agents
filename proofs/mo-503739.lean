import OMAStatements.S_mo_503739
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_503739.main := by
  intro L M _ _ _ _ _ _ G _ pb K
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective (K.incl : K →ₗ[ℝ] L)
    (by rw [LinearMap.ker_eq_bot]; exact Subtype.coe_injective)
  refine ⟨fun n =>
    { toFun := fun f => f.compLinearMap (K.incl : K →ₗ[ℝ] L)
      map_add' := fun f g => AlternatingMap.ext fun _ => by simp
      map_smul' := fun c f => AlternatingMap.ext fun _ => by simp }, ?_, ?_, ?_⟩
  · intro n g
    refine ⟨g.compLinearMap p, ?_⟩
    refine AlternatingMap.ext fun x => ?_
    show g (fun i => p ((K.incl : K →ₗ[ℝ] L) (x i))) = g x
    congr 1
    funext i
    exact LinearMap.congr_fun hp (x i)
  · intro n f x
    rfl
  · intro n f x
    have key : ∀ (m : ℕ) (h : OMA.S_mo_503739.Cochain L M m) (y : Fin (m + 1) → K),
        OMA.S_mo_503739.actionSum (h.compLinearMap (K.incl : K →ₗ[ℝ] L)) y
          = OMA.S_mo_503739.actionSum h (fun i => (y i : L)) := fun m h y => rfl
    cases n with
    | zero => exact key 0 f x
    | succ n =>
      show OMA.S_mo_503739.actionSum (f.compLinearMap (K.incl : K →ₗ[ℝ] L)) x
          + OMA.S_mo_503739.bracketSum (f.compLinearMap (K.incl : K →ₗ[ℝ] L)) x
        = OMA.S_mo_503739.actionSum f _ + OMA.S_mo_503739.bracketSum f _
      rw [key]
      congr 1
      unfold OMA.S_mo_503739.bracketSum
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hij
      · congr 1
        show f (fun m => ((Fin.cons ⁅x i, x (i.succAbove j)⁆
          (fun k => x (i.succAbove (j.succAbove k))) : Fin (n + 1) → K) m : L)) = _
        congr 1
        funext m
        refine Fin.cases ?_ (fun k => ?_) m
        · simp
        · simp
      · rfl
