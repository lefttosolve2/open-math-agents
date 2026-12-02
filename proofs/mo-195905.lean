import OMAStatements.S_mo_195905
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.Tactic

namespace D8Lift
open OMA.S_mo_195905

lemma bad : ∃ p : Fin 5 → ℝ × ℝ, Function.Injective p ∧
    ∀ z w : Fin 5 → ℝ, affineSpan ℝ (Set.range fun i => lift (p i) (z i) (w i)) ≠ ⊤ := by
  let p : Fin 5 → ℝ × ℝ := fun i => ((i.val : ℝ),0)
  refine ⟨p,?_,?_⟩
  · intro i j h
    apply Fin.ext
    have h' : (i.val : ℝ)=(j.val : ℝ) := congrArg Prod.fst h
    exact_mod_cast h'
  · intro z w hs
    let L : (Fin 4 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (1 : Fin 4)
    let H : AffineSubspace ℝ (Fin 4 → ℝ) := L.ker.toAffineSubspace
    have hle : affineSpan ℝ (Set.range fun i => lift (p i) (z i) (w i)) ≤ H := by
      apply affineSpan_le.mpr
      rintro x ⟨i,rfl⟩
      change lift (p i) (z i) (w i) 1=0
      rfl
    have hm : (fun _ : Fin 4 => (1 : ℝ)) ∈ H := hle (by rw [hs]; trivial)
    change (1 : ℝ)=0 at hm
    norm_num at hm
end D8Lift

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_195905.main) := by
  intro h
  obtain ⟨p,hp,hbad⟩ := D8Lift.bad
  obtain ⟨z,w,hs,_⟩ := h 5 p (by decide) hp
  exact hbad z w hs
