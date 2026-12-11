import OMAStatements.S_mo_37081
import Mathlib

/-!
The first two claims hold definitionally. For gluing, pick for every point of `U` an index of a
cover member containing it and take the value of that record there; compatibility makes this
independent of the choice. A restriction to `T ⊆ U` satisfies `rule` either because `rule T`
never fails, or because `T` lies in some `V i`, where the glued function agrees with `r i`.
Uniqueness follows pointwise from the same choice of indices.
-/

theorem OMA.solution : type_of% @OMA.S_mo_37081.main := by
  intro P O rule
  refine ⟨fun _ _ => rfl, fun _ _ _ => rfl, ?_⟩
  intro I U V h hcov hloc r hcompat
  choose idx hidx using fun p : U => hcov p.1 p.2
  have hkey : ∀ (i j : I) (p : P) (hi : p ∈ V i) (hj : p ∈ V j),
      (r i).val ⟨p, hi⟩ = (r j).val ⟨p, hj⟩ := fun i j p hi hj =>
    congrFun (congrArg Subtype.val (hcompat i j)) ⟨p, ⟨hi, hj⟩⟩
  let sval : (p : U) → O p := fun p => (r (idx p)).val ⟨p.1, hidx p⟩
  have hs : ∀ (i : I) (p : P) (hp : p ∈ V i), sval ⟨p, h i hp⟩ = (r i).val ⟨p, hp⟩ :=
    fun i p hp => hkey (idx ⟨p, h i hp⟩) i p (hidx ⟨p, h i hp⟩) hp
  have hrec : ∀ (T : Set P) (hT : T ⊆ U), rule T (fun p => sval ⟨p, hT p.property⟩) := by
    intro T hT
    by_cases hex : ∃ r', ¬ rule T r'
    · obtain ⟨i, hTi⟩ := hloc T hT hex
      have e : (fun p : T => sval ⟨p, hT p.property⟩) =
          fun p : T => (r i).val ⟨p, hTi p.property⟩ :=
        funext fun p => hs i p (hTi p.property)
      rw [e]
      exact (r i).property T hTi
    · by_contra hc
      exact hex ⟨_, hc⟩
  refine ⟨⟨sval, hrec⟩, fun i => Subtype.ext (funext fun p => hs i p.1 p.2), fun s' hs' => ?_⟩
  apply Subtype.ext
  funext p
  exact congrFun (congrArg Subtype.val (hs' (idx p))) ⟨p.1, hidx p⟩
