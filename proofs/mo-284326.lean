import OMAStatements.S_mo_284326
import Mathlib

/-!
A string invariant under the generators `π` and the reversal is invariant under every element of
the group `G` they generate, hence constant on `G`-orbits; conversely every function on the orbit
set pulls back to such a string. So the strings correspond to functions from the orbit set to the
alphabet, of which there are `N ^ c`.
-/

namespace OMA.P284326

variable {m N : ℕ}

/-- Invariance under the two generators implies invariance under the generated subgroup. -/
lemma inv_closure (π σ : Equiv.Perm (Fin m)) (s : Fin m → Fin N)
    (hσ : ∀ k, s (σ k) = s k) (hπ : ∀ k, s (π k) = s k) :
    ∀ g ∈ Subgroup.closure ({π, σ} : Set (Equiv.Perm (Fin m))), ∀ k, s (g k) = s k := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact hπ
    · rw [Set.mem_singleton_iff] at hx; subst hx; exact hσ
  | one => intro k; rfl
  | mul x y _ _ hx hy => intro k; rw [Equiv.Perm.mul_apply, hx, hy]
  | inv x _ hx =>
    intro k
    have := hx (x⁻¹ k)
    rw [show x (x⁻¹ k) = k by simp] at this
    exact this.symm

end OMA.P284326

open OMA.P284326 in
theorem OMA.solution : type_of% @OMA.S_mo_284326.main := by
  intro N n π
  set G := Subgroup.closure ({π, Fin.revPerm} : Set (Equiv.Perm (Fin (2 * n)))) with hG
  set Q := MulAction.orbitRel.Quotient G (Fin (2 * n))
  have hπG : π ∈ G := Subgroup.subset_closure (by simp)
  have hσG : (Fin.revPerm : Equiv.Perm (Fin (2 * n))) ∈ G := Subgroup.subset_closure (by simp)
  let e : {s : Fin (2 * n) → Fin N // (∀ k, s (Fin.rev k) = s k) ∧ ∀ k, s (π k) = s k} ≃
      (Q → Fin N) :=
    { toFun := fun s => Quotient.lift s.1 (by
        intro a b hab
        have hab' : a ∈ MulAction.orbit G b := hab
        rw [MulAction.mem_orbit_iff] at hab'
        obtain ⟨g, rfl⟩ := hab'
        exact inv_closure π Fin.revPerm s.1 (fun k => s.2.1 k) s.2.2 g.1 g.2 b)
      invFun := fun f => ⟨fun k => f (Quotient.mk _ k), by
        refine ⟨fun k => ?_, fun k => ?_⟩
        · apply congrArg f
          apply Quotient.sound
          show k.rev ∈ MulAction.orbit G k
          exact ⟨⟨Fin.revPerm, hσG⟩, rfl⟩
        · apply congrArg f
          apply Quotient.sound
          show π k ∈ MulAction.orbit G k
          exact ⟨⟨π, hπG⟩, rfl⟩⟩
      left_inv := fun s => by ext k; rfl
      right_inv := fun f => by
        funext q
        induction q using Quotient.inductionOn
        rfl }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_fin]
