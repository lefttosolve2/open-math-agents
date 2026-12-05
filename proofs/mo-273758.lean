import OMAStatements.S_mo_273758
import Mathlib

/-!
# Proof of uniqueness of cyclic and separating vector (`mo-273758`)

If `ξ` is the unique cyclic and separating vector for a unital
`*`-representation `π : A →⋆ₐ[ℂ] (H →L[ℂ] H)`, then `(2 : ℂ) • ξ` is also
cyclic and separating, forcing `2 • ξ = ξ` and hence `ξ = 0`. Separability at `0`
yields `Subsingleton A`, and density of `{0}` yields `Subsingleton H`.
The converse holds immediately at `0`.
-/

namespace OMA.P_mo_273758

open OMA.S_mo_273758

private lemma solve_main :
    ∀ (A H : Type) [CStarAlgebra A] [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)),
      (∃! ξ : H, CyclicSeparating π.toAlgHom ξ) ↔ Subsingleton A ∧ Subsingleton H := by
  intro A H _ _ _ _ π
  constructor
  · rintro ⟨ξ, hξ, huniq⟩
    have h2 : CyclicSeparating π.toAlgHom ((2 : ℂ) • ξ) := by
      refine ⟨?_, ?_⟩
      · have hrange :
            (Set.range fun a : A => π.toAlgHom a ((2 : ℂ) • ξ)) =
              Set.range fun a : A => π.toAlgHom a ξ := by
          ext y
          constructor
          · rintro ⟨a, rfl⟩
            refine ⟨(2 : ℂ) • a, ?_⟩
            simp [map_smul]
          · rintro ⟨a, rfl⟩
            refine ⟨(2⁻¹ : ℂ) • a, ?_⟩
            simp [map_smul, smul_smul]
        rw [hrange]
        exact hξ.1
      · intro a ha
        rw [map_smul] at ha
        rcases smul_eq_zero.mp ha with hzero | hpa
        · norm_num at hzero
        · exact hξ.2 a hpa
    have h2eq : (2 : ℂ) • ξ = ξ := huniq ((2 : ℂ) • ξ) h2
    have hξ0 : ξ = 0 := by
      have hadd : (2 : ℂ) • ξ = ξ + ξ := by
        rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
      rw [hadd] at h2eq
      calc
        ξ = (ξ + ξ) - ξ := (add_sub_cancel_right ξ ξ).symm
        _ = ξ - ξ := by rw [h2eq]
        _ = 0 := sub_self ξ
    subst hξ0
    have hA : Subsingleton A := by
      refine ⟨fun a b => ?_⟩
      have ha : a = 0 := hξ.2 a (by simp)
      have hb : b = 0 := hξ.2 b (by simp)
      exact ha.trans hb.symm
    have hH : Subsingleton H := by
      have hsub : (Set.range fun a : A => π.toAlgHom a 0) ⊆ ({0} : Set H) := by
        rintro y ⟨a, rfl⟩
        simp
      have huniv : (Set.univ : Set H) ⊆ ({0} : Set H) := by
        have hcl : closure (Set.range fun a : A => π.toAlgHom a 0) = Set.univ := hξ.1.closure_eq
        rw [← hcl]
        exact (closure_mono hsub).trans isClosed_singleton.closure_eq.subset
      refine ⟨fun x y => ?_⟩
      have hx : x = 0 := Set.mem_singleton_iff.mp (huniv (Set.mem_univ x))
      have hy : y = 0 := Set.mem_singleton_iff.mp (huniv (Set.mem_univ y))
      exact hx.trans hy.symm
    exact ⟨hA, hH⟩
  · rintro ⟨hA, hH⟩
    refine ⟨0, ⟨?_, ?_⟩, fun y _ => Subsingleton.elim y 0⟩
    · have hrange : (Set.range fun a : A => π.toAlgHom a 0) = Set.univ := by
        ext y
        simp only [Set.mem_range, Set.mem_univ, iff_true]
        refine ⟨0, ?_⟩
        exact Subsingleton.elim _ _
      rw [hrange]
      exact dense_univ
    · intro a _
      exact Subsingleton.elim a 0

end OMA.P_mo_273758

theorem OMA.solution : type_of% @OMA.S_mo_273758.main :=
  OMA.P_mo_273758.solve_main
