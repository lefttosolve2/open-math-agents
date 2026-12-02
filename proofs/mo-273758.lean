import OMAStatements.S_mo_273758
import Mathlib

open OMA.S_mo_273758

theorem OMA.solution : type_of% @OMA.S_mo_273758.main := by
  intro A H _ _ _ _ π
  constructor
  · rintro ⟨ξ, hξ, huniq⟩
    have h2 : CyclicSeparating π.toAlgHom ((2 : ℂ) • ξ) := by
      unfold OMA.S_mo_273758.CyclicSeparating at hξ ⊢
      obtain ⟨hd, hsep⟩ := hξ
      constructor
      · have hr : (Set.range fun a : A => π.toAlgHom a ((2 : ℂ) • ξ))
            = Set.range fun a : A => π.toAlgHom a ξ := by
          ext y
          constructor
          · rintro ⟨a, rfl⟩
            exact ⟨(2 : ℂ) • a, by simp [map_smul]⟩
          · rintro ⟨a, rfl⟩
            exact ⟨(2 : ℂ)⁻¹ • a, by simp [map_smul, smul_smul]⟩
        rw [hr]
        exact hd
      · intro a ha
        apply hsep
        have h3 : π.toAlgHom a ((2 : ℂ) • ξ) = (2 : ℂ) • π.toAlgHom a ξ := map_smul _ _ _
        rw [h3] at ha
        exact (smul_eq_zero.1 ha).resolve_left two_ne_zero
    have h0 : ξ = 0 := by
      have h3 := huniq _ h2
      have h4 : (2 : ℂ) • ξ - ξ = ξ := by
        rw [two_smul]
        abel
      rw [← h4, h3, sub_self]
    subst h0
    unfold OMA.S_mo_273758.CyclicSeparating at hξ
    obtain ⟨hd, hsep⟩ := hξ
    constructor
    · exact ⟨fun a b => by rw [hsep a (map_zero _), hsep b (map_zero _)]⟩
    · have hr : (Set.range fun a : A => π.toAlgHom a (0 : H)) ⊆ {0} := by
        rintro _ ⟨a, rfl⟩
        simp
      have hcl : ∀ x : H, x = 0 := fun x =>
        closure_minimal hr isClosed_singleton (hd x)
      exact ⟨fun x y => by rw [hcl x, hcl y]⟩
  · rintro ⟨hA, hH⟩
    refine ⟨0, ?_, fun y _ => Subsingleton.elim _ _⟩
    unfold OMA.S_mo_273758.CyclicSeparating
    refine ⟨fun x => ?_, fun a _ => Subsingleton.elim _ _⟩
    rw [Subsingleton.elim x (π.toAlgHom 0 0)]
    exact subset_closure ⟨0, rfl⟩
