import OMAStatements.S_mo_273758
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_273758.main := by
  intro A H _ _ _ _ π
  constructor
  · rintro ⟨ξ, ⟨hdense, hsep⟩, huniq⟩
    have h2 : OMA.S_mo_273758.CyclicSeparating π.toAlgHom ((2 : ℂ) • ξ) := by
      constructor
      · have hrange : (Set.range fun a : A => π.toAlgHom a ((2 : ℂ) • ξ)) =
            Set.range fun a : A => π.toAlgHom a ξ := by
          ext x
          simp only [Set.mem_range]
          constructor
          · rintro ⟨a, rfl⟩
            refine ⟨(2 : ℂ) • a, ?_⟩
            simp only [map_smul, smul_apply]
          · rintro ⟨a, rfl⟩
            refine ⟨(2 : ℂ)⁻¹ • a, ?_⟩
            simp only [map_smul, smul_apply, smul_smul]
            have h2inv : (2 : ℂ) * (2 : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (by norm_num)
            rw [h2inv, one_smul]
        rw [hrange]
        exact hdense
      · intro a ha
        rw [ContinuousLinearMap.map_smul] at ha
        have hzero : π.toAlgHom a ξ = 0 := (smul_eq_zero.mp ha).resolve_left (by norm_num)
        exact hsep a hzero
    have hξ2 : (2 : ℂ) • ξ = ξ := huniq ((2 : ℂ) • ξ) h2
    have hξ0 : ξ = 0 := by
      have hsub : ((2 : ℂ) - 1) • ξ = 0 := by
        rw [sub_smul, one_smul, hξ2, sub_self]
      exact (smul_eq_zero.mp hsub).resolve_left (by norm_num)
    subst hξ0
    constructor
    · refine ⟨fun a b => ?_⟩
      have ha : a = 0 := hsep a (by simp)
      have hb : b = 0 := hsep b (by simp)
      rw [ha, hb]
    · refine ⟨fun x y => ?_⟩
      have hsub : (Set.range fun a : A => π.toAlgHom a (0 : H)) ⊆ ({0} : Set H) := by
        rintro _ ⟨a, rfl⟩
        simp
      have huniv : ({0} : Set H) = Set.univ := by
        rw [← isClosed_singleton.closure_eq]
        exact Set.eq_univ_of_subset (closure_mono hsub) hdense.closure_eq
      have hx : x = 0 := Set.mem_singleton_iff.mp (huniv ▸ Set.mem_univ x)
      have hy : y = 0 := Set.mem_singleton_iff.mp (huniv ▸ Set.mem_univ y)
      rw [hx, hy]
  · rintro ⟨hA, hH⟩
    refine ⟨0, ⟨?_, fun a _ => Subsingleton.elim a 0⟩, fun y _ => Subsingleton.elim y 0⟩
    have huniv : (Set.range fun a : A => π.toAlgHom a (0 : H)) = Set.univ := by
      ext x
      simp only [Set.mem_range, Set.mem_univ, iff_true]
      exact ⟨0, Subsingleton.elim _ _⟩
    rw [huniv]
    exact dense_univ
