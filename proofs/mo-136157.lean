import OMAStatements.S_mo_136157
import Mathlib

open OMA.S_mo_136157

theorem OMA.solution : type_of% @OMA.S_mo_136157.main := by
  intro H _ _ T
  constructor
  · intro hP v hv
    set S := orbitSpan T v with hS
    have hle : S ≤ S.comap (T : H →ₗ[ℂ] H) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨n, rfl⟩
      show T ((T : H → H)^[n] v) ∈ S
      have e : T ((T : H → H)^[n] v) = (T : H → H)^[n + 1] v := by
        rw [Function.iterate_succ_apply']
      rw [e]
      exact Submodule.subset_span ⟨n + 1, rfl⟩
    have hinv : ∀ x ∈ S, T x ∈ S := fun x hx => by simpa using hle hx
    have hcl := hP S.topologicalClosure (Submodule.isClosed_topologicalClosure S) (by
      intro x hx
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hx ⊢
      exact map_mem_closure T.continuous hx (fun y hy => hinv y hy))
    rcases hcl with h | h
    · exfalso
      apply hv
      have hv' : v ∈ S.topologicalClosure :=
        S.le_topologicalClosure (Submodule.subset_span ⟨0, rfl⟩)
      rw [h] at hv'
      simpa using hv'
    · exact h
  · intro hcyc P hPc hPinv
    by_cases hP : P = ⊥
    · exact Or.inl hP
    · right
      obtain ⟨v, hvP, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
      have hspan : orbitSpan T v ≤ P := by
        apply Submodule.span_le.mpr
        rintro _ ⟨n, rfl⟩
        show (T : H → H)^[n] v ∈ P
        induction n with
        | zero => exact hvP
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          exact hPinv _ ih
      have hc : (orbitSpan T v).topologicalClosure ≤ P :=
        Submodule.topologicalClosure_minimal _ hspan hPc
      rw [hcyc v hv] at hc
      exact top_le_iff.mp hc
