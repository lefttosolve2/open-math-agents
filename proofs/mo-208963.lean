import OMAStatements.S_mo_208963
import Mathlib

-- Problem mo-208963: yes. Take R = S × ℚ. The kernel of the first projection is generated
-- by (p, p), since (0, b) = (p, p) * (0, b / p), so R/(p) ≅ S, and ℤ → R is injective
-- because its second component ℤ → ℚ is.

namespace OMA.P_mo_208963

theorem main_proof :
    ∀ (p : ℕ), p.Prime → ∀ (S : Type) [CommRing S], (p : S) = 0 →
      ∃ (R : Type) (_ : CommRing R), Function.Injective (Int.castRingHom R) ∧
        Nonempty ((R ⧸ Ideal.span {(p : R)}) ≃+* S) := by
  intro p hp S _ hpS
  refine ⟨S × ℚ, inferInstance, ?_, ?_⟩
  · intro a b h
    have h2 := congrArg Prod.snd h
    simpa using h2
  · have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hker : RingHom.ker (RingHom.fst S ℚ) = Ideal.span {((p : S × ℚ))} := by
      ext ⟨a, b⟩
      simp only [RingHom.mem_ker, RingHom.coe_fst]
      constructor
      · intro ha
        rw [Ideal.mem_span_singleton']
        refine ⟨(0, b / p), ?_⟩
        ext
        · simp [ha]
        · simp [hp0]
      · intro h
        rw [Ideal.mem_span_singleton'] at h
        obtain ⟨⟨x, y⟩, hxy⟩ := h
        have := congrArg Prod.fst hxy
        simp [hpS] at this
        exact this.symm
    exact ⟨(Ideal.quotEquivOfEq hker.symm).trans
      (RingHom.quotientKerEquivOfSurjective (f := RingHom.fst S ℚ)
        (fun s => ⟨(s, 0), rfl⟩))⟩

end OMA.P_mo_208963

theorem OMA.solution : type_of% @OMA.S_mo_208963.main := OMA.P_mo_208963.main_proof
