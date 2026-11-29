import OMAStatements.S_mo_51182

/-!
Counterexample: `Q = ZMod 2 × ZMod 2`, `R` the diagonal, `I = ZMod 2 × 0`, `J = 0 × ZMod 2`
(the example from a comment on the MathOverflow thread).
-/

namespace OMA.P_mo_51182

abbrev Q := ZMod 2 × ZMod 2

end OMA.P_mo_51182

open OMA.P_mo_51182 in
theorem OMA.solution : type_of% @OMA.S_mo_51182.main := by
  intro h
  have hI : ∀ x : Q, x ∈ RingHom.ker (RingHom.snd (ZMod 2) (ZMod 2)) ↔ x.2 = 0 := fun x =>
    RingHom.mem_ker
  have hJ : ∀ x : Q, x ∈ RingHom.ker (RingHom.fst (ZMod 2) (ZMod 2)) ↔ x.1 = 0 := fun x =>
    RingHom.mem_ker
  have hR : ∀ x : Q, x ∈ RingHom.eqLocus (RingHom.fst (ZMod 2) (ZMod 2))
      (RingHom.snd (ZMod 2) (ZMod 2)) ↔ x.1 = x.2 := fun x => Iff.rfl
  have := h OMA.P_mo_51182.Q (RingHom.eqLocus (RingHom.fst (ZMod 2) (ZMod 2)) (RingHom.snd (ZMod 2) (ZMod 2)))
    (RingHom.ker (RingHom.snd (ZMod 2) (ZMod 2))) (RingHom.ker (RingHom.fst (ZMod 2) (ZMod 2)))
    (by
      intro q
      refine ⟨1, ?_, q, fun y => mul_comm q y, (one_mul q).symm⟩
      rw [hR]; rfl)
    (by intro x hx y; rw [hI] at hx ⊢; simp [hx])
    (by intro x hx y; rw [hJ] at hx ⊢; simp [hx])
    (by rw [hI]; decide)
    (by
      intro a b hab
      rw [hI, hI]
      have := hab 1
      rw [hI] at this
      simpa using this)
    (by
      refine ⟨(1, 0), fun y => mul_comm _ y, ?_⟩
      intro x
      rw [hI]
      constructor
      · intro hx
        exact ⟨x, by ext <;> simp [hx]⟩
      · rintro ⟨q, rfl⟩
        simp)
    (by
      intro q
      refine ⟨(q.1, 0), ?_, (0, q.2), ?_, by ext <;> simp⟩
      · rw [hI]
      · rw [hJ])
    (by
      intro x h1 h2
      rw [hI] at h1; rw [hJ] at h2
      ext <;> simp [h1, h2])
    1 (by rw [hR]; rfl)
  obtain ⟨a, haR, haI, b, hbR, hbJ, hab⟩ := this
  rw [hR] at haR hbR
  rw [hI] at haI
  rw [hJ] at hbJ
  have h1 : (1 : OMA.P_mo_51182.Q).1 = a.1 + b.1 := by rw [hab]; rfl
  rw [haR, haI, hbJ] at h1
  exact absurd h1 (by decide)
