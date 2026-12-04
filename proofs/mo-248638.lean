import OMAStatements.S_mo_248638

namespace OMA.P_mo_248638

open OMA.S_mo_248638

theorem solution : ∀ {M N T U : Type*} (f : M → N) (p : T → M) (q : U → N)
    (d : T → U) (comm : ∀ t, q (d t) = f (p t)),
    (∀ m u, q u = f m → ∃! t, p t = m ∧ d t = u) ↔
    (∀ m, Function.Bijective (fiberMap f p q d comm m)) := by
  intro M N T U f p q d comm
  constructor
  · intro h m
    constructor
    · rintro ⟨t1, ht1⟩ ⟨t2, ht2⟩ heq
      simp only [fiberMap, Subtype.mk.injEq] at heq
      obtain ⟨t, -, huniq⟩ := h m (d t1) (by rw [comm, ht1])
      apply Subtype.ext
      exact (huniq t1 ⟨ht1, rfl⟩).trans (huniq t2 ⟨ht2, heq.symm⟩).symm
    · rintro ⟨u, hu⟩
      obtain ⟨t, ⟨ht1, ht2⟩, -⟩ := h m u hu
      exact ⟨⟨t, ht1⟩, Subtype.ext ht2⟩
  · intro h m u hu
    obtain ⟨⟨t, ht⟩, hdt⟩ := (h m).2 ⟨u, hu⟩
    simp only [fiberMap, Subtype.mk.injEq] at hdt
    refine ⟨t, ⟨ht, hdt⟩, fun t' ⟨ht', hdt'⟩ => ?_⟩
    have := (h m).1 (a₁ := ⟨t', ht'⟩) (a₂ := ⟨t, ht⟩) (Subtype.ext (hdt'.trans hdt.symm))
    exact congr_arg Subtype.val this

end OMA.P_mo_248638

theorem OMA.solution : type_of% @OMA.S_mo_248638.main := OMA.P_mo_248638.solution
