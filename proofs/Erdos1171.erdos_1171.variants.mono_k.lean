import FormalConjectures.ErdosProblems.«1171»

/-! Transport homogeneous sets along the order isomorphism in the existing proof.
The cast of the palette is injective and a color outside the palette forces its class to be
a subsingleton. -/

open Ordinal Cardinal

abbrev W := (ω_ 1 ^ 2).ToType

theorem OMA.solution : type_of% @Erdos1171.erdos_1171.variants.mono_k := by
  intro j k hjk h c
  let ⟨r⟩ := (@lift_type_eq.{u_1, u_2, 0} W W LT.lt LT.lt _ _).1 (by simp [sq])
  obtain ⟨A, m, t⟩ | ⟨i, A, m, t⟩ := h (Fin.castLE (by omega) <| c <| ·.map r)
  on_goal 2 =>
    by_cases q : i < j
    refine .inr ⟨⟨i, q⟩, r '' A, ?_, ?_⟩
  refine .inl ⟨r '' A, ?_, ?_⟩
  any_goals
    rintro _ ⟨x, a, rfl⟩ _ ⟨y, b, rfl⟩ n
    exact Fin.castLE_inj.1 (m x a y b (by grind))
  · rw [← Ordinal.lift_inj.{u_1}, ← lift_type_eq (r := LT.lt) |>.2 ⟨⟨r.1.image A, r.2⟩⟩]
    simp [t]
  · simpa [t] using mk_image_eq_lift r A r.injective
  · let := t ▸ mk_le_one_iff_set_subsingleton.2 (by
      intro
      grind)
    simp at this
