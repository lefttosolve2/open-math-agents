import OMAStatements.S_mo_448551
import Mathlib

-- (a) Cantor's back-and-forth theorem (`Order.iso_of_countable_dense`).
-- (b) Using `e : ℚ ≃o η + 1 + η`, send `⊥ ↦ ⊥`, `q ↦ e⁻¹ (inl (inl q))`, `⊤ ↦ e⁻¹ (inl (inr ()))`;
-- the range is everything below `e⁻¹ (inl (inr ()))`.

namespace OMA.P448551

abbrev L : Type := (ℚ ⊕ₗ Unit) ⊕ₗ ℚ

instance : Countable L := inferInstanceAs (Countable ((ℚ ⊕ Unit) ⊕ ℚ))

theorem iso : Nonempty (L ≃o ℚ) := Order.iso_of_countable_dense L ℚ

/-- The points of `L` up to the middle point, as `WithBot`-values. -/
def k : WithTop (WithBot ℚ) → WithBot L
  | none => some (toLex (Sum.inl (toLex (Sum.inr ()))))
  | some none => none
  | some (some q) => some (toLex (Sum.inl (toLex (Sum.inl q))))

theorem k_strictMono : StrictMono k := by
  intro a b h
  match a, b, h with
  | none, b, h => exact absurd h (not_lt_of_ge le_top)
  | some none, none, _ => exact WithBot.bot_lt_coe _
  | some none, some none, h => exact absurd h (lt_irrefl _)
  | some none, some (some q), _ => exact WithBot.bot_lt_coe _
  | some (some q), none, _ =>
    exact WithBot.coe_lt_coe.2 (Sum.Lex.inl_lt_inl_iff.2 (Sum.Lex.inl_lt_inr _ _))
  | some (some q), some none, h =>
    exact absurd h (not_lt_of_ge (WithTop.coe_le_coe.2 bot_le))
  | some (some q), some (some r), h =>
    have h' : q < r := WithBot.coe_lt_coe.1 (WithTop.coe_lt_coe.1 h)
    exact WithBot.coe_lt_coe.2 (Sum.Lex.inl_lt_inl_iff.2 (Sum.Lex.inl_lt_inl_iff.2 h'))

theorem k_lower (y : WithBot L) (a : WithTop (WithBot ℚ)) (h : y ≤ k a) : ∃ b, k b = y := by
  match y with
  | none => exact ⟨some none, rfl⟩
  | some z =>
    have hz : z ≤ toLex (Sum.inl (toLex (Sum.inr ()))) := by
      match a with
      | none => exact WithBot.coe_le_coe.1 h
      | some none => exact absurd h (not_le_of_gt (WithBot.bot_lt_coe _))
      | some (some q) =>
        exact (WithBot.coe_le_coe.1 h).trans
          (Sum.Lex.inl_le_inl_iff.2 (Sum.Lex.inl_le_inr _ _))
    obtain ⟨z', rfl⟩ := toLex.surjective z
    rcases z' with w | r
    · obtain ⟨w', rfl⟩ := toLex.surjective w
      rcases w' with q | u
      · exact ⟨some (some q), rfl⟩
      · exact ⟨none, rfl⟩
    · exact absurd hz Sum.Lex.not_inr_le_inl

end OMA.P448551

open OMA.P448551 in
theorem OMA.solution : type_of% @OMA.S_mo_448551.main := by
  obtain ⟨e⟩ := iso
  refine ⟨⟨e⟩, ?_⟩
  let φ : WithBot L ≃o WithBot ℚ := e.withBotCongr
  refine ⟨(OrderEmbedding.ofStrictMono k k_strictMono).trans φ.toOrderEmbedding, ?_⟩
  rintro _ y hy ⟨a, rfl⟩
  obtain ⟨b, hb⟩ := k_lower (φ.symm y) a (by
    rw [← φ.symm_apply_apply (k a)]
    exact φ.symm.monotone hy)
  refine ⟨b, ?_⟩
  show φ (k b) = y
  rw [hb]
  exact φ.apply_symm_apply y
