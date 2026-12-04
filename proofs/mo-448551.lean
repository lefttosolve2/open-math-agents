import OMAStatements.S_mo_448551
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_448551.main := by
  open Set in
  letI : Countable ((ℚ ⊕ₗ Unit) ⊕ₗ ℚ) :=
    show Countable ((ℚ ⊕ Unit) ⊕ ℚ) from inferInstance
  refine ⟨Order.iso_of_countable_dense _ _,?_⟩
  letI : NoMaxOrder (Iio (0 : ℚ)) := ⟨fun x => by
    obtain ⟨y,hxy,hy⟩ := exists_between (mem_Iio.mp x.property)
    exact ⟨⟨y,hy⟩,hxy⟩⟩
  obtain ⟨e⟩ : Nonempty (ℚ ≃o Iio (0 : ℚ)) := Order.iso_of_countable_dense _ _
  let f : WithTop (WithBot ℚ) → WithBot ℚ :=
    WithTop.recTopCoe (↑(0 : ℚ)) (WithBot.recBotCoe ⊥ (fun x => ↑(e x).val))
  have hP (x : ℚ) : (e x).val < 0 := (e x).property
  have hF : StrictMono f := by
    intro x y h
    cases x using WithTop.recTopCoe
    · exact (not_lt_of_ge le_top h).elim
    cases y using WithTop.recTopCoe
    · rename_i x
      cases x using WithBot.recBotCoe
      · exact WithBot.bot_lt_coe 0
      · exact WithBot.coe_lt_coe.mpr (hP _)
    · rename_i x y
      have hxy : x < y := WithTop.coe_lt_coe.mp h
      cases x using WithBot.recBotCoe
      · cases y using WithBot.recBotCoe
        · exact (lt_irrefl _ hxy).elim
        · exact WithBot.bot_lt_coe _
      · cases y using WithBot.recBotCoe
        · exact (not_lt_of_ge bot_le hxy).elim
        · exact WithBot.coe_lt_coe.mpr (e.strictMono (WithBot.coe_lt_coe.mp hxy))
  let F := OrderEmbedding.ofStrictMono f hF
  refine ⟨F,?_⟩
  have hRange : range F = Iic (↑(0 : ℚ) : WithBot ℚ) := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      change f y ≤ ↑(0 : ℚ)
      exact hF.monotone (show y ≤ ⊤ from le_top)
    · intro hx
      cases x using WithBot.recBotCoe
      · exact ⟨↑(⊥ : WithBot ℚ),rfl⟩
      · rename_i x
        have hx' : x ≤ 0 := WithBot.coe_le_coe.mp hx
        rcases lt_or_eq_of_le hx' with h|rfl
        · obtain ⟨y,hy⟩ := e.surjective ⟨x,h⟩
          refine ⟨↑(↑y : WithBot ℚ),?_⟩
          change (↑(e y).val : WithBot ℚ) = ↑x
          rw [hy]
        · exact ⟨⊤,rfl⟩
  rw [hRange]
  exact isLowerSet_Iic _
