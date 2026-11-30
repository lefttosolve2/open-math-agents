import OMAStatements.S_mo_216030
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_216030.main := by
  intro α N _
  classical
  have key : ∀ f : ((ZMod α)ˣ) × ((ZMod α)ˣ) → ((ZMod α)ˣ),
      (∀ a, Function.Bijective (fun b => f (a, b))) →
      Fintype.card {ab : ((ZMod α)ˣ) × ((ZMod α)ˣ) // f ab ∈ OMA.S_mo_216030.smallResidueUnits α N} =
        Fintype.card ((ZMod α)ˣ) * (OMA.S_mo_216030.smallResidueUnits α N).card := by
    intro f hf
    rw [Fintype.card_subtype, Finset.card_filter]
    rw [Fintype.sum_prod_type]
    have : ∀ a : (ZMod α)ˣ, (∑ b : (ZMod α)ˣ, if f (a, b) ∈ OMA.S_mo_216030.smallResidueUnits α N then 1 else 0)
        = (OMA.S_mo_216030.smallResidueUnits α N).card := by
      intro a
      rw [← Finset.card_filter]
      have := Finset.card_bij (s := Finset.univ.filter (fun b => f (a, b) ∈ OMA.S_mo_216030.smallResidueUnits α N))
        (t := OMA.S_mo_216030.smallResidueUnits α N) (fun b _ => f (a, b))
        (by intro b hb; simpa using hb)
        (by intro b _ b' _ h; exact (hf a).1 h)
        (by intro y hy; obtain ⟨b, hb⟩ := (hf a).2 y; exact ⟨b, by simpa [hb] using hy, hb⟩)
      exact this
    simp only [this, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  constructor
  · apply key (fun ab => (ab.1 * ab.2)⁻¹)
    intro a
    constructor
    · intro b b' h; simpa using h
    · intro y; exact ⟨a⁻¹ * y⁻¹, by simp⟩
  · apply key (fun ab => ab.1⁻¹ * ab.2)
    intro a
    constructor
    · intro b b' h; simpa using h
    · intro y; exact ⟨a * y, by simp⟩
