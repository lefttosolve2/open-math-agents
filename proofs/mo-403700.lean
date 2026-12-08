import OMAStatements.S_mo_403700
import Mathlib

open OMA.S_mo_403700

namespace OMA.H_mo_403700

theorem t_lt (i : I) : i.r⁻¹ < i.l⁻¹ := by
  rcases i.sep with h | h
  · exact (inv_lt_inv₀ (h.trans i.lt) h).2 i.lt
  · exact (inv_lt_inv_of_neg h (i.lt.trans h)).2 i.lt

theorem t_sep (i : I) : 0 < i.r⁻¹ ∨ i.l⁻¹ < 0 := by
  rcases i.sep with h | h
  · exact Or.inl (inv_pos.2 (h.trans i.lt))
  · exact Or.inr (inv_lt_zero.2 (i.lt.trans h))

def t (i : I) : I := ⟨i.r⁻¹, i.l⁻¹, t_lt i, t_sep i⟩

theorem t_t (i : I) : t (t i) = i := by
  cases i
  simp [t]

theorem t_inv : Function.Involutive t := t_t

/-- the sign classification of an interval -/
theorem pos_or_neg (i : I) : (0 < i.l ∧ 0 < i.r) ∨ (i.l < 0 ∧ i.r < 0) := by
  rcases i.sep with h | h
  · exact Or.inl ⟨h, h.trans i.lt⟩
  · exact Or.inr ⟨i.lt.trans h, h⟩

theorem inside_t {a b : I} (h : Inside a b) : Inside (t a) (t b) := by
  obtain ⟨h1, h2⟩ := h
  have ha := a.lt
  show b.r⁻¹ ≤ a.r⁻¹ ∧ a.l⁻¹ ≤ b.l⁻¹
  rcases pos_or_neg b with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
  · have hal : 0 < a.l := lt_of_lt_of_le hb1 h1
    have har : 0 < a.r := hal.trans ha
    exact ⟨(inv_le_inv₀ hb2 har).2 h2, (inv_le_inv₀ hal hb1).2 h1⟩
  · have har : a.r < 0 := lt_of_le_of_lt h2 hb2
    have hal : a.l < 0 := ha.trans har
    exact ⟨(inv_le_inv_of_neg hb2 har).2 h2, (inv_le_inv_of_neg hal hb1).2 h1⟩

theorem wayin_t {a b : I} (h : WayIn a b) : WayIn (t a) (t b) := by
  obtain ⟨h1, h2⟩ := h
  have ha := a.lt
  show b.r⁻¹ < a.r⁻¹ ∧ a.l⁻¹ < b.l⁻¹
  rcases pos_or_neg b with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
  · have hal : 0 < a.l := hb1.trans h1
    have har : 0 < a.r := hal.trans ha
    exact ⟨(inv_lt_inv₀ hb2 har).2 h2, (inv_lt_inv₀ hal hb1).2 h1⟩
  · have har : a.r < 0 := h2.trans hb2
    have hal : a.l < 0 := ha.trans har
    exact ⟨(inv_lt_inv_of_neg hb2 har).2 h2, (inv_lt_inv_of_neg hal hb1).2 h1⟩

theorem glue_t {i j k : I} (h1 : i.l = k.l) (h2 : j.r = k.r) (h3 : j.l < i.r) :
    (t j).l = (t k).l ∧ (t i).r = (t k).r ∧ (t i).l < (t j).r := by
  refine ⟨by simp [t, h2], by simp [t, h1], ?_⟩
  show i.r⁻¹ < j.l⁻¹
  have hi := i.lt
  have hj := j.lt
  rcases pos_or_neg k with ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩
  · have hjr : 0 < j.r := h2 ▸ hk2
    have hjl : 0 < j.l := by
      rcases pos_or_neg j with ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · exact absurd h (not_lt.2 hjr.le)
    exact (inv_lt_inv₀ (hjl.trans h3) hjl).2 h3
  · have hil : i.l < 0 := h1 ▸ hk1
    have hir : i.r < 0 := by
      rcases pos_or_neg i with ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd h (not_lt.2 hil.le)
      · exact h
    exact (inv_lt_inv_of_neg hir (h3.trans hir)).2 h3

theorem model_t (F : Type) [Order.Frame F] (m : Model F) :
    ∃ n : Model F, ∀ i, n.v i = m.v (t i) := by
  refine ⟨⟨fun i => m.v (t i), ?_, ?_, ?_, ?_, ?_⟩, fun i => rfl⟩
  · rw [← m.total]
    apply le_antisymm
    · exact iSup_le fun i => le_iSup m.v (t i)
    · refine iSup_le fun i => ?_
      have := le_iSup (fun i => m.v (t i)) (t i)
      simpa [t_t] using this
  · intro i j h
    exact m.mono _ _ (inside_t h)
  · intro i j
    refine (m.inter (t i) (t j)).trans ?_
    refine iSup_le fun k' => iSup_le fun hk' => ?_
    have hk : Inside (t k') i ∧ Inside (t k') j := by
      have a := inside_t hk'.1
      have b := inside_t hk'.2
      rw [t_t] at a b
      exact ⟨a, b⟩
    have := le_iSup₂ (f := fun (k : I) (_ : Inside k i ∧ Inside k j) => m.v (t k)) (t k') hk
    simpa [t_t] using this
  · intro i
    refine (m.round (t i)).trans ?_
    refine iSup_le fun k' => iSup_le fun hk' => ?_
    have hk : WayIn (t k') i := by
      have a := wayin_t hk'
      rw [t_t] at a
      exact a
    have := le_iSup₂ (f := fun (k : I) (_ : WayIn k i) => m.v (t k)) (t k') hk
    simpa [t_t] using this
  · intro i j k h1 h2 h3
    obtain ⟨g1, g2, g3⟩ := glue_t h1 h2 h3
    rw [sup_comm]
    exact m.glue (t j) (t i) (t k) g1 g2 g3

end OMA.H_mo_403700

theorem OMA.solution : type_of% @OMA.S_mo_403700.main := by
  refine ⟨OMA.H_mo_403700.t, fun i => ⟨rfl, rfl⟩, OMA.H_mo_403700.t_inv, ?_⟩
  intro F _ m
  exact OMA.H_mo_403700.model_t F m
