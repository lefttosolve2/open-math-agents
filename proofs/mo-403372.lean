import OMAStatements.S_mo_403372
import Mathlib

namespace MO403372Aux

theorem aux (n : ℕ) [NeZero n] (a b : ZMod n) (hab : a ≠ b) :
    (Finset.univ.filter fun y : ZMod n => y ≠ a ∧ y ≠ b).card = n - 2 := by
  classical
  have : (Finset.univ.filter fun y : ZMod n => y ≠ a ∧ y ≠ b) = ({a, b} : Finset (ZMod n))ᶜ := by
    ext y; simp [not_or]
  rw [this, Finset.card_compl, ZMod.card, Finset.card_pair hab]

end MO403372Aux

theorem OMA.solution : type_of% @OMA.S_mo_403372.main := by
  intro p q _ _ hpq a b c d hab hcd
  classical
  unfold OMA.S_mo_403372.survivors
  rw [← MO403372Aux.aux p a b hab, ← MO403372Aux.aux q c d hcd, ← Finset.card_product,
    ← Finset.filter_product, Finset.univ_product_univ]
  apply Finset.card_bij (fun x _ => ZMod.chineseRemainder hpq x)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    tauto
  · intro x _ y _ h
    exact (ZMod.chineseRemainder hpq).injective h
  · intro r hr
    refine ⟨(ZMod.chineseRemainder hpq).symm r, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, RingEquiv.apply_symm_apply] at hr ⊢
    tauto
