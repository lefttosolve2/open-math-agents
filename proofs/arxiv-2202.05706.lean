import OMAStatements.S_arxiv_2202_05706
import Mathlib

namespace Ax220205706

open SimpleGraph OMA.S_arxiv_2202_05706

theorem main' (V : Type) [Fintype V] (T : SimpleGraph V)
    (w : V ≃ Fin (Fintype.card V)) (lv : V → ℕ) :
    (∃ φ : compatibility w lv ≃g
      inversionGraph (fun i => (Fintype.card V : ℤ) - lv (w.symm i)),
      ∀ v, φ v = w v) ∧
    ∀ (root : V) (parent : V → V), (∀ v, lv v = 0 ↔ v = root) →
      parent root = root → (∀ v ≠ root, T.Adj v (parent v)) →
      (∀ v, ∃ k, parent^[k] v = root) →
      Nat.card {p : V × V // p.1 ≠ root ∧ p.2 ≠ root ∧
        descendant parent p.1 p.2 ∧ (compatibility w lv).Adj (parent p.1) p.2 ∧
        (w p.2 < w p.1 ∨ (w p.2 = w p.1 ∧ lv p.1 < lv p.2))} =
      Nat.card {p : V × V // p.1 ≠ root ∧ descendant parent p.1 p.2 ∧
        w p.2 < w p.1 ∧ (compatibility w lv).Adj (parent p.1) p.2} := by
  constructor
  · refine ⟨⟨w, ?_⟩, fun v => rfl⟩
    intro u v
    show ((w u < w v ∧ (Fintype.card V : ℤ) - (lv (w.symm (w v)) : ℤ)
          < (Fintype.card V : ℤ) - (lv (w.symm (w u)) : ℤ)) ∨
        (w v < w u ∧ (Fintype.card V : ℤ) - (lv (w.symm (w u)) : ℤ)
          < (Fintype.card V : ℤ) - (lv (w.symm (w v)) : ℤ))) ↔
      ((lv u < lv v ∧ w u < w v) ∨ (lv v < lv u ∧ w v < w u))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left
        exact ⟨by omega, h1⟩
      · right
        exact ⟨by omega, h1⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left
        exact ⟨h2, by omega⟩
      · right
        exact ⟨h2, by omega⟩
  · intro root parent _ hroot _ hreach
    have hfix : ∀ k, parent^[k] root = root := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply, hroot, ih]
    have hnocycle : ∀ v, v ≠ root → ¬ descendant parent v v := by
      rintro v hv ⟨k, hk, hkv⟩
      obtain ⟨j, hj⟩ := hreach v
      have hmul : ∀ m, parent^[k * m] v = v := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih => rw [Nat.mul_succ, Function.iterate_add_apply, hkv, ih]
      have hge : j ≤ k * j := Nat.le_mul_of_pos_left j hk
      have h1 : parent^[k * j] v = root := by
        have e : k * j = (k * j - j) + j := (Nat.sub_add_cancel hge).symm
        rw [e, Function.iterate_add_apply, hj, hfix]
      exact hv ((hmul j).symm.trans h1)
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro p
    constructor
    · rintro ⟨h1, _, h3, h4, h5⟩
      refine ⟨h1, h3, ?_, h4⟩
      rcases h5 with h5 | ⟨h5, _⟩
      · exact h5
      · exfalso
        have e : p.2 = p.1 := w.injective h5
        rw [e] at h3
        exact hnocycle p.1 h1 h3
    · rintro ⟨h1, h3, h5, h4⟩
      refine ⟨h1, ?_, h3, h4, Or.inl h5⟩
      intro h2
      obtain ⟨k, _, hk⟩ := h3
      rw [h2, hfix] at hk
      exact h1 hk.symm

end Ax220205706

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_05706.main := fun V _ T w lv _ _ => Ax220205706.main' V T w lv
