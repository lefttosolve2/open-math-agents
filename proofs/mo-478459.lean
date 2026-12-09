import OMAStatements.S_mo_478459
import Mathlib

open OMA.S_mo_478459 in
theorem OMA.solution : type_of% @OMA.S_mo_478459.main := by
  intro T K N
  classical
  have H : ∀ (T : ℕ) (x : Position N),
      Nat.card {f : Fin (T + 1) → Position N // f 0 = x ∧
        ∀ i : Fin T, OMA.S_mo_478459.close K (f i.castSucc) (f i.succ)} =
        OMA.S_mo_478459.count K N T x := by
    intro T
    induction T with
    | zero =>
      intro x
      rw [OMA.S_mo_478459.count, Nat.card_eq_one_iff_exists]
      refine ⟨⟨fun _ => x, rfl, fun i => i.elim0⟩, fun y => Subtype.ext (funext fun i => ?_)⟩
      rw [Fin.fin_one_eq_zero i]
      exact y.2.1
    | succ T ih =>
      intro x
      have e : {f : Fin (T + 1 + 1) → Position N // f 0 = x ∧
          ∀ i : Fin (T + 1), OMA.S_mo_478459.close K (f i.castSucc) (f i.succ)} ≃
          Σ y : Position N, {g : Fin (T + 1) → Position N // OMA.S_mo_478459.close K x y ∧
            g 0 = y ∧ ∀ i : Fin T, OMA.S_mo_478459.close K (g i.castSucc) (g i.succ)} :=
        { toFun := fun f => ⟨f.1 1, Fin.tail f.1, by simpa [f.2.1] using f.2.2 0, rfl, fun i => f.2.2 i.succ⟩
          invFun := fun p => ⟨Matrix.vecCons x p.2.1, rfl, fun i => by
            cases i using Fin.cases <;> simp [p.2.2.2.1, p.2.2.1, p.2.2.2.2]⟩
          left_inv := fun f => by ext i; cases i using Fin.cases <;> simp [f.2.1]; rfl
          right_inv := by
            rintro ⟨y, g, hxy, rfl, hg⟩
            rfl }
      rw [Nat.card_congr e, Nat.card_sigma, OMA.S_mo_478459.count]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases h : OMA.S_mo_478459.close K x y
      · rw [if_pos h, ← ih y]
        exact Nat.card_congr (Equiv.subtypeEquivRight (fun g => and_iff_right h))
      · rw [if_neg h]
        exact Nat.card_eq_zero.2 (Or.inl ⟨fun g => h g.2.1⟩)
  have L : ∀ f : Fin (T + 1) → Position N,
      (∀ i j : Fin (T + 1), |(f j : ℤ) - (f i : ℤ)| ≤ (K : ℤ) * |(j.val : ℤ) - (i.val : ℤ)|) ↔
        ∀ i : Fin T, OMA.S_mo_478459.close K (f i.castSucc) (f i.succ) := by
    refine fun f => ⟨fun h i => by simpa [close] using h i.castSucc i.succ, fun h => ?_⟩
    have step (d : ℕ) (i j : Fin (T + 1)) (e : j.val = i.val + d) : |(f j : ℤ) - f i| ≤ K * d := by
      induction d generalizing j with
      | zero => simp [Fin.ext e]
      | succ d ih =>
        obtain ⟨k, rfl⟩ : ∃ k : Fin T, k.succ = j := ⟨⟨j - 1, by omega⟩, Fin.ext (by simp; omega)⟩
        have := ih k.castSucc (by simp at e ⊢ <;> omega)
        have := abs_sub_le (f k.succ : ℤ) (f k.castSucc) (f i)
        have := h k
        unfold close at *
        push_cast
        linarith
    intro i j
    wlog hij : i.val ≤ j.val generalizing i j
    · rw [abs_sub_comm, abs_sub_comm (j.val : ℤ)]
      exact this j i (by omega)
    have := step (j.val - i.val) i j (by omega)
    rw [Nat.cast_sub hij] at this
    rwa [abs_of_nonneg (a := (j.val : ℤ) - i.val) (by omega)]
  rw [← H T (OMA.S_mo_478459.zeroPosition N)]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun f => and_congr_right (fun _ => L f)))
