import FormalConjectures.Paper.StrongSensitivityConjecture

/-! Shorter proof of Nisan example sensitivity. -/

open Finset StrongSensitivityConjecture

private abbrev ac (m w : ℕ) : Prop := w = 2 * m ∨ w = 2 * m + 1

private lemma ni (m : ℕ) (x : Fin (4 * m) → Bool) :
    nisanExample (4 * m) x = true ↔ ac m #{j | x j} := by
  simp [ac, nisanExample, show (4 * m : ℚ) / 2 = 2 * m by ring]
  norm_cast

private lemma sf (m : ℕ) (x : Fin (4 * m) → Bool) :
    let w := #{j | x j}
    sensitivityAt (nisanExample (4 * m)) x =
      (if ac m (w - 1) ↔ ac m w then 0 else w) +
      (if ac m (w + 1) ↔ ac m w then 0 else 4 * m - w) := by
  intro w
  have wf (i : Fin (4 * m)) : #{j | flip x {i} j} = if x i then w - 1 else w + 1 := by
    have h : ({j | flip x {i} j} : Finset _) =
        if x i then ({j | x j} : Finset _).erase i else insert i ({j | x j} : Finset _) := by
      split <;> ext j <;> by_cases hj : j = i <;> simp_all [StrongSensitivityConjecture.flip]
    rw [h]; split <;> simp_all [w]
  have hs := card_filter_add_card_filter_not (s := (univ : Finset (Fin (4 * m)))) (fun j => x j = true)
  simp only [card_univ, Fintype.card_fin, Bool.not_eq_true] at hs
  unfold sensitivityAt
  have k (i : Fin (4 * m)) : nisanExample (4 * m) (flip x {i}) ≠ nisanExample (4 * m) x ↔
      (x i = true ∧ ¬(ac m (w - 1) ↔ ac m w)) ∨ (x i = false ∧ ¬(ac m (w + 1) ↔ ac m w)) := by
    rw [Ne, Bool.eq_iff_iff, ni, ni, wf]; cases x i <;> simp [w]
  simp_rw [k]
  by_cases h1 : ac m (w - 1) ↔ ac m w <;> by_cases h2 : ac m (w + 1) ↔ ac m w <;> simp [h1, h2, w] <;> omega

theorem OMA.solution : type_of% @StrongSensitivityConjecture.nisanExample_sensitivity := by
  rintro n ⟨m, rfl⟩ hp
  rw [show 4 * m / 2 + 2 = 2 * m + 2 by omega]
  refine le_antisymm (Finset.sup_le fun x _ => ?_) ?_
  · rw [sf]
    have hw : #{j | x j} ≤ 4 * m := by simpa using card_filter_le (univ : Finset (Fin (4 * m))) _
    generalize #{j | x j} = w at hw ⊢
    by_cases h1 : ac m (w - 1) ↔ ac m w <;> by_cases h2 : ac m (w + 1) ↔ ac m w <;>
      simp only [h1, h2, if_true, if_false] <;> simp only [ac] at h1 h2 <;> omega
  · obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (4 * m)))) (n := 2 * m + 2) (by simp; omega)
    let x (i : Fin (4 * m)) := decide (i ∈ S)
    have hx : #{j | x j} = 2 * m + 2 := by simp [x, hS]
    exact (show 2 * m + 2 = sensitivityAt (nisanExample (4 * m)) x by
      rw [sf, hx, if_neg (by unfold ac; omega), if_pos (by unfold ac; omega), add_zero]).trans_le
      (Finset.le_sup (mem_univ x))
