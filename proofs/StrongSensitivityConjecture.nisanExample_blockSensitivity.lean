import FormalConjectures.Paper.StrongSensitivityConjecture

/-!
Shorter proof of `StrongSensitivityConjecture.nisanExample_blockSensitivity` (Nisan 1989).
Upper bound: one weighted-sum bound whose side conditions are discharged by auto-params
(`nlinarith`, `omega`) in each weight regime. Lower bound: an explicit
`Fin (2 * m) ⊕ Fin m` block family.
-/

open Finset StrongSensitivityConjecture in
theorem OMA.solution : type_of% @StrongSensitivityConjecture.nisanExample_blockSensitivity := by
  rintro _ ⟨m, rfl⟩ hm
  have hnis (x : Fin (4 * m) → Bool) :
      nisanExample (4 * m) x = true ↔ #{j | x j} = 2 * m ∨ #{j | x j} = 2 * m + 1 := by
    simp [nisanExample, show (4 * m : ℚ) / 2 = 2 * m by ring]
    norm_cast
  have hflip (x : Fin (4 * m) → Bool) (B : Finset (Fin (4 * m))) :
      #{j | flip x B j} + #{j ∈ B | x j} = #{j | x j} + #{j ∈ B | !x j} := by
    simp only [card_filter, ← sum_ite_mem_eq B, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases j ∈ B <;> cases hx : x j <;> simp [StrongSensitivityConjecture.flip, *]
  rw [show 3 * (4 * m) / 4 = 3 * m by omega]
  classical
  apply le_antisymm
  · refine Finset.sup_le fun x _ => Finset.sup_le fun cB hcB => ?_
    obtain ⟨-, hd, hs⟩ := mem_filter.1 hcB
    have hdisj_sum (p : Fin (4 * m) → Prop) [DecidablePred p] :
        ∑ B ∈ cB, #{j ∈ B | p j} ≤ #{j | p j} :=
      (card_biUnion fun B hB C hC h => disjoint_filter_filter (hd hB hC h)).symm.trans_le
        (card_le_card fun j => by simp)
    have hA := hdisj_sum (x ·)
    have hZ := hdisj_sum (!x ·)
    set W := #{j | x j}
    have htot : W + #{j | !x j} = 4 * m := by
      simpa using card_filter_add_card_filter_not (s := univ) (x ·)
    have hbound (α β c : ℕ) (hcap : α * W + β * #{j | !x j} ≤ 3 * m * (c + 1) := by nlinarith)
        (h : ∀ w' a b, w' + a = W + b →
          ¬ ((w' = 2 * m ∨ w' = 2 * m + 1) ↔ (W = 2 * m ∨ W = 2 * m + 1)) →
          c + 1 ≤ α * a + β * b := by omega) : #cB ≤ 3 * m := by
      have := sum_le_sum fun B hB => h _ _ _ (hflip x B) (by
        have := hs B hB; rwa [Ne, Bool.eq_iff_iff, hnis, hnis] at this)
      simp only [sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum] at this
      nlinarith
    rcases Nat.lt_or_ge W (2 * m) with h | h <;> obtain ⟨d, hd⟩ := Nat.le.dest h
    · exact hbound 0 1 d
    rcases d with _ | _ | d
    exacts [hbound 2 1 1, hbound 1 2 1, hbound 1 0 d]
  · let x : Fin (4 * m) → Bool := fun i => i < 2 * m
    have hwx : #{j | x j} = 2 * m := by simp [x, Fin.card_filter_val_lt]
    let B : Fin (2 * m) ⊕ Fin m → Finset (Fin (4 * m))
      | .inl k => {⟨k, by omega⟩}
      | .inr k => {⟨2 * m + 2 * k, by omega⟩, ⟨2 * m + 2 * k + 1, by omega⟩}
    have hdisj : ∀ ⦃u v⦄, u ≠ v → Disjoint (B u) (B v) := by
      rintro (k | k) (l | l) huv <;> simp [B, disjoint_left, Fin.ext_iff] at huv ⊢ <;> omega
    have hinj : B.Injective := fun u v h => by_contra fun huv => by
      have := hdisj huv; rw [h] at this; cases v <;> simp [B] at this
    refine le_sup_of_le (mem_univ x) (le_sup_of_le (mem_filter.2 ⟨mem_univ (univ.image B), ?_, ?_⟩)
      (by rw [card_image_of_injective _ hinj]; simp; omega))
    · rw [coe_image]
      rintro _ ⟨u, -, rfl⟩ _ ⟨v, -, rfl⟩ hne
      exact hdisj fun h => hne (h ▸ rfl)
    · refine forall_mem_image.2 fun u _ => ?_
      have hw := hflip x (B u)
      rw [Ne, Bool.eq_iff_iff, hnis, hnis]
      suffices #{j ∈ B u | x j} = 1 ∧ #{j ∈ B u | !x j} = 0 ∨
          #{j ∈ B u | x j} = 0 ∧ #{j ∈ B u | !x j} = 2 by omega
      rcases u with k | k <;> simp [B, x, filter_insert, filter_singleton, Fin.ext_iff, k.2,
        show 2 * m ≤ 2 * m + 2 * k + 1 by omega]
