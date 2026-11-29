import FormalConjectures.Paper.StrongSensitivityConjecture

/-!
Shorter proof of `StrongSensitivityConjecture.nisanExample_blockSensitivity` (Nisan 1989).
First Lean proof: David Ganz (Dugongue); prior shorter proofs: Yusuke Hayashi (yhay81)
and Value-DD. This revision keeps their attribution and the upstream Apache-2.0 license.
The upper bound charges at least two units per sensitive block, with fixed bit prices
and at most `6 * m` units total. The original explicit block family attains `3 * m`.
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
    simp only [card_filter]
    rw [← univ_inter B]
    simp only [← sum_ite_mem, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ B <;> cases hx : x j <;> simp [flip, hj, hx]
  rw [show 3 * (4 * m) / 4 = 3 * m by omega]
  classical
  apply le_antisymm
  · refine sup_le fun x _ => sup_le fun cB hcB => ?_
    obtain ⟨hd, hs⟩ := (mem_filter.mp hcB).2
    have used (p : Fin (4 * m) → Prop) [DecidablePred p] :
        ∑ B ∈ cB, #{j ∈ B | p j} ≤ #{j | p j} := by
      rw [← card_biUnion (t := fun B => B.filter p)
        fun B hB C hC h => disjoint_filter_filter (hd hB hC h)]
      exact card_le_card (biUnion_subset.mpr fun B _ => filter_subset_filter _ (subset_univ B))
    have hW := used (x ·)
    have hZ := used (!x ·)
    set W := #{j | x j}
    set Z := #{j | !x j}
    have htot : W + Z = 4 * m := by
      simpa [Bool.not_eq_true] using card_filter_add_card_filter_not (s := univ) (x ·)
    have pack (a b : ℕ) (cap : a * W + b * Z ≤ 6 * m)
        (cost : ∀ v p q, v + p = W + q →
          ¬ ((v = 2 * m ∨ v = 2 * m + 1) ↔ (W = 2 * m ∨ W = 2 * m + 1)) →
          2 ≤ a * p + b * q) : #cB ≤ 3 * m := by
      have total := sum_le_sum fun B hB => cost _ _ _ (hflip x B) (by
        simpa only [Ne, Bool.eq_iff_iff, hnis] using hs B hB)
      simp only [sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum] at total
      nlinarith
    by_cases hl : W = 2 * m
    · apply pack 2 1 <;> omega
    by_cases hr : W = 2 * m + 1
    · apply pack 1 2 <;> omega
    by_cases h : W < 2 * m
    · by_cases hz : Z ≤ 3 * m
      · apply pack 0 2 <;> omega
      · apply pack 0 1 <;> omega
    by_cases hw : W ≤ 3 * m
    · apply pack 2 0 <;> omega
    · apply pack 1 0 <;> omega
  · let x : Fin (4 * m) → Bool := fun i => i.1 < 2 * m
    have hwx : #{j | x j} = 2 * m := by simp [x, Fin.card_filter_val_lt]
    let B : Fin (2 * m) ⊕ Fin m → Finset (Fin (4 * m))
      | .inl k => {⟨k.1, by omega⟩}
      | .inr k => {⟨2 * m + 2 * k.1, by omega⟩, ⟨2 * m + 2 * k.1 + 1, by omega⟩}
    have hdisj : ∀ ⦃u v⦄, u ≠ v → Disjoint (B u) (B v) := by
      rintro (k | k) (l | l) huv <;> simp [B, disjoint_left, Fin.ext_iff] at huv ⊢ <;> intros <;> omega
    have hinj : Function.Injective B := fun u v h => by_contra fun huv => by
      have := hdisj huv; rw [h] at this; cases v <;> simp [B] at this
    refine le_trans ?_ (le_sup (f := blockSensitivityAt _) (mem_univ x))
    refine le_trans ?_ (le_sup (f := card) (mem_filter.mpr ⟨mem_univ (univ.image B), ?_, ?_⟩))
    · rw [card_image_of_injective _ hinj]; simp; omega
    · rw [coe_image]
      rintro _ ⟨u, -, rfl⟩ _ ⟨v, -, rfl⟩ h
      exact hdisj (ne_of_apply_ne B h)
    · refine forall_mem_image.2 fun u _ => ?_
      have hw := hflip x (B u)
      rw [Ne, Bool.eq_iff_iff, hnis, hnis, hwx]
      rcases u with k | k <;>
        simp [B, x, k.2, Fin.card_filter_val_lt, filter_insert, Fin.ext_iff,
          show 2 * m ≤ 2 * m + 2 * k.1 + 1 by omega] at hw <;> omega
