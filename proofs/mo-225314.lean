import OMAStatements.S_mo_225314
import Mathlib

/-!
Idea. The branch line factors as `L_i(x1 + x2, x1 * x2) = (x1 - a_i) * (x2 - a_i)`, so the
branch surface polynomial at `(x1 + x2, x1 * x2)` is `f(x1) * f(x2)`; this gives the map to
the double plane. For orbit separation, equal sums and products force `{x3, x4} = {x1, x2}`,
then `y3 = +-y1`, `y4 = +-y2` and the product condition (with `2 ≠ 0`) leaves exactly the
four Klein orbit cases. Part 2 consists of elementary identities such as
`L_k(a_i + a_j, a_i a_j) = (a_i - a_k)(a_j - a_k)` together with injectivity of `a`; the
count of pairs `i < j` is `sum_j j = m (m - 1) / 2`. Part 3 is integer arithmetic using
`2 * (g (g - 1) / 2) = g (g - 1)`.
-/

open OMA.S_mo_225314 in
theorem OMA.solution : type_of% @OMA.S_mo_225314.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ h2 g a
    have hF : ∀ x1 x2 : K, branchSurfacePoly a (x1 + x2) (x1 * x2) =
        branchPoly a x1 * branchPoly a x2 := by
      intro x1 x2
      show ∏ i : Fin (2 * g + 2), (x1 * x2 - a i * (x1 + x2) + a i ^ 2) =
        (∏ i : Fin (2 * g + 2), (x1 - a i)) * ∏ i : Fin (2 * g + 2), (x2 - a i)
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by ring
    have hsign : ∀ y1 y2 y3 y4 : K, y3 ^ 2 = y1 ^ 2 → y4 ^ 2 = y2 ^ 2 → y1 * y2 = y3 * y4 →
        (y3 = y1 ∧ y4 = y2) ∨ (y3 = -y1 ∧ y4 = -y2) := by
      intro y1 y2 y3 y4 h3 h4 hp
      have hmul : ∀ u w : K, u * w = -(u * w) → u = 0 ∨ w = 0 := by
        intro u w h
        have h5 : (2 : K) * (u * w) = 0 := by linear_combination h
        rcases mul_eq_zero.mp h5 with h0 | h0
        · exact absurd h0 h2
        · exact mul_eq_zero.mp h0
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h3 with e3 | e3
      · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h4 with e4 | e4
        · exact Or.inl ⟨e3, e4⟩
        · rw [e3, e4] at hp
          rcases hmul y1 y2 (by linear_combination hp) with h0 | h0
          · exact Or.inr ⟨by rw [e3, h0, neg_zero], e4⟩
          · exact Or.inl ⟨e3, by rw [e4, h0, neg_zero]⟩
      · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h4 with e4 | e4
        · rw [e3, e4] at hp
          rcases hmul y1 y2 (by linear_combination hp) with h0 | h0
          · exact Or.inl ⟨by rw [e3, h0, neg_zero], e4⟩
          · exact Or.inr ⟨e3, by rw [e4, h0, neg_zero]⟩
        · exact Or.inr ⟨e3, e4⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨x1, y1⟩ ⟨x2, y2⟩ hp hq
      have c1 : y1 ^ 2 = branchPoly a x1 := hp
      have c2 : y2 ^ 2 = branchPoly a x2 := hq
      refine ⟨?_, ?_, ?_⟩
      · show (y1 * y2) ^ 2 = branchSurfacePoly a (x1 + x2) (x1 * x2)
        rw [hF, mul_pow, c1, c2]
      · show (x2 + x1, x2 * x1, y2 * y1) = (x1 + x2, x1 * x2, y1 * y2)
        rw [add_comm x2, mul_comm x2, mul_comm y2]
      · show (x1 + x2, x1 * x2, -y1 * -y2) = (x1 + x2, x1 * x2, y1 * y2)
        rw [neg_mul_neg]
    · rintro ⟨x1, y1⟩ ⟨x2, y2⟩ ⟨x3, y3⟩ ⟨x4, y4⟩ hp1 hq1 hp2 hq2
      have c1 : y1 ^ 2 = branchPoly a x1 := hp1
      have c2 : y2 ^ 2 = branchPoly a x2 := hq1
      have c3 : y3 ^ 2 = branchPoly a x3 := hp2
      have c4 : y4 ^ 2 = branchPoly a x4 := hq2
      show (x1 + x2, x1 * x2, y1 * y2) = (x3 + x4, x3 * x4, y3 * y4) ↔
        (((x3, y3) = (x1, y1) ∧ (x4, y4) = (x2, y2)) ∨
          ((x3, y3) = (x1, -y1) ∧ (x4, y4) = (x2, -y2)) ∨
          ((x3, y3) = (x2, y2) ∧ (x4, y4) = (x1, y1)) ∨
          ((x3, y3) = (x2, -y2) ∧ (x4, y4) = (x1, -y1)))
      constructor
      · intro h
        have e1 : x1 + x2 = x3 + x4 := congrArg Prod.fst h
        have e2 : x1 * x2 = x3 * x4 := congrArg (fun z => z.2.1) h
        have e3 : y1 * y2 = y3 * y4 := congrArg (fun z => z.2.2) h
        have hx : (x3 - x1) * (x3 - x2) = 0 := by linear_combination (-x3) * e1 + e2
        rcases mul_eq_zero.mp hx with h0 | h0
        · have hx3 : x3 = x1 := sub_eq_zero.mp h0
          have hx4 : x4 = x2 := by linear_combination -e1 - hx3
          rcases hsign y1 y2 y3 y4 (by rw [c3, c1, hx3]) (by rw [c4, c2, hx4]) e3 with
            ⟨k1, k2⟩ | ⟨k1, k2⟩
          · exact Or.inl ⟨by rw [hx3, k1], by rw [hx4, k2]⟩
          · exact Or.inr (Or.inl ⟨by rw [hx3, k1], by rw [hx4, k2]⟩)
        · have hx3 : x3 = x2 := sub_eq_zero.mp h0
          have hx4 : x4 = x1 := by linear_combination -e1 - hx3
          rcases hsign y2 y1 y3 y4 (by rw [c3, c2, hx3]) (by rw [c4, c1, hx4])
            ((mul_comm y2 y1).trans e3) with ⟨k1, k2⟩ | ⟨k1, k2⟩
          · exact Or.inr (Or.inr (Or.inl ⟨by rw [hx3, k1], by rw [hx4, k2]⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨by rw [hx3, k1], by rw [hx4, k2]⟩))
      · rintro (⟨h1, h3⟩ | ⟨h1, h3⟩ | ⟨h1, h3⟩ | ⟨h1, h3⟩)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
          rfl
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
          rw [neg_mul_neg]
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
          rw [Prod.mk.injEq, Prod.mk.injEq]
          exact ⟨add_comm _ _, mul_comm _ _, mul_comm _ _⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
          rw [neg_mul_neg, Prod.mk.injEq, Prod.mk.injEq]
          exact ⟨add_comm _ _, mul_comm _ _, mul_comm _ _⟩
  · intro K _ h2 g a hinj
    have hcard : ∀ m : ℕ,
        (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)).card = m * (m - 1) / 2 := by
      intro m
      rw [Finset.card_filter, Fintype.sum_prod_type_right, ← Finset.sum_range_id,
        ← Fin.sum_univ_eq_sum_range (fun k => k) m]
      refine Finset.sum_congr rfl fun j _ => ?_
      show (∑ x : Fin m, if x < j then 1 else 0) = (j : ℕ)
      rw [← Finset.card_filter, Finset.filter_gt_eq_Iio, Fin.card_Iio]
    have hG : ∀ t : K, branchSurfacePoly a (2 * t) (t ^ 2) = branchPoly a t ^ 2 := by
      intro t
      show ∏ i : Fin (2 * g + 2), (t ^ 2 - a i * (2 * t) + a i ^ 2) =
        (∏ i : Fin (2 * g + 2), (t - a i)) ^ 2
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ => by ring
    have hz : ∀ y : K, -y = y → y = 0 := by
      intro y hy
      have h5 : (2 : K) * y = 0 := by linear_combination -hy
      rcases mul_eq_zero.mp h5 with h0 | h0
      · exact absurd h0 h2
      · exact h0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i t
      constructor
      · show (2 * t) ^ 2 - 4 * t ^ 2 = 0
        ring
      · show t ^ 2 - a i * (2 * t) + a i ^ 2 = (t - a i) ^ 2
        ring
    · intro i j hne
      have hij : a i ≠ a j := fun h => hne (hinj h)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro u v
        show (v - a i * u + a i ^ 2 = 0 ∧ v - a j * u + a j ^ 2 = 0) ↔
          (u, v) = (a i + a j, a i * a j)
        constructor
        · rintro ⟨h1, h3⟩
          have h4 : (a i - a j) * (u - (a i + a j)) = 0 := by linear_combination h3 - h1
          have hu : u = a i + a j := by
            rcases mul_eq_zero.mp h4 with h0 | h0
            · exact absurd (sub_eq_zero.mp h0) hij
            · exact sub_eq_zero.mp h0
          have hv : v = a i * a j := by linear_combination h1 + a i * hu
          rw [hu, hv]
        · intro h
          have hu : u = a i + a j := congrArg Prod.fst h
          have hv : v = a i * a j := congrArg Prod.snd h
          rw [hu, hv]
          constructor <;> ring
      · intro h
        have h' : (a i + a j) ^ 2 - 4 * (a i * a j) = 0 := h
        have h4 : (a i - a j) * (a i - a j) = 0 := by linear_combination h'
        exact hij (sub_eq_zero.mp (mul_self_eq_zero.mp h4))
      · intro k hki hkj h
        have h' : a i * a j - a k * (a i + a j) + a k ^ 2 = 0 := h
        have h4 : (a i - a k) * (a j - a k) = 0 := by linear_combination h'
        rcases mul_eq_zero.mp h4 with h0 | h0
        · exact hki (hinj (sub_eq_zero.mp h0)).symm
        · exact hkj (hinj (sub_eq_zero.mp h0)).symm
      · intro i' j' _
        show (a i + a j, a i * a j) = (a i' + a j', a i' * a j') ↔
          (i = i' ∧ j = j') ∨ (i = j' ∧ j = i')
        constructor
        · intro h
          have e1 : a i + a j = a i' + a j' := congrArg Prod.fst h
          have e2 : a i * a j = a i' * a j' := congrArg Prod.snd h
          have h4 : (a i - a i') * (a i - a j') = 0 := by
            linear_combination (a i) * e1 - e2
          rcases mul_eq_zero.mp h4 with h0 | h0
          · have h5 : a i = a i' := sub_eq_zero.mp h0
            have h6 : a j = a j' := by linear_combination e1 - h5
            exact Or.inl ⟨hinj h5, hinj h6⟩
          · have h5 : a i = a j' := sub_eq_zero.mp h0
            have h6 : a j = a i' := by linear_combination e1 - h5
            exact Or.inr ⟨hinj h5, hinj h6⟩
        · rintro (⟨h1, h3⟩ | ⟨h1, h3⟩)
          · rw [← h1, ← h3]
          · rw [← h1, ← h3, add_comm, mul_comm]
    · exact hcard (2 * g + 2)
    · intro t z
      constructor
      · show z ^ 2 = branchSurfacePoly a (2 * t) (t ^ 2) ↔ _
        rw [hG]
        exact sq_eq_sq_iff_eq_or_eq_neg
      · constructor
        · intro h
          have h5 : (2 : K) * branchPoly a t = 0 := by linear_combination h
          have h0 : ∏ i : Fin (2 * g + 2), (t - a i) = 0 := by
            rcases mul_eq_zero.mp h5 with h6 | h6
            · exact absurd h6 h2
            · exact h6
          obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp h0
          exact ⟨i, sub_eq_zero.mp hi⟩
        · rintro ⟨i, hi⟩
          have h0 : branchPoly a t = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hi)
          rw [h0, neg_zero]
    · rintro ⟨x, y⟩ hp
      have c : y ^ 2 = branchPoly a x := hp
      constructor
      · show (x + x, x * x, y * y) = (2 * x, x ^ 2, branchPoly a x)
        rw [← c, Prod.mk.injEq, Prod.mk.injEq]
        exact ⟨by ring, by ring, by ring⟩
      · show (x + x, x * x, y * -y) = (2 * x, x ^ 2, -branchPoly a x)
        rw [← c, Prod.mk.injEq, Prod.mk.injEq]
        exact ⟨by ring, by ring, by ring⟩
    · rintro ⟨x1, y1⟩ ⟨x2, y2⟩
      show (((x1, -y1) = (x1, y1) ∧ (x2, -y2) = (x2, y2)) ∨
          ((x1, -y1) = (x2, y2) ∧ (x2, -y2) = (x1, y1))) ↔
        ((x2, y2) = (x1, -y1) ∨ (y1 = 0 ∧ y2 = 0))
      constructor
      · rintro (⟨h1, h3⟩ | ⟨h1, _⟩)
        · exact Or.inr ⟨hz y1 (congrArg Prod.snd h1), hz y2 (congrArg Prod.snd h3)⟩
        · exact Or.inl h1.symm
      · rintro (h | ⟨h1, h3⟩)
        · have e1 : x2 = x1 := congrArg Prod.fst h
          have e2 : y2 = -y1 := congrArg Prod.snd h
          refine Or.inr ⟨h.symm, ?_⟩
          rw [e1, e2, neg_neg]
        · refine Or.inl ?_
          rw [h1, h3, neg_zero]
          exact ⟨rfl, rfl⟩
  · have hp : ∀ g : ℕ, 2 * pairCount g = g * (g - 1) := fun g =>
      Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self g)
    have hpz : ∀ g : ℕ, 1 ≤ g → 2 * (pairCount g : ℤ) = (g : ℤ) * ((g : ℤ) - 1) := by
      intro g hg
      have h1 : ((g - 1 : ℕ) : ℤ) = (g : ℤ) - 1 := by omega
      have h3 : (2 : ℤ) * (pairCount g : ℤ) = (g : ℤ) * ((g - 1 : ℕ) : ℤ) := by
        exact_mod_cast hp g
      rw [h1] at h3
      exact h3
    have hn : ∀ g : ℕ, nodeCount g = (g + 1) * (2 * g + 1) := by
      intro g
      show (2 * g + 2) * (2 * g + 2 - 1) / 2 = (g + 1) * (2 * g + 1)
      have e1 : 2 * g + 2 - 1 = 2 * g + 1 := by omega
      have e : (2 * g + 2) * (2 * g + 2 - 1) = 2 * ((g + 1) * (2 * g + 1)) := by
        rw [e1]
        ring
      rw [e, Nat.mul_div_cancel_left _ Nat.zero_lt_two]
    have ht : ∀ g : ℕ, topEulerChar g = 4 * (g : ℤ) ^ 2 + 2 * (g : ℤ) + 4 := by
      intro g
      show (6 - 4 * ((g : ℤ) + 1) + (nodeCount g : ℤ)) + (nodeCount g : ℤ) = _
      rw [hn]
      push_cast
      ring
    refine ⟨?_, ?_, ?_⟩
    · intro g hg
      refine ⟨hn g, ?_, ht g, ?_, ?_⟩
      · show 2 - 2 * (g : ℤ) = 2 * (1 - (g : ℤ))
        ring
      · rw [ht]
        show 12 * (1 + (pairCount g : ℤ)) =
          2 * ((g : ℤ) - 2) ^ 2 + (4 * (g : ℤ) ^ 2 + 2 * (g : ℤ) + 4)
        linear_combination 6 * hpz g (by omega)
      · rw [ht]
        show 2 * ((g : ℤ) - 2) ^ 2 < 3 * (4 * (g : ℤ) ^ 2 + 2 * (g : ℤ) + 4)
        nlinarith [sq_nonneg (g : ℤ), (Nat.cast_nonneg g : (0 : ℤ) ≤ g)]
    · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
    · intro g hg
      refine ⟨?_, ?_, ?_⟩
      · show 0 < 2 * ((g : ℤ) - 2) ^ 2
        have h := pow_pos (show (0 : ℤ) < (g : ℤ) - 2 by omega) 2
        linarith
      · have h6 : 3 * 2 ≤ g * (g - 1) := Nat.mul_le_mul hg (by omega)
        have h3 : 3 ≤ pairCount g := by
          have h := hp g
          omega
        show (3 : ℤ) ≤ (pairCount g : ℤ)
        exact_mod_cast h3
      · show 2 - 2 * (g : ℤ) ≤ -4
        omega
