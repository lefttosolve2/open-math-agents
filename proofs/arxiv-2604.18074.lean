import OMAStatements.S_arxiv_2604_18074

open OMA.S_arxiv_2604_18074

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_18074.main := by
  intro K _ h2 x y hx0 hx1 hy0 hy1 hxy ha hd hb s t hs ht
  have hx' : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  have hy' : y - 1 ≠ 0 := sub_ne_zero.mpr hy1
  have hyx : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hxy))
  have hs' := (eq_div_iff hd).mp hs
  have ht' := (eq_div_iff hd).mp ht
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, zero_mul] at hs'
    exact ha hs'.symm
  have ht0 : t ≠ 0 := by
    intro h
    rw [h, zero_mul] at ht'
    exact hb ht'.symm
  have hs1 : s ≠ 1 := by
    intro h
    apply mul_ne_zero h2 hxy
    calc
      2 * (x - y) = (x ^ 2 - y) - (x ^ 2 - 2 * x + y) := by ring
      _ = 0 := by rw [← hs', h, one_mul, sub_self]
  have hsn : s ≠ -1 := by
    intro h
    apply mul_ne_zero (mul_ne_zero h2 hx0) hx'
    calc
      2 * x * (x - 1) = (x ^ 2 - y) + (x ^ 2 - 2 * x + y) := by ring
      _ = 0 := by rw [← hs', h, neg_one_mul, neg_add_cancel]
  have ht1 : t ≠ 1 := by
    intro h
    apply mul_ne_zero (mul_ne_zero h2 hx') hyx
    calc
      2 * (x - 1) * (y - x) =
        (2 * x * y - x ^ 2 - y) - (x ^ 2 - 2 * x + y) := by ring
      _ = 0 := by rw [← ht', h, one_mul, sub_self]
  have htn : t ≠ -1 := by
    intro h
    apply mul_ne_zero (mul_ne_zero h2 hx0) hy'
    calc
      2 * x * (y - 1) = (2 * x * y - x ^ 2 - y) + (x ^ 2 - 2 * x + y) := by ring
      _ = 0 := by rw [← ht', h, neg_one_mul, neg_add_cancel]
  have hst : s ≠ t := by
    intro h
    apply mul_ne_zero (mul_ne_zero h2 hx0) hxy
    calc
      2 * x * (x - y) = (x ^ 2 - y) - (2 * x * y - x ^ 2 - y) := by ring
      _ = 0 := by rw [← hs', ← ht', h, sub_self]
  have hstn : s ≠ -t := by
    intro h
    apply mul_ne_zero (mul_ne_zero h2 hy0) hx'
    calc
      2 * y * (x - 1) = (x ^ 2 - y) + (2 * x * y - x ^ 2 - y) := by ring
      _ = 0 := by rw [← hs', ← ht', h, neg_mul, neg_add_cancel]
  refine ⟨hs0, hs1, hsn, ht0, ht1, htn, ?_⟩
  intro h
  have hprod : (s - t) * (s + t) = 0 := by
    calc
      (s - t) * (s + t) = s ^ 2 - t ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr h
  rcases mul_eq_zero.mp hprod with h | h
  · exact hst (sub_eq_zero.mp h)
  · exact hstn (eq_neg_of_add_eq_zero_left h)
