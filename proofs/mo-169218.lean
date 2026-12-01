import OMAStatements.S_mo_169218

/-!
Proof. Clearing denominators, `1/a + 1/b + 1/c (+ 1/d) = 1` with `a ≤ b ≤ c (≤ d)` gives
`a ≤ 3` (resp. `a ≤ 4`), `ab ≤ b + 2a` (resp. `ab ≤ b + 3a`) and, for four terms,
`abc ≤ bc + ac + 2ab`; these bound `a, b, c`, and the remaining equation is linear in the last
variable. A case split lists the solutions: `S(3)` has 3 elements and `S(4)` has 14.
-/

namespace OMA.P_mo_169218

open OMA.S_mo_169218

lemma S3_eq : S3 = ↑({(2, 3, 6), (2, 4, 4), (3, 3, 3)} : Finset (ℕ × ℕ × ℕ)) := by
  ext ⟨a, b, c⟩
  simp only [S3, Set.mem_setOf_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨ha, hab, hbc, heq⟩
    have hb : 0 < b := by omega
    have hc : 0 < c := by omega
    have ha' : (0 : ℚ) < a := by exact_mod_cast ha
    have hb' : (0 : ℚ) < b := by exact_mod_cast hb
    have hc' : (0 : ℚ) < c := by exact_mod_cast hc
    have h1 : (1 : ℚ) / b ≤ 1 / a := one_div_le_one_div_of_le ha' (by exact_mod_cast hab)
    have h2 : (1 : ℚ) / c ≤ 1 / b := one_div_le_one_div_of_le hb' (by exact_mod_cast hbc)
    have E : b * c + a * c + a * b = a * b * c := by
      have : ((b * c + a * c + a * b : ℕ) : ℚ) = ((a * b * c : ℕ) : ℚ) := by
        have key : (1 : ℚ) / a + 1 / b + 1 / c = (b * c + a * c + a * b) / (a * b * c) := by
          field_simp
        rw [key, div_eq_one_iff_eq (by positivity)] at heq
        push_cast; exact heq
      exact_mod_cast this
    have hA : a ≤ 3 := by
      have : (1 : ℚ) ≤ 3 / a := by linarith [show (3 : ℚ) / a = 1 / a + 1 / a + 1 / a by ring]
      rw [le_div_iff₀ ha'] at this
      exact_mod_cast (by linarith : (a : ℚ) ≤ 3)
    have hB : a * b ≤ b + 2 * a := by
      have h : (1 : ℚ) ≤ 1 / a + 2 / b := by
        linarith [show (2 : ℚ) / b = 1 / b + 1 / b by ring]
      rw [div_add_div _ _ ha'.ne' hb'.ne', le_div_iff₀ (by positivity)] at h
      exact_mod_cast (by push_cast; linarith : ((a * b : ℕ) : ℚ) ≤ ((b + 2 * a : ℕ) : ℚ))
    interval_cases a <;> ring_nf at E hB <;> try omega
    all_goals (have hb6 : b ≤ 6 := by omega
               interval_cases b <;> ring_nf at E <;> omega)
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num

set_option maxHeartbeats 4000000 in
lemma S4_eq : S4 = ↑({(2, 3, 7, 42), (2, 3, 8, 24), (2, 3, 9, 18), (2, 3, 10, 15), (2, 3, 12, 12),
    (2, 4, 5, 20), (2, 4, 6, 12), (2, 4, 8, 8), (2, 5, 5, 10), (2, 6, 6, 6), (3, 3, 4, 12),
    (3, 3, 6, 6), (3, 4, 4, 6), (4, 4, 4, 4)} : Finset (ℕ × ℕ × ℕ × ℕ)) := by
  ext ⟨a, b, c, d⟩
  simp only [S4, Set.mem_setOf_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨ha, hab, hbc, hcd, heq⟩
    have hb : 0 < b := by omega
    have hc : 0 < c := by omega
    have hd : 0 < d := by omega
    have ha' : (0 : ℚ) < a := by exact_mod_cast ha
    have hb' : (0 : ℚ) < b := by exact_mod_cast hb
    have hc' : (0 : ℚ) < c := by exact_mod_cast hc
    have hd' : (0 : ℚ) < d := by exact_mod_cast hd
    have h1 : (1 : ℚ) / b ≤ 1 / a := one_div_le_one_div_of_le ha' (by exact_mod_cast hab)
    have h2 : (1 : ℚ) / c ≤ 1 / b := one_div_le_one_div_of_le hb' (by exact_mod_cast hbc)
    have h3 : (1 : ℚ) / d ≤ 1 / c := one_div_le_one_div_of_le hc' (by exact_mod_cast hcd)
    have E : b * c * d + a * c * d + a * b * d + a * b * c = a * b * c * d := by
      have : ((b * c * d + a * c * d + a * b * d + a * b * c : ℕ) : ℚ) =
          ((a * b * c * d : ℕ) : ℚ) := by
        have key : (1 : ℚ) / a + 1 / b + 1 / c + 1 / d =
            (b * c * d + a * c * d + a * b * d + a * b * c) / (a * b * c * d) := by
          field_simp
        rw [key, div_eq_one_iff_eq (by positivity)] at heq
        push_cast; exact heq
      exact_mod_cast this
    have hA : a ≤ 4 := by
      have : (1 : ℚ) ≤ 4 / a := by
        linarith [show (4 : ℚ) / a = 1 / a + 1 / a + 1 / a + 1 / a by ring]
      rw [le_div_iff₀ ha'] at this
      exact_mod_cast (by linarith : (a : ℚ) ≤ 4)
    have hB : a * b ≤ b + 3 * a := by
      have h : (1 : ℚ) ≤ 1 / a + 3 / b := by
        linarith [show (3 : ℚ) / b = 1 / b + 1 / b + 1 / b by ring]
      rw [div_add_div _ _ ha'.ne' hb'.ne', le_div_iff₀ (by positivity)] at h
      exact_mod_cast (by push_cast; linarith : ((a * b : ℕ) : ℚ) ≤ ((b + 3 * a : ℕ) : ℚ))
    have hC : a * b * c ≤ b * c + a * c + 2 * a * b := by
      have h : (1 : ℚ) ≤ 1 / a + 1 / b + 2 / c := by
        linarith [show (2 : ℚ) / c = 1 / c + 1 / c by ring]
      rw [div_add_div _ _ ha'.ne' hb'.ne', div_add_div _ _ (by positivity) hc'.ne',
        le_div_iff₀ (by positivity)] at h
      exact_mod_cast (by push_cast; linarith : ((a * b * c : ℕ) : ℚ) ≤ ((b * c + a * c + 2 * a * b : ℕ) : ℚ))
    have ha2 : 2 ≤ a := by
      by_contra h
      have h1 : a = 1 := by omega
      subst h1
      have : 0 < c * d := Nat.mul_pos hc hd
      nlinarith
    interval_cases a <;> ring_nf at E hB hC <;> norm_num <;> try omega
    all_goals (have hb6 : b ≤ 6 := by omega
               interval_cases b <;> ring_nf at E hC <;> norm_num <;> try omega)
    all_goals (have hc12 : c ≤ 12 := by omega
               interval_cases c <;> ring_nf at E <;> norm_num <;> omega)
  · rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h <;> norm_num

end OMA.P_mo_169218

open OMA.S_mo_169218 OMA.P_mo_169218 in
theorem OMA.solution : type_of% @OMA.S_mo_169218.main := by
  rw [S3_eq, S4_eq, Set.ncard_coe_finset, Set.ncard_coe_finset]
  exact ⟨rfl, rfl⟩
