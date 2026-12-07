import OMAReductions.R_oeis_a330073_R1_H2_R1

/-! Affine descent certificates for the listed residue classes modulo 3125.
A nonzero residue modulo five allows two consecutive iterations to be combined. -/

open OMA.S_oeis_a330073

private def falls (r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, a, b => decide (a ≤ 3125 ∧ b < r)
  | t + 1, a, b =>
    if a ≤ 3125 ∧ b < r then true else
    if a % 5 = 0 then
      if b % 5 = 0 then falls r t (a / 5) (b / 5)
      else falls r t (a / 5 + a) (b / 5 + b + 1)
    else false

private theorem descent (r q t a b : ℕ) (h : falls r t a b = true) :
    ∃ k : ℕ, (f^[k]) (a * q + b) < 3125 * q + r := by
  have done (c d : ℕ) (hd : c ≤ 3125 ∧ d < r) :
      ∃ k : ℕ, (f^[k]) (c * q + d) < 3125 * q + r :=
    ⟨0, Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q hd.1) hd.2⟩
  induction t generalizing a b with
  | zero => exact done a b (of_decide_eq_true h)
  | succ t ih =>
    rw [falls] at h
    split at h
    · exact done a b (by assumption)
    split at h
    · rename_i ha
      have ha' : a * q = 5 * ((a / 5) * q) := by
        rw [← Nat.mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ha)]
      have hm : (a * q + b) % 5 = b % 5 := by rw [ha']; omega
      have hd : (a * q + b) / 5 = a / 5 * q + b / 5 := by rw [ha']; omega
      split at h
      · rename_i hb
        obtain ⟨k,hk⟩ := ih _ _ h
        refine ⟨k+1, ?_⟩
        rw [Function.iterate_succ_apply, show f (a*q+b) = a/5*q+b/5 by
          simp only [f, hm, hb, if_true, hd]]
        exact hk
      · rename_i hb
        obtain ⟨k,hk⟩ := ih _ _ h
        have jump : f (f (a*q+b)) = (a/5+a)*q + (b/5+b+1) := by
          simp only [f, hm, hb, if_false, hd, Nat.mul_mod_right, if_true,
            Nat.mul_div_cancel_left _ (by decide : 0 < 5)]
          ring
        refine ⟨k+1+1, ?_⟩
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, jump]
        exact hk
    · contradiction

theorem OMA.solution : OMA.R_oeis_a330073_R1_H2_R1.H1 := by
  intro y _ _ hy
  have check : ([2, 22, 42, 47, 57, 77, 97, 132, 167, 177, 182, 247, 252, 297, 317, 332, 352, 372, 382, 392, 407, 427, 442, 452, 457, 522, 592, 627, 642, 647, 657, 667, 682, 702, 717, 722, 727, 757, 797, 847, 917, 922, 927, 932, 942, 957, 977, 997, 1002, 1017, 1032, 1052, 1122, 1132, 1192, 1202, 1207, 1217, 1252, 1272, 1292, 1307, 1327, 1347, 1382, 1392, 1397, 1407, 1467, 1477, 1547, 1567, 1582, 1597, 1602, 1622, 1642, 1657, 1667, 1672, 1677, 1682, 1752, 1802, 1842, 1872, 1877, 1882, 1897, 1917, 1932, 1942, 1952, 1957, 1972, 2007, 2077, 2142, 2147, 2157, 2172, 2192, 2207, 2217, 2227, 2247, 2267, 2282, 2302, 2347, 2352, 2417, 2422, 2432, 2467, 2502, 2522, 2542, 2552, 2557, 2577, 2597, 2622, 2627, 2632, 2692, 2707, 2757, 2797, 2817, 2827, 2832, 2852, 2872, 2892, 2897, 2907, 2927, 2967, 3017, 3032, 3092, 3097, 3102] : List ℕ).all (fun r => falls r 5 3125 r) = true := by
    decide +kernel
  have h := List.all_eq_true.mp check _ hy
  obtain ⟨k, hk⟩ := descent (y % 3125) (y / 3125) 5 3125 _ h
  rw [Nat.div_add_mod] at hk
  exact ⟨k,hk⟩
