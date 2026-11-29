import OMAStatements.S_arxiv_1812_02032

namespace OMA.P_arxiv_1812_02032

theorem choose_eq_ite (j x y : ℕ) (hx : x ≤ j) (hy : y ≤ j) :
    x.choose y * (j - x).choose (j - y) = if x = y then 1 else 0 := by
  rcases lt_trichotomy x y with h | rfl | h
  · rw [Nat.choose_eq_zero_of_lt h, zero_mul, if_neg (ne_of_lt h)]
  · simp
  · rw [Nat.choose_eq_zero_of_lt (show j - x < j - y by omega), mul_zero, if_neg (ne_of_gt h)]

/-- Lucas's theorem in base `p ^ r`. -/
theorem lucas_q (p r A B C D : ℕ) [hp : Fact p.Prime] (hB : B < p ^ r) (hD : D < p ^ r) :
    ((A * p ^ r + B).choose (C * p ^ r + D) : ZMod p) =
      (A.choose C : ZMod p) * (B.choose D : ZMod p) := by
  have hp0 : 0 < p := hp.out.pos
  have hq0 : 0 < p ^ r := pow_pos hp0 r
  have h1 := Choose.choose_modEq_choose_mul_prod_range_choose (n := A * p ^ r + B)
    (k := C * p ^ r + D) (p := p) r
  have h2 := Choose.choose_modEq_prod_range_choose (p := p) hB hD
  have hdiv : ∀ X Y : ℕ, Y < p ^ r → (X * p ^ r + Y) / p ^ r = X := by
    intro X Y hY
    rw [add_comm, Nat.add_mul_div_right _ _ hq0, Nat.div_eq_of_lt hY, zero_add]
  have hdig : ∀ X Y i : ℕ, i < r → (X * p ^ r + Y) / p ^ i % p = Y / p ^ i % p := by
    intro X Y i hi
    have hpow : p ^ r = p ^ i * (p * p ^ (r - i - 1)) := by
      rw [← pow_succ', ← pow_add]
      congr 1
      omega
    have : X * p ^ r + Y = Y + p ^ i * (p * (X * p ^ (r - i - 1))) := by
      rw [hpow]
      ring
    rw [this, Nat.add_mul_div_left _ _ (pow_pos hp0 i), Nat.add_mul_mod_self_left]
  have e1 := (ZMod.intCast_eq_intCast_iff _ _ p).2 h1
  have e2 := (ZMod.intCast_eq_intCast_iff _ _ p).2 h2
  push_cast at e1 e2
  rw [e1, hdiv A B hB, hdiv C D hD, e2]
  congr 1
  refine Finset.prod_congr rfl (fun i hi => ?_)
  rw [hdig A B i (Finset.mem_range.1 hi), hdig C D i (Finset.mem_range.1 hi)]

theorem key (p r j x y : ℕ) [hp : Fact p.Prime] (hr : 1 ≤ r) (hj : j ≤ p ^ r - 2)
    (hx : x ≤ j) (hy : y ≤ j) :
    ((j + x * (p ^ r - 1)).choose (j + y * (p ^ r - 1)) : ZMod p) = if x = y then 1 else 0 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hq : 2 ≤ p ^ r :=
    le_trans hp2 (le_trans (pow_one p).symm.le (Nat.pow_le_pow_right (by omega) hr))
  have ex : ∀ z, z ≤ j → j + z * (p ^ r - 1) = z * p ^ r + (j - z) := by
    intro z hz
    have h1 : z * (p ^ r - 1) = z * p ^ r - z := Nat.mul_sub_one z (p ^ r)
    have h2 : z ≤ z * p ^ r := Nat.le_mul_of_pos_right z (by omega)
    omega
  rw [ex x hx, ex y hy, lucas_q p r x (j - x) y (j - y) (by omega) (by omega),
    ← Nat.cast_mul, choose_eq_ite j x y hx hy]
  split_ifs <;> simp

end OMA.P_arxiv_1812_02032

open OMA.P_arxiv_1812_02032 OMA.S_arxiv_1812_02032 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1812_02032.main := by
  intro p r j n hp hr hj hn
  have : Fact p.Prime := ⟨hp⟩
  ext a b
  have ha := a.2
  have hb := b.2
  simp only [M, Matrix.of_apply]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, key p r j (n - (a + 1)) a hr hj (by omega) (by omega)]
    by_cases h : (a : ℕ) + a + 1 = n
    · rw [if_pos (by omega), if_pos h, mul_one]
    · rw [if_neg (by omega), if_neg h, mul_zero]
  · have hab' : (a : ℕ) ≠ b := fun h => hab (Fin.ext h)
    rw [if_neg hab, key p r j (n - (a + 1)) (n - (b + 1)) hr hj (by omega) (by omega),
      key p r j (n - (a + 1)) b hr hj (by omega) (by omega), if_neg (by omega)]
    by_cases h : (a : ℕ) + b + 1 = n
    · rw [if_pos (by omega), if_pos h]
      ring
    · rw [if_neg (by omega), if_neg h]
      ring
