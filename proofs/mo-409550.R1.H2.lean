import OMAReductions.R_mo_409550_R1

open Finset Real

/-!
Group the near hits by the quotient of their index by q, and by
z = p x − q m, where p/q is the approximation and m is the nearest
integer to x/(2π) − 1/4. The first label has at most 3N/q possibilities.
The second lies in an interval of length 2qδ + 4. Together they determine
the index because p is invertible modulo q.
-/

private lemma separate (r : ℚ) (x y : ℕ) (a b : ℤ)
    (hj : x / r.den = y / r.den)
    (hz : (x:ℤ) * r.num - r.den * a = (y:ℤ) * r.num - r.den * b) : x = y := by
  obtain ⟨u,v,h⟩ := r.isCoprime_num_den
  have hm : x ≡ y [MOD r.den] := by
    rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
    refine ⟨u * (b-a) + v * (y-x), ?_⟩
    linear_combination ((x:ℤ)-y) * h - u * hz
  have h := Nat.div_add_mod x r.den
  rw [hj, show x % r.den = y % r.den from hm, Nat.div_add_mod] at h
  exact h.symm

private lemma window (u t : ℝ) (ht : 0 ≤ t) :
    ((Icc ⌈u-t⌉ ⌊u+t⌋).card:ℝ) ≤ 2*t+1 := by
  by_cases h : ⌈u-t⌉ ≤ ⌊u+t⌋ + 1
  · have he : ((Icc ⌈u-t⌉ ⌊u+t⌋).card:ℝ) =
        (⌊u+t⌋:ℝ)+1-⌈u-t⌉ := by exact_mod_cast Int.card_Icc_of_le _ _ h
    rw [he]
    linarith [Int.floor_le (u+t), Int.le_ceil (u-t)]
  · rw [Int.card_Icc, Int.toNat_eq_zero.mpr (by omega), Nat.cast_zero]
    positivity

theorem OMA.solution : OMA.R_mo_409550_R1.H2 := by
  intro N r δ hN hq hd he
  let q := r.den
  let α := (2 * π)⁻¹
  let m (n : ℕ) := round (((n+1:ℕ):ℝ)*α - 1/4)
  let S := (Ico (N-1) (2*N-1)).filter fun n =>
    |((n+1:ℕ):ℝ)*α - 1/4 - m n| ≤ δ
  let z (n : ℕ) := ((n+1:ℕ):ℤ) * r.num - (q:ℤ) * m n
  let u : ℝ := q / 4
  let t : ℝ := q*δ+2
  let J := range (2*N/q+1)
  let Z := Icc ⌈u-t⌉ ⌊u+t⌋
  have hp : (0:ℝ) < q := by unfold q; exact_mod_cast r.pos
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hs : S.card ≤ (J ×ˢ Z).card := by
    refine card_le_card_of_injOn (fun n => ((n+1)/q, z n)) ?_ ?_
    · intro n hn
      obtain ⟨hi,hn'⟩ := mem_filter.mp hn
      have hx : n+1 ≤ 2*N := by have := (mem_Ico.mp hi).2; omega
      refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hx)), ?_⟩
      apply mem_Icc.mpr
      change ⌈u-t⌉ ≤ z n ∧ z n ≤ ⌊u+t⌋
      rw [Int.ceil_le, Int.le_floor]
      have h₁ : |(q:ℝ) * (((n+1:ℕ):ℝ)*α - 1/4 - m n)| ≤ (q:ℝ)*δ := by
        rw [abs_mul, abs_of_pos hp]
        exact mul_le_mul_of_nonneg_left hn' hp.le
      have h₂ : |((n+1:ℕ):ℝ) * ((q:ℝ)*α - r.num)| ≤ 2 := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ ((n+1:ℕ):ℝ))).trans ?_
        rw [← mul_div_assoc, mul_one, div_le_iff₀ hN']
        exact_mod_cast hx
      have hz : (z n:ℝ) = ((n+1:ℕ):ℝ)*r.num - q*m n := by unfold z; push_cast; rfl
      rw [abs_le] at h₁ h₂
      rw [hz]
      unfold u t
      constructor <;> linarith
    · intro i _ j _ hij
      obtain ⟨ha,hb⟩ := Prod.mk.inj hij
      exact Nat.succ.inj (separate r _ _ (m i) (m j) ha hb)
  have hj : (J.card:ℝ) ≤ 3 * ((N:ℝ) / q) := by
    unfold J
    rw [card_range, Nat.cast_add, Nat.cast_one]
    have h₁ : ((2*N/q:ℕ):ℝ) ≤ 2 * ((N:ℝ) / q) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using
        (Nat.cast_div_le (m := 2*N) (n := q) (α := ℝ))
    have h₂ : (1:ℝ) ≤ N / (q:ℝ) := by
      rw [le_div_iff₀ hp, one_mul]
      exact_mod_cast hq
    linarith
  have hz : (Z.card:ℝ) ≤ 2*t+1 := window u t (by unfold t; positivity)
  rw [card_product] at hs
  change (S.card:ℝ) ≤ 24*((N:ℝ)*δ+N/(q:ℝ))
  refine (show (S.card:ℝ) ≤ J.card * (Z.card:ℝ) by exact_mod_cast hs).trans ?_
  refine (mul_le_mul hj hz (by positivity) (by positivity)).trans ?_
  unfold t
  field_simp
  nlinarith [mul_nonneg (mul_nonneg hN'.le hp.le) hd]
