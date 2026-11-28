import OMAStatements.S_oeis_a238208

namespace OMA.P238208

open OMA.S_oeis_a238208

private def stair : ℕ → ℕ
  | 0 => 0
  | r+1 => stair r + r

private def minimum (r p : ℕ) : ℕ := r*p + stair r

private def gaps : ℕ → ℕ → ℤ
  | 0, n => if n=0 then 1 else 0
  | r+1, n => ∑ j ∈ Finset.range (n+1),
    if (r+1)*j ≤ n then gaps r (n-(r+1)*j) else 0

private theorem cost_shift (r p j : ℕ) :
    minimum (r+1) p + (r+1)*j = (p+j) + minimum r (p+j+1) := by
  simp only [minimum, stair]
  ring

private theorem tail_count (r p n : ℕ) :
    tails r p n = if minimum r p ≤ n then gaps r (n-minimum r p) else 0 := by
  induction r generalizing p n with
  | zero => simp [tails, minimum, stair, gaps]
  | succ r ih =>
    rw [tails]
    by_cases hc : minimum (r+1) p ≤ n
    · rw [if_pos hc, gaps]
      let q := n - minimum (r+1) p
      let g : ℕ → ℤ := fun j => if (r+1)*j ≤ q then gaps r (q-(r+1)*j) else 0
      change _ = ∑ j ∈ Finset.range (q+1), g j
      calc
        _ = ∑ j ∈ Finset.range (n+1), g j := by
          apply Finset.sum_congr rfl
          intro j hj
          have hs := cost_shift r p j
          dsimp [g,q]
          by_cases hjp : p+j ≤ n
          · rw [if_pos hjp, ih]
            by_cases hl : minimum r (p+j+1) ≤ n-(p+j)
            · rw [if_pos hl, if_pos (show (r+1)*j ≤ n-minimum (r+1) p by omega),
                show n-(p+j)-minimum r (p+j+1) = n-minimum (r+1) p-(r+1)*j by omega]
            · rw [if_neg hl, if_neg (show ¬ (r+1)*j ≤ n-minimum (r+1) p by omega)]
          · rw [if_neg hjp, if_neg (show ¬ (r+1)*j ≤ n-minimum (r+1) p by omega)]
        _ = _ := by
          symm
          apply Finset.sum_subset (Finset.range_mono (by dsimp [q]; omega))
          intro j hj hjq
          have hq := (Finset.mem_range.not.mp hjq)
          have hjle := Nat.le_mul_of_pos_left j (show 0 < r+1 by omega)
          simp [g, show ¬ (r+1)*j ≤ q by omega]
    · rw [if_neg hc]
      apply Finset.sum_eq_zero
      intro j hj
      have hs := cost_shift r p j
      by_cases hjp : p+j ≤ n
      · rw [if_pos hjp, ih, if_neg (show ¬ minimum r (p+j+1) ≤ n-(p+j) by omega)]
      · rw [if_neg hjp]

private theorem multiples_sum (w n : ℕ) (hw : 0 < w) (f : ℕ → ℤ) :
    (∑ j ∈ Finset.range (n+1), if w*j ≤ n then f (w*j) else 0) =
    ∑ d ∈ Finset.range (n+1), if w ∣ d then f d else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun j => w*j) (fun d => d/w) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    have h := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), dvd_mul_right w j⟩
  · intro d hd
    obtain ⟨hmem,hdiv⟩ := Finset.mem_filter.mp hd
    have hlt := Finset.mem_range.mp hmem
    have hle := Nat.div_le_self d w
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rw [Nat.mul_div_cancel' hdiv]; omega⟩
  · intro j hj
    exact Nat.mul_div_cancel_left j hw
  · intro d hd
    exact Nat.mul_div_cancel' (Finset.mem_filter.mp hd).2
  · intro j hj
    rfl

open PowerSeries in
private theorem factors_coeff (r n : ℕ) : coeff n (factors r) = gaps r n := by
  induction r generalizing n with
  | zero => simp [factors, gaps, coeff_one]
  | succ r ih =>
    rw [factors, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (geometric (r+1)) * coeff j (factors r))]
    simp only [geometric, coeff_mk, ih]
    rw [gaps, multiples_sum (r+1) n (by omega) (fun d => gaps r (n-d))]
    apply Finset.sum_congr rfl
    intro d hd
    split <;> simp_all

open PowerSeries in
private theorem geometric_inverse (w : ℕ) (hw : 0 < w) :
    geometric w * (1-X^w) = 1 := by
  rw [mul_sub, mul_one]
  ext n
  simp only [map_sub, geometric, coeff_mk, coeff_mul_X_pow', coeff_one]
  by_cases h : w ≤ n
  · obtain ⟨d,rfl⟩ : ∃ d, n=d+w := ⟨n-w,by omega⟩
    simp [h, ne_of_gt hw]
  · by_cases hn : n=0
    · simp [hn, ne_of_gt hw]
    · have hnd : ¬ w ∣ n := by intro hd; exact h (Nat.le_of_dvd (by omega) hd)
      simp [h,hn,hnd]

private theorem total_minimum (k : ℕ) : 1+minimum (2*k) 2 = (k+1)*(2*k+1) := by
  unfold minimum
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega, stair, stair]
    nlinarith

private theorem controls :
    [a 0,a 1,a 2,a 3,a 4,a 5,a 6,a 7,a 8,a 9,a 10] = [0,1,0,0,0,0,1,1,2,2,3] := by
  decide

open PowerSeries in
theorem solution : type_of% @OMA.S_oeis_a238208.main := by
  intro n
  by_cases hn : n=0
  · subst n
    simp [a, coeff_mul_X_pow']
  · rw [a, if_neg hn]
    apply Finset.sum_congr rfl
    intro k hk
    rw [tail_count, coeff_mul_X_pow']
    have hmin := total_minimum k
    by_cases h : minimum (2*k) 2 ≤ n-1
    · rw [if_pos h, if_pos (show (k+1)*(2*k+1) ≤ n by omega), factors_coeff,
        show n-1-minimum (2*k) 2 = n-(k+1)*(2*k+1) by omega]
    · rw [if_neg h, if_neg (show ¬ (k+1)*(2*k+1) ≤ n by omega)]

end OMA.P238208

theorem OMA.solution : type_of% @OMA.S_oeis_a238208.main := OMA.P238208.solution
