import OMAStatements.S_oeis_a000392

-- Layman's construction, statement by @Heart-galaxy. The previous solution
-- partitions by the exponent of 3. Here the two image operators commute,
-- so the row decomposition propagates without classifying the elements.
open Finset OMA.S_oeis_a000392

private theorem layer (n : ℕ) :
    S (n+2) = (S (n+1)).image (3*·) ∪ (range (n+2)).image (fun i => 2^i) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have e : range (n+3) = range (n+2) ∪ (range (n+2)).image Nat.succ := by
      ext k
      cases k <;> simp <;> omega
    rw [S]
    conv_lhs =>
      lhs
      rw [ih]
    rw [S, e]
    simp only [image_union, image_image, Function.comp_def, pow_succ',
      mul_left_comm (2:ℕ) 3]
    ext x
    simp only [mem_union]
    tauto

private theorem row2 (n : ℕ) : Nat.stirlingSecond (n+1) 2 = ∑ i ∈ range n, 2^i := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.stirlingSecond_succ_succ, Nat.stirlingSecond_one_right, ih, sum_range_succ']
    simp [pow_succ', ← mul_sum, add_comm]

theorem OMA.solution : type_of% @OMA.S_oeis_a000392.main := by
  rintro (_ | n) hn
  · omega
  show Nat.stirlingSecond (n+3) 3 = ∑ x ∈ S (n+1), x
  induction n with
  | zero => decide
  | succ n ih =>
    have d : Disjoint ((S (n+1)).image (3*·)) ((range (n+2)).image (fun i => (2:ℕ)^i)) := by
      simp only [disjoint_left, mem_image]
      rintro _ ⟨a,_,rfl⟩ ⟨i,_,e⟩
      exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow (e.symm ▸ dvd_mul_right 3 a))
    rw [layer, sum_union d, sum_image (fun a _ b _ h => by omega),
      sum_image (fun a _ b _ h => Nat.pow_right_injective (by decide) h), ← mul_sum]
    rw [Nat.stirlingSecond_succ_succ, row2, ih (by omega)]

