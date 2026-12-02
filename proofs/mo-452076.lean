import OMAStatements.S_mo_452076
import Mathlib

open ArithmeticFunction in
theorem OMA.S_mo_452076.inner_aux (n d : ℕ) (hd : d ∈ n.divisors) :
    ∑ k ∈ Finset.Icc 1 n, (if d ∣ k then (d : ℚ) / k else 0) = OMA.S_mo_452076.H (n / d) := by
  have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hn : n ≠ 0 := (Nat.mem_divisors.mp hd).2
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  rw [← Finset.sum_filter]
  have himg : (Finset.Icc 1 n).filter (fun k => d ∣ k) =
      (Finset.Icc 1 (n / d)).image (fun j => d * j) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨j, rfl⟩⟩
      refine ⟨j, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos j with h | h
        · subst h; simp at h1
        · exact h
      · exact (Nat.le_div_iff_mul_le hd0).2 (by rw [mul_comm]; exact h2)
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, dvd_mul_right _ _⟩
      · exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hd0.ne' (by omega))
      · have := (Nat.le_div_iff_mul_le hd0).1 h2
        rw [mul_comm]; exact this
  rw [himg, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hd0 h)]
  unfold OMA.S_mo_452076.H
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj0 : (j : ℚ) ≠ 0 := by
    have := (Finset.mem_Icc.mp hj).1
    exact_mod_cast (show j ≠ 0 by omega)
  have hd0' : (d : ℚ) ≠ 0 := by exact_mod_cast hd0.ne'
  push_cast
  field_simp

open ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_mo_452076.main := by
  intro n hn
  have hR : ∀ k ∈ Finset.Icc 1 n, (OMA.S_mo_452076.a (Nat.gcd n k) : ℚ) / k =
      ∑ d ∈ n.divisors, (moebius d : ℚ) * (if d ∣ k then (d : ℚ) / k else 0) := by
    intro k hk
    have hk1 := (Finset.mem_Icc.mp hk).1
    unfold OMA.S_mo_452076.a
    have hdiv : (Nat.gcd n k).divisors = n.divisors.filter (fun d => d ∣ k) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega⟩, h2⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨⟨h1, h3⟩, ?_⟩
        exact (Nat.gcd_pos_of_pos_left k (by omega)).ne'
    rw [hdiv, Finset.sum_filter]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← Finset.mul_sum, OMA.S_mo_452076.inner_aux n d hd]
