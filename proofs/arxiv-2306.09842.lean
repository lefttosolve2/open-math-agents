import OMAStatements.S_arxiv_2306_09842
import Mathlib
open OMA.S_arxiv_2306_09842
open Finset
 theorem OMA.solution : type_of% @OMA.S_arxiv_2306_09842.main := by
  intro R _ ψ φ k n p hp hn
  let f := fun (m d : ℕ) => ψ (m / d) * φ d * (d : R) ^ (k-1)
  let B := φ p * (p : R) ^ (k-1)
  let U := fun (m : ℕ) => ∑ d ∈ m.divisors.filter (fun d => ¬ p ∣ d), f m d
  let V := fun (m : ℕ) => ∑ d ∈ m.divisors.filter (fun d => p ∣ d), f m d
  have split (m : ℕ) : sigma ψ φ k m = V m + U m := (sum_filter_add_sum_filter_not _ _ _).symm
  have mult (m : ℕ) (hm : 0 < m) : V (p*m) = B * sigma ψ φ k m := by
    have he : (p*m).divisors.filter (fun d => p ∣ d) = m.divisors.image (p * ·) := by
      ext d
      simp only [mem_filter, Nat.mem_divisors, mem_image]
      constructor
      · rintro ⟨⟨hd, -⟩, a, rfl⟩
        exact ⟨a, ⟨(Nat.mul_dvd_mul_iff_left hp.pos).mp hd, hm.ne'⟩, rfl⟩
      · rintro ⟨a, ⟨ha, -⟩, rfl⟩
        exact ⟨⟨Nat.mul_dvd_mul_left p ha, (Nat.mul_pos hp.pos hm).ne'⟩, dvd_mul_right _ _⟩
    unfold V
    rw [he, sum_image (fun _ _ _ _ h => Nat.mul_left_cancel hp.pos h)]
    unfold sigma
    rw [mul_sum]
    apply sum_congr rfl
    intro d hd
    dsimp [f,B]
    rw [Nat.mul_div_mul_left _ _ hp.pos, map_mul, Nat.cast_mul, mul_pow]
    ring
  have free : U (p*n) = ψ p * U n := by
    have he : (p*n).divisors.filter (fun d => ¬p ∣ d) = n.divisors.filter (fun d => ¬p ∣ d) := by
      ext d
      simp only [mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hd,-⟩, hx⟩
        exact ⟨⟨(hp.coprime_iff_not_dvd.mpr hx).symm.dvd_of_dvd_mul_right (mul_comm p n ▸ hd), hn.ne'⟩,hx⟩
      · rintro ⟨⟨hd,-⟩,hx⟩
        exact ⟨⟨dvd_mul_of_dvd_right hd _, (Nat.mul_pos hp.pos hn).ne'⟩,hx⟩
    unfold U
    rw [he, mul_sum]
    apply sum_congr rfl
    intro d hd
    dsimp [f]
    rw [Nat.mul_div_assoc _ (Nat.mem_divisors.mp (mem_filter.mp hd).1).1, map_mul]
    ring
  have v : V n = B * (if p ∣ n then sigma ψ φ k (n/p) else 0) := by
    split_ifs with h
    · have hh := Nat.mul_div_cancel' h
      have hpos : 0 < n/p := by by_contra! hz; have := Nat.eq_zero_of_le_zero hz; simp_all
      simpa only [hh] using mult (n/p) hpos
    · have he : n.divisors.filter (fun d => p ∣ d) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro d hd
        exact h (dvd_trans (mem_filter.mp hd).2 (Nat.mem_divisors.mp (mem_filter.mp hd).1).1)
      simp [V, he]
  rw [mul_comm n p, split (p*n), mult n hn, free]
  change B * sigma ψ φ k n + ψ p * U n + _ = (ψ p + B) * sigma ψ φ k n
  rw [split n, v]
  dsimp [B]
  ring