import OMAStatements.S_oeis_a309573

namespace OMA.R6A309573

open OMA.S_oeis_a309573

def cc : ℕ → ℕ
  | 0 => 0
  | r + 1 => cc r + (r / 2 + 1)

def CC : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | r + 1 => CC r + (r / 2 + 1) • dir r

def ccF (r : ℕ) : ℕ := ((r + 1) / 2) * (r / 2 + 1)

def CCF (r : ℕ) : ℤ × ℤ :=
  if r % 4 = 0 then (-((r / 4 : ℕ) : ℤ), ((r / 4 : ℕ) : ℤ))
  else if r % 4 = 1 then (((r / 4 : ℕ) : ℤ) + 1, ((r / 4 : ℕ) : ℤ))
  else if r % 4 = 2 then (((r / 4 : ℕ) : ℤ) + 1, -((r / 4 : ℕ) : ℤ) - 1)
  else (-((r / 4 : ℕ) : ℤ) - 1, -((r / 4 : ℕ) : ℤ) - 1)

def P (r t : ℕ) : ℤ × ℤ :=
  ((CCF r).1 + (t : ℤ) * (dir r).1, (CCF r).2 + (t : ℤ) * (dir r).2)

theorem moves_succ (R : ℕ) :
    moves (R + 1) = moves R ++ List.replicate (R / 2 + 1) (dir R) := by
  simp [moves, List.range_succ, List.flatMap_append]

theorem moves_length (R : ℕ) : (moves R).length = cc R := by
  induction R with
  | zero => simp [moves, cc]
  | succ R ih => rw [moves_succ, List.length_append, List.length_replicate, ih]; rfl

theorem moves_sum (R : ℕ) : (moves R).sum = CC R := by
  induction R with
  | zero => simp [moves, CC]; rfl
  | succ R ih => rw [moves_succ, List.sum_append, List.sum_replicate, ih]; rfl

theorem moves_prefix (r e : ℕ) :
    ∃ L, moves (r + 1 + e) = moves r ++ List.replicate (r / 2 + 1) (dir r) ++ L := by
  induction e with
  | zero => exact ⟨[], by simp [moves_succ]⟩
  | succ e ih =>
    obtain ⟨L, hL⟩ := ih
    refine ⟨L ++ List.replicate ((r + 1 + e) / 2 + 1) (dir (r + 1 + e)), ?_⟩
    rw [show r + 1 + (e + 1) = (r + 1 + e) + 1 by omega, moves_succ, hL]
    simp [List.append_assoc]

theorem le_cc (r : ℕ) : r ≤ cc r := by
  induction r with
  | zero => simp [cc]
  | succ r ih => simp only [cc]; omega

theorem pos_run (r t : ℕ) (ht : t ≤ r / 2 + 1) : pos (cc r + t) = CC r + t • dir r := by
  have hle := le_cc r
  obtain ⟨L, hL⟩ := moves_prefix r (2 * (cc r + t) + 2 - (r + 1))
  have hR : r + 1 + (2 * (cc r + t) + 2 - (r + 1)) = 2 * (cc r + t) + 2 := by omega
  rw [hR] at hL
  unfold pos
  rw [hL, List.append_assoc, List.take_append, List.take_of_length_le (by rw [moves_length]; omega),
    moves_length, List.take_append, List.take_replicate]
  have h1 : cc r + t - cc r = t := by omega
  rw [h1, Nat.min_eq_left ht, List.length_replicate, Nat.sub_eq_zero_of_le ht, List.take_zero,
    List.append_nil, List.sum_append, moves_sum, List.sum_replicate]

theorem sum_cc (g : ℕ → ℕ) (R : ℕ) :
    ∑ k ∈ Finset.range (cc R), g k =
      ∑ r ∈ Finset.range R, ∑ t ∈ Finset.range (r / 2 + 1), g (cc r + t) := by
  induction R with
  | zero => simp [cc]
  | succ R ih =>
    rw [Finset.sum_range_succ, ← ih]
    show ∑ k ∈ Finset.range (cc R + (R / 2 + 1)), g k = _
    rw [Finset.sum_range_add]

theorem cc_eq (r : ℕ) : cc r = ccF r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [cc, ih]
    unfold ccF
    obtain ⟨q, hq | hq⟩ : ∃ q, r = 2 * q ∨ r = 2 * q + 1 := ⟨r / 2, by omega⟩
    · subst hq
      have h1 : (2 * q + 1) / 2 = q := by omega
      have h2 : 2 * q / 2 = q := by omega
      have h3 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
      rw [h1, h2, h3]
      ring
    · subst hq
      have h1 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
      have h2 : (2 * q + 1) / 2 = q := by omega
      have h3 : (2 * q + 1 + 1 + 1) / 2 = q + 1 := by omega
      rw [h1, h2, h3]
      ring

theorem CC_eq (r : ℕ) : CC r = CCF r := by
  induction r with
  | zero => simp [CC, CCF]
  | succ r ih =>
    rw [CC, ih]
    rcases (by omega : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3) with h | h | h | h
    · have h' : (r + 1) % 4 = 1 := by omega
      simp only [CCF, dir, h, h', Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd]
      simp only [nsmul_eq_mul]
      push_cast
      constructor <;> omega
    · have h' : (r + 1) % 4 = 2 := by omega
      simp only [CCF, dir, h, h', Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd]
      simp only [nsmul_eq_mul]
      push_cast
      constructor <;> omega
    · have h' : (r + 1) % 4 = 3 := by omega
      simp only [CCF, dir, h, h', Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd]
      simp only [nsmul_eq_mul]
      push_cast
      constructor <;> omega
    · have h' : (r + 1) % 4 = 0 := by omega
      simp only [CCF, dir, h, h', Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd]
      simp only [nsmul_eq_mul]
      push_cast
      constructor <;> omega

theorem pos_P (r t : ℕ) (ht : t ≤ r / 2 + 1) : pos (cc r + t) = P r t := by
  rw [pos_run r t ht, CC_eq]
  simp only [P, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  simp only [nsmul_eq_mul]
  exact ⟨trivial, trivial⟩

theorem a_eq (n R : ℕ) (hR : (2 * n + 1) ^ 2 = ccF R) :
    a n = ∑ r ∈ Finset.range R, ∑ t ∈ Finset.range (r / 2 + 1),
      (if (P r t).1 ^ 2 + (P r t).2 ^ 2 = (n : ℤ) ^ 2 then ccF r + t else 0) := by
  unfold a
  rw [Finset.sum_filter, hR, ← cc_eq, sum_cc]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun t ht => ?_))
  rw [pos_P r t (by have := Finset.mem_range.mp ht; omega), cc_eq]

theorem a5 : a 5 = 912 := by
  rw [a_eq 5 21 (by decide)]
  decide +kernel

theorem a165 : a 165 = 993168 := by
  rw [a_eq 165 661 (by decide)]
  decide +kernel

theorem f876 : Nat.factorization 876 2 = 2 := by
  rw [show (876 : ℕ) = 2 ^ 2 * 219 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
    Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)]

theorem f165 : Nat.factorization 165 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem hA876 : A277699 876 = 993168 := by
  have hy : A065621 876 = 1468 := by
    unfold A065621
    rw [f876]
    decide
  have hs : Nat.size 1468 = 11 :=
    le_antisymm (Nat.size_le.mpr (by norm_num)) (Nat.lt_size.mpr (by norm_num))
  unfold A277699 clmul
  rw [hy, hs]
  decide

theorem hA165 : A277699 165 = 52601 := by
  have hy : A065621 165 = 493 := by
    unfold A065621
    rw [f165]
    decide
  have hs : Nat.size 493 = 9 :=
    le_antisymm (Nat.size_le.mpr (by norm_num)) (Nat.lt_size.mpr (by norm_num))
  unfold A277699 clmul
  rw [hy, hs]
  decide

end OMA.R6A309573

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a309573.main) := by
  intro h
  have h1 := h 165 (by norm_num)
  rw [OMA.R6A309573.a165, OMA.R6A309573.hA165] at h1
  have h2 := h1.mp ⟨876, by norm_num, OMA.R6A309573.hA876⟩
  norm_num at h2

