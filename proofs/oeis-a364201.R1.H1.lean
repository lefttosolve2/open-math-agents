import OMAReductions.R_oeis_a364201_R1

-- Step oeis-a364201.R1.H1: hypothesis H1 of reduction oeis-a364201.R1
-- Credit: @ToshikiShimizu

open OMA.S_oeis_a364201

namespace OMA.P_oeis_a364201_R1_H1

private lemma digits_two_mul_pow (r q : ℕ) (hq : 0 < q) :
    Nat.digits 2 (2 ^ r * q) = List.replicate r 0 ++ Nat.digits 2 q := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hpos : 0 < 2 ^ (r + 1) * q := Nat.mul_pos (pow_pos (by omega) _) hq
    rw [Nat.digits_def' (by omega) hpos]
    have hmod : (2 ^ (r + 1) * q) % 2 = 0 := by
      rw [pow_succ', mul_assoc]
      omega
    have hdiv : (2 ^ (r + 1) * q) / 2 = 2 ^ r * q := by
      rw [pow_succ', mul_assoc]
      omega
    rw [hmod, hdiv, ih, List.replicate_succ]
    rfl

private lemma bin_ends_with_one_zeros (u : ℕ) (hu : 0 < u) :
    ∃ (r : ℕ) (pref : List ℕ), bin u = pref ++ ([1] ++ List.replicate r 0) := by
  obtain ⟨r, q, hq_odd, hu_eq⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hu)
  have hq_pos : 0 < q := by
    obtain ⟨t, rfl⟩ := hq_odd
    omega
  have hq_mod : q % 2 = 1 := Nat.odd_iff.mp hq_odd
  have hdig_q : Nat.digits 2 q = 1 :: Nat.digits 2 (q / 2) := by
    rw [Nat.digits_def' (by omega) hq_pos, hq_mod]
  refine ⟨r, (Nat.digits 2 (q / 2)).reverse, ?_⟩
  unfold bin
  rw [hu_eq, digits_two_mul_pow r q hq_pos, hdig_q]
  simp [List.reverse_append, List.reverse_replicate, List.append_assoc]

private lemma digits_shift_add (t P R : ℕ) (hP : 0 < P) (hR : R < 2 ^ t) :
    ∃ pref : List ℕ, Nat.digits 2 (P * 2 ^ t + R) = pref ++ Nat.digits 2 P := by
  induction t generalizing R with
  | zero =>
    have hR0 : R = 0 := by simp at hR; omega
    exact ⟨[], by simp [hR0]⟩
  | succ t ih =>
    have hpos : 0 < P * 2 ^ (t + 1) + R := by
      have : 0 < P * 2 ^ (t + 1) := Nat.mul_pos hP (pow_pos (by omega) _)
      omega
    rw [Nat.digits_def' (by omega) hpos]
    have hdiv : (P * 2 ^ (t + 1) + R) / 2 = P * 2 ^ t + R / 2 := by
      rw [pow_succ, ← mul_assoc]
      omega
    have hR' : R / 2 < 2 ^ t := by
      rw [pow_succ] at hR
      omega
    obtain ⟨pref, hpref⟩ := ih (R / 2) hR'
    refine ⟨((P * 2 ^ (t + 1) + R) % 2) :: pref, ?_⟩
    rw [hdiv, hpref]
    rfl

private lemma bin_prefix_of_shift_add (t P R : ℕ) (hP : 0 < P) (hR : R < 2 ^ t) :
    ∃ suf : List ℕ, bin (P * 2 ^ t + R) = bin P ++ suf := by
  obtain ⟨pref, hpref⟩ := digits_shift_add t P R hP hR
  refine ⟨pref.reverse, ?_⟩
  unfold bin
  rw [hpref, List.reverse_append]

private lemma digits_add_pow_mul (n x y : ℕ) (hx : x < 2 ^ n) (hy : 0 < y) :
    Nat.digits 2 (x + 2 ^ n * y) =
      Nat.digits 2 x ++ List.replicate (n - (Nat.digits 2 x).length) 0 ++ Nat.digits 2 y := by
  induction n generalizing x with
  | zero =>
    have hx0 : x = 0 := by simp at hx; omega
    simp [hx0]
  | succ n ih =>
    by_cases hx0 : x = 0
    · subst hx0
      simp only [zero_add, Nat.digits_zero, List.length_nil, Nat.sub_zero, List.nil_append]
      exact digits_two_mul_pow (n + 1) y hy
    · have hx_pos : 0 < x := Nat.pos_of_ne_zero hx0
      have hpos : 0 < x + 2 ^ (n + 1) * y := by omega
      rw [Nat.digits_def' (by omega) hpos, Nat.digits_def' (by omega) hx_pos]
      have hmod : (x + 2 ^ (n + 1) * y) % 2 = x % 2 := by
        rw [pow_succ', mul_assoc]
        omega
      have hdiv : (x + 2 ^ (n + 1) * y) / 2 = x / 2 + 2 ^ n * y := by
        rw [pow_succ', mul_assoc]
        omega
      have hx' : x / 2 < 2 ^ n := by
        rw [pow_succ] at hx
        omega
      rw [hmod, hdiv, ih (x / 2) hx']
      simp [List.cons_append]

private lemma digits_length_eq (k P : ℕ) (hk : 1 ≤ k) (hlo : 2 ^ (k - 1) ≤ P) (hhi : P < 2 ^ k) :
    (Nat.digits 2 P).length = k := by
  have hP_ne : P ≠ 0 := by
    have : 0 < 2 ^ (k - 1) := pow_pos (by omega) _
    omega
  rw [Nat.length_digits 2 P (by omega) hP_ne]
  have hlog : Nat.log 2 P = k - 1 := by
    apply le_antisymm
    · have : Nat.log 2 P < k := (Nat.log_lt_iff_lt_pow (by omega) hP_ne).mpr hhi
      omega
    · exact (Nat.le_log_iff_pow_le (by omega) hP_ne).mpr hlo
  omega

private lemma bin_pow_add (r k P : ℕ) (hk : 1 ≤ k) (hlo : 2 ^ (k - 1) ≤ P) (hhi : P < 2 ^ k) :
    bin (2 ^ (r + k) + P) = [1] ++ List.replicate r 0 ++ bin P := by
  have hlen := digits_length_eq k P hk hlo hhi
  have hpow : 2 ^ (r + k) + P = P + 2 ^ k * 2 ^ r := by
    rw [pow_add, mul_comm (2 ^ r) (2 ^ k), add_comm]
  have hdig : Nat.digits 2 (2 ^ (r + k) + P) =
      Nat.digits 2 P ++ List.replicate r 0 ++ [1] := by
    rw [hpow, digits_add_pow_mul k P (2 ^ r) hhi (pow_pos (by omega) r)]
    rw [hlen, Nat.sub_self, List.replicate_zero, List.append_nil]
    have h2r : Nat.digits 2 (2 ^ r) = List.replicate r 0 ++ [1] := by
      have := digits_two_mul_pow r 1 (by omega)
      simpa using this
    rw [h2r, List.append_assoc]
  unfold bin
  rw [hdig]
  simp [List.reverse_append, List.reverse_replicate, List.append_assoc]

private lemma list_mem_le_sum {L : List ℕ} {x : ℕ} (hx : x ∈ L) : x ≤ L.sum := by
  induction L with
  | nil => simp at hx
  | cons a t ih =>
    simp only [List.mem_cons] at hx
    simp only [List.sum_cons]
    rcases hx with rfl | ht
    · omega
    · have := ih ht
      omega

end OMA.P_oeis_a364201_R1_H1

theorem OMA.solution : OMA.R_oeis_a364201_R1.H1 := by
  intro L hL
  rcases L.eq_nil_or_concat with rfl | ⟨L', u, rfl⟩
  · refine ⟨1, by omega, by simp, ?_⟩
    simp
  · rw [List.concat_eq_append] at hL ⊢
    have hu : 0 < u := hL u (by simp)
    obtain ⟨r, pref_u, hbin_u⟩ := OMA.P_oeis_a364201_R1_H1.bin_ends_with_one_zeros u hu
    set L := L' ++ [u]
    set S := L.sum
    have hS_pos : 0 < S := by
      have : u ≤ S := OMA.P_oeis_a364201_R1_H1.list_mem_le_sum (by simp [L])
      omega
    set k := S + 2
    have hk1 : 1 ≤ k := by omega
    have hS_lt_pow : S < 2 ^ (k - 1) := by
      have h1 : S < 2 ^ S := Nat.lt_two_pow_self
      have h2 : 2 ^ S ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hpow_le : 2 ^ (k - 1) ≤ 2 ^ (r + k) := Nat.pow_le_pow_right (by omega) (by omega)
    have hS_lt_rk : S < 2 ^ (r + k) := lt_of_lt_of_le hS_lt_pow hpow_le
    set d := 2 ^ (r + 1) - 1
    have hd_pos : 0 < d := by
      have : 2 ≤ 2 ^ (r + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    set N := 2 ^ (r + k) - S
    set P := N / d
    set R := N % d
    have hdiv_mod : d * P + R = N := Nat.div_add_mod N d
    have hR_lt_d : R < d := Nat.mod_lt N hd_pos
    have hR_lt_pow : R < 2 ^ (r + 1) := by omega
    have hP_lo : 2 ^ (k - 1) ≤ P := by
      rw [Nat.le_div_iff_mul_le hd_pos]
      have hmul : 2 ^ (k - 1) * d = 2 ^ (r + k) - 2 ^ (k - 1) := by
        have h1 : 2 ^ (k - 1) * 2 ^ (r + 1) = 2 ^ (r + k) := by
          rw [← pow_add]
          congr 1
          omega
        have h2 : 2 ^ (k - 1) * (2 ^ (r + 1) - 1) = 2 ^ (k - 1) * 2 ^ (r + 1) - 2 ^ (k - 1) := by
          rw [Nat.mul_sub_left_distrib, mul_one]
        rw [h2, h1]
      dsimp only [N]
      rw [hmul]
      omega
    have hP_hi : P < 2 ^ k := by
      rw [Nat.div_lt_iff_lt_mul hd_pos]
      have hmul : 2 ^ k * d = 2 ^ (r + k) + 2 ^ (r + k) - 2 ^ k := by
        have h1 : 2 ^ k * 2 ^ (r + 1) = 2 ^ (r + k) + 2 ^ (r + k) := by
          rw [← pow_add, show k + (r + 1) = (r + k) + 1 by omega, pow_succ, mul_two]
        have h2 : 2 ^ k * (2 ^ (r + 1) - 1) = 2 ^ k * 2 ^ (r + 1) - 2 ^ k := by
          rw [Nat.mul_sub_left_distrib, mul_one]
        rw [h2, h1]
      have hk_le_rk : 2 ^ k ≤ 2 ^ (r + k) := Nat.pow_le_pow_right (by omega) (by omega)
      dsimp only [N]
      rw [hmul]
      omega
    have hP_pos : 0 < P := lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le hS_lt_pow hP_lo)
    set m := P * 2 ^ (r + 1) + R
    have hS_lt_m : S < m := by
      have h2 : 2 ≤ 2 ^ (r + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hP2 : P ≤ P * 2 ^ (r + 1) := Nat.le_mul_of_pos_right P (by omega)
      omega
    have hm_not_mem : m ∉ L := by
      intro hm
      have := OMA.P_oeis_a364201_R1_H1.list_mem_le_sum hm
      omega
    have hSm : S + m = 2 ^ (r + k) + P := by
      have hmul : P * 2 ^ (r + 1) = d * P + P := by
        have h1 : 2 ^ (r + 1) = d + 1 := by omega
        rw [h1, mul_add, mul_one, mul_comm P d]
      dsimp only [m]
      rw [hmul]
      omega
    obtain ⟨suf, hsuf⟩ := OMA.P_oeis_a364201_R1_H1.bin_prefix_of_shift_add (r + 1) P R hP_pos hR_lt_pow
    have hbin_Sm : bin (S + m) = [1] ++ List.replicate r 0 ++ bin P := by
      rw [hSm]
      exact OMA.P_oeis_a364201_R1_H1.bin_pow_add r k P hk1 hP_lo hP_hi
    refine ⟨m, by omega, hm_not_mem, ?_⟩
    refine ⟨L'.flatMap bin ++ pref_u, suf, ?_⟩
    have hflat : (L ++ [m]).flatMap bin = L'.flatMap bin ++ bin u ++ bin m := by
      simp [L, List.flatMap_append, List.append_assoc]
    rw [hflat, hbin_u, hsuf, hbin_Sm]
    simp [List.append_assoc]
