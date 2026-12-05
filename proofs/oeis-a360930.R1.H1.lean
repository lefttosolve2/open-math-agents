import OMAReductions.R_oeis_a360930_R1

def OMA.hasFac (m : ℕ) : Bool := (List.range' 2 880).any fun d => m % d == 0 && decide (d < m)

theorem OMA.not_prime_of_hasFac {m : ℕ} (h : OMA.hasFac m = true) : ¬ m.Prime := by
  unfold OMA.hasFac at h
  rw [List.any_eq_true] at h
  obtain ⟨d, hd, h⟩ := h
  rw [List.mem_range'_1] at hd
  rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  intro hm
  rcases (Nat.dvd_prime hm).1 (Nat.dvd_of_mod_eq_zero h.1) with e | e <;> omega

set_option maxRecDepth 100000 in
theorem OMA.boundary_table :
    ((List.range' 2 878).all fun q => OMA.hasFac q || OMA.hasFac (772277 - q * (q - 1))) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a360930_R1.H1 := by
  constructor
  · rintro ⟨p, q, hp, hq, h⟩
    have hq2 := hq.two_le
    have hp2 := hp.two_le
    have hq880 : q < 880 := by
      by_contra hc
      have : 880 * 879 ≤ q * (q - 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    have t := List.all_eq_true.1 OMA.boundary_table q (by rw [List.mem_range'_1]; omega)
    rw [Bool.or_eq_true] at t
    rcases t with t | t
    · exact OMA.not_prime_of_hasFac t hq
    · have e : 772277 - q * (q - 1) = p := by omega
      rw [e] at t
      exact OMA.not_prime_of_hasFac t hp
  · intro n hn h1 h2
    have : n = 772279 ∨ n = 772281 ∨ n = 772283 ∨ n = 772285 ∨ n = 772287 ∨ n = 772289 ∨
        n = 772291 ∨ n = 772293 ∨ n = 772295 ∨ n = 772297 ∨ n = 772299 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨772273, 3, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨772279, 2, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨772127, 13, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨772279, 3, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨771781, 23, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨771359, 31, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨772181, 11, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨772273, 5, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨772139, 13, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨770657, 41, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨772297, 2, by norm_num, by norm_num, by norm_num⟩
