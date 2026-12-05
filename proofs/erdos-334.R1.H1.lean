import OMAReductions.R_erdos_334_R1

private lemma isSmooth_of_le {s m : ℕ} (hm : 0 < m) (hms : m ≤ s) :
    OMA.S_erdos_334.IsSmooth s m := by
  intro p _ hdvd
  exact (Nat.le_of_dvd hm hdvd).trans hms

private lemma isSmooth_mul {s a b : ℕ}
    (ha : OMA.S_erdos_334.IsSmooth s a) (hb : OMA.S_erdos_334.IsSmooth s b) :
    OMA.S_erdos_334.IsSmooth s (a * b) := by
  intro p hp hdvd
  rcases hp.dvd_mul.mp hdvd with h | h
  · exact ha p hp h
  · exact hb p hp h

private lemma isSmooth_even {s m : ℕ} (hm : 0 < m) (hs2 : 2 ≤ s) (heven : m % 2 = 0)
    (hle : m ≤ 2 * s) : OMA.S_erdos_334.IsSmooth s m := by
  have h2m : m = 2 * (m / 2) := by omega
  rw [h2m]
  exact isSmooth_mul (isSmooth_of_le (by omega) hs2) (isSmooth_of_le (by omega) (by omega))

theorem OMA.solution : OMA.R_erdos_334_R1.H1 := by
  refine Filter.eventually_atTop.mpr ⟨49, fun n hn => ?_⟩
  set s := Nat.sqrt n
  have hs7 : 7 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hs_sq : s * s ≤ n := Nat.sqrt_le n
  have hn_lt : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
  have hbound : OMA.S_erdos_334.bestSmoothBound n ≤ s := by
    apply Nat.sInf_le
    set t := n - s * s
    have ht_le : t ≤ 2 * s := by
      have : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by ring
      omega
    have hst : s * s + t = n := by omega
    by_cases ht0 : t = 0
    · refine ⟨s * (s - 1), s, ?_, ?_, isSmooth_of_le (by omega) le_rfl⟩
      · have : s * (s - 1) + s = s * s := by
          cases hsc : s with
          | zero => omega
          | succ k => simp [Nat.mul_succ]
        omega
      · exact isSmooth_mul (isSmooth_of_le (by omega) le_rfl)
          (isSmooth_of_le (by omega) (by omega))
    · by_cases hts : t ≤ s
      · refine ⟨s * s, t, hst,
          isSmooth_mul (isSmooth_of_le (by omega) le_rfl) (isSmooth_of_le (by omega) le_rfl),
          isSmooth_of_le (by omega) hts⟩
      · by_cases hteven : t % 2 = 0
        · refine ⟨s * s, t, hst,
            isSmooth_mul (isSmooth_of_le (by omega) le_rfl) (isSmooth_of_le (by omega) le_rfl),
            isSmooth_even (by omega) (by omega) hteven ht_le⟩
        · by_cases hsodd : s % 2 = 1
          · refine ⟨s * (s + 1), t - s, ?_, ?_, isSmooth_of_le (by omega) (by omega)⟩
            · have : s * (s + 1) = s * s + s := by ring
              omega
            · exact isSmooth_mul (isSmooth_of_le (by omega) le_rfl)
                (isSmooth_even (by omega) (by omega) (by omega) (by omega))
          · by_cases htop : t = 2 * s - 1
            · refine ⟨(s - 2) * (s + 4), 7, ?_, ?_, isSmooth_of_le (by omega) hs7⟩
              · have hmul : (s - 2) * (s + 4) + 8 = s * s + 2 * s := by
                  zify [show 2 ≤ s by omega]
                  ring
                omega
              · exact isSmooth_mul (isSmooth_of_le (by omega) (by omega))
                  (isSmooth_even (by omega) (by omega) (by omega) (by omega))
            · refine ⟨(s - 1) * (s + 2), t - s + 2, ?_, ?_, isSmooth_of_le (by omega) (by omega)⟩
              · have hmul : (s - 1) * (s + 2) + 2 = s * s + s := by
                  zify [show 1 ≤ s by omega]
                  ring
                omega
              · exact isSmooth_mul (isSmooth_of_le (by omega) (by omega))
                  (isSmooth_even (by omega) (by omega) (by omega) (by omega))
  calc (OMA.S_erdos_334.bestSmoothBound n) ^ 2
      ≤ s ^ 2 := Nat.pow_le_pow_left hbound 2
    _ = s * s := sq s
    _ ≤ n := hs_sq
