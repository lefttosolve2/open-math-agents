import OMAStatements.S_mo_182268

open OMA.S_mo_182268

theorem OMA.solution : type_of% @OMA.S_mo_182268.main := by
  intro d a Q N K hQ hN hK hKQ
  dsimp only
  let M : ℤ := (N + 1) * Q
  let T : ℤ := 2 * K - 1
  have hM : M = (N + 1) * Q := rfl
  have hTpos : 0 < T := by
    dsimp [T]
    omega
  have hTltQ : T < Q := by
    dsimp [T]
    omega
  have hMpos : 0 < M := by
    rw [hM]
    exact mul_pos (by omega) hQ
  have h2M : 0 ≤ 2 * M := mul_nonneg (by norm_num) hMpos.le
  have hNQM : N * Q < M := by
    rw [hM]
    nlinarith
  change usual a Q N K ↔
    weak (Fin.cons (2 * Q - T) (fun i => 2 * M * a i))
      (2 * Q * M) (M + N) T
  constructor
  · rintro ⟨w, hw1, hwN, ha⟩
    have hwpos : 0 < w := by omega
    have hQwpos : 0 < Q * w := mul_pos hQ hwpos
    have hQwM : Q * w < M := by
      calc
        Q * w ≤ Q * N := mul_le_mul_of_nonneg_left hwN hQ.le
        _ = N * Q := by ring
        _ < M := hNQM
    have hQwTol : Q * w < (M + w) * T := by
      have hTone : 1 ≤ T := by omega
      have hle : M ≤ (M + w) * T := by
        calc
          M ≤ M + w := by omega
          _ = (M + w) * 1 := by ring
          _ ≤ (M + w) * T :=
            mul_le_mul_of_nonneg_left hTone (by omega)
      linarith
    refine ⟨M + w, by omega, by omega, ?_⟩
    intro i
    refine Fin.cases ?_ ?_ i
    · refine ⟨1, ?_⟩
      simp only [Fin.cons_zero, mul_one]
      have hzero :
          (M + w) * (2 * Q - T) - 2 * Q * M =
            2 * (Q * w) - (M + w) * T := by
        ring
      rw [hzero, abs_lt]
      constructor <;> nlinarith [hQwpos, hQwTol]
    · intro j
      rcases ha j with ⟨n, hn⟩
      refine ⟨(N + 1) * a j + n, ?_⟩
      simp only [Fin.cons_succ]
      have hfactor :
          (M + w) * (2 * M * a j) -
              (2 * Q * M) * ((N + 1) * a j + n) =
            2 * M * (w * a j - Q * n) := by
        rw [hM]
        ring
      have hnle : |w * a j - Q * n| ≤ K - 1 := by omega
      have hfinal : 2 * M * (K - 1) < (M + w) * T := by
        have hwT : 0 < w * T := mul_pos hwpos hTpos
        dsimp [T] at hwT ⊢
        nlinarith
      rw [hfactor, abs_mul, abs_of_nonneg h2M]
      exact lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left hnle h2M) hfinal
  · rintro ⟨W, hW1, hWN, hWa⟩
    have hWpos : 0 < W := by omega
    rcases hWa 0 with ⟨n0, hn0⟩
    simp only [Fin.cons_zero] at hn0
    rcases abs_lt.mp hn0 with ⟨hn0lower, hn0upper⟩
    have h2Q : 0 < 2 * Q := mul_pos (by norm_num) hQ
    have hMn0W : M * n0 < W := by
      have hmul : 2 * Q * (M * n0) < 2 * Q * W := by
        nlinarith [hn0lower]
      by_contra h
      have hle : W ≤ M * n0 := by omega
      have hcontra : 2 * Q * W ≤ 2 * Q * (M * n0) :=
        mul_le_mul_of_nonneg_left hle h2Q.le
      linarith
    have hQTpos : 0 < Q - T := sub_pos.mpr hTltQ
    have hWQ : 0 < W * (Q - T) := mul_pos hWpos hQTpos
    have hmid : W * (Q - T) < Q * M * n0 := by
      nlinarith [hn0upper]
    have hQMn0 : 0 < Q * M * n0 := hWQ.trans hmid
    have hn0pos : 0 < n0 := by
      by_contra h
      have hn0le : n0 ≤ 0 := by omega
      have hnonpos : Q * M * n0 ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg hQ.le hMpos.le) hn0le
      omega
    have hMle : M ≤ M * n0 := by
      calc
        M = M * 1 := by ring
        _ ≤ M * n0 :=
          mul_le_mul_of_nonneg_left (by omega) hMpos.le
    have hMW : M < W := by omega
    have hw1 : 1 ≤ W - M := by omega
    have hwN : W - M ≤ N := by omega
    refine ⟨W - M, hw1, hwN, ?_⟩
    intro i
    rcases hWa i.succ with ⟨n, hn⟩
    simp only [Fin.cons_succ] at hn
    refine ⟨n - (N + 1) * a i, ?_⟩
    have hres :
        (W - M) * a i - Q * (n - (N + 1) * a i) =
          W * a i - Q * n := by
      rw [hM]
      ring
    rw [hres]
    have hfactor :
        W * (2 * M * a i) - (2 * Q * M) * n =
          2 * M * (W * a i - Q * n) := by
      ring
    rw [hfactor, abs_mul, abs_of_nonneg h2M] at hn
    by_contra hnot
    have hKabs : K ≤ |W * a i - Q * n| := by omega
    have hstep :
        2 * M * K ≤ 2 * M * |W * a i - Q * n| :=
      mul_le_mul_of_nonneg_left hKabs h2M
    have hstrict : 2 * M * K < W * T := lt_of_le_of_lt hstep hn
    have hlower : M < (W - M) * T := by
      have hWform : W = M + (W - M) := by omega
      rw [hWform] at hstrict
      dsimp [T] at hstrict
      nlinarith
    have hupper : (W - M) * T < M := by
      calc
        (W - M) * T ≤ N * T :=
          mul_le_mul_of_nonneg_right hwN hTpos.le
        _ < N * Q := mul_lt_mul_of_pos_left hTltQ (by omega)
        _ < M := hNQM
    omega
