import OMAStatements.S_mo_224007

namespace OMA.Disproof224007

open OMA.S_mo_224007

abbrev Q : QuadraticForm ℤ (Fin 2 → ℤ) := QuadraticMap.proj (R := ℤ) 0 1

lemma Q_apply (x : Fin 2 → ℤ) : Q x = x 0 * x 1 := rfl

lemma det_ne : (Matrix.of fun i j : Fin 2 =>
    QuadraticMap.polar Q (Pi.single i 1) (Pi.single j 1)).det ≠ 0 := by
  rw [Matrix.det_fin_two]
  simp [QuadraticMap.polar, Pi.single_apply]

lemma pow4_mod (k : ℕ) : (6 : ℤ) ∣ 4 ^ (k + 1) - 4 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨4 * c + 2, by rw [pow_succ]; linear_combination 4 * hc⟩

lemma local_ok (M : ℕ) (hM : 0 < M) :
    ∃ x : Fin 2 → ℤ, (∀ i, ((6 : ℕ) : ℤ) ∣ (x i - ![3, 4] i)) ∧ (M : ℤ) ∣ Q x := by
  obtain ⟨a, M', hodd, hMeq⟩ := Nat.exists_eq_two_pow_mul_odd hM.ne'
  obtain ⟨r, hr⟩ := hodd
  refine ⟨![3 * (M' : ℤ), 4 ^ (a + 1)], ?_, ?_⟩
  · intro i
    fin_cases i
    · refine ⟨(r : ℤ), ?_⟩
      simp [hr]
      ring
    · simpa using pow4_mod a
  · rw [Q_apply, hMeq]
    refine ⟨3 * 2 ^ a * 4, ?_⟩
    have h4 : (4 : ℤ) ^ (a + 1) = 2 ^ a * 2 ^ a * 4 := by
      rw [pow_succ, ← mul_pow]; norm_num
    rw [h4]; push_cast; ring

lemma cong_empty (T : ℝ) : quadZerosCong 2 Q T 6 ![3, 4] = ∅ := by
  ext x
  simp only [quadZerosCong, quadZeros, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨_, hQ⟩, hc⟩
  rw [Q_apply] at hQ
  have h0 := hc 0
  have h1 := hc 1
  simp at h0 h1
  rcases mul_eq_zero.mp hQ with h | h
  · rw [h] at h0; omega
  · rw [h] at h1; omega

end OMA.Disproof224007

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_224007.main) := by
  intro h
  have := h 2 OMA.Disproof224007.Q OMA.Disproof224007.det_ne
    ⟨![1, 1], by simp⟩
    ⟨![1, -1], by simp⟩
    ⟨![1, 0], by
      refine ⟨fun h0 => ?_, by simp⟩
      have := congrFun h0 0
      simp at this⟩
    6 (by norm_num) ![3, 4] OMA.Disproof224007.local_ok
  simp only [OMA.Disproof224007.cong_empty, Set.ncard_empty, Nat.cast_zero, zero_div,
    Filter.liminf_const, lt_self_iff_false] at this
