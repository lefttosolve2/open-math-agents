import OMAStatements.S_mo_456324

open OMA.S_mo_456324

namespace OMA_mo_456324

private noncomputable def s3 : ℝ := Real.sqrt 3

private lemma hs3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)
private lemma hs3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma hs3_le : s3 ≤ 2 := by nlinarith only [hs3_pos, hs3_sq]

private noncomputable def v : Fin 3 → P
  | ⟨0, _⟩ => (0, 2)
  | ⟨1, _⟩ => (-s3, -1)
  | ⟨2, _⟩ => (s3, -1)

private noncomputable def N : Fin 3 → P
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (-s3 / 2, -1 / 2)
  | ⟨2, _⟩ => (s3 / 2, -1 / 2)

private def h : Fin 3 → ℝ := fun _ => 1

private noncomputable def p : Fin 3 → P
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (0, 4 / 3)
  | ⟨2, _⟩ => (-2 * s3 / 3, -2 / 3)

private noncomputable def r : Fin 3 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1 / 3
  | ⟨2, _⟩ => 1 / 3

private noncomputable def q : Fin 3 → P
  | ⟨0, _⟩ => (0, 2 * s3 / 5)
  | ⟨1, _⟩ => (-3 / 5, -s3 / 5)
  | ⟨2, _⟩ => (3 / 5, -s3 / 5)

private noncomputable def t : Fin 3 → ℝ := fun _ => 3 / 5

private lemma htri : triangle v N h := by
  intro i
  fin_cases i
  · refine ⟨by simp [N, dot], by simp [v, N, h, dot]; norm_num, fun j hj => ?_⟩
    fin_cases j
    · exact (hj rfl).elim
    · simp [v, N, h, dot]
    · simp [v, N, h, dot]
  · refine ⟨?_, ?_, fun j hj => ?_⟩
    · simp only [N, dot]; linear_combination (1 / 4 : ℝ) * hs3_sq
    · simp only [v, N, h, dot]; nlinarith only [hs3_sq]
    · fin_cases j
      · simp only [v, N, h, dot]; ring
      · exact (hj rfl).elim
      · simp only [v, N, h, dot]; linear_combination (-1 / 2 : ℝ) * hs3_sq
  · refine ⟨?_, ?_, fun j hj => ?_⟩
    · simp only [N, dot]; linear_combination (1 / 4 : ℝ) * hs3_sq
    · simp only [v, N, h, dot]; nlinarith only [hs3_sq]
    · fin_cases j
      · simp only [v, N, h, dot]; ring
      · simp only [v, N, h, dot]; linear_combination (-1 / 2 : ℝ) * hs3_sq
      · exact (hj rfl).elim

private lemma hpack_p : packing N h p r := by
  intro i
  fin_cases i
  · refine ⟨by simp [r], fun j => ?_, fun j hj => (Fin.not_lt_zero j hj).elim⟩
    fin_cases j <;> simp [N, h, p, r, dot]
  · refine ⟨by simp [r], fun j => ?_, fun j hj => ?_⟩
    · fin_cases j <;> simp only [N, h, p, r, dot] <;> norm_num
    · fin_cases j
      · simp only [p, r, dsq]; norm_num
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
  · refine ⟨by simp [r], fun j => ?_, fun j hj => ?_⟩
    · fin_cases j
      · simp only [N, h, p, r, dot]; norm_num
      · simp only [N, h, p, r, dot]; nlinarith only [hs3_sq]
      · simp only [N, h, p, r, dot]; nlinarith only [hs3_sq]
    · fin_cases j
      · simp only [p, r, dsq]; nlinarith only [hs3_sq]
      · simp only [p, r, dsq]; nlinarith only [hs3_sq]
      · exact absurd hj (by decide)

private lemma hgreedy : ∀ i z s, fits N h p r i z s → s ≤ r i := by
  intro i z s ⟨hs_pos, hside, hnon⟩
  have hs0 : s ≤ z.2 + 1 := by simpa [N, h, dot] using hside 0
  have hs1 : s ≤ (-s3 / 2) * z.1 + (-1 / 2) * z.2 + 1 := by simpa [N, h, dot] using hside 1
  have hs2 : s ≤ (s3 / 2) * z.1 + (-1 / 2) * z.2 + 1 := by simpa [N, h, dot] using hside 2
  have hs_le1 : s ≤ 1 := by linarith only [hs0, hs1, hs2]
  have hnon_bound : (1 + s) ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2 → s ≤ 1 / 3 := by
    intro h0
    let u : ℝ := z.2 + 1 - s
    let v1 : ℝ := (-s3 / 2) * z.1 + (-1 / 2) * z.2 + 1 - s
    let w1 : ℝ := (s3 / 2) * z.1 + (-1 / 2) * z.2 + 1 - s
    have hu : 0 ≤ u := by dsimp only [u]; linarith only [hs0]
    have hv1 : 0 ≤ v1 := by dsimp only [v1]; linarith only [hs1]
    have hw1 : 0 ≤ w1 := by dsimp only [w1]; linarith only [hs2]
    have hsum : u + v1 + w1 = 3 * (1 - s) := by dsimp only [u, v1, w1]; ring
    have hsq : u ^ 2 + v1 ^ 2 + w1 ^ 2 = (3 / 2) * (z.1 ^ 2 + z.2 ^ 2) + 3 * (1 - s) ^ 2 := by
      dsimp only [u, v1, w1]
      linear_combination (1 / 2 : ℝ) * z.1 ^ 2 * hs3_sq
    have hle : u ^ 2 + v1 ^ 2 + w1 ^ 2 ≤ (u + v1 + w1) ^ 2 := by
      nlinarith only [hu, hv1, hw1]
    have hnorm : z.1 ^ 2 + z.2 ^ 2 ≤ 4 * (1 - s) ^ 2 := by
      rw [hsum] at hle
      linarith only [hsq, hle]
    nlinarith only [h0, hnorm, hs_pos, hs_le1]
  fin_cases i
  · exact hs_le1
  · exact hnon_bound (by simpa [p, r, dsq] using hnon 0 (by decide))
  · exact hnon_bound (by simpa [p, r, dsq] using hnon 0 (by decide))

private lemma hpack_q : packing N h q t := by
  intro i
  fin_cases i
  · refine ⟨by simp [t], fun j => ?_, fun j hj => (Fin.not_lt_zero j hj).elim⟩
    fin_cases j
    · simp only [N, h, q, t, dot]; linarith only [hs3_pos]
    · simp only [N, h, q, t, dot]; linarith only [hs3_le]
    · simp only [N, h, q, t, dot]; linarith only [hs3_le]
  · refine ⟨by simp [t], fun j => ?_, fun j hj => ?_⟩
    · fin_cases j
      · simp only [N, h, q, t, dot]; linarith only [hs3_le]
      · simp only [N, h, q, t, dot]; linarith only [hs3_pos]
      · simp only [N, h, q, t, dot]; linarith only [hs3_le]
    · fin_cases j
      · simp only [q, t, dsq]; nlinarith only [hs3_sq]
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
  · refine ⟨by simp [t], fun j => ?_, fun j hj => ?_⟩
    · fin_cases j
      · simp only [N, h, q, t, dot]; linarith only [hs3_le]
      · simp only [N, h, q, t, dot]; linarith only [hs3_le]
      · simp only [N, h, q, t, dot]; linarith only [hs3_pos]
    · fin_cases j
      · simp only [q, t, dsq]; nlinarith only [hs3_sq]
      · simp only [q, t, dsq]; norm_num
      · exact absurd hj (by decide)

end OMA_mo_456324

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456324.main) := by
  intro hmain
  have hle := hmain OMA_mo_456324.v OMA_mo_456324.N OMA_mo_456324.h OMA_mo_456324.htri
    3 OMA_mo_456324.p OMA_mo_456324.r OMA_mo_456324.hpack_p OMA_mo_456324.hgreedy
    OMA_mo_456324.q OMA_mo_456324.t OMA_mo_456324.hpack_q
  simp only [Fin.sum_univ_three, OMA_mo_456324.r, OMA_mo_456324.t] at hle
  have hpi : 0 < Real.pi := Real.pi_pos
  nlinarith only [hle, hpi]
