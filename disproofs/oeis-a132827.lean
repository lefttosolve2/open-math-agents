import OMAStatements.S_oeis_a132827

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a132827

private lemma sqrt5_gt_two : (2 : ℝ) < Real.sqrt 5 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

private lemma sqrt5_lt_three : Real.sqrt 5 < (3 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private lemma f_two : f 2 = 6 := by
  unfold f
  rw [Nat.floor_eq_iff]
  · have h1 := sqrt5_gt_two
    have h2 := sqrt5_lt_three
    constructor <;> linarith
  · have h1 := sqrt5_gt_two
    linarith

private lemma f_mono : Monotone f := by
  intro a b hab
  unfold f
  apply Nat.floor_mono
  have h1 := sqrt5_gt_two
  have hab' : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
  nlinarith

private lemma f_step (n : ℕ) : f n + 2 ≤ f (n + 1) := by
  unfold f
  have h1 := sqrt5_gt_two
  have hnn : (0 : ℝ) ≤ (n : ℝ) * ((1 + Real.sqrt 5) / 2) + (n : ℝ) + 1 := by positivity
  have hle : ((⌊(n : ℝ) * ((1 + Real.sqrt 5) / 2) + (n : ℝ) + 1⌋₊ + 2 : ℕ) : ℝ) ≤
      ((n + 1 : ℕ) : ℝ) * ((1 + Real.sqrt 5) / 2) + ((n + 1 : ℕ) : ℝ) + 1 := by
    push_cast
    have hfl : (⌊(n : ℝ) * ((1 + Real.sqrt 5) / 2) + (n : ℝ) + 1⌋₊ : ℝ) ≤
        (n : ℝ) * ((1 + Real.sqrt 5) / 2) + (n : ℝ) + 1 := Nat.floor_le hnn
    linarith
  exact Nat.le_floor hle

private lemma f_ge (n : ℕ) : n + 1 ≤ f n := by
  unfold f
  have h1 := sqrt5_gt_two
  have hle : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) * ((1 + Real.sqrt 5) / 2) + (n : ℝ) + 1 := by
    push_cast
    nlinarith
  exact Nat.le_floor hle

private lemma complement_infinite :
    {m : ℕ | 0 < m ∧ ¬ ∃ n, 0 < n ∧ f n = m}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  refine ⟨f (N + 1) + 1, ⟨by omega, ?_⟩, ?_⟩
  · rintro ⟨n, _, hfn⟩
    rcases le_or_gt n (N + 1) with hle | hgt
    · have := f_mono hle
      omega
    · have hge : N + 1 + 1 ≤ n := by omega
      have h1 := f_mono hge
      have h2 := f_step (N + 1)
      omega
  · have := f_ge (N + 1)
    omega

private lemma sqrt_113 : Nat.sqrt 113 = 10 := by
  symm
  rw [Nat.eq_sqrt]
  norm_num

private lemma G_4 : G 4 = 3 := by decide

private lemma a_14 : a 14 = 6 := by
  unfold a
  dsimp only
  have h1 : 8 * 14 + 1 = 113 := by norm_num
  rw [h1, sqrt_113]
  have h2 : (10 - 1) / 2 = 4 := by norm_num
  have h3 : 14 - 4 * (4 + 1) / 2 = 4 := by norm_num
  have h4 : 4 - 4 + 1 = 1 := by norm_num
  rw [h2, h3, h4]
  unfold A
  rw [G_4]
  have hf2 : Nat.fib 2 = 1 := by decide
  have hf3 : Nat.fib 3 = 2 := by decide
  rw [show 2 * 1 = 2 by norm_num, show 2 * 1 + 1 = 3 by norm_num, hf2, hf3]

end OMA.S_oeis_a132827

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a132827.main) := by
  intro h
  have h40 := h 4 0
  have hidx : (4 + 0) * (4 + 0 + 1) / 2 + 4 = 14 := by norm_num
  rw [hidx, OMA.S_oeis_a132827.a_14] at h40
  change 6 = OMA.S_oeis_a132827.start 4 at h40
  have hmem := Nat.nth_mem_of_infinite OMA.S_oeis_a132827.complement_infinite 4
  change 0 < OMA.S_oeis_a132827.start 4 ∧
    ¬ ∃ n, 0 < n ∧ OMA.S_oeis_a132827.f n = OMA.S_oeis_a132827.start 4 at hmem
  rw [← h40] at hmem
  exact hmem.2 ⟨2, by omega, OMA.S_oeis_a132827.f_two⟩
