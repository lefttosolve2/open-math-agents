import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R3

-- Credit: @HrBDev

private lemma count_steps (bs : List ℕ) :
    (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).1 = bs.length + 1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.cons_append, List.foldr_cons]
    exact congrArg Nat.succ ih

private lemma offset_pos (bs : List ℕ) :
    0 < (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).2 := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    rw [List.cons_append, List.foldr_cons]
    exact add_pos (by positivity) (mul_pos (by positivity) ih)

private lemma walk (bs : List ℕ) (x z : ℤ)
    (hp : ∀ d ∈ bs, 1 ≤ d) (hz : 0 < z)
    (he : 2 ^ (bs.sum + 1) * z = 3 ^ (bs.length + 1) * x + (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).2) :
    x % 2 = 1 ∧ (z ≠ 2 → ∃ S : Finset ℤ, x ∈ S ∧
      (∀ y ∈ S, 3 ≤ y ∧ y % 2 = 1) ∧
      ∀ y : ℤ, y = z ∨ (y ∈ S ∧ y ≠ x) →
        ∃ w ∈ S, ∃ b : ℕ, 1 ≤ b ∧ 3 * w + 1 = 2 ^ b * y) := by
  induction bs generalizing x with
  | nil =>
    norm_num at he
    refine ⟨by omega, fun hn => ⟨{x}, by simp, ?_, ?_⟩⟩
    · simpa using (show 3 ≤ x ∧ x % 2 = 1 by omega)
    · intro y h
      simp at h
      exact ⟨x, by simp, 1, by decide, by rw [h]; norm_num; omega⟩
  | cons b bs ih =>
    have hb := hp b (by simp)
    have ht : ∀ d ∈ bs, 1 ≤ d := fun d hd => hp d (by simp [hd])
    let C : ℤ := (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).2
    rw [List.sum_cons, Nat.add_assoc, pow_add, List.length_cons,
      pow_succ (3 : ℤ) (bs.length + 1), List.cons_append, List.foldr_cons] at he
    change 2 ^ b * 2 ^ (bs.sum + 1) * z = 3 ^ (bs.length + 1) * 3 * x +
      (3 ^ _ + 2 ^ b * C) at he
    rw [count_steps] at he
    have eq : 3 ^ (bs.length + 1) * (3 * x + 1) =
        2 ^ b * (2 ^ (bs.sum + 1) * z - C) := by linear_combination -he
    have cop : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
    obtain ⟨y, hy⟩ := (show IsCoprime ((2 : ℤ) ^ b) (3 ^ (bs.length + 1)) from
      cop.pow).dvd_of_dvd_mul_left (z := 3 * x + 1) ⟨_, eq⟩
    have hpow : (0 : ℤ) < 2 ^ b := by positivity
    have tail : 2 ^ (bs.sum + 1) * z = 3 ^ (bs.length + 1) * y + C := by
      apply mul_left_cancel₀ hpow.ne'
      rw [hy] at eq
      linear_combination -eq
    obtain ⟨oy, rest⟩ := ih y ht tail
    have even : (2 : ℤ) ∣ 3 * x + 1 := by
      rw [hy]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : b ≠ 0)) _
    refine ⟨by omega, fun hn => ?_⟩
    obtain ⟨S, ym, good, pred⟩ := rest hn
    have ly := (good y ym).1
    have lp : (2 : ℤ) ≤ 2 ^ b := by
      simpa using pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hb
    have lx : 3 ≤ x := by
      have := mul_le_mul lp ly (by decide) hpow.le
      omega
    refine ⟨insert x S, by simp, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hs
      · exact ⟨lx, by omega⟩
      · exact good u hs
    · intro u hu
      by_cases h : u = y
      · exact ⟨x, by simp, b, hb, h.symm ▸ hy⟩
      obtain ⟨w, hw, a, ha⟩ := pred u (by simp only [Finset.mem_insert] at hu; tauto)
      exact ⟨w, Finset.mem_insert_of_mem hw, a, ha⟩

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R3.H1 := by
  intro bs
  dsimp only
  intro _ hp hd hdiv
  obtain ⟨x, hx⟩ := hdiv
  have hc := offset_pos bs
  rw [hx] at hc
  have hz := pos_of_mul_pos_right hc hd.le
  obtain ⟨ho, h⟩ := walk bs x x hp hz (by linear_combination -hx)
  obtain ⟨S, xm, good, pred⟩ := h (by omega)
  exact ⟨S, ⟨x, xm⟩, good, fun y hy => pred y (by tauto)⟩
