import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2_H1_R1

/-- In the sum-of-cubes factorization, remove a factor of three from the
quadratic term. The result is one more than a multiple of the old layer. -/
private lemma new_factor {x : ℕ} (hx : 2 < x) (hd : 3 ∣ x + 1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ x ^ 3 + 1 ∧ ¬ q ∣ x + 1 := by
  obtain ⟨u,hu⟩ := hd
  let v := u - 1
  have he : x = 3 * v + 2 := by unfold v; omega
  have hv : 0 < v := by omega
  have hfac : x ^ 3 + 1 = (x + 1) * 3 * (v * (x + 1) + 1) := by
    rw [he]
    ring
  obtain ⟨q,hq,hdiv⟩ := Nat.exists_prime_and_dvd
    (show v * (x + 1) + 1 ≠ 1 from ne_of_gt (by exact Nat.lt_add_of_pos_left (by positivity)))
  refine ⟨q,hq,hfac.symm ▸ hdiv.trans (dvd_mul_left _ ((x + 1) * 3)),?_⟩
  intro hold
  have h := (Nat.dvd_add_right (hold.trans (dvd_mul_left _ v))).mp hdiv
  exact hq.ne_one (Nat.dvd_one.mp h)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2_H1_R1.H1 := by
  intro j hj
  have hn : 3 ≤ 3 ^ (j - 1) := Nat.pow_le_pow_right (by decide : 0 < 3)
    (show 1 ≤ j - 1 by omega)
  have hx : 2 < 2 ^ (3 ^ (j - 1)) :=
    lt_of_lt_of_le (by decide : 2 < 2 ^ 3) (Nat.pow_le_pow_right (by decide) hn)
  have hd : 3 ∣ 2 ^ (3 ^ (j - 1)) + 1 := by
    simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow 2 1
      (show Odd (3 ^ (j - 1) : ℕ) from (by decide : Odd (3 : ℕ)).pow)
  obtain ⟨q,hq,hdiv,hnew⟩ := new_factor hx hd
  rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ j)] at hdiv
  refine ⟨q,hq,?_,hdiv,hnew⟩
  have h₂ : q ≠ 2 := by
    rintro rfl
    have h := (Nat.dvd_add_right (dvd_pow_self (2 : ℕ) (by positivity : 3 ^ j ≠ 0))).mp hdiv
    exact Nat.prime_two.ne_one (Nat.dvd_one.mp h)
  have h₃ : q ≠ 3 := fun e => hnew (e.symm ▸ hd)
  have := hq.two_le
  omega
