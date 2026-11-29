import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H2_R1_H1_R1

/-! Eventual stabilization of the dyadic images of successive layers. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  intro f B k p hp ho hmajor hdy hbound
  let n (j : ℕ) := 2^k * p^j
  let A (j : ℕ) := 2^(n j)
  have hn (j : ℕ) : n (j+1) = n j * p := by simp [n, pow_succ, Nat.mul_assoc]
  have hA (j : ℕ) : A (j+1) = A j ^ p := by simp only [A, hn, pow_mul]
  have ha (j : ℕ) : 1 < A j := by
    have hpos : 0 < n j := by dsimp [n]; positivity [hp.pos]
    exact Nat.one_lt_pow (by omega) (by decide)
  let x (j : ℕ) := (A j + 1) / (A 0 + 1)
  let y (j : ℕ) := (A (j+1) + 1) / (A j + 1)
  have hx (j : ℕ) : x j * (A 0 + 1) = A j + 1 := by
    apply Nat.div_mul_cancel
    simpa [A, n, pow_mul] using (ho.pow (n := j)).nat_add_dvd_pow_add_pow (2^(2^k) : ℕ) 1
  have hy (j : ℕ) : y j * (A j + 1) = A (j+1) + 1 := by
    apply Nat.div_mul_cancel
    simpa [hA] using ho.nat_add_dvd_pow_add_pow (A j) 1
  have hxy (j : ℕ) : x (j+1) = x j * y j := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos (A 0))
    calc
      _ = A (j+1) + 1 := hx _
      _ = y j * (x j * (A 0 + 1)) := by rw [hx, hy]
      _ = (x j * y j) * (A 0 + 1) := by ac_rfl
  have pos_of_prod (s t u : ℕ) (h : s*t = u+1) : 0 < s := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at h
  choose u hu using fun j => hdy (x j) (pos_of_prod _ _ _ (hx j))
  choose v hv using fun j => hdy (y j) (pos_of_prod _ _ _ (hy j))
  have huv (j : ℕ) : u (j+1) = u j + v j := by
    apply Nat.pow_right_injective (by decide : 2 ≤ 2)
    change 2^(u (j+1)) = 2^(u j + v j)
    rw [← hu, hxy, map_mul, hu, hv, pow_add]
  let d (j : ℕ) := n j * (p-1)
  have hd (j : ℕ) : n (j+1) = n j + d j := by
    have h : p = (p-1)+1 := by have := hp.pos; omega
    calc
      _ = n j * p := hn j
      _ = n j * ((p-1)+1) := congrArg (n j * ·) h
      _ = _ := by simp [d, Nat.mul_add, Nat.add_comm]
  have hlower (j : ℕ) : d j ≤ v j := by
    have he : A (j+1) = A j * 2^(d j) := by simp only [A, hd, pow_add]
    have ht := hy j
    rw [he] at ht
    have hm := hmajor (y j)
    rw [hv] at hm
    by_contra! h
    have hs : 2^(v j) * 2 ≤ 2^(d j) := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by decide) h
    have hz := ha j
    nlinarith [Nat.mul_le_mul_left (A j) hs, Nat.mul_le_mul_right (A j + 1) hm,
      Nat.mul_le_mul_right (2^(v j)) (show 1 ≤ A j by omega)]
  have hupper (j : ℕ) : u j ≤ n j + (B+1) := by
    have hb : f (x j) ≤ B * x j := by simpa [x, A, n] using hbound j
    have hsmall : x j ≤ A j + 1 := by apply Nat.div_le_self
    have hB : B ≤ 2^B := (Nat.lt_pow_self (a := 2) (n := B) (by decide)).le
    have hpow : 2^(u j) ≤ 2^(n j + (B+1)) := calc
      _ = f (x j) := (hu j).symm
      _ ≤ B * x j := hb
      _ ≤ 2^B * (A j * 2) := Nat.mul_le_mul hB (by have := ha j; omega)
      _ = _ := by simp [A, pow_add, pow_succ]; ring
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  let gap (j : ℕ) := n j + (B+1) - u j
  have hdec (j : ℕ) : gap (j+1) ≤ gap j := by
    dsimp [gap]
    have := hlower j
    rw [hd, huv]
    omega
  have hex : ∃ m, ∃ j, gap j = m := ⟨_, 0, rfl⟩
  obtain ⟨J, hJ⟩ := Nat.find_spec hex
  refine ⟨J, ?_⟩
  intro j hj
  have heq (i : ℕ) (hi : J ≤ i) : gap i = Nat.find hex := by
    exact le_antisymm ((antitone_nat_of_succ_le hdec hi).trans hJ.le)
      (Nat.find_min' hex ⟨i, rfl⟩)
  have hsame := (heq (j+1) (by omega)).trans (heq j hj).symm
  dsimp [gap] at hsame
  have hb := hupper j
  have hb' := hupper (j+1)
  rw [hd, huv] at hsame hb'
  have hvd : v j = d j := by omega
  change f ((A j ^ p + 1) / (A j + 1)) = A j ^ (p-1)
  rw [← hA]
  change f (y j) = A j ^ (p-1)
  rw [hv, hvd]
  exact pow_mul 2 (n j) (p-1)
