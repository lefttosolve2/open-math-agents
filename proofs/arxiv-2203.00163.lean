import OMAStatements.S_arxiv_2203_00163

open scoped BigOperators

private theorem interact_neg (s t : ℝ) :
    OMA.S_arxiv_2203_00163.interaction s (-t) = -OMA.S_arxiv_2203_00163.interaction s t := by
  unfold OMA.S_arxiv_2203_00163.interaction
  rw [Real.sin_neg, Real.cos_neg, neg_mul]

private theorem interact_add (s t : ℝ) :
    OMA.S_arxiv_2203_00163.interaction s (t + 2 * Real.pi) = OMA.S_arxiv_2203_00163.interaction s t := by
  unfold OMA.S_arxiv_2203_00163.interaction
  rw [Real.sin_add_two_pi, Real.cos_add_two_pi]

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_00163.main := by
  intro N hN he s hs
  have hn : 0 < N := by omega
  letI : NeZero N := ⟨by omega⟩
  have hnr : (0 : ℝ) < N := by exact_mod_cast hn
  let d : ℝ := 2 * Real.pi / N
  have hd : 0 < d := div_pos (by positivity) hnr
  have hdN : d * (N : ℝ) = 2 * Real.pi := div_mul_cancel₀ _ hnr.ne'
  let θ : Fin N → ℝ := fun i => d * ((i.val : ℝ) + 1 / 2) - Real.pi
  let m : Fin N → ℝ := fun i => if i.val % 2 = 0 then 1 else 2
  let f : Fin N → ℝ := fun k => OMA.S_arxiv_2203_00163.interaction s (d * k.val)
  have hdiff (i j : Fin N) :
      OMA.S_arxiv_2203_00163.interaction s (θ i - θ j) = f (i - j) := by
    have hθ : θ i - θ j = d * ((i.val : ℝ) - j.val) := by dsimp [θ]; ring
    rw [hθ]
    change _ = OMA.S_arxiv_2203_00163.interaction s (d * ((i - j).val : ℝ))
    by_cases hij : j.val ≤ i.val
    · have heq : (i - j).val = i.val - j.val := by
        rw [Fin.val_sub, show N - j.val + i.val = N + (i.val - j.val) by omega,
          Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : i.val - j.val < N)]
      rw [heq, Nat.cast_sub hij]
    · have hlt : N - j.val + i.val < N := by omega
      rw [Fin.val_sub, Nat.mod_eq_of_lt hlt, Nat.cast_add, Nat.cast_sub j.isLt.le]
      rw [show d * ((N : ℝ) - j.val + i.val) = d * ((i.val : ℝ) - j.val) + 2 * Real.pi by
        rw [← hdN]; ring, interact_add]
  have hf (k : Fin N) : f (-k) = -f k := by
    dsimp [f]
    by_cases hk : k = 0
    · subst k
      simp [OMA.S_arxiv_2203_00163.interaction]
    · rw [Fin.val_neg, if_neg hk, Nat.cast_sub k.isLt.le]
      rw [show d * ((N : ℝ) - k.val) = -(d * k.val) + 2 * Real.pi by rw [← hdN]; ring,
        interact_add, interact_neg]
  have hEven : N % 2 = 0 := Nat.mod_eq_zero_of_dvd he.two_dvd
  have hpar (i k : Fin N) : (i - k).val % 2 = (i.val + k.val) % 2 := by
    rw [Fin.val_sub, Nat.mod_mod_of_dvd _ he.two_dvd]
    have := k.isLt
    omega
  have hnegpar (k : Fin N) : (-k).val % 2 = k.val % 2 := by
    by_cases hk : k = 0
    · simp [hk]
    · rw [Fin.val_neg, if_neg hk]
      have := k.isLt
      omega
  have hm (i k : Fin N) : m (i - (-k)) = m (i - k) := by
    dsimp [m]
    rw [hpar, hpar, Nat.add_mod i.val (-k).val, hnegpar, ← Nat.add_mod]
  refine ⟨θ, m, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hj : (i.val : ℝ) < j.val := by exact_mod_cast hij
    dsimp [θ]
    exact sub_lt_sub_right (mul_lt_mul_of_pos_left (by linarith) hd) _
  · intro i
    have h0 : (0 : ℝ) ≤ i.val := by positivity
    have hi : (i.val : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
    constructor
    · dsimp [θ]
      have hp : 0 < d * ((i.val : ℝ) + 1 / 2) := mul_pos hd (by linarith)
      linarith
    · dsimp [θ]
      have hh := mul_lt_mul_of_pos_left (show (i.val : ℝ) + 1 / 2 < N by linarith) hd
      linarith
  · intro i
    constructor
    · dsimp [θ]
      have hi : i.val + 1 ≤ N := Nat.succ_le_of_lt i.isLt
      rw [Nat.cast_sub hi, Nat.cast_add, Nat.cast_one]
      linarith [hdN]
    · intro heq
      have h := congrArg Fin.val heq
      change N - (i.val + 1) = i.val at h
      have := i.isLt
      omega
  · intro i
    dsimp [m]
    split <;> norm_num
  · refine ⟨0, ?_⟩
    have hz : (0 : Fin N).val = 0 := Fin.val_zero N
    have hrev : (0 : Fin N).rev.val = N - (0 + 1) := by
      change N - ((0 : Fin N).val + 1) = _
      rw [hz]
    have ho : (0 : Fin N).rev.val % 2 ≠ 0 := by omega
    dsimp only [m]
    rw [if_neg ho, hz, if_pos (by decide : 0 % 2 = 0)]
    norm_num
  · intro i
    have hterm (j : Fin N) :
        (if i = j then 0 else OMA.S_arxiv_2203_00163.interaction s (θ i - θ j)) * m j = f (i - j) * m j := by
      rw [← hdiff]
      split_ifs with h
      · subst j
        simp [OMA.S_arxiv_2203_00163.interaction]
      · rfl
    simp_rw [hterm]
    rw [← (Equiv.subLeft i).sum_comp (fun j => f (i - j) * m j)]
    change (∑ k : Fin N, f (i - (i - k)) * m (i - k)) = 0
    simp only [sub_sub_cancel]
    have hsum := Equiv.sum_comp (Equiv.neg (Fin N)) (fun k => f k * m (i - k))
    change (∑ k : Fin N, f (-k) * m (i - (-k))) = _ at hsum
    simp_rw [hf, hm, neg_mul, Finset.sum_neg_distrib] at hsum
    linarith
