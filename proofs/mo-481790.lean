import OMAStatements.S_mo_481790

theorem OMA.Aux481790.nbr (n a : ℕ) (ha : a < n) (G : ℕ → ℝ) :
    (∑ k : Fin n, if a + 1 = k.val ∨ k.val + 1 = a then G k.val else 0) =
      (if a + 1 < n then G (a + 1) else 0) + (if 0 < a then G (a - 1) else 0) := by
  have h1 : (∑ k : Fin n, if a + 1 = k.val ∨ k.val + 1 = a then G k.val else 0) =
      ∑ k ∈ Finset.range n, (if a + 1 = k ∨ k + 1 = a then G k else 0) :=
    Fin.sum_univ_eq_sum_range (fun k => if a + 1 = k ∨ k + 1 = a then G k else 0) n
  have h2 : ∀ k : ℕ, (if a + 1 = k ∨ k + 1 = a then G k else 0) =
      (if a + 1 = k then G k else 0) + (if k + 1 = a then G k else 0) := by
    intro k
    by_cases hk1 : a + 1 = k
    · have hk2 : ¬ (k + 1 = a) := by omega
      rw [if_pos (Or.inl hk1), if_pos hk1, if_neg hk2, add_zero]
    · by_cases hk2 : k + 1 = a
      · rw [if_pos (Or.inr hk2), if_neg hk1, if_pos hk2, zero_add]
      · rw [if_neg (not_or.mpr ⟨hk1, hk2⟩), if_neg hk1, if_neg hk2, add_zero]
  have h4 : (∑ k ∈ Finset.range n, (if a + 1 = k ∨ k + 1 = a then G k else 0)) =
      ∑ k ∈ Finset.range n,
        ((if a + 1 = k then G k else 0) + (if k + 1 = a then G k else 0)) :=
    Finset.sum_congr rfl (fun k _ => h2 k)
  rw [h1, h4, Finset.sum_add_distrib, Finset.sum_ite_eq]
  congr 1
  · simp only [Finset.mem_range]
  · rcases Nat.eq_zero_or_pos a with h0 | hpos
    · subst h0
      rw [if_neg (lt_irrefl 0)]
      exact Finset.sum_eq_zero (fun k _ => if_neg (Nat.add_one_ne_zero k))
    · obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
      have h3 : ∀ k : ℕ, (if k + 1 = b + 1 then G k else 0) = (if k = b then G k else 0) := by
        intro k
        by_cases hk : k = b
        · have hk' : k + 1 = b + 1 := by omega
          rw [if_pos hk, if_pos hk']
        · have hk' : ¬ (k + 1 = b + 1) := by omega
          rw [if_neg hk, if_neg hk']
      have h5 : (∑ k ∈ Finset.range n, (if k + 1 = b + 1 then G k else 0)) =
          ∑ k ∈ Finset.range n, (if k = b then G k else 0) :=
        Finset.sum_congr rfl (fun k _ => h3 k)
      have hb : b ∈ Finset.range n := Finset.mem_range.mpr (by omega)
      rw [h5, Finset.sum_ite_eq', if_pos hb, if_pos (Nat.succ_pos b), Nat.add_sub_cancel]

theorem OMA.Aux481790.row (n : ℕ) (i : Fin n) (G : ℕ → ℝ) :
    (∑ k : Fin n, OMA.S_mo_481790.transition n i k * G k.val) =
      (OMA.S_mo_481790.degree n i)⁻¹ *
        ((if i.val + 1 < n then G (i.val + 1) else 0) +
          (if 0 < i.val then G (i.val - 1) else 0)) := by
  rw [← OMA.Aux481790.nbr n i.val i.isLt G, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  show (if i.val + 1 = k.val ∨ k.val + 1 = i.val then (OMA.S_mo_481790.degree n i)⁻¹ else 0) *
    G k.val = _
  split_ifs <;> simp

theorem OMA.Aux481790.deg_eq (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    ((if i.val + 1 < n then (1 : ℝ) else 0) + (if 0 < i.val then (1 : ℝ) else 0)) =
      OMA.S_mo_481790.degree n i := by
  have hi := i.isLt
  simp only [OMA.S_mo_481790.degree]
  split_ifs <;> first | (exfalso; omega) | norm_num

theorem OMA.Aux481790.deg_pos (n : ℕ) (i : Fin n) : 0 < OMA.S_mo_481790.degree n i := by
  simp only [OMA.S_mo_481790.degree]
  split_ifs <;> norm_num

theorem OMA.Aux481790.deg_le (n : ℕ) (i : Fin n) : OMA.S_mo_481790.degree n i ≤ 2 := by
  simp only [OMA.S_mo_481790.degree]
  split_ifs <;> norm_num

theorem OMA.Aux481790.rowsum (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    (∑ k : Fin n, OMA.S_mo_481790.transition n i k) = 1 := by
  have h := OMA.Aux481790.row n i (fun _ => 1)
  simp only [mul_one] at h
  rw [h, OMA.Aux481790.deg_eq n hn i]
  exact inv_mul_cancel₀ (ne_of_gt (OMA.Aux481790.deg_pos n i))

theorem OMA.Aux481790.nonneg (n : ℕ) (i k : Fin n) :
    0 ≤ OMA.S_mo_481790.transition n i k := by
  simp only [OMA.S_mo_481790.transition, OMA.S_mo_481790.degree]
  split_ifs <;> norm_num

theorem OMA.Aux481790.entry (n : ℕ) (k j : Fin n) :
    OMA.S_mo_481790.transition n k j ≤
      1 / 2 + 1 / 2 * (if k.val = 0 ∨ k.val + 1 = n then (1 : ℝ) else 0) := by
  simp only [OMA.S_mo_481790.transition, OMA.S_mo_481790.degree]
  split_ifs <;> norm_num

theorem OMA.Aux481790.endsum (n : ℕ) (hn : 4 ≤ n) (i : Fin n) :
    (∑ k : Fin n, OMA.S_mo_481790.transition n i k *
      (if k.val = 0 ∨ k.val + 1 = n then (1 : ℝ) else 0)) ≤ 1 / 2 := by
  have hi := i.isLt
  have h := OMA.Aux481790.row n i (fun m => if m = 0 ∨ m + 1 = n then (1 : ℝ) else 0)
  beta_reduce at h
  rw [h]
  simp only [OMA.S_mo_481790.degree]
  split_ifs <;> first | (exfalso; omega) | (exfalso; simp only [false_or] at *; omega) | norm_num

theorem OMA.Aux481790.signsum (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    (∑ k : Fin n, OMA.S_mo_481790.transition n i k * (-1 : ℝ) ^ k.val) =
      -(-1 : ℝ) ^ i.val := by
  have h := OMA.Aux481790.row n i (fun m => (-1 : ℝ) ^ m)
  beta_reduce at h
  have hs : ((if i.val + 1 < n then (-1 : ℝ) ^ (i.val + 1) else 0) +
      (if 0 < i.val then (-1 : ℝ) ^ (i.val - 1) else 0)) =
      -(-1 : ℝ) ^ i.val *
        ((if i.val + 1 < n then (1 : ℝ) else 0) + (if 0 < i.val then (1 : ℝ) else 0)) := by
    rcases Nat.eq_zero_or_pos i.val with h0 | hpos
    · rw [h0, if_neg (lt_irrefl 0), if_neg (lt_irrefl 0)]
      split_ifs <;> norm_num
    · obtain ⟨b, hb⟩ : ∃ b, i.val = b + 1 := ⟨i.val - 1, by omega⟩
      rw [hb]
      have e1 : (-1 : ℝ) ^ (b + 1 + 1) = -(-1 : ℝ) ^ (b + 1) := by
        rw [pow_succ (-1 : ℝ) (b + 1)]
        ring
      have e2 : (-1 : ℝ) ^ (b + 1 - 1) = -(-1 : ℝ) ^ (b + 1) := by
        rw [Nat.add_sub_cancel, pow_succ]
        ring
      have e3 : 0 < b + 1 := Nat.succ_pos b
      rw [e1, e2, if_pos e3, if_pos e3]
      split_ifs <;> ring
  have hd := ne_of_gt (OMA.Aux481790.deg_pos n i)
  rw [h, hs, OMA.Aux481790.deg_eq n hn i, mul_comm (-(-1 : ℝ) ^ i.val), ← mul_assoc,
    inv_mul_cancel₀ hd, one_mul]

theorem OMA.Aux481790.rev (n : ℕ) (i k : Fin n) :
    OMA.S_mo_481790.degree n i * OMA.S_mo_481790.transition n i k =
      OMA.S_mo_481790.degree n k * OMA.S_mo_481790.transition n k i := by
  have hi := ne_of_gt (OMA.Aux481790.deg_pos n i)
  have hk := ne_of_gt (OMA.Aux481790.deg_pos n k)
  show OMA.S_mo_481790.degree n i *
      (if i.val + 1 = k.val ∨ k.val + 1 = i.val then (OMA.S_mo_481790.degree n i)⁻¹ else 0) =
    OMA.S_mo_481790.degree n k *
      (if k.val + 1 = i.val ∨ i.val + 1 = k.val then (OMA.S_mo_481790.degree n k)⁻¹ else 0)
  by_cases h : i.val + 1 = k.val ∨ k.val + 1 = i.val
  · rw [if_pos h, if_pos h.symm, mul_inv_cancel₀ hi, mul_inv_cancel₀ hk]
  · rw [if_neg h, if_neg (fun h' => h h'.symm), mul_zero, mul_zero]

theorem OMA.Aux481790.signdeg (n : ℕ) (hn : 2 ≤ n) :
    (∑ i : Fin n, (-1 : ℝ) ^ i.val * OMA.S_mo_481790.degree n i) = 0 := by
  have h1 : ∀ i : Fin n, (-1 : ℝ) ^ i.val * OMA.S_mo_481790.degree n i =
      -(∑ k : Fin n, OMA.S_mo_481790.degree n i * OMA.S_mo_481790.transition n i k *
        (-1 : ℝ) ^ k.val) := by
    intro i
    have hs := OMA.Aux481790.signsum n hn i
    have h2 : (∑ k : Fin n, OMA.S_mo_481790.degree n i * OMA.S_mo_481790.transition n i k *
        (-1 : ℝ) ^ k.val) =
        OMA.S_mo_481790.degree n i *
          ∑ k : Fin n, OMA.S_mo_481790.transition n i k * (-1 : ℝ) ^ k.val := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    rw [h2, hs]
    ring
  have h3 : (∑ i : Fin n, ∑ k : Fin n,
      OMA.S_mo_481790.degree n i * OMA.S_mo_481790.transition n i k * (-1 : ℝ) ^ k.val) =
      ∑ k : Fin n, (-1 : ℝ) ^ k.val * OMA.S_mo_481790.degree n k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have h4 : (∑ i : Fin n,
        OMA.S_mo_481790.degree n i * OMA.S_mo_481790.transition n i k * (-1 : ℝ) ^ k.val) =
        ∑ i : Fin n, (-1 : ℝ) ^ k.val * OMA.S_mo_481790.degree n k *
          OMA.S_mo_481790.transition n k i :=
      Finset.sum_congr rfl (fun i _ => by rw [OMA.Aux481790.rev n i k]; ring)
    rw [h4, ← Finset.mul_sum, OMA.Aux481790.rowsum n hn k, mul_one]
  have h5 : (∑ i : Fin n, (-1 : ℝ) ^ i.val * OMA.S_mo_481790.degree n i) =
      -(∑ i : Fin n, (-1 : ℝ) ^ i.val * OMA.S_mo_481790.degree n i) := by
    calc (∑ i : Fin n, (-1 : ℝ) ^ i.val * OMA.S_mo_481790.degree n i)
        = ∑ i : Fin n, -(∑ k : Fin n, OMA.S_mo_481790.degree n i *
            OMA.S_mo_481790.transition n i k * (-1 : ℝ) ^ k.val) :=
          Finset.sum_congr rfl (fun i _ => h1 i)
      _ = -(∑ i : Fin n, ∑ k : Fin n, OMA.S_mo_481790.degree n i *
            OMA.S_mo_481790.transition n i k * (-1 : ℝ) ^ k.val) :=
          Finset.sum_neg_distrib _
      _ = -(∑ i : Fin n, (-1 : ℝ) ^ i.val * OMA.S_mo_481790.degree n i) := by rw [h3]
  linarith

theorem OMA.Aux481790.two_step (n : ℕ) (P : Matrix (Fin n) (Fin n) ℝ) (μ st : Fin n → ℝ)
    (q : ℝ) (hN : ∀ i k, 0 ≤ P i k) (hR : ∀ i, (∑ k : Fin n, P i k) = 1)
    (hQ : ∀ i j, (∑ k : Fin n, P i k * P k j) ≤ 3 / 4)
    (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : (∑ i : Fin n, μ i) = 1)
    (hst0 : ∀ j, 0 ≤ st j) (hstq : ∀ j, st j ≤ q) (hq0 : 0 ≤ q) :
    (∑ j : Fin n, (Matrix.vecMul μ (P ^ 2) j - st j) ^ 2) ≤ 3 / 4 + (n : ℝ) * q ^ 2 := by
  have hν : ∀ j : Fin n, Matrix.vecMul μ (P ^ 2) j =
      ∑ i : Fin n, μ i * ∑ k : Fin n, P i k * P k j := by
    intro j
    show (∑ i : Fin n, μ i * (P ^ 2) i j) = _
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [pow_two, Matrix.mul_apply]
  have hQ0 : ∀ i j, 0 ≤ ∑ k : Fin n, P i k * P k j :=
    fun i j => Finset.sum_nonneg (fun k _ => mul_nonneg (hN i k) (hN k j))
  have hQsum : ∀ i, (∑ j : Fin n, ∑ k : Fin n, P i k * P k j) = 1 := by
    intro i
    rw [Finset.sum_comm]
    calc (∑ k : Fin n, ∑ j : Fin n, P i k * P k j)
        = ∑ k : Fin n, P i k * ∑ j : Fin n, P k j :=
          Finset.sum_congr rfl (fun k _ => (Finset.mul_sum _ _ _).symm)
      _ = ∑ k : Fin n, P i k := Finset.sum_congr rfl (fun k _ => by rw [hR k, mul_one])
      _ = 1 := hR i
  have hν0 : ∀ j, 0 ≤ Matrix.vecMul μ (P ^ 2) j := by
    intro j
    rw [hν]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hμ0 i) (hQ0 i j))
  have hν34 : ∀ j, Matrix.vecMul μ (P ^ 2) j ≤ 3 / 4 := by
    intro j
    rw [hν]
    calc (∑ i : Fin n, μ i * ∑ k : Fin n, P i k * P k j)
        ≤ ∑ i : Fin n, μ i * (3 / 4) :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hQ i j) (hμ0 i))
      _ = 3 / 4 := by rw [← Finset.sum_mul, hμ1, one_mul]
  have hνsum : (∑ j : Fin n, Matrix.vecMul μ (P ^ 2) j) = 1 := by
    calc (∑ j : Fin n, Matrix.vecMul μ (P ^ 2) j)
        = ∑ j : Fin n, ∑ i : Fin n, μ i * ∑ k : Fin n, P i k * P k j :=
          Finset.sum_congr rfl (fun j _ => hν j)
      _ = ∑ i : Fin n, ∑ j : Fin n, μ i * ∑ k : Fin n, P i k * P k j := Finset.sum_comm
      _ = ∑ i : Fin n, μ i * ∑ j : Fin n, ∑ k : Fin n, P i k * P k j :=
          Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
      _ = ∑ i : Fin n, μ i := Finset.sum_congr rfl (fun i _ => by rw [hQsum i, mul_one])
      _ = 1 := hμ1
  have hterm : ∀ j : Fin n, (Matrix.vecMul μ (P ^ 2) j - st j) ^ 2 ≤
      3 / 4 * Matrix.vecMul μ (P ^ 2) j + q ^ 2 := by
    intro j
    have h1 := hν0 j
    have h2 := hν34 j
    have h3 := hst0 j
    have h4 := hstq j
    nlinarith [mul_nonneg h1 h3, mul_nonneg h1 (sub_nonneg.mpr h2),
      mul_nonneg (sub_nonneg.mpr h4) (add_nonneg hq0 h3)]
  calc (∑ j : Fin n, (Matrix.vecMul μ (P ^ 2) j - st j) ^ 2)
      ≤ ∑ j : Fin n, (3 / 4 * Matrix.vecMul μ (P ^ 2) j + q ^ 2) :=
        Finset.sum_le_sum (fun j _ => hterm j)
    _ = 3 / 4 + (n : ℝ) * q ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hνsum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_481790.main := by
  constructor
  · intro n hn t
    have hi0 : 0 < n := by omega
    have hS : Matrix.mulVec (OMA.S_mo_481790.transition n) (fun k : Fin n => (-1 : ℝ) ^ k.val) =
        -(fun k : Fin n => (-1 : ℝ) ^ k.val) := by
      funext i
      exact OMA.Aux481790.signsum n hn i
    have hpow : ∀ s : ℕ,
        Matrix.mulVec (OMA.S_mo_481790.transition n ^ s) (fun k : Fin n => (-1 : ℝ) ^ k.val) =
          (-1 : ℝ) ^ s • (fun k : Fin n => (-1 : ℝ) ^ k.val) := by
      intro s
      induction s with
      | zero => simp
      | succ s ih =>
        rw [pow_succ (OMA.S_mo_481790.transition n) s, ← Matrix.mulVec_mulVec, hS,
          Matrix.mulVec_neg, ih, pow_succ (-1 : ℝ) s, mul_neg_one, neg_smul]
    have h0 : (∑ j : Fin n, (OMA.S_mo_481790.transition n ^ t) ⟨0, hi0⟩ j * (-1 : ℝ) ^ j.val) =
        (-1 : ℝ) ^ t := by
      have h := congrFun (hpow t) ⟨0, hi0⟩
      have h' : (∑ j : Fin n, (OMA.S_mo_481790.transition n ^ t) ⟨0, hi0⟩ j * (-1 : ℝ) ^ j.val) =
          (-1 : ℝ) ^ t * (-1 : ℝ) ^ 0 := h
      rw [h', pow_zero, mul_one]
    have hB : (∑ j : Fin n, (-1 : ℝ) ^ j.val * OMA.S_mo_481790.stationary n j) = 0 := by
      have h1 : (∑ j : Fin n, (-1 : ℝ) ^ j.val * OMA.S_mo_481790.stationary n j) =
          (∑ j : Fin n, (-1 : ℝ) ^ j.val * OMA.S_mo_481790.degree n j) /
            (2 * ((n - 1 : ℕ) : ℝ)) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        show (-1 : ℝ) ^ j.val * (OMA.S_mo_481790.degree n j / (2 * ((n - 1 : ℕ) : ℝ))) = _
        ring
      rw [h1, OMA.Aux481790.signdeg n hn, zero_div]
    have hsum : (∑ j : Fin n, (-1 : ℝ) ^ j.val *
        ((OMA.S_mo_481790.transition n ^ t) ⟨0, hi0⟩ j - OMA.S_mo_481790.stationary n j)) =
        (-1 : ℝ) ^ t := by
      have e : ∀ j : Fin n, (-1 : ℝ) ^ j.val *
          ((OMA.S_mo_481790.transition n ^ t) ⟨0, hi0⟩ j - OMA.S_mo_481790.stationary n j) =
          (OMA.S_mo_481790.transition n ^ t) ⟨0, hi0⟩ j * (-1 : ℝ) ^ j.val -
            (-1 : ℝ) ^ j.val * OMA.S_mo_481790.stationary n j := by
        intro j
        ring
      rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_sub_distrib, h0, hB, sub_zero]
    have habs : ∀ j : Fin n, |(-1 : ℝ) ^ j.val| = 1 := by
      intro j
      rw [abs_pow, abs_neg, abs_one, one_pow]
    calc (1 : ℝ) = |(-1 : ℝ) ^ t| := by rw [abs_pow, abs_neg, abs_one, one_pow]
      _ = |∑ j : Fin n, (-1 : ℝ) ^ j.val *
            ((OMA.S_mo_481790.transition n ^ t) ⟨0, hi0⟩ j - OMA.S_mo_481790.stationary n j)| := by
          rw [hsum]
      _ ≤ ∑ j : Fin n, |(-1 : ℝ) ^ j.val *
            ((OMA.S_mo_481790.transition n ^ t) ⟨0, hi0⟩ j - OMA.S_mo_481790.stationary n j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n,
            |(OMA.S_mo_481790.transition n ^ t) ⟨0, hi0⟩ j - OMA.S_mo_481790.stationary n j| :=
          Finset.sum_congr rfl (fun j _ => by rw [abs_mul, habs j, one_mul])
  · intro n hn μ hμ
    obtain ⟨hμ0, hμ1⟩ := hμ
    have hn2 : 2 ≤ n := by omega
    have hn4 : 4 ≤ n := by omega
    have hQ : ∀ i j : Fin n, (∑ k : Fin n,
        OMA.S_mo_481790.transition n i k * OMA.S_mo_481790.transition n k j) ≤ 3 / 4 := by
      intro i j
      calc (∑ k : Fin n, OMA.S_mo_481790.transition n i k * OMA.S_mo_481790.transition n k j)
          ≤ ∑ k : Fin n, OMA.S_mo_481790.transition n i k *
              (1 / 2 + 1 / 2 * (if k.val = 0 ∨ k.val + 1 = n then (1 : ℝ) else 0)) :=
            Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left
              (OMA.Aux481790.entry n k j) (OMA.Aux481790.nonneg n i k))
        _ = 1 / 2 * (∑ k : Fin n, OMA.S_mo_481790.transition n i k) +
              1 / 2 * ∑ k : Fin n, OMA.S_mo_481790.transition n i k *
                (if k.val = 0 ∨ k.val + 1 = n then (1 : ℝ) else 0) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun k _ => by ring)
        _ ≤ 1 / 2 * 1 + 1 / 2 * (1 / 2) := by
            rw [OMA.Aux481790.rowsum n hn2 i]
            linarith [OMA.Aux481790.endsum n hn4 i]
        _ = 3 / 4 := by norm_num
    have hc : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hN21 : (21 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hcpos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hcq : ((n : ℝ) - 1) * ((n : ℝ) - 1)⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hcpos)
    have hq0 : 0 ≤ ((n : ℝ) - 1)⁻¹ := inv_nonneg.mpr hcpos.le
    have hst0 : ∀ j : Fin n, 0 ≤ OMA.S_mo_481790.stationary n j := by
      intro j
      show 0 ≤ OMA.S_mo_481790.degree n j / (2 * ((n - 1 : ℕ) : ℝ))
      rw [hc]
      exact div_nonneg (OMA.Aux481790.deg_pos n j).le (by linarith)
    have hstq : ∀ j : Fin n, OMA.S_mo_481790.stationary n j ≤ ((n : ℝ) - 1)⁻¹ := by
      intro j
      show OMA.S_mo_481790.degree n j / (2 * ((n - 1 : ℕ) : ℝ)) ≤ ((n : ℝ) - 1)⁻¹
      rw [hc, div_le_iff₀ (by linarith : (0 : ℝ) < 2 * ((n : ℝ) - 1))]
      have h2 : ((n : ℝ) - 1)⁻¹ * (2 * ((n : ℝ) - 1)) = 2 := by linear_combination 2 * hcq
      rw [h2]
      exact OMA.Aux481790.deg_le n j
    have hmain := OMA.Aux481790.two_step n (OMA.S_mo_481790.transition n) μ
      (OMA.S_mo_481790.stationary n) ((n : ℝ) - 1)⁻¹ (OMA.Aux481790.nonneg n)
      (OMA.Aux481790.rowsum n hn2) hQ hμ0 hμ1 hst0 hstq hq0
    have h5 : 400 * ((n : ℝ) * (((n : ℝ) - 1)⁻¹) ^ 2) ≤ 21 := by
      have h6 : 0 ≤ 21 * ((n : ℝ) - 1) ^ 2 - 400 * (n : ℝ) := by nlinarith
      have h7 : (((n : ℝ) - 1) * ((n : ℝ) - 1)⁻¹) ^ 2 = 1 := by rw [hcq, one_pow]
      nlinarith [mul_nonneg h6 (sq_nonneg (((n : ℝ) - 1)⁻¹))]
    have h8 : (9 / 10 : ℝ) ^ 2 = 81 / 100 := by norm_num
    rw [h8]
    linarith
