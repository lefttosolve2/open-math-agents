import FormalConjectures.GreensOpenProblems.«31»

open Finset

private def ind (c d j : ℤ) : ℤ := if c < j ∧ j ≤ d then 1 else 0
private def phi (t j : ℤ) : ℤ := 41 - 27 * ind (-2 * t) (-t) j + 9 * ind (-t) 0 j - 3 * ind 0 t j + ind t (2 * t) j
private def U (t a j : ℤ) : ℤ := ind (a - 2 * t) a j + 2 * ind (a - t) a j
private def cc (t d : ℤ) : ℤ := if d ≤ t then 10 * t - 7 * d else if d ≤ 2 * t then 3 * (2 * t - d) else 0

private lemma ind_mul (c d c' d' j : ℤ) : ind c d j * ind c' d' j = ind (max c c') (min d d') j := by
  unfold ind; split_ifs <;> omega

private lemma sum_ind (lo hi c d : ℤ) : ∑ j ∈ Ioc lo hi, ind c d j = ((min hi d - max lo c).toNat : ℤ) := by
  rw [← Int.card_Ioc]; simp only [ind, sum_boole]; congr 2; ext; simp only [mem_filter, mem_Ioc]; omega

private lemma cover (t N a : ℤ) (ht : 0 < t) (ha1 : 1 ≤ a) (haN : a ≤ N) :
    164 * t ≤ ∑ j ∈ Ioc (-2 * t) N, phi t j * U t a j := by
  simp only [phi, U, two_mul, mul_add, add_mul, sub_mul, mul_assoc, ind_mul, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, sum_ind]
  obtain h | h | h | h | h : a ≤ t ∨ t < a ∧ a ≤ 2 * t ∨ 2 * t < a ∧ a ≤ 3 * t ∨
      3 * t < a ∧ a ≤ 4 * t ∨ 4 * t < a := by omega
  all_goals simp (disch := omega) only [max_eq_left, max_eq_right, min_eq_left, min_eq_right,
      Int.toNat_of_nonneg, Int.toNat_of_nonpos, Nat.cast_zero]
  all_goals omega

private lemma corr_le (t N a b : ℤ) (ht : 0 < t) (ha1 : 1 ≤ a) (hab : a ≤ b) (hbN : b ≤ N) :
    ∑ j ∈ Ioc (-2 * t) N, U t a j * U t b j ≤ cc t (b - a) := by
  simp only [U, two_mul, mul_add, add_mul, ind_mul, sum_add_distrib, sum_ind]; unfold cc; split_ifs <;> omega

private lemma cc_sum (t : ℕ) : ∑ e ∈ range (2 * t), cc t ((e : ℤ) + 1) = 8 * (t : ℤ) ^ 2 - 5 * t := by
  have lin (x β : ℤ) (n : ℕ) : 2 * ∑ k ∈ range n, (x + β * k) = 2 * n * x + β * n * (n - 1) := by
    induction n with | zero => simp | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring
  rw [two_mul, sum_range_add,
    sum_congr rfl fun (e : ℕ) he => show cc t ((e : ℤ) + 1) = (10 * (t : ℤ) - 7) + (-7) * e by
      have := mem_range.mp he; unfold cc; rw [if_pos (by omega)]; ring,
    sum_congr rfl fun (e : ℕ) he => show cc t (((t + e : ℕ) : ℤ) + 1) = (3 * (t : ℤ) - 3) + (-3) * e by
      have := mem_range.mp he; unfold cc; rw [if_neg (by push_cast; omega), if_pos (by push_cast; omega)]; push_cast; ring]
  nlinarith [lin (10 * (t : ℤ) - 7) (-7) t, lin (3 * (t : ℤ) - 3) (-3) t]

private lemma sidon_core (A : Finset ℕ) (N t : ℕ) (ht : 0 < t) (h2t : 2 * t ≤ N)
    (hA : A ⊆ Icc 1 N) (hS : IsSidon (A : Set ℕ)) :
    (164 * (t : ℤ) * A.card) ^ 2 ≤ (1681 * (N : ℤ) + 2542 * t) * (16 * (t : ℤ) ^ 2 + 10 * t * A.card) := by
  have htz : (0 : ℤ) < t := by exact_mod_cast ht
  have hmem {a} (ha : a ∈ A) : (1 : ℤ) ≤ a ∧ (a : ℤ) ≤ N := by have := mem_Icc.mp (hA ha); omega
  let W := Ioc (-2 * (t : ℤ)) N
  let F (a b : ℕ) := ∑ j ∈ W, U t a j * U t b j
  let g (e : ℕ) := cc t ((e : ℤ) + 1)
  have hcov : 164 * (t : ℤ) * A.card ≤ ∑ j ∈ W, phi t j * ∑ a ∈ A, U t a j := by
    simp only [mul_sum]; rw [sum_comm]
    have := card_nsmul_le_sum A _ _ fun a ha => cover t N a htz (hmem ha).1 (hmem ha).2
    rw [nsmul_eq_mul] at this; linarith
  have hphi : ∑ j ∈ W, phi t j ^ 2 = 1681 * (N : ℤ) + 2542 * t := by
    have hsq (j : ℤ) : phi t j ^ 2 = 1681 - 1485 * ind (-2 * t) (-t) j + 819 * ind (-t) 0 j -
        237 * ind 0 t j + 83 * ind t (2 * t) j := by unfold phi ind; split_ifs <;> omega
    simp only [W, hsq, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_ind, sum_const, Int.card_Ioc, nsmul_eq_mul]; omega
  have hpair : ∑ a ∈ A, ∑ b ∈ A, F a b ≤ A.card * (10 * (t : ℤ)) + 2 * ∑ e ∈ range (2 * t), g e := by
    rw [← sum_product' (f := F), ← diag_union_offDiag A, sum_union (disjoint_diag_offDiag A)]
    have h1 : ∑ p ∈ A.diag, F p.1 p.2 ≤ A.card * (10 * (t : ℤ)) := by
      rw [sum_diag]; refine (sum_le_sum fun a ha => ?_).trans_eq (by rw [sum_const, nsmul_eq_mul])
      simpa [F, W, cc, htz.le] using corr_le t N a a htz (hmem ha).1 le_rfl (hmem ha).2
    let L := A.offDiag.filter fun p => p.1 < p.2
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.2 - p.1 - 1) (L : Set (ℕ × ℕ)) := fun p hp q hq hpq => by
      simp only [L, mem_coe, mem_filter, mem_offDiag] at hp hq
      have := Finset.IsSidon.eq_of_tsub hS hp.1.2.1 hp.1.1 hq.1.2.1 hq.1.1 hp.2 hq.2 (by dsimp at hpq; omega)
      exact Prod.ext this.2 this.1
    have hL : ∑ p ∈ L, F p.1 p.2 ≤ ∑ e ∈ range (2 * t), g e := calc
      _ ≤ ∑ p ∈ L, g (p.2 - p.1 - 1) := sum_le_sum fun p hp => by
          simp only [L, mem_filter, mem_offDiag] at hp
          have h := corr_le t N p.1 p.2 htz (hmem hp.1.1).1 (by exact_mod_cast hp.2.le) (hmem hp.1.2.1).2
          rwa [show (p.2 : ℤ) - p.1 = ((p.2 - p.1 - 1 : ℕ) : ℤ) + 1 by omega] at h
      _ = ∑ e ∈ L.image (fun p : ℕ × ℕ => p.2 - p.1 - 1), g e := (sum_image hinj).symm
      _ ≤ ∑ e ∈ L.image (fun p : ℕ × ℕ => p.2 - p.1 - 1) ∪ range (2 * t), g e :=
          sum_le_sum_of_subset_of_nonneg subset_union_left fun e _ _ => by dsimp only [g]; unfold cc; split_ifs <;> omega
      _ = ∑ e ∈ range (2 * t), g e := (sum_subset subset_union_right fun e _ he => by
          dsimp only [g]; unfold cc; rw [if_neg (by simp at he; omega), if_neg (by simp at he; omega)]).symm
    have hR : ∑ p ∈ A.offDiag.filter (fun p => ¬p.1 < p.2), F p.1 p.2 = ∑ p ∈ L, F p.1 p.2 :=
      sum_nbij' Prod.swap Prod.swap
        (fun p hp => by simp only [L, mem_filter, mem_offDiag, Prod.fst_swap, Prod.snd_swap] at hp ⊢; exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, by omega⟩)
        (fun p hp => by simp only [L, mem_filter, mem_offDiag, Prod.fst_swap, Prod.snd_swap] at hp ⊢; exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, by omega⟩)
        (fun p _ => p.swap_swap) (fun p _ => p.swap_swap) fun p _ => sum_congr rfl fun _ _ => mul_comm _ _
    rw [← sum_filter_add_sum_filter_not A.offDiag (fun p => p.1 < p.2), hR]; linarith
  rw [show ∑ e ∈ range (2 * t), g e = 8 * (t : ℤ) ^ 2 - 5 * t from cc_sum t] at hpair
  have hB : ∑ j ∈ W, (∑ a ∈ A, U t a j) ^ 2 ≤ 16 * (t : ℤ) ^ 2 + 10 * t * A.card := by
    rw [show (∑ j ∈ W, (∑ a ∈ A, U t a j) ^ 2) = ∑ a ∈ A, ∑ b ∈ A, F a b by
      simp only [sq, sum_mul_sum, F]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm]
    nlinarith [hpair, htz]
  calc (164 * (t : ℤ) * A.card) ^ 2 ≤ (∑ j ∈ W, phi t j * ∑ a ∈ A, U t a j) ^ 2 := pow_le_pow_left₀ (by positivity) hcov 2
    _ ≤ (∑ j ∈ W, phi t j ^ 2) * ∑ j ∈ W, (∑ a ∈ A, U t a j) ^ 2 := sum_mul_sq_le_sq_mul_sq W _ _
    _ ≤ _ := by rw [hphi]; exact mul_le_mul_of_nonneg_left hB (by positivity)

private lemma sidon_endgame (y τ K : ℝ) (hy100 : 100 ≤ y) (h1 : 16 / 25 * y ^ 3 ≤ τ)
    (h2 : τ < 16 / 25 * y ^ 3 + 1) (hcon : y ^ 2 + 49 / 50 * y < K) :
    (1681 * y ^ 4 + 2542 * τ) * (16 * τ + 10 * K) < 26896 * τ * K ^ 2 := by
  have hu := (sub_pos.2 hcon).le
  have hd := sub_nonneg.2 h1
  have hy : 0 < y := by linarith
  have hyy : 100 * y ≤ y ^ 2 := by nlinarith only [hy100]
  have hy3 : 10000 * y ≤ y ^ 3 := by nlinarith only [hy100, hyy]
  linarith [mul_pos (pow_pos hy 4) (by linarith : 0 < 168182 / 625 * y ^ 2 - 253293941 / 15625 * y - 1992928 / 125),
    mul_nonneg hd (by linarith : 0 ≤ 656 * y ^ 3 + 256824 / 625 * y ^ 2 - 124558 / 5 * y - 40672),
    mul_nonneg hd (sub_nonneg.2 h2.le), mul_nonneg (mul_nonneg hu hu) (by linarith : 0 ≤ τ),
    mul_nonneg (mul_nonneg hu hd) (by linarith : 0 ≤ 53792 * (y ^ 2 + 49 / 50 * y) - 25420),
    mul_nonneg hu (mul_nonneg (pow_pos hy 3).le (by linarith : 0 ≤ 860672 / 25 * y ^ 2 + 10580214 / 625 * y - 81344 / 5))]

private lemma sidon_bound (N : ℕ) (hN : 100000000 ≤ N) (A : Finset ℕ) (hA : A ⊆ Icc 1 N)
    (hS : IsSidon (A : Set ℕ)) : (A.card : ℝ) ≤ Real.sqrt N + 49 / 50 * Real.sqrt (Real.sqrt N) := by
  set y : ℝ := Real.sqrt (Real.sqrt N)
  have hsN : (10000 : ℝ) ≤ Real.sqrt N := by rw [Real.le_sqrt' (by norm_num)]; exact_mod_cast (by omega : 100000000 ≤ N)
  have hy100 : (100 : ℝ) ≤ y := by rw [Real.le_sqrt' (by norm_num)]; linarith
  have hy2 : y ^ 2 = Real.sqrt N := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hy4 : y ^ 4 = N := by rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hy2, Real.sq_sqrt (Nat.cast_nonneg N)]
  clear_value y
  have h1 : 16 / 25 * y ^ 3 ≤ (⌈16 / 25 * y ^ 3⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (⌈16 / 25 * y ^ 3⌉₊ : ℝ) < 16 / 25 * y ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
  have ht : 0 < ⌈16 / 25 * y ^ 3⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have h2t : 2 * ⌈16 / 25 * y ^ 3⌉₊ ≤ N := by
    exact_mod_cast (by have : (10000 : ℝ) ≤ y ^ 2 := (by nlinarith only [hy100])
                       have : (1000000 : ℝ) ≤ y ^ 3 := (by nlinarith only [hy100, this])
                       nlinarith only [hy4, hy100, this, h2] : (2 : ℝ) * ⌈16 / 25 * y ^ 3⌉₊ ≤ N)
  generalize ⌈16 / 25 * y ^ 3⌉₊ = τ at h1 h2 ht h2t
  have hcR : (164 * (τ : ℝ) * A.card) ^ 2 ≤ (1681 * y ^ 4 + 2542 * (τ : ℝ)) * (16 * (τ : ℝ) ^ 2 + 10 * (τ : ℝ) * A.card) := by
    rw [hy4]; exact_mod_cast sidon_core A N τ ht h2t hA hS
  rw [← hy2]; by_contra! hcon
  have hτ0 : (0 : ℝ) < τ := by exact_mod_cast ht
  nlinarith only [hcR, mul_lt_mul_of_pos_left (sidon_endgame y τ A.card hy100 h1 h2 hcon) hτ0]

theorem OMA.solution : type_of% @Green31.green_31.variants.upper_bfr23 := by
  unfold Green31.F
  refine Filter.eventually_atTop.mpr ⟨100000000, fun N hN => ?_⟩
  have hle : (Finset.maxSidonSubsetCard (Icc 1 N) : ℝ) ≤ Real.sqrt N + 49 / 50 * Real.sqrt (Real.sqrt N) :=
    (Nat.cast_le.mpr <| Finset.sup_le fun B hB =>
      Nat.le_floor (sidon_bound N hN B (mem_powerset.mp (mem_filter.mp hB).1) (mem_filter.mp hB).2)).trans (Nat.floor_le (by positivity))
  rw [show (N : ℝ) ^ (4⁻¹ : ℝ) = Real.sqrt (Real.sqrt N) by rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg N)]; norm_num]
  nlinarith [Real.sqrt_nonneg (Real.sqrt (N : ℝ))]
