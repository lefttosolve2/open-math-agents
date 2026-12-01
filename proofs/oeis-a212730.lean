import OMAStatements.S_oeis_a212730

namespace OMA.P_oeis_a212730

open OMA.S_oeis_a212730 Finset Filter Topology

def tri : ℕ → ℤ → ℕ
  | 0, m => if m = 0 then 1 else 0
  | L + 1, m => tri L m + tri L (m - 1) + tri L (m - 2)

lemma tri_symm (L : ℕ) (m m' : ℤ) (h : m + m' = 2 * L) : tri L m = tri L m' := by
  induction L generalizing m m' with
  | zero => dsimp [tri]; push_cast at h; split_ifs <;> omega
  | succ L ih =>
    push_cast at h
    rw [tri, tri, ih m (m' - 2) (by omega), ih (m - 1) (m' - 1) (by omega), ih (m - 2) m' (by omega)]
    ring

lemma tri_rec (L : ℕ) (m : ℤ) :
    (m + 1) * (tri L (m + 1) : ℤ) = ((L : ℤ) - m) * tri L m + (2 * L - m + 1) * tri L (m - 1) := by
  induction L generalizing m with
  | zero =>
    dsimp [tri]
    rcases eq_or_ne (m + 1) 0 with h1 | h1
    · obtain rfl : m = -1 := by omega
      norm_num
    rcases eq_or_ne m 0 with rfl | h2
    · norm_num
    rcases eq_or_ne (m - 1) 0 with h3 | h3
    · obtain rfl : m = 1 := by omega
      norm_num
    · rw [if_neg h1, if_neg h2, if_neg h3]; simp
  | succ L ih =>
    have e1 := ih m; have e2 := ih (m - 1); have e3 := ih (m - 2)
    rw [show m - 1 + 1 = m by ring, show m - 1 - 1 = m - 2 by ring] at e2
    rw [show m - 2 + 1 = m - 1 by ring, show m - 2 - 1 = m - 3 by ring] at e3
    dsimp [tri]
    rw [show m + 1 - 1 = m by ring, show m + 1 - 2 = m - 1 by ring,
      show m - 1 - 1 = m - 2 by ring, show m - 1 - 2 = m - 3 by ring]
    linear_combination e1 + e2 + e3

def T (L : ℕ) (j : ℤ) : ℤ := tri L (L + j)

lemma T_succ0 (L : ℕ) : T (L + 1) 0 = T L 0 + 2 * T L 1 := by
  unfold T
  rw [show ((L + 1 : ℕ) : ℤ) + 0 = (L : ℤ) + 1 by push_cast; ring, tri,
    show (L : ℤ) + 1 - 1 = L + 0 by ring, show (L : ℤ) + 1 - 2 = L + -1 by ring,
    tri_symm L (L + -1) (L + 1) (by ring)]
  push_cast; ring

lemma T_succ1 (L : ℕ) : ((L : ℤ) + 2) * T (L + 1) 1 = (L + 1) * (2 * T L 0 + T L 1) := by
  have h := tri_rec L (L + 1)
  rw [show (L : ℤ) + 1 + 1 = L + 2 by ring, show (L : ℤ) + 1 - 1 = L + 0 by ring] at h
  have hs : T (L + 1) 1 = (tri L ((L : ℤ) + 2) : ℤ) + T L 1 + T L 0 := by
    unfold T
    rw [show ((L + 1 : ℕ) : ℤ) + 1 = (L : ℤ) + 2 by push_cast; ring, tri,
      show (L : ℤ) + 2 - 1 = L + 1 by ring, show (L : ℤ) + 2 - 2 = L + 0 by ring]
    push_cast; ring
  unfold T at hs ⊢
  linear_combination ((L : ℤ) + 2) * hs + h

lemma central (L : ℕ) :
    ((L : ℤ) + 2) * T (L + 2) 0 = (2 * L + 3) * T (L + 1) 0 + 3 * (L + 1) * T L 0 := by
  have h1 := T_succ0 (L + 1); rw [show L + 1 + 1 = L + 2 by omega] at h1
  linear_combination ((L : ℤ) + 2) * h1 + 2 * T_succ1 L - ((L : ℤ) + 1) * T_succ0 L

lemma card_sum (L : ℕ) (m : ℤ) :
    ((univ : Finset (Fin L → Fin 3)).filter fun y => ((∑ i, (y i : ℕ) : ℕ) : ℤ) = m).card = tri L m := by
  induction L generalizing m with
  | zero =>
    dsimp [tri]; split_ifs with h
    · subst h; rw [filter_true_of_mem fun _ _ => by simp]; rfl
    · rw [card_eq_zero, filter_eq_empty_iff]; intro y _ hy
      simp only [univ_eq_empty, sum_empty, CharP.cast_eq_zero] at hy; exact h hy.symm
  | succ L ih =>
    have hf (v : Fin 3) : (((univ : Finset (Fin (L + 1) → Fin 3)).filter
          fun y => ((∑ i, (y i : ℕ) : ℕ) : ℤ) = m).filter fun y => y 0 = v).card =
        ((univ : Finset (Fin L → Fin 3)).filter fun y => ((∑ i, (y i : ℕ) : ℕ) : ℤ) = m - (v : ℕ)).card :=
      card_bij' (fun y _ => Fin.tail y) (fun y _ => Fin.cons v y)
        (fun y hy => by
          simp only [mem_filter, mem_univ, true_and] at hy ⊢
          rw [Fin.sum_univ_succ, hy.2] at hy; simp only [Fin.tail]; push_cast at hy ⊢; linarith [hy.1])
        (fun y hy => by
          simp only [mem_filter, mem_univ, true_and] at hy ⊢
          refine ⟨?_, Fin.cons_zero _ _⟩
          rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; push_cast at hy ⊢; linarith)
        (fun y hy => by simp only [mem_filter] at hy; rw [← hy.2]; exact Fin.cons_self_tail y)
        fun _ _ => Fin.tail_cons _ _
    rw [card_eq_sum_card_fiberwise (f := fun y : Fin (L + 1) → Fin 3 => y 0) (t := univ) fun _ _ => mem_univ _,
      Fin.sum_univ_three, hf 0, hf 1, hf 2, tri, ← ih m, ← ih (m - 1), ← ih (m - 2)]
    simp

lemma two_a (n : ℕ) : 2 * (a n : ℤ) + T (2 * n) 0 = 9 ^ n := by
  let U : Finset (Fin (2 * n) → Fin 3) := univ
  let s (x : Fin (2 * n) → Fin 3) : ℕ := ∑ t, (x t : ℕ)
  have ha : a n = (U.filter fun x => s x < 2 * n).card := by
    unfold a; congr 1; ext x; simp only [U, mem_filter, mem_univ, true_and, duty, s]
    have h0 (t : Fin (2 * n)) : 0 ≤ (t : ℕ) ∧ (t : ℕ) < 0 + 2 * n := ⟨Nat.zero_le _, by simp⟩
    constructor
    · intro h; have := h ⟨0, by omega⟩ (by simp)
      rwa [filter_true_of_mem fun t _ => h0 t] at this
    · intro h i hi; have hi0 : (i : ℕ) = 0 := by omega
      simpa [hi0, filter_true_of_mem fun t _ => h0 t] using h
  let Slt := U.filter fun x => s x < 2 * n
  let Seq := U.filter fun x => s x = 2 * n
  let Sgt := U.filter fun x => 2 * n < s x
  let rev (x : Fin (2 * n) → Fin 3) (t : Fin (2 * n)) : Fin 3 := ⟨2 - (x t).1, by omega⟩
  have hrev_sum (x : Fin (2 * n) → Fin 3) : s (rev x) + s x = 4 * n := by
    change (∑ t, (rev x t : ℕ)) + ∑ t, (x t : ℕ) = _
    rw [← sum_add_distrib, sum_congr rfl fun t _ => show (rev x t : ℕ) + (x t : ℕ) = 2 by
      dsimp [rev]; have := (x t).2; omega, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring
  have hrev_inv (x : Fin (2 * n) → Fin 3) : rev (rev x) = x := by
    funext t; ext; dsimp [rev]; have := (x t).2; omega
  have hgt : Sgt.card = Slt.card := card_bij' (fun x _ => rev x) (fun x _ => rev x)
    (fun x hx => by simp only [Sgt, Slt, U, mem_filter, mem_univ, true_and] at hx ⊢; have := hrev_sum x; omega)
    (fun x hx => by simp only [Sgt, Slt, U, mem_filter, mem_univ, true_and] at hx ⊢; have := hrev_sum x; omega)
    (fun x _ => hrev_inv x) fun x _ => hrev_inv x
  have heq : Seq.card = tri (2 * n) ↑(2 * n) := by
    rw [← card_sum (2 * n) ↑(2 * n)]; congr 1; ext x
    simp only [Seq, U, mem_filter, mem_univ, true_and, s, Nat.cast_inj]
  have hu : U = Slt ∪ (Seq ∪ Sgt) := by
    ext x; simp [U, Slt, Seq, Sgt]; omega
  have hd1 : Disjoint Slt (Seq ∪ Sgt) := disjoint_left.2 fun x h1 h2 => by
    simp only [Slt, Seq, Sgt, mem_union, mem_filter] at h1 h2; omega
  have hd2 : Disjoint Seq Sgt := disjoint_left.2 fun x h1 h2 => by
    simp only [Seq, Sgt, mem_filter] at h1 h2; omega
  have hcard : U.card = 9 ^ n := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_mul]; norm_num
  have htot : U.card = Slt.card + (Seq.card + Sgt.card) := by rw [hu, card_union_of_disjoint hd1, card_union_of_disjoint hd2]
  dsimp only [Slt] at htot hgt
  rw [hcard, hgt, heq, ← ha] at htot
  unfold T; rw [add_zero]
  have : 2 * a n + tri (2 * n) ↑(2 * n) = 9 ^ n := by omega
  exact_mod_cast this

theorem recur : ∀ n : ℕ, 4 ≤ n →
    (n : ℤ) * (2 * (n : ℤ) - 1) * (16 * (n : ℤ) ^ 2 - 60 * (n : ℤ) + 53) * (a n : ℤ) =
        (608 * (n : ℤ) ^ 4 - 3032 * (n : ℤ) ^ 3 + 5050 * (n : ℤ) ^ 2 - 3259 * (n : ℤ) + 660) * (a (n - 1) : ℤ)
          - 9 * (352 * (n : ℤ) ^ 4 - 2008 * (n : ℤ) ^ 3 + 3986 * (n : ℤ) ^ 2 - 3143 * (n : ℤ) + 750) * (a (n - 2) : ℤ)
          + 81 * ((n : ℤ) - 2) * (2 * (n : ℤ) - 5) * (16 * (n : ℤ) ^ 2 - 28 * (n : ℤ) + 9) * (a (n - 3) : ℤ) := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have e0 := two_a k
  have e1 := two_a (k + 1)
  have e2 := two_a (k + 2)
  have e3 := two_a (k + 3)
  rw [show 2 * (k + 1) = 2 * k + 2 by omega, show (9 : ℤ) ^ (k + 1) = 9 ^ k * 9 by ring] at e1
  rw [show 2 * (k + 2) = 2 * k + 4 by omega, show (9 : ℤ) ^ (k + 2) = 9 ^ k * 81 by ring] at e2
  rw [show 2 * (k + 3) = 2 * k + 6 by omega, show (9 : ℤ) ^ (k + 3) = 9 ^ k * 729 by ring] at e3
  have c0 := central (2 * k)
  have c1 := central (2 * k + 1)
  have c2 := central (2 * k + 2)
  have c3 := central (2 * k + 3)
  have c4 := central (2 * k + 4)
  rw [show 2 * k + 1 + 2 = 2 * k + 3 by omega, show 2 * k + 1 + 1 = 2 * k + 2 by omega] at c1
  rw [show 2 * k + 2 + 2 = 2 * k + 4 by omega, show 2 * k + 2 + 1 = 2 * k + 3 by omega] at c2
  rw [show 2 * k + 3 + 2 = 2 * k + 5 by omega, show 2 * k + 3 + 1 = 2 * k + 4 by omega] at c3
  rw [show 2 * k + 4 + 2 = 2 * k + 6 by omega, show 2 * k + 4 + 1 = 2 * k + 5 by omega] at c4
  simp only [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega, Nat.add_sub_cancel]
  push_cast at c0 c1 c2 c3 c4 ⊢
  let m : ℤ := (k : ℤ) + 3
  exact mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0) <| by
    linear_combination
      2 * m * (2 * m - 1) * (16 * m ^ 2 - 60 * m + 53) * e3
      - 2 * (608 * m ^ 4 - 3032 * m ^ 3 + 5050 * m ^ 2 - 3259 * m + 660) * e2
      + 18 * (352 * m ^ 4 - 2008 * m ^ 3 + 3986 * m ^ 2 - 3143 * m + 750) * e1
      - 162 * (m - 2) * (2 * m - 5) * (16 * m ^ 2 - 28 * m + 9) * e0
      - (85 + 214 * (k : ℤ) + 152 * (k : ℤ) ^ 2 + 32 * (k : ℤ) ^ 3) * c4
      - (187 + 464 * (k : ℤ) + 320 * (k : ℤ) ^ 2 + 64 * (k : ℤ) ^ 3) * c3
      + (1119 + 2700 * (k : ℤ) + 1872 * (k : ℤ) ^ 2 + 384 * (k : ℤ) ^ 3) * c2
      + (1863 + 4320 * (k : ℤ) + 2880 * (k : ℤ) ^ 2 + 576 * (k : ℤ) ^ 3) * c1
      - (3726 + 7398 * (k : ℤ) + 4536 * (k : ℤ) ^ 2 + 864 * (k : ℤ) ^ 3) * c0

lemma P_tendsto : Tendsto (fun L : ℕ => (T L 0 : ℝ) / 3 ^ L) atTop (𝓝 0) := by
  set P : ℕ → ℝ := fun L => (T L 0 : ℝ) / 3 ^ L with hP
  have hpos (L) : 0 ≤ P L := div_nonneg (by unfold T; positivity) (by positivity)
  have hq (L) : P L * 3 ^ L = T L 0 := div_mul_cancel₀ _ (by positivity)
  have hR (L : ℕ) : 3 * ((L : ℝ) + 2) * P (L + 2) = (2 * L + 3) * P (L + 1) + (L + 1) * P L := by
    have h : (((L + 2 : ℤ) * T (L + 2) 0 : ℤ) : ℝ) = ((2 * L + 3 : ℤ) * T (L + 1) 0 + 3 * (L + 1) * T L 0 : ℤ) :=
      mod_cast central L
    push_cast at h
    have q0 := hq L; have q1 := hq (L + 1); have q2 := hq (L + 2)
    rw [pow_succ] at q1; rw [pow_succ, pow_succ] at q2
    exact mul_right_cancel₀ (show (3 : ℝ) ^ L * 3 ≠ 0 by positivity)
      (by linear_combination ((L : ℝ) + 2) * q2 - (2 * L + 3) * q1 - 3 * (L + 1) * q0 + h)
  have hP0 : P 0 = 1 := by simp [hP, T, tri]
  have hP1 : P 1 = 1 / 3 := by simp [hP, T, tri]
  have hS (L : ℕ) : P (L + 1) ≤ P L ∧ (3 * (L : ℝ) + 1) * P L ≤ 3 * (L + 1) * P (L + 1) := by
    induction L with
    | zero => rw [hP0, hP1]; norm_num
    | succ L ih =>
      have := hR L; have := hpos L; have := hpos (L + 1); have : (0 : ℝ) ≤ L := by positivity
      push_cast; rw [show L + 1 + 1 = L + 2 by omega]
      have : ((L : ℝ) + 1) * P L ≤ (L + 3) * P (L + 1) := by
        nlinarith [mul_le_mul_of_nonneg_left ih.2 (show (0 : ℝ) ≤ L + 1 by positivity)]
      exact ⟨by nlinarith, by nlinarith⟩
  have hQ (L : ℕ) : ((L : ℝ) + 2) * P L ^ 3 ≤ 2 ∧ ((L : ℝ) + 3) * P (L + 1) ^ 3 ≤ 2 := by
    induction L with
    | zero => rw [hP0, hP1]; norm_num
    | succ L ih =>
      refine ⟨by push_cast; linarith [ih.2], ?_⟩
      have hd : 3 * ((L : ℝ) + 2) * P (L + 2) ≤ (3 * L + 4) * P L := by
        have := hR L; have := (hS L).1; nlinarith [hpos L, hpos (L + 1)]
      have hL : (0 : ℝ) ≤ L := by positivity
      have h1 : P (L + 2) ≤ (3 * L + 4) / (3 * L + 6) * P L := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
      have h2 : P (L + 2) ^ 3 ≤ ((3 * L + 4) / (3 * L + 6)) ^ 3 * P L ^ 3 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (hpos _) h1 3
      have h3 : ((L : ℝ) + 4) * ((3 * L + 4) / (3 * L + 6)) ^ 3 ≤ L + 2 := by
        rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg (L : ℝ), mul_nonneg hL (sq_nonneg (L : ℝ))]
      have h4 : ((L : ℝ) + 4) * P (L + 2) ^ 3 ≤ (L + 2) * P L ^ 3 :=
        (mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ L + 4)).trans
          (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h3 (pow_nonneg (hpos L) 3))
      push_cast; rw [show L + 1 + 1 = L + 2 by omega]; linarith [ih.1]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε ^ 3)
  refine ⟨N, fun L hL => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hpos L)]
  by_contra h
  have h1 : ε ^ 3 ≤ P L ^ 3 := pow_le_pow_left₀ hε.le (not_lt.1 h) 3
  have h2 : (2 : ℝ) < (L + 2) * ε ^ 3 := (div_lt_iff₀ (by positivity)).1 (hN.trans_le (by linarith [show (N : ℝ) ≤ L from mod_cast hL]))
  nlinarith [(hQ L).1, mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ L + 2 by positivity)]

theorem asymp : Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => (9 : ℝ) ^ n / 2) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have heq : ((fun n : ℕ => (a n : ℝ)) / fun n : ℕ => (9 : ℝ) ^ n / 2) =
      fun n => 1 - (T (2 * n) 0 : ℝ) / 3 ^ (2 * n) := funext fun n => by
    change (a n : ℝ) / (9 ^ n / 2) = _
    have h : (2 * (a n : ℝ) + T (2 * n) 0) = 9 ^ n := mod_cast two_a n
    have h9 : (9 : ℝ) ^ n = 3 ^ (2 * n) := by rw [pow_mul]; norm_num
    rw [← h9]; have : (0 : ℝ) < 9 ^ n := by positivity
    field_simp; linarith
  rw [heq]
  simpa using tendsto_const_nhds.sub (P_tendsto.comp (tendsto_atTop_atTop.2 fun b => ⟨b, fun m hm => by omega⟩))

end OMA.P_oeis_a212730

theorem OMA.solution : type_of% @OMA.S_oeis_a212730.main := ⟨OMA.P_oeis_a212730.recur, OMA.P_oeis_a212730.asymp⟩
