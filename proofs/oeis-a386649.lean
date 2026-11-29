import OMAStatements.S_oeis_a386649

/-! Proof of the conjecture of OEIS A386649. The top row has a single entry c ∈ {0, 1, 2}, so all rows have
average c, i.e. row i has sum c (i + 1). For c = 0 and c = 2 only the constant array qualifies; for c = 1 the
rows are independent, and the number of rows of length k over 0..2 with sum k is the coefficient of x^k in
(1 + x + x^2)^k (induction on k). Hence A214589(n) = 2 + Product_(k=1..n) A002426(k) = 2 + a(n). -/

namespace OMA.P_oeis_a386649

open OMA.S_oeis_a386649 Polynomial Classical

lemma rowcount (k s : ℕ) : (Finset.univ.filter (fun r : Fin k → Fin 3 => ∑ j, (r j : ℕ) = s)).card =
    ((1 + X + X ^ 2 : ℕ[X]) ^ k).coeff s := by
  induction k generalizing s with
  | zero =>
    rw [Finset.card_filter]
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp
    · simp [Polynomial.coeff_one, hs.ne, hs.ne']
  | succ k ih =>
    set P := ((1 + X + X ^ 2 : ℕ[X]) ^ k) with hP
    have hR : ((1 + X + X ^ 2 : ℕ[X]) ^ (k + 1)).coeff s =
        P.coeff s + (if 1 ≤ s then P.coeff (s - 1) else 0) + (if 2 ≤ s then P.coeff (s - 2) else 0) := by
      rw [pow_succ, ← hP, show P * (1 + X + X ^ 2) = P + P * X ^ 1 + P * X ^ 2 by ring,
        Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_X_pow']
    rw [hR, Finset.card_filter, ← (Fin.consEquiv (fun _ : Fin (k + 1) => Fin 3)).sum_comp, Fintype.sum_prod_type]
    have hcons : ∀ (c : Fin 3) (r' : Fin k → Fin 3),
        (Fin.consEquiv (fun _ : Fin (k + 1) => Fin 3)) (c, r') = Fin.cons c r' := fun _ _ => rfl
    have hsum : ∀ (c : Fin 3) (r' : Fin k → Fin 3),
        ∑ j : Fin (k + 1), (((Fin.cons c r' : Fin (k + 1) → Fin 3) j : Fin 3) : ℕ) = (c : ℕ) + ∑ j, (r' j : ℕ) := by
      intro c r'
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    simp only [hcons, hsum]
    have per : ∀ c : Fin 3, (∑ r' : Fin k → Fin 3, if (c : ℕ) + ∑ j, (r' j : ℕ) = s then 1 else 0) =
        if (c : ℕ) ≤ s then P.coeff (s - c) else 0 := by
      intro c
      split_ifs with hc
      · rw [← ih (s - c), Finset.card_filter]
        apply Finset.sum_congr rfl
        intro r' _
        congr 1
        apply propext
        omega
      · apply Finset.sum_eq_zero
        intro r' _
        rw [if_neg]
        omega
    rw [Finset.sum_congr rfl (fun c _ => per c), Fin.sum_univ_three]
    simp

lemma const_rows (k c : ℕ) (hc : c = 0 ∨ c = 2) :
    (Finset.univ.filter (fun r : Fin k → Fin 3 => ∑ j, (r j : ℕ) = c * k)).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨fun _ => ⟨c, by omega⟩, ?_⟩
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h
    funext j
    rcases hc with rfl | rfl
    · have h0 : ∀ i, r i = 0 := by simpa using h
      rw [h0 j]; rfl
    · have hle : ∀ i ∈ (Finset.univ : Finset (Fin k)), (r i : ℕ) ≤ 2 := fun i _ => by have := (r i).isLt; omega
      have hsum : ∑ i, (r i : ℕ) = ∑ _i : Fin k, 2 := by simp [h, mul_comm]
      have := (Finset.sum_eq_sum_iff_of_le hle).mp hsum j (Finset.mem_univ j)
      exact Fin.ext (by simpa using this)
  · rintro rfl
    simp [mul_comm]

/-- Arrays all of whose rows i have sum c (i + 1). -/
def Q (n : ℕ) (c : ℕ) (x : (i : Fin n) → Fin (i + 1) → Fin 3) : Prop := ∀ i : Fin n, ∑ j, (x i j : ℕ) = c * (i + 1)

lemma sameAvg_iff (n : ℕ) (hn : 1 ≤ n) (x : (i : Fin n) → Fin (i + 1) → Fin 3) :
    SameAvg x ↔ ∃ c : Fin 3, Q n c x := by
  constructor
  · intro h
    let i0 : Fin n := ⟨0, by omega⟩
    refine ⟨x i0 ⟨0, by simp [i0]⟩, ?_⟩
    intro i
    have h1 := h i i0
    have hs0 : (∑ j, ((x i0 j : ℕ) : ℚ)) = ((x i0 ⟨0, by simp [i0]⟩ : ℕ) : ℚ) := by
      have : Fintype.card (Fin (i0 + 1)) = 1 := by simp [i0]
      rw [Fintype.sum_eq_single ⟨0, by simp [i0]⟩]
      intro j hj
      exfalso; apply hj; apply Fin.ext; have := j.isLt; simp [i0] at this ⊢ <;> omega
    have hden : ((i0 : ℕ) : ℚ) + 1 = 1 := by simp [i0]
    rw [hs0, hden, div_one] at h1
    have hpos : ((i : ℕ) : ℚ) + 1 ≠ 0 := by positivity
    rw [div_eq_iff hpos] at h1
    exact_mod_cast h1
  · rintro ⟨c, hc⟩ i i'
    have hi : (∑ j, ((x i j : ℕ) : ℚ)) = (c : ℚ) * ((i : ℚ) + 1) := by exact_mod_cast hc i
    have hi' : (∑ j, ((x i' j : ℕ) : ℚ)) = (c : ℚ) * ((i' : ℚ) + 1) := by exact_mod_cast hc i'
    rw [hi, hi', mul_div_cancel_right₀ _ (by positivity : ((i : ℕ) : ℚ) + 1 ≠ 0),
      mul_div_cancel_right₀ _ (by positivity : ((i' : ℕ) : ℚ) + 1 ≠ 0)]

lemma Q_unique (n : ℕ) (hn : 1 ≤ n) (x : (i : Fin n) → Fin (i + 1) → Fin 3) (c c' : Fin 3)
    (h : Q n c x) (h' : Q n c' x) : c = c' := by
  have := (h ⟨0, by omega⟩).symm.trans (h' ⟨0, by omega⟩)
  apply Fin.ext
  simpa using this

lemma card_Q (n c : ℕ) : (Finset.univ.filter (Q n c)).card =
    ∏ i : Fin n, (Finset.univ.filter (fun r : Fin (i + 1) → Fin 3 => ∑ j, (r j : ℕ) = c * (i + 1))).card := by
  have e : Finset.univ.filter (Q n c) = Fintype.piFinset (fun i : Fin n =>
      Finset.univ.filter (fun r : Fin (i + 1) → Fin 3 => ∑ j, (r j : ℕ) = c * (i + 1))) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, Q]
  rw [e, Fintype.card_piFinset]

theorem main_proof : ∀ n : ℕ, 1 ≤ n → (a n : ℤ) = (A214589 n : ℤ) - 2 := by
  intro n hn
  have hA : A214589 n = ∑ c : Fin 3, (Finset.univ.filter (Q n c)).card := by
    unfold A214589
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    have h1 : ∀ x : (i : Fin n) → Fin (i + 1) → Fin 3, (if SameAvg x then 1 else 0) =
        ∑ c : Fin 3, if Q n c x then 1 else 0 := by
      intro x
      by_cases hx : SameAvg x
      · obtain ⟨c, hc⟩ := (sameAvg_iff n hn x).mp hx
        rw [if_pos hx, Finset.sum_eq_single c]
        · rw [if_pos hc]
        · intro c' _ hne; rw [if_neg (fun h => hne (Q_unique n hn x c c' hc h).symm)]
        · intro h; exact absurd (Finset.mem_univ c) h
      · rw [if_neg hx]
        symm
        apply Finset.sum_eq_zero
        intro c _
        rw [if_neg (fun h => hx ((sameAvg_iff n hn x).mpr ⟨c, h⟩))]
    rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.card_filter]
  have h0 : (Finset.univ.filter (Q n ((0 : Fin 3) : ℕ))).card = 1 := by
    rw [card_Q]
    apply Finset.prod_eq_one
    intro i _
    exact const_rows _ _ (by simp)
  have h2 : (Finset.univ.filter (Q n ((2 : Fin 3) : ℕ))).card = 1 := by
    rw [card_Q]
    apply Finset.prod_eq_one
    intro i _
    exact const_rows _ _ (by simp)
  have h1 : (Finset.univ.filter (Q n ((1 : Fin 3) : ℕ))).card = ∏ i : Fin n, A002426 (i + 1) := by
    rw [card_Q]
    apply Finset.prod_congr rfl
    intro i _
    rw [show ((1 : Fin 3) : ℕ) * ((i : ℕ) + 1) = (i : ℕ) + 1 by simp, rowcount]
    rfl
  have ha : a n = ∏ i : Fin n, A002426 (i + 1) := by
    unfold a
    rw [Finset.prod_range_succ', Fin.prod_univ_eq_prod_range (fun i => A002426 (i + 1))]
    simp [A002426]
  rw [hA, Fin.sum_univ_three, h0, h2, h1, ha]
  push_cast
  ring

end OMA.P_oeis_a386649

theorem OMA.solution : type_of% @OMA.S_oeis_a386649.main :=
  OMA.P_oeis_a386649.main_proof
