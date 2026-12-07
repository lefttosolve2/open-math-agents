import OMAStatements.S_oeis_a275138

section
open OMA.S_oeis_a275138 PowerSeries Finset

private abbrev R := Fin 4 → Fin 3
private abbrev Q := Fin 2 → Fin 3
private def proj (c : R) : Q := fun j => c ⟨j, by omega⟩
private def col (r : R) (c : ℤ) : Option (Fin 3) := if h : 0 ≤ c ∧ c < 4 then some (r ⟨c.toNat, by omega⟩) else none
private def colQ (r : Q) (c : ℤ) : Option (Fin 3) := if h : 0 ≤ c ∧ c < 2 then some (r ⟨c.toNat, by omega⟩) else none
private def rowN {m : ℕ} (y : Fin m → R) (k : ℕ) : Option R := if h : k < m then some (y ⟨k, h⟩) else none

private def rowCond (q2 q1 : Option Q) (c : R) : Prop :=
  ∀ j : Fin 4, q2.bind (colQ · ((j : ℤ) + -2)) ≠ some (c j) ∧ q1.bind (colQ · ((j : ℤ) + -2)) ≠ some (c j) ∧ col c ((j : ℤ) + -1) ≠ some (c j)
private instance (q2 q1 : Option Q) : DecidablePred (rowCond q2 q1) := fun _ => by unfold rowCond; infer_instance

private def VR (q2 q1 : Option Q) {m : ℕ} (y : Fin m → R) : Prop :=
  ∀ i : Fin m, rowCond (if (i : ℕ) = 0 then q2 else if (i : ℕ) = 1 then q1 else (rowN y (i - 2)).map proj)
    (if (i : ℕ) = 0 then q1 else (rowN y (i - 1)).map proj) (y i)
private instance (q2 q1 : Option Q) {m : ℕ} : DecidablePred (VR q2 q1 (m := m)) := fun _ => by unfold VR; infer_instance

private def rowOK (c : R) : Prop := ∀ (j : Fin 4) (w : Fin 3), w < c j → ∃ j' : Fin 4, j' < j ∧ c j' = w
private instance : DecidablePred rowOK := fun _ => by unfold rowOK; infer_instance

private def F (q2 q1 : Option Q) (n : ℕ) : ℕ := (univ.filter fun x : Fin n → R => VR q2 q1 x).card

private lemma VR_cons (q2 q1 : Option Q) {m : ℕ} (c : R) (x : Fin m → R) :
    VR q2 q1 (Fin.cons c x : Fin (m + 1) → R) ↔ rowCond q2 q1 c ∧ VR q1 (some (proj c)) x := by
  have hrN (k : ℕ) : rowN (Fin.cons c x : Fin (m + 1) → R) k = if k = 0 then some c else rowN x (k - 1) := by
    unfold rowN; by_cases h0 : k = 0; · subst h0; rfl
    · rw [if_neg h0]; by_cases hk : k < m + 1
      · rw [dif_pos hk, dif_pos (by omega), show (⟨k, hk⟩ : Fin (m + 1)) = Fin.succ ⟨k - 1, by omega⟩ by ext; simp; omega, Fin.cons_succ]
      · rw [dif_neg hk, dif_neg (by omega)]
  unfold VR; rw [Fin.forall_fin_succ]
  refine and_congr (by simp) (forall_congr' fun i => ?_)
  simp only [Fin.val_succ, Fin.cons_succ, hrN, show (i : ℕ) + 1 - 2 = (i : ℕ) - 1 by omega, show (i : ℕ) + 1 - 1 = (i : ℕ) by omega,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_eq_right]
  have e2 : (if (i : ℕ) = 0 then q1 else Option.map proj (if (i : ℕ) - 1 = 0 then some c else rowN x ((i : ℕ) - 1 - 1))) =
      (if (i : ℕ) = 0 then q1 else if (i : ℕ) = 1 then some (proj c) else Option.map proj (rowN x ((i : ℕ) - 2))) := by
    rw [show (i : ℕ) - 1 - 1 = (i : ℕ) - 2 by omega]; split_ifs <;> first | rfl | omega
  have e1 : Option.map proj (if (i : ℕ) = 0 then some c else rowN x ((i : ℕ) - 1)) =
      (if (i : ℕ) = 0 then some (proj c) else Option.map proj (rowN x ((i : ℕ) - 1))) := by split_ifs <;> rfl
  rw [e2, e1]

private lemma card_cons' {n : ℕ} (P : (Fin (n + 1) → R) → Prop) [DecidablePred P] :
    (univ.filter P).card = ∑ d : R, (univ.filter fun x : Fin n → R => P (Fin.cons d x)).card := by
  simp only [card_filter]; rw [← (Fin.consEquiv fun _ => R).sum_comp, Fintype.sum_prod_type]; rfl

private lemma F_succ (q2 q1 : Option Q) (n : ℕ) :
    F q2 q1 (n + 1) = ∑ c : R, if rowCond q2 q1 c then F q1 (some (proj c)) n else 0 := by
  unfold F; rw [card_cons']; refine sum_congr rfl fun c _ => ?_; simp only [VR_cons]
  split_ifs with h
  · congr 1; ext x; simp [h]
  · rw [card_eq_zero, filter_eq_empty_iff]; intro x _ hx; exact h hx.1

private def cls : Option Q → Q → Fin 6
  | none, _ => 0
  | some a, b => if a 0 = b 0 ∧ a 1 = b 1 then 0 else if a 0 = b 1 ∧ a 1 = b 0 then 5
      else if a 0 = b 1 then 1 else if a 1 = b 0 then 2 else if a 0 = b 0 then 3 else 4

private def cnt : ℕ → Fin 6 → ℕ
  | 0, _ => 1
  | n + 1, 0 => 3 * cnt n 1 + 2 * cnt n 2 + 2 * cnt n 3 + cnt n 0 + cnt n 4 + 3 * cnt n 5
  | n + 1, 1 => cnt n 1 + cnt n 0 + cnt n 4 + cnt n 5
  | n + 1, 2 => cnt n 1 + cnt n 2 + cnt n 3 + cnt n 5
  | n + 1, 3 => 2 * cnt n 1 + cnt n 2 + cnt n 3 + cnt n 0 + cnt n 4 + 2 * cnt n 5
  | n + 1, 4 => 2 * cnt n 1 + 2 * cnt n 2 + 2 * cnt n 3 + 2 * cnt n 5
  | n + 1, 5 => 0

private lemma F_cls (n : ℕ) : ∀ (q2 : Option Q) (q1 : Q), q1 0 ≠ q1 1 → (∀ a, q2 = some a → a 0 ≠ a 1) → F q2 (some q1) n = cnt n (cls q2 q1) := by
  have hstep : ∀ (q2 : Option Q) (q1 : Q) (k : Fin 6), q1 0 ≠ q1 1 → (∀ a, q2 = some a → a 0 ≠ a 1) →
      (univ.filter fun c : R => rowCond q2 (some q1) c ∧ cls (some q1) (proj c) = k).card =
        match cls q2 q1, k with
        | 0, 0 => 1 | 0, 1 => 3 | 0, 2 => 2 | 0, 3 => 2 | 0, 4 => 1 | 0, 5 => 3
        | 1, 0 => 1 | 1, 1 => 1 | 1, 4 => 1 | 1, 5 => 1
        | 2, 1 => 1 | 2, 2 => 1 | 2, 3 => 1 | 2, 5 => 1
        | 3, 0 => 1 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 1 | 3, 4 => 1 | 3, 5 => 2
        | 4, 1 => 2 | 4, 2 => 2 | 4, 3 => 2 | 4, 5 => 2
        | _, _ => 0 := by decide +kernel
  have hne : ∀ (q2 : Option Q) (q1 : Q) (c : R), rowCond q2 (some q1) c → (proj c) 0 ≠ (proj c) 1 := by decide +kernel
  induction n with
  | zero => intro q2 q1 _ _; unfold F; rw [card_filter, Fintype.sum_unique]; simp [VR, cnt]
  | succ n ih =>
    intro q2 q1 h1 h2; rw [F_succ]
    have hs : ∑ c : R, (if rowCond q2 (some q1) c then F (some q1) (some (proj c)) n else 0) =
        ∑ k : Fin 6, (univ.filter fun c : R => rowCond q2 (some q1) c ∧ cls (some q1) (proj c) = k).card * cnt n k := by
      rw [← sum_filter, ← sum_fiberwise_of_maps_to (t := (univ : Finset (Fin 6))) (fun _ _ => mem_univ _) (g := fun c => cls (some q1) (proj c))]
      refine sum_congr rfl fun k _ => ?_
      rw [filter_filter, show ∑ c ∈ univ.filter (fun c => rowCond q2 (some q1) c ∧ cls (some q1) (proj c) = k), F (some q1) (some (proj c)) n =
          ∑ _c ∈ univ.filter (fun c => rowCond q2 (some q1) c ∧ cls (some q1) (proj c) = k), cnt n k from
        sum_congr rfl fun c hc => by obtain ⟨hr, hk⟩ := (mem_filter.1 hc).2; rw [ih (some q1) (proj c) (hne q2 q1 c hr) (by rintro _ ⟨⟩; exact h1), hk],
        sum_const, smul_eq_mul]
    rw [hs, Fin.sum_univ_six]; simp only [hstep q2 q1 _ h1 h2]
    generalize cls q2 q1 = k; fin_cases k <;> simp [cnt] <;> omega

private lemma a_cnt (n : ℕ) : a (n + 1) = 4 * cnt n 0 := by
  have hc0 : ∀ (A : Fin (n + 1) → R), (NoEqualAtOffsets A ∧ NewValuesInOrder A) ↔ rowOK (A 0) ∧ VR none none A := fun A => by
    have hVR : NoEqualAtOffsets A ↔ VR none none A := by
      unfold NoEqualAtOffsets VR rowCond; refine forall_congr' fun i => ?_
      have hcol (r : R) (j : Fin 4) : col r ((j : ℤ) + -2) = colQ (proj r) ((j : ℤ) + -2) := by unfold col colQ proj; split_ifs <;> first | rfl | omega
      have hbp (o : Option R) (j : Fin 4) : (o.map proj).bind (colQ · ((j : ℤ) + -2)) = o.bind (col · ((j : ℤ) + -2)) := by cases o <;> simp [hcol]
      have hent (r c : ℤ) : entry A r c = (if h : 0 ≤ r ∧ r < n + 1 then some (A ⟨r.toNat, by omega⟩) else none).bind (col · c) := by
        unfold entry col; push_cast; split_ifs <;> simp_all
      have hrm (d : ℕ) : (if h : 0 ≤ (i : ℤ) + -(d : ℤ) ∧ (i : ℤ) + -(d : ℤ) < n + 1 then some (A ⟨((i : ℤ) + -(d : ℤ)).toNat, by omega⟩) else none) =
          if (i : ℕ) < d then none else rowN A (i - d) := by
        unfold rowN; by_cases h : (i : ℕ) < d; · rw [if_pos h, dif_neg (by omega)]
        · rw [if_neg h, dif_pos (by omega), dif_pos (by omega)]; congr 2; ext; simp; omega
      have e2 : (if (i : ℕ) = 0 then (none : Option Q) else if (i : ℕ) = 1 then none else (rowN A (i - 2)).map proj) =
          (if h : 0 ≤ (i : ℤ) + -2 ∧ (i : ℤ) + -2 < n + 1 then some (A ⟨((i : ℤ) + -2).toNat, by omega⟩) else none).map proj := by
        have := hrm 2; simp only [Nat.cast_ofNat] at this; rw [this]; split_ifs <;> first | rfl | omega
      have e1 : (if (i : ℕ) = 0 then (none : Option Q) else (rowN A (i - 1)).map proj) =
          (if h : 0 ≤ (i : ℤ) + -1 ∧ (i : ℤ) + -1 < n + 1 then some (A ⟨((i : ℤ) + -1).toNat, by omega⟩) else none).map proj := by
        have := hrm 1; simp only [Nat.cast_one] at this; rw [this]; split_ifs <;> first | rfl | omega
      rw [e2, e1]; refine forall_congr' fun j => ?_
      simp only [offsets, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hbp, hent]
      rw [dif_pos (by omega : 0 ≤ (i : ℤ) + 0 ∧ (i : ℤ) + 0 < n + 1), Option.bind_some, show (⟨((i : ℤ) + 0).toNat, by omega⟩ : Fin (n + 1)) = i by ext; simp]
    rw [hVR, and_comm]; refine and_congr_left fun hvr => ⟨fun h j w hw => ?_, fun h i j w hw => ?_⟩
    · obtain ⟨i', j', h1, h2⟩ := h 0 j w hw
      have hi' : i' = 0 := Fin.ext (by have := j.isLt; have := j'.isLt; change 4 * i'.val + j'.val < 4 * 0 + j.val at h1; rw [Fin.val_zero]; omega)
      subst hi'; exact ⟨j', by simp at h1; exact h1, h2⟩
    · by_cases hi : i = 0
      · subst hi; obtain ⟨j', h1, h2⟩ := h j w hw; exact ⟨0, j', by simp; exact h1, h2⟩
      · have h01 : A 0 0 = 0 ∧ A 0 1 = 1 := by
          have h0 : A 0 0 = 0 := by by_contra hne; obtain ⟨j', hj', _⟩ := h 0 0 (by omega); omega
          have hne : A 0 0 ≠ A 0 1 := by have := (hvr 0 1).2.2; unfold col at this; simp at this; exact this
          have h1 : A 0 1 = 1 := by
            by_contra h1; have hlt : (1 : Fin 3) < A 0 1 := by omega
            obtain ⟨j', hj', he⟩ := h 1 1 hlt; have : j' = 0 := Fin.ext (by omega); subst this; omega
          exact ⟨h0, h1⟩
        have hw2 : w = 0 ∨ w = 1 := by omega
        have hi0 : 0 < (i : ℕ) := Nat.pos_of_ne_zero fun e => hi (Fin.ext e)
        have hjlt := j.isLt
        rcases hw2 with rfl | rfl
        · exact ⟨0, 0, by change 4 * (0 : ℕ) + 0 < 4 * (i : ℕ) + j; omega, h01.1⟩
        · exact ⟨0, 1, by change 4 * (0 : ℕ) + 1 < 4 * (i : ℕ) + j; omega, h01.2⟩
  unfold a; rw [show univ.filter (fun A : Fin (n + 1) → R => NoEqualAtOffsets A ∧ NewValuesInOrder A) =
    univ.filter (fun A : Fin (n + 1) → R => rowOK (A 0) ∧ VR none none A) from filter_congr fun A _ => hc0 A, card_cons']
  have h1 : ∀ c : R, (univ.filter fun x : Fin n → R => rowOK c ∧ VR none none (Fin.cons c x)).card =
      if rowOK c ∧ rowCond none none c then cnt n 0 else 0 := fun c => by
    simp only [VR_cons]
    split_ifs with h
    · have hne : (proj c) 0 ≠ (proj c) 1 := by have := (h.2 1).2.2; unfold col at this; simp [proj] at this ⊢; exact this
      rw [show (univ.filter fun x : Fin n → R => rowOK c ∧ rowCond none none c ∧ VR none (some (proj c)) x) =
          univ.filter (VR none (some (proj c))) by ext; simp [h], ← F, F_cls n none (proj c) hne (by simp), cls]
    · rw [card_eq_zero, filter_eq_empty_iff]; intro x _ hx; exact h ⟨hx.1, hx.2.1⟩
  simp only [Fin.cons_zero, h1, sum_ite, sum_const_zero, sum_const, add_zero, smul_eq_mul]
  rw [show (univ.filter fun c : R => rowOK c ∧ rowCond none none c).card = 4 by decide +kernel]

private lemma a_rec (m : ℕ) : a (m + 4) = 4 * a (m + 3) + 4 * a (m + 2) := by
  rw [a_cnt (m + 3), a_cnt (m + 2), a_cnt (m + 1)]
  simp only [cnt]; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a275138.main := by
  have a1 : a 1 = 4 := by rw [a_cnt 0]; rfl
  have a2 : a 2 = 48 := by rw [a_cnt 1]; rfl
  have a3 : a 3 = 224 := by rw [a_cnt 2]; rfl
  refine ⟨?_, fun n hn => ?_⟩
  · set s : PowerSeries ℤ := PowerSeries.mk fun n => if n = 0 then 0 else (a n : ℤ)
    rw [show (1 - 4 * X - 4 * X ^ 2) * s = s - (s * C 4) * X ^ 1 - (s * C 4) * X ^ 2 by simp only [pow_one, map_ofNat]; ring,
      show (4 * X * (1 + 8 * X + 4 * X ^ 2) : PowerSeries ℤ) = C 4 * X ^ 1 + C 32 * X ^ 2 + C 16 * X ^ 3 by simp only [pow_one, map_ofNat]; ring]
    ext n; simp only [map_add, map_sub, coeff_mul_X_pow', coeff_mul_C, coeff_C, s, coeff_mk]
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | rfl | rfl | h
    · simp
    · simp [a1]
    · simp [a1, a2]
    · simp [a1, a2, a3]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      have := a_rec m; simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]; simp; omega
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    let T (k : ℕ) : ℝ := 2 * ((2 - 2 * Real.sqrt 2) ^ k + (2 * (1 + Real.sqrt 2)) ^ k)
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hT (j : ℕ) : T (j + 2) = 4 * T (j + 1) + 4 * T j := by
      have ha : (2 - 2 * Real.sqrt 2) ^ 2 = 4 * (2 - 2 * Real.sqrt 2) + 4 := by linear_combination 4 * hs
      have hb : (2 * (1 + Real.sqrt 2)) ^ 2 = 4 * (2 * (1 + Real.sqrt 2)) + 4 := by linear_combination 4 * hs
      dsimp only [T]; linear_combination 2 * (2 - 2 * Real.sqrt 2) ^ j * ha + 2 * (2 * (1 + Real.sqrt 2)) ^ j * hb
    suffices ∀ m, (a (m + 2) : ℝ) = T (m + 2) ∧ (a (m + 3) : ℝ) = T (m + 3) from (this m).1
    intro k; induction k with
    | zero => exact ⟨by rw [a2]; dsimp [T]; push_cast; linear_combination (-16 : ℝ) * hs, by rw [a3]; dsimp [T]; push_cast; linear_combination (-96 : ℝ) * hs⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hr : (a (k + 4) : ℝ) = 4 * a (k + 3) + 4 * a (k + 2) := by exact_mod_cast a_rec k
      rw [hT (k + 2), show k + 1 + 3 = k + 4 by omega, hr, show k + 2 + 1 = k + 3 by omega, ih.1, ih.2]

end
