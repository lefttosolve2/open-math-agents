import OMAStatements.S_arxiv_2412_09797

open OMA.S_arxiv_2412_09797

private theorem eval_cons {G : Type} [Monoid G] (σ : ℕ → G) (a : ℕ) (w : List ℕ) :
    eval σ (a :: w) = σ a * eval σ w := rfl

private theorem eval_append {G : Type} [Monoid G] (σ : ℕ → G) (u v : List ℕ) :
    eval σ (u ++ v) = eval σ u * eval σ v := by
  simp only [eval, List.map_append, List.prod_append]

private theorem eval_commute {G : Type} [Monoid G] (σ : ℕ → G) (a : ℕ) (w : List ℕ)
    (h : ∀ i ∈ w, σ i * σ a = σ a * σ i) :
    eval σ w * σ a = σ a * eval σ w := by
  induction w with
  | nil => simp [eval]
  | cons i w ih =>
      rw [eval_cons, mul_assoc, ih (fun j hj => h j (List.mem_cons_of_mem _ hj)),
        ← mul_assoc, h i List.mem_cons_self, mul_assoc]

private theorem outcome_after_range {n a k : ℕ} {rest : List ℕ} (ha : 1 < a)
    (hk : 1 ≤ k) (hrest : 1 ∉ rest) :
    outcome n (a :: (List.range' 1 k ++ rest)) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 1 l, List.range'_succ]
  exact Or.inr (Or.inr ⟨[a], List.range' 2 l ++ rest, rfl, by simp,
    by simp [Nat.ne_of_lt ha], by simp [hrest]⟩)

private theorem forward {G : Type} [Monoid G] {n : ℕ} (σ : ℕ → G)
    (commute : ∀ i j, 1 ≤ i → j ≤ 2 * n → i + 2 ≤ j → σ i * σ j = σ j * σ i)
    (braid : ∀ i, 1 ≤ i → i + 1 ≤ 2 * n →
      σ i * σ (i + 1) * σ i = σ (i + 1) * σ i * σ (i + 1))
    (tail : List ℕ) (m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ 2 * n)
    (htail : ∀ i ∈ tail, 1 < i ∧ i ≤ 2 * n) :
    ∃ w, (∀ i ∈ w, 1 ≤ i ∧ i ≤ 2 * n) ∧ w.length = m + tail.length ∧
      eval σ w = eval σ (List.range' 1 m ++ tail) ∧ outcome n w := by
  have rangeBounds {k : ℕ} (hk : k ≤ 2 * n) :
      ∀ i ∈ List.range' 1 k, 1 ≤ i ∧ i ≤ 2 * n := by
    intro i hi
    have := List.mem_range'_1.mp hi
    omega
  have extend (k : ℕ) : List.range' 1 (k + 1) = List.range' 1 k ++ [k + 1] := by
    rw [← List.range'_append_1, Nat.add_comm 1 k]
    rfl
  induction tail generalizing m with
  | nil =>
      exact ⟨List.range' 1 m, rangeBounds hmn, by simp, by simp, Or.inl ⟨m, hm, hmn, rfl⟩⟩
  | cons j rest ih =>
      obtain ⟨hj, hjn⟩ := htail j List.mem_cons_self
      have hrest i (hi : i ∈ rest) := htail i (List.mem_cons_of_mem _ hi)
      have hrestOne : 1 ∉ rest := fun hi => (Nat.lt_irrefl 1) (hrest 1 hi).1
      rcases Nat.lt_trichotomy j m with hjm | hjm | hmj
      · -- Move the new letter left to the adjacent pair, then braid.
        let lower := List.range' 1 (j - 1)
        let upper := List.range' (j + 2) (m - (j + 1))
        have hsplit : List.range' 1 m = lower ++ j :: (j + 1) :: upper := by
          calc
            List.range' 1 m = List.range' 1 ((j - 1) + (m - (j + 1) + 2)) := by
              exact congrArg (fun k => List.range' 1 k) (by omega)
            _ = _ := by
              rw [← List.range'_append_1, show 1 + (j - 1) = j by omega]
              rfl
        have commuteUpper : eval σ upper * σ j = σ j * eval σ upper := by
          apply eval_commute
          intro i hi
          have := List.mem_range'_1.mp hi
          exact (commute j i (by omega) (by omega) (by omega)).symm
        have commuteLower : eval σ lower * σ (j + 1) = σ (j + 1) * eval σ lower := by
          apply eval_commute
          intro i hi
          have := List.mem_range'_1.mp hi
          exact commute i (j + 1) (by omega) (by omega) (by omega)
        refine ⟨(j + 1) :: (lower ++ j :: (j + 1) :: (upper ++ rest)), ?_, ?_, ?_, ?_⟩
        · intro i hi
          simp only [List.mem_cons, List.mem_append] at hi
          rcases hi with rfl | hi | rfl | rfl | hi | hi
          · omega
          · exact rangeBounds (by omega) i hi
          · omega
          · omega
          · have := List.mem_range'_1.mp hi
            omega
          · have := hrest i hi
            omega
        · simp only [lower, upper, List.length_cons, List.length_append, List.length_range']
          omega
        · rw [hsplit]
          simp only [List.append_assoc, List.cons_append, eval_cons, eval_append]
          rw [← mul_assoc (σ (j + 1)) (eval σ lower), ← commuteLower,
            ← mul_assoc (eval σ upper) (σ j), commuteUpper]
          simpa only [mul_assoc] using congrArg
            (fun v => eval σ lower * (v * (eval σ upper * eval σ rest)))
            (braid j (by omega) (by omega)).symm
        · apply outcome_after_range (by omega) (by omega)
          simp [upper, hrestOne, show 1 ≠ j by omega, show j ≠ 0 by omega,
            show ¬ j + 2 ≤ 1 by omega]
      · subst j
        have hm' : m - 1 + 1 = m := by omega
        have hsplit : List.range' 1 m = List.range' 1 (m - 1) ++ [m] := by
          simpa only [hm'] using extend (m - 1)
        refine ⟨List.range' 1 m ++ m :: rest, ?_, by simp, rfl, Or.inr (Or.inl
          ⟨List.range' 1 (m - 1), rest, m, hj, hjn, ?_⟩)⟩
        · intro i hi
          rcases List.mem_append.mp hi with hi | hi
          · exact rangeBounds hmn i hi
          · have := htail i hi
            omega
        · rw [hsplit, List.append_assoc]
          rfl
      · by_cases hnext : j = m + 1
        · subst j
          obtain ⟨w, hw, hlen, heval, ho⟩ := ih (m + 1) (by omega) hjn hrest
          refine ⟨w, hw, ?_, ?_, ho⟩
          · simp only [List.length_cons]
            omega
          · simpa only [extend, List.append_assoc, List.singleton_append] using heval
        · have hmove : eval σ (List.range' 1 m) * σ j =
              σ j * eval σ (List.range' 1 m) := by
            apply eval_commute
            intro i hi
            have := List.mem_range'_1.mp hi
            exact commute i j (by omega) hjn (by omega)
          refine ⟨j :: (List.range' 1 m ++ rest), ?_, ?_, ?_, outcome_after_range hj hm hrestOne⟩
          · intro i hi
            simp only [List.mem_cons, List.mem_append] at hi
            rcases hi with rfl | hi | hi
            · omega
            · exact rangeBounds hmn i hi
            · have := hrest i hi
              omega
          · simp only [List.length_cons, List.length_append, List.length_range']
            omega
          · simp only [eval_cons, eval_append, ← mul_assoc, hmove]

private theorem eval_op {G : Type} [Monoid G] (σ : ℕ → G) (w : List ℕ) :
    eval (fun i => MulOpposite.op (σ i)) w = MulOpposite.op (eval σ w.reverse) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      rw [eval_cons, ih, ← MulOpposite.op_mul, List.reverse_cons, eval_append]
      simp [eval]

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_09797.main := by
  intro G _ n σ commute braid hn tail htail
  have forwardOne {M : Type} [Monoid M] (τ : ℕ → M)
      (hc : ∀ i j, 1 ≤ i → j ≤ 2 * n → i + 2 ≤ j → τ i * τ j = τ j * τ i)
      (hb : ∀ i, 1 ≤ i → i + 1 ≤ 2 * n →
        τ i * τ (i + 1) * τ i = τ (i + 1) * τ i * τ (i + 1))
      (suffix : List ℕ) (hsuffix : ∀ i ∈ suffix, 1 < i ∧ i ≤ 2 * n) :
      ∃ w, (∀ i ∈ w, 1 ≤ i ∧ i ≤ 2 * n) ∧ w.length = suffix.length + 1 ∧
        eval τ w = eval τ (1 :: suffix) ∧ outcome n w := by
    simpa only [show List.range' 1 1 = [1] by rfl, List.singleton_append,
      Nat.add_comm 1 suffix.length] using forward τ hc hb suffix 1 (by decide) hn hsuffix
  refine ⟨forwardOne σ commute braid tail htail, ?_⟩
  let τ := fun i => MulOpposite.op (σ i)
  have hc (i j : ℕ) (hi : 1 ≤ i) (hj : j ≤ 2 * n) (hij : i + 2 ≤ j) :
      τ i * τ j = τ j * τ i := by
    apply MulOpposite.unop_injective
    exact (commute i j hi hj hij).symm
  have hb (i : ℕ) (hi : 1 ≤ i) (hi' : i + 1 ≤ 2 * n) :
      τ i * τ (i + 1) * τ i = τ (i + 1) * τ i * τ (i + 1) := by
    apply MulOpposite.unop_injective
    exact (mul_assoc _ _ _).symm.trans ((braid i hi hi').trans (mul_assoc _ _ _))
  have hreverse : ∀ i ∈ tail.reverse, 1 < i ∧ i ≤ 2 * n :=
    fun i hi => htail i (List.mem_reverse.mp hi)
  obtain ⟨w, hw, hlen, heval, ho⟩ := forwardOne τ hc hb tail.reverse hreverse
  refine ⟨w.reverse, ?_, by simpa only [List.length_reverse] using hlen, ?_, by simpa using ho⟩
  · intro i hi
    exact hw i (List.mem_reverse.mp hi)
  · change eval (fun i => MulOpposite.op (σ i)) w =
      eval (fun i => MulOpposite.op (σ i)) (1 :: tail.reverse) at heval
    simp only [eval_op, List.reverse_cons, List.reverse_reverse] at heval
    exact MulOpposite.op_injective heval
