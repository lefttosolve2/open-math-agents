import OMAStatements.S_mo_218964

/-!
Yes. A covering semigroup is built from words (lists) over `A`.

A word is read from the left into a buffer of fewer than `n` letters; whenever the buffer
reaches `n` letters it is contracted to one letter by `f` (`step`, `run`). Two words `u`, `v` are
identified (`rel`) when, for every starting buffer `b` and every continuation `q`, the buffers
`run b (u ++ q)` and `run b (v ++ q)` are equal as soon as one of them is a single letter. This is
a congruence for concatenation, single letters are only identified with themselves (read them
into the empty buffer), and the one-letter word `f x` is identified with the word `x 0 ... x (n-1)`
by one application of the `n`-ary associativity (`assoc_list`, `rel_block`).
-/

universe u

namespace OMA.Cov

open OMA.S_mo_218964

variable {A : Type u} (n : ℕ) (f : (Fin n → A) → A) (a₀ : A)

/-- `f` applied to the first `n` entries of a list. -/
def F (l : List A) : A := f (fun i => l.getD i a₀)

/-- Feed one letter to a buffer; a buffer of `n` letters is contracted by `f`. -/
def step (b : List A) (a : A) : List A :=
  if (b ++ [a]).length = n then [F n f a₀ (b ++ [a])] else b ++ [a]

/-- Feed a list of letters to a buffer. -/
def run (b l : List A) : List A := l.foldl (step n f a₀) b

theorem run_nil (b : List A) : run n f a₀ b [] = b := rfl

theorem run_cons (b : List A) (a : A) (l : List A) :
    run n f a₀ b (a :: l) = run n f a₀ (step n f a₀ b a) l := rfl

theorem run_append (b l₁ l₂ : List A) :
    run n f a₀ b (l₁ ++ l₂) = run n f a₀ (run n f a₀ b l₁) l₂ := by
  simp [run, List.foldl_append]

theorem run_short (b l : List A) (h : b.length + l.length < n) :
    run n f a₀ b l = b ++ l := by
  induction l generalizing b with
  | nil => simp [run_nil]
  | cons a l ih =>
    simp only [List.length_cons] at h
    have hs : step n f a₀ b a = b ++ [a] := by
      unfold step
      rw [if_neg]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    rw [run_cons, hs, ih]
    · simp
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega

theorem run_full (b l : List A) (h : b.length + l.length = n) (hl : l ≠ []) :
    run n f a₀ b l = [F n f a₀ (b ++ l)] := by
  induction l generalizing b with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    simp only [List.length_cons] at h
    by_cases hl' : l = []
    · subst hl'
      simp only [List.length_nil] at h
      have hs : step n f a₀ b a = [F n f a₀ (b ++ [a])] := by
        unfold step
        rw [if_pos]
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      rw [run_cons, hs, run_nil]
    · have hpos : 0 < l.length := List.length_pos_iff.mpr hl'
      have hs : step n f a₀ b a = b ++ [a] := by
        unfold step
        rw [if_neg]
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      have hlen : (b ++ [a]).length + l.length = n := by
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      rw [run_cons, hs, ih (b ++ [a]) hlen hl']
      simp

theorem run_length (hn : 2 ≤ n) (b l : List A) (h : b.length < n) :
    (run n f a₀ b l).length < n := by
  induction l generalizing b with
  | nil => simpa [run_nil] using h
  | cons a l ih =>
    rw [run_cons]
    apply ih
    unfold step
    split_ifs with hc
    · simp only [List.length_cons, List.length_nil]
      omega
    · simp only [List.length_append, List.length_cons, List.length_nil] at hc ⊢
      omega

/-- The `n`-ary associativity, read on lists: in a word `b ++ w₁ ++ w₂ ++ q` of `2 n - 1` letters
the block `w₁ ++ w₂` may be contracted first, or the block `b ++ w₁`. -/
theorem assoc_list (hf : IsNarySemigroup n f) (b w₁ w₂ q : List A)
    (h1 : b.length + w₁.length = n) (h2 : w₂.length = b.length)
    (h3 : b.length + q.length + 1 = n) :
    F n f a₀ (b ++ F n f a₀ (w₁ ++ w₂) :: q) =
      F n f a₀ (F n f a₀ (b ++ w₁) :: (w₂ ++ q)) := by
  have hi : b.length < n := by omega
  obtain ⟨x, hx⟩ : ∃ x : Fin (2 * n - 1) → A,
      x = fun k : Fin (2 * n - 1) => (b ++ (w₁ ++ (w₂ ++ q))).getD (k : ℕ) a₀ := ⟨_, rfl⟩
  have key := hf x b.length hi
  have e1 : block n b.length x hi = fun l : Fin n => (w₁ ++ w₂).getD l a₀ := by
    funext l
    have hl := l.isLt
    simp only [block, hx]
    rw [List.getD_append_right _ _ _ _ (by omega)]
    rw [show b.length + (l : ℕ) - b.length = (l : ℕ) by omega]
    rw [← List.append_assoc]
    exact List.getD_append _ _ _ _ (by simp only [List.length_append]; omega)
  have e3 : ∀ h0 : 0 < n, block n 0 x h0 = fun l : Fin n => (b ++ w₁).getD l a₀ := by
    intro h0
    funext l
    have hl := l.isLt
    simp only [block, hx, Nat.zero_add]
    rw [← List.append_assoc]
    exact List.getD_append _ _ _ _ (by simp only [List.length_append]; omega)
  have e2 : ∀ c : A, replaceBlock n b.length x c = fun k : Fin n => (b ++ c :: q).getD k a₀ := by
    intro c
    funext k
    have hk := k.isLt
    simp only [replaceBlock, hx]
    split_ifs with c1 c2
    · rw [List.getD_append _ _ _ _ c1, List.getD_append _ _ _ _ c1]
    · rw [List.getD_append_right _ _ _ _ (by omega), c2, Nat.sub_self]
      rfl
    · rw [List.getD_append_right _ _ _ _ (by omega),
        List.getD_append_right _ _ _ _ (by omega),
        List.getD_append_right _ _ _ _ (by omega),
        List.getD_append_right _ _ _ _ (by omega)]
      obtain ⟨j, hj⟩ : ∃ j, (k : ℕ) - b.length = j + 1 := ⟨(k : ℕ) - b.length - 1, by omega⟩
      rw [hj, List.getD_cons_succ]
      congr 1
      omega
  have e4 : ∀ c : A, replaceBlock n 0 x c = fun k : Fin n => (c :: (w₂ ++ q)).getD k a₀ := by
    intro c
    funext k
    have hk := k.isLt
    simp only [replaceBlock, hx]
    split_ifs with c1 c2
    · omega
    · rw [c2]
      rfl
    · obtain ⟨j, hj⟩ : ∃ j, (k : ℕ) = j + 1 := ⟨(k : ℕ) - 1, by omega⟩
      rw [hj, List.getD_cons_succ]
      rw [List.getD_append_right _ _ _ _ (by omega),
        List.getD_append_right _ _ _ _ (by omega)]
      congr 1
      omega
  rw [e1, e2, e3, e4] at key
  exact key

/-- Two words are identified when they act in the same way on every buffer and every
continuation, as soon as one of the two results is a single letter. -/
def rel (u v : List A) : Prop :=
  ∀ b q : List A, b.length < n →
    ((run n f a₀ b (u ++ q)).length = 1 ∨ (run n f a₀ b (v ++ q)).length = 1) →
    run n f a₀ b (u ++ q) = run n f a₀ b (v ++ q)

def setoid : Setoid (List A) where
  r := rel n f a₀
  iseqv :=
    ⟨fun _ _ _ _ _ => rfl, fun h b q hb hor => (h b q hb hor.symm).symm,
      fun h1 h2 b q hb hor => by
        rcases hor with h | h
        · have e := h1 b q hb (Or.inl h)
          exact e.trans (h2 b q hb (Or.inl (by rw [← e]; exact h)))
        · have e := h2 b q hb (Or.inr h)
          exact (h1 b q hb (Or.inr (by rw [e]; exact h))).trans e⟩

theorem rel_mul (hn : 2 ≤ n) {u v u' v' : List A} (h : rel n f a₀ u v)
    (h' : rel n f a₀ u' v') : rel n f a₀ (u ++ u') (v ++ v') := by
  intro b q hb hor
  have hbu := run_length n f a₀ hn b v hb
  have e1 : run n f a₀ b (v ++ u' ++ q) = run n f a₀ (run n f a₀ b v) (u' ++ q) := by
    rw [List.append_assoc, run_append]
  have e2 : run n f a₀ b (v ++ v' ++ q) = run n f a₀ (run n f a₀ b v) (v' ++ q) := by
    rw [List.append_assoc, run_append]
  rcases hor with h1 | h1
  · have s1 : run n f a₀ b (u ++ u' ++ q) = run n f a₀ b (v ++ u' ++ q) := by
      have := h b (u' ++ q) hb (Or.inl (by rwa [List.append_assoc] at h1))
      rw [List.append_assoc, List.append_assoc]
      exact this
    have s2 : run n f a₀ (run n f a₀ b v) (u' ++ q) = run n f a₀ (run n f a₀ b v) (v' ++ q) :=
      h' _ q hbu (Or.inl (by rw [← e1, ← s1]; exact h1))
    rw [s1, e1, s2, ← e2]
  · have s2 : run n f a₀ (run n f a₀ b v) (u' ++ q) = run n f a₀ (run n f a₀ b v) (v' ++ q) :=
      h' _ q hbu (Or.inr (by rw [← e2]; exact h1))
    have s1 : run n f a₀ b (u ++ u' ++ q) = run n f a₀ b (v ++ u' ++ q) := by
      have := h b (u' ++ q) hb (Or.inr (by rw [← List.append_assoc, e1, s2, ← e2]; exact h1))
      rw [List.append_assoc, List.append_assoc]
      exact this
    rw [s1, e1, s2, ← e2]

theorem rel_single (hn : 2 ≤ n) {a b : A} (h : rel n f a₀ [a] [b]) : a = b := by
  have h1 : run n f a₀ [] ([a] ++ []) = [a] :=
    run_short n f a₀ [] [a] (by simp only [List.length_nil, List.length_cons]; omega)
  have h2 : run n f a₀ [] ([b] ++ []) = [b] :=
    run_short n f a₀ [] [b] (by simp only [List.length_nil, List.length_cons]; omega)
  have h3 := h [] [] (by simp only [List.length_nil]; omega) (Or.inl (by rw [h1]; rfl))
  rw [h1, h2] at h3
  exact List.head_eq_of_cons_eq h3

theorem rel_block (hn : 2 ≤ n) (hf : IsNarySemigroup n f) (w : List A) (hw : w.length = n) :
    rel n f a₀ [F n f a₀ w] w := by
  intro b q hb hor
  by_cases hb0 : b.length = 0
  · have hbnil : b = [] := List.length_eq_zero_iff.mp hb0
    subst hbnil
    have e1 : run n f a₀ [] ([F n f a₀ w] ++ q) = run n f a₀ [F n f a₀ w] q := by
      rw [run_append, run_short n f a₀ [] [F n f a₀ w]
        (by simp only [List.length_nil, List.length_cons]; omega)]
      rfl
    have e2 : run n f a₀ [] (w ++ q) = run n f a₀ [F n f a₀ w] q := by
      rw [run_append, run_full n f a₀ [] w (by simp only [List.length_nil]; omega)
        (by rintro rfl; simp only [List.length_nil] at hw; omega)]
      rfl
    rw [e1, e2]
  · obtain ⟨w₁, w₂, rfl, hw1⟩ : ∃ w₁ w₂ : List A, w = w₁ ++ w₂ ∧ w₁.length = n - b.length :=
      ⟨w.take (n - b.length), w.drop (n - b.length), (List.take_append_drop _ _).symm, by
        rw [List.length_take, hw]; omega⟩
    simp only [List.length_append] at hw
    have hw1ne : w₁ ≠ [] := by
      rintro rfl
      simp only [List.length_nil] at hw1
      omega
    have hw2ne : w₂ ≠ [] := by
      rintro rfl
      simp only [List.length_nil] at hw
      omega
    have ew1 : run n f a₀ b w₁ = [F n f a₀ (b ++ w₁)] :=
      run_full n f a₀ b w₁ (by omega) hw1ne
    by_cases hq : b.length + q.length + 1 < n
    · exfalso
      have e1 : run n f a₀ b ([F n f a₀ (w₁ ++ w₂)] ++ q) = b ++ ([F n f a₀ (w₁ ++ w₂)] ++ q) :=
        run_short n f a₀ b _ (by
          simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      have e2 : run n f a₀ b (w₁ ++ w₂ ++ q) = [F n f a₀ (b ++ w₁)] ++ (w₂ ++ q) := by
        rw [List.append_assoc, run_append, ew1]
        exact run_short n f a₀ _ _ (by
          simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      rcases hor with h | h
      · rw [e1] at h
        simp only [List.length_append, List.length_cons, List.length_nil] at h
        omega
      · rw [e2] at h
        simp only [List.length_append, List.length_cons, List.length_nil] at h
        omega
    · obtain ⟨q₁, q₂, rfl, hq1⟩ : ∃ q₁ q₂ : List A, q = q₁ ++ q₂ ∧
          q₁.length = n - 1 - b.length :=
        ⟨q.take (n - 1 - b.length), q.drop (n - 1 - b.length),
          (List.take_append_drop _ _).symm, by rw [List.length_take]; omega⟩
      have e1 : run n f a₀ b ([F n f a₀ (w₁ ++ w₂)] ++ (q₁ ++ q₂)) =
          run n f a₀ [F n f a₀ (b ++ F n f a₀ (w₁ ++ w₂) :: q₁)] q₂ := by
        rw [← List.append_assoc, run_append,
          run_full n f a₀ b ([F n f a₀ (w₁ ++ w₂)] ++ q₁) (by
            simp only [List.length_append, List.length_cons, List.length_nil]; omega)
            (by simp)]
        rfl
      have e2 : run n f a₀ b (w₁ ++ w₂ ++ (q₁ ++ q₂)) =
          run n f a₀ [F n f a₀ (F n f a₀ (b ++ w₁) :: (w₂ ++ q₁))] q₂ := by
        rw [List.append_assoc, run_append, ew1, ← List.append_assoc, run_append,
          run_full n f a₀ [F n f a₀ (b ++ w₁)] (w₂ ++ q₁) (by
            simp only [List.length_append, List.length_cons, List.length_nil]; omega)
            (by simp [hw2ne])]
        rfl
      rw [e1, e2, assoc_list n f a₀ hf b w₁ w₂ q₁ (by omega) (by omega) (by omega)]

def sg (hn : 2 ≤ n) : Semigroup (Quotient (setoid n f a₀)) where
  mul := Quotient.map₂ (· ++ ·) (fun _ _ h _ _ h' => rel_mul n f a₀ hn h h')
  mul_assoc := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    exact congrArg (Quot.mk _) (List.append_assoc a b c)

theorem fold_gen {S : Type u} (m : S → S → S) (ι : A → S) (g : List A → S)
    (hg : ∀ u a, m (g u) (ι a) = g (u ++ [a])) (l u : List A) :
    (l.map ι).foldl m (g u) = g (u ++ l) := by
  induction l generalizing u with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [hg, ih]
    simp

theorem F_ofFn (x : Fin n → A) : F n f a₀ (List.ofFn x) = f x := by
  unfold F
  congr 1
  funext i
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

end OMA.Cov

open OMA.S_mo_218964 in
theorem OMA.solution : type_of% @OMA.S_mo_218964.main := by
  intro n hn A f hf
  by_cases hA : Nonempty A
  · obtain ⟨a₀⟩ := hA
    letI inst : Semigroup (Quotient (OMA.Cov.setoid n f a₀)) := OMA.Cov.sg n f a₀ hn
    refine ⟨Quotient (OMA.Cov.setoid n f a₀), inst,
      fun a => Quotient.mk (OMA.Cov.setoid n f a₀) [a], ?_, ?_⟩
    · intro a b hab
      exact OMA.Cov.rel_single n f a₀ hn (Quotient.exact hab)
    · intro x
      have hlen : (List.ofFn x).length = n := by simp
      have hofn : List.ofFn x = x ⟨0, by omega⟩ :: (List.ofFn x).tail := by
        cases hl : List.ofFn x with
        | nil =>
          rw [hl] at hlen
          simp only [List.length_nil] at hlen
          omega
        | cons y l =>
          have h0 : (List.ofFn x)[0]'(by omega) = x ⟨0, by omega⟩ := by simp
          simp only [hl, List.getElem_cons_zero] at h0
          rw [h0]
          rfl
      have key := OMA.Cov.fold_gen (fun s t => s * t)
        (fun a => Quotient.mk (OMA.Cov.setoid n f a₀) [a])
        (fun u => Quotient.mk (OMA.Cov.setoid n f a₀) u) (fun u a => rfl)
        (List.ofFn x).tail [x ⟨0, by omega⟩]
      have hsound : Quotient.mk (OMA.Cov.setoid n f a₀) [f x] =
          Quotient.mk (OMA.Cov.setoid n f a₀) (List.ofFn x) := by
        have hb := OMA.Cov.rel_block n f a₀ hn hf (List.ofFn x) hlen
        rw [OMA.Cov.F_ofFn] at hb
        exact Quot.sound hb
      rw [List.singleton_append, ← hofn] at key
      exact hsound.trans key.symm
  · refine ⟨PUnit, inferInstance, fun a => (hA ⟨a⟩).elim, fun a => (hA ⟨a⟩).elim,
      fun x => (hA ⟨x ⟨0, by omega⟩⟩).elim⟩
