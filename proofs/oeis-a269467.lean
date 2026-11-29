import OMAStatements.S_oeis_a269467

/-!
Proof of the column recurrences of A269467 (all k, then k = 1..7).

Prepending a value a to a list b :: l adds the repeat (a, b) when a = b, so reps (a :: b :: l) is
a :: reps (b :: l) if a = b and reps (b :: l) otherwise. Sort the counted lists (of length m >= 1) by the
first repeated value: none (class N), equal to the first entry (class S), or different from it (class T).
Prepending a to a list of class N gives class N for the k values a different from its first entry and class S
for the other value; a list of class S (first repeated value b, first entry b) gives class T for the k values
a different from b and is not counted for a = b; a list of class T (first entry b, first repeated value r)
gives class S for a = b and for a = r, and class T for the k - 1 other values. So with N, S, T the class sizes,
N' = k N, S' = N + 2 T, T' = k S + (k - 1) T, starting from N = k + 1, S = T = 0 at m = 1, and the total
satisfies the recurrence with characteristic polynomial (x - k) (x^2 - (k - 1) x - 2 k)
= x^3 - (2k-1) x^2 + (k^2 - 3k) x + 2 k^2.
-/

namespace OMA.A269467Aux

open OMA.S_oeis_a269467

theorem reps_nil {α : Type} [DecidableEq α] : reps ([] : List α) = [] := by simp [reps]

theorem reps_one {α : Type} [DecidableEq α] (a : α) : reps [a] = [] := by simp [reps]

theorem reps_cc {α : Type} [DecidableEq α] (a b : α) (l : List α) :
    reps (a :: b :: l) = if a = b then a :: reps (b :: l) else reps (b :: l) := by
  by_cases h : a = b
  · subst h
    simp [reps]
  · simp [reps, h]

abbrev Good {k : ℕ} (l : List (Fin (k + 1))) : Prop := (reps l).IsChain (· ≠ ·)

theorem good_cc {k : ℕ} (a b : Fin (k + 1)) (l : List (Fin (k + 1))) :
    Good (a :: b :: l) ↔ (a = b → ∀ y ∈ (reps (b :: l)).head?, a ≠ y) ∧ Good (b :: l) := by
  simp only [Good]
  rw [reps_cc]
  by_cases h : a = b
  · rw [if_pos h, List.isChain_cons]
    exact ⟨fun ⟨h1, h2⟩ => ⟨fun _ => h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1 h, h2⟩⟩
  · rw [if_neg h]
    exact ⟨fun h2 => ⟨fun h' => absurd h' h, h2⟩, fun ⟨_, h2⟩ => h2⟩

abbrev PN {k : ℕ} (l : List (Fin (k + 1))) : Prop := Good l ∧ reps l = []

abbrev PS {k : ℕ} (l : List (Fin (k + 1))) : Prop := Good l ∧ reps l ≠ [] ∧ (reps l).head? = l.head?

abbrev PT {k : ℕ} (l : List (Fin (k + 1))) : Prop := Good l ∧ reps l ≠ [] ∧ (reps l).head? ≠ l.head?

/-- The lists of length n. -/
def LL (k : ℕ) : ℕ → Finset (List (Fin (k + 1)))
  | 0 => {[]}
  | n + 1 => (Finset.univ ×ˢ LL k n).image (fun p => p.1 :: p.2)

theorem mem_LL (k n : ℕ) (l : List (Fin (k + 1))) : l ∈ LL k n ↔ l.length = n := by
  induction n generalizing l with
  | zero => cases l <;> simp [LL]
  | succ n ih =>
    cases l with
    | nil => simp [LL]
    | cons a l => simp [LL, ih]

theorem sum_succ (k m : ℕ) (f : List (Fin (k + 1)) → ℕ) :
    ∑ l ∈ LL k (m + 1), f l = ∑ l' ∈ LL k m, ∑ a : Fin (k + 1), f (a :: l') := by
  rw [LL, Finset.sum_image (by
    intro p _ q _ h
    exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2), Finset.sum_product_right]

theorem hsum1 (k : ℕ) (b : Fin (k + 1)) (x y : ℕ) :
    ∑ a : Fin (k + 1), (if a = b then x else y) = x + k * y := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => a = b)]
  have e1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (k + 1))))
    (fun a => a = b)
  have e2 : Finset.univ.filter (fun a : Fin (k + 1) => a = b) = {b} := by ext a; simp
  rw [e2, Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at e1
  rw [e2, Finset.sum_singleton, if_pos rfl,
    Finset.sum_congr rfl (fun a ha => if_neg (Finset.mem_filter.mp ha).2), Finset.sum_const, smul_eq_mul]
  congr 2
  omega

theorem hsum2 (k : ℕ) (b r : Fin (k + 1)) (hrb : r ≠ b) (x y z : ℕ) :
    ∑ a : Fin (k + 1), (if a = b then x else if a = r then y else z) = x + y + (k - 1) * z := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => a = b ∨ a = r)]
  have e1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (k + 1))))
    (fun a => a = b ∨ a = r)
  have e2 : Finset.univ.filter (fun a : Fin (k + 1) => a = b ∨ a = r) = {b, r} := by ext a; simp
  rw [e2, Finset.card_pair (Ne.symm hrb), Finset.card_univ, Fintype.card_fin] at e1
  rw [e2, Finset.sum_pair (Ne.symm hrb), if_pos rfl, if_neg hrb, if_pos rfl,
    Finset.sum_congr rfl (fun a ha => by
      have h := (Finset.mem_filter.mp ha).2
      push_neg at h
      rw [if_neg h.1, if_neg h.2]), Finset.sum_const, smul_eq_mul]
  congr 2
  omega

theorem head_cons {k : ℕ} (b : Fin (k + 1)) (l : List (Fin (k + 1))) : (b :: l).head? = some b := rfl

theorem stepN (k : ℕ) (b : Fin (k + 1)) (l : List (Fin (k + 1))) :
    ∑ a : Fin (k + 1), (if PN (a :: b :: l) then 1 else 0) = k * (if PN (b :: l) then 1 else 0) := by
  obtain hR | ⟨r, R, hR⟩ : reps (b :: l) = [] ∨ ∃ r R, reps (b :: l) = r :: R := by
    cases reps (b :: l) <;> simp
  · have key : ∀ a : Fin (k + 1), (if PN (a :: b :: l) then 1 else 0) =
        (if a = b then 0 else if Good (b :: l) then 1 else 0) := by
      intro a
      simp only [PN, good_cc, reps_cc, hR]
      by_cases h : a = b <;> simp [h]
    rw [Finset.sum_congr rfl (fun a _ => key a), hsum1]
    simp [PN, hR]
  · have key : ∀ a : Fin (k + 1), (if PN (a :: b :: l) then 1 else 0) = 0 := by
      intro a
      simp only [PN, reps_cc, hR]
      by_cases h : a = b <;> simp [h]
    rw [Finset.sum_congr rfl (fun a _ => key a)]
    simp [PN, hR]

theorem stepS (k : ℕ) (b : Fin (k + 1)) (l : List (Fin (k + 1))) :
    ∑ a : Fin (k + 1), (if PS (a :: b :: l) then 1 else 0) =
      (if PN (b :: l) then 1 else 0) + 2 * (if PT (b :: l) then 1 else 0) := by
  obtain hR | ⟨r, R, hR⟩ : reps (b :: l) = [] ∨ ∃ r R, reps (b :: l) = r :: R := by
    cases reps (b :: l) <;> simp
  · have key : ∀ a : Fin (k + 1), (if PS (a :: b :: l) then 1 else 0) =
        (if a = b then (if Good (b :: l) then 1 else 0) else 0) := by
      intro a
      simp only [PS, good_cc, reps_cc, hR, head_cons]
      by_cases h : a = b <;> simp [h]
    rw [Finset.sum_congr rfl (fun a _ => key a), hsum1]
    simp [PN, PT, hR]
  · by_cases hrb : r = b
    · subst hrb
      have key : ∀ a : Fin (k + 1), (if PS (a :: r :: l) then 1 else 0) = 0 := by
        intro a
        simp only [PS, good_cc, reps_cc, hR, head_cons]
        by_cases h : a = r
        · simp [h]
        · simp [h, Ne.symm h]
      rw [Finset.sum_congr rfl (fun a _ => key a)]
      simp [PN, PT, hR, head_cons]
    · have key : ∀ a : Fin (k + 1), (if PS (a :: b :: l) then 1 else 0) =
          (if a = b then (if Good (b :: l) then 1 else 0) else
            if a = r then (if Good (b :: l) then 1 else 0) else 0) := by
        intro a
        simp only [PS, good_cc, reps_cc, hR, head_cons]
        by_cases h : a = b
        · subst h
          simp [Ne.symm hrb]
        · by_cases h' : a = r
          · subst h'
            simp [h]
          · simp [h, h', Ne.symm h']
      rw [Finset.sum_congr rfl (fun a _ => key a), hsum2 k b r hrb]
      simp [PN, PT, hR, head_cons, hrb]
      split_ifs <;> simp

theorem stepT (k : ℕ) (b : Fin (k + 1)) (l : List (Fin (k + 1))) :
    ∑ a : Fin (k + 1), (if PT (a :: b :: l) then 1 else 0) =
      k * (if PS (b :: l) then 1 else 0) + (k - 1) * (if PT (b :: l) then 1 else 0) := by
  obtain hR | ⟨r, R, hR⟩ : reps (b :: l) = [] ∨ ∃ r R, reps (b :: l) = r :: R := by
    cases reps (b :: l) <;> simp
  · have key : ∀ a : Fin (k + 1), (if PT (a :: b :: l) then 1 else 0) = 0 := by
      intro a
      simp only [PT, good_cc, reps_cc, hR, head_cons]
      by_cases h : a = b <;> simp [h]
    rw [Finset.sum_congr rfl (fun a _ => key a)]
    simp [PS, PT, hR]
  · by_cases hrb : r = b
    · subst hrb
      have key : ∀ a : Fin (k + 1), (if PT (a :: r :: l) then 1 else 0) =
          (if a = r then 0 else if Good (r :: l) then 1 else 0) := by
        intro a
        simp only [PT, good_cc, reps_cc, hR, head_cons]
        by_cases h : a = r
        · subst h
          simp
        · simp [h, Ne.symm h]
      rw [Finset.sum_congr rfl (fun a _ => key a), hsum1]
      simp [PS, PT, hR, head_cons]
    · have key : ∀ a : Fin (k + 1), (if PT (a :: b :: l) then 1 else 0) =
          (if a = b then 0 else if a = r then 0 else if Good (b :: l) then 1 else 0) := by
        intro a
        simp only [PT, good_cc, reps_cc, hR, head_cons]
        by_cases h : a = b
        · subst h
          simp
        · by_cases h' : a = r
          · subst h'
            simp [h]
          · simp [h, h', Ne.symm h']
      rw [Finset.sum_congr rfl (fun a _ => key a), hsum2 k b r hrb]
      simp [PS, PT, hR, head_cons, hrb]

/-- The class sizes among the lists of length m. -/
def cN (k m : ℕ) : ℕ := ∑ l ∈ LL k m, if PN l then 1 else 0
def cS (k m : ℕ) : ℕ := ∑ l ∈ LL k m, if PS l then 1 else 0
def cT (k m : ℕ) : ℕ := ∑ l ∈ LL k m, if PT l then 1 else 0

theorem nonempty_of (k m : ℕ) (l : List (Fin (k + 1))) (hl : l ∈ LL k (m + 1)) :
    ∃ b l', l = b :: l' := by
  rw [mem_LL] at hl
  cases l with
  | nil => simp at hl
  | cons b l' => exact ⟨b, l', rfl⟩

theorem recN (k m : ℕ) : cN k (m + 2) = k * cN k (m + 1) := by
  unfold cN
  rw [sum_succ, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun l hl => ?_)
  obtain ⟨b, l', rfl⟩ := nonempty_of k m l hl
  exact stepN k b l'

theorem recS (k m : ℕ) : cS k (m + 2) = cN k (m + 1) + 2 * cT k (m + 1) := by
  unfold cS cN cT
  rw [sum_succ, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun l hl => ?_)
  obtain ⟨b, l', rfl⟩ := nonempty_of k m l hl
  exact stepS k b l'

theorem recT (k m : ℕ) : cT k (m + 2) = k * cS k (m + 1) + (k - 1) * cT k (m + 1) := by
  unfold cS cT
  rw [sum_succ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun l hl => ?_)
  obtain ⟨b, l', rfl⟩ := nonempty_of k m l hl
  exact stepT k b l'

theorem base (k : ℕ) : cN k 1 = k + 1 ∧ cS k 1 = 0 ∧ cT k 1 = 0 := by
  unfold cN cS cT
  rw [sum_succ, sum_succ, sum_succ]
  simp [LL, PN, PS, PT, Good, reps_one]

theorem T_eq (k n : ℕ) : T n k = cN k n + cS k n + cT k n := by
  have h1 : T n k = ∑ l ∈ LL k n, if Good l then 1 else 0 := by
    unfold T
    rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun l => l ∈ (LL k n).filter Good)
      (fun l => by rw [Finset.mem_filter, mem_LL])), Nat.card_eq_fintype_card, Fintype.card_coe,
      Finset.card_filter]
  rw [h1]
  unfold cN cS cT
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  by_cases hg : Good l
  · by_cases hr : reps l = []
    · simp [PN, PS, PT, hg, hr]
    · by_cases hh : (reps l).head? = l.head?
      · simp [PN, PS, PT, hg, hr, hh]
      · simp [PN, PS, PT, hg, hr, hh]
  · simp [PN, PS, PT, hg]

theorem gen (k n : ℕ) (hk : 1 ≤ k) (hn : 4 ≤ n) :
    (T n k : ℤ) = (2 * k - 1) * T (n - 1) k - (k ^ 2 - 3 * k) * T (n - 2) k - 2 * k ^ 2 * T (n - 3) k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega,
    T_eq, T_eq, T_eq, T_eq]
  have n1 := recN k (m + 2)
  have n2 := recN k (m + 1)
  have n3 := recN k m
  have s1 := recS k (m + 2)
  have s2 := recS k (m + 1)
  have s3 := recS k m
  have t1 := recT k (m + 2)
  have t2 := recT k (m + 1)
  have t3 := recT k m
  rw [show m + 2 + 2 = m + 4 by ring, show m + 2 + 1 = m + 3 by ring] at n1 s1 t1
  rw [show m + 1 + 2 = m + 3 by ring, show m + 1 + 1 = m + 2 by ring] at n2 s2 t2
  have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  have N1 : (cN k (m + 4) : ℤ) = k * cN k (m + 3) := by exact_mod_cast n1
  have N2 : (cN k (m + 3) : ℤ) = k * cN k (m + 2) := by exact_mod_cast n2
  have N3 : (cN k (m + 2) : ℤ) = k * cN k (m + 1) := by exact_mod_cast n3
  have S1 : (cS k (m + 4) : ℤ) = cN k (m + 3) + 2 * cT k (m + 3) := by exact_mod_cast s1
  have S2 : (cS k (m + 3) : ℤ) = cN k (m + 2) + 2 * cT k (m + 2) := by exact_mod_cast s2
  have S3 : (cS k (m + 2) : ℤ) = cN k (m + 1) + 2 * cT k (m + 1) := by exact_mod_cast s3
  have T1 : (cT k (m + 4) : ℤ) = k * cS k (m + 3) + ((k : ℤ) - 1) * cT k (m + 3) := by
    rw [← hk1]; exact_mod_cast t1
  have T2 : (cT k (m + 3) : ℤ) = k * cS k (m + 2) + ((k : ℤ) - 1) * cT k (m + 2) := by
    rw [← hk1]; exact_mod_cast t2
  have T3 : (cT k (m + 2) : ℤ) = k * cS k (m + 1) + ((k : ℤ) - 1) * cT k (m + 1) := by
    rw [← hk1]; exact_mod_cast t3
  push_cast
  rw [N1, S1, T1, N2, S2, T2, N3, S3, T3]
  ring

end OMA.A269467Aux

open OMA.S_oeis_a269467 OMA.A269467Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a269467.main := by
  intro n hn
  have g1 := gen 1 n (by norm_num) hn
  have g2 := gen 2 n (by norm_num) hn
  have g3 := gen 3 n (by norm_num) hn
  have g4 := gen 4 n (by norm_num) hn
  have g5 := gen 5 n (by norm_num) hn
  have g6 := gen 6 n (by norm_num) hn
  have g7 := gen 7 n (by norm_num) hn
  norm_num at g1 g2 g3 g4 g5 g6 g7
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
