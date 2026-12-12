import OMAStatements.S_oeis_a383425

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6b493726f50111fb5801cd6e3c361e951ffe5fe/proofs/oeis-a383425.lean (via LTS Wiki)
-- Keep the prefix and index lemmas, but bound gaps directly from the two morphisms.
namespace ProofA383425
open OMA.S_oeis_a383425

theorem fibStep_append (l1 l2 : List ℕ) : fibStep (l1 ++ l2) = fibStep l1 ++ fibStep l2 := by
  induction l1 with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | zero =>
      show 0 :: 1 :: fibStep (l ++ l2) = 0 :: 1 :: (fibStep l ++ fibStep l2)
      rw [ih]
    | succ m =>
      show 0 :: fibStep (l ++ l2) = 0 :: (fibStep l ++ fibStep l2)
      rw [ih]

theorem fibIter_add2 : ∀ n : ℕ, fibIter (n + 2) = fibIter (n + 1) ++ fibIter n
  | 0 => rfl
  | n + 1 => by
    show fibStep (fibIter (n + 2)) = fibStep (fibIter (n + 1)) ++ fibStep (fibIter n)
    rw [fibIter_add2 n, fibStep_append]

theorem fibIter_len_ge : ∀ n : ℕ, n + 1 ≤ (fibIter n).length
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    rw [fibIter_add2, List.length_append]
    have h1 := fibIter_len_ge (n + 1)
    have h0 := fibIter_len_ge n
    omega

theorem fibIter_getD_succ (n k : ℕ) (h : k < (fibIter n).length) :
    (fibIter (n + 1)).getD k 0 = (fibIter n).getD k 0 := by
  cases n with
  | zero =>
    have hk : k = 0 := by
      have hlen : (fibIter 0).length = 1 := rfl
      omega
    subst hk; rfl
  | succ m =>
    rw [fibIter_add2, List.getD_eq_getElem?_getD, List.getElem?_append_left h,
      ← List.getD_eq_getElem?_getD]

theorem fibIter_getD_le (n m k : ℕ) (hnm : n ≤ m) (h : k < (fibIter n).length) :
    (fibIter m).getD k 0 = (fibIter n).getD k 0 := by
  induction hnm with
  | refl => rfl
  | @step m hnm ih =>
    have hlt : k < (fibIter m).length := by
      have hmono : ∀ a b, a ≤ b → (fibIter a).length ≤ (fibIter b).length := by
        intro a b hab
        induction hab with
        | refl => exact le_refl _
        | @step b hab ihb =>
          cases b with
          | zero => exact le_trans ihb (by decide)
          | succ b' =>
            rw [fibIter_add2, List.length_append]
            omega
      exact lt_of_lt_of_le h (hmono n m hnm)
    rw [fibIter_getD_succ m k hlt, ih]

theorem A003849_eq_of_lt (n k : ℕ) (h : k < (fibIter n).length) :
    A003849 k = (fibIter n).getD k 0 := by
  unfold A003849
  rcases le_total n (k + 1) with hle | hle
  · exact fibIter_getD_le n (k + 1) k hle h
  · have hk : k < (fibIter (k + 1)).length := by have := fibIter_len_ge (k + 1); omega
    exact (fibIter_getD_le (k + 1) n k hle hk).symm

theorem lucasIter_len_ge : ∀ n : ℕ, n + 1 ≤ (lucasIter n).length
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    show n + 3 ≤ (lucasIter (n + 1) ++ lucasIter n).length
    rw [List.length_append]
    have h1 := lucasIter_len_ge (n + 1)
    have h0 := lucasIter_len_ge n
    omega

theorem lucasIter_getD_succ (n k : ℕ) (h : k < (lucasIter n).length) :
    (lucasIter (n + 1)).getD k 0 = (lucasIter n).getD k 0 := by
  cases n with
  | zero =>
    have hk : k = 0 := by
      have hlen : (lucasIter 0).length = 1 := rfl
      omega
    subst hk; rfl
  | succ m =>
    show (lucasIter (m + 1) ++ lucasIter m).getD k 0 = (lucasIter (m + 1)).getD k 0
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h, ← List.getD_eq_getElem?_getD]

theorem lucasIter_getD_le (n m k : ℕ) (hnm : n ≤ m) (h : k < (lucasIter n).length) :
    (lucasIter m).getD k 0 = (lucasIter n).getD k 0 := by
  induction hnm with
  | refl => rfl
  | @step m hnm ih =>
    have hlt : k < (lucasIter m).length := by
      have hmono : ∀ a b, a ≤ b → (lucasIter a).length ≤ (lucasIter b).length := by
        intro a b hab
        induction hab with
        | refl => exact le_refl _
        | @step b hab ihb =>
          cases b with
          | zero => exact le_trans ihb (by decide)
          | succ b' =>
            show (lucasIter a).length ≤ (lucasIter (b' + 1) ++ lucasIter b').length
            rw [List.length_append]; omega
      exact lt_of_lt_of_le h (hmono n m hnm)
    rw [lucasIter_getD_succ m k hlt, ih]

theorem A383422_eq_of_lt (n k : ℕ) (h : k < (lucasIter n).length) :
    A383422 k = (lucasIter n).getD k 0 := by
  unfold A383422
  rcases le_total n k with hle | hle
  · exact lucasIter_getD_le n k k hle h
  · have hk : k < (lucasIter k).length := by have := lucasIter_len_ge k; omega
    exact (lucasIter_getD_le k n k hle hk).symm

def P (k : ℕ) : Prop := A003849 k = 0 ∧ A383422 k = 1

instance P_dec : DecidablePred P :=
  fun k => inferInstanceAs (Decidable (A003849 k = 0 ∧ A383422 k = 1))

theorem P_eq_fin (k : ℕ) (hk : k < 76) : P k ↔ (fibIter 9).getD k 0 = 0 ∧ (lucasIter 8).getD k 0 = 1 := by
  unfold P
  have hf : (fibIter 9).length = 89 := by decide
  have hl : (lucasIter 8).length = 76 := by decide
  rw [A003849_eq_of_lt 9 k (by omega), A383422_eq_of_lt 8 k (by omega)]

-- A zero separates any two ones in a Fibonacci word.
private theorem fib_zero (l : List ℕ) (k : ℕ) :
    (fibStep l).getD k 0 = 0 ∨ (fibStep l).getD (k+1) 0 = 0 := by
  induction l generalizing k with
  | nil => left; simp [fibStep, List.getD]
  | cons a l ih =>
    cases a with
    | zero =>
      match k with
      | 0 => exact Or.inl rfl
      | 1 =>
        right
        change (fibStep l).getD 0 0 = 0
        rcases l with _ | ⟨_ | _, _⟩ <;> rfl
      | k+2 => exact ih k
    | succ a =>
      match k with
      | 0 => exact Or.inl rfl
      | k+1 => exact ih k

-- Every Lucas word from L₁ on is a concatenation of 011 and 0110.
private inductive Blocks : List ℕ → Prop
  | nil : Blocks []
  | short {t} : Blocks t → Blocks (0 :: 1 :: 1 :: t)
  | long {t} : Blocks t → Blocks (0 :: 1 :: 1 :: 0 :: t)

private theorem cat {u v : List ℕ} (a : Blocks u) (b : Blocks v) : Blocks (u ++ v) := by
  induction a with
  | nil => exact b
  | short _ ih => exact .short ih
  | long _ ih => exact .long ih

private theorem lucas_blocks : ∀ n : ℕ, Blocks (lucasIter (n+1))
  | 0 => .short .nil
  | 1 => .long .nil
  | n+2 => cat (lucas_blocks (n+1)) (lucas_blocks n)

private theorem head_pair {l : List ℕ} (b : Blocks l) (h : 0 < l.length) :
    l.getD 1 0 = 1 ∧ l.getD 2 0 = 1 := by
  cases b with
  | nil => simp at h
  | short | long => exact ⟨rfl, rfl⟩

-- After the first one of a pair, the next pair starts at most three steps away.
private theorem pair {l : List ℕ} (b : Blocks l) (i : ℕ) (hi : i+5 ≤ l.length) :
    ∃ j, i ≤ j ∧ j ≤ i+3 ∧ l.getD j 0 = 1 ∧ l.getD (j+1) 0 = 1 := by
  induction b generalizing i with
  | nil => simp at hi
  | short h ih =>
    simp only [List.length_cons] at hi
    match i with
    | 0 => exact ⟨1, by decide, by decide, rfl, rfl⟩
    | 1 => exact ⟨1, by decide, by decide, rfl, rfl⟩
    | 2 => exact ⟨4, by decide, by decide, head_pair h (by omega)⟩
    | i+3 =>
      obtain ⟨j,hj,hk,e⟩ := ih i (by omega)
      exact ⟨j+3, by omega, by omega, e⟩
  | long h ih =>
    simp only [List.length_cons] at hi
    match i with
    | 0 => exact ⟨1, by decide, by decide, rfl, rfl⟩
    | 1 => exact ⟨1, by decide, by decide, rfl, rfl⟩
    | 2 => exact ⟨5, by decide, by decide, head_pair h (by omega)⟩
    | 3 => exact ⟨5, by decide, by decide, head_pair h (by omega)⟩
    | i+4 =>
      obtain ⟨j,hj,hk,e⟩ := ih i (by omega)
      exact ⟨j+4, by omega, by omega, e⟩

theorem window (k : ℕ) : ∃ j, k < j ∧ j ≤ k + 5 ∧ P j := by
  have fl := fibIter_len_ge (k+6)
  have ll := lucasIter_len_ge (k+6)
  obtain ⟨j,hj,hb,ha,hc⟩ := pair (lucas_blocks (k+5)) (k+1)
    (by change k+1+5 ≤ (lucasIter (k+6)).length; omega)
  rcases fib_zero (fibIter (k+5)) j with h | h
  · refine ⟨j, by omega, by omega, ?_⟩
    unfold P
    rw [A003849_eq_of_lt (k+6) j (by omega), A383422_eq_of_lt (k+6) j (by omega)]
    exact ⟨h,ha⟩
  · refine ⟨j+1, by omega, by omega, ?_⟩
    unfold P
    rw [A003849_eq_of_lt (k+6) (j+1) (by omega), A383422_eq_of_lt (k+6) (j+1) (by omega)]
    exact ⟨h,hc⟩

theorem P_infinite : (Set.ofPred P).Infinite := by
  refine Set.infinite_of_forall_exists_gt ?_
  intro k
  obtain ⟨j,hj,_,hp⟩ := window k
  exact ⟨j,hp,hj⟩

theorem gap_in_set (m : ℕ) :
    Nat.nth P (m + 1) - Nat.nth P m ∈ ({1, 2, 3, 4, 5} : Set ℕ) := by
  have mono := Nat.nth_strictMono P_infinite
  obtain ⟨j,hj,hb,hp⟩ := window (Nat.nth P m)
  have hin : Nat.nth P (Nat.count P j) = j := Nat.nth_count hp
  have h : m < Nat.count P j := by
    by_contra! h
    have := mono.monotone h
    omega
  have hbound := mono.monotone (show m+1 ≤ Nat.count P j from h)
  have hpos : Nat.nth P m < Nat.nth P (m+1) := mono (Nat.lt_succ_self m)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

theorem gap_mem_of_witness (k d : ℕ) (hd : 0 < d) (hk : P k) (hkd : P (k + d))
    (hnone : ∀ j : ℕ, 0 < j → j < d → ¬ P (k + j)) :
    d ∈ {d : ℕ | ∃ n : ℕ, 2 ≤ n ∧ a n - a (n - 1) = d} := by
  show ∃ n : ℕ, 2 ≤ n ∧ a n - a (n - 1) = d
  have hinf := P_infinite
  obtain ⟨m, hm⟩ : ∃ m, Nat.count P k = m := ⟨_, rfl⟩
  have hk' : Nat.nth P m = k := by rw [← hm]; exact Nat.nth_count hk
  have hP2 : P (Nat.nth P (m + 1)) := Nat.nth_mem_of_infinite hinf (m + 1)
  have hlt : k < Nat.nth P (m + 1) := by
    rw [← hk']; exact Nat.nth_strictMono hinf (Nat.lt_succ_self m)
  have hle : Nat.nth P (m + 1) ≤ k + d := by
    obtain ⟨r, hr⟩ : ∃ r, Nat.count P (k + d) = r := ⟨_, rfl⟩
    have hr' : Nat.nth P r = k + d := by rw [← hr]; exact Nat.nth_count hkd
    have hmr : m < r := by
      by_contra hge
      have hmono := (Nat.nth_strictMono hinf).monotone (not_lt.mp hge)
      rw [hr', hk'] at hmono
      omega
    have hmono := (Nat.nth_strictMono hinf).monotone (show m + 1 ≤ r by omega)
    rw [hr'] at hmono
    exact hmono
  have heq : Nat.nth P (m + 1) = k + d := by
    by_contra hne
    have hlt' : Nat.nth P (m + 1) < k + d := lt_of_le_of_ne hle hne
    have hsub : k + (Nat.nth P (m + 1) - k) = Nat.nth P (m + 1) := by omega
    exact hnone (Nat.nth P (m + 1) - k) (by omega) (by omega) (by rw [hsub]; exact hP2)
  refine ⟨m + 2, by omega, ?_⟩
  have ha1 : a (m + 2 - 1) = k := by
    show Nat.nth P (m + 2 - 1 - 1) = k
    rw [show m + 2 - 1 - 1 = m by omega]
    exact hk'
  have ha2 : a (m + 2) = Nat.nth P (m + 1) := by
    show Nat.nth P (m + 2 - 1) = Nat.nth P (m + 1)
    rw [show m + 2 - 1 = m + 1 by omega]
  rw [ha2, heq, ha1]
  omega

end ProofA383425

open OMA.S_oeis_a383425 ProofA383425 in
theorem OMA.solution : type_of% @OMA.S_oeis_a383425.main := by
  ext d
  constructor
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have ha1 : a (m + 2 - 1) = Nat.nth P m := by
      show Nat.nth P (m + 2 - 1 - 1) = Nat.nth P m
      rw [show m + 2 - 1 - 1 = m by omega]
    have ha2 : a (m + 2) = Nat.nth P (m + 1) := by
      show Nat.nth P (m + 2 - 1) = Nat.nth P (m + 1)
      rw [show m + 2 - 1 = m + 1 by omega]
    rw [ha2, ha1]
    exact gap_in_set m
  · intro hd
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · refine gap_mem_of_witness 23 1 (by omega) ?_ ?_ ?_
      · rw [P_eq_fin 23 (by omega)]; decide
      · rw [P_eq_fin (23 + 1) (by omega)]; decide
      · intro j hj1 hj2; omega
    · refine gap_mem_of_witness 24 2 (by omega) ?_ ?_ ?_
      · rw [P_eq_fin 24 (by omega)]; decide
      · rw [P_eq_fin (24 + 2) (by omega)]; decide
      · intro j hj1 hj2
        have hj : j = 1 := by omega
        subst hj; rw [P_eq_fin (24 + 1) (by omega)]; decide
    · refine gap_mem_of_witness 2 3 (by omega) ?_ ?_ ?_
      · rw [P_eq_fin 2 (by omega)]; decide
      · rw [P_eq_fin (2 + 3) (by omega)]; decide
      · intro j hj1 hj2
        have hj : j = 1 ∨ j = 2 := by omega
        rcases hj with rfl | rfl
        · rw [P_eq_fin (2 + 1) (by omega)]; decide
        · rw [P_eq_fin (2 + 2) (by omega)]; decide
    · refine gap_mem_of_witness 16 4 (by omega) ?_ ?_ ?_
      · rw [P_eq_fin 16 (by omega)]; decide
      · rw [P_eq_fin (16 + 4) (by omega)]; decide
      · intro j hj1 hj2
        have hj : j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases hj with rfl | rfl | rfl
        · rw [P_eq_fin (16 + 1) (by omega)]; decide
        · rw [P_eq_fin (16 + 2) (by omega)]; decide
        · rw [P_eq_fin (16 + 3) (by omega)]; decide
    · refine gap_mem_of_witness 8 5 (by omega) ?_ ?_ ?_
      · rw [P_eq_fin 8 (by omega)]; decide
      · rw [P_eq_fin (8 + 5) (by omega)]; decide
      · intro j hj1 hj2
        have hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
        rcases hj with rfl | rfl | rfl | rfl
        · rw [P_eq_fin (8 + 1) (by omega)]; decide
        · rw [P_eq_fin (8 + 2) (by omega)]; decide
        · rw [P_eq_fin (8 + 3) (by omega)]; decide
        · rw [P_eq_fin (8 + 4) (by omega)]; decide
