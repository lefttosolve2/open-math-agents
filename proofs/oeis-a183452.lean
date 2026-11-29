import OMAStatements.S_oeis_a183452

/-!
# Proof of OEIS A183452

We prove R. H. Hardin's rational generating function for `A183452(n)`, the number of `n × 5`
binary arrays in which every `1` has exactly three king-move neighbors equal to `1`.

## Proof outline
1. Encode each 5-bit row `Fin 5 → Bool` as a 5-bit integer `Row := Fin 32`, and express the
   king-move neighbor condition at row `i` in terms of the row triple `(prevRow, curRow, nextRow)`.
2. Define the 2-row transfer recurrence `V k a b` on `Row × Row` and prove `a n = V n 0 0` for
   all `n : ℕ`.
3. Collapse the 1024-state transfer graph via an exact 52-state backward bisimulation quotient
   `cls : Row → Row → Fin 52`, verified by `decide`, showing `V k a b = U k (cls a b)`.
4. Verify by `decide` that the first 31 vectors of `U` satisfy the degree-30 linear recurrence
   defined by `D(X)` on all 52 quotient states, and deduce the recurrence for all `n` by induction.
5. Check the initial 31 coefficients of `A(X) * D(X) = -X * N(X)` by `decide` and conclude via
   `PowerSeries.ext`.
-/

namespace OMA.P_oeis_a183452

open OMA.S_oeis_a183452 PowerSeries Finset
open scoped BigOperators

private abbrev Row := Fin 32

private def decodeRow (r : Row) : Fin 5 → Bool :=
  fun j => r.val.testBit j.val

private def encodeRow (f : Fin 5 → Bool) : Row :=
  ⟨(if f 0 then 1 else 0) + (if f 1 then 2 else 0) + (if f 2 then 4 else 0) +
    (if f 3 then 8 else 0) + (if f 4 then 16 else 0), by
    have h0 : (if f 0 then 1 else 0) ≤ 1 := by cases f 0 <;> simp
    have h1 : (if f 1 then 2 else 0) ≤ 2 := by cases f 1 <;> simp
    have h2 : (if f 2 then 4 else 0) ≤ 4 := by cases f 2 <;> simp
    have h3 : (if f 3 then 8 else 0) ≤ 8 := by cases f 3 <;> simp
    have h4 : (if f 4 then 16 else 0) ≤ 16 := by cases f 4 <;> simp
    omega⟩

private theorem encode_decode : ∀ r : Row, encodeRow (decodeRow r) = r := by
  decide

private noncomputable def rowEquiv : Row ≃ (Fin 5 → Bool) :=
  Equiv.ofBijective decodeRow <|
    (Fintype.bijective_iff_injective_and_card decodeRow).2
      ⟨Function.LeftInverse.injective encode_decode, by decide⟩

private def bitVal (r : Row) (j : ℕ) : ℕ :=
  if r.val.testBit j then 1 else 0

private def rowNbrsFast (r : Row) (j : Fin 5) : ℕ :=
  (if 0 < j.val then bitVal r (j.val - 1) else 0) +
  bitVal r j.val +
  (if j.val + 1 < 5 then bitVal r (j.val + 1) else 0)

private def sameRowNbrsFast (r : Row) (j : Fin 5) : ℕ :=
  (if 0 < j.val then bitVal r (j.val - 1) else 0) +
  (if j.val + 1 < 5 then bitVal r (j.val + 1) else 0)

private theorem rowNbrsFast_eq :
    ∀ (r : Row) (j : Fin 5),
      (∑ j' : Fin 5, if Nat.dist j'.val j.val ≤ 1 ∧ r.val.testBit j'.val = true then 1 else 0) =
        rowNbrsFast r j := by
  decide

private theorem sameRowNbrsFast_eq :
    ∀ (r : Row) (j : Fin 5),
      (∑ j' : Fin 5, if j' ≠ j ∧ Nat.dist j'.val j.val ≤ 1 ∧ r.val.testBit j'.val = true then 1 else 0) =
        sameRowNbrsFast r j := by
  decide

private theorem rowNbrsFast_zero : ∀ j : Fin 5, rowNbrsFast 0 j = 0 := by
  decide

private def validTriple (a b c : Row) : Bool :=
  (List.finRange 5).all fun j =>
    !b.val.testBit j.val || (rowNbrsFast a j + sameRowNbrsFast b j + rowNbrsFast c j == 3)

private theorem validTriple_iff (a b c : Row) :
    validTriple a b c = true ↔
      ∀ j : Fin 5, b.val.testBit j.val = true →
        rowNbrsFast a j + sameRowNbrsFast b j + rowNbrsFast c j = 3 := by
  simp only [validTriple, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
  constructor
  · intro h j hj
    rcases h j with h1 | h2
    · rw [hj] at h1; cases h1
    · exact h2
  · intro h j
    cases hb : b.val.testBit j.val
    · left; rfl
    · right; exact h j hb

private theorem validTriple_zero_zero : ∀ c : Row, validTriple 0 0 c = true := by
  decide

private def prevRow {n : ℕ} (R : Fin n → Row) (i : Fin n) : Row :=
  if h : 0 < i.val then R ⟨i.val - 1, by omega⟩ else 0

private def nextRow {n : ℕ} (R : Fin n → Row) (i : Fin n) : Row :=
  if h : i.val + 1 < n then R ⟨i.val + 1, h⟩ else 0

private theorem nbrs_decode {n : ℕ} (R : Fin n → Row) (i : Fin n) (j : Fin 5) :
    nbrs (fun k => decodeRow (R k)) i j =
      rowNbrsFast (prevRow R i) j + sameRowNbrsFast (R i) j + rowNbrsFast (nextRow R i) j := by
  unfold nbrs
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have hterm : ∀ k : Fin n,
      (∑ j' : Fin 5,
        if (k, j') ≠ (i, j) ∧ Nat.dist k.val i.val ≤ 1 ∧ Nat.dist j'.val j.val ≤ 1 ∧
            decodeRow (R k) j' = true then 1 else 0) =
      (if k.val + 1 = i.val then rowNbrsFast (R k) j else 0) +
      (if k = i then sameRowNbrsFast (R k) j else 0) +
      (if k.val = i.val + 1 then rowNbrsFast (R k) j else 0) := by
    intro k
    by_cases h1 : k.val + 1 = i.val
    · have hne : k ≠ i := fun heq => by subst heq; omega
      have h3 : ¬ k.val = i.val + 1 := by omega
      have hdist : Nat.dist k.val i.val ≤ 1 := by simp [Nat.dist]; omega
      rw [if_pos h1, if_neg hne, if_neg h3, add_zero, add_zero]
      rw [← rowNbrsFast_eq (R k) j]
      refine Finset.sum_congr rfl fun j' _ => ?_
      have hpair : (k, j') ≠ (i, j) := fun heq => hne (Prod.mk.inj heq).1
      simp [hpair, hdist, decodeRow]
    · by_cases h2 : k = i
      · subst h2
        have h3 : ¬ k.val = k.val + 1 := by omega
        have hdist : Nat.dist k.val k.val ≤ 1 := by simp [Nat.dist]
        rw [if_neg h1, if_pos rfl, if_neg h3, zero_add, add_zero]
        rw [← sameRowNbrsFast_eq (R k) j]
        refine Finset.sum_congr rfl fun j' _ => ?_
        have hpair : (k, j') ≠ (k, j) ↔ j' ≠ j := by simp
        simp [hpair, decodeRow]
      · by_cases h3 : k.val = i.val + 1
        · have hdist : Nat.dist k.val i.val ≤ 1 := by simp [Nat.dist]; omega
          rw [if_neg h1, if_neg h2, if_pos h3, zero_add, zero_add]
          rw [← rowNbrsFast_eq (R k) j]
          refine Finset.sum_congr rfl fun j' _ => ?_
          have hpair : (k, j') ≠ (i, j) := fun heq => h2 (Prod.mk.inj heq).1
          simp [hpair, hdist, decodeRow]
        · have hdist : ¬ Nat.dist k.val i.val ≤ 1 := by
            have hk : k.val ≠ i.val := fun heq => h2 (Fin.ext heq)
            simp [Nat.dist]; omega
          rw [if_neg h1, if_neg h2, if_neg h3, add_zero, add_zero]
          apply Finset.sum_eq_zero
          intro j' _
          simp [hdist]
  simp_rw [hterm, Finset.sum_add_distrib]
  have s1 : (∑ k : Fin n, if k.val + 1 = i.val then rowNbrsFast (R k) j else 0) =
      rowNbrsFast (prevRow R i) j := by
    unfold prevRow
    split_ifs with h
    · have : ∀ k : Fin n, (k.val + 1 = i.val) ↔ k = ⟨i.val - 1, by omega⟩ := fun k => by
        constructor
        · intro hk; exact Fin.ext (by dsimp; omega)
        · intro hk; subst hk; dsimp; omega
      simp_rw [this]
      simp
    · rw [rowNbrsFast_zero]
      apply Finset.sum_eq_zero
      intro k _
      have : ¬ k.val + 1 = i.val := by omega
      simp [this]
  have s2 : (∑ k : Fin n, if k = i then sameRowNbrsFast (R k) j else 0) =
      sameRowNbrsFast (R i) j := by
    simp
  have s3 : (∑ k : Fin n, if k.val = i.val + 1 then rowNbrsFast (R k) j else 0) =
      rowNbrsFast (nextRow R i) j := by
    unfold nextRow
    split_ifs with h
    · have : ∀ k : Fin n, (k.val = i.val + 1) ↔ k = ⟨i.val + 1, h⟩ := fun k => by
        constructor
        · intro hk; exact Fin.ext hk
        · intro hk; subst hk; rfl
      simp_rw [this]
      simp
    · rw [rowNbrsFast_zero]
      apply Finset.sum_eq_zero
      intro k _
      have : ¬ k.val = i.val + 1 := by omega
      simp [this]
  rw [s1, s2, s3]

private def V : ℕ → Row → Row → ℕ
  | 0, a, b => if validTriple a b 0 then 1 else 0
  | k + 1, a, b => ∑ c : Row, if validTriple a b c then V k b c else 0

private def validTail : (k : ℕ) → Row → Row → (Fin k → Row) → Prop
  | 0, a, b, _ => validTriple a b 0 = true
  | k + 1, a, b, T => validTriple a b (T 0) = true ∧ validTail k b (T 0) (fun i => T i.succ)

private instance decValidTail (k : ℕ) (a b : Row) (T : Fin k → Row) :
    Decidable (validTail k a b T) := by
  induction k generalizing a b with
  | zero => exact inferInstanceAs (Decidable (validTriple a b 0 = true))
  | succ k ih =>
    unfold validTail
    exact @instDecidableAnd _ _ inferInstance (ih b (T 0) (fun i => T i.succ))

private theorem card_validTail (k : ℕ) (a b : Row) :
    (Finset.univ.filter fun T : Fin k → Row => validTail k a b T).card = V k a b := by
  induction k generalizing a b with
  | zero =>
    rw [Finset.card_filter]
    simp only [V, validTail]
    have huniq : (Finset.univ : Finset (Fin 0 → Row)) = {Fin.elim0} := by
      ext f
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext i; exact i.elim0
    rw [huniq, Finset.sum_singleton]
    by_cases h : validTriple a b 0 = true <;> simp [h]
  | succ k ih =>
    rw [Finset.card_filter]
    simp only [V]
    let e : Row × (Fin k → Row) ≃ (Fin (k + 1) → Row) := Fin.consEquiv (fun _ => Row)
    rw [← Fintype.sum_equiv e (fun p => if validTail (k + 1) a b (e p) then 1 else 0)
      (fun T => if validTail (k + 1) a b T then 1 else 0) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hcons : ∀ T' : Fin k → Row,
        validTail (k + 1) a b (e (c, T')) ↔ validTriple a b c = true ∧ validTail k b c T' := by
      intro T'
      simp [e, validTail]
    simp_rw [hcons]
    by_cases h : validTriple a b c = true
    · simp only [h, ↓reduceIte, true_and]
      rw [← Finset.card_filter, ih b c]
    · simp [h]

private theorem validTail_iff (k : ℕ) (a b : Row) (R : Fin k → Row) :
    validTail k a b R ↔
      validTriple a b (if h : 0 < k then R ⟨0, h⟩ else 0) = true ∧
      ∀ i : Fin k, validTriple
        (if h : 0 < i.val then R ⟨i.val - 1, by omega⟩ else b)
        (R i)
        (if h : i.val + 1 < k then R ⟨i.val + 1, h⟩ else 0) = true := by
  induction k generalizing a b with
  | zero =>
    simp [validTail]
  | succ k ih =>
    simp only [validTail, Nat.zero_lt_succ, ↓reduceDIte]
    rw [ih b (R 0) (fun i => R i.succ)]
    constructor
    · rintro ⟨h0, h1, hrest⟩
      refine ⟨h0, fun i => ?_⟩
      refine Fin.cases ?_ ?_ i
      · simpa using h1
      · intro j
        have hj := hrest j
        by_cases hj0 : 0 < j.val
        · have h1' : 0 < j.succ.val := by simp
          simp only [hj0, h1', ↓reduceDIte] at hj ⊢
          have heq1 : (⟨j.succ.val - 1, by omega⟩ : Fin (k + 1)) = (⟨j.val - 1, by omega⟩ : Fin k).succ := by
            ext; simp; omega
          rw [heq1]
          by_cases hj2 : j.val + 1 < k
          · have h2' : j.succ.val + 1 < k + 1 := by simp; omega
            simp only [hj2, h2', ↓reduceDIte] at hj ⊢
            have heq2 : (⟨j.succ.val + 1, h2'⟩ : Fin (k + 1)) = (⟨j.val + 1, hj2⟩ : Fin k).succ := by
              ext; simp
            rw [heq2]; exact hj
          · have h2' : ¬ j.succ.val + 1 < k + 1 := by simp; omega
            simp only [hj2, h2', ↓reduceDIte] at hj ⊢
            exact hj
        · have hjval : j.val = 0 := by omega
          have h1' : 0 < j.succ.val := by simp
          simp only [hj0, h1', ↓reduceDIte] at hj ⊢
          have heq1 : (⟨j.succ.val - 1, by omega⟩ : Fin (k + 1)) = 0 := by
            ext; simp [hjval]
          rw [heq1]
          by_cases hj2 : j.val + 1 < k
          · have h2' : j.succ.val + 1 < k + 1 := by simp; omega
            simp only [hj2, h2', ↓reduceDIte] at hj ⊢
            have heq2 : (⟨j.succ.val + 1, h2'⟩ : Fin (k + 1)) = (⟨j.val + 1, hj2⟩ : Fin k).succ := by
              ext; simp
            rw [heq2]; exact hj
          · have h2' : ¬ j.succ.val + 1 < k + 1 := by simp; omega
            simp only [hj2, h2', ↓reduceDIte] at hj ⊢
            exact hj
    · rintro ⟨h0, hall⟩
      refine ⟨h0, ?_, ?_⟩
      · simpa using hall 0
      · intro j
        have hj := hall j.succ
        by_cases hj0 : 0 < j.val
        · have h1' : 0 < j.succ.val := by simp
          simp only [hj0, h1', ↓reduceDIte] at hj ⊢
          have heq1 : (⟨j.succ.val - 1, by omega⟩ : Fin (k + 1)) = (⟨j.val - 1, by omega⟩ : Fin k).succ := by
            ext; simp; omega
          rw [heq1] at hj
          by_cases hj2 : j.val + 1 < k
          · have h2' : j.succ.val + 1 < k + 1 := by simp; omega
            simp only [hj2, h2', ↓reduceDIte] at hj ⊢
            have heq2 : (⟨j.succ.val + 1, h2'⟩ : Fin (k + 1)) = (⟨j.val + 1, hj2⟩ : Fin k).succ := by
              ext; simp
            rw [heq2] at hj; exact hj
          · have h2' : ¬ j.succ.val + 1 < k + 1 := by simp; omega
            simp only [hj2, h2', ↓reduceDIte] at hj ⊢
            exact hj
        · have hjval : j.val = 0 := by omega
          have h1' : 0 < j.succ.val := by simp
          simp only [hj0, h1', ↓reduceDIte] at hj ⊢
          have heq1 : (⟨j.succ.val - 1, by omega⟩ : Fin (k + 1)) = 0 := by
            ext; simp [hjval]
          rw [heq1] at hj
          by_cases hj2 : j.val + 1 < k
          · have h2' : j.succ.val + 1 < k + 1 := by simp; omega
            simp only [hj2, h2', ↓reduceDIte] at hj ⊢
            have heq2 : (⟨j.succ.val + 1, h2'⟩ : Fin (k + 1)) = (⟨j.val + 1, hj2⟩ : Fin k).succ := by
              ext; simp
            rw [heq2] at hj; exact hj
          · have h2' : ¬ j.succ.val + 1 < k + 1 := by simp; omega
            simp only [hj2, h2', ↓reduceDIte] at hj ⊢
            exact hj

private theorem a_eq_V (n : ℕ) : a n = V n 0 0 := by
  rw [← card_validTail n 0 0]
  unfold a
  rw [Finset.card_filter, Finset.card_filter]
  let e : (Fin n → Row) ≃ (Fin n → Fin 5 → Bool) := Equiv.arrowCongr (Equiv.refl (Fin n)) rowEquiv
  rw [← Fintype.sum_equiv e (fun R => if validTail n 0 0 R then 1 else 0)
    (fun A => if ∀ i j, A i j = true → nbrs A i j = 3 then 1 else 0)]
  intro R
  have hiff : validTail n 0 0 R ↔ ∀ i j, e R i j = true → nbrs (e R) i j = 3 := by
    rw [validTail_iff]
    simp only [validTriple_zero_zero, true_and]
    constructor
    · intro h i j hj
      have hi := (validTriple_iff _ _ _).1 (h i) j hj
      have he : e R = fun k => decodeRow (R k) := rfl
      rw [he, nbrs_decode]
      exact hi
    · intro h i
      rw [validTriple_iff]
      intro j hj
      have hi := h i j hj
      have he : e R = fun k => decodeRow (R k) := rfl
      rw [he, nbrs_decode] at hi
      exact hi
  by_cases h : validTail n 0 0 R
  · have h' := hiff.1 h
    rw [if_pos h, if_pos h']
  · have h' : ¬ ∀ i j, e R i j = true → nbrs (e R) i j = 3 := mt hiff.2 h
    rw [if_neg h, if_neg h']

/-! ### Exact 52-state backward bisimulation quotient -/

private def clsTable : List (List Nat) := [
  [0, 1, 2, 3, 4, 1, 5, 1, 2, 1, 6, 1, 5, 1, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 7, 1, 1, 1, 1],
  [0, 8, 9, 10, 4, 11, 12, 1, 2, 6, 11, 1, 5, 11, 11, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 13, 13, 14, 1, 1, 1, 1],
  [0, 8, 9, 10, 15, 2, 16, 1, 2, 6, 11, 1, 17, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 13, 13, 14, 1, 1, 1, 1],
  [0, 18, 19, 20, 15, 21, 22, 1, 2, 11, 6, 1, 17, 11, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 23, 23, 24, 1, 1, 1, 1],
  [0, 1, 9, 1, 15, 1, 16, 1, 9, 1, 25, 1, 16, 1, 26, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [0, 8, 19, 1, 15, 2, 22, 1, 9, 27, 28, 1, 16, 6, 29, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [0, 8, 19, 1, 30, 11, 31, 1, 9, 27, 28, 1, 32, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [0, 18, 20, 1, 30, 33, 1, 1, 9, 34, 35, 1, 32, 26, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [0, 1, 2, 3, 15, 1, 17, 1, 9, 1, 11, 13, 16, 1, 1, 1, 8, 1, 6, 13, 2, 1, 1, 1, 10, 1, 1, 14, 1, 1, 1, 1],
  [0, 8, 9, 10, 15, 2, 16, 1, 9, 27, 25, 36, 16, 6, 26, 1, 8, 37, 27, 36, 2, 6, 6, 1, 10, 36, 36, 38, 1, 1, 1, 1],
  [0, 8, 9, 10, 30, 11, 32, 1, 9, 27, 25, 36, 32, 1, 1, 1, 8, 37, 27, 36, 11, 1, 1, 1, 10, 36, 36, 38, 1, 1, 1, 1],
  [0, 18, 19, 20, 30, 33, 31, 1, 9, 34, 28, 35, 32, 26, 1, 1, 8, 39, 40, 35, 11, 6, 1, 1, 10, 41, 41, 42, 1, 1, 1, 1],
  [0, 1, 9, 1, 30, 1, 32, 1, 19, 1, 28, 1, 31, 1, 1, 1, 8, 1, 27, 1, 11, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [0, 8, 19, 1, 30, 11, 31, 1, 19, 40, 43, 1, 31, 1, 1, 1, 8, 37, 40, 1, 11, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [0, 8, 19, 1, 44, 1, 1, 1, 19, 40, 43, 1, 1, 1, 1, 1, 8, 37, 40, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [0, 18, 20, 1, 44, 32, 1, 1, 19, 45, 46, 1, 1, 1, 1, 1, 8, 39, 35, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [0, 1, 2, 3, 4, 1, 5, 1, 9, 1, 11, 13, 12, 1, 11, 1, 8, 1, 6, 13, 11, 1, 11, 1, 10, 1, 1, 14, 1, 1, 1, 1],
  [0, 8, 9, 10, 4, 11, 12, 1, 9, 27, 25, 36, 12, 11, 47, 1, 8, 37, 27, 36, 11, 6, 11, 1, 10, 36, 36, 38, 1, 1, 1, 1],
  [0, 8, 9, 10, 15, 2, 16, 1, 9, 27, 25, 36, 16, 6, 26, 1, 8, 37, 27, 36, 2, 6, 6, 1, 10, 36, 36, 38, 1, 1, 1, 1],
  [0, 18, 19, 20, 15, 21, 22, 1, 9, 34, 28, 35, 16, 48, 29, 1, 8, 39, 40, 35, 2, 11, 6, 1, 10, 41, 41, 42, 1, 1, 1, 1],
  [0, 1, 9, 1, 15, 1, 16, 1, 19, 1, 28, 1, 22, 1, 29, 1, 8, 1, 27, 1, 2, 1, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [0, 8, 19, 1, 15, 2, 22, 1, 19, 40, 43, 1, 22, 6, 49, 1, 8, 37, 40, 1, 2, 6, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [0, 8, 19, 1, 30, 11, 31, 1, 19, 40, 43, 1, 31, 1, 1, 1, 8, 37, 40, 1, 11, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [0, 18, 20, 1, 30, 33, 1, 1, 19, 45, 46, 1, 31, 29, 1, 1, 8, 39, 35, 1, 11, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [0, 1, 2, 3, 15, 1, 17, 1, 19, 1, 6, 23, 22, 1, 1, 1, 18, 1, 11, 23, 21, 1, 11, 1, 20, 1, 1, 24, 1, 1, 1, 1],
  [0, 8, 9, 10, 15, 2, 16, 1, 19, 40, 28, 41, 22, 6, 29, 1, 18, 39, 34, 41, 21, 11, 48, 1, 20, 35, 35, 42, 1, 1, 1, 1],
  [0, 8, 9, 10, 30, 11, 32, 1, 19, 40, 28, 41, 31, 1, 1, 1, 18, 39, 34, 41, 33, 6, 26, 1, 20, 35, 35, 42, 1, 1, 1, 1],
  [0, 18, 19, 20, 30, 33, 31, 1, 19, 45, 43, 46, 31, 29, 1, 1, 18, 50, 45, 46, 33, 51, 29, 1, 20, 46, 46, 49, 1, 1, 1, 1],
  [0, 1, 9, 1, 30, 1, 32, 1, 20, 1, 35, 1, 1, 1, 1, 1, 18, 1, 34, 1, 33, 1, 26, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [0, 8, 19, 1, 30, 11, 31, 1, 20, 35, 46, 1, 1, 1, 1, 1, 18, 39, 45, 1, 33, 6, 29, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [0, 8, 19, 1, 44, 1, 1, 1, 20, 35, 46, 1, 1, 1, 1, 1, 18, 39, 45, 1, 32, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [0, 18, 20, 1, 44, 32, 1, 1, 20, 46, 49, 1, 1, 1, 1, 1, 18, 50, 46, 1, 32, 26, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
]

private def qAcceptList : List Nat :=
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0]

private def qAdjList : List (List (Nat × Nat)) := [
  [(0, 1), (1, 21), (2, 2), (3, 2), (4, 1), (5, 2), (6, 2), (7, 1)],
  [],
  [(1, 4)],
  [(1, 2), (20, 1), (24, 1)],
  [(1, 3), (26, 1)],
  [(1, 5), (31, 1)],
  [(1, 1)],
  [(49, 1)],
  [(1, 6), (10, 1), (14, 1)],
  [(1, 8), (2, 1), (10, 1), (14, 1), (16, 1)],
  [(1, 2), (6, 1), (11, 1), (18, 1), (19, 1), (23, 2)],
  [(1, 2)],
  [(1, 2), (28, 1), (32, 1)],
  [(42, 1)],
  [(46, 2)],
  [(1, 9), (16, 2), (25, 1)],
  [(1, 3), (19, 1), (27, 1), (30, 1)],
  [(1, 3), (11, 1)],
  [(1, 6), (6, 1), (8, 1), (9, 1), (11, 4), (12, 1), (13, 2)],
  [(1, 4), (6, 1), (8, 1), (9, 1), (11, 1), (13, 2), (15, 1), (17, 1)],
  [(0, 1), (1, 1), (2, 1), (3, 1)],
  [(1, 3), (6, 1), (22, 1), (28, 1)],
  [(1, 1), (9, 1)],
  [(35, 2)],
  [(20, 1)],
  [(1, 4), (38, 1)],
  [(37, 1)],
  [(1, 2), (38, 1)],
  [(11, 1), (32, 1), (36, 2)],
  [(8, 1)],
  [(1, 9), (9, 2), (15, 1)],
  [(0, 1), (1, 1)],
  [(1, 1), (8, 1)],
  [(1, 3), (2, 1), (19, 1), (27, 1)],
  [(6, 3), (26, 1), (36, 2)],
  [(10, 1)],
  [(41, 2)],
  [(1, 1), (38, 1)],
  [(43, 1), (45, 2), (50, 1)],
  [(1, 2), (36, 2)],
  [(1, 1), (36, 2)],
  [(28, 1), (34, 1), (39, 1), (40, 1)],
  [(18, 1), (19, 1)],
  [(25, 1), (27, 2), (30, 1), (37, 1)],
  [(0, 1), (1, 3)],
  [(2, 1), (16, 1), (25, 1), (27, 2), (37, 1)],
  [(8, 1), (9, 1)],
  [(40, 2), (44, 1)],
  [(11, 1), (40, 2)],
  [(0, 1)],
  [(6, 1), (11, 2), (25, 1), (27, 2), (37, 1), (47, 1)],
  [(6, 1), (40, 2)]
]

private def cls (a b : Row) : Fin 52 :=
  ⟨(clsTable.getD a.val []).getD b.val 0 % 52, Nat.mod_lt _ (by decide)⟩

private def qAccept (q : Fin 52) : ℕ :=
  qAcceptList.getD q.val 0

private def qAdj (q : Fin 52) : List (Fin 52 × ℕ) :=
  (qAdjList.getD q.val []).map fun p => (⟨p.1 % 52, Nat.mod_lt _ (by decide)⟩, p.2)

private def uStep (v : List ℕ) : List ℕ :=
  (List.finRange 52).map fun q => ((qAdj q).map fun p => p.2 * v.getD p.1.val 0).sum

private def uVec : ℕ → List ℕ
  | 0 => qAcceptList
  | k + 1 => uStep (uVec k)

private def U (k : ℕ) (q : Fin 52) : ℕ :=
  (uVec k).getD q.val 0

private theorem U_zero (q : Fin 52) : U 0 q = qAccept q := rfl

private theorem U_succ (k : ℕ) (q : Fin 52) :
    U (k + 1) q = ((qAdj q).map fun p => p.2 * U k p.1).sum := by
  rw [U, uVec, uStep, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [q.isLt])]
  simp [U]

private def insertSorted (x : Fin 52) : List (Fin 52) → List (Fin 52)
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

private def insSort : List (Fin 52) → List (Fin 52)
  | [] => []
  | x :: xs => insertSorted x (insSort xs)

private theorem insertSorted_perm (x : Fin 52) (l : List (Fin 52)) :
    (x :: l).Perm (insertSorted x l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    unfold insertSorted
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.swap y x ys).trans (List.Perm.cons y ih)

private theorem insSort_perm (l : List (Fin 52)) : l.Perm (insSort l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    exact (List.Perm.cons x ih).trans (insertSorted_perm x (insSort xs))

private theorem bisim_accept :
    ∀ a b : Row, (if validTriple a b 0 then 1 else 0) = qAccept (cls a b) := by
  decide

private def checkBisim : Bool :=
  (List.finRange 32).all fun a =>
    (List.finRange 32).all fun b =>
      insSort ((List.finRange 32).filterMap fun c =>
        if validTriple a b c then some (cls b c) else none) ==
      (qAdj (cls a b)).flatMap fun p => List.replicate p.2 p.1

private theorem checkBisim_true : checkBisim = true := by rfl

private theorem bisim_step (a b : Row) :
    insSort ((List.finRange 32).filterMap fun c =>
      if validTriple a b c then some (cls b c) else none) =
    (qAdj (cls a b)).flatMap fun p => List.replicate p.2 p.1 := by
  have h := checkBisim_true
  simp only [checkBisim, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at h
  exact h a b

private theorem sum_filterMap_ite {α : Type*} (l : List Row) (p : Row → Bool)
    (g : Row → α) (f : α → ℕ) :
    (l.map fun c => if p c then f (g c) else 0).sum =
      ((l.filterMap fun c => if p c then some (g c) else none).map f).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases hx : p x <;> simp [ih, hx]

private theorem sum_flatMap_replicate (l : List (Fin 52 × ℕ)) (f : Fin 52 → ℕ) :
    ((l.flatMap fun p => List.replicate p.2 p.1).map f).sum =
      (l.map fun p => p.2 * f p.1).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [List.flatMap_cons, List.map_append, List.sum_append, List.map_replicate,
      List.sum_replicate, smul_eq_mul, ih]

private theorem V_eq_U (k : ℕ) (a b : Row) : V k a b = U k (cls a b) := by
  induction k generalizing a b with
  | zero =>
    rw [V, U_zero]
    exact bisim_accept a b
  | succ k ih =>
    rw [V, U_succ]
    have hsum : (∑ c : Row, if validTriple a b c then V k b c else 0) =
        ((List.finRange 32).map fun c => if validTriple a b c then U k (cls b c) else 0).sum := by
      simp_rw [ih]
      rw [← Fin.sum_univ_def]
    rw [hsum, sum_filterMap_ite]
    have hperm := insSort_perm
      ((List.finRange 32).filterMap fun c => if validTriple a b c then some (cls b c) else none)
    rw [(hperm.map (U k)).sum_eq, bisim_step a b, sum_flatMap_replicate]

/-! ### Linear recurrence on the 52-state quotient and PowerSeries identity -/

private def Dlist : List ℤ :=
  [-1, 1, 1, 60, -52, -58, -1393, 980, 1261, 15867, -7896, -12862,
   -94858, 24304, 65529, 311194, -20075, -184239, -567185, -37876,
   275562, 537480, 73800, -168944, -174456, -8096, -8768, -1952,
   1664, 384, 384]

private def Nlist : List ℤ :=
  [1, 5, 6, -57, -283, -345, 1200, 5942, 7234, -11532, -57080, -67623,
   52803, 259034, 285093, -132231, -612804, -600857, 181998, 753306,
   607360, -99176, -344072, -182104, -16800, -10592, -288, 2048, 768, 384]

private def Dcoeff (j : Fin 31) : ℤ := Dlist.getD j.val 0
private def Ncoeff (j : Fin 30) : ℤ := Nlist.getD j.val 0

private def buildTable : ℕ → List ℕ → List (List ℕ)
  | 0, v => [v]
  | k + 1, v => v :: buildTable k (uStep v)

private def uTable : List (List ℕ) := buildTable 30 qAcceptList

private theorem buildTable_getD (m : ℕ) (v : List ℕ) (k : ℕ) (hk : k ≤ m) :
    (buildTable m v).getD k [] = uStep^[k] v := by
  induction m generalizing v k with
  | zero =>
    have : k = 0 := by omega
    subst this
    rfl
  | succ m ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [buildTable, List.getD_cons_succ, Function.iterate_succ_apply]
      exact ih (uStep v) k (by omega)

private theorem uVec_eq_iterate (k : ℕ) : uVec k = uStep^[k] qAcceptList := by
  induction k with
  | zero => rfl
  | succ k ih => rw [uVec, ih, Function.iterate_succ_apply']

private theorem uTable_getD (k : ℕ) (hk : k ≤ 30) (q : Fin 52) :
    (uTable.getD k []).getD q.val 0 = U k q := by
  rw [uTable, buildTable_getD 30 qAcceptList k hk, ← uVec_eq_iterate, U]

private def checkRec : Bool :=
  let tab := uTable
  (List.finRange 52).all fun q =>
    ((List.finRange 31).map fun j =>
      Dcoeff j * ((tab.getD (30 - j.val) []).getD q.val 0 : ℤ)).sum == 0

private theorem checkRec_true : checkRec = true := by rfl

private theorem rec_base_tab (q : Fin 52) :
    ∑ j : Fin 31, Dcoeff j * ((uTable.getD (30 - j.val) []).getD q.val 0 : ℤ) = 0 := by
  have h := checkRec_true
  simp only [checkRec, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at h
  rw [Fin.sum_univ_def]
  exact h q

private theorem sum_fin_list_swap {m : ℕ} (l : List (Fin 52 × ℕ)) (c : Fin m → ℤ)
    (f : Fin m → Fin 52 → ℕ) :
    (∑ j : Fin m, c j * (((l.map fun p => p.2 * f j p.1).sum : ℕ) : ℤ)) =
      (l.map fun p => (p.2 : ℤ) * ∑ j : Fin m, c j * (f j p.1 : ℤ)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, mul_add,
      Finset.sum_add_distrib, ih]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring

private theorem rec_all (n : ℕ) (q : Fin 52) :
    ∑ j : Fin 31, Dcoeff j * (U (n + 30 - j.val) q : ℤ) = 0 := by
  induction n generalizing q with
  | zero =>
    have h := rec_base_tab q
    simpa only [zero_add, uTable_getD _ (Nat.sub_le 30 _)] using h
  | succ n ih =>
    have hstep : ∀ j : Fin 31,
        U (n + 1 + 30 - j.val) q = ((qAdj q).map fun p => p.2 * U (n + 30 - j.val) p.1).sum := by
      intro j
      have hidx : n + 1 + 30 - j.val = (n + 30 - j.val) + 1 := by omega
      rw [hidx, U_succ]
    simp_rw [hstep]
    rw [sum_fin_list_swap]
    have hzero : ((qAdj q).map fun p => (p.2 : ℤ) * ∑ j : Fin 31, Dcoeff j * (U (n + 30 - j.val) p.1 : ℤ)) =
        (qAdj q).map fun _ => (0 : ℤ) := by
      refine List.map_congr_left fun p _ => ?_
      rw [ih p.1, mul_zero]
    rw [hzero, List.map_const', List.sum_replicate, smul_zero]

private def checkInit : Bool :=
  let tab := uTable
  (List.finRange 31).all fun k =>
    ((List.finRange 31).map fun j =>
      if j.val ≤ k.val then
        (if k.val - j.val = 0 then (0 : ℤ) else ((tab.getD (k.val - j.val) []).getD 0 0 : ℤ)) *
          Dcoeff j
      else 0).sum ==
    (if h : 1 ≤ k.val then -Ncoeff ⟨k.val - 1, by omega⟩ else 0)

private theorem checkInit_true : checkInit = true := by rfl

private theorem init_check_tab (k : Fin 31) :
    ∑ j : Fin 31,
      (if j.val ≤ k.val then
        (if k.val - j.val = 0 then (0 : ℤ) else ((uTable.getD (k.val - j.val) []).getD 0 0 : ℤ)) *
          Dcoeff j
      else 0) =
    (if h : 1 ≤ k.val then -Ncoeff ⟨k.val - 1, by omega⟩ else 0) := by
  have h := checkInit_true
  simp only [checkInit, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at h
  rw [Fin.sum_univ_def]
  exact h k

private theorem cls_zero_zero : cls 0 0 = 0 := by decide

private theorem a_eq_U (n : ℕ) : a n = U n 0 := by
  rw [a_eq_V, V_eq_U, cls_zero_zero]

private theorem coeff_mul_C_X_pow (f : PowerSeries ℚ) (c : ℚ) (j k : ℕ) :
    PowerSeries.coeff k (f * (C c * X ^ j)) =
      if j ≤ k then PowerSeries.coeff (k - j) f * c else 0 := by
  have hcomm : f * (C c * X ^ j) = C c * (X ^ j * f) := by ring
  rw [hcomm, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> ring

private theorem D_eq_sum :
    (-1 + X + X ^ 2 + 60 * X ^ 3 - 52 * X ^ 4 - 58 * X ^ 5 - 1393 * X ^ 6 + 980 * X ^ 7 +
      1261 * X ^ 8 + 15867 * X ^ 9 - 7896 * X ^ 10 - 12862 * X ^ 11 - 94858 * X ^ 12 +
      24304 * X ^ 13 + 65529 * X ^ 14 + 311194 * X ^ 15 - 20075 * X ^ 16 - 184239 * X ^ 17 -
      567185 * X ^ 18 - 37876 * X ^ 19 + 275562 * X ^ 20 + 537480 * X ^ 21 + 73800 * X ^ 22 -
      168944 * X ^ 23 - 174456 * X ^ 24 - 8096 * X ^ 25 - 8768 * X ^ 26 - 1952 * X ^ 27 +
      1664 * X ^ 28 + 384 * X ^ 29 + 384 * X ^ 30 : PowerSeries ℚ) =
      ∑ j : Fin 31, C (Dcoeff j : ℚ) * X ^ j.val := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Dcoeff, Dlist]
  norm_num [map_neg, map_ofNat, map_one]
  ring

private theorem negX_N_eq_sum :
    (-X * (1 + 5 * X + 6 * X ^ 2 - 57 * X ^ 3 - 283 * X ^ 4 - 345 * X ^ 5 + 1200 * X ^ 6 +
      5942 * X ^ 7 + 7234 * X ^ 8 - 11532 * X ^ 9 - 57080 * X ^ 10 - 67623 * X ^ 11 +
      52803 * X ^ 12 + 259034 * X ^ 13 + 285093 * X ^ 14 - 132231 * X ^ 15 - 612804 * X ^ 16 -
      600857 * X ^ 17 + 181998 * X ^ 18 + 753306 * X ^ 19 + 607360 * X ^ 20 - 99176 * X ^ 21 -
      344072 * X ^ 22 - 182104 * X ^ 23 - 16800 * X ^ 24 - 10592 * X ^ 25 - 288 * X ^ 26 +
      2048 * X ^ 27 + 768 * X ^ 28 + 384 * X ^ 29 : PowerSeries ℚ)) =
      ∑ j : Fin 30, C (-(Ncoeff j : ℚ)) * X ^ (j.val + 1) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Ncoeff, Nlist]
  norm_num [map_neg, map_ofNat, map_one]
  ring

theorem main :
    (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        (-1 + X + X ^ 2 + 60 * X ^ 3 - 52 * X ^ 4 - 58 * X ^ 5 - 1393 * X ^ 6 + 980 * X ^ 7 +
          1261 * X ^ 8 + 15867 * X ^ 9 - 7896 * X ^ 10 - 12862 * X ^ 11 - 94858 * X ^ 12 +
          24304 * X ^ 13 + 65529 * X ^ 14 + 311194 * X ^ 15 - 20075 * X ^ 16 - 184239 * X ^ 17 -
          567185 * X ^ 18 - 37876 * X ^ 19 + 275562 * X ^ 20 + 537480 * X ^ 21 + 73800 * X ^ 22 -
          168944 * X ^ 23 - 174456 * X ^ 24 - 8096 * X ^ 25 - 8768 * X ^ 26 - 1952 * X ^ 27 +
          1664 * X ^ 28 + 384 * X ^ 29 + 384 * X ^ 30) =
      -X * (1 + 5 * X + 6 * X ^ 2 - 57 * X ^ 3 - 283 * X ^ 4 - 345 * X ^ 5 + 1200 * X ^ 6 +
        5942 * X ^ 7 + 7234 * X ^ 8 - 11532 * X ^ 9 - 57080 * X ^ 10 - 67623 * X ^ 11 +
        52803 * X ^ 12 + 259034 * X ^ 13 + 285093 * X ^ 14 - 132231 * X ^ 15 - 612804 * X ^ 16 -
        600857 * X ^ 17 + 181998 * X ^ 18 + 753306 * X ^ 19 + 607360 * X ^ 20 - 99176 * X ^ 21 -
        344072 * X ^ 22 - 182104 * X ^ 23 - 16800 * X ^ 24 - 10592 * X ^ 25 - 288 * X ^ 26 +
        2048 * X ^ 27 + 768 * X ^ 28 + 384 * X ^ 29) := by
  rw [D_eq_sum, negX_N_eq_sum]
  let A : PowerSeries ℚ := PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)
  change A * ∑ j : Fin 31, C (Dcoeff j : ℚ) * X ^ j.val =
    ∑ j : Fin 30, C (-(Ncoeff j : ℚ)) * X ^ (j.val + 1)
  ext k
  rw [Finset.mul_sum, map_sum, map_sum]
  simp_rw [coeff_mul_C_X_pow, coeff_C_mul_X_pow]
  by_cases hk : k ≤ 30
  · have hinit := init_check_tab ⟨k, by omega⟩
    have hinitQ :
        (∑ j : Fin 31,
          if j.val ≤ k then
            (if k - j.val = 0 then (0 : ℚ) else (a (k - j.val) : ℚ)) * (Dcoeff j : ℚ)
          else 0) =
        (if h : 1 ≤ k then -(Ncoeff ⟨k - 1, by omega⟩ : ℚ) else 0) := by
      have hcast : ((∑ j : Fin 31,
          if j.val ≤ k then
            (if k - j.val = 0 then (0 : ℤ) else ((uTable.getD (k - j.val) []).getD 0 0 : ℤ)) *
              Dcoeff j
          else 0 : ℤ) : ℚ) =
        ((if h : 1 ≤ k then -Ncoeff ⟨k - 1, by omega⟩ else 0 : ℤ) : ℚ) := by
        exact_mod_cast hinit
      rw [Int.cast_sum] at hcast
      have hcastL :
          (∑ j : Fin 31,
            if j.val ≤ k then
              (if k - j.val = 0 then (0 : ℚ) else (a (k - j.val) : ℚ)) * (Dcoeff j : ℚ)
            else 0) =
          ∑ j : Fin 31,
            ((if j.val ≤ k then
              (if k - j.val = 0 then (0 : ℤ) else ((uTable.getD (k - j.val) []).getD 0 0 : ℤ)) *
                Dcoeff j
            else 0 : ℤ) : ℚ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j.val ≤ k
        · simp only [hj, ↓reduceIte, Int.cast_mul]
          have hu : (uTable.getD (k - j.val) []).getD 0 0 = a (k - j.val) := by
            rw [a_eq_U]; exact uTable_getD (k - j.val) (by omega) 0
          rw [hu]
          by_cases h0 : k - j.val = 0 <;> simp [h0]
        · simp [hj]
      rw [hcastL, hcast]
      split_ifs <;> simp
    have hlhs : (∑ j : Fin 31, if j.val ≤ k then PowerSeries.coeff (k - j.val) A * (Dcoeff j : ℚ) else 0) =
        ∑ j : Fin 31, if j.val ≤ k then
          (if k - j.val = 0 then (0 : ℚ) else (a (k - j.val) : ℚ)) * (Dcoeff j : ℚ) else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [A]
    have hrhs : (∑ j : Fin 30, if k = j.val + 1 then -(Ncoeff j : ℚ) else 0) =
        if h : 1 ≤ k then -(Ncoeff ⟨k - 1, by omega⟩ : ℚ) else 0 := by
      split_ifs with h
      · have : ∀ j : Fin 30, (k = j.val + 1) ↔ j = ⟨k - 1, by omega⟩ := fun j => by
          constructor
          · intro hj; exact Fin.ext (by dsimp; omega)
          · intro hj; subst hj; dsimp; omega
        simp_rw [this]
        simp
      · apply Finset.sum_eq_zero
        intro j _
        have : k ≠ j.val + 1 := by omega
        simp [this]
    rw [hlhs, hrhs, hinitQ]
  · have hrhs : (∑ j : Fin 30, if k = j.val + 1 then -(Ncoeff j : ℚ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have : k ≠ j.val + 1 := by omega
      simp [this]
    rw [hrhs]
    have hrec := rec_all (k - 30) 0
    have hrecQ : (∑ j : Fin 31, (Dcoeff j : ℚ) * (U (k - 30 + 30 - j.val) 0 : ℚ)) = 0 := by
      have : ((∑ j : Fin 31, Dcoeff j * (U (k - 30 + 30 - j.val) 0 : ℤ) : ℤ) : ℚ) = 0 := by
        exact_mod_cast hrec
      simpa [Int.cast_sum] using this
    rw [← hrecQ]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : j.val ≤ k := by omega
    have hnz : k - j.val ≠ 0 := by omega
    have hidx : k - 30 + 30 - j.val = k - j.val := by omega
    simp only [hj, ↓reduceIte, A, PowerSeries.coeff_mk, hnz, a_eq_U, hidx]
    ring

end OMA.P_oeis_a183452

theorem OMA.solution : type_of% @OMA.S_oeis_a183452.main :=
  OMA.P_oeis_a183452.main
