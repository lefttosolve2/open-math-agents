import OMAStatements.S_mo_166303

/-!
# Proof for MathOverflow 166303

Proves `OMA.S_mo_166303.main`: verifies all 14 entries of the power-occurrence covariance
matrices for binary words of lengths `n = 2, 3, 4` (`2 ≤ a, b ≤ n`).

Each count `occ k w` is rewritten to a purely computable recursive sum `occL k n l` over `List Bool`
and each uniform expectation over `Fin n → Bool` is reduced to a binary tree `sumList n`, reducing
the scaled integer covariances `numCov n a b` via kernel `decide` and the rational matrix entries
via `norm_num`.
-/

namespace OMA.P_mo_166303

open OMA.S_mo_166303

private def allLt : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | m + 1, p => allLt m p && p m

private lemma allLt_eq_true (m : ℕ) (p : ℕ → Bool) :
    (allLt m p = true) ↔ ∀ j < m, p j = true := by
  induction m with
  | zero => simp [allLt]
  | succ m ih =>
    simp only [allLt, Bool.and_eq_true, ih, Nat.lt_succ_iff_lt_or_eq]
    constructor
    · rintro ⟨h1, h2⟩ j (hj | rfl)
      · exact h1 j hj
      · exact h2
    · intro h
      exact ⟨fun j hj => h j (Or.inl hj), h m (Or.inr rfl)⟩

private def sumNat : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

private lemma sum_range_eq_sumNat (n : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ Finset.range n, f i) = sumNat n f := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => simp [Finset.sum_range_succ, sumNat, ih]

private def occL (k n : ℕ) (l : List Bool) : ℕ :=
  sumNat n fun i =>
    sumNat n fun j =>
      if i + k * (j + 1) ≤ n then
        if allLt (k * (j + 1)) (fun t =>
            decide ((if i + t < n then l.getD (i + t) false else false) =
              (if i + t % (j + 1) < n then l.getD (i + t % (j + 1)) false else false)))
        then 1 else 0
      else 0

private lemma occ_eq_occL (k n : ℕ) (l : List Bool) :
    occ k (fun i : Fin n => l.getD i.1 false) = occL k n l := by
  rw [occ, Finset.card_filter, Finset.sum_product]
  have hIcc : Finset.Icc 1 n = (Finset.range n).image (· + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨h1, hn⟩; exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩; omega
  have hletter : ∀ m : ℕ, letter (fun i : Fin n => l.getD i.1 false) m =
      (if m < n then l.getD m false else false) := fun m => rfl
  rw [sum_range_eq_sumNat]
  dsimp [occL]
  congr 1
  ext i
  rw [hIcc, Finset.sum_image (fun a _ b _ h => by omega), sum_range_eq_sumNat]
  congr 1
  ext j
  by_cases h1 : i + k * (j + 1) ≤ n
  · simp only [h1, true_and, ↓reduceIte]
    simp_rw [hletter]
    by_cases h2 : allLt (k * (j + 1)) (fun t =>
        decide ((if i + t < n then l.getD (i + t) false else false) =
          (if i + t % (j + 1) < n then l.getD (i + t % (j + 1)) false else false))) = true
    · have hall : ∀ t < k * (j + 1),
          (if i + t < n then l.getD (i + t) false else false) =
            (if i + t % (j + 1) < n then l.getD (i + t % (j + 1)) false else false) := by
        intro t ht
        simpa using (allLt_eq_true _ _).mp h2 t ht
      rw [if_pos hall, if_pos h2]
    · have hnot : ¬ ∀ t < k * (j + 1),
          (if i + t < n then l.getD (i + t) false else false) =
            (if i + t % (j + 1) < n then l.getD (i + t % (j + 1)) false else false) := by
        intro hall
        apply h2
        exact (allLt_eq_true _ _).mpr fun t ht => by rw [decide_eq_true_iff]; exact hall t ht
      rw [if_neg hnot, if_neg h2]
  · simp [h1]

private def sumList : ℕ → (List Bool → ℕ) → ℕ
  | 0, f => f []
  | n + 1, f => sumList n (fun l => f (true :: l)) + sumList n (fun l => f (false :: l))

private lemma sum_eq_sumList (n : ℕ) (f : (Fin n → Bool) → ℕ) :
    (∑ w : Fin n → Bool, f w) = sumList n (fun l => f (fun i => l.getD i.1 false)) := by
  induction n with
  | zero =>
    rw [Fintype.sum_unique]
    congr 1
    ext i
    exact i.elim0
  | succ n ih =>
    let e : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun w => (w 0, fun i => w i.succ)
        left_inv := fun ⟨b, w⟩ => Prod.ext (by simp) (funext fun i => by simp)
        right_inv := fun w => by
          ext i
          refine Fin.cases (by simp) (fun j => by simp) i }
    rw [← Fintype.sum_equiv e (fun p => f (e p)) f (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    dsimp [e, sumList]
    have hcons : ∀ (b : Bool) (l : List Bool),
        Fin.cons b (fun i : Fin n => l.getD i.1 false) =
          fun i : Fin (n + 1) => (b :: l).getD i.1 false := by
      intro b l
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp
    rw [ih (fun w => f (Fin.cons true w)), ih (fun w => f (Fin.cons false w))]
    simp_rw [hcons]

private def numCov (n a b : ℕ) : ℤ :=
  (2 ^ n : ℤ) * (sumList n (fun l => occL a n l * occL b n l) : ℤ) -
    (sumList n (fun l => occL a n l) : ℤ) * (sumList n (fun l => occL b n l) : ℤ)

private lemma cov_eq_numCov (n a b : ℕ) :
    cov n a b = (numCov n a b : ℚ) / (2 : ℚ) ^ (2 * n) := by
  have h1 : (∑ w : Fin n → Bool, (occ a w * occ b w : ℚ)) =
      (sumList n (fun l => occL a n l * occL b n l) : ℚ) := by
    have h := sum_eq_sumList n (fun w => occ a w * occ b w)
    have h' : sumList n (fun l => occ a (fun i : Fin n => l.getD i.1 false) *
        occ b (fun i : Fin n => l.getD i.1 false)) = sumList n (fun l => occL a n l * occL b n l) := by
      congr 1; ext l; rw [occ_eq_occL, occ_eq_occL]
    rw [h'] at h
    exact_mod_cast h
  have h2 : (∑ w : Fin n → Bool, (occ a w : ℚ)) = (sumList n (fun l => occL a n l) : ℚ) := by
    have h := sum_eq_sumList n (fun w => occ a w)
    have h' : sumList n (fun l => occ a (fun i : Fin n => l.getD i.1 false)) =
        sumList n (fun l => occL a n l) := by
      congr 1; ext l; rw [occ_eq_occL]
    rw [h'] at h
    exact_mod_cast h
  have h3 : (∑ w : Fin n → Bool, (occ b w : ℚ)) = (sumList n (fun l => occL b n l) : ℚ) := by
    have h := sum_eq_sumList n (fun w => occ b w)
    have h' : sumList n (fun l => occ b (fun i : Fin n => l.getD i.1 false)) =
        sumList n (fun l => occL b n l) := by
      congr 1; ext l; rw [occ_eq_occL]
    rw [h'] at h
    exact_mod_cast h
  rw [cov, h1, h2, h3]
  dsimp [numCov]
  have hpow : (2 : ℚ) ^ (2 * n) = (2 : ℚ) ^ n * (2 : ℚ) ^ n := by
    rw [two_mul, pow_add]
  rw [hpow]
  have hne : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [hne]
  push_cast
  ring

theorem solution_main : type_of% @OMA.S_mo_166303.main := by
  have hnums :
      numCov 2 2 2 = 4 ∧
      numCov 3 2 2 = 32 ∧ numCov 3 2 3 = 16 ∧ numCov 3 3 2 = 16 ∧ numCov 3 3 3 = 12 ∧
      numCov 4 2 2 = 240 ∧ numCov 4 2 3 = 160 ∧ numCov 4 2 4 = 72 ∧
      numCov 4 3 2 = 160 ∧ numCov 4 3 3 = 128 ∧ numCov 4 3 4 = 48 ∧
      numCov 4 4 2 = 72 ∧ numCov 4 4 3 = 48 ∧ numCov 4 4 4 = 28 := by
    decide
  simp only [cov_eq_numCov, hnums.1, hnums.2.1, hnums.2.2.1, hnums.2.2.2.1, hnums.2.2.2.2.1,
    hnums.2.2.2.2.2.1, hnums.2.2.2.2.2.2.1, hnums.2.2.2.2.2.2.2.1, hnums.2.2.2.2.2.2.2.2.1,
    hnums.2.2.2.2.2.2.2.2.2.1, hnums.2.2.2.2.2.2.2.2.2.2.1, hnums.2.2.2.2.2.2.2.2.2.2.2.1,
    hnums.2.2.2.2.2.2.2.2.2.2.2.2.1, hnums.2.2.2.2.2.2.2.2.2.2.2.2.2]
  norm_num

end OMA.P_mo_166303

theorem OMA.solution : type_of% @OMA.S_mo_166303.main :=
  OMA.P_mo_166303.solution_main
