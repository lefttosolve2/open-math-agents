import OMAStatements.S_mo_476259
import Mathlib

-- Problem: A differential equation and recurrence related to P-partitions
-- Statement: statements/mo-476259.lean (declaration OMA.S_mo_476259.main)
-- Credit: @mjkang-estrella
--
-- Proof idea: with wt V the product of the elements of V in odd position, let ec n k and oc n k be
-- the sums of wt over the 2k- and (2k+1)-subsets of [1,n]. Adding the new largest element n+1 gives
-- ec (n+1) (k+1) = ec n (k+1) + oc n k and oc (n+1) k = oc n k + (n+1) ec n k, hence
-- ec (n+2) (k+1) - 2 ec (n+1) (k+1) + ec n (k+1) = (n+1) ec n k, the coefficientwise recurrence.

namespace OMA.S_mo_476259

open Polynomial

/-- The weight of a finite set `V`: the product of its elements in odd position
(1st, 3rd, 5th, ... smallest), i.e. of the `v ∈ V` with an even number of smaller elements. -/
def wt (V : Finset ℕ) : ℤ := ∏ v ∈ V with Even (V.filter (fun u => u < v)).card, (v : ℤ)

/-- The even-size sums: `ec n k = ∑_{V ⊆ [1,n], |V| = 2k} wt V`. -/
def ec (n k : ℕ) : ℤ := ∑ V ∈ (Finset.Icc 1 n).powersetCard (2 * k), wt V

/-- The odd-size sums: `oc n k = ∑_{V ⊆ [1,n], |V| = 2k+1} wt V`. -/
def oc (n k : ℕ) : ℤ := ∑ V ∈ (Finset.Icc 1 n).powersetCard (2 * k + 1), wt V

lemma wt_empty : wt ∅ = 1 := by
  simp [wt]

/-- Adding a new largest element `a` to `V`: it lands in an odd position iff `|V|` is even. -/
lemma wt_insert (V : Finset ℕ) (a : ℕ) (h : ∀ u ∈ V, u < a) :
    wt (insert a V) = wt V * (if Even V.card then (a : ℤ) else 1) := by
  have ha : a ∉ V := fun h' => lt_irrefl _ (h a h')
  have hfa : (insert a V).filter (fun u => u < a) = V := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · omega
      · exact h1
    · intro hu
      exact ⟨Or.inr hu, h u hu⟩
  have hfv : ∀ v ∈ V, (insert a V).filter (fun u => u < v) = V.filter (fun u => u < v) := by
    intro v hv
    rw [Finset.filter_insert]
    have : ¬ a < v := not_lt.mpr (le_of_lt (h v hv))
    simp [this]
  have hcongr : V.filter (fun v => Even ((insert a V).filter (fun u => u < v)).card) =
      V.filter (fun v => Even (V.filter (fun u => u < v)).card) := by
    apply Finset.filter_congr
    intro v hv
    rw [hfv v hv]
  unfold wt
  rw [Finset.filter_insert, hfa, hcongr]
  by_cases he : Even V.card
  · have hnot : a ∉ V.filter (fun v => Even (V.filter (fun u => u < v)).card) := by
      intro hm
      exact ha (Finset.mem_of_mem_filter a hm)
    rw [if_pos he, if_pos he, Finset.prod_insert hnot, mul_comm]
  · rw [if_neg he, if_neg he, mul_one]

/-- Splitting the `(m+1)`-subsets of `insert a s` by whether they contain `a`. -/
lemma sum_powersetCard_insert (a : ℕ) (s : Finset ℕ) (ha : a ∉ s) (m : ℕ) (f : Finset ℕ → ℤ) :
    ∑ V ∈ (insert a s).powersetCard (m + 1), f V =
      ∑ V ∈ s.powersetCard (m + 1), f V + ∑ V ∈ s.powersetCard m, f (insert a V) := by
  rw [Finset.powersetCard_succ_insert ha, Finset.sum_union, Finset.sum_image]
  · intro x hx y hy hxy
    have hxa : a ∉ x := fun h => ha ((Finset.mem_powersetCard.mp hx).1 h)
    have hya : a ∉ y := fun h => ha ((Finset.mem_powersetCard.mp hy).1 h)
    have := congrArg (fun t => Finset.erase t a) hxy
    simpa [Finset.erase_insert hxa, Finset.erase_insert hya] using this
  · rw [Finset.disjoint_left]
    intro V hV hV'
    obtain ⟨W, _, rfl⟩ := Finset.mem_image.mp hV'
    exact ha ((Finset.mem_powersetCard.mp hV).1 (Finset.mem_insert_self a W))

lemma Icc_succ (n : ℕ) : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) :=
  (Finset.insert_Icc_right_eq_Icc_add_one (by omega)).symm

lemma lt_of_mem_sub {n m : ℕ} {V : Finset ℕ} (hV : V ∈ (Finset.Icc 1 n).powersetCard m) :
    ∀ u ∈ V, u < n + 1 := by
  intro u hu
  have := (Finset.mem_powersetCard.mp hV).1 hu
  rw [Finset.mem_Icc] at this
  omega

lemma card_of_mem {n m : ℕ} {V : Finset ℕ} (hV : V ∈ (Finset.Icc 1 n).powersetCard m) :
    V.card = m := (Finset.mem_powersetCard.mp hV).2

lemma ec_zero (n : ℕ) : ec n 0 = 1 := by
  simp [ec, wt_empty]

lemma ec_succ (n k : ℕ) : ec (n + 1) (k + 1) = ec n (k + 1) + oc n k := by
  unfold ec oc
  have hn : (n + 1) ∉ Finset.Icc 1 n := by simp
  rw [Icc_succ, show 2 * (k + 1) = (2 * k + 1) + 1 by ring,
    sum_powersetCard_insert _ _ hn]
  congr 1
  apply Finset.sum_congr rfl
  intro V hV
  rw [wt_insert V (n + 1) (lt_of_mem_sub hV), card_of_mem hV]
  have : ¬ Even (2 * k + 1) := by
    rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one k
  rw [if_neg this, mul_one]

lemma oc_succ (n k : ℕ) : oc (n + 1) k = oc n k + ((n : ℤ) + 1) * ec n k := by
  unfold ec oc
  have hn : (n + 1) ∉ Finset.Icc 1 n := by simp
  rw [Icc_succ, sum_powersetCard_insert _ _ hn, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro V hV
  rw [wt_insert V (n + 1) (lt_of_mem_sub hV), card_of_mem hV]
  rw [if_pos (even_two_mul k)]
  push_cast
  ring

lemma ec_rec (n k : ℕ) :
    ec (n + 2) (k + 1) = 2 * ec (n + 1) (k + 1) - ec n (k + 1) + ((n : ℤ) + 1) * ec n k := by
  have h1 := ec_succ (n + 1) k
  have h2 := ec_succ n k
  have h3 := oc_succ n k
  rw [show n + 1 + 1 = n + 2 by ring] at h1
  linarith

lemma ec_base0 (k : ℕ) : ec 0 k = if k = 0 then 1 else 0 := by
  rcases k with _ | k
  · simp [ec_zero]
  · simp only [ec, Nat.add_one_ne_zero, if_false]
    rw [Finset.powersetCard_eq_empty.mpr]
    · simp
    · simp

lemma ec_base1 (k : ℕ) : ec 1 k = if k = 0 then 1 else 0 := by
  rcases k with _ | k
  · simp [ec_zero]
  · simp only [ec, Nat.add_one_ne_zero, if_false]
    rw [Finset.powersetCard_eq_empty.mpr]
    · simp
    · simp; omega

theorem main_proof :
    ∀ G : ℕ → ℤ[X], G 0 = 1 → G 1 = 1 →
      (∀ n : ℕ, 1 ≤ n → G (n + 1) - 2 * G n + (1 - (n : ℤ[X]) * X) * G (n - 1) = 0) →
      ∀ n k : ℕ, (G n).coeff k =
        ∑ V ∈ (Finset.Icc 1 n).powersetCard (2 * k),
          ∏ v ∈ V with Even (V.filter (fun u => u < v)).card, (v : ℤ) := by
  intro G h0 h1 hrec
  -- coefficientwise form of the recurrence
  have hc : ∀ n k : ℕ, (G (n + 2)).coeff k =
      2 * (G (n + 1)).coeff k - (G n).coeff k +
        (if k = 0 then 0 else ((n : ℤ) + 1) * (G n).coeff (k - 1)) := by
    intro n k
    have h := hrec (n + 1) (by omega)
    rw [show n + 1 + 1 = n + 2 by ring, show n + 1 - 1 = n by omega] at h
    have h' := congrArg (fun p => Polynomial.coeff p k) h
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_zero, sub_mul,
      one_mul] at h'
    rcases k with _ | k
    · simp [mul_assoc] at h'
      simp
      linarith
    · have e : ((((n + 1 : ℕ) : ℤ[X]) * X * G n).coeff (k + 1)) = ((n : ℤ) + 1) * (G n).coeff k := by
        rw [mul_assoc, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
        push_cast; ring
      rw [e] at h'
      simp only [Polynomial.coeff_ofNat_mul] at h'
      simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
      linarith
  have key : ∀ n : ℕ, (∀ k, (G n).coeff k = ec n k) ∧ (∀ k, (G (n + 1)).coeff k = ec (n + 1) k) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun k => ?_, fun k => ?_⟩
      · rw [h0, ec_base0, Polynomial.coeff_one]
      · rw [zero_add, h1, ec_base1, Polynomial.coeff_one]
    | succ n ih =>
      refine ⟨ih.2, fun k => ?_⟩
      rw [show n + 1 + 1 = n + 2 by ring, hc]
      rcases k with _ | k
      · rw [ih.1, ih.2, ec_zero, ec_zero, ec_zero]
        simp
      · rw [ih.1, ih.2, ih.1, ec_rec]
        simp
  intro n k
  exact (key n).1 k

end OMA.S_mo_476259

theorem OMA.solution : type_of% @OMA.S_mo_476259.main := OMA.S_mo_476259.main_proof
