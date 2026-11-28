import OMAStatements.S_oeis_a183909
import Mathlib

/-!
# A183909: nondecreasing arrangements of n+2 numbers in 0..6, each the sum mod 7 of two others

Write N = n + 2. A nondecreasing arrangement s of N numbers in 0..6 is fixed by the numbers
c0, c1, c2, c3, c4, c5 of its entries 0, ..., 5 (the remaining N - (c0 + c1 + c2 + c3 + c4 + c5) entries are 6): s is the step
arrangement of these counts. Each number is the sum mod 7 of two others exactly when the
counts satisfy the condition `mc` below (for each present value v, one of the pairs u + w = v
mod 7 is available among the other entries). So a(n) is the number F(N) of count vectors of
sum N satisfying `mc`.

`mc` only looks at min(c0, 3) and min(cv, 2) for v ≥ 1. For a condition R that does not
change when a coordinate at or above its threshold K grows by one, moving that coordinate by
one gives F_R(N+1) - F_R(N) = F_{R, c ≤ K}(N+1) - F_{R, c < K}(N). Doing this for the 7
coordinates in turn, the difference of order 7 of F at N is a signed sum of counts of vectors
bounded in every coordinate, which all vanish once N ≥ 9. This is the recurrence for
n ≥ 14; a(0), ..., a(13) are computed by the kernel from the count vectors, which settles
the remaining n > 10 and the g.f.
-/

namespace OMA.P183909

open OMA.S_oeis_a183909 PowerSeries

/-- The value at position p of the step arrangement with the given counts. -/
def sv (c0 c1 c2 c3 c4 c5 p : ℕ) : ℕ :=
  if p < c0 then 0 else if p < c0 + c1 then 1 else if p < c0 + c1 + c2 then 2 else if p < c0 + c1 + c2 + c3 then 3 else if p < c0 + c1 + c2 + c3 + c4 then 4 else if p < c0 + c1 + c2 + c3 + c4 + c5 then 5 else 6

lemma sv_spec (c0 c1 c2 c3 c4 c5 p : ℕ) :
    (p < c0 ∧ sv c0 c1 c2 c3 c4 c5 p = 0) ∨
    (c0 ≤ p ∧ p < c0 + c1 ∧ sv c0 c1 c2 c3 c4 c5 p = 1) ∨
    (c0 + c1 ≤ p ∧ p < c0 + c1 + c2 ∧ sv c0 c1 c2 c3 c4 c5 p = 2) ∨
    (c0 + c1 + c2 ≤ p ∧ p < c0 + c1 + c2 + c3 ∧ sv c0 c1 c2 c3 c4 c5 p = 3) ∨
    (c0 + c1 + c2 + c3 ≤ p ∧ p < c0 + c1 + c2 + c3 + c4 ∧ sv c0 c1 c2 c3 c4 c5 p = 4) ∨
    (c0 + c1 + c2 + c3 + c4 ≤ p ∧ p < c0 + c1 + c2 + c3 + c4 + c5 ∧ sv c0 c1 c2 c3 c4 c5 p = 5) ∨
    (c0 + c1 + c2 + c3 + c4 + c5 ≤ p ∧ sv c0 c1 c2 c3 c4 c5 p = 6) := by
  unfold sv
  split_ifs <;> omega

lemma sv0 (c0 c1 c2 c3 c4 c5 p : ℕ) (h : p < c0) :
    sv c0 c1 c2 c3 c4 c5 p = 0 := by
  have := sv_spec c0 c1 c2 c3 c4 c5 p
  omega

lemma sv1 (c0 c1 c2 c3 c4 c5 p : ℕ) (h1 : c0 ≤ p) (h2 : p < c0 + c1) :
    sv c0 c1 c2 c3 c4 c5 p = 1 := by
  have := sv_spec c0 c1 c2 c3 c4 c5 p
  omega

lemma sv2 (c0 c1 c2 c3 c4 c5 p : ℕ) (h1 : c0 + c1 ≤ p) (h2 : p < c0 + c1 + c2) :
    sv c0 c1 c2 c3 c4 c5 p = 2 := by
  have := sv_spec c0 c1 c2 c3 c4 c5 p
  omega

lemma sv3 (c0 c1 c2 c3 c4 c5 p : ℕ) (h1 : c0 + c1 + c2 ≤ p) (h2 : p < c0 + c1 + c2 + c3) :
    sv c0 c1 c2 c3 c4 c5 p = 3 := by
  have := sv_spec c0 c1 c2 c3 c4 c5 p
  omega

lemma sv4 (c0 c1 c2 c3 c4 c5 p : ℕ) (h1 : c0 + c1 + c2 + c3 ≤ p) (h2 : p < c0 + c1 + c2 + c3 + c4) :
    sv c0 c1 c2 c3 c4 c5 p = 4 := by
  have := sv_spec c0 c1 c2 c3 c4 c5 p
  omega

lemma sv5 (c0 c1 c2 c3 c4 c5 p : ℕ) (h1 : c0 + c1 + c2 + c3 + c4 ≤ p) (h2 : p < c0 + c1 + c2 + c3 + c4 + c5) :
    sv c0 c1 c2 c3 c4 c5 p = 5 := by
  have := sv_spec c0 c1 c2 c3 c4 c5 p
  omega

lemma sv6 (c0 c1 c2 c3 c4 c5 p : ℕ) (h1 : c0 + c1 + c2 + c3 + c4 + c5 ≤ p) :
    sv c0 c1 c2 c3 c4 c5 p = 6 := by
  have := sv_spec c0 c1 c2 c3 c4 c5 p
  omega

/-- The step arrangement with the given counts. -/
def st (N c0 c1 c2 c3 c4 c5 : ℕ) : Fin N → Fin 7 := fun i =>
  ⟨sv c0 c1 c2 c3 c4 c5 i.val, by
    have := sv_spec c0 c1 c2 c3 c4 c5 i.val
    omega⟩

lemma st_val (N c0 c1 c2 c3 c4 c5 : ℕ) (i : Fin N) :
    (st N c0 c1 c2 c3 c4 c5 i).val = sv c0 c1 c2 c3 c4 c5 i.val := rfl

/-- A present 0 is the sum mod 7 of two other entries. -/
def k0 (c0 c1 c2 c3 c4 c5 c6 : ℕ) : Prop :=
  0 < c0 → (3 ≤ c0 ∨ (0 < c1 ∧ 0 < c6) ∨ (0 < c2 ∧ 0 < c5) ∨ (0 < c3 ∧ 0 < c4))

instance k0Dec (c0 c1 c2 c3 c4 c5 c6 : ℕ) : Decidable (k0 c0 c1 c2 c3 c4 c5 c6) := by
  unfold k0
  infer_instance

/-- A present 1 is the sum mod 7 of two other entries. -/
def k1 (c0 c1 c2 c3 c4 c5 c6 : ℕ) : Prop :=
  0 < c1 → ((2 ≤ c1 ∧ 0 < c0) ∨ (0 < c2 ∧ 0 < c6) ∨ (0 < c3 ∧ 0 < c5) ∨ 2 ≤ c4)

instance k1Dec (c0 c1 c2 c3 c4 c5 c6 : ℕ) : Decidable (k1 c0 c1 c2 c3 c4 c5 c6) := by
  unfold k1
  infer_instance

/-- A present 2 is the sum mod 7 of two other entries. -/
def k2 (c0 c1 c2 c3 c4 c5 c6 : ℕ) : Prop :=
  0 < c2 → ((2 ≤ c2 ∧ 0 < c0) ∨ 2 ≤ c1 ∨ (0 < c3 ∧ 0 < c6) ∨ (0 < c4 ∧ 0 < c5))

instance k2Dec (c0 c1 c2 c3 c4 c5 c6 : ℕ) : Decidable (k2 c0 c1 c2 c3 c4 c5 c6) := by
  unfold k2
  infer_instance

/-- A present 3 is the sum mod 7 of two other entries. -/
def k3 (c0 c1 c2 c3 c4 c5 c6 : ℕ) : Prop :=
  0 < c3 → ((2 ≤ c3 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c2) ∨ (0 < c4 ∧ 0 < c6) ∨ 2 ≤ c5)

instance k3Dec (c0 c1 c2 c3 c4 c5 c6 : ℕ) : Decidable (k3 c0 c1 c2 c3 c4 c5 c6) := by
  unfold k3
  infer_instance

/-- A present 4 is the sum mod 7 of two other entries. -/
def k4 (c0 c1 c2 c3 c4 c5 c6 : ℕ) : Prop :=
  0 < c4 → ((2 ≤ c4 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c3) ∨ 2 ≤ c2 ∨ (0 < c5 ∧ 0 < c6))

instance k4Dec (c0 c1 c2 c3 c4 c5 c6 : ℕ) : Decidable (k4 c0 c1 c2 c3 c4 c5 c6) := by
  unfold k4
  infer_instance

/-- A present 5 is the sum mod 7 of two other entries. -/
def k5 (c0 c1 c2 c3 c4 c5 c6 : ℕ) : Prop :=
  0 < c5 → ((2 ≤ c5 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c4) ∨ (0 < c2 ∧ 0 < c3) ∨ 2 ≤ c6)

instance k5Dec (c0 c1 c2 c3 c4 c5 c6 : ℕ) : Decidable (k5 c0 c1 c2 c3 c4 c5 c6) := by
  unfold k5
  infer_instance

/-- A present 6 is the sum mod 7 of two other entries. -/
def k6 (c0 c1 c2 c3 c4 c5 c6 : ℕ) : Prop :=
  0 < c6 → ((2 ≤ c6 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c5) ∨ (0 < c2 ∧ 0 < c4) ∨ 2 ≤ c3)

instance k6Dec (c0 c1 c2 c3 c4 c5 c6 : ℕ) : Decidable (k6 c0 c1 c2 c3 c4 c5 c6) := by
  unfold k6
  infer_instance

/-- The condition on the counts of 0, ..., 6. -/
def mc (c0 c1 c2 c3 c4 c5 c6 : ℕ) : Prop :=
  k0 c0 c1 c2 c3 c4 c5 c6 ∧ k1 c0 c1 c2 c3 c4 c5 c6 ∧ k2 c0 c1 c2 c3 c4 c5 c6 ∧ k3 c0 c1 c2 c3 c4 c5 c6 ∧ k4 c0 c1 c2 c3 c4 c5 c6 ∧ k5 c0 c1 c2 c3 c4 c5 c6 ∧ k6 c0 c1 c2 c3 c4 c5 c6

instance mcDec (c0 c1 c2 c3 c4 c5 c6 : ℕ) : Decidable (mc c0 c1 c2 c3 c4 c5 c6) := by
  unfold mc
  infer_instance

/-- `k0` as a Boolean, for the kernel. -/
def kb0 (c0 c1 c2 c3 c4 c5 c6 : ℕ) : Bool :=
  Nat.ble c0 0 || (Nat.ble 3 c0 || (Nat.ble 1 c1 && Nat.ble 1 c6) || (Nat.ble 1 c2 && Nat.ble 1 c5) || (Nat.ble 1 c3 && Nat.ble 1 c4))

lemma kb0_iff (c0 c1 c2 c3 c4 c5 c6 : ℕ) : kb0 c0 c1 c2 c3 c4 c5 c6 = true ↔ k0 c0 c1 c2 c3 c4 c5 c6 := by
  unfold kb0 k0
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]
  omega

/-- `k1` as a Boolean, for the kernel. -/
def kb1 (c0 c1 c2 c3 c4 c5 c6 : ℕ) : Bool :=
  Nat.ble c1 0 || ((Nat.ble 2 c1 && Nat.ble 1 c0) || (Nat.ble 1 c2 && Nat.ble 1 c6) || (Nat.ble 1 c3 && Nat.ble 1 c5) || Nat.ble 2 c4)

lemma kb1_iff (c0 c1 c2 c3 c4 c5 c6 : ℕ) : kb1 c0 c1 c2 c3 c4 c5 c6 = true ↔ k1 c0 c1 c2 c3 c4 c5 c6 := by
  unfold kb1 k1
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]
  omega

/-- `k2` as a Boolean, for the kernel. -/
def kb2 (c0 c1 c2 c3 c4 c5 c6 : ℕ) : Bool :=
  Nat.ble c2 0 || ((Nat.ble 2 c2 && Nat.ble 1 c0) || Nat.ble 2 c1 || (Nat.ble 1 c3 && Nat.ble 1 c6) || (Nat.ble 1 c4 && Nat.ble 1 c5))

lemma kb2_iff (c0 c1 c2 c3 c4 c5 c6 : ℕ) : kb2 c0 c1 c2 c3 c4 c5 c6 = true ↔ k2 c0 c1 c2 c3 c4 c5 c6 := by
  unfold kb2 k2
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]
  omega

/-- `k3` as a Boolean, for the kernel. -/
def kb3 (c0 c1 c2 c3 c4 c5 c6 : ℕ) : Bool :=
  Nat.ble c3 0 || ((Nat.ble 2 c3 && Nat.ble 1 c0) || (Nat.ble 1 c1 && Nat.ble 1 c2) || (Nat.ble 1 c4 && Nat.ble 1 c6) || Nat.ble 2 c5)

lemma kb3_iff (c0 c1 c2 c3 c4 c5 c6 : ℕ) : kb3 c0 c1 c2 c3 c4 c5 c6 = true ↔ k3 c0 c1 c2 c3 c4 c5 c6 := by
  unfold kb3 k3
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]
  omega

/-- `k4` as a Boolean, for the kernel. -/
def kb4 (c0 c1 c2 c3 c4 c5 c6 : ℕ) : Bool :=
  Nat.ble c4 0 || ((Nat.ble 2 c4 && Nat.ble 1 c0) || (Nat.ble 1 c1 && Nat.ble 1 c3) || Nat.ble 2 c2 || (Nat.ble 1 c5 && Nat.ble 1 c6))

lemma kb4_iff (c0 c1 c2 c3 c4 c5 c6 : ℕ) : kb4 c0 c1 c2 c3 c4 c5 c6 = true ↔ k4 c0 c1 c2 c3 c4 c5 c6 := by
  unfold kb4 k4
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]
  omega

/-- `k5` as a Boolean, for the kernel. -/
def kb5 (c0 c1 c2 c3 c4 c5 c6 : ℕ) : Bool :=
  Nat.ble c5 0 || ((Nat.ble 2 c5 && Nat.ble 1 c0) || (Nat.ble 1 c1 && Nat.ble 1 c4) || (Nat.ble 1 c2 && Nat.ble 1 c3) || Nat.ble 2 c6)

lemma kb5_iff (c0 c1 c2 c3 c4 c5 c6 : ℕ) : kb5 c0 c1 c2 c3 c4 c5 c6 = true ↔ k5 c0 c1 c2 c3 c4 c5 c6 := by
  unfold kb5 k5
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]
  omega

/-- `k6` as a Boolean, for the kernel. -/
def kb6 (c0 c1 c2 c3 c4 c5 c6 : ℕ) : Bool :=
  Nat.ble c6 0 || ((Nat.ble 2 c6 && Nat.ble 1 c0) || (Nat.ble 1 c1 && Nat.ble 1 c5) || (Nat.ble 1 c2 && Nat.ble 1 c4) || Nat.ble 2 c3)

lemma kb6_iff (c0 c1 c2 c3 c4 c5 c6 : ℕ) : kb6 c0 c1 c2 c3 c4 c5 c6 = true ↔ k6 c0 c1 c2 c3 c4 c5 c6 := by
  unfold kb6 k6
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]
  omega

/-- `mc` as a Boolean, for the kernel. -/
def mcb (c0 c1 c2 c3 c4 c5 c6 : ℕ) : Bool :=
  kb0 c0 c1 c2 c3 c4 c5 c6 && (kb1 c0 c1 c2 c3 c4 c5 c6 && (kb2 c0 c1 c2 c3 c4 c5 c6 && (kb3 c0 c1 c2 c3 c4 c5 c6 && (kb4 c0 c1 c2 c3 c4 c5 c6 && (kb5 c0 c1 c2 c3 c4 c5 c6 && (kb6 c0 c1 c2 c3 c4 c5 c6))))))

lemma mcb_iff (c0 c1 c2 c3 c4 c5 c6 : ℕ) : mcb c0 c1 c2 c3 c4 c5 c6 = true ↔ mc c0 c1 c2 c3 c4 c5 c6 := by
  unfold mcb mc
  simp only [Bool.and_eq_true, kb0_iff, kb1_iff, kb2_iff, kb3_iff, kb4_iff, kb5_iff, kb6_iff]

lemma mcb_ite (c0 c1 c2 c3 c4 c5 c6 : ℕ) :
    (bif mcb c0 c1 c2 c3 c4 c5 c6 then 1 else 0 : ℕ) = if mc c0 c1 c2 c3 c4 c5 c6 then 1 else 0 := by
  by_cases h : mc c0 c1 c2 c3 c4 c5 c6
  · simp only [if_pos h, (mcb_iff c0 c1 c2 c3 c4 c5 c6).2 h, cond_true]
  · have hb : mcb c0 c1 c2 c3 c4 c5 c6 = false := by
      cases hm : mcb c0 c1 c2 c3 c4 c5 c6
      · rfl
      · exact absurd ((mcb_iff c0 c1 c2 c3 c4 c5 c6).1 hm) h
    simp only [if_neg h, hb, cond_false]

/-- The sum of f over 0, ..., k - 1, by plain recursion, for the kernel. -/
noncomputable def sumTo (f : ℕ → ℕ) (k : ℕ) : ℕ := Nat.rec 0 (fun i acc => acc + f i) k

lemma sumTo_eq (f : ℕ → ℕ) (k : ℕ) : sumTo f k = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero =>
    show (0 : ℕ) = _
    simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

lemma card_lt (N m : ℕ) (hm : m ≤ N) :
    (Finset.univ.filter (fun j : Fin N => j.val < m)).card = m := by
  rw [← Finset.card_range m]
  apply Finset.card_bij (fun j _ => j.val)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simpa using hj
  · intro j1 _ j2 _ h
    exact Fin.ext h
  · intro b hb
    simp only [Finset.mem_range] at hb
    exact ⟨⟨b, by omega⟩, by simp [hb], rfl⟩

/-- The number of entries of s below v. -/
def cnt {N : ℕ} (s : Fin N → Fin 7) (v : ℕ) : ℕ :=
  (Finset.univ.filter (fun j : Fin N => (s j).val < v)).card

lemma mono_iff {N : ℕ} (s : Fin N → Fin 7) (hs : ∀ i j : Fin N, i ≤ j → s i ≤ s j) (v : ℕ)
    (i : Fin N) : (s i).val < v ↔ i.val < cnt s v := by
  unfold cnt
  have hi := i.is_lt
  constructor
  · intro h
    have hsub : Finset.univ.filter (fun j : Fin N => j.val < i.val + 1) ⊆
        Finset.univ.filter (fun j : Fin N => (s j).val < v) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have := hs j i (by rw [Fin.le_iff_val_le_val]; omega)
      rw [Fin.le_iff_val_le_val] at this
      omega
    have := Finset.card_le_card hsub
    rw [card_lt N (i.val + 1) (by omega)] at this
    omega
  · intro h
    by_contra hc
    have hsub : Finset.univ.filter (fun j : Fin N => (s j).val < v) ⊆
        Finset.univ.filter (fun j : Fin N => j.val < i.val) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hji
      have := hs i j (by rw [Fin.le_iff_val_le_val]; omega)
      rw [Fin.le_iff_val_le_val] at this
      omega
    have := Finset.card_le_card hsub
    rw [card_lt N i.val (by omega)] at this
    omega

lemma cnt_mono {N : ℕ} (s : Fin N → Fin 7) (v w : ℕ) (h : v ≤ w) : cnt s v ≤ cnt s w := by
  unfold cnt
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  omega

lemma cnt_le {N : ℕ} (s : Fin N → Fin 7) (v : ℕ) : cnt s v ≤ N := by
  unfold cnt
  have h := Finset.card_filter_le Finset.univ (fun j : Fin N => (s j).val < v)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- A nondecreasing arrangement is the step arrangement of its counts. -/
lemma st_eq {N : ℕ} (s : Fin N → Fin 7) (hs : ∀ i j : Fin N, i ≤ j → s i ≤ s j) :
    st N (cnt s 1) (cnt s 2 - cnt s 1) (cnt s 3 - cnt s 2) (cnt s 4 - cnt s 3) (cnt s 5 - cnt s 4) (cnt s 6 - cnt s 5) = s := by
  funext i
  have h1 := mono_iff s hs 1 i
  have h2 := mono_iff s hs 2 i
  have h3 := mono_iff s hs 3 i
  have h4 := mono_iff s hs 4 i
  have h5 := mono_iff s hs 5 i
  have h6 := mono_iff s hs 6 i
  have m1 := cnt_mono s 1 2 (by norm_num)
  have m2 := cnt_mono s 2 3 (by norm_num)
  have m3 := cnt_mono s 3 4 (by norm_num)
  have m4 := cnt_mono s 4 5 (by norm_num)
  have m5 := cnt_mono s 5 6 (by norm_num)
  have hlt := (s i).is_lt
  apply Fin.ext
  rw [st_val]
  have := sv_spec (cnt s 1) (cnt s 2 - cnt s 1) (cnt s 3 - cnt s 2) (cnt s 4 - cnt s 3) (cnt s 5 - cnt s 4) (cnt s 6 - cnt s 5) i.val
  omega

lemma st_mono (N c0 c1 c2 c3 c4 c5 : ℕ) :
    ∀ i j : Fin N, i ≤ j → st N c0 c1 c2 c3 c4 c5 i ≤ st N c0 c1 c2 c3 c4 c5 j := by
  intro i j hij
  rw [Fin.le_iff_val_le_val] at hij ⊢
  rw [st_val, st_val]
  rcases sv_spec c0 c1 c2 c3 c4 c5 i.val with si | si | si | si | si | si | si <;>
  rcases sv_spec c0 c1 c2 c3 c4 c5 j.val with sj | sj | sj | sj | sj | sj | sj <;>
  omega

lemma cnt_st_aux (N c0 c1 c2 c3 c4 c5 v t : ℕ) (ht : t ≤ N)
    (h : ∀ j : Fin N, (st N c0 c1 c2 c3 c4 c5 j).val < v ↔ j.val < t) :
    cnt (st N c0 c1 c2 c3 c4 c5) v = t := by
  unfold cnt
  rw [Finset.filter_congr (fun j _ => h j)]
  exact card_lt N t ht

lemma card_st (N c0 c1 c2 c3 c4 c5 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 ≤ N) :
    cnt (st N c0 c1 c2 c3 c4 c5) 1 = c0 ∧
    cnt (st N c0 c1 c2 c3 c4 c5) 2 = c0 + c1 ∧
    cnt (st N c0 c1 c2 c3 c4 c5) 3 = c0 + c1 + c2 ∧
    cnt (st N c0 c1 c2 c3 c4 c5) 4 = c0 + c1 + c2 + c3 ∧
    cnt (st N c0 c1 c2 c3 c4 c5) 5 = c0 + c1 + c2 + c3 + c4 ∧
    cnt (st N c0 c1 c2 c3 c4 c5) 6 = c0 + c1 + c2 + c3 + c4 + c5 := by
  refine ⟨cnt_st_aux N c0 c1 c2 c3 c4 c5 1 (c0) (by omega) ?_,
    cnt_st_aux N c0 c1 c2 c3 c4 c5 2 (c0 + c1) (by omega) ?_,
    cnt_st_aux N c0 c1 c2 c3 c4 c5 3 (c0 + c1 + c2) (by omega) ?_,
    cnt_st_aux N c0 c1 c2 c3 c4 c5 4 (c0 + c1 + c2 + c3) (by omega) ?_,
    cnt_st_aux N c0 c1 c2 c3 c4 c5 5 (c0 + c1 + c2 + c3 + c4) (by omega) ?_,
    cnt_st_aux N c0 c1 c2 c3 c4 c5 6 (c0 + c1 + c2 + c3 + c4 + c5) (by omega) ?_⟩
  · intro j
    rw [st_val]
    have := sv_spec c0 c1 c2 c3 c4 c5 j.val
    omega
  · intro j
    rw [st_val]
    have := sv_spec c0 c1 c2 c3 c4 c5 j.val
    omega
  · intro j
    rw [st_val]
    have := sv_spec c0 c1 c2 c3 c4 c5 j.val
    omega
  · intro j
    rw [st_val]
    have := sv_spec c0 c1 c2 c3 c4 c5 j.val
    omega
  · intro j
    rw [st_val]
    have := sv_spec c0 c1 c2 c3 c4 c5 j.val
    omega
  · intro j
    rw [st_val]
    have := sv_spec c0 c1 c2 c3 c4 c5 j.val
    omega

/-- Position i of the step arrangement is the sum mod 7 of two others. -/
abbrev Wit (N c0 c1 c2 c3 c4 c5 : ℕ) (i : Fin N) : Prop :=
  ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
    ((st N c0 c1 c2 c3 c4 c5 i) : ℕ) =
      (((st N c0 c1 c2 c3 c4 c5 j) : ℕ) + ((st N c0 c1 c2 c3 c4 c5 k) : ℕ)) % 7

lemma P_at (N c0 c1 c2 c3 c4 c5 : ℕ)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 c4 c5 i) : ℕ) =
        (((st N c0 c1 c2 c3 c4 c5 j) : ℕ) + ((st N c0 c1 c2 c3 c4 c5 k) : ℕ)) % 7)
    (p : ℕ) (hp : p < N) :
    ∃ x y : ℕ, x < N ∧ y < N ∧ x ≠ p ∧ y ≠ p ∧ x ≠ y ∧
      sv c0 c1 c2 c3 c4 c5 p = (sv c0 c1 c2 c3 c4 c5 x + sv c0 c1 c2 c3 c4 c5 y) % 7 := by
  obtain ⟨j, k, hj, hk, hjk, he⟩ := h ⟨p, hp⟩
  exact ⟨j.val, k.val, j.is_lt, k.is_lt, fun e => hj (Fin.ext e), fun e => hk (Fin.ext e),
    fun e => hjk (Fin.ext e), he⟩

set_option maxHeartbeats 1000000 in
lemma pm0 (N c0 c1 c2 c3 c4 c5 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 ≤ N)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 c4 c5 i) : ℕ) =
        (((st N c0 c1 c2 c3 c4 c5 j) : ℕ) + ((st N c0 c1 c2 c3 c4 c5 k) : ℕ)) % 7)
    (hp : 0 < c0) :
    3 ≤ c0 ∨ (0 < c1 ∧ 0 < N - (c0 + c1 + c2 + c3 + c4 + c5)) ∨ (0 < c2 ∧ 0 < c5) ∨ (0 < c3 ∧ 0 < c4) := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N c0 c1 c2 c3 c4 c5 h (0) (by omega)
  have e1 := sv0 c0 c1 c2 c3 c4 c5 (0) (by omega)
  rcases sv_spec c0 c1 c2 c3 c4 c5 x with sx | sx | sx | sx | sx | sx | sx <;>
  rcases sv_spec c0 c1 c2 c3 c4 c5 y with sy | sy | sy | sy | sy | sy | sy <;>
  omega

set_option maxHeartbeats 1000000 in
lemma pm1 (N c0 c1 c2 c3 c4 c5 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 ≤ N)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 c4 c5 i) : ℕ) =
        (((st N c0 c1 c2 c3 c4 c5 j) : ℕ) + ((st N c0 c1 c2 c3 c4 c5 k) : ℕ)) % 7)
    (hp : 0 < c1) :
    (2 ≤ c1 ∧ 0 < c0) ∨ (0 < c2 ∧ 0 < N - (c0 + c1 + c2 + c3 + c4 + c5)) ∨ (0 < c3 ∧ 0 < c5) ∨ 2 ≤ c4 := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N c0 c1 c2 c3 c4 c5 h (c0) (by omega)
  have e1 := sv1 c0 c1 c2 c3 c4 c5 (c0) (by omega) (by omega)
  rcases sv_spec c0 c1 c2 c3 c4 c5 x with sx | sx | sx | sx | sx | sx | sx <;>
  rcases sv_spec c0 c1 c2 c3 c4 c5 y with sy | sy | sy | sy | sy | sy | sy <;>
  omega

set_option maxHeartbeats 1000000 in
lemma pm2 (N c0 c1 c2 c3 c4 c5 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 ≤ N)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 c4 c5 i) : ℕ) =
        (((st N c0 c1 c2 c3 c4 c5 j) : ℕ) + ((st N c0 c1 c2 c3 c4 c5 k) : ℕ)) % 7)
    (hp : 0 < c2) :
    (2 ≤ c2 ∧ 0 < c0) ∨ 2 ≤ c1 ∨ (0 < c3 ∧ 0 < N - (c0 + c1 + c2 + c3 + c4 + c5)) ∨ (0 < c4 ∧ 0 < c5) := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N c0 c1 c2 c3 c4 c5 h (c0 + c1) (by omega)
  have e1 := sv2 c0 c1 c2 c3 c4 c5 (c0 + c1) (by omega) (by omega)
  rcases sv_spec c0 c1 c2 c3 c4 c5 x with sx | sx | sx | sx | sx | sx | sx <;>
  rcases sv_spec c0 c1 c2 c3 c4 c5 y with sy | sy | sy | sy | sy | sy | sy <;>
  omega

set_option maxHeartbeats 1000000 in
lemma pm3 (N c0 c1 c2 c3 c4 c5 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 ≤ N)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 c4 c5 i) : ℕ) =
        (((st N c0 c1 c2 c3 c4 c5 j) : ℕ) + ((st N c0 c1 c2 c3 c4 c5 k) : ℕ)) % 7)
    (hp : 0 < c3) :
    (2 ≤ c3 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c2) ∨ (0 < c4 ∧ 0 < N - (c0 + c1 + c2 + c3 + c4 + c5)) ∨ 2 ≤ c5 := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N c0 c1 c2 c3 c4 c5 h (c0 + c1 + c2) (by omega)
  have e1 := sv3 c0 c1 c2 c3 c4 c5 (c0 + c1 + c2) (by omega) (by omega)
  rcases sv_spec c0 c1 c2 c3 c4 c5 x with sx | sx | sx | sx | sx | sx | sx <;>
  rcases sv_spec c0 c1 c2 c3 c4 c5 y with sy | sy | sy | sy | sy | sy | sy <;>
  omega

set_option maxHeartbeats 1000000 in
lemma pm4 (N c0 c1 c2 c3 c4 c5 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 ≤ N)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 c4 c5 i) : ℕ) =
        (((st N c0 c1 c2 c3 c4 c5 j) : ℕ) + ((st N c0 c1 c2 c3 c4 c5 k) : ℕ)) % 7)
    (hp : 0 < c4) :
    (2 ≤ c4 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c3) ∨ 2 ≤ c2 ∨ (0 < c5 ∧ 0 < N - (c0 + c1 + c2 + c3 + c4 + c5)) := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N c0 c1 c2 c3 c4 c5 h (c0 + c1 + c2 + c3) (by omega)
  have e1 := sv4 c0 c1 c2 c3 c4 c5 (c0 + c1 + c2 + c3) (by omega) (by omega)
  rcases sv_spec c0 c1 c2 c3 c4 c5 x with sx | sx | sx | sx | sx | sx | sx <;>
  rcases sv_spec c0 c1 c2 c3 c4 c5 y with sy | sy | sy | sy | sy | sy | sy <;>
  omega

set_option maxHeartbeats 1000000 in
lemma pm5 (N c0 c1 c2 c3 c4 c5 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 ≤ N)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 c4 c5 i) : ℕ) =
        (((st N c0 c1 c2 c3 c4 c5 j) : ℕ) + ((st N c0 c1 c2 c3 c4 c5 k) : ℕ)) % 7)
    (hp : 0 < c5) :
    (2 ≤ c5 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c4) ∨ (0 < c2 ∧ 0 < c3) ∨ 2 ≤ N - (c0 + c1 + c2 + c3 + c4 + c5) := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N c0 c1 c2 c3 c4 c5 h (c0 + c1 + c2 + c3 + c4) (by omega)
  have e1 := sv5 c0 c1 c2 c3 c4 c5 (c0 + c1 + c2 + c3 + c4) (by omega) (by omega)
  rcases sv_spec c0 c1 c2 c3 c4 c5 x with sx | sx | sx | sx | sx | sx | sx <;>
  rcases sv_spec c0 c1 c2 c3 c4 c5 y with sy | sy | sy | sy | sy | sy | sy <;>
  omega

set_option maxHeartbeats 1000000 in
lemma pm6 (N c0 c1 c2 c3 c4 c5 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 ≤ N)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 c4 c5 i) : ℕ) =
        (((st N c0 c1 c2 c3 c4 c5 j) : ℕ) + ((st N c0 c1 c2 c3 c4 c5 k) : ℕ)) % 7)
    (hp : 0 < N - (c0 + c1 + c2 + c3 + c4 + c5)) :
    (2 ≤ N - (c0 + c1 + c2 + c3 + c4 + c5) ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c5) ∨ (0 < c2 ∧ 0 < c4) ∨ 2 ≤ c3 := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N c0 c1 c2 c3 c4 c5 h (c0 + c1 + c2 + c3 + c4 + c5) (by omega)
  have e1 := sv6 c0 c1 c2 c3 c4 c5 (c0 + c1 + c2 + c3 + c4 + c5) (by omega)
  rcases sv_spec c0 c1 c2 c3 c4 c5 x with sx | sx | sx | sx | sx | sx | sx <;>
  rcases sv_spec c0 c1 c2 c3 c4 c5 y with sy | sy | sy | sy | sy | sy | sy <;>
  omega

lemma P_imp_mc (N c0 c1 c2 c3 c4 c5 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 ≤ N)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 c4 c5 i) : ℕ) =
        (((st N c0 c1 c2 c3 c4 c5 j) : ℕ) + ((st N c0 c1 c2 c3 c4 c5 k) : ℕ)) % 7) :
    mc c0 c1 c2 c3 c4 c5 (N - (c0 + c1 + c2 + c3 + c4 + c5)) := by
  unfold mc k0 k1 k2 k3 k4 k5 k6
  exact ⟨fun hp => pm0 N c0 c1 c2 c3 c4 c5 hle h hp,
    fun hp => pm1 N c0 c1 c2 c3 c4 c5 hle h hp,
    fun hp => pm2 N c0 c1 c2 c3 c4 c5 hle h hp,
    fun hp => pm3 N c0 c1 c2 c3 c4 c5 hle h hp,
    fun hp => pm4 N c0 c1 c2 c3 c4 c5 hle h hp,
    fun hp => pm5 N c0 c1 c2 c3 c4 c5 hle h hp,
    fun hp => pm6 N c0 c1 c2 c3 c4 c5 hle h hp⟩

lemma wit (N c0 c1 c2 c3 c4 c5 : ℕ) (i : Fin N) (p q : ℕ) (hp : p < N) (hq : q < N)
    (hpi : p ≠ i.val) (hqi : q ≠ i.val) (hpq : p ≠ q)
    (hv : sv c0 c1 c2 c3 c4 c5 i.val = (sv c0 c1 c2 c3 c4 c5 p + sv c0 c1 c2 c3 c4 c5 q) % 7) :
    Wit N c0 c1 c2 c3 c4 c5 i :=
  ⟨⟨p, hp⟩, ⟨q, hq⟩, fun e => hpi (congrArg Fin.val e), fun e => hqi (congrArg Fin.val e),
    fun e => hpq (congrArg Fin.val e), hv⟩

lemma blk0 (N c0 c1 c2 c3 c4 c5 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 ≤ N) (i : Fin N)
    (b1 : i.val < c0)
    (hk : 3 ≤ c0 ∨ (0 < c1 ∧ 0 < N - (c0 + c1 + c2 + c3 + c4 + c5)) ∨ (0 < c2 ∧ 0 < c5) ∨ (0 < c3 ∧ 0 < c4)) :
    Wit N c0 c1 c2 c3 c4 c5 i := by
  have hi := i.is_lt
  have e1 := sv0 c0 c1 c2 c3 c4 c5 (i.val) (by omega)
  rcases hk with h | h | h | h
  · rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ 2 ≤ i.val) with h0 | h0 | h0
    · exact wit N c0 c1 c2 c3 c4 c5 i (1) (2) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 (1) (by omega)
          have e3 := sv0 c0 c1 c2 c3 c4 c5 (2) (by omega)
          omega)
    · exact wit N c0 c1 c2 c3 c4 c5 i (0) (2) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 (0) (by omega)
          have e3 := sv0 c0 c1 c2 c3 c4 c5 (2) (by omega)
          omega)
    · exact wit N c0 c1 c2 c3 c4 c5 i (0) (1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 (0) (by omega)
          have e3 := sv0 c0 c1 c2 c3 c4 c5 (1) (by omega)
          omega)
  · exact wit N c0 c1 c2 c3 c4 c5 i (c0) (c0 + c1 + c2 + c3 + c4 + c5) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv1 c0 c1 c2 c3 c4 c5 (c0) (by omega) (by omega)
        have e3 := sv6 c0 c1 c2 c3 c4 c5 (c0 + c1 + c2 + c3 + c4 + c5) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 i (c0 + c1) (c0 + c1 + c2 + c3 + c4) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv2 c0 c1 c2 c3 c4 c5 (c0 + c1) (by omega) (by omega)
        have e3 := sv5 c0 c1 c2 c3 c4 c5 (c0 + c1 + c2 + c3 + c4) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 i (c0 + c1 + c2) (c0 + c1 + c2 + c3) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv3 c0 c1 c2 c3 c4 c5 (c0 + c1 + c2) (by omega) (by omega)
        have e3 := sv4 c0 c1 c2 c3 c4 c5 (c0 + c1 + c2 + c3) (by omega) (by omega)
        omega)

lemma blk1 (N c0 c1 c2 c3 c4 c5 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 ≤ N) (i : Fin N)
    (b0 : c0 ≤ i.val) (b1 : i.val < c0 + c1)
    (hk : (2 ≤ c1 ∧ 0 < c0) ∨ (0 < c2 ∧ 0 < N - (c0 + c1 + c2 + c3 + c4 + c5)) ∨ (0 < c3 ∧ 0 < c5) ∨ 2 ≤ c4) :
    Wit N c0 c1 c2 c3 c4 c5 i := by
  have hi := i.is_lt
  have e1 := sv1 c0 c1 c2 c3 c4 c5 (i.val) (by omega) (by omega)
  rcases hk with h | h | h | h
  · rcases (by omega : i.val = c0 ∨ c0 < i.val) with h0 | h0
    · exact wit N c0 c1 c2 c3 c4 c5 i (0) (c0 + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 (0) (by omega)
          have e3 := sv1 c0 c1 c2 c3 c4 c5 (c0 + 1) (by omega) (by omega)
          omega)
    · exact wit N c0 c1 c2 c3 c4 c5 i (0) (c0) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 (0) (by omega)
          have e3 := sv1 c0 c1 c2 c3 c4 c5 (c0) (by omega) (by omega)
          omega)
  · exact wit N c0 c1 c2 c3 c4 c5 i (c0 + c1) (c0 + c1 + c2 + c3 + c4 + c5) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv2 c0 c1 c2 c3 c4 c5 (c0 + c1) (by omega) (by omega)
        have e3 := sv6 c0 c1 c2 c3 c4 c5 (c0 + c1 + c2 + c3 + c4 + c5) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 i (c0 + c1 + c2) (c0 + c1 + c2 + c3 + c4) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv3 c0 c1 c2 c3 c4 c5 (c0 + c1 + c2) (by omega) (by omega)
        have e3 := sv5 c0 c1 c2 c3 c4 c5 (c0 + c1 + c2 + c3 + c4) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 i (c0 + c1 + c2 + c3) (c0 + c1 + c2 + c3 + 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv4 c0 c1 c2 c3 c4 c5 (c0 + c1 + c2 + c3) (by omega) (by omega)
        have e3 := sv4 c0 c1 c2 c3 c4 c5 (c0 + c1 + c2 + c3 + 1) (by omega) (by omega)
        omega)

lemma blk2 (N c0 c1 c2 c3 c4 c5 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 ≤ N) (i : Fin N)
    (b0 : c0 + c1 ≤ i.val) (b1 : i.val < c0 + c1 + c2)
    (hk : (2 ≤ c2 ∧ 0 < c0) ∨ 2 ≤ c1 ∨ (0 < c3 ∧ 0 < N - (c0 + c1 + c2 + c3 + c4 + c5)) ∨ (0 < c4 ∧ 0 < c5)) :
    Wit N c0 c1 c2 c3 c4 c5 i := by
  have hi := i.is_lt
  have e1 := sv2 c0 c1 c2 c3 c4 c5 (i.val) (by omega) (by omega)
  rcases hk with h | h | h | h
  · rcases (by omega : i.val = c0 + c1 ∨ c0 + c1 < i.val) with h0 | h0
    · exact wit N c0 c1 c2 c3 c4 c5 i (0) (c0 + c1 + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 (0) (by omega)
          have e3 := sv2 c0 c1 c2 c3 c4 c5 (c0 + c1 + 1) (by omega) (by omega)
          omega)
    · exact wit N c0 c1 c2 c3 c4 c5 i (0) (c0 + c1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 (0) (by omega)
          have e3 := sv2 c0 c1 c2 c3 c4 c5 (c0 + c1) (by omega) (by omega)
          omega)
  · exact wit N c0 c1 c2 c3 c4 c5 i (c0) (c0 + 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv1 c0 c1 c2 c3 c4 c5 (c0) (by omega) (by omega)
        have e3 := sv1 c0 c1 c2 c3 c4 c5 (c0 + 1) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 i (c0 + c1 + c2) (c0 + c1 + c2 + c3 + c4 + c5) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv3 c0 c1 c2 c3 c4 c5 (c0 + c1 + c2) (by omega) (by omega)
        have e3 := sv6 c0 c1 c2 c3 c4 c5 (c0 + c1 + c2 + c3 + c4 + c5) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 i (c0 + c1 + c2 + c3) (c0 + c1 + c2 + c3 + c4) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv4 c0 c1 c2 c3 c4 c5 (c0 + c1 + c2 + c3) (by omega) (by omega)
        have e3 := sv5 c0 c1 c2 c3 c4 c5 (c0 + c1 + c2 + c3 + c4) (by omega) (by omega)
        omega)

lemma blk3 (N c0 c1 c2 c3 c4 c5 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 ≤ N) (i : Fin N)
    (b0 : c0 + c1 + c2 ≤ i.val) (b1 : i.val < c0 + c1 + c2 + c3)
    (hk : (2 ≤ c3 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c2) ∨ (0 < c4 ∧ 0 < N - (c0 + c1 + c2 + c3 + c4 + c5)) ∨ 2 ≤ c5) :
    Wit N c0 c1 c2 c3 c4 c5 i := by
  have hi := i.is_lt
  have e1 := sv3 c0 c1 c2 c3 c4 c5 (i.val) (by omega) (by omega)
  rcases hk with h | h | h | h
  · rcases (by omega : i.val = c0 + c1 + c2 ∨ c0 + c1 + c2 < i.val) with h0 | h0
    · exact wit N c0 c1 c2 c3 c4 c5 i (0) (c0 + c1 + c2 + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 (0) (by omega)
          have e3 := sv3 c0 c1 c2 c3 c4 c5 (c0 + c1 + c2 + 1) (by omega) (by omega)
          omega)
    · exact wit N c0 c1 c2 c3 c4 c5 i (0) (c0 + c1 + c2) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 (0) (by omega)
          have e3 := sv3 c0 c1 c2 c3 c4 c5 (c0 + c1 + c2) (by omega) (by omega)
          omega)
  · exact wit N c0 c1 c2 c3 c4 c5 i (c0) (c0 + c1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv1 c0 c1 c2 c3 c4 c5 (c0) (by omega) (by omega)
        have e3 := sv2 c0 c1 c2 c3 c4 c5 (c0 + c1) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 i (c0 + c1 + c2 + c3) (c0 + c1 + c2 + c3 + c4 + c5) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv4 c0 c1 c2 c3 c4 c5 (c0 + c1 + c2 + c3) (by omega) (by omega)
        have e3 := sv6 c0 c1 c2 c3 c4 c5 (c0 + c1 + c2 + c3 + c4 + c5) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 i (c0 + c1 + c2 + c3 + c4) (c0 + c1 + c2 + c3 + c4 + 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv5 c0 c1 c2 c3 c4 c5 (c0 + c1 + c2 + c3 + c4) (by omega) (by omega)
        have e3 := sv5 c0 c1 c2 c3 c4 c5 (c0 + c1 + c2 + c3 + c4 + 1) (by omega) (by omega)
        omega)

lemma blk4 (N c0 c1 c2 c3 c4 c5 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 ≤ N) (i : Fin N)
    (b0 : c0 + c1 + c2 + c3 ≤ i.val) (b1 : i.val < c0 + c1 + c2 + c3 + c4)
    (hk : (2 ≤ c4 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c3) ∨ 2 ≤ c2 ∨ (0 < c5 ∧ 0 < N - (c0 + c1 + c2 + c3 + c4 + c5))) :
    Wit N c0 c1 c2 c3 c4 c5 i := by
  have hi := i.is_lt
  have e1 := sv4 c0 c1 c2 c3 c4 c5 (i.val) (by omega) (by omega)
  rcases hk with h | h | h | h
  · rcases (by omega : i.val = c0 + c1 + c2 + c3 ∨ c0 + c1 + c2 + c3 < i.val) with h0 | h0
    · exact wit N c0 c1 c2 c3 c4 c5 i (0) (c0 + c1 + c2 + c3 + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 (0) (by omega)
          have e3 := sv4 c0 c1 c2 c3 c4 c5 (c0 + c1 + c2 + c3 + 1) (by omega) (by omega)
          omega)
    · exact wit N c0 c1 c2 c3 c4 c5 i (0) (c0 + c1 + c2 + c3) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 (0) (by omega)
          have e3 := sv4 c0 c1 c2 c3 c4 c5 (c0 + c1 + c2 + c3) (by omega) (by omega)
          omega)
  · exact wit N c0 c1 c2 c3 c4 c5 i (c0) (c0 + c1 + c2) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv1 c0 c1 c2 c3 c4 c5 (c0) (by omega) (by omega)
        have e3 := sv3 c0 c1 c2 c3 c4 c5 (c0 + c1 + c2) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 i (c0 + c1) (c0 + c1 + 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv2 c0 c1 c2 c3 c4 c5 (c0 + c1) (by omega) (by omega)
        have e3 := sv2 c0 c1 c2 c3 c4 c5 (c0 + c1 + 1) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 i (c0 + c1 + c2 + c3 + c4) (c0 + c1 + c2 + c3 + c4 + c5) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv5 c0 c1 c2 c3 c4 c5 (c0 + c1 + c2 + c3 + c4) (by omega) (by omega)
        have e3 := sv6 c0 c1 c2 c3 c4 c5 (c0 + c1 + c2 + c3 + c4 + c5) (by omega)
        omega)

lemma blk5 (N c0 c1 c2 c3 c4 c5 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 ≤ N) (i : Fin N)
    (b0 : c0 + c1 + c2 + c3 + c4 ≤ i.val) (b1 : i.val < c0 + c1 + c2 + c3 + c4 + c5)
    (hk : (2 ≤ c5 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c4) ∨ (0 < c2 ∧ 0 < c3) ∨ 2 ≤ N - (c0 + c1 + c2 + c3 + c4 + c5)) :
    Wit N c0 c1 c2 c3 c4 c5 i := by
  have hi := i.is_lt
  have e1 := sv5 c0 c1 c2 c3 c4 c5 (i.val) (by omega) (by omega)
  rcases hk with h | h | h | h
  · rcases (by omega : i.val = c0 + c1 + c2 + c3 + c4 ∨ c0 + c1 + c2 + c3 + c4 < i.val) with h0 | h0
    · exact wit N c0 c1 c2 c3 c4 c5 i (0) (c0 + c1 + c2 + c3 + c4 + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 (0) (by omega)
          have e3 := sv5 c0 c1 c2 c3 c4 c5 (c0 + c1 + c2 + c3 + c4 + 1) (by omega) (by omega)
          omega)
    · exact wit N c0 c1 c2 c3 c4 c5 i (0) (c0 + c1 + c2 + c3 + c4) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 (0) (by omega)
          have e3 := sv5 c0 c1 c2 c3 c4 c5 (c0 + c1 + c2 + c3 + c4) (by omega) (by omega)
          omega)
  · exact wit N c0 c1 c2 c3 c4 c5 i (c0) (c0 + c1 + c2 + c3) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv1 c0 c1 c2 c3 c4 c5 (c0) (by omega) (by omega)
        have e3 := sv4 c0 c1 c2 c3 c4 c5 (c0 + c1 + c2 + c3) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 i (c0 + c1) (c0 + c1 + c2) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv2 c0 c1 c2 c3 c4 c5 (c0 + c1) (by omega) (by omega)
        have e3 := sv3 c0 c1 c2 c3 c4 c5 (c0 + c1 + c2) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 i (c0 + c1 + c2 + c3 + c4 + c5) (c0 + c1 + c2 + c3 + c4 + c5 + 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv6 c0 c1 c2 c3 c4 c5 (c0 + c1 + c2 + c3 + c4 + c5) (by omega)
        have e3 := sv6 c0 c1 c2 c3 c4 c5 (c0 + c1 + c2 + c3 + c4 + c5 + 1) (by omega)
        omega)

lemma blk6 (N c0 c1 c2 c3 c4 c5 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 ≤ N) (i : Fin N)
    (b0 : c0 + c1 + c2 + c3 + c4 + c5 ≤ i.val)
    (hk : (2 ≤ N - (c0 + c1 + c2 + c3 + c4 + c5) ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c5) ∨ (0 < c2 ∧ 0 < c4) ∨ 2 ≤ c3) :
    Wit N c0 c1 c2 c3 c4 c5 i := by
  have hi := i.is_lt
  have e1 := sv6 c0 c1 c2 c3 c4 c5 (i.val) (by omega)
  rcases hk with h | h | h | h
  · rcases (by omega : i.val = c0 + c1 + c2 + c3 + c4 + c5 ∨ c0 + c1 + c2 + c3 + c4 + c5 < i.val) with h0 | h0
    · exact wit N c0 c1 c2 c3 c4 c5 i (0) (c0 + c1 + c2 + c3 + c4 + c5 + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 (0) (by omega)
          have e3 := sv6 c0 c1 c2 c3 c4 c5 (c0 + c1 + c2 + c3 + c4 + c5 + 1) (by omega)
          omega)
    · exact wit N c0 c1 c2 c3 c4 c5 i (0) (c0 + c1 + c2 + c3 + c4 + c5) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 (0) (by omega)
          have e3 := sv6 c0 c1 c2 c3 c4 c5 (c0 + c1 + c2 + c3 + c4 + c5) (by omega)
          omega)
  · exact wit N c0 c1 c2 c3 c4 c5 i (c0) (c0 + c1 + c2 + c3 + c4) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv1 c0 c1 c2 c3 c4 c5 (c0) (by omega) (by omega)
        have e3 := sv5 c0 c1 c2 c3 c4 c5 (c0 + c1 + c2 + c3 + c4) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 i (c0 + c1) (c0 + c1 + c2 + c3) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv2 c0 c1 c2 c3 c4 c5 (c0 + c1) (by omega) (by omega)
        have e3 := sv4 c0 c1 c2 c3 c4 c5 (c0 + c1 + c2 + c3) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 i (c0 + c1 + c2) (c0 + c1 + c2 + 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv3 c0 c1 c2 c3 c4 c5 (c0 + c1 + c2) (by omega) (by omega)
        have e3 := sv3 c0 c1 c2 c3 c4 c5 (c0 + c1 + c2 + 1) (by omega) (by omega)
        omega)

lemma mc_imp_P (N c0 c1 c2 c3 c4 c5 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 ≤ N)
    (hc : mc c0 c1 c2 c3 c4 c5 (N - (c0 + c1 + c2 + c3 + c4 + c5))) : ∀ i : Fin N, Wit N c0 c1 c2 c3 c4 c5 i := by
  intro i
  have hi := i.is_lt
  unfold mc k0 k1 k2 k3 k4 k5 k6 at hc
  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hc
  by_cases h1 : i.val < c0
  · exact blk0 N c0 c1 c2 c3 c4 c5 hle i h1 (q0 (by omega))
  · by_cases h2 : i.val < c0 + c1
    · exact blk1 N c0 c1 c2 c3 c4 c5 hle i (by omega) h2 (q1 (by omega))
    · by_cases h3 : i.val < c0 + c1 + c2
      · exact blk2 N c0 c1 c2 c3 c4 c5 hle i (by omega) h3 (q2 (by omega))
      · by_cases h4 : i.val < c0 + c1 + c2 + c3
        · exact blk3 N c0 c1 c2 c3 c4 c5 hle i (by omega) h4 (q3 (by omega))
        · by_cases h5 : i.val < c0 + c1 + c2 + c3 + c4
          · exact blk4 N c0 c1 c2 c3 c4 c5 hle i (by omega) h5 (q4 (by omega))
          · by_cases h6 : i.val < c0 + c1 + c2 + c3 + c4 + c5
            · exact blk5 N c0 c1 c2 c3 c4 c5 hle i (by omega) h6 (q5 (by omega))
            · exact blk6 N c0 c1 c2 c3 c4 c5 hle i (by omega) (q6 (by omega))

section counting

variable (R : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
  [∀ x0 x1 x2 x3 x4 x5 x6, Decidable (R x0 x1 x2 x3 x4 x5 x6)]

/-- The count vectors of sum N satisfying R (the last count is N minus the others). -/
def V (N : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range (N + 1) ×ˢ
    Finset.range (N + 1) ×ˢ
    Finset.range (N + 1) ×ˢ
    Finset.range (N + 1) ×ˢ
    Finset.range (N + 1) ×ˢ
    Finset.range (N + 1)).filter
    (fun c => c.1 + c.2.1 + c.2.2.1 + c.2.2.2.1 + c.2.2.2.2.1 + c.2.2.2.2.2 ≤ N ∧
      R c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 (N - (c.1 + c.2.1 + c.2.2.1 + c.2.2.2.1 + c.2.2.2.2.1 + c.2.2.2.2.2)))

lemma mem_V (N c0 c1 c2 c3 c4 c5 : ℕ) :
    (c0, c1, c2, c3, c4, c5) ∈ V R N ↔
      c0 + c1 + c2 + c3 + c4 + c5 ≤ N ∧ R c0 c1 c2 c3 c4 c5 (N - (c0 + c1 + c2 + c3 + c4 + c5)) := by
  simp only [V, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, h1, h2⟩

lemma V_split (Q : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    [∀ x0 x1 x2 x3 x4 x5 x6, Decidable (Q x0 x1 x2 x3 x4 x5 x6)] (N : ℕ) :
    (V R N).card = (V (fun x0 x1 x2 x3 x4 x5 x6 => R x0 x1 x2 x3 x4 x5 x6 ∧ Q x0 x1 x2 x3 x4 x5 x6) N).card +
      (V (fun x0 x1 x2 x3 x4 x5 x6 => R x0 x1 x2 x3 x4 x5 x6 ∧ ¬ Q x0 x1 x2 x3 x4 x5 x6) N).card := by
  have h := Finset.card_filter_add_card_filter_not (s := V R N)
    (fun c : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      Q c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 (N - (c.1 + c.2.1 + c.2.2.1 + c.2.2.2.1 + c.2.2.2.2.1 + c.2.2.2.2.2)))
  have e1 : (V R N).filter (fun c : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      Q c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 (N - (c.1 + c.2.1 + c.2.2.1 + c.2.2.2.1 + c.2.2.2.2.1 + c.2.2.2.2.2))) =
      V (fun x0 x1 x2 x3 x4 x5 x6 => R x0 x1 x2 x3 x4 x5 x6 ∧ Q x0 x1 x2 x3 x4 x5 x6) N := by
    ext ⟨c0, c1, c2, c3, c4, c5⟩
    simp only [Finset.mem_filter, mem_V]
    tauto
  have e2 : (V R N).filter (fun c : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      ¬ Q c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 (N - (c.1 + c.2.1 + c.2.2.1 + c.2.2.2.1 + c.2.2.2.2.1 + c.2.2.2.2.2))) =
      V (fun x0 x1 x2 x3 x4 x5 x6 => R x0 x1 x2 x3 x4 x5 x6 ∧ ¬ Q x0 x1 x2 x3 x4 x5 x6) N := by
    ext ⟨c0, c1, c2, c3, c4, c5⟩
    simp only [Finset.mem_filter, mem_V]
    tauto
  rw [e1, e2] at h
  omega

lemma shift0 (K : ℕ)
    (hR : ∀ c0 c1 c2 c3 c4 c5 c6, K ≤ c0 → (R (c0 + 1) c1 c2 c3 c4 c5 c6 ↔ R c0 c1 c2 c3 c4 c5 c6)) (N : ℕ) :
    (V R (N + 1)).card + (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ c0 < K) N).card =
      (V R N).card + (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ c0 ≤ K) (N + 1)).card := by
  have A : (V R (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ c0 ≤ K) (N + 1)).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ ¬ c0 ≤ K) (N + 1)).card :=
    V_split R (fun c0 _ _ _ _ _ _ => c0 ≤ K) (N + 1)
  have B : (V R N).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ c0 < K) N).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ ¬ c0 < K) N).card :=
    V_split R (fun c0 _ _ _ _ _ _ => c0 < K) N
  have C : (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ ¬ c0 ≤ K) (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ ¬ c0 < K) N).card := by
    apply Finset.card_nbij' (fun c => (c.1 - 1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2))
      (fun c => (c.1 + 1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2))
    · rintro ⟨c0, c1, c2, c3, c4, c5⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have h1 : 1 ≤ c0 := by omega
      have e : N + 1 - (c0 + c1 + c2 + c3 + c4 + c5) = N - ((c0 - 1) + c1 + c2 + c3 + c4 + c5) := by omega
      rw [e] at hr
      have hr2 : R (c0 - 1 + 1) c1 c2 c3 c4 c5 (N - ((c0 - 1) + c1 + c2 + c3 + c4 + c5)) := by
        rw [Nat.sub_add_cancel h1]
        exact hr
      exact (mem_V _ N (c0 - 1) c1 c2 c3 c4 c5).2
        ⟨by omega, (hR (c0 - 1) c1 c2 c3 c4 c5 _ (by omega)).1 hr2, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4, c5⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have e : N - (c0 + c1 + c2 + c3 + c4 + c5) = N + 1 - ((c0 + 1) + c1 + c2 + c3 + c4 + c5) := by omega
      rw [e] at hr
      exact (mem_V _ (N + 1) (c0 + 1) c1 c2 c3 c4 c5).2
        ⟨by omega, (hR c0 c1 c2 c3 c4 c5 _ (by omega)).2 hr, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4, c5⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      show (c0 - 1 + 1, c1, c2, c3, c4, c5) = (c0, c1, c2, c3, c4, c5)
      rw [Nat.sub_add_cancel (show 1 ≤ c0 by omega)]
    · rintro ⟨c0, c1, c2, c3, c4, c5⟩ h
      show (c0 + 1 - 1, c1, c2, c3, c4, c5) = (c0, c1, c2, c3, c4, c5)
      rw [Nat.add_sub_cancel]
  omega

lemma shift1 (K : ℕ)
    (hR : ∀ c0 c1 c2 c3 c4 c5 c6, K ≤ c1 → (R c0 (c1 + 1) c2 c3 c4 c5 c6 ↔ R c0 c1 c2 c3 c4 c5 c6)) (N : ℕ) :
    (V R (N + 1)).card + (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ c1 < K) N).card =
      (V R N).card + (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ c1 ≤ K) (N + 1)).card := by
  have A : (V R (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ c1 ≤ K) (N + 1)).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ ¬ c1 ≤ K) (N + 1)).card :=
    V_split R (fun _ c1 _ _ _ _ _ => c1 ≤ K) (N + 1)
  have B : (V R N).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ c1 < K) N).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ ¬ c1 < K) N).card :=
    V_split R (fun _ c1 _ _ _ _ _ => c1 < K) N
  have C : (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ ¬ c1 ≤ K) (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ ¬ c1 < K) N).card := by
    apply Finset.card_nbij' (fun c => (c.1, c.2.1 - 1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2))
      (fun c => (c.1, c.2.1 + 1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2))
    · rintro ⟨c0, c1, c2, c3, c4, c5⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have h1 : 1 ≤ c1 := by omega
      have e : N + 1 - (c0 + c1 + c2 + c3 + c4 + c5) = N - (c0 + (c1 - 1) + c2 + c3 + c4 + c5) := by omega
      rw [e] at hr
      have hr2 : R c0 (c1 - 1 + 1) c2 c3 c4 c5 (N - (c0 + (c1 - 1) + c2 + c3 + c4 + c5)) := by
        rw [Nat.sub_add_cancel h1]
        exact hr
      exact (mem_V _ N c0 (c1 - 1) c2 c3 c4 c5).2
        ⟨by omega, (hR c0 (c1 - 1) c2 c3 c4 c5 _ (by omega)).1 hr2, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4, c5⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have e : N - (c0 + c1 + c2 + c3 + c4 + c5) = N + 1 - (c0 + (c1 + 1) + c2 + c3 + c4 + c5) := by omega
      rw [e] at hr
      exact (mem_V _ (N + 1) c0 (c1 + 1) c2 c3 c4 c5).2
        ⟨by omega, (hR c0 c1 c2 c3 c4 c5 _ (by omega)).2 hr, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4, c5⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      show (c0, c1 - 1 + 1, c2, c3, c4, c5) = (c0, c1, c2, c3, c4, c5)
      rw [Nat.sub_add_cancel (show 1 ≤ c1 by omega)]
    · rintro ⟨c0, c1, c2, c3, c4, c5⟩ h
      show (c0, c1 + 1 - 1, c2, c3, c4, c5) = (c0, c1, c2, c3, c4, c5)
      rw [Nat.add_sub_cancel]
  omega

lemma shift2 (K : ℕ)
    (hR : ∀ c0 c1 c2 c3 c4 c5 c6, K ≤ c2 → (R c0 c1 (c2 + 1) c3 c4 c5 c6 ↔ R c0 c1 c2 c3 c4 c5 c6)) (N : ℕ) :
    (V R (N + 1)).card + (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ c2 < K) N).card =
      (V R N).card + (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ c2 ≤ K) (N + 1)).card := by
  have A : (V R (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ c2 ≤ K) (N + 1)).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ ¬ c2 ≤ K) (N + 1)).card :=
    V_split R (fun _ _ c2 _ _ _ _ => c2 ≤ K) (N + 1)
  have B : (V R N).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ c2 < K) N).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ ¬ c2 < K) N).card :=
    V_split R (fun _ _ c2 _ _ _ _ => c2 < K) N
  have C : (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ ¬ c2 ≤ K) (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ ¬ c2 < K) N).card := by
    apply Finset.card_nbij' (fun c => (c.1, c.2.1, c.2.2.1 - 1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2))
      (fun c => (c.1, c.2.1, c.2.2.1 + 1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2))
    · rintro ⟨c0, c1, c2, c3, c4, c5⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have h1 : 1 ≤ c2 := by omega
      have e : N + 1 - (c0 + c1 + c2 + c3 + c4 + c5) = N - (c0 + c1 + (c2 - 1) + c3 + c4 + c5) := by omega
      rw [e] at hr
      have hr2 : R c0 c1 (c2 - 1 + 1) c3 c4 c5 (N - (c0 + c1 + (c2 - 1) + c3 + c4 + c5)) := by
        rw [Nat.sub_add_cancel h1]
        exact hr
      exact (mem_V _ N c0 c1 (c2 - 1) c3 c4 c5).2
        ⟨by omega, (hR c0 c1 (c2 - 1) c3 c4 c5 _ (by omega)).1 hr2, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4, c5⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have e : N - (c0 + c1 + c2 + c3 + c4 + c5) = N + 1 - (c0 + c1 + (c2 + 1) + c3 + c4 + c5) := by omega
      rw [e] at hr
      exact (mem_V _ (N + 1) c0 c1 (c2 + 1) c3 c4 c5).2
        ⟨by omega, (hR c0 c1 c2 c3 c4 c5 _ (by omega)).2 hr, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4, c5⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      show (c0, c1, c2 - 1 + 1, c3, c4, c5) = (c0, c1, c2, c3, c4, c5)
      rw [Nat.sub_add_cancel (show 1 ≤ c2 by omega)]
    · rintro ⟨c0, c1, c2, c3, c4, c5⟩ h
      show (c0, c1, c2 + 1 - 1, c3, c4, c5) = (c0, c1, c2, c3, c4, c5)
      rw [Nat.add_sub_cancel]
  omega

lemma shift3 (K : ℕ)
    (hR : ∀ c0 c1 c2 c3 c4 c5 c6, K ≤ c3 → (R c0 c1 c2 (c3 + 1) c4 c5 c6 ↔ R c0 c1 c2 c3 c4 c5 c6)) (N : ℕ) :
    (V R (N + 1)).card + (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ c3 < K) N).card =
      (V R N).card + (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ c3 ≤ K) (N + 1)).card := by
  have A : (V R (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ c3 ≤ K) (N + 1)).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ ¬ c3 ≤ K) (N + 1)).card :=
    V_split R (fun _ _ _ c3 _ _ _ => c3 ≤ K) (N + 1)
  have B : (V R N).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ c3 < K) N).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ ¬ c3 < K) N).card :=
    V_split R (fun _ _ _ c3 _ _ _ => c3 < K) N
  have C : (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ ¬ c3 ≤ K) (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ ¬ c3 < K) N).card := by
    apply Finset.card_nbij' (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.1 - 1, c.2.2.2.2.1, c.2.2.2.2.2))
      (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.1 + 1, c.2.2.2.2.1, c.2.2.2.2.2))
    · rintro ⟨c0, c1, c2, c3, c4, c5⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have h1 : 1 ≤ c3 := by omega
      have e : N + 1 - (c0 + c1 + c2 + c3 + c4 + c5) = N - (c0 + c1 + c2 + (c3 - 1) + c4 + c5) := by omega
      rw [e] at hr
      have hr2 : R c0 c1 c2 (c3 - 1 + 1) c4 c5 (N - (c0 + c1 + c2 + (c3 - 1) + c4 + c5)) := by
        rw [Nat.sub_add_cancel h1]
        exact hr
      exact (mem_V _ N c0 c1 c2 (c3 - 1) c4 c5).2
        ⟨by omega, (hR c0 c1 c2 (c3 - 1) c4 c5 _ (by omega)).1 hr2, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4, c5⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have e : N - (c0 + c1 + c2 + c3 + c4 + c5) = N + 1 - (c0 + c1 + c2 + (c3 + 1) + c4 + c5) := by omega
      rw [e] at hr
      exact (mem_V _ (N + 1) c0 c1 c2 (c3 + 1) c4 c5).2
        ⟨by omega, (hR c0 c1 c2 c3 c4 c5 _ (by omega)).2 hr, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4, c5⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      show (c0, c1, c2, c3 - 1 + 1, c4, c5) = (c0, c1, c2, c3, c4, c5)
      rw [Nat.sub_add_cancel (show 1 ≤ c3 by omega)]
    · rintro ⟨c0, c1, c2, c3, c4, c5⟩ h
      show (c0, c1, c2, c3 + 1 - 1, c4, c5) = (c0, c1, c2, c3, c4, c5)
      rw [Nat.add_sub_cancel]
  omega

lemma shift4 (K : ℕ)
    (hR : ∀ c0 c1 c2 c3 c4 c5 c6, K ≤ c4 → (R c0 c1 c2 c3 (c4 + 1) c5 c6 ↔ R c0 c1 c2 c3 c4 c5 c6)) (N : ℕ) :
    (V R (N + 1)).card + (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ c4 < K) N).card =
      (V R N).card + (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ c4 ≤ K) (N + 1)).card := by
  have A : (V R (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ c4 ≤ K) (N + 1)).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ ¬ c4 ≤ K) (N + 1)).card :=
    V_split R (fun _ _ _ _ c4 _ _ => c4 ≤ K) (N + 1)
  have B : (V R N).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ c4 < K) N).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ ¬ c4 < K) N).card :=
    V_split R (fun _ _ _ _ c4 _ _ => c4 < K) N
  have C : (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ ¬ c4 ≤ K) (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ ¬ c4 < K) N).card := by
    apply Finset.card_nbij' (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1 - 1, c.2.2.2.2.2))
      (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1 + 1, c.2.2.2.2.2))
    · rintro ⟨c0, c1, c2, c3, c4, c5⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have h1 : 1 ≤ c4 := by omega
      have e : N + 1 - (c0 + c1 + c2 + c3 + c4 + c5) = N - (c0 + c1 + c2 + c3 + (c4 - 1) + c5) := by omega
      rw [e] at hr
      have hr2 : R c0 c1 c2 c3 (c4 - 1 + 1) c5 (N - (c0 + c1 + c2 + c3 + (c4 - 1) + c5)) := by
        rw [Nat.sub_add_cancel h1]
        exact hr
      exact (mem_V _ N c0 c1 c2 c3 (c4 - 1) c5).2
        ⟨by omega, (hR c0 c1 c2 c3 (c4 - 1) c5 _ (by omega)).1 hr2, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4, c5⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have e : N - (c0 + c1 + c2 + c3 + c4 + c5) = N + 1 - (c0 + c1 + c2 + c3 + (c4 + 1) + c5) := by omega
      rw [e] at hr
      exact (mem_V _ (N + 1) c0 c1 c2 c3 (c4 + 1) c5).2
        ⟨by omega, (hR c0 c1 c2 c3 c4 c5 _ (by omega)).2 hr, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4, c5⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      show (c0, c1, c2, c3, c4 - 1 + 1, c5) = (c0, c1, c2, c3, c4, c5)
      rw [Nat.sub_add_cancel (show 1 ≤ c4 by omega)]
    · rintro ⟨c0, c1, c2, c3, c4, c5⟩ h
      show (c0, c1, c2, c3, c4 + 1 - 1, c5) = (c0, c1, c2, c3, c4, c5)
      rw [Nat.add_sub_cancel]
  omega

lemma shift5 (K : ℕ)
    (hR : ∀ c0 c1 c2 c3 c4 c5 c6, K ≤ c5 → (R c0 c1 c2 c3 c4 (c5 + 1) c6 ↔ R c0 c1 c2 c3 c4 c5 c6)) (N : ℕ) :
    (V R (N + 1)).card + (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ c5 < K) N).card =
      (V R N).card + (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ c5 ≤ K) (N + 1)).card := by
  have A : (V R (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ c5 ≤ K) (N + 1)).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ ¬ c5 ≤ K) (N + 1)).card :=
    V_split R (fun _ _ _ _ _ c5 _ => c5 ≤ K) (N + 1)
  have B : (V R N).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ c5 < K) N).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ ¬ c5 < K) N).card :=
    V_split R (fun _ _ _ _ _ c5 _ => c5 < K) N
  have C : (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ ¬ c5 ≤ K) (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ ¬ c5 < K) N).card := by
    apply Finset.card_nbij' (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2 - 1))
      (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2 + 1))
    · rintro ⟨c0, c1, c2, c3, c4, c5⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have h1 : 1 ≤ c5 := by omega
      have e : N + 1 - (c0 + c1 + c2 + c3 + c4 + c5) = N - (c0 + c1 + c2 + c3 + c4 + (c5 - 1)) := by omega
      rw [e] at hr
      have hr2 : R c0 c1 c2 c3 c4 (c5 - 1 + 1) (N - (c0 + c1 + c2 + c3 + c4 + (c5 - 1))) := by
        rw [Nat.sub_add_cancel h1]
        exact hr
      exact (mem_V _ N c0 c1 c2 c3 c4 (c5 - 1)).2
        ⟨by omega, (hR c0 c1 c2 c3 c4 (c5 - 1) _ (by omega)).1 hr2, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4, c5⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have e : N - (c0 + c1 + c2 + c3 + c4 + c5) = N + 1 - (c0 + c1 + c2 + c3 + c4 + (c5 + 1)) := by omega
      rw [e] at hr
      exact (mem_V _ (N + 1) c0 c1 c2 c3 c4 (c5 + 1)).2
        ⟨by omega, (hR c0 c1 c2 c3 c4 c5 _ (by omega)).2 hr, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4, c5⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      show (c0, c1, c2, c3, c4, c5 - 1 + 1) = (c0, c1, c2, c3, c4, c5)
      rw [Nat.sub_add_cancel (show 1 ≤ c5 by omega)]
    · rintro ⟨c0, c1, c2, c3, c4, c5⟩ h
      show (c0, c1, c2, c3, c4, c5 + 1 - 1) = (c0, c1, c2, c3, c4, c5)
      rw [Nat.add_sub_cancel]
  omega

lemma shift6 (K : ℕ)
    (hR : ∀ c0 c1 c2 c3 c4 c5 c6, K ≤ c6 → (R c0 c1 c2 c3 c4 c5 (c6 + 1) ↔ R c0 c1 c2 c3 c4 c5 c6)) (N : ℕ) :
    (V R (N + 1)).card + (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ c6 < K) N).card =
      (V R N).card + (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ c6 ≤ K) (N + 1)).card := by
  have A : (V R (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ c6 ≤ K) (N + 1)).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ ¬ c6 ≤ K) (N + 1)).card :=
    V_split R (fun _ _ _ _ _ _ c6 => c6 ≤ K) (N + 1)
  have B : (V R N).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ c6 < K) N).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ ¬ c6 < K) N).card :=
    V_split R (fun _ _ _ _ _ _ c6 => c6 < K) N
  have C : V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ ¬ c6 ≤ K) (N + 1) =
      V (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ ¬ c6 < K) N := by
    ext ⟨c0, c1, c2, c3, c4, c5⟩
    rw [mem_V, mem_V]
    constructor
    · rintro ⟨hle, hr, hk⟩
      have e : N + 1 - (c0 + c1 + c2 + c3 + c4 + c5) = N - (c0 + c1 + c2 + c3 + c4 + c5) + 1 := by omega
      rw [e] at hr
      exact ⟨by omega, (hR c0 c1 c2 c3 c4 c5 _ (by omega)).1 hr, by omega⟩
    · rintro ⟨hle, hr, hk⟩
      have e : N + 1 - (c0 + c1 + c2 + c3 + c4 + c5) = N - (c0 + c1 + c2 + c3 + c4 + c5) + 1 := by omega
      rw [e]
      exact ⟨by omega, (hR c0 c1 c2 c3 c4 c5 _ (by omega)).2 hr, by omega⟩
  rw [C] at A
  omega

/-- No vector of large sum when every coordinate is bounded. -/
lemma bdd (b0 b1 b2 b3 b4 b5 b6 : ℕ)
    (hb : ∀ c0 c1 c2 c3 c4 c5 c6, R c0 c1 c2 c3 c4 c5 c6 →
      c0 ≤ b0 ∧ c1 ≤ b1 ∧ c2 ≤ b2 ∧ c3 ≤ b3 ∧ c4 ≤ b4 ∧ c5 ≤ b5 ∧ c6 ≤ b6)
    (N : ℕ) (hN : b0 + b1 + b2 + b3 + b4 + b5 + b6 < N) : (V R N).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro ⟨c0, c1, c2, c3, c4, c5⟩ h
  rw [mem_V] at h
  have := hb _ _ _ _ _ _ _ h.2
  omega

lemma lev6 (b0 b1 b2 b3 b4 b5 : ℕ)
    (hb : ∀ c0 c1 c2 c3 c4 c5 c6, R c0 c1 c2 c3 c4 c5 c6 → c0 ≤ b0 ∧ c1 ≤ b1 ∧ c2 ≤ b2 ∧ c3 ≤ b3 ∧ c4 ≤ b4 ∧ c5 ≤ b5)
    (h6 : ∀ c0 c1 c2 c3 c4 c5 c6, 2 ≤ c6 → (R c0 c1 c2 c3 c4 c5 (c6 + 1) ↔ R c0 c1 c2 c3 c4 c5 c6))
    (N : ℕ) (hN : b0 + b1 + b2 + b3 + b4 + b5 + 2 ≤ N) :
    (V R (N + 1)).card =
      (V R N).card := by
  have s0 := shift6 R 2 h6 N
  have z1 := bdd (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ c6 ≤ 2) b0 b1 b2 b3 b4 b5 2
    (fun c0 c1 c2 c3 c4 c5 c6 h => by
      have := hb _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (N + 1) (by omega)
  have z2 := bdd (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ c6 < 2) b0 b1 b2 b3 b4 b5 1
    (fun c0 c1 c2 c3 c4 c5 c6 h => by
      have := hb _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    N (by omega)
  omega

lemma lev5 (b0 b1 b2 b3 b4 : ℕ)
    (hb : ∀ c0 c1 c2 c3 c4 c5 c6, R c0 c1 c2 c3 c4 c5 c6 → c0 ≤ b0 ∧ c1 ≤ b1 ∧ c2 ≤ b2 ∧ c3 ≤ b3 ∧ c4 ≤ b4)
    (h5 : ∀ c0 c1 c2 c3 c4 c5 c6, 2 ≤ c5 → (R c0 c1 c2 c3 c4 (c5 + 1) c6 ↔ R c0 c1 c2 c3 c4 c5 c6))
    (h6 : ∀ c0 c1 c2 c3 c4 c5 c6, 2 ≤ c6 → (R c0 c1 c2 c3 c4 c5 (c6 + 1) ↔ R c0 c1 c2 c3 c4 c5 c6))
    (N : ℕ) (hN : b0 + b1 + b2 + b3 + b4 + 3 ≤ N) :
    (V R (N + 2)).card + (V R N).card =
      2 * (V R (N + 1)).card := by
  have s0 := shift5 R 2 h5 N
  have s1 := shift5 R 2 h5 (N + 1)
  have z1 := lev6 (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ c5 ≤ 2) b0 b1 b2 b3 b4 2
    (fun c0 c1 c2 c3 c4 c5 c6 h => by
      have := hb _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 c6 h => and_congr_left' (h6 c0 c1 c2 c3 c4 c5 c6 h))
    (N + 1) (by omega)
  have z2 := lev6 (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ c5 < 2) b0 b1 b2 b3 b4 1
    (fun c0 c1 c2 c3 c4 c5 c6 h => by
      have := hb _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 c6 h => and_congr_left' (h6 c0 c1 c2 c3 c4 c5 c6 h))
    N (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at s1 z1
  omega

lemma lev4 (b0 b1 b2 b3 : ℕ)
    (hb : ∀ c0 c1 c2 c3 c4 c5 c6, R c0 c1 c2 c3 c4 c5 c6 → c0 ≤ b0 ∧ c1 ≤ b1 ∧ c2 ≤ b2 ∧ c3 ≤ b3)
    (h4 : ∀ c0 c1 c2 c3 c4 c5 c6, 2 ≤ c4 → (R c0 c1 c2 c3 (c4 + 1) c5 c6 ↔ R c0 c1 c2 c3 c4 c5 c6))
    (h5 : ∀ c0 c1 c2 c3 c4 c5 c6, 2 ≤ c5 → (R c0 c1 c2 c3 c4 (c5 + 1) c6 ↔ R c0 c1 c2 c3 c4 c5 c6))
    (h6 : ∀ c0 c1 c2 c3 c4 c5 c6, 2 ≤ c6 → (R c0 c1 c2 c3 c4 c5 (c6 + 1) ↔ R c0 c1 c2 c3 c4 c5 c6))
    (N : ℕ) (hN : b0 + b1 + b2 + b3 + 4 ≤ N) :
    (V R (N + 3)).card + 3 * (V R (N + 1)).card =
      3 * (V R (N + 2)).card + (V R N).card := by
  have s0 := shift4 R 2 h4 N
  have s1 := shift4 R 2 h4 (N + 1)
  have s2 := shift4 R 2 h4 (N + 2)
  have z1 := lev5 (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ c4 ≤ 2) b0 b1 b2 b3 2
    (fun c0 c1 c2 c3 c4 c5 c6 h => by
      have := hb _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 c6 h => and_congr_left' (h5 c0 c1 c2 c3 c4 c5 c6 h))
    (fun c0 c1 c2 c3 c4 c5 c6 h => and_congr_left' (h6 c0 c1 c2 c3 c4 c5 c6 h))
    (N + 1) (by omega)
  have z2 := lev5 (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ c4 < 2) b0 b1 b2 b3 1
    (fun c0 c1 c2 c3 c4 c5 c6 h => by
      have := hb _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 c6 h => and_congr_left' (h5 c0 c1 c2 c3 c4 c5 c6 h))
    (fun c0 c1 c2 c3 c4 c5 c6 h => and_congr_left' (h6 c0 c1 c2 c3 c4 c5 c6 h))
    N (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at s1 s2 z1
  omega

lemma lev3 (b0 b1 b2 : ℕ)
    (hb : ∀ c0 c1 c2 c3 c4 c5 c6, R c0 c1 c2 c3 c4 c5 c6 → c0 ≤ b0 ∧ c1 ≤ b1 ∧ c2 ≤ b2)
    (h3 : ∀ c0 c1 c2 c3 c4 c5 c6, 2 ≤ c3 → (R c0 c1 c2 (c3 + 1) c4 c5 c6 ↔ R c0 c1 c2 c3 c4 c5 c6))
    (h4 : ∀ c0 c1 c2 c3 c4 c5 c6, 2 ≤ c4 → (R c0 c1 c2 c3 (c4 + 1) c5 c6 ↔ R c0 c1 c2 c3 c4 c5 c6))
    (h5 : ∀ c0 c1 c2 c3 c4 c5 c6, 2 ≤ c5 → (R c0 c1 c2 c3 c4 (c5 + 1) c6 ↔ R c0 c1 c2 c3 c4 c5 c6))
    (h6 : ∀ c0 c1 c2 c3 c4 c5 c6, 2 ≤ c6 → (R c0 c1 c2 c3 c4 c5 (c6 + 1) ↔ R c0 c1 c2 c3 c4 c5 c6))
    (N : ℕ) (hN : b0 + b1 + b2 + 5 ≤ N) :
    (V R (N + 4)).card + 6 * (V R (N + 2)).card + (V R N).card =
      4 * (V R (N + 3)).card + 4 * (V R (N + 1)).card := by
  have s0 := shift3 R 2 h3 N
  have s1 := shift3 R 2 h3 (N + 1)
  have s2 := shift3 R 2 h3 (N + 2)
  have s3 := shift3 R 2 h3 (N + 3)
  have z1 := lev4 (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ c3 ≤ 2) b0 b1 b2 2
    (fun c0 c1 c2 c3 c4 c5 c6 h => by
      have := hb _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 c6 h => and_congr_left' (h4 c0 c1 c2 c3 c4 c5 c6 h))
    (fun c0 c1 c2 c3 c4 c5 c6 h => and_congr_left' (h5 c0 c1 c2 c3 c4 c5 c6 h))
    (fun c0 c1 c2 c3 c4 c5 c6 h => and_congr_left' (h6 c0 c1 c2 c3 c4 c5 c6 h))
    (N + 1) (by omega)
  have z2 := lev4 (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ c3 < 2) b0 b1 b2 1
    (fun c0 c1 c2 c3 c4 c5 c6 h => by
      have := hb _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 c6 h => and_congr_left' (h4 c0 c1 c2 c3 c4 c5 c6 h))
    (fun c0 c1 c2 c3 c4 c5 c6 h => and_congr_left' (h5 c0 c1 c2 c3 c4 c5 c6 h))
    (fun c0 c1 c2 c3 c4 c5 c6 h => and_congr_left' (h6 c0 c1 c2 c3 c4 c5 c6 h))
    N (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at s1 s2 s3 z1
  omega

lemma lev2 (b0 b1 : ℕ)
    (hb : ∀ c0 c1 c2 c3 c4 c5 c6, R c0 c1 c2 c3 c4 c5 c6 → c0 ≤ b0 ∧ c1 ≤ b1)
    (h2 : ∀ c0 c1 c2 c3 c4 c5 c6, 2 ≤ c2 → (R c0 c1 (c2 + 1) c3 c4 c5 c6 ↔ R c0 c1 c2 c3 c4 c5 c6))
    (h3 : ∀ c0 c1 c2 c3 c4 c5 c6, 2 ≤ c3 → (R c0 c1 c2 (c3 + 1) c4 c5 c6 ↔ R c0 c1 c2 c3 c4 c5 c6))
    (h4 : ∀ c0 c1 c2 c3 c4 c5 c6, 2 ≤ c4 → (R c0 c1 c2 c3 (c4 + 1) c5 c6 ↔ R c0 c1 c2 c3 c4 c5 c6))
    (h5 : ∀ c0 c1 c2 c3 c4 c5 c6, 2 ≤ c5 → (R c0 c1 c2 c3 c4 (c5 + 1) c6 ↔ R c0 c1 c2 c3 c4 c5 c6))
    (h6 : ∀ c0 c1 c2 c3 c4 c5 c6, 2 ≤ c6 → (R c0 c1 c2 c3 c4 c5 (c6 + 1) ↔ R c0 c1 c2 c3 c4 c5 c6))
    (N : ℕ) (hN : b0 + b1 + 6 ≤ N) :
    (V R (N + 5)).card + 10 * (V R (N + 3)).card + 5 * (V R (N + 1)).card =
      5 * (V R (N + 4)).card + 10 * (V R (N + 2)).card + (V R N).card := by
  have s0 := shift2 R 2 h2 N
  have s1 := shift2 R 2 h2 (N + 1)
  have s2 := shift2 R 2 h2 (N + 2)
  have s3 := shift2 R 2 h2 (N + 3)
  have s4 := shift2 R 2 h2 (N + 4)
  have z1 := lev3 (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ c2 ≤ 2) b0 b1 2
    (fun c0 c1 c2 c3 c4 c5 c6 h => by
      have := hb _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 c6 h => and_congr_left' (h3 c0 c1 c2 c3 c4 c5 c6 h))
    (fun c0 c1 c2 c3 c4 c5 c6 h => and_congr_left' (h4 c0 c1 c2 c3 c4 c5 c6 h))
    (fun c0 c1 c2 c3 c4 c5 c6 h => and_congr_left' (h5 c0 c1 c2 c3 c4 c5 c6 h))
    (fun c0 c1 c2 c3 c4 c5 c6 h => and_congr_left' (h6 c0 c1 c2 c3 c4 c5 c6 h))
    (N + 1) (by omega)
  have z2 := lev3 (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ c2 < 2) b0 b1 1
    (fun c0 c1 c2 c3 c4 c5 c6 h => by
      have := hb _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 c6 h => and_congr_left' (h3 c0 c1 c2 c3 c4 c5 c6 h))
    (fun c0 c1 c2 c3 c4 c5 c6 h => and_congr_left' (h4 c0 c1 c2 c3 c4 c5 c6 h))
    (fun c0 c1 c2 c3 c4 c5 c6 h => and_congr_left' (h5 c0 c1 c2 c3 c4 c5 c6 h))
    (fun c0 c1 c2 c3 c4 c5 c6 h => and_congr_left' (h6 c0 c1 c2 c3 c4 c5 c6 h))
    N (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at s1 s2 s3 s4 z1
  omega

lemma lev1 (b0 : ℕ)
    (hb : ∀ c0 c1 c2 c3 c4 c5 c6, R c0 c1 c2 c3 c4 c5 c6 → c0 ≤ b0)
    (h1 : ∀ c0 c1 c2 c3 c4 c5 c6, 2 ≤ c1 → (R c0 (c1 + 1) c2 c3 c4 c5 c6 ↔ R c0 c1 c2 c3 c4 c5 c6))
    (h2 : ∀ c0 c1 c2 c3 c4 c5 c6, 2 ≤ c2 → (R c0 c1 (c2 + 1) c3 c4 c5 c6 ↔ R c0 c1 c2 c3 c4 c5 c6))
    (h3 : ∀ c0 c1 c2 c3 c4 c5 c6, 2 ≤ c3 → (R c0 c1 c2 (c3 + 1) c4 c5 c6 ↔ R c0 c1 c2 c3 c4 c5 c6))
    (h4 : ∀ c0 c1 c2 c3 c4 c5 c6, 2 ≤ c4 → (R c0 c1 c2 c3 (c4 + 1) c5 c6 ↔ R c0 c1 c2 c3 c4 c5 c6))
    (h5 : ∀ c0 c1 c2 c3 c4 c5 c6, 2 ≤ c5 → (R c0 c1 c2 c3 c4 (c5 + 1) c6 ↔ R c0 c1 c2 c3 c4 c5 c6))
    (h6 : ∀ c0 c1 c2 c3 c4 c5 c6, 2 ≤ c6 → (R c0 c1 c2 c3 c4 c5 (c6 + 1) ↔ R c0 c1 c2 c3 c4 c5 c6))
    (N : ℕ) (hN : b0 + 7 ≤ N) :
    (V R (N + 6)).card + 15 * (V R (N + 4)).card + 15 * (V R (N + 2)).card + (V R N).card =
      6 * (V R (N + 5)).card + 20 * (V R (N + 3)).card + 6 * (V R (N + 1)).card := by
  have s0 := shift1 R 2 h1 N
  have s1 := shift1 R 2 h1 (N + 1)
  have s2 := shift1 R 2 h1 (N + 2)
  have s3 := shift1 R 2 h1 (N + 3)
  have s4 := shift1 R 2 h1 (N + 4)
  have s5 := shift1 R 2 h1 (N + 5)
  have z1 := lev2 (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ c1 ≤ 2) b0 2
    (fun c0 c1 c2 c3 c4 c5 c6 h => by
      have := hb _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 c6 h => and_congr_left' (h2 c0 c1 c2 c3 c4 c5 c6 h))
    (fun c0 c1 c2 c3 c4 c5 c6 h => and_congr_left' (h3 c0 c1 c2 c3 c4 c5 c6 h))
    (fun c0 c1 c2 c3 c4 c5 c6 h => and_congr_left' (h4 c0 c1 c2 c3 c4 c5 c6 h))
    (fun c0 c1 c2 c3 c4 c5 c6 h => and_congr_left' (h5 c0 c1 c2 c3 c4 c5 c6 h))
    (fun c0 c1 c2 c3 c4 c5 c6 h => and_congr_left' (h6 c0 c1 c2 c3 c4 c5 c6 h))
    (N + 1) (by omega)
  have z2 := lev2 (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ c1 < 2) b0 1
    (fun c0 c1 c2 c3 c4 c5 c6 h => by
      have := hb _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 c6 h => and_congr_left' (h2 c0 c1 c2 c3 c4 c5 c6 h))
    (fun c0 c1 c2 c3 c4 c5 c6 h => and_congr_left' (h3 c0 c1 c2 c3 c4 c5 c6 h))
    (fun c0 c1 c2 c3 c4 c5 c6 h => and_congr_left' (h4 c0 c1 c2 c3 c4 c5 c6 h))
    (fun c0 c1 c2 c3 c4 c5 c6 h => and_congr_left' (h5 c0 c1 c2 c3 c4 c5 c6 h))
    (fun c0 c1 c2 c3 c4 c5 c6 h => and_congr_left' (h6 c0 c1 c2 c3 c4 c5 c6 h))
    N (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at s1 s2 s3 s4 s5 z1
  omega

lemma lev0
    (h0 : ∀ c0 c1 c2 c3 c4 c5 c6, 3 ≤ c0 → (R (c0 + 1) c1 c2 c3 c4 c5 c6 ↔ R c0 c1 c2 c3 c4 c5 c6))
    (h1 : ∀ c0 c1 c2 c3 c4 c5 c6, 2 ≤ c1 → (R c0 (c1 + 1) c2 c3 c4 c5 c6 ↔ R c0 c1 c2 c3 c4 c5 c6))
    (h2 : ∀ c0 c1 c2 c3 c4 c5 c6, 2 ≤ c2 → (R c0 c1 (c2 + 1) c3 c4 c5 c6 ↔ R c0 c1 c2 c3 c4 c5 c6))
    (h3 : ∀ c0 c1 c2 c3 c4 c5 c6, 2 ≤ c3 → (R c0 c1 c2 (c3 + 1) c4 c5 c6 ↔ R c0 c1 c2 c3 c4 c5 c6))
    (h4 : ∀ c0 c1 c2 c3 c4 c5 c6, 2 ≤ c4 → (R c0 c1 c2 c3 (c4 + 1) c5 c6 ↔ R c0 c1 c2 c3 c4 c5 c6))
    (h5 : ∀ c0 c1 c2 c3 c4 c5 c6, 2 ≤ c5 → (R c0 c1 c2 c3 c4 (c5 + 1) c6 ↔ R c0 c1 c2 c3 c4 c5 c6))
    (h6 : ∀ c0 c1 c2 c3 c4 c5 c6, 2 ≤ c6 → (R c0 c1 c2 c3 c4 c5 (c6 + 1) ↔ R c0 c1 c2 c3 c4 c5 c6))
    (N : ℕ) (hN : 9 ≤ N) :
    (V R (N + 7)).card + 21 * (V R (N + 5)).card + 35 * (V R (N + 3)).card + 7 * (V R (N + 1)).card =
      7 * (V R (N + 6)).card + 35 * (V R (N + 4)).card + 21 * (V R (N + 2)).card + (V R N).card := by
  have s0 := shift0 R 3 h0 N
  have s1 := shift0 R 3 h0 (N + 1)
  have s2 := shift0 R 3 h0 (N + 2)
  have s3 := shift0 R 3 h0 (N + 3)
  have s4 := shift0 R 3 h0 (N + 4)
  have s5 := shift0 R 3 h0 (N + 5)
  have s6 := shift0 R 3 h0 (N + 6)
  have z1 := lev1 (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ c0 ≤ 3) 3
    (fun c0 c1 c2 c3 c4 c5 c6 h => by
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 c6 h => and_congr_left' (h1 c0 c1 c2 c3 c4 c5 c6 h))
    (fun c0 c1 c2 c3 c4 c5 c6 h => and_congr_left' (h2 c0 c1 c2 c3 c4 c5 c6 h))
    (fun c0 c1 c2 c3 c4 c5 c6 h => and_congr_left' (h3 c0 c1 c2 c3 c4 c5 c6 h))
    (fun c0 c1 c2 c3 c4 c5 c6 h => and_congr_left' (h4 c0 c1 c2 c3 c4 c5 c6 h))
    (fun c0 c1 c2 c3 c4 c5 c6 h => and_congr_left' (h5 c0 c1 c2 c3 c4 c5 c6 h))
    (fun c0 c1 c2 c3 c4 c5 c6 h => and_congr_left' (h6 c0 c1 c2 c3 c4 c5 c6 h))
    (N + 1) (by omega)
  have z2 := lev1 (fun c0 c1 c2 c3 c4 c5 c6 => R c0 c1 c2 c3 c4 c5 c6 ∧ c0 < 3) 2
    (fun c0 c1 c2 c3 c4 c5 c6 h => by
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 c6 h => and_congr_left' (h1 c0 c1 c2 c3 c4 c5 c6 h))
    (fun c0 c1 c2 c3 c4 c5 c6 h => and_congr_left' (h2 c0 c1 c2 c3 c4 c5 c6 h))
    (fun c0 c1 c2 c3 c4 c5 c6 h => and_congr_left' (h3 c0 c1 c2 c3 c4 c5 c6 h))
    (fun c0 c1 c2 c3 c4 c5 c6 h => and_congr_left' (h4 c0 c1 c2 c3 c4 c5 c6 h))
    (fun c0 c1 c2 c3 c4 c5 c6 h => and_congr_left' (h5 c0 c1 c2 c3 c4 c5 c6 h))
    (fun c0 c1 c2 c3 c4 c5 c6 h => and_congr_left' (h6 c0 c1 c2 c3 c4 c5 c6 h))
    N (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at s1 s2 s3 s4 s5 s6 z1
  omega

/-- The same count vectors, listed without waste: each count runs only up to what is left. -/
def W (N : ℕ) : Finset (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
  Finset.filter
    (fun x : (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) =>
      R x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2
        (N - (x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2.1 + x.2.2.2.2.2)))
    (Finset.sigma (Finset.range (N + 1)) fun c0 =>
      Finset.sigma (Finset.range (N + 1 - (c0))) fun c1 =>
      Finset.sigma (Finset.range (N + 1 - (c0 + c1))) fun c2 =>
      Finset.sigma (Finset.range (N + 1 - (c0 + c1 + c2))) fun c3 =>
      Finset.sigma (Finset.range (N + 1 - (c0 + c1 + c2 + c3))) fun c4 =>
      Finset.range (N + 1 - (c0 + c1 + c2 + c3 + c4)) :
      Finset (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ))

lemma mem_W (N c0 c1 c2 c3 c4 c5 : ℕ) :
    (⟨c0, c1, c2, c3, c4, c5⟩ : Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) ∈ W R N ↔
      c0 + c1 + c2 + c3 + c4 + c5 ≤ N ∧ R c0 c1 c2 c3 c4 c5 (N - (c0 + c1 + c2 + c3 + c4 + c5)) := by
  simp only [W, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range]
  constructor
  · rintro ⟨hb, h⟩
    exact ⟨by omega, h⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, h2⟩

lemma card_V_W (N : ℕ) : (V R N).card = (W R N).card := by
  refine Finset.card_nbij' (s := V R N) (t := W R N)
    (fun c : (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      (⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2⟩ : Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ))
    (fun x : (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) =>
      ((x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) ?_ ?_ ?_ ?_
  · rintro ⟨c0, c1, c2, c3, c4, c5⟩ h
    rw [Finset.mem_coe, mem_V] at h
    exact (mem_W R N c0 c1 c2 c3 c4 c5).2 h
  · rintro ⟨c0, c1, c2, c3, c4, c5⟩ h
    rw [Finset.mem_coe, mem_W] at h
    exact (mem_V R N c0 c1 c2 c3 c4 c5).2 h
  · rintro ⟨c0, c1, c2, c3, c4, c5⟩ _
    rfl
  · rintro ⟨c0, c1, c2, c3, c4, c5⟩ _
    rfl

/-- The number of those count vectors, as nested sums: nothing is listed, and the sums are
cut into named inner blocks so that the kernel can evaluate one block at a time. -/
def cS1 (N c0 : ℕ) : ℕ :=
  ∑ c1 ∈ Finset.range (N + 1 - (c0)),
    ∑ c2 ∈ Finset.range (N + 1 - (c0 + c1)),
    ∑ c3 ∈ Finset.range (N + 1 - (c0 + c1 + c2)),
    ∑ c4 ∈ Finset.range (N + 1 - (c0 + c1 + c2 + c3)),
    ∑ c5 ∈ Finset.range (N + 1 - (c0 + c1 + c2 + c3 + c4)),
    if R c0 c1 c2 c3 c4 c5 (N - (c0 + c1 + c2 + c3 + c4 + c5)) then 1 else 0

def cF (N : ℕ) : ℕ :=
  ∑ c0 ∈ Finset.range (N + 1), cS1 R N c0

lemma card_W (N : ℕ) : (W R N).card = cF R N := by
  unfold W cF cS1
  rw [Finset.card_filter]
  simp only [Finset.sum_sigma]

end counting

lemma inv0 : ∀ c0 c1 c2 c3 c4 c5 c6, 3 ≤ c0 →
    (mc (c0 + 1) c1 c2 c3 c4 c5 c6 ↔ mc c0 c1 c2 c3 c4 c5 c6) := by
  intro c0 c1 c2 c3 c4 c5 c6 h
  have e1 : 0 < c0 + 1 ↔ 0 < c0 := by omega
  have e2 : 3 ≤ c0 + 1 ↔ 3 ≤ c0 := by omega
  simp only [mc, k0, k1, k2, k3, k4, k5, k6, e1, e2]

lemma inv1 : ∀ c0 c1 c2 c3 c4 c5 c6, 2 ≤ c1 →
    (mc c0 (c1 + 1) c2 c3 c4 c5 c6 ↔ mc c0 c1 c2 c3 c4 c5 c6) := by
  intro c0 c1 c2 c3 c4 c5 c6 h
  have e1 : 0 < c1 + 1 ↔ 0 < c1 := by omega
  have e2 : 2 ≤ c1 + 1 ↔ 2 ≤ c1 := by omega
  simp only [mc, k0, k1, k2, k3, k4, k5, k6, e1, e2]

lemma inv2 : ∀ c0 c1 c2 c3 c4 c5 c6, 2 ≤ c2 →
    (mc c0 c1 (c2 + 1) c3 c4 c5 c6 ↔ mc c0 c1 c2 c3 c4 c5 c6) := by
  intro c0 c1 c2 c3 c4 c5 c6 h
  have e1 : 0 < c2 + 1 ↔ 0 < c2 := by omega
  have e2 : 2 ≤ c2 + 1 ↔ 2 ≤ c2 := by omega
  simp only [mc, k0, k1, k2, k3, k4, k5, k6, e1, e2]

lemma inv3 : ∀ c0 c1 c2 c3 c4 c5 c6, 2 ≤ c3 →
    (mc c0 c1 c2 (c3 + 1) c4 c5 c6 ↔ mc c0 c1 c2 c3 c4 c5 c6) := by
  intro c0 c1 c2 c3 c4 c5 c6 h
  have e1 : 0 < c3 + 1 ↔ 0 < c3 := by omega
  have e2 : 2 ≤ c3 + 1 ↔ 2 ≤ c3 := by omega
  simp only [mc, k0, k1, k2, k3, k4, k5, k6, e1, e2]

lemma inv4 : ∀ c0 c1 c2 c3 c4 c5 c6, 2 ≤ c4 →
    (mc c0 c1 c2 c3 (c4 + 1) c5 c6 ↔ mc c0 c1 c2 c3 c4 c5 c6) := by
  intro c0 c1 c2 c3 c4 c5 c6 h
  have e1 : 0 < c4 + 1 ↔ 0 < c4 := by omega
  have e2 : 2 ≤ c4 + 1 ↔ 2 ≤ c4 := by omega
  simp only [mc, k0, k1, k2, k3, k4, k5, k6, e1, e2]

lemma inv5 : ∀ c0 c1 c2 c3 c4 c5 c6, 2 ≤ c5 →
    (mc c0 c1 c2 c3 c4 (c5 + 1) c6 ↔ mc c0 c1 c2 c3 c4 c5 c6) := by
  intro c0 c1 c2 c3 c4 c5 c6 h
  have e1 : 0 < c5 + 1 ↔ 0 < c5 := by omega
  have e2 : 2 ≤ c5 + 1 ↔ 2 ≤ c5 := by omega
  simp only [mc, k0, k1, k2, k3, k4, k5, k6, e1, e2]

lemma inv6 : ∀ c0 c1 c2 c3 c4 c5 c6, 2 ≤ c6 →
    (mc c0 c1 c2 c3 c4 c5 (c6 + 1) ↔ mc c0 c1 c2 c3 c4 c5 c6) := by
  intro c0 c1 c2 c3 c4 c5 c6 h
  have e1 : 0 < c6 + 1 ↔ 0 < c6 := by omega
  have e2 : 2 ≤ c6 + 1 ↔ 2 ≤ c6 := by omega
  simp only [mc, k0, k1, k2, k3, k4, k5, k6, e1, e2]

/-- `cS1 mc`, with plain recursion and the Boolean condition. -/
noncomputable def cBS1 (N c0 : ℕ) : ℕ :=
  sumTo (fun c1 =>
    sumTo (fun c2 =>
    sumTo (fun c3 =>
    sumTo (fun c4 =>
    sumTo (fun c5 =>
    bif mcb c0 c1 c2 c3 c4 c5 (N - (c0 + c1 + c2 + c3 + c4 + c5)) then 1 else 0) (N + 1 - (c0 + c1 + c2 + c3 + c4))) (N + 1 - (c0 + c1 + c2 + c3))) (N + 1 - (c0 + c1 + c2))) (N + 1 - (c0 + c1))) (N + 1 - (c0))

lemma cBS1_eq (N c0 : ℕ) : cBS1 N c0 = cS1 mc N c0 := by
  unfold cBS1 cS1
  simp only [sumTo_eq, mcb_ite]

/-- `cF mc`, with plain recursion and the Boolean condition. -/
noncomputable def cB (N : ℕ) : ℕ :=
  sumTo (fun c0 => cBS1 N c0) (N + 1)

lemma cB_eq (N : ℕ) : cB N = cF mc N := by
  unfold cB cF
  simp only [sumTo_eq, cBS1_eq]

/-- The arrangements correspond to the count vectors satisfying `mc`. -/
lemma a_eq (n : ℕ) : a n = (V mc (n + 2)).card := by
  unfold a
  apply Finset.card_nbij'
    (fun s => (cnt s 1, cnt s 2 - cnt s 1, cnt s 3 - cnt s 2, cnt s 4 - cnt s 3, cnt s 5 - cnt s 4, cnt s 6 - cnt s 5))
    (fun c => st (n + 2) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2)
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    obtain ⟨hm, hP⟩ := hs
    have he := st_eq s hm
    have m1 := cnt_mono s 1 2 (by norm_num)
    have m2 := cnt_mono s 2 3 (by norm_num)
    have m3 := cnt_mono s 3 4 (by norm_num)
    have m4 := cnt_mono s 4 5 (by norm_num)
    have m5 := cnt_mono s 5 6 (by norm_num)
    have mtop := cnt_le s 6
    have hle : cnt s 1 + (cnt s 2 - cnt s 1) + (cnt s 3 - cnt s 2) + (cnt s 4 - cnt s 3) + (cnt s 5 - cnt s 4) + (cnt s 6 - cnt s 5) ≤
        n + 2 := by omega
    refine (mem_V mc (n + 2) (cnt s 1) (cnt s 2 - cnt s 1) (cnt s 3 - cnt s 2) (cnt s 4 - cnt s 3) (cnt s 5 - cnt s 4) (cnt s 6 - cnt s 5)).2 ⟨hle, ?_⟩
    apply P_imp_mc (n + 2) _ _ _ _ _ _ hle
    rw [he]
    exact hP
  · rintro ⟨c0, c1, c2, c3, c4, c5⟩ hc
    rw [Finset.mem_coe, mem_V] at hc
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨st_mono _ _ _ _ _ _ _, mc_imp_P _ _ _ _ _ _ _ hc.1 hc.2⟩
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    exact st_eq s hs.1
  · rintro ⟨c0, c1, c2, c3, c4, c5⟩ hc
    rw [Finset.mem_coe, mem_V] at hc
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := card_st (n + 2) c0 c1 c2 c3 c4 c5 hc.1
    show (cnt (st (n + 2) c0 c1 c2 c3 c4 c5) 1,
      cnt (st (n + 2) c0 c1 c2 c3 c4 c5) 2 - cnt (st (n + 2) c0 c1 c2 c3 c4 c5) 1,
      cnt (st (n + 2) c0 c1 c2 c3 c4 c5) 3 - cnt (st (n + 2) c0 c1 c2 c3 c4 c5) 2,
      cnt (st (n + 2) c0 c1 c2 c3 c4 c5) 4 - cnt (st (n + 2) c0 c1 c2 c3 c4 c5) 3,
      cnt (st (n + 2) c0 c1 c2 c3 c4 c5) 5 - cnt (st (n + 2) c0 c1 c2 c3 c4 c5) 4,
      cnt (st (n + 2) c0 c1 c2 c3 c4 c5) 6 - cnt (st (n + 2) c0 c1 c2 c3 c4 c5) 5) =
      (c0, c1, c2, c3, c4, c5)
    rw [h1, h2, h3, h4, h5, h6]
    have e1 : c0 + c1 - (c0) = c1 := by omega
    have e2 : c0 + c1 + c2 - (c0 + c1) = c2 := by omega
    have e3 : c0 + c1 + c2 + c3 - (c0 + c1 + c2) = c3 := by omega
    have e4 : c0 + c1 + c2 + c3 + c4 - (c0 + c1 + c2 + c3) = c4 := by omega
    have e5 : c0 + c1 + c2 + c3 + c4 + c5 - (c0 + c1 + c2 + c3 + c4) = c5 := by omega
    rw [e1, e2, e3, e4, e5]

-- The values are stated as definitions on purpose: definitions are checked one after the
-- other, so the kernel holds one of these computations in memory at a time.
noncomputable def wb2 : PLift (cB 2 = 0) := ⟨by decide +kernel⟩
lemma w2 : cF mc 2 = 0 := (cB_eq 2).symm.trans wb2.down
noncomputable def wb3 : PLift (cB 3 = 1) := ⟨by decide +kernel⟩
lemma w3 : cF mc 3 = 1 := (cB_eq 3).symm.trans wb3.down
noncomputable def wb4 : PLift (cB 4 = 1) := ⟨by decide +kernel⟩
lemma w4 : cF mc 4 = 1 := (cB_eq 4).symm.trans wb4.down
noncomputable def wb5 : PLift (cB 5 = 22) := ⟨by decide +kernel⟩
lemma w5 : cF mc 5 = 22 := (cB_eq 5).symm.trans wb5.down
noncomputable def wb6 : PLift (cB 6 = 136) := ⟨by decide +kernel⟩
lemma w6 : cF mc 6 = 136 := (cB_eq 6).symm.trans wb6.down
noncomputable def wb7 : PLift (cB 7 = 470) := ⟨by decide +kernel⟩
lemma w7 : cF mc 7 = 470 := (cB_eq 7).symm.trans wb7.down
noncomputable def wb8 : PLift (cB 8 = 1193) := ⟨by decide +kernel⟩
lemma w8 : cF mc 8 = 1193 := (cB_eq 8).symm.trans wb8.down
noncomputable def wb9 : PLift (cB 9 = 2525) := ⟨by decide +kernel⟩
lemma w9 : cF mc 9 = 2525 := (cB_eq 9).symm.trans wb9.down
noncomputable def wb10 : PLift (cB 10 = 4752) := ⟨by decide +kernel⟩
lemma w10 : cF mc 10 = 4752 := (cB_eq 10).symm.trans wb10.down
noncomputable def wb11 : PLift (cB 11 = 8238) := ⟨by decide +kernel⟩
lemma w11 : cF mc 11 = 8238 := (cB_eq 11).symm.trans wb11.down
noncomputable def wb12 : PLift (cB 12 = 13438) := ⟨by decide +kernel⟩
lemma w12 : cF mc 12 = 13438 := (cB_eq 12).symm.trans wb12.down
noncomputable def wb13_0 : PLift (cBS1 13 0 = 5904) := ⟨by decide +kernel⟩
lemma w13_0 : cS1 mc 13 0 = 5904 := (cBS1_eq 13 0).symm.trans wb13_0.down
noncomputable def wb13_1 : PLift (cBS1 13 1 = 5214) := ⟨by decide +kernel⟩
lemma w13_1 : cS1 mc 13 1 = 5214 := (cBS1_eq 13 1).symm.trans wb13_1.down
noncomputable def wb13_2 : PLift (cBS1 13 2 = 3528) := ⟨by decide +kernel⟩
lemma w13_2 : cS1 mc 13 2 = 3528 := (cBS1_eq 13 2).symm.trans wb13_2.down
noncomputable def wb13_3 : PLift (cBS1 13 3 = 2619) := ⟨by decide +kernel⟩
lemma w13_3 : cS1 mc 13 3 = 2619 := (cBS1_eq 13 3).symm.trans wb13_3.down
noncomputable def wb13_4 : PLift (cBS1 13 4 = 1666) := ⟨by decide +kernel⟩
lemma w13_4 : cS1 mc 13 4 = 1666 := (cBS1_eq 13 4).symm.trans wb13_4.down
noncomputable def wb13_5 : PLift (cBS1 13 5 = 999) := ⟨by decide +kernel⟩
lemma w13_5 : cS1 mc 13 5 = 999 := (cBS1_eq 13 5).symm.trans wb13_5.down
noncomputable def wb13_6 : PLift (cBS1 13 6 = 552) := ⟨by decide +kernel⟩
lemma w13_6 : cS1 mc 13 6 = 552 := (cBS1_eq 13 6).symm.trans wb13_6.down
noncomputable def wb13_7 : PLift (cBS1 13 7 = 270) := ⟨by decide +kernel⟩
lemma w13_7 : cS1 mc 13 7 = 270 := (cBS1_eq 13 7).symm.trans wb13_7.down
noncomputable def wb13_8 : PLift (cBS1 13 8 = 108) := ⟨by decide +kernel⟩
lemma w13_8 : cS1 mc 13 8 = 108 := (cBS1_eq 13 8).symm.trans wb13_8.down
noncomputable def wb13_9 : PLift (cBS1 13 9 = 33) := ⟨by decide +kernel⟩
lemma w13_9 : cS1 mc 13 9 = 33 := (cBS1_eq 13 9).symm.trans wb13_9.down
noncomputable def wb13_10 : PLift (cBS1 13 10 = 12) := ⟨by decide +kernel⟩
lemma w13_10 : cS1 mc 13 10 = 12 := (cBS1_eq 13 10).symm.trans wb13_10.down
noncomputable def wb13_11 : PLift (cBS1 13 11 = 6) := ⟨by decide +kernel⟩
lemma w13_11 : cS1 mc 13 11 = 6 := (cBS1_eq 13 11).symm.trans wb13_11.down
noncomputable def wb13_12 : PLift (cBS1 13 12 = 0) := ⟨by decide +kernel⟩
lemma w13_12 : cS1 mc 13 12 = 0 := (cBS1_eq 13 12).symm.trans wb13_12.down
noncomputable def wb13_13 : PLift (cBS1 13 13 = 1) := ⟨by decide +kernel⟩
lemma w13_13 : cS1 mc 13 13 = 1 := (cBS1_eq 13 13).symm.trans wb13_13.down
lemma w13 : cF mc 13 = 20912 := by
  simp [cF, Finset.sum_range_succ, w13_0, w13_1, w13_2, w13_3, w13_4, w13_5, w13_6, w13_7, w13_8,
    w13_9, w13_10, w13_11, w13_12, w13_13]
noncomputable def wb14_0 : PLift (cBS1 14 0 = 8472) := ⟨by decide +kernel⟩
lemma w14_0 : cS1 mc 14 0 = 8472 := (cBS1_eq 14 0).symm.trans wb14_0.down
noncomputable def wb14_1 : PLift (cBS1 14 1 = 7452) := ⟨by decide +kernel⟩
lemma w14_1 : cS1 mc 14 1 = 7452 := (cBS1_eq 14 1).symm.trans wb14_1.down
noncomputable def wb14_2 : PLift (cBS1 14 2 = 5214) := ⟨by decide +kernel⟩
lemma w14_2 : cS1 mc 14 2 = 5214 := (cBS1_eq 14 2).symm.trans wb14_2.down
noncomputable def wb14_3 : PLift (cBS1 14 3 = 3936) := ⟨by decide +kernel⟩
lemma w14_3 : cS1 mc 14 3 = 3936 := (cBS1_eq 14 3).symm.trans wb14_3.down
noncomputable def wb14_4 : PLift (cBS1 14 4 = 2619) := ⟨by decide +kernel⟩
lemma w14_4 : cS1 mc 14 4 = 2619 := (cBS1_eq 14 4).symm.trans wb14_4.down
noncomputable def wb14_5 : PLift (cBS1 14 5 = 1666) := ⟨by decide +kernel⟩
lemma w14_5 : cS1 mc 14 5 = 1666 := (cBS1_eq 14 5).symm.trans wb14_5.down
noncomputable def wb14_6 : PLift (cBS1 14 6 = 999) := ⟨by decide +kernel⟩
lemma w14_6 : cS1 mc 14 6 = 999 := (cBS1_eq 14 6).symm.trans wb14_6.down
noncomputable def wb14_7 : PLift (cBS1 14 7 = 552) := ⟨by decide +kernel⟩
lemma w14_7 : cS1 mc 14 7 = 552 := (cBS1_eq 14 7).symm.trans wb14_7.down
noncomputable def wb14_8 : PLift (cBS1 14 8 = 270) := ⟨by decide +kernel⟩
lemma w14_8 : cS1 mc 14 8 = 270 := (cBS1_eq 14 8).symm.trans wb14_8.down
noncomputable def wb14_9 : PLift (cBS1 14 9 = 108) := ⟨by decide +kernel⟩
lemma w14_9 : cS1 mc 14 9 = 108 := (cBS1_eq 14 9).symm.trans wb14_9.down
noncomputable def wb14_10 : PLift (cBS1 14 10 = 33) := ⟨by decide +kernel⟩
lemma w14_10 : cS1 mc 14 10 = 33 := (cBS1_eq 14 10).symm.trans wb14_10.down
noncomputable def wb14_11 : PLift (cBS1 14 11 = 12) := ⟨by decide +kernel⟩
lemma w14_11 : cS1 mc 14 11 = 12 := (cBS1_eq 14 11).symm.trans wb14_11.down
noncomputable def wb14_12 : PLift (cBS1 14 12 = 6) := ⟨by decide +kernel⟩
lemma w14_12 : cS1 mc 14 12 = 6 := (cBS1_eq 14 12).symm.trans wb14_12.down
noncomputable def wb14_13 : PLift (cBS1 14 13 = 0) := ⟨by decide +kernel⟩
lemma w14_13 : cS1 mc 14 13 = 0 := (cBS1_eq 14 13).symm.trans wb14_13.down
noncomputable def wb14_14 : PLift (cBS1 14 14 = 1) := ⟨by decide +kernel⟩
lemma w14_14 : cS1 mc 14 14 = 1 := (cBS1_eq 14 14).symm.trans wb14_14.down
lemma w14 : cF mc 14 = 31340 := by
  simp [cF, Finset.sum_range_succ, w14_0, w14_1, w14_2, w14_3, w14_4, w14_5, w14_6, w14_7, w14_8,
    w14_9, w14_10, w14_11, w14_12, w14_13, w14_14]
noncomputable def wb15_0 : PLift (cBS1 15 0 = 11814) := ⟨by decide +kernel⟩
lemma w15_0 : cS1 mc 15 0 = 11814 := (cBS1_eq 15 0).symm.trans wb15_0.down
noncomputable def wb15_1 : PLift (cBS1 15 1 = 10362) := ⟨by decide +kernel⟩
lemma w15_1 : cS1 mc 15 1 = 10362 := (cBS1_eq 15 1).symm.trans wb15_1.down
noncomputable def wb15_2 : PLift (cBS1 15 2 = 7452) := ⟨by decide +kernel⟩
lemma w15_2 : cS1 mc 15 2 = 7452 := (cBS1_eq 15 2).symm.trans wb15_2.down
noncomputable def wb15_3 : PLift (cBS1 15 3 = 5708) := ⟨by decide +kernel⟩
lemma w15_3 : cS1 mc 15 3 = 5708 := (cBS1_eq 15 3).symm.trans wb15_3.down
noncomputable def wb15_4 : PLift (cBS1 15 4 = 3936) := ⟨by decide +kernel⟩
lemma w15_4 : cS1 mc 15 4 = 3936 := (cBS1_eq 15 4).symm.trans wb15_4.down
noncomputable def wb15_5 : PLift (cBS1 15 5 = 2619) := ⟨by decide +kernel⟩
lemma w15_5 : cS1 mc 15 5 = 2619 := (cBS1_eq 15 5).symm.trans wb15_5.down
noncomputable def wb15_6 : PLift (cBS1 15 6 = 1666) := ⟨by decide +kernel⟩
lemma w15_6 : cS1 mc 15 6 = 1666 := (cBS1_eq 15 6).symm.trans wb15_6.down
noncomputable def wb15_7 : PLift (cBS1 15 7 = 999) := ⟨by decide +kernel⟩
lemma w15_7 : cS1 mc 15 7 = 999 := (cBS1_eq 15 7).symm.trans wb15_7.down
noncomputable def wb15_8 : PLift (cBS1 15 8 = 552) := ⟨by decide +kernel⟩
lemma w15_8 : cS1 mc 15 8 = 552 := (cBS1_eq 15 8).symm.trans wb15_8.down
noncomputable def wb15_9 : PLift (cBS1 15 9 = 270) := ⟨by decide +kernel⟩
lemma w15_9 : cS1 mc 15 9 = 270 := (cBS1_eq 15 9).symm.trans wb15_9.down
noncomputable def wb15_10 : PLift (cBS1 15 10 = 108) := ⟨by decide +kernel⟩
lemma w15_10 : cS1 mc 15 10 = 108 := (cBS1_eq 15 10).symm.trans wb15_10.down
noncomputable def wb15_11 : PLift (cBS1 15 11 = 33) := ⟨by decide +kernel⟩
lemma w15_11 : cS1 mc 15 11 = 33 := (cBS1_eq 15 11).symm.trans wb15_11.down
noncomputable def wb15_12 : PLift (cBS1 15 12 = 12) := ⟨by decide +kernel⟩
lemma w15_12 : cS1 mc 15 12 = 12 := (cBS1_eq 15 12).symm.trans wb15_12.down
noncomputable def wb15_13 : PLift (cBS1 15 13 = 6) := ⟨by decide +kernel⟩
lemma w15_13 : cS1 mc 15 13 = 6 := (cBS1_eq 15 13).symm.trans wb15_13.down
noncomputable def wb15_14 : PLift (cBS1 15 14 = 0) := ⟨by decide +kernel⟩
lemma w15_14 : cS1 mc 15 14 = 0 := (cBS1_eq 15 14).symm.trans wb15_14.down
noncomputable def wb15_15 : PLift (cBS1 15 15 = 1) := ⟨by decide +kernel⟩
lemma w15_15 : cS1 mc 15 15 = 1 := (cBS1_eq 15 15).symm.trans wb15_15.down
lemma w15 : cF mc 15 = 45538 := by
  simp [cF, Finset.sum_range_succ, w15_0, w15_1, w15_2, w15_3, w15_4, w15_5, w15_6, w15_7, w15_8,
    w15_9, w15_10, w15_11, w15_12, w15_13, w15_14, w15_15]

lemma a0 : a 0 = 0 :=
  (((a_eq 0).trans (card_V_W mc (0 + 2))).trans (card_W mc (0 + 2))).trans w2
/-- Controls: the entry's first terms a(1), ..., a(13). -/
lemma a1 : a 1 = 1 :=
  (((a_eq 1).trans (card_V_W mc (1 + 2))).trans (card_W mc (1 + 2))).trans w3
lemma a2 : a 2 = 1 :=
  (((a_eq 2).trans (card_V_W mc (2 + 2))).trans (card_W mc (2 + 2))).trans w4
lemma a3 : a 3 = 22 :=
  (((a_eq 3).trans (card_V_W mc (3 + 2))).trans (card_W mc (3 + 2))).trans w5
lemma a4 : a 4 = 136 :=
  (((a_eq 4).trans (card_V_W mc (4 + 2))).trans (card_W mc (4 + 2))).trans w6
lemma a5 : a 5 = 470 :=
  (((a_eq 5).trans (card_V_W mc (5 + 2))).trans (card_W mc (5 + 2))).trans w7
lemma a6 : a 6 = 1193 :=
  (((a_eq 6).trans (card_V_W mc (6 + 2))).trans (card_W mc (6 + 2))).trans w8
lemma a7 : a 7 = 2525 :=
  (((a_eq 7).trans (card_V_W mc (7 + 2))).trans (card_W mc (7 + 2))).trans w9
lemma a8 : a 8 = 4752 :=
  (((a_eq 8).trans (card_V_W mc (8 + 2))).trans (card_W mc (8 + 2))).trans w10
lemma a9 : a 9 = 8238 :=
  (((a_eq 9).trans (card_V_W mc (9 + 2))).trans (card_W mc (9 + 2))).trans w11
lemma a10 : a 10 = 13438 :=
  (((a_eq 10).trans (card_V_W mc (10 + 2))).trans (card_W mc (10 + 2))).trans w12
lemma a11 : a 11 = 20912 :=
  (((a_eq 11).trans (card_V_W mc (11 + 2))).trans (card_W mc (11 + 2))).trans w13
lemma a12 : a 12 = 31340 :=
  (((a_eq 12).trans (card_V_W mc (12 + 2))).trans (card_W mc (12 + 2))).trans w14
lemma a13 : a 13 = 45538 :=
  (((a_eq 13).trans (card_V_W mc (13 + 2))).trans (card_W mc (13 + 2))).trans w15

lemma rec_big (k : ℕ) :
    a (k + 14) + 21 * a (k + 12) + 35 * a (k + 10) + 7 * a (k + 8) =
      7 * a (k + 13) + 35 * a (k + 11) + 21 * a (k + 9) + a (k + 7) := by
  have h := lev0 mc inv0 inv1 inv2 inv3 inv4 inv5 inv6 (k + 9) (by omega)
  have e0 := a_eq (k + 7)
  have e1 := a_eq (k + 8)
  have e2 := a_eq (k + 9)
  have e3 := a_eq (k + 10)
  have e4 := a_eq (k + 11)
  have e5 := a_eq (k + 12)
  have e6 := a_eq (k + 13)
  have e7 := a_eq (k + 14)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h e0 e1 e2 e3 e4 e5 e6 e7
  omega

lemma recur (n : ℕ) (hn : 10 < n) :
    (a n : ℤ) = 7 * a (n - 1) - 21 * a (n - 2) + 35 * a (n - 3) - 35 * a (n - 4) + 21 * a (n - 5) - 7 * a (n - 6) + a (n - 7) := by
  rcases Nat.lt_or_ge n 14 with h | h
  · interval_cases n <;> norm_num [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 14 := ⟨n - 14, by omega⟩
    rw [show k + 14 - 1 = k + 13 by omega, show k + 14 - 2 = k + 12 by omega, show k + 14 - 3 = k + 11 by omega, show k + 14 - 4 = k + 10 by omega, show k + 14 - 5 = k + 9 by omega, show k + 14 - 6 = k + 8 by omega, show k + 14 - 7 = k + 7 by omega]
    have := rec_big k
    omega

lemma gf : PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) ^ 7 : PowerSeries ℤ) =
    X * (1 - 6 * X + 36 * X ^ 2 - 32 * X ^ 3 - 20 * X ^ 4 + 3 * X ^ 5 + 40 * X ^ 6 - 16 * X ^ 7 - 9 * X ^ 8 + 4 * X ^ 9) := by
  have e : PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) ^ 7 : PowerSeries ℤ) =
      PowerSeries.mk (fun n => (a n : ℤ))
      - PowerSeries.mk (fun n => (a n : ℤ)) * C 7 * X ^ 1
      + PowerSeries.mk (fun n => (a n : ℤ)) * C 21 * X ^ 2
      - PowerSeries.mk (fun n => (a n : ℤ)) * C 35 * X ^ 3
      + PowerSeries.mk (fun n => (a n : ℤ)) * C 35 * X ^ 4
      - PowerSeries.mk (fun n => (a n : ℤ)) * C 21 * X ^ 5
      + PowerSeries.mk (fun n => (a n : ℤ)) * C 7 * X ^ 6
      - PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 7 := by
    simp only [map_ofNat]
    ring
  have hN : (X * (1 - 6 * X + 36 * X ^ 2 - 32 * X ^ 3 - 20 * X ^ 4 + 3 * X ^ 5 + 40 * X ^ 6 - 16 * X ^ 7 - 9 * X ^ 8 + 4 * X ^ 9) :
      PowerSeries ℤ) =
      C 1 * X ^ 1 - C 6 * X ^ 2 + C 36 * X ^ 3 - C 32 * X ^ 4 - C 20 * X ^ 5 + C 3 * X ^ 6 + C 40 * X ^ 7 - C 16 * X ^ 8 - C 9 * X ^ 9 + C 4 * X ^ 10 := by
    simp only [map_one, map_ofNat]
    ring
  rw [e, hN]
  ext m
  simp only [map_add, map_sub, coeff_mul_X_pow', coeff_mk, coeff_C, coeff_mul_C]
  rcases Nat.lt_or_ge m 11 with hm | hm
  · interval_cases m <;> norm_num [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + 11 := ⟨m - 11, by omega⟩
    have r := recur (j + 11) (by omega)
    simp only [show 1 ≤ j + 11 by omega,
      show 2 ≤ j + 11 by omega,
      show 3 ≤ j + 11 by omega,
      show 4 ≤ j + 11 by omega,
      show 5 ≤ j + 11 by omega,
      show 6 ≤ j + 11 by omega,
      show 7 ≤ j + 11 by omega,
      show 8 ≤ j + 11 by omega,
      show 9 ≤ j + 11 by omega,
      show 10 ≤ j + 11 by omega,
      if_true,
      show j + 11 - 1 = j + 10 by omega,
      show j + 11 - 2 = j + 9 by omega,
      show j + 11 - 3 = j + 8 by omega,
      show j + 11 - 4 = j + 7 by omega,
      show j + 11 - 5 = j + 6 by omega,
      show j + 11 - 6 = j + 5 by omega,
      show j + 11 - 7 = j + 4 by omega,
      show j + 11 - 8 = j + 3 by omega,
      show j + 11 - 9 = j + 2 by omega,
      show j + 11 - 10 = j + 1 by omega] at r ⊢
    simp
    linear_combination r

theorem sol : type_of% @OMA.S_oeis_a183909.main := ⟨gf, recur⟩

end OMA.P183909

theorem OMA.solution : type_of% @OMA.S_oeis_a183909.main := OMA.P183909.sol
