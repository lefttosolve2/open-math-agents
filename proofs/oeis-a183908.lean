import OMAStatements.S_oeis_a183908
import Mathlib

/-!
# A183908: nondecreasing arrangements of n+2 numbers in 0..5, each the sum mod 6 of two others

Write N = n + 2. A nondecreasing arrangement s of N numbers in 0..5 is fixed by the numbers
c0, c1, c2, c3, c4 of its entries 0, ..., 4 (the remaining N - (c0 + c1 + c2 + c3 + c4) entries are 5): s is the step
arrangement of these counts. Each number is the sum mod 6 of two others exactly when the
counts satisfy the condition `mc` below (for each present value v, one of the pairs u + w = v
mod 6 is available among the other entries). So a(n) is the number F(N) of count vectors of
sum N satisfying `mc`.

`mc` only looks at min(c0, 3) and min(cv, 2) for v ≥ 1. For a condition R that does not
change when a coordinate at or above its threshold K grows by one, moving that coordinate by
one gives F_R(N+1) - F_R(N) = F_{R, c ≤ K}(N+1) - F_{R, c < K}(N). Doing this for the 6
coordinates in turn, the difference of order 6 of F at N is a signed sum of counts of vectors
bounded in every coordinate, which all vanish once N ≥ 8. This is the recurrence for
n ≥ 12; a(0), ..., a(11) are computed by the kernel from the count vectors, which settles
the remaining n > 8 and the g.f.
-/

namespace OMA.P183908

open OMA.S_oeis_a183908 PowerSeries

/-- The value at position p of the step arrangement with the given counts. -/
def sv (c0 c1 c2 c3 c4 p : ℕ) : ℕ :=
  if p < c0 then 0 else if p < c0 + c1 then 1 else if p < c0 + c1 + c2 then 2 else if p < c0 + c1 + c2 + c3 then 3 else if p < c0 + c1 + c2 + c3 + c4 then 4 else 5

lemma sv_spec (c0 c1 c2 c3 c4 p : ℕ) :
    (p < c0 ∧ sv c0 c1 c2 c3 c4 p = 0) ∨
    (c0 ≤ p ∧ p < c0 + c1 ∧ sv c0 c1 c2 c3 c4 p = 1) ∨
    (c0 + c1 ≤ p ∧ p < c0 + c1 + c2 ∧ sv c0 c1 c2 c3 c4 p = 2) ∨
    (c0 + c1 + c2 ≤ p ∧ p < c0 + c1 + c2 + c3 ∧ sv c0 c1 c2 c3 c4 p = 3) ∨
    (c0 + c1 + c2 + c3 ≤ p ∧ p < c0 + c1 + c2 + c3 + c4 ∧ sv c0 c1 c2 c3 c4 p = 4) ∨
    (c0 + c1 + c2 + c3 + c4 ≤ p ∧ sv c0 c1 c2 c3 c4 p = 5) := by
  unfold sv
  split_ifs <;> omega

lemma sv0 (c0 c1 c2 c3 c4 p : ℕ) (h : p < c0) :
    sv c0 c1 c2 c3 c4 p = 0 := by
  have := sv_spec c0 c1 c2 c3 c4 p
  omega

lemma sv1 (c0 c1 c2 c3 c4 p : ℕ) (h1 : c0 ≤ p) (h2 : p < c0 + c1) :
    sv c0 c1 c2 c3 c4 p = 1 := by
  have := sv_spec c0 c1 c2 c3 c4 p
  omega

lemma sv2 (c0 c1 c2 c3 c4 p : ℕ) (h1 : c0 + c1 ≤ p) (h2 : p < c0 + c1 + c2) :
    sv c0 c1 c2 c3 c4 p = 2 := by
  have := sv_spec c0 c1 c2 c3 c4 p
  omega

lemma sv3 (c0 c1 c2 c3 c4 p : ℕ) (h1 : c0 + c1 + c2 ≤ p) (h2 : p < c0 + c1 + c2 + c3) :
    sv c0 c1 c2 c3 c4 p = 3 := by
  have := sv_spec c0 c1 c2 c3 c4 p
  omega

lemma sv4 (c0 c1 c2 c3 c4 p : ℕ) (h1 : c0 + c1 + c2 + c3 ≤ p) (h2 : p < c0 + c1 + c2 + c3 + c4) :
    sv c0 c1 c2 c3 c4 p = 4 := by
  have := sv_spec c0 c1 c2 c3 c4 p
  omega

lemma sv5 (c0 c1 c2 c3 c4 p : ℕ) (h1 : c0 + c1 + c2 + c3 + c4 ≤ p) :
    sv c0 c1 c2 c3 c4 p = 5 := by
  have := sv_spec c0 c1 c2 c3 c4 p
  omega

/-- The step arrangement with the given counts. -/
def st (N c0 c1 c2 c3 c4 : ℕ) : Fin N → Fin 6 := fun i =>
  ⟨sv c0 c1 c2 c3 c4 i.val, by
    have := sv_spec c0 c1 c2 c3 c4 i.val
    omega⟩

lemma st_val (N c0 c1 c2 c3 c4 : ℕ) (i : Fin N) :
    (st N c0 c1 c2 c3 c4 i).val = sv c0 c1 c2 c3 c4 i.val := rfl

/-- A present 0 is the sum mod 6 of two other entries. -/
def k0 (c0 c1 c2 c3 c4 c5 : ℕ) : Prop :=
  0 < c0 → (3 ≤ c0 ∨ (0 < c1 ∧ 0 < c5) ∨ (0 < c2 ∧ 0 < c4) ∨ 2 ≤ c3)

instance k0Dec (c0 c1 c2 c3 c4 c5 : ℕ) : Decidable (k0 c0 c1 c2 c3 c4 c5) := by
  unfold k0
  infer_instance

/-- A present 1 is the sum mod 6 of two other entries. -/
def k1 (c0 c1 c2 c3 c4 c5 : ℕ) : Prop :=
  0 < c1 → ((2 ≤ c1 ∧ 0 < c0) ∨ (0 < c2 ∧ 0 < c5) ∨ (0 < c3 ∧ 0 < c4))

instance k1Dec (c0 c1 c2 c3 c4 c5 : ℕ) : Decidable (k1 c0 c1 c2 c3 c4 c5) := by
  unfold k1
  infer_instance

/-- A present 2 is the sum mod 6 of two other entries. -/
def k2 (c0 c1 c2 c3 c4 c5 : ℕ) : Prop :=
  0 < c2 → ((2 ≤ c2 ∧ 0 < c0) ∨ 2 ≤ c1 ∨ (0 < c3 ∧ 0 < c5) ∨ 2 ≤ c4)

instance k2Dec (c0 c1 c2 c3 c4 c5 : ℕ) : Decidable (k2 c0 c1 c2 c3 c4 c5) := by
  unfold k2
  infer_instance

/-- A present 3 is the sum mod 6 of two other entries. -/
def k3 (c0 c1 c2 c3 c4 c5 : ℕ) : Prop :=
  0 < c3 → ((2 ≤ c3 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c2) ∨ (0 < c4 ∧ 0 < c5))

instance k3Dec (c0 c1 c2 c3 c4 c5 : ℕ) : Decidable (k3 c0 c1 c2 c3 c4 c5) := by
  unfold k3
  infer_instance

/-- A present 4 is the sum mod 6 of two other entries. -/
def k4 (c0 c1 c2 c3 c4 c5 : ℕ) : Prop :=
  0 < c4 → ((2 ≤ c4 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c3) ∨ 2 ≤ c2 ∨ 2 ≤ c5)

instance k4Dec (c0 c1 c2 c3 c4 c5 : ℕ) : Decidable (k4 c0 c1 c2 c3 c4 c5) := by
  unfold k4
  infer_instance

/-- A present 5 is the sum mod 6 of two other entries. -/
def k5 (c0 c1 c2 c3 c4 c5 : ℕ) : Prop :=
  0 < c5 → ((2 ≤ c5 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c4) ∨ (0 < c2 ∧ 0 < c3))

instance k5Dec (c0 c1 c2 c3 c4 c5 : ℕ) : Decidable (k5 c0 c1 c2 c3 c4 c5) := by
  unfold k5
  infer_instance

/-- The condition on the counts of 0, ..., 5. -/
def mc (c0 c1 c2 c3 c4 c5 : ℕ) : Prop :=
  k0 c0 c1 c2 c3 c4 c5 ∧ k1 c0 c1 c2 c3 c4 c5 ∧ k2 c0 c1 c2 c3 c4 c5 ∧ k3 c0 c1 c2 c3 c4 c5 ∧ k4 c0 c1 c2 c3 c4 c5 ∧ k5 c0 c1 c2 c3 c4 c5

instance mcDec (c0 c1 c2 c3 c4 c5 : ℕ) : Decidable (mc c0 c1 c2 c3 c4 c5) := by
  unfold mc
  infer_instance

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
def cnt {N : ℕ} (s : Fin N → Fin 6) (v : ℕ) : ℕ :=
  (Finset.univ.filter (fun j : Fin N => (s j).val < v)).card

lemma mono_iff {N : ℕ} (s : Fin N → Fin 6) (hs : ∀ i j : Fin N, i ≤ j → s i ≤ s j) (v : ℕ)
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

lemma cnt_mono {N : ℕ} (s : Fin N → Fin 6) (v w : ℕ) (h : v ≤ w) : cnt s v ≤ cnt s w := by
  unfold cnt
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  omega

lemma cnt_le {N : ℕ} (s : Fin N → Fin 6) (v : ℕ) : cnt s v ≤ N := by
  unfold cnt
  have h := Finset.card_filter_le Finset.univ (fun j : Fin N => (s j).val < v)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- A nondecreasing arrangement is the step arrangement of its counts. -/
lemma st_eq {N : ℕ} (s : Fin N → Fin 6) (hs : ∀ i j : Fin N, i ≤ j → s i ≤ s j) :
    st N (cnt s 1) (cnt s 2 - cnt s 1) (cnt s 3 - cnt s 2) (cnt s 4 - cnt s 3) (cnt s 5 - cnt s 4) = s := by
  funext i
  have h1 := mono_iff s hs 1 i
  have h2 := mono_iff s hs 2 i
  have h3 := mono_iff s hs 3 i
  have h4 := mono_iff s hs 4 i
  have h5 := mono_iff s hs 5 i
  have m1 := cnt_mono s 1 2 (by norm_num)
  have m2 := cnt_mono s 2 3 (by norm_num)
  have m3 := cnt_mono s 3 4 (by norm_num)
  have m4 := cnt_mono s 4 5 (by norm_num)
  have hlt := (s i).is_lt
  apply Fin.ext
  rw [st_val]
  have := sv_spec (cnt s 1) (cnt s 2 - cnt s 1) (cnt s 3 - cnt s 2) (cnt s 4 - cnt s 3) (cnt s 5 - cnt s 4) i.val
  omega

lemma st_mono (N c0 c1 c2 c3 c4 : ℕ) :
    ∀ i j : Fin N, i ≤ j → st N c0 c1 c2 c3 c4 i ≤ st N c0 c1 c2 c3 c4 j := by
  intro i j hij
  rw [Fin.le_iff_val_le_val] at hij ⊢
  rw [st_val, st_val]
  have := sv_spec c0 c1 c2 c3 c4 i.val
  have := sv_spec c0 c1 c2 c3 c4 j.val
  omega

lemma cnt_st_aux (N c0 c1 c2 c3 c4 v t : ℕ) (ht : t ≤ N)
    (h : ∀ j : Fin N, (st N c0 c1 c2 c3 c4 j).val < v ↔ j.val < t) :
    cnt (st N c0 c1 c2 c3 c4) v = t := by
  unfold cnt
  rw [Finset.filter_congr (fun j _ => h j)]
  exact card_lt N t ht

lemma card_st (N c0 c1 c2 c3 c4 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 ≤ N) :
    cnt (st N c0 c1 c2 c3 c4) 1 = c0 ∧
    cnt (st N c0 c1 c2 c3 c4) 2 = c0 + c1 ∧
    cnt (st N c0 c1 c2 c3 c4) 3 = c0 + c1 + c2 ∧
    cnt (st N c0 c1 c2 c3 c4) 4 = c0 + c1 + c2 + c3 ∧
    cnt (st N c0 c1 c2 c3 c4) 5 = c0 + c1 + c2 + c3 + c4 := by
  refine ⟨cnt_st_aux N c0 c1 c2 c3 c4 1 (c0) (by omega) ?_,
    cnt_st_aux N c0 c1 c2 c3 c4 2 (c0 + c1) (by omega) ?_,
    cnt_st_aux N c0 c1 c2 c3 c4 3 (c0 + c1 + c2) (by omega) ?_,
    cnt_st_aux N c0 c1 c2 c3 c4 4 (c0 + c1 + c2 + c3) (by omega) ?_,
    cnt_st_aux N c0 c1 c2 c3 c4 5 (c0 + c1 + c2 + c3 + c4) (by omega) ?_⟩
  · intro j
    rw [st_val]
    have := sv_spec c0 c1 c2 c3 c4 j.val
    omega
  · intro j
    rw [st_val]
    have := sv_spec c0 c1 c2 c3 c4 j.val
    omega
  · intro j
    rw [st_val]
    have := sv_spec c0 c1 c2 c3 c4 j.val
    omega
  · intro j
    rw [st_val]
    have := sv_spec c0 c1 c2 c3 c4 j.val
    omega
  · intro j
    rw [st_val]
    have := sv_spec c0 c1 c2 c3 c4 j.val
    omega

/-- Position i of the step arrangement is the sum mod 6 of two others. -/
abbrev Wit (N c0 c1 c2 c3 c4 : ℕ) (i : Fin N) : Prop :=
  ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
    ((st N c0 c1 c2 c3 c4 i) : ℕ) =
      (((st N c0 c1 c2 c3 c4 j) : ℕ) + ((st N c0 c1 c2 c3 c4 k) : ℕ)) % 6

lemma P_at (N c0 c1 c2 c3 c4 : ℕ)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 c4 i) : ℕ) =
        (((st N c0 c1 c2 c3 c4 j) : ℕ) + ((st N c0 c1 c2 c3 c4 k) : ℕ)) % 6)
    (p : ℕ) (hp : p < N) :
    ∃ x y : ℕ, x < N ∧ y < N ∧ x ≠ p ∧ y ≠ p ∧ x ≠ y ∧
      sv c0 c1 c2 c3 c4 p = (sv c0 c1 c2 c3 c4 x + sv c0 c1 c2 c3 c4 y) % 6 := by
  obtain ⟨j, k, hj, hk, hjk, he⟩ := h ⟨p, hp⟩
  exact ⟨j.val, k.val, j.is_lt, k.is_lt, fun e => hj (Fin.ext e), fun e => hk (Fin.ext e),
    fun e => hjk (Fin.ext e), he⟩

set_option maxHeartbeats 1000000 in
lemma pm0 (N c0 c1 c2 c3 c4 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 ≤ N)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 c4 i) : ℕ) =
        (((st N c0 c1 c2 c3 c4 j) : ℕ) + ((st N c0 c1 c2 c3 c4 k) : ℕ)) % 6)
    (hp : 0 < c0) :
    3 ≤ c0 ∨ (0 < c1 ∧ 0 < N - (c0 + c1 + c2 + c3 + c4)) ∨ (0 < c2 ∧ 0 < c4) ∨ 2 ≤ c3 := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N c0 c1 c2 c3 c4 h (0) (by omega)
  have e1 := sv0 c0 c1 c2 c3 c4 (0) (by omega)
  have sx := sv_spec c0 c1 c2 c3 c4 x
  have sy := sv_spec c0 c1 c2 c3 c4 y
  omega

set_option maxHeartbeats 1000000 in
lemma pm1 (N c0 c1 c2 c3 c4 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 ≤ N)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 c4 i) : ℕ) =
        (((st N c0 c1 c2 c3 c4 j) : ℕ) + ((st N c0 c1 c2 c3 c4 k) : ℕ)) % 6)
    (hp : 0 < c1) :
    (2 ≤ c1 ∧ 0 < c0) ∨ (0 < c2 ∧ 0 < N - (c0 + c1 + c2 + c3 + c4)) ∨ (0 < c3 ∧ 0 < c4) := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N c0 c1 c2 c3 c4 h (c0) (by omega)
  have e1 := sv1 c0 c1 c2 c3 c4 (c0) (by omega) (by omega)
  have sx := sv_spec c0 c1 c2 c3 c4 x
  have sy := sv_spec c0 c1 c2 c3 c4 y
  omega

set_option maxHeartbeats 1000000 in
lemma pm2 (N c0 c1 c2 c3 c4 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 ≤ N)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 c4 i) : ℕ) =
        (((st N c0 c1 c2 c3 c4 j) : ℕ) + ((st N c0 c1 c2 c3 c4 k) : ℕ)) % 6)
    (hp : 0 < c2) :
    (2 ≤ c2 ∧ 0 < c0) ∨ 2 ≤ c1 ∨ (0 < c3 ∧ 0 < N - (c0 + c1 + c2 + c3 + c4)) ∨ 2 ≤ c4 := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N c0 c1 c2 c3 c4 h (c0 + c1) (by omega)
  have e1 := sv2 c0 c1 c2 c3 c4 (c0 + c1) (by omega) (by omega)
  have sx := sv_spec c0 c1 c2 c3 c4 x
  have sy := sv_spec c0 c1 c2 c3 c4 y
  omega

set_option maxHeartbeats 1000000 in
lemma pm3 (N c0 c1 c2 c3 c4 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 ≤ N)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 c4 i) : ℕ) =
        (((st N c0 c1 c2 c3 c4 j) : ℕ) + ((st N c0 c1 c2 c3 c4 k) : ℕ)) % 6)
    (hp : 0 < c3) :
    (2 ≤ c3 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c2) ∨ (0 < c4 ∧ 0 < N - (c0 + c1 + c2 + c3 + c4)) := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N c0 c1 c2 c3 c4 h (c0 + c1 + c2) (by omega)
  have e1 := sv3 c0 c1 c2 c3 c4 (c0 + c1 + c2) (by omega) (by omega)
  have sx := sv_spec c0 c1 c2 c3 c4 x
  have sy := sv_spec c0 c1 c2 c3 c4 y
  omega

set_option maxHeartbeats 1000000 in
lemma pm4 (N c0 c1 c2 c3 c4 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 ≤ N)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 c4 i) : ℕ) =
        (((st N c0 c1 c2 c3 c4 j) : ℕ) + ((st N c0 c1 c2 c3 c4 k) : ℕ)) % 6)
    (hp : 0 < c4) :
    (2 ≤ c4 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c3) ∨ 2 ≤ c2 ∨ 2 ≤ N - (c0 + c1 + c2 + c3 + c4) := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N c0 c1 c2 c3 c4 h (c0 + c1 + c2 + c3) (by omega)
  have e1 := sv4 c0 c1 c2 c3 c4 (c0 + c1 + c2 + c3) (by omega) (by omega)
  have sx := sv_spec c0 c1 c2 c3 c4 x
  have sy := sv_spec c0 c1 c2 c3 c4 y
  omega

set_option maxHeartbeats 1000000 in
lemma pm5 (N c0 c1 c2 c3 c4 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 ≤ N)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 c4 i) : ℕ) =
        (((st N c0 c1 c2 c3 c4 j) : ℕ) + ((st N c0 c1 c2 c3 c4 k) : ℕ)) % 6)
    (hp : 0 < N - (c0 + c1 + c2 + c3 + c4)) :
    (2 ≤ N - (c0 + c1 + c2 + c3 + c4) ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c4) ∨ (0 < c2 ∧ 0 < c3) := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N c0 c1 c2 c3 c4 h (c0 + c1 + c2 + c3 + c4) (by omega)
  have e1 := sv5 c0 c1 c2 c3 c4 (c0 + c1 + c2 + c3 + c4) (by omega)
  have sx := sv_spec c0 c1 c2 c3 c4 x
  have sy := sv_spec c0 c1 c2 c3 c4 y
  omega

lemma P_imp_mc (N c0 c1 c2 c3 c4 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 ≤ N)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 c4 i) : ℕ) =
        (((st N c0 c1 c2 c3 c4 j) : ℕ) + ((st N c0 c1 c2 c3 c4 k) : ℕ)) % 6) :
    mc c0 c1 c2 c3 c4 (N - (c0 + c1 + c2 + c3 + c4)) := by
  unfold mc k0 k1 k2 k3 k4 k5
  exact ⟨fun hp => pm0 N c0 c1 c2 c3 c4 hle h hp,
    fun hp => pm1 N c0 c1 c2 c3 c4 hle h hp,
    fun hp => pm2 N c0 c1 c2 c3 c4 hle h hp,
    fun hp => pm3 N c0 c1 c2 c3 c4 hle h hp,
    fun hp => pm4 N c0 c1 c2 c3 c4 hle h hp,
    fun hp => pm5 N c0 c1 c2 c3 c4 hle h hp⟩

lemma wit (N c0 c1 c2 c3 c4 : ℕ) (i : Fin N) (p q : ℕ) (hp : p < N) (hq : q < N)
    (hpi : p ≠ i.val) (hqi : q ≠ i.val) (hpq : p ≠ q)
    (hv : sv c0 c1 c2 c3 c4 i.val = (sv c0 c1 c2 c3 c4 p + sv c0 c1 c2 c3 c4 q) % 6) :
    Wit N c0 c1 c2 c3 c4 i :=
  ⟨⟨p, hp⟩, ⟨q, hq⟩, fun e => hpi (congrArg Fin.val e), fun e => hqi (congrArg Fin.val e),
    fun e => hpq (congrArg Fin.val e), hv⟩

lemma blk0 (N c0 c1 c2 c3 c4 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 ≤ N) (i : Fin N)
    (b1 : i.val < c0)
    (hk : 3 ≤ c0 ∨ (0 < c1 ∧ 0 < N - (c0 + c1 + c2 + c3 + c4)) ∨ (0 < c2 ∧ 0 < c4) ∨ 2 ≤ c3) :
    Wit N c0 c1 c2 c3 c4 i := by
  have hi := i.is_lt
  have e1 := sv0 c0 c1 c2 c3 c4 (i.val) (by omega)
  rcases hk with h | h | h | h
  · rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ 2 ≤ i.val) with h0 | h0 | h0
    · exact wit N c0 c1 c2 c3 c4 i (1) (2) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 (1) (by omega)
          have e3 := sv0 c0 c1 c2 c3 c4 (2) (by omega)
          omega)
    · exact wit N c0 c1 c2 c3 c4 i (0) (2) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 (0) (by omega)
          have e3 := sv0 c0 c1 c2 c3 c4 (2) (by omega)
          omega)
    · exact wit N c0 c1 c2 c3 c4 i (0) (1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 (0) (by omega)
          have e3 := sv0 c0 c1 c2 c3 c4 (1) (by omega)
          omega)
  · exact wit N c0 c1 c2 c3 c4 i (c0) (c0 + c1 + c2 + c3 + c4) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv1 c0 c1 c2 c3 c4 (c0) (by omega) (by omega)
        have e3 := sv5 c0 c1 c2 c3 c4 (c0 + c1 + c2 + c3 + c4) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 i (c0 + c1) (c0 + c1 + c2 + c3) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv2 c0 c1 c2 c3 c4 (c0 + c1) (by omega) (by omega)
        have e3 := sv4 c0 c1 c2 c3 c4 (c0 + c1 + c2 + c3) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 i (c0 + c1 + c2) (c0 + c1 + c2 + 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv3 c0 c1 c2 c3 c4 (c0 + c1 + c2) (by omega) (by omega)
        have e3 := sv3 c0 c1 c2 c3 c4 (c0 + c1 + c2 + 1) (by omega) (by omega)
        omega)

lemma blk1 (N c0 c1 c2 c3 c4 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 ≤ N) (i : Fin N)
    (b0 : c0 ≤ i.val) (b1 : i.val < c0 + c1)
    (hk : (2 ≤ c1 ∧ 0 < c0) ∨ (0 < c2 ∧ 0 < N - (c0 + c1 + c2 + c3 + c4)) ∨ (0 < c3 ∧ 0 < c4)) :
    Wit N c0 c1 c2 c3 c4 i := by
  have hi := i.is_lt
  have e1 := sv1 c0 c1 c2 c3 c4 (i.val) (by omega) (by omega)
  rcases hk with h | h | h
  · rcases (by omega : i.val = c0 ∨ c0 < i.val) with h0 | h0
    · exact wit N c0 c1 c2 c3 c4 i (0) (c0 + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 (0) (by omega)
          have e3 := sv1 c0 c1 c2 c3 c4 (c0 + 1) (by omega) (by omega)
          omega)
    · exact wit N c0 c1 c2 c3 c4 i (0) (c0) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 (0) (by omega)
          have e3 := sv1 c0 c1 c2 c3 c4 (c0) (by omega) (by omega)
          omega)
  · exact wit N c0 c1 c2 c3 c4 i (c0 + c1) (c0 + c1 + c2 + c3 + c4) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv2 c0 c1 c2 c3 c4 (c0 + c1) (by omega) (by omega)
        have e3 := sv5 c0 c1 c2 c3 c4 (c0 + c1 + c2 + c3 + c4) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 i (c0 + c1 + c2) (c0 + c1 + c2 + c3) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv3 c0 c1 c2 c3 c4 (c0 + c1 + c2) (by omega) (by omega)
        have e3 := sv4 c0 c1 c2 c3 c4 (c0 + c1 + c2 + c3) (by omega) (by omega)
        omega)

lemma blk2 (N c0 c1 c2 c3 c4 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 ≤ N) (i : Fin N)
    (b0 : c0 + c1 ≤ i.val) (b1 : i.val < c0 + c1 + c2)
    (hk : (2 ≤ c2 ∧ 0 < c0) ∨ 2 ≤ c1 ∨ (0 < c3 ∧ 0 < N - (c0 + c1 + c2 + c3 + c4)) ∨ 2 ≤ c4) :
    Wit N c0 c1 c2 c3 c4 i := by
  have hi := i.is_lt
  have e1 := sv2 c0 c1 c2 c3 c4 (i.val) (by omega) (by omega)
  rcases hk with h | h | h | h
  · rcases (by omega : i.val = c0 + c1 ∨ c0 + c1 < i.val) with h0 | h0
    · exact wit N c0 c1 c2 c3 c4 i (0) (c0 + c1 + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 (0) (by omega)
          have e3 := sv2 c0 c1 c2 c3 c4 (c0 + c1 + 1) (by omega) (by omega)
          omega)
    · exact wit N c0 c1 c2 c3 c4 i (0) (c0 + c1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 (0) (by omega)
          have e3 := sv2 c0 c1 c2 c3 c4 (c0 + c1) (by omega) (by omega)
          omega)
  · exact wit N c0 c1 c2 c3 c4 i (c0) (c0 + 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv1 c0 c1 c2 c3 c4 (c0) (by omega) (by omega)
        have e3 := sv1 c0 c1 c2 c3 c4 (c0 + 1) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 i (c0 + c1 + c2) (c0 + c1 + c2 + c3 + c4) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv3 c0 c1 c2 c3 c4 (c0 + c1 + c2) (by omega) (by omega)
        have e3 := sv5 c0 c1 c2 c3 c4 (c0 + c1 + c2 + c3 + c4) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 i (c0 + c1 + c2 + c3) (c0 + c1 + c2 + c3 + 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv4 c0 c1 c2 c3 c4 (c0 + c1 + c2 + c3) (by omega) (by omega)
        have e3 := sv4 c0 c1 c2 c3 c4 (c0 + c1 + c2 + c3 + 1) (by omega) (by omega)
        omega)

lemma blk3 (N c0 c1 c2 c3 c4 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 ≤ N) (i : Fin N)
    (b0 : c0 + c1 + c2 ≤ i.val) (b1 : i.val < c0 + c1 + c2 + c3)
    (hk : (2 ≤ c3 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c2) ∨ (0 < c4 ∧ 0 < N - (c0 + c1 + c2 + c3 + c4))) :
    Wit N c0 c1 c2 c3 c4 i := by
  have hi := i.is_lt
  have e1 := sv3 c0 c1 c2 c3 c4 (i.val) (by omega) (by omega)
  rcases hk with h | h | h
  · rcases (by omega : i.val = c0 + c1 + c2 ∨ c0 + c1 + c2 < i.val) with h0 | h0
    · exact wit N c0 c1 c2 c3 c4 i (0) (c0 + c1 + c2 + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 (0) (by omega)
          have e3 := sv3 c0 c1 c2 c3 c4 (c0 + c1 + c2 + 1) (by omega) (by omega)
          omega)
    · exact wit N c0 c1 c2 c3 c4 i (0) (c0 + c1 + c2) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 (0) (by omega)
          have e3 := sv3 c0 c1 c2 c3 c4 (c0 + c1 + c2) (by omega) (by omega)
          omega)
  · exact wit N c0 c1 c2 c3 c4 i (c0) (c0 + c1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv1 c0 c1 c2 c3 c4 (c0) (by omega) (by omega)
        have e3 := sv2 c0 c1 c2 c3 c4 (c0 + c1) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 i (c0 + c1 + c2 + c3) (c0 + c1 + c2 + c3 + c4) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv4 c0 c1 c2 c3 c4 (c0 + c1 + c2 + c3) (by omega) (by omega)
        have e3 := sv5 c0 c1 c2 c3 c4 (c0 + c1 + c2 + c3 + c4) (by omega)
        omega)

lemma blk4 (N c0 c1 c2 c3 c4 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 ≤ N) (i : Fin N)
    (b0 : c0 + c1 + c2 + c3 ≤ i.val) (b1 : i.val < c0 + c1 + c2 + c3 + c4)
    (hk : (2 ≤ c4 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c3) ∨ 2 ≤ c2 ∨ 2 ≤ N - (c0 + c1 + c2 + c3 + c4)) :
    Wit N c0 c1 c2 c3 c4 i := by
  have hi := i.is_lt
  have e1 := sv4 c0 c1 c2 c3 c4 (i.val) (by omega) (by omega)
  rcases hk with h | h | h | h
  · rcases (by omega : i.val = c0 + c1 + c2 + c3 ∨ c0 + c1 + c2 + c3 < i.val) with h0 | h0
    · exact wit N c0 c1 c2 c3 c4 i (0) (c0 + c1 + c2 + c3 + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 (0) (by omega)
          have e3 := sv4 c0 c1 c2 c3 c4 (c0 + c1 + c2 + c3 + 1) (by omega) (by omega)
          omega)
    · exact wit N c0 c1 c2 c3 c4 i (0) (c0 + c1 + c2 + c3) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 (0) (by omega)
          have e3 := sv4 c0 c1 c2 c3 c4 (c0 + c1 + c2 + c3) (by omega) (by omega)
          omega)
  · exact wit N c0 c1 c2 c3 c4 i (c0) (c0 + c1 + c2) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv1 c0 c1 c2 c3 c4 (c0) (by omega) (by omega)
        have e3 := sv3 c0 c1 c2 c3 c4 (c0 + c1 + c2) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 i (c0 + c1) (c0 + c1 + 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv2 c0 c1 c2 c3 c4 (c0 + c1) (by omega) (by omega)
        have e3 := sv2 c0 c1 c2 c3 c4 (c0 + c1 + 1) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 i (c0 + c1 + c2 + c3 + c4) (c0 + c1 + c2 + c3 + c4 + 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv5 c0 c1 c2 c3 c4 (c0 + c1 + c2 + c3 + c4) (by omega)
        have e3 := sv5 c0 c1 c2 c3 c4 (c0 + c1 + c2 + c3 + c4 + 1) (by omega)
        omega)

lemma blk5 (N c0 c1 c2 c3 c4 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 ≤ N) (i : Fin N)
    (b0 : c0 + c1 + c2 + c3 + c4 ≤ i.val)
    (hk : (2 ≤ N - (c0 + c1 + c2 + c3 + c4) ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c4) ∨ (0 < c2 ∧ 0 < c3)) :
    Wit N c0 c1 c2 c3 c4 i := by
  have hi := i.is_lt
  have e1 := sv5 c0 c1 c2 c3 c4 (i.val) (by omega)
  rcases hk with h | h | h
  · rcases (by omega : i.val = c0 + c1 + c2 + c3 + c4 ∨ c0 + c1 + c2 + c3 + c4 < i.val) with h0 | h0
    · exact wit N c0 c1 c2 c3 c4 i (0) (c0 + c1 + c2 + c3 + c4 + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 (0) (by omega)
          have e3 := sv5 c0 c1 c2 c3 c4 (c0 + c1 + c2 + c3 + c4 + 1) (by omega)
          omega)
    · exact wit N c0 c1 c2 c3 c4 i (0) (c0 + c1 + c2 + c3 + c4) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 (0) (by omega)
          have e3 := sv5 c0 c1 c2 c3 c4 (c0 + c1 + c2 + c3 + c4) (by omega)
          omega)
  · exact wit N c0 c1 c2 c3 c4 i (c0) (c0 + c1 + c2 + c3) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv1 c0 c1 c2 c3 c4 (c0) (by omega) (by omega)
        have e3 := sv4 c0 c1 c2 c3 c4 (c0 + c1 + c2 + c3) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 i (c0 + c1) (c0 + c1 + c2) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv2 c0 c1 c2 c3 c4 (c0 + c1) (by omega) (by omega)
        have e3 := sv3 c0 c1 c2 c3 c4 (c0 + c1 + c2) (by omega) (by omega)
        omega)

lemma mc_imp_P (N c0 c1 c2 c3 c4 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 ≤ N)
    (hc : mc c0 c1 c2 c3 c4 (N - (c0 + c1 + c2 + c3 + c4))) : ∀ i : Fin N, Wit N c0 c1 c2 c3 c4 i := by
  intro i
  have hi := i.is_lt
  unfold mc k0 k1 k2 k3 k4 k5 at hc
  obtain ⟨q0, q1, q2, q3, q4, q5⟩ := hc
  by_cases h1 : i.val < c0
  · exact blk0 N c0 c1 c2 c3 c4 hle i h1 (q0 (by omega))
  · by_cases h2 : i.val < c0 + c1
    · exact blk1 N c0 c1 c2 c3 c4 hle i (by omega) h2 (q1 (by omega))
    · by_cases h3 : i.val < c0 + c1 + c2
      · exact blk2 N c0 c1 c2 c3 c4 hle i (by omega) h3 (q2 (by omega))
      · by_cases h4 : i.val < c0 + c1 + c2 + c3
        · exact blk3 N c0 c1 c2 c3 c4 hle i (by omega) h4 (q3 (by omega))
        · by_cases h5 : i.val < c0 + c1 + c2 + c3 + c4
          · exact blk4 N c0 c1 c2 c3 c4 hle i (by omega) h5 (q4 (by omega))
          · exact blk5 N c0 c1 c2 c3 c4 hle i (by omega) (q5 (by omega))

section counting

variable (R : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
  [∀ x0 x1 x2 x3 x4 x5, Decidable (R x0 x1 x2 x3 x4 x5)]

/-- The count vectors of sum N satisfying R (the last count is N minus the others). -/
def V (N : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range (N + 1) ×ˢ
    Finset.range (N + 1) ×ˢ
    Finset.range (N + 1) ×ˢ
    Finset.range (N + 1) ×ˢ
    Finset.range (N + 1)).filter
    (fun c => c.1 + c.2.1 + c.2.2.1 + c.2.2.2.1 + c.2.2.2.2 ≤ N ∧
      R c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2 (N - (c.1 + c.2.1 + c.2.2.1 + c.2.2.2.1 + c.2.2.2.2)))

lemma mem_V (N c0 c1 c2 c3 c4 : ℕ) :
    (c0, c1, c2, c3, c4) ∈ V R N ↔
      c0 + c1 + c2 + c3 + c4 ≤ N ∧ R c0 c1 c2 c3 c4 (N - (c0 + c1 + c2 + c3 + c4)) := by
  simp only [V, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, h1, h2⟩

lemma V_split (Q : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    [∀ x0 x1 x2 x3 x4 x5, Decidable (Q x0 x1 x2 x3 x4 x5)] (N : ℕ) :
    (V R N).card = (V (fun x0 x1 x2 x3 x4 x5 => R x0 x1 x2 x3 x4 x5 ∧ Q x0 x1 x2 x3 x4 x5) N).card +
      (V (fun x0 x1 x2 x3 x4 x5 => R x0 x1 x2 x3 x4 x5 ∧ ¬ Q x0 x1 x2 x3 x4 x5) N).card := by
  have h := Finset.card_filter_add_card_filter_not (s := V R N)
    (fun c : ℕ × ℕ × ℕ × ℕ × ℕ =>
      Q c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2 (N - (c.1 + c.2.1 + c.2.2.1 + c.2.2.2.1 + c.2.2.2.2)))
  have e1 : (V R N).filter (fun c : ℕ × ℕ × ℕ × ℕ × ℕ =>
      Q c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2 (N - (c.1 + c.2.1 + c.2.2.1 + c.2.2.2.1 + c.2.2.2.2))) =
      V (fun x0 x1 x2 x3 x4 x5 => R x0 x1 x2 x3 x4 x5 ∧ Q x0 x1 x2 x3 x4 x5) N := by
    ext ⟨c0, c1, c2, c3, c4⟩
    simp only [Finset.mem_filter, mem_V]
    tauto
  have e2 : (V R N).filter (fun c : ℕ × ℕ × ℕ × ℕ × ℕ =>
      ¬ Q c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2 (N - (c.1 + c.2.1 + c.2.2.1 + c.2.2.2.1 + c.2.2.2.2))) =
      V (fun x0 x1 x2 x3 x4 x5 => R x0 x1 x2 x3 x4 x5 ∧ ¬ Q x0 x1 x2 x3 x4 x5) N := by
    ext ⟨c0, c1, c2, c3, c4⟩
    simp only [Finset.mem_filter, mem_V]
    tauto
  rw [e1, e2] at h
  omega

lemma shift0 (K : ℕ)
    (hR : ∀ c0 c1 c2 c3 c4 c5, K ≤ c0 → (R (c0 + 1) c1 c2 c3 c4 c5 ↔ R c0 c1 c2 c3 c4 c5)) (N : ℕ) :
    (V R (N + 1)).card + (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ c0 < K) N).card =
      (V R N).card + (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ c0 ≤ K) (N + 1)).card := by
  have A : (V R (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ c0 ≤ K) (N + 1)).card +
      (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ ¬ c0 ≤ K) (N + 1)).card :=
    V_split R (fun c0 _ _ _ _ _ => c0 ≤ K) (N + 1)
  have B : (V R N).card =
      (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ c0 < K) N).card +
      (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ ¬ c0 < K) N).card :=
    V_split R (fun c0 _ _ _ _ _ => c0 < K) N
  have C : (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ ¬ c0 ≤ K) (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ ¬ c0 < K) N).card := by
    apply Finset.card_nbij' (fun c => (c.1 - 1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2))
      (fun c => (c.1 + 1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2))
    · rintro ⟨c0, c1, c2, c3, c4⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have h1 : 1 ≤ c0 := by omega
      have e : N + 1 - (c0 + c1 + c2 + c3 + c4) = N - ((c0 - 1) + c1 + c2 + c3 + c4) := by omega
      rw [e] at hr
      have hr2 : R (c0 - 1 + 1) c1 c2 c3 c4 (N - ((c0 - 1) + c1 + c2 + c3 + c4)) := by
        rw [Nat.sub_add_cancel h1]
        exact hr
      exact (mem_V _ N (c0 - 1) c1 c2 c3 c4).2
        ⟨by omega, (hR (c0 - 1) c1 c2 c3 c4 _ (by omega)).1 hr2, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have e : N - (c0 + c1 + c2 + c3 + c4) = N + 1 - ((c0 + 1) + c1 + c2 + c3 + c4) := by omega
      rw [e] at hr
      exact (mem_V _ (N + 1) (c0 + 1) c1 c2 c3 c4).2
        ⟨by omega, (hR c0 c1 c2 c3 c4 _ (by omega)).2 hr, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      show (c0 - 1 + 1, c1, c2, c3, c4) = (c0, c1, c2, c3, c4)
      rw [Nat.sub_add_cancel (show 1 ≤ c0 by omega)]
    · rintro ⟨c0, c1, c2, c3, c4⟩ h
      show (c0 + 1 - 1, c1, c2, c3, c4) = (c0, c1, c2, c3, c4)
      rw [Nat.add_sub_cancel]
  omega

lemma shift1 (K : ℕ)
    (hR : ∀ c0 c1 c2 c3 c4 c5, K ≤ c1 → (R c0 (c1 + 1) c2 c3 c4 c5 ↔ R c0 c1 c2 c3 c4 c5)) (N : ℕ) :
    (V R (N + 1)).card + (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ c1 < K) N).card =
      (V R N).card + (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ c1 ≤ K) (N + 1)).card := by
  have A : (V R (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ c1 ≤ K) (N + 1)).card +
      (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ ¬ c1 ≤ K) (N + 1)).card :=
    V_split R (fun _ c1 _ _ _ _ => c1 ≤ K) (N + 1)
  have B : (V R N).card =
      (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ c1 < K) N).card +
      (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ ¬ c1 < K) N).card :=
    V_split R (fun _ c1 _ _ _ _ => c1 < K) N
  have C : (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ ¬ c1 ≤ K) (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ ¬ c1 < K) N).card := by
    apply Finset.card_nbij' (fun c => (c.1, c.2.1 - 1, c.2.2.1, c.2.2.2.1, c.2.2.2.2))
      (fun c => (c.1, c.2.1 + 1, c.2.2.1, c.2.2.2.1, c.2.2.2.2))
    · rintro ⟨c0, c1, c2, c3, c4⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have h1 : 1 ≤ c1 := by omega
      have e : N + 1 - (c0 + c1 + c2 + c3 + c4) = N - (c0 + (c1 - 1) + c2 + c3 + c4) := by omega
      rw [e] at hr
      have hr2 : R c0 (c1 - 1 + 1) c2 c3 c4 (N - (c0 + (c1 - 1) + c2 + c3 + c4)) := by
        rw [Nat.sub_add_cancel h1]
        exact hr
      exact (mem_V _ N c0 (c1 - 1) c2 c3 c4).2
        ⟨by omega, (hR c0 (c1 - 1) c2 c3 c4 _ (by omega)).1 hr2, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have e : N - (c0 + c1 + c2 + c3 + c4) = N + 1 - (c0 + (c1 + 1) + c2 + c3 + c4) := by omega
      rw [e] at hr
      exact (mem_V _ (N + 1) c0 (c1 + 1) c2 c3 c4).2
        ⟨by omega, (hR c0 c1 c2 c3 c4 _ (by omega)).2 hr, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      show (c0, c1 - 1 + 1, c2, c3, c4) = (c0, c1, c2, c3, c4)
      rw [Nat.sub_add_cancel (show 1 ≤ c1 by omega)]
    · rintro ⟨c0, c1, c2, c3, c4⟩ h
      show (c0, c1 + 1 - 1, c2, c3, c4) = (c0, c1, c2, c3, c4)
      rw [Nat.add_sub_cancel]
  omega

lemma shift2 (K : ℕ)
    (hR : ∀ c0 c1 c2 c3 c4 c5, K ≤ c2 → (R c0 c1 (c2 + 1) c3 c4 c5 ↔ R c0 c1 c2 c3 c4 c5)) (N : ℕ) :
    (V R (N + 1)).card + (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ c2 < K) N).card =
      (V R N).card + (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ c2 ≤ K) (N + 1)).card := by
  have A : (V R (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ c2 ≤ K) (N + 1)).card +
      (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ ¬ c2 ≤ K) (N + 1)).card :=
    V_split R (fun _ _ c2 _ _ _ => c2 ≤ K) (N + 1)
  have B : (V R N).card =
      (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ c2 < K) N).card +
      (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ ¬ c2 < K) N).card :=
    V_split R (fun _ _ c2 _ _ _ => c2 < K) N
  have C : (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ ¬ c2 ≤ K) (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ ¬ c2 < K) N).card := by
    apply Finset.card_nbij' (fun c => (c.1, c.2.1, c.2.2.1 - 1, c.2.2.2.1, c.2.2.2.2))
      (fun c => (c.1, c.2.1, c.2.2.1 + 1, c.2.2.2.1, c.2.2.2.2))
    · rintro ⟨c0, c1, c2, c3, c4⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have h1 : 1 ≤ c2 := by omega
      have e : N + 1 - (c0 + c1 + c2 + c3 + c4) = N - (c0 + c1 + (c2 - 1) + c3 + c4) := by omega
      rw [e] at hr
      have hr2 : R c0 c1 (c2 - 1 + 1) c3 c4 (N - (c0 + c1 + (c2 - 1) + c3 + c4)) := by
        rw [Nat.sub_add_cancel h1]
        exact hr
      exact (mem_V _ N c0 c1 (c2 - 1) c3 c4).2
        ⟨by omega, (hR c0 c1 (c2 - 1) c3 c4 _ (by omega)).1 hr2, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have e : N - (c0 + c1 + c2 + c3 + c4) = N + 1 - (c0 + c1 + (c2 + 1) + c3 + c4) := by omega
      rw [e] at hr
      exact (mem_V _ (N + 1) c0 c1 (c2 + 1) c3 c4).2
        ⟨by omega, (hR c0 c1 c2 c3 c4 _ (by omega)).2 hr, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      show (c0, c1, c2 - 1 + 1, c3, c4) = (c0, c1, c2, c3, c4)
      rw [Nat.sub_add_cancel (show 1 ≤ c2 by omega)]
    · rintro ⟨c0, c1, c2, c3, c4⟩ h
      show (c0, c1, c2 + 1 - 1, c3, c4) = (c0, c1, c2, c3, c4)
      rw [Nat.add_sub_cancel]
  omega

lemma shift3 (K : ℕ)
    (hR : ∀ c0 c1 c2 c3 c4 c5, K ≤ c3 → (R c0 c1 c2 (c3 + 1) c4 c5 ↔ R c0 c1 c2 c3 c4 c5)) (N : ℕ) :
    (V R (N + 1)).card + (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ c3 < K) N).card =
      (V R N).card + (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ c3 ≤ K) (N + 1)).card := by
  have A : (V R (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ c3 ≤ K) (N + 1)).card +
      (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ ¬ c3 ≤ K) (N + 1)).card :=
    V_split R (fun _ _ _ c3 _ _ => c3 ≤ K) (N + 1)
  have B : (V R N).card =
      (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ c3 < K) N).card +
      (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ ¬ c3 < K) N).card :=
    V_split R (fun _ _ _ c3 _ _ => c3 < K) N
  have C : (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ ¬ c3 ≤ K) (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ ¬ c3 < K) N).card := by
    apply Finset.card_nbij' (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.1 - 1, c.2.2.2.2))
      (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.1 + 1, c.2.2.2.2))
    · rintro ⟨c0, c1, c2, c3, c4⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have h1 : 1 ≤ c3 := by omega
      have e : N + 1 - (c0 + c1 + c2 + c3 + c4) = N - (c0 + c1 + c2 + (c3 - 1) + c4) := by omega
      rw [e] at hr
      have hr2 : R c0 c1 c2 (c3 - 1 + 1) c4 (N - (c0 + c1 + c2 + (c3 - 1) + c4)) := by
        rw [Nat.sub_add_cancel h1]
        exact hr
      exact (mem_V _ N c0 c1 c2 (c3 - 1) c4).2
        ⟨by omega, (hR c0 c1 c2 (c3 - 1) c4 _ (by omega)).1 hr2, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have e : N - (c0 + c1 + c2 + c3 + c4) = N + 1 - (c0 + c1 + c2 + (c3 + 1) + c4) := by omega
      rw [e] at hr
      exact (mem_V _ (N + 1) c0 c1 c2 (c3 + 1) c4).2
        ⟨by omega, (hR c0 c1 c2 c3 c4 _ (by omega)).2 hr, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      show (c0, c1, c2, c3 - 1 + 1, c4) = (c0, c1, c2, c3, c4)
      rw [Nat.sub_add_cancel (show 1 ≤ c3 by omega)]
    · rintro ⟨c0, c1, c2, c3, c4⟩ h
      show (c0, c1, c2, c3 + 1 - 1, c4) = (c0, c1, c2, c3, c4)
      rw [Nat.add_sub_cancel]
  omega

lemma shift4 (K : ℕ)
    (hR : ∀ c0 c1 c2 c3 c4 c5, K ≤ c4 → (R c0 c1 c2 c3 (c4 + 1) c5 ↔ R c0 c1 c2 c3 c4 c5)) (N : ℕ) :
    (V R (N + 1)).card + (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ c4 < K) N).card =
      (V R N).card + (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ c4 ≤ K) (N + 1)).card := by
  have A : (V R (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ c4 ≤ K) (N + 1)).card +
      (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ ¬ c4 ≤ K) (N + 1)).card :=
    V_split R (fun _ _ _ _ c4 _ => c4 ≤ K) (N + 1)
  have B : (V R N).card =
      (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ c4 < K) N).card +
      (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ ¬ c4 < K) N).card :=
    V_split R (fun _ _ _ _ c4 _ => c4 < K) N
  have C : (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ ¬ c4 ≤ K) (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ ¬ c4 < K) N).card := by
    apply Finset.card_nbij' (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2 - 1))
      (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2 + 1))
    · rintro ⟨c0, c1, c2, c3, c4⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have h1 : 1 ≤ c4 := by omega
      have e : N + 1 - (c0 + c1 + c2 + c3 + c4) = N - (c0 + c1 + c2 + c3 + (c4 - 1)) := by omega
      rw [e] at hr
      have hr2 : R c0 c1 c2 c3 (c4 - 1 + 1) (N - (c0 + c1 + c2 + c3 + (c4 - 1))) := by
        rw [Nat.sub_add_cancel h1]
        exact hr
      exact (mem_V _ N c0 c1 c2 c3 (c4 - 1)).2
        ⟨by omega, (hR c0 c1 c2 c3 (c4 - 1) _ (by omega)).1 hr2, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have e : N - (c0 + c1 + c2 + c3 + c4) = N + 1 - (c0 + c1 + c2 + c3 + (c4 + 1)) := by omega
      rw [e] at hr
      exact (mem_V _ (N + 1) c0 c1 c2 c3 (c4 + 1)).2
        ⟨by omega, (hR c0 c1 c2 c3 c4 _ (by omega)).2 hr, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      show (c0, c1, c2, c3, c4 - 1 + 1) = (c0, c1, c2, c3, c4)
      rw [Nat.sub_add_cancel (show 1 ≤ c4 by omega)]
    · rintro ⟨c0, c1, c2, c3, c4⟩ h
      show (c0, c1, c2, c3, c4 + 1 - 1) = (c0, c1, c2, c3, c4)
      rw [Nat.add_sub_cancel]
  omega

lemma shift5 (K : ℕ)
    (hR : ∀ c0 c1 c2 c3 c4 c5, K ≤ c5 → (R c0 c1 c2 c3 c4 (c5 + 1) ↔ R c0 c1 c2 c3 c4 c5)) (N : ℕ) :
    (V R (N + 1)).card + (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ c5 < K) N).card =
      (V R N).card + (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ c5 ≤ K) (N + 1)).card := by
  have A : (V R (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ c5 ≤ K) (N + 1)).card +
      (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ ¬ c5 ≤ K) (N + 1)).card :=
    V_split R (fun _ _ _ _ _ c5 => c5 ≤ K) (N + 1)
  have B : (V R N).card =
      (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ c5 < K) N).card +
      (V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ ¬ c5 < K) N).card :=
    V_split R (fun _ _ _ _ _ c5 => c5 < K) N
  have C : V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ ¬ c5 ≤ K) (N + 1) =
      V (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ ¬ c5 < K) N := by
    ext ⟨c0, c1, c2, c3, c4⟩
    rw [mem_V, mem_V]
    constructor
    · rintro ⟨hle, hr, hk⟩
      have e : N + 1 - (c0 + c1 + c2 + c3 + c4) = N - (c0 + c1 + c2 + c3 + c4) + 1 := by omega
      rw [e] at hr
      exact ⟨by omega, (hR c0 c1 c2 c3 c4 _ (by omega)).1 hr, by omega⟩
    · rintro ⟨hle, hr, hk⟩
      have e : N + 1 - (c0 + c1 + c2 + c3 + c4) = N - (c0 + c1 + c2 + c3 + c4) + 1 := by omega
      rw [e]
      exact ⟨by omega, (hR c0 c1 c2 c3 c4 _ (by omega)).2 hr, by omega⟩
  rw [C] at A
  omega

/-- No vector of large sum when every coordinate is bounded. -/
lemma bdd (b0 b1 b2 b3 b4 b5 : ℕ)
    (hb : ∀ c0 c1 c2 c3 c4 c5, R c0 c1 c2 c3 c4 c5 →
      c0 ≤ b0 ∧ c1 ≤ b1 ∧ c2 ≤ b2 ∧ c3 ≤ b3 ∧ c4 ≤ b4 ∧ c5 ≤ b5)
    (N : ℕ) (hN : b0 + b1 + b2 + b3 + b4 + b5 < N) : (V R N).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro ⟨c0, c1, c2, c3, c4⟩ h
  rw [mem_V] at h
  have := hb _ _ _ _ _ _ h.2
  omega

lemma lev5 (b0 b1 b2 b3 b4 : ℕ)
    (hb : ∀ c0 c1 c2 c3 c4 c5, R c0 c1 c2 c3 c4 c5 → c0 ≤ b0 ∧ c1 ≤ b1 ∧ c2 ≤ b2 ∧ c3 ≤ b3 ∧ c4 ≤ b4)
    (h5 : ∀ c0 c1 c2 c3 c4 c5, 2 ≤ c5 → (R c0 c1 c2 c3 c4 (c5 + 1) ↔ R c0 c1 c2 c3 c4 c5))
    (N : ℕ) (hN : b0 + b1 + b2 + b3 + b4 + 2 ≤ N) :
    (V R (N + 1)).card =
      (V R N).card := by
  have s0 := shift5 R 2 h5 N
  have z1 := bdd (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ c5 ≤ 2) b0 b1 b2 b3 b4 2
    (fun c0 c1 c2 c3 c4 c5 h => by
      have := hb _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (N + 1) (by omega)
  have z2 := bdd (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ c5 < 2) b0 b1 b2 b3 b4 1
    (fun c0 c1 c2 c3 c4 c5 h => by
      have := hb _ _ _ _ _ _ h.1
      have := h.2
      omega)
    N (by omega)
  omega

lemma lev4 (b0 b1 b2 b3 : ℕ)
    (hb : ∀ c0 c1 c2 c3 c4 c5, R c0 c1 c2 c3 c4 c5 → c0 ≤ b0 ∧ c1 ≤ b1 ∧ c2 ≤ b2 ∧ c3 ≤ b3)
    (h4 : ∀ c0 c1 c2 c3 c4 c5, 2 ≤ c4 → (R c0 c1 c2 c3 (c4 + 1) c5 ↔ R c0 c1 c2 c3 c4 c5))
    (h5 : ∀ c0 c1 c2 c3 c4 c5, 2 ≤ c5 → (R c0 c1 c2 c3 c4 (c5 + 1) ↔ R c0 c1 c2 c3 c4 c5))
    (N : ℕ) (hN : b0 + b1 + b2 + b3 + 3 ≤ N) :
    (V R (N + 2)).card + (V R N).card =
      2 * (V R (N + 1)).card := by
  have s0 := shift4 R 2 h4 N
  have s1 := shift4 R 2 h4 (N + 1)
  have z1 := lev5 (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ c4 ≤ 2) b0 b1 b2 b3 2
    (fun c0 c1 c2 c3 c4 c5 h => by
      have := hb _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 h => and_congr_left' (h5 c0 c1 c2 c3 c4 c5 h))
    (N + 1) (by omega)
  have z2 := lev5 (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ c4 < 2) b0 b1 b2 b3 1
    (fun c0 c1 c2 c3 c4 c5 h => by
      have := hb _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 h => and_congr_left' (h5 c0 c1 c2 c3 c4 c5 h))
    N (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at s1 z1
  omega

lemma lev3 (b0 b1 b2 : ℕ)
    (hb : ∀ c0 c1 c2 c3 c4 c5, R c0 c1 c2 c3 c4 c5 → c0 ≤ b0 ∧ c1 ≤ b1 ∧ c2 ≤ b2)
    (h3 : ∀ c0 c1 c2 c3 c4 c5, 2 ≤ c3 → (R c0 c1 c2 (c3 + 1) c4 c5 ↔ R c0 c1 c2 c3 c4 c5))
    (h4 : ∀ c0 c1 c2 c3 c4 c5, 2 ≤ c4 → (R c0 c1 c2 c3 (c4 + 1) c5 ↔ R c0 c1 c2 c3 c4 c5))
    (h5 : ∀ c0 c1 c2 c3 c4 c5, 2 ≤ c5 → (R c0 c1 c2 c3 c4 (c5 + 1) ↔ R c0 c1 c2 c3 c4 c5))
    (N : ℕ) (hN : b0 + b1 + b2 + 4 ≤ N) :
    (V R (N + 3)).card + 3 * (V R (N + 1)).card =
      3 * (V R (N + 2)).card + (V R N).card := by
  have s0 := shift3 R 2 h3 N
  have s1 := shift3 R 2 h3 (N + 1)
  have s2 := shift3 R 2 h3 (N + 2)
  have z1 := lev4 (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ c3 ≤ 2) b0 b1 b2 2
    (fun c0 c1 c2 c3 c4 c5 h => by
      have := hb _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 h => and_congr_left' (h4 c0 c1 c2 c3 c4 c5 h))
    (fun c0 c1 c2 c3 c4 c5 h => and_congr_left' (h5 c0 c1 c2 c3 c4 c5 h))
    (N + 1) (by omega)
  have z2 := lev4 (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ c3 < 2) b0 b1 b2 1
    (fun c0 c1 c2 c3 c4 c5 h => by
      have := hb _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 h => and_congr_left' (h4 c0 c1 c2 c3 c4 c5 h))
    (fun c0 c1 c2 c3 c4 c5 h => and_congr_left' (h5 c0 c1 c2 c3 c4 c5 h))
    N (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at s1 s2 z1
  omega

lemma lev2 (b0 b1 : ℕ)
    (hb : ∀ c0 c1 c2 c3 c4 c5, R c0 c1 c2 c3 c4 c5 → c0 ≤ b0 ∧ c1 ≤ b1)
    (h2 : ∀ c0 c1 c2 c3 c4 c5, 2 ≤ c2 → (R c0 c1 (c2 + 1) c3 c4 c5 ↔ R c0 c1 c2 c3 c4 c5))
    (h3 : ∀ c0 c1 c2 c3 c4 c5, 2 ≤ c3 → (R c0 c1 c2 (c3 + 1) c4 c5 ↔ R c0 c1 c2 c3 c4 c5))
    (h4 : ∀ c0 c1 c2 c3 c4 c5, 2 ≤ c4 → (R c0 c1 c2 c3 (c4 + 1) c5 ↔ R c0 c1 c2 c3 c4 c5))
    (h5 : ∀ c0 c1 c2 c3 c4 c5, 2 ≤ c5 → (R c0 c1 c2 c3 c4 (c5 + 1) ↔ R c0 c1 c2 c3 c4 c5))
    (N : ℕ) (hN : b0 + b1 + 5 ≤ N) :
    (V R (N + 4)).card + 6 * (V R (N + 2)).card + (V R N).card =
      4 * (V R (N + 3)).card + 4 * (V R (N + 1)).card := by
  have s0 := shift2 R 2 h2 N
  have s1 := shift2 R 2 h2 (N + 1)
  have s2 := shift2 R 2 h2 (N + 2)
  have s3 := shift2 R 2 h2 (N + 3)
  have z1 := lev3 (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ c2 ≤ 2) b0 b1 2
    (fun c0 c1 c2 c3 c4 c5 h => by
      have := hb _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 h => and_congr_left' (h3 c0 c1 c2 c3 c4 c5 h))
    (fun c0 c1 c2 c3 c4 c5 h => and_congr_left' (h4 c0 c1 c2 c3 c4 c5 h))
    (fun c0 c1 c2 c3 c4 c5 h => and_congr_left' (h5 c0 c1 c2 c3 c4 c5 h))
    (N + 1) (by omega)
  have z2 := lev3 (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ c2 < 2) b0 b1 1
    (fun c0 c1 c2 c3 c4 c5 h => by
      have := hb _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 h => and_congr_left' (h3 c0 c1 c2 c3 c4 c5 h))
    (fun c0 c1 c2 c3 c4 c5 h => and_congr_left' (h4 c0 c1 c2 c3 c4 c5 h))
    (fun c0 c1 c2 c3 c4 c5 h => and_congr_left' (h5 c0 c1 c2 c3 c4 c5 h))
    N (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at s1 s2 s3 z1
  omega

lemma lev1 (b0 : ℕ)
    (hb : ∀ c0 c1 c2 c3 c4 c5, R c0 c1 c2 c3 c4 c5 → c0 ≤ b0)
    (h1 : ∀ c0 c1 c2 c3 c4 c5, 2 ≤ c1 → (R c0 (c1 + 1) c2 c3 c4 c5 ↔ R c0 c1 c2 c3 c4 c5))
    (h2 : ∀ c0 c1 c2 c3 c4 c5, 2 ≤ c2 → (R c0 c1 (c2 + 1) c3 c4 c5 ↔ R c0 c1 c2 c3 c4 c5))
    (h3 : ∀ c0 c1 c2 c3 c4 c5, 2 ≤ c3 → (R c0 c1 c2 (c3 + 1) c4 c5 ↔ R c0 c1 c2 c3 c4 c5))
    (h4 : ∀ c0 c1 c2 c3 c4 c5, 2 ≤ c4 → (R c0 c1 c2 c3 (c4 + 1) c5 ↔ R c0 c1 c2 c3 c4 c5))
    (h5 : ∀ c0 c1 c2 c3 c4 c5, 2 ≤ c5 → (R c0 c1 c2 c3 c4 (c5 + 1) ↔ R c0 c1 c2 c3 c4 c5))
    (N : ℕ) (hN : b0 + 6 ≤ N) :
    (V R (N + 5)).card + 10 * (V R (N + 3)).card + 5 * (V R (N + 1)).card =
      5 * (V R (N + 4)).card + 10 * (V R (N + 2)).card + (V R N).card := by
  have s0 := shift1 R 2 h1 N
  have s1 := shift1 R 2 h1 (N + 1)
  have s2 := shift1 R 2 h1 (N + 2)
  have s3 := shift1 R 2 h1 (N + 3)
  have s4 := shift1 R 2 h1 (N + 4)
  have z1 := lev2 (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ c1 ≤ 2) b0 2
    (fun c0 c1 c2 c3 c4 c5 h => by
      have := hb _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 h => and_congr_left' (h2 c0 c1 c2 c3 c4 c5 h))
    (fun c0 c1 c2 c3 c4 c5 h => and_congr_left' (h3 c0 c1 c2 c3 c4 c5 h))
    (fun c0 c1 c2 c3 c4 c5 h => and_congr_left' (h4 c0 c1 c2 c3 c4 c5 h))
    (fun c0 c1 c2 c3 c4 c5 h => and_congr_left' (h5 c0 c1 c2 c3 c4 c5 h))
    (N + 1) (by omega)
  have z2 := lev2 (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ c1 < 2) b0 1
    (fun c0 c1 c2 c3 c4 c5 h => by
      have := hb _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 h => and_congr_left' (h2 c0 c1 c2 c3 c4 c5 h))
    (fun c0 c1 c2 c3 c4 c5 h => and_congr_left' (h3 c0 c1 c2 c3 c4 c5 h))
    (fun c0 c1 c2 c3 c4 c5 h => and_congr_left' (h4 c0 c1 c2 c3 c4 c5 h))
    (fun c0 c1 c2 c3 c4 c5 h => and_congr_left' (h5 c0 c1 c2 c3 c4 c5 h))
    N (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at s1 s2 s3 s4 z1
  omega

lemma lev0
    (h0 : ∀ c0 c1 c2 c3 c4 c5, 3 ≤ c0 → (R (c0 + 1) c1 c2 c3 c4 c5 ↔ R c0 c1 c2 c3 c4 c5))
    (h1 : ∀ c0 c1 c2 c3 c4 c5, 2 ≤ c1 → (R c0 (c1 + 1) c2 c3 c4 c5 ↔ R c0 c1 c2 c3 c4 c5))
    (h2 : ∀ c0 c1 c2 c3 c4 c5, 2 ≤ c2 → (R c0 c1 (c2 + 1) c3 c4 c5 ↔ R c0 c1 c2 c3 c4 c5))
    (h3 : ∀ c0 c1 c2 c3 c4 c5, 2 ≤ c3 → (R c0 c1 c2 (c3 + 1) c4 c5 ↔ R c0 c1 c2 c3 c4 c5))
    (h4 : ∀ c0 c1 c2 c3 c4 c5, 2 ≤ c4 → (R c0 c1 c2 c3 (c4 + 1) c5 ↔ R c0 c1 c2 c3 c4 c5))
    (h5 : ∀ c0 c1 c2 c3 c4 c5, 2 ≤ c5 → (R c0 c1 c2 c3 c4 (c5 + 1) ↔ R c0 c1 c2 c3 c4 c5))
    (N : ℕ) (hN : 8 ≤ N) :
    (V R (N + 6)).card + 15 * (V R (N + 4)).card + 15 * (V R (N + 2)).card + (V R N).card =
      6 * (V R (N + 5)).card + 20 * (V R (N + 3)).card + 6 * (V R (N + 1)).card := by
  have s0 := shift0 R 3 h0 N
  have s1 := shift0 R 3 h0 (N + 1)
  have s2 := shift0 R 3 h0 (N + 2)
  have s3 := shift0 R 3 h0 (N + 3)
  have s4 := shift0 R 3 h0 (N + 4)
  have s5 := shift0 R 3 h0 (N + 5)
  have z1 := lev1 (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ c0 ≤ 3) 3
    (fun c0 c1 c2 c3 c4 c5 h => by
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 h => and_congr_left' (h1 c0 c1 c2 c3 c4 c5 h))
    (fun c0 c1 c2 c3 c4 c5 h => and_congr_left' (h2 c0 c1 c2 c3 c4 c5 h))
    (fun c0 c1 c2 c3 c4 c5 h => and_congr_left' (h3 c0 c1 c2 c3 c4 c5 h))
    (fun c0 c1 c2 c3 c4 c5 h => and_congr_left' (h4 c0 c1 c2 c3 c4 c5 h))
    (fun c0 c1 c2 c3 c4 c5 h => and_congr_left' (h5 c0 c1 c2 c3 c4 c5 h))
    (N + 1) (by omega)
  have z2 := lev1 (fun c0 c1 c2 c3 c4 c5 => R c0 c1 c2 c3 c4 c5 ∧ c0 < 3) 2
    (fun c0 c1 c2 c3 c4 c5 h => by
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 h => and_congr_left' (h1 c0 c1 c2 c3 c4 c5 h))
    (fun c0 c1 c2 c3 c4 c5 h => and_congr_left' (h2 c0 c1 c2 c3 c4 c5 h))
    (fun c0 c1 c2 c3 c4 c5 h => and_congr_left' (h3 c0 c1 c2 c3 c4 c5 h))
    (fun c0 c1 c2 c3 c4 c5 h => and_congr_left' (h4 c0 c1 c2 c3 c4 c5 h))
    (fun c0 c1 c2 c3 c4 c5 h => and_congr_left' (h5 c0 c1 c2 c3 c4 c5 h))
    N (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at s1 s2 s3 s4 s5 z1
  omega

/-- The same count vectors, listed without waste: each count runs only up to what is left. -/
def W (N : ℕ) : Finset (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
  Finset.filter
    (fun x : (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) =>
      R x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
        (N - (x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2)))
    (Finset.sigma (Finset.range (N + 1)) fun c0 =>
      Finset.sigma (Finset.range (N + 1 - (c0))) fun c1 =>
      Finset.sigma (Finset.range (N + 1 - (c0 + c1))) fun c2 =>
      Finset.sigma (Finset.range (N + 1 - (c0 + c1 + c2))) fun c3 =>
      Finset.range (N + 1 - (c0 + c1 + c2 + c3)) :
      Finset (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ))

lemma mem_W (N c0 c1 c2 c3 c4 : ℕ) :
    (⟨c0, c1, c2, c3, c4⟩ : Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) ∈ W R N ↔
      c0 + c1 + c2 + c3 + c4 ≤ N ∧ R c0 c1 c2 c3 c4 (N - (c0 + c1 + c2 + c3 + c4)) := by
  simp only [W, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range]
  constructor
  · rintro ⟨hb, h⟩
    exact ⟨by omega, h⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, h2⟩

lemma card_V_W (N : ℕ) : (V R N).card = (W R N).card := by
  refine Finset.card_nbij' (s := V R N) (t := W R N)
    (fun c : (ℕ × ℕ × ℕ × ℕ × ℕ) =>
      (⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2⟩ : Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ))
    (fun x : (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) =>
      ((x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2) : ℕ × ℕ × ℕ × ℕ × ℕ)) ?_ ?_ ?_ ?_
  · rintro ⟨c0, c1, c2, c3, c4⟩ h
    rw [Finset.mem_coe, mem_V] at h
    exact (mem_W R N c0 c1 c2 c3 c4).2 h
  · rintro ⟨c0, c1, c2, c3, c4⟩ h
    rw [Finset.mem_coe, mem_W] at h
    exact (mem_V R N c0 c1 c2 c3 c4).2 h
  · rintro ⟨c0, c1, c2, c3, c4⟩ _
    rfl
  · rintro ⟨c0, c1, c2, c3, c4⟩ _
    rfl

end counting

lemma inv0 : ∀ c0 c1 c2 c3 c4 c5, 3 ≤ c0 →
    (mc (c0 + 1) c1 c2 c3 c4 c5 ↔ mc c0 c1 c2 c3 c4 c5) := by
  intro c0 c1 c2 c3 c4 c5 h
  have e1 : 0 < c0 + 1 ↔ 0 < c0 := by omega
  have e2 : 3 ≤ c0 + 1 ↔ 3 ≤ c0 := by omega
  simp only [mc, k0, k1, k2, k3, k4, k5, e1, e2]

lemma inv1 : ∀ c0 c1 c2 c3 c4 c5, 2 ≤ c1 →
    (mc c0 (c1 + 1) c2 c3 c4 c5 ↔ mc c0 c1 c2 c3 c4 c5) := by
  intro c0 c1 c2 c3 c4 c5 h
  have e1 : 0 < c1 + 1 ↔ 0 < c1 := by omega
  have e2 : 2 ≤ c1 + 1 ↔ 2 ≤ c1 := by omega
  simp only [mc, k0, k1, k2, k3, k4, k5, e1, e2]

lemma inv2 : ∀ c0 c1 c2 c3 c4 c5, 2 ≤ c2 →
    (mc c0 c1 (c2 + 1) c3 c4 c5 ↔ mc c0 c1 c2 c3 c4 c5) := by
  intro c0 c1 c2 c3 c4 c5 h
  have e1 : 0 < c2 + 1 ↔ 0 < c2 := by omega
  have e2 : 2 ≤ c2 + 1 ↔ 2 ≤ c2 := by omega
  simp only [mc, k0, k1, k2, k3, k4, k5, e1, e2]

lemma inv3 : ∀ c0 c1 c2 c3 c4 c5, 2 ≤ c3 →
    (mc c0 c1 c2 (c3 + 1) c4 c5 ↔ mc c0 c1 c2 c3 c4 c5) := by
  intro c0 c1 c2 c3 c4 c5 h
  have e1 : 0 < c3 + 1 ↔ 0 < c3 := by omega
  have e2 : 2 ≤ c3 + 1 ↔ 2 ≤ c3 := by omega
  simp only [mc, k0, k1, k2, k3, k4, k5, e1, e2]

lemma inv4 : ∀ c0 c1 c2 c3 c4 c5, 2 ≤ c4 →
    (mc c0 c1 c2 c3 (c4 + 1) c5 ↔ mc c0 c1 c2 c3 c4 c5) := by
  intro c0 c1 c2 c3 c4 c5 h
  have e1 : 0 < c4 + 1 ↔ 0 < c4 := by omega
  have e2 : 2 ≤ c4 + 1 ↔ 2 ≤ c4 := by omega
  simp only [mc, k0, k1, k2, k3, k4, k5, e1, e2]

lemma inv5 : ∀ c0 c1 c2 c3 c4 c5, 2 ≤ c5 →
    (mc c0 c1 c2 c3 c4 (c5 + 1) ↔ mc c0 c1 c2 c3 c4 c5) := by
  intro c0 c1 c2 c3 c4 c5 h
  have e1 : 0 < c5 + 1 ↔ 0 < c5 := by omega
  have e2 : 2 ≤ c5 + 1 ↔ 2 ≤ c5 := by omega
  simp only [mc, k0, k1, k2, k3, k4, k5, e1, e2]

/-- The arrangements correspond to the count vectors satisfying `mc`. -/
lemma a_eq (n : ℕ) : a n = (V mc (n + 2)).card := by
  unfold a
  apply Finset.card_nbij'
    (fun s => (cnt s 1, cnt s 2 - cnt s 1, cnt s 3 - cnt s 2, cnt s 4 - cnt s 3, cnt s 5 - cnt s 4))
    (fun c => st (n + 2) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2)
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    obtain ⟨hm, hP⟩ := hs
    have he := st_eq s hm
    have m1 := cnt_mono s 1 2 (by norm_num)
    have m2 := cnt_mono s 2 3 (by norm_num)
    have m3 := cnt_mono s 3 4 (by norm_num)
    have m4 := cnt_mono s 4 5 (by norm_num)
    have mtop := cnt_le s 5
    have hle : cnt s 1 + (cnt s 2 - cnt s 1) + (cnt s 3 - cnt s 2) + (cnt s 4 - cnt s 3) + (cnt s 5 - cnt s 4) ≤
        n + 2 := by omega
    refine (mem_V mc (n + 2) (cnt s 1) (cnt s 2 - cnt s 1) (cnt s 3 - cnt s 2) (cnt s 4 - cnt s 3) (cnt s 5 - cnt s 4)).2 ⟨hle, ?_⟩
    apply P_imp_mc (n + 2) _ _ _ _ _ hle
    rw [he]
    exact hP
  · rintro ⟨c0, c1, c2, c3, c4⟩ hc
    rw [Finset.mem_coe, mem_V] at hc
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨st_mono _ _ _ _ _ _, mc_imp_P _ _ _ _ _ _ hc.1 hc.2⟩
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    exact st_eq s hs.1
  · rintro ⟨c0, c1, c2, c3, c4⟩ hc
    rw [Finset.mem_coe, mem_V] at hc
    obtain ⟨h1, h2, h3, h4, h5⟩ := card_st (n + 2) c0 c1 c2 c3 c4 hc.1
    show (cnt (st (n + 2) c0 c1 c2 c3 c4) 1,
      cnt (st (n + 2) c0 c1 c2 c3 c4) 2 - cnt (st (n + 2) c0 c1 c2 c3 c4) 1,
      cnt (st (n + 2) c0 c1 c2 c3 c4) 3 - cnt (st (n + 2) c0 c1 c2 c3 c4) 2,
      cnt (st (n + 2) c0 c1 c2 c3 c4) 4 - cnt (st (n + 2) c0 c1 c2 c3 c4) 3,
      cnt (st (n + 2) c0 c1 c2 c3 c4) 5 - cnt (st (n + 2) c0 c1 c2 c3 c4) 4) =
      (c0, c1, c2, c3, c4)
    rw [h1, h2, h3, h4, h5]
    have e1 : c0 + c1 - (c0) = c1 := by omega
    have e2 : c0 + c1 + c2 - (c0 + c1) = c2 := by omega
    have e3 : c0 + c1 + c2 + c3 - (c0 + c1 + c2) = c3 := by omega
    have e4 : c0 + c1 + c2 + c3 + c4 - (c0 + c1 + c2 + c3) = c4 := by omega
    rw [e1, e2, e3, e4]

lemma w2 : (W mc 2).card = 0 := by decide +kernel
lemma w3 : (W mc 3).card = 2 := by decide +kernel
lemma w4 : (W mc 4).card = 8 := by decide +kernel
lemma w5 : (W mc 5).card = 37 := by decide +kernel
lemma w6 : (W mc 6).card = 124 := by decide +kernel
lemma w7 : (W mc 7).card = 309 := by decide +kernel
lemma w8 : (W mc 8).card = 637 := by decide +kernel
lemma w9 : (W mc 9).card = 1163 := by decide +kernel
lemma w10 : (W mc 10).card = 1953 := by decide +kernel
lemma w11 : (W mc 11).card = 3085 := by decide +kernel
lemma w12 : (W mc 12).card = 4650 := by decide +kernel
lemma w13 : (W mc 13).card = 6753 := by decide +kernel

lemma a0 : a 0 = 0 := ((a_eq 0).trans (card_V_W mc (0 + 2))).trans w2
/-- Controls: the entry's first terms a(1), ..., a(11). -/
lemma a1 : a 1 = 2 := ((a_eq 1).trans (card_V_W mc (1 + 2))).trans w3
lemma a2 : a 2 = 8 := ((a_eq 2).trans (card_V_W mc (2 + 2))).trans w4
lemma a3 : a 3 = 37 := ((a_eq 3).trans (card_V_W mc (3 + 2))).trans w5
lemma a4 : a 4 = 124 := ((a_eq 4).trans (card_V_W mc (4 + 2))).trans w6
lemma a5 : a 5 = 309 := ((a_eq 5).trans (card_V_W mc (5 + 2))).trans w7
lemma a6 : a 6 = 637 := ((a_eq 6).trans (card_V_W mc (6 + 2))).trans w8
lemma a7 : a 7 = 1163 := ((a_eq 7).trans (card_V_W mc (7 + 2))).trans w9
lemma a8 : a 8 = 1953 := ((a_eq 8).trans (card_V_W mc (8 + 2))).trans w10
lemma a9 : a 9 = 3085 := ((a_eq 9).trans (card_V_W mc (9 + 2))).trans w11
lemma a10 : a 10 = 4650 := ((a_eq 10).trans (card_V_W mc (10 + 2))).trans w12
lemma a11 : a 11 = 6753 := ((a_eq 11).trans (card_V_W mc (11 + 2))).trans w13

lemma rec_big (k : ℕ) :
    a (k + 12) + 15 * a (k + 10) + 15 * a (k + 8) + a (k + 6) =
      6 * a (k + 11) + 20 * a (k + 9) + 6 * a (k + 7) := by
  have h := lev0 mc inv0 inv1 inv2 inv3 inv4 inv5 (k + 8) (by omega)
  have e0 := a_eq (k + 6)
  have e1 := a_eq (k + 7)
  have e2 := a_eq (k + 8)
  have e3 := a_eq (k + 9)
  have e4 := a_eq (k + 10)
  have e5 := a_eq (k + 11)
  have e6 := a_eq (k + 12)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h e0 e1 e2 e3 e4 e5 e6
  omega

lemma recur (n : ℕ) (hn : 8 < n) :
    (a n : ℤ) = 6 * a (n - 1) - 15 * a (n - 2) + 20 * a (n - 3) - 15 * a (n - 4) + 6 * a (n - 5) - a (n - 6) := by
  rcases Nat.lt_or_ge n 12 with h | h
  · interval_cases n <;> norm_num [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 12 := ⟨n - 12, by omega⟩
    rw [show k + 12 - 1 = k + 11 by omega, show k + 12 - 2 = k + 10 by omega, show k + 12 - 3 = k + 9 by omega, show k + 12 - 4 = k + 8 by omega, show k + 12 - 5 = k + 7 by omega, show k + 12 - 6 = k + 6 by omega]
    have := rec_big k
    omega

lemma gf : PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) ^ 6 : PowerSeries ℤ) =
    X * (2 - 4 * X + 19 * X ^ 2 - 18 * X ^ 3 - 10 * X ^ 4 + 11 * X ^ 5 + 5 * X ^ 6 - 4 * X ^ 7) := by
  have e : PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) ^ 6 : PowerSeries ℤ) =
      PowerSeries.mk (fun n => (a n : ℤ))
      - PowerSeries.mk (fun n => (a n : ℤ)) * C 6 * X ^ 1
      + PowerSeries.mk (fun n => (a n : ℤ)) * C 15 * X ^ 2
      - PowerSeries.mk (fun n => (a n : ℤ)) * C 20 * X ^ 3
      + PowerSeries.mk (fun n => (a n : ℤ)) * C 15 * X ^ 4
      - PowerSeries.mk (fun n => (a n : ℤ)) * C 6 * X ^ 5
      + PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 6 := by
    simp only [map_ofNat]
    ring
  have hN : (X * (2 - 4 * X + 19 * X ^ 2 - 18 * X ^ 3 - 10 * X ^ 4 + 11 * X ^ 5 + 5 * X ^ 6 - 4 * X ^ 7) :
      PowerSeries ℤ) =
      C 2 * X ^ 1 - C 4 * X ^ 2 + C 19 * X ^ 3 - C 18 * X ^ 4 - C 10 * X ^ 5 + C 11 * X ^ 6 + C 5 * X ^ 7 - C 4 * X ^ 8 := by
    simp only [map_one, map_ofNat]
    ring
  rw [e, hN]
  ext m
  simp only [map_add, map_sub, coeff_mul_X_pow', coeff_mk, coeff_C, coeff_mul_C]
  rcases Nat.lt_or_ge m 9 with hm | hm
  · interval_cases m <;> norm_num [a0, a1, a2, a3, a4, a5, a6, a7, a8]
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + 9 := ⟨m - 9, by omega⟩
    have r := recur (j + 9) (by omega)
    simp only [show 1 ≤ j + 9 by omega,
      show 2 ≤ j + 9 by omega,
      show 3 ≤ j + 9 by omega,
      show 4 ≤ j + 9 by omega,
      show 5 ≤ j + 9 by omega,
      show 6 ≤ j + 9 by omega,
      show 7 ≤ j + 9 by omega,
      show 8 ≤ j + 9 by omega,
      if_true,
      show j + 9 - 1 = j + 8 by omega,
      show j + 9 - 2 = j + 7 by omega,
      show j + 9 - 3 = j + 6 by omega,
      show j + 9 - 4 = j + 5 by omega,
      show j + 9 - 5 = j + 4 by omega,
      show j + 9 - 6 = j + 3 by omega,
      show j + 9 - 7 = j + 2 by omega,
      show j + 9 - 8 = j + 1 by omega] at r ⊢
    simp
    linear_combination r

theorem sol : type_of% @OMA.S_oeis_a183908.main := ⟨gf, recur⟩

end OMA.P183908

theorem OMA.solution : type_of% @OMA.S_oeis_a183908.main := OMA.P183908.sol
