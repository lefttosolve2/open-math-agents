import OMAStatements.S_oeis_a183907
import Mathlib

/-!
# A183907: nondecreasing arrangements of n+2 numbers in 0..4, each the sum mod 5 of two others

Write N = n + 2. A nondecreasing arrangement s of N numbers in 0..4 is fixed by the numbers
c0, c1, c2, c3 of its entries 0, 1, 2, 3 (c4 = N - c0 - c1 - c2 - c3 entries 4): s is the step
arrangement of these counts. Each number is the sum mod 5 of two others exactly when the
counts satisfy the condition `mc` below (a present 0 needs three 0s, or a 1 and a 4, or a 2
and a 3; a present 1 needs another 1 and a 0, or a 2 and a 4, or two 3s; and so on). So
a(n) is the number F(N) of count vectors of sum N satisfying `mc`.

`mc` only looks at min(c0, 3) and min(cv, 2) for v = 1..4. For a condition R that does not
change when a coordinate at or above its threshold K grows by one, moving that coordinate by
one gives F_R(N+1) - F_R(N) = F_{R, c ≤ K}(N+1) - F_{R, c < K}(N). Doing this for the five
coordinates in turn, the fifth difference of F at N is a signed sum of counts of vectors
bounded in every coordinate, which all vanish once N ≥ 7. This is the recurrence for n ≥ 10;
a(0), ..., a(9) are computed by the kernel from the count vectors, which settles n = 7, 8, 9
and the g.f.
-/

namespace OMA.P183907

open OMA.S_oeis_a183907 PowerSeries

/-- The value at position p of the step arrangement with c0 zeros, c1 ones, c2 twos, c3
threes, then fours. -/
def sv (c0 c1 c2 c3 p : ℕ) : ℕ :=
  if p < c0 then 0 else if p < c0 + c1 then 1 else if p < c0 + c1 + c2 then 2
    else if p < c0 + c1 + c2 + c3 then 3 else 4

lemma sv_spec (c0 c1 c2 c3 p : ℕ) :
    (p < c0 ∧ sv c0 c1 c2 c3 p = 0) ∨
    (c0 ≤ p ∧ p < c0 + c1 ∧ sv c0 c1 c2 c3 p = 1) ∨
    (c0 + c1 ≤ p ∧ p < c0 + c1 + c2 ∧ sv c0 c1 c2 c3 p = 2) ∨
    (c0 + c1 + c2 ≤ p ∧ p < c0 + c1 + c2 + c3 ∧ sv c0 c1 c2 c3 p = 3) ∨
    (c0 + c1 + c2 + c3 ≤ p ∧ sv c0 c1 c2 c3 p = 4) := by
  unfold sv
  split_ifs <;> omega

lemma sv0 (c0 c1 c2 c3 p : ℕ) (h : p < c0) : sv c0 c1 c2 c3 p = 0 := by
  have := sv_spec c0 c1 c2 c3 p
  omega

lemma sv1 (c0 c1 c2 c3 p : ℕ) (h1 : c0 ≤ p) (h2 : p < c0 + c1) : sv c0 c1 c2 c3 p = 1 := by
  have := sv_spec c0 c1 c2 c3 p
  omega

lemma sv2 (c0 c1 c2 c3 p : ℕ) (h1 : c0 + c1 ≤ p) (h2 : p < c0 + c1 + c2) :
    sv c0 c1 c2 c3 p = 2 := by
  have := sv_spec c0 c1 c2 c3 p
  omega

lemma sv3 (c0 c1 c2 c3 p : ℕ) (h1 : c0 + c1 + c2 ≤ p) (h2 : p < c0 + c1 + c2 + c3) :
    sv c0 c1 c2 c3 p = 3 := by
  have := sv_spec c0 c1 c2 c3 p
  omega

lemma sv4 (c0 c1 c2 c3 p : ℕ) (h1 : c0 + c1 + c2 + c3 ≤ p) : sv c0 c1 c2 c3 p = 4 := by
  have := sv_spec c0 c1 c2 c3 p
  omega

/-- The step arrangement with c0 zeros, c1 ones, c2 twos, c3 threes, then fours. -/
def st (N c0 c1 c2 c3 : ℕ) : Fin N → Fin 5 := fun i =>
  ⟨sv c0 c1 c2 c3 i.val, by
    have := sv_spec c0 c1 c2 c3 i.val
    omega⟩

lemma st_val (N c0 c1 c2 c3 : ℕ) (i : Fin N) :
    (st N c0 c1 c2 c3 i).val = sv c0 c1 c2 c3 i.val := rfl

/-- The condition on the counts of 0, 1, 2, 3, 4. -/
def mc (c0 c1 c2 c3 c4 : ℕ) : Prop :=
  (0 < c0 → (3 ≤ c0 ∨ (0 < c1 ∧ 0 < c4) ∨ (0 < c2 ∧ 0 < c3))) ∧
  (0 < c1 → ((2 ≤ c1 ∧ 0 < c0) ∨ (0 < c2 ∧ 0 < c4) ∨ 2 ≤ c3)) ∧
  (0 < c2 → ((2 ≤ c2 ∧ 0 < c0) ∨ 2 ≤ c1 ∨ (0 < c3 ∧ 0 < c4))) ∧
  (0 < c3 → ((2 ≤ c3 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c2) ∨ 2 ≤ c4)) ∧
  (0 < c4 → ((2 ≤ c4 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c3) ∨ 2 ≤ c2))

instance mcDec (c0 c1 c2 c3 c4 : ℕ) : Decidable (mc c0 c1 c2 c3 c4) := by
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
def cnt {N : ℕ} (s : Fin N → Fin 5) (v : ℕ) : ℕ :=
  (Finset.univ.filter (fun j : Fin N => (s j).val < v)).card

lemma mono_iff {N : ℕ} (s : Fin N → Fin 5) (hs : ∀ i j : Fin N, i ≤ j → s i ≤ s j) (v : ℕ)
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

lemma cnt_mono {N : ℕ} (s : Fin N → Fin 5) (v w : ℕ) (h : v ≤ w) : cnt s v ≤ cnt s w := by
  unfold cnt
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  omega

lemma cnt_le {N : ℕ} (s : Fin N → Fin 5) (v : ℕ) : cnt s v ≤ N := by
  unfold cnt
  have h := Finset.card_filter_le Finset.univ (fun j : Fin N => (s j).val < v)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- A nondecreasing arrangement is the step arrangement of its counts. -/
lemma st_eq {N : ℕ} (s : Fin N → Fin 5) (hs : ∀ i j : Fin N, i ≤ j → s i ≤ s j) :
    st N (cnt s 1) (cnt s 2 - cnt s 1) (cnt s 3 - cnt s 2) (cnt s 4 - cnt s 3) = s := by
  funext i
  have h1 := mono_iff s hs 1 i
  have h2 := mono_iff s hs 2 i
  have h3 := mono_iff s hs 3 i
  have h4 := mono_iff s hs 4 i
  have m12 := cnt_mono s 1 2 (by norm_num)
  have m23 := cnt_mono s 2 3 (by norm_num)
  have m34 := cnt_mono s 3 4 (by norm_num)
  have h5 := (s i).is_lt
  apply Fin.ext
  rw [st_val]
  have := sv_spec (cnt s 1) (cnt s 2 - cnt s 1) (cnt s 3 - cnt s 2) (cnt s 4 - cnt s 3) i.val
  omega

lemma st_mono (N c0 c1 c2 c3 : ℕ) :
    ∀ i j : Fin N, i ≤ j → st N c0 c1 c2 c3 i ≤ st N c0 c1 c2 c3 j := by
  intro i j hij
  rw [Fin.le_iff_val_le_val] at hij ⊢
  rw [st_val, st_val]
  have := sv_spec c0 c1 c2 c3 i.val
  have := sv_spec c0 c1 c2 c3 j.val
  omega

lemma cnt_st_aux (N c0 c1 c2 c3 v t : ℕ) (ht : t ≤ N)
    (h : ∀ j : Fin N, (st N c0 c1 c2 c3 j).val < v ↔ j.val < t) :
    cnt (st N c0 c1 c2 c3) v = t := by
  unfold cnt
  rw [Finset.filter_congr (fun j _ => h j)]
  exact card_lt N t ht

lemma card_st (N c0 c1 c2 c3 : ℕ) (hle : c0 + c1 + c2 + c3 ≤ N) :
    cnt (st N c0 c1 c2 c3) 1 = c0 ∧ cnt (st N c0 c1 c2 c3) 2 = c0 + c1 ∧
    cnt (st N c0 c1 c2 c3) 3 = c0 + c1 + c2 ∧
    cnt (st N c0 c1 c2 c3) 4 = c0 + c1 + c2 + c3 := by
  refine ⟨cnt_st_aux N c0 c1 c2 c3 1 c0 (by omega) ?_,
    cnt_st_aux N c0 c1 c2 c3 2 (c0 + c1) (by omega) ?_,
    cnt_st_aux N c0 c1 c2 c3 3 (c0 + c1 + c2) (by omega) ?_,
    cnt_st_aux N c0 c1 c2 c3 4 (c0 + c1 + c2 + c3) (by omega) ?_⟩
  · intro j
    rw [st_val]
    have := sv_spec c0 c1 c2 c3 j.val
    omega
  · intro j
    rw [st_val]
    have := sv_spec c0 c1 c2 c3 j.val
    omega
  · intro j
    rw [st_val]
    have := sv_spec c0 c1 c2 c3 j.val
    omega
  · intro j
    rw [st_val]
    have := sv_spec c0 c1 c2 c3 j.val
    omega

/-- Position i of the step arrangement is the sum mod 5 of two others. -/
abbrev Wit (N c0 c1 c2 c3 : ℕ) (i : Fin N) : Prop :=
  ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
    ((st N c0 c1 c2 c3 i) : ℕ) =
      (((st N c0 c1 c2 c3 j) : ℕ) + ((st N c0 c1 c2 c3 k) : ℕ)) % 5

lemma P_at (N c0 c1 c2 c3 : ℕ)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 i) : ℕ) =
        (((st N c0 c1 c2 c3 j) : ℕ) + ((st N c0 c1 c2 c3 k) : ℕ)) % 5)
    (p : ℕ) (hp : p < N) :
    ∃ x y : ℕ, x < N ∧ y < N ∧ x ≠ p ∧ y ≠ p ∧ x ≠ y ∧
      sv c0 c1 c2 c3 p = (sv c0 c1 c2 c3 x + sv c0 c1 c2 c3 y) % 5 := by
  obtain ⟨j, k, hj, hk, hjk, he⟩ := h ⟨p, hp⟩
  exact ⟨j.val, k.val, j.is_lt, k.is_lt, fun e => hj (Fin.ext e), fun e => hk (Fin.ext e),
    fun e => hjk (Fin.ext e), he⟩

lemma pm0 (N c0 c1 c2 c3 : ℕ) (hle : c0 + c1 + c2 + c3 ≤ N)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 i) : ℕ) =
        (((st N c0 c1 c2 c3 j) : ℕ) + ((st N c0 c1 c2 c3 k) : ℕ)) % 5)
    (hp : 0 < c0) :
    3 ≤ c0 ∨ (0 < c1 ∧ 0 < N - (c0 + c1 + c2 + c3)) ∨ (0 < c2 ∧ 0 < c3) := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N c0 c1 c2 c3 h (0) (by omega)
  have e1 := sv0 c0 c1 c2 c3 (0) (by omega)
  have sx := sv_spec c0 c1 c2 c3 x
  have sy := sv_spec c0 c1 c2 c3 y
  omega

lemma pm1 (N c0 c1 c2 c3 : ℕ) (hle : c0 + c1 + c2 + c3 ≤ N)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 i) : ℕ) =
        (((st N c0 c1 c2 c3 j) : ℕ) + ((st N c0 c1 c2 c3 k) : ℕ)) % 5)
    (hp : 0 < c1) :
    (2 ≤ c1 ∧ 0 < c0) ∨ (0 < c2 ∧ 0 < N - (c0 + c1 + c2 + c3)) ∨ 2 ≤ c3 := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N c0 c1 c2 c3 h (c0) (by omega)
  have e1 := sv1 c0 c1 c2 c3 (c0) (by omega) (by omega)
  have sx := sv_spec c0 c1 c2 c3 x
  have sy := sv_spec c0 c1 c2 c3 y
  omega

lemma pm2 (N c0 c1 c2 c3 : ℕ) (hle : c0 + c1 + c2 + c3 ≤ N)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 i) : ℕ) =
        (((st N c0 c1 c2 c3 j) : ℕ) + ((st N c0 c1 c2 c3 k) : ℕ)) % 5)
    (hp : 0 < c2) :
    (2 ≤ c2 ∧ 0 < c0) ∨ 2 ≤ c1 ∨ (0 < c3 ∧ 0 < N - (c0 + c1 + c2 + c3)) := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N c0 c1 c2 c3 h (c0 + c1) (by omega)
  have e1 := sv2 c0 c1 c2 c3 (c0 + c1) (by omega) (by omega)
  have sx := sv_spec c0 c1 c2 c3 x
  have sy := sv_spec c0 c1 c2 c3 y
  omega

lemma pm3 (N c0 c1 c2 c3 : ℕ) (hle : c0 + c1 + c2 + c3 ≤ N)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 i) : ℕ) =
        (((st N c0 c1 c2 c3 j) : ℕ) + ((st N c0 c1 c2 c3 k) : ℕ)) % 5)
    (hp : 0 < c3) :
    (2 ≤ c3 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c2) ∨ 2 ≤ N - (c0 + c1 + c2 + c3) := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N c0 c1 c2 c3 h (c0 + c1 + c2) (by omega)
  have e1 := sv3 c0 c1 c2 c3 (c0 + c1 + c2) (by omega) (by omega)
  have sx := sv_spec c0 c1 c2 c3 x
  have sy := sv_spec c0 c1 c2 c3 y
  omega

lemma pm4 (N c0 c1 c2 c3 : ℕ) (hle : c0 + c1 + c2 + c3 ≤ N)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 i) : ℕ) =
        (((st N c0 c1 c2 c3 j) : ℕ) + ((st N c0 c1 c2 c3 k) : ℕ)) % 5)
    (hp : 0 < N - (c0 + c1 + c2 + c3)) :
    (2 ≤ N - (c0 + c1 + c2 + c3) ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c3) ∨ 2 ≤ c2 := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N c0 c1 c2 c3 h (c0 + c1 + c2 + c3) (by omega)
  have e1 := sv4 c0 c1 c2 c3 (c0 + c1 + c2 + c3) (by omega)
  have sx := sv_spec c0 c1 c2 c3 x
  have sy := sv_spec c0 c1 c2 c3 y
  omega

lemma P_imp_mc (N c0 c1 c2 c3 : ℕ) (hle : c0 + c1 + c2 + c3 ≤ N)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 i) : ℕ) =
        (((st N c0 c1 c2 c3 j) : ℕ) + ((st N c0 c1 c2 c3 k) : ℕ)) % 5) :
    mc c0 c1 c2 c3 (N - (c0 + c1 + c2 + c3)) := by
  unfold mc
  exact ⟨fun hp => pm0 N c0 c1 c2 c3 hle h hp, fun hp => pm1 N c0 c1 c2 c3 hle h hp,
    fun hp => pm2 N c0 c1 c2 c3 hle h hp, fun hp => pm3 N c0 c1 c2 c3 hle h hp,
    fun hp => pm4 N c0 c1 c2 c3 hle h hp⟩

lemma wit (N c0 c1 c2 c3 : ℕ) (i : Fin N) (p q : ℕ) (hp : p < N) (hq : q < N)
    (hpi : p ≠ i.val) (hqi : q ≠ i.val) (hpq : p ≠ q)
    (hv : sv c0 c1 c2 c3 i.val = (sv c0 c1 c2 c3 p + sv c0 c1 c2 c3 q) % 5) :
    Wit N c0 c1 c2 c3 i :=
  ⟨⟨p, hp⟩, ⟨q, hq⟩, fun e => hpi (congrArg Fin.val e), fun e => hqi (congrArg Fin.val e),
    fun e => hpq (congrArg Fin.val e), hv⟩

lemma blk0 (N c0 c1 c2 c3 : ℕ) (hle : c0 + c1 + c2 + c3 ≤ N) (i : Fin N)
    (b1 : i.val < c0)
    (hk : 3 ≤ c0 ∨ (0 < c1 ∧ 0 < N - (c0 + c1 + c2 + c3)) ∨ (0 < c2 ∧ 0 < c3)) :
    Wit N c0 c1 c2 c3 i := by
  have hi := i.is_lt
  have e1 := sv0 c0 c1 c2 c3 (i.val) (by omega)
  rcases hk with h | h | h
  · rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ 2 ≤ i.val) with h0 | h0 | h0
    · exact wit N c0 c1 c2 c3 i (1) (2) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 (1) (by omega)
          have e3 := sv0 c0 c1 c2 c3 (2) (by omega)
          omega)
    · exact wit N c0 c1 c2 c3 i (0) (2) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 (0) (by omega)
          have e3 := sv0 c0 c1 c2 c3 (2) (by omega)
          omega)
    · exact wit N c0 c1 c2 c3 i (0) (1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 (0) (by omega)
          have e3 := sv0 c0 c1 c2 c3 (1) (by omega)
          omega)
  · exact wit N c0 c1 c2 c3 i (c0) (c0 + c1 + c2 + c3) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv1 c0 c1 c2 c3 (c0) (by omega) (by omega)
        have e3 := sv4 c0 c1 c2 c3 (c0 + c1 + c2 + c3) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 i (c0 + c1) (c0 + c1 + c2) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv2 c0 c1 c2 c3 (c0 + c1) (by omega) (by omega)
        have e3 := sv3 c0 c1 c2 c3 (c0 + c1 + c2) (by omega) (by omega)
        omega)

lemma blk1 (N c0 c1 c2 c3 : ℕ) (hle : c0 + c1 + c2 + c3 ≤ N) (i : Fin N)
    (b0 : c0 ≤ i.val) (b1 : i.val < c0 + c1)
    (hk : (2 ≤ c1 ∧ 0 < c0) ∨ (0 < c2 ∧ 0 < N - (c0 + c1 + c2 + c3)) ∨ 2 ≤ c3) :
    Wit N c0 c1 c2 c3 i := by
  have hi := i.is_lt
  have e1 := sv1 c0 c1 c2 c3 (i.val) (by omega) (by omega)
  rcases hk with h | h | h
  · rcases (by omega : i.val = c0 ∨ c0 < i.val) with h0 | h0
    · exact wit N c0 c1 c2 c3 i (0) (c0 + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 (0) (by omega)
          have e3 := sv1 c0 c1 c2 c3 (c0 + 1) (by omega) (by omega)
          omega)
    · exact wit N c0 c1 c2 c3 i (0) (c0) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 (0) (by omega)
          have e3 := sv1 c0 c1 c2 c3 (c0) (by omega) (by omega)
          omega)
  · exact wit N c0 c1 c2 c3 i (c0 + c1) (c0 + c1 + c2 + c3) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv2 c0 c1 c2 c3 (c0 + c1) (by omega) (by omega)
        have e3 := sv4 c0 c1 c2 c3 (c0 + c1 + c2 + c3) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 i (c0 + c1 + c2) (c0 + c1 + c2 + 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv3 c0 c1 c2 c3 (c0 + c1 + c2) (by omega) (by omega)
        have e3 := sv3 c0 c1 c2 c3 (c0 + c1 + c2 + 1) (by omega) (by omega)
        omega)

lemma blk2 (N c0 c1 c2 c3 : ℕ) (hle : c0 + c1 + c2 + c3 ≤ N) (i : Fin N)
    (b0 : c0 + c1 ≤ i.val) (b1 : i.val < c0 + c1 + c2)
    (hk : (2 ≤ c2 ∧ 0 < c0) ∨ 2 ≤ c1 ∨ (0 < c3 ∧ 0 < N - (c0 + c1 + c2 + c3))) :
    Wit N c0 c1 c2 c3 i := by
  have hi := i.is_lt
  have e1 := sv2 c0 c1 c2 c3 (i.val) (by omega) (by omega)
  rcases hk with h | h | h
  · rcases (by omega : i.val = c0 + c1 ∨ c0 + c1 < i.val) with h0 | h0
    · exact wit N c0 c1 c2 c3 i (0) (c0 + c1 + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 (0) (by omega)
          have e3 := sv2 c0 c1 c2 c3 (c0 + c1 + 1) (by omega) (by omega)
          omega)
    · exact wit N c0 c1 c2 c3 i (0) (c0 + c1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 (0) (by omega)
          have e3 := sv2 c0 c1 c2 c3 (c0 + c1) (by omega) (by omega)
          omega)
  · exact wit N c0 c1 c2 c3 i (c0) (c0 + 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv1 c0 c1 c2 c3 (c0) (by omega) (by omega)
        have e3 := sv1 c0 c1 c2 c3 (c0 + 1) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 i (c0 + c1 + c2) (c0 + c1 + c2 + c3) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv3 c0 c1 c2 c3 (c0 + c1 + c2) (by omega) (by omega)
        have e3 := sv4 c0 c1 c2 c3 (c0 + c1 + c2 + c3) (by omega)
        omega)

lemma blk3 (N c0 c1 c2 c3 : ℕ) (hle : c0 + c1 + c2 + c3 ≤ N) (i : Fin N)
    (b0 : c0 + c1 + c2 ≤ i.val) (b1 : i.val < c0 + c1 + c2 + c3)
    (hk : (2 ≤ c3 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c2) ∨ 2 ≤ N - (c0 + c1 + c2 + c3)) :
    Wit N c0 c1 c2 c3 i := by
  have hi := i.is_lt
  have e1 := sv3 c0 c1 c2 c3 (i.val) (by omega) (by omega)
  rcases hk with h | h | h
  · rcases (by omega : i.val = c0 + c1 + c2 ∨ c0 + c1 + c2 < i.val) with h0 | h0
    · exact wit N c0 c1 c2 c3 i (0) (c0 + c1 + c2 + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 (0) (by omega)
          have e3 := sv3 c0 c1 c2 c3 (c0 + c1 + c2 + 1) (by omega) (by omega)
          omega)
    · exact wit N c0 c1 c2 c3 i (0) (c0 + c1 + c2) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 (0) (by omega)
          have e3 := sv3 c0 c1 c2 c3 (c0 + c1 + c2) (by omega) (by omega)
          omega)
  · exact wit N c0 c1 c2 c3 i (c0) (c0 + c1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv1 c0 c1 c2 c3 (c0) (by omega) (by omega)
        have e3 := sv2 c0 c1 c2 c3 (c0 + c1) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 i (c0 + c1 + c2 + c3) (c0 + c1 + c2 + c3 + 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv4 c0 c1 c2 c3 (c0 + c1 + c2 + c3) (by omega)
        have e3 := sv4 c0 c1 c2 c3 (c0 + c1 + c2 + c3 + 1) (by omega)
        omega)

lemma blk4 (N c0 c1 c2 c3 : ℕ) (hle : c0 + c1 + c2 + c3 ≤ N) (i : Fin N)
    (b0 : c0 + c1 + c2 + c3 ≤ i.val)
    (hk : (2 ≤ N - (c0 + c1 + c2 + c3) ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c3) ∨ 2 ≤ c2) :
    Wit N c0 c1 c2 c3 i := by
  have hi := i.is_lt
  have e1 := sv4 c0 c1 c2 c3 (i.val) (by omega)
  rcases hk with h | h | h
  · rcases (by omega : i.val = c0 + c1 + c2 + c3 ∨ c0 + c1 + c2 + c3 < i.val) with h0 | h0
    · exact wit N c0 c1 c2 c3 i (0) (c0 + c1 + c2 + c3 + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 (0) (by omega)
          have e3 := sv4 c0 c1 c2 c3 (c0 + c1 + c2 + c3 + 1) (by omega)
          omega)
    · exact wit N c0 c1 c2 c3 i (0) (c0 + c1 + c2 + c3) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 (0) (by omega)
          have e3 := sv4 c0 c1 c2 c3 (c0 + c1 + c2 + c3) (by omega)
          omega)
  · exact wit N c0 c1 c2 c3 i (c0) (c0 + c1 + c2) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv1 c0 c1 c2 c3 (c0) (by omega) (by omega)
        have e3 := sv3 c0 c1 c2 c3 (c0 + c1 + c2) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 i (c0 + c1) (c0 + c1 + 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv2 c0 c1 c2 c3 (c0 + c1) (by omega) (by omega)
        have e3 := sv2 c0 c1 c2 c3 (c0 + c1 + 1) (by omega) (by omega)
        omega)

lemma mc_imp_P (N c0 c1 c2 c3 : ℕ) (hle : c0 + c1 + c2 + c3 ≤ N)
    (hc : mc c0 c1 c2 c3 (N - (c0 + c1 + c2 + c3))) : ∀ i : Fin N, Wit N c0 c1 c2 c3 i := by
  intro i
  have hi := i.is_lt
  unfold mc at hc
  obtain ⟨k0, k1, k2, k3, k4⟩ := hc
  by_cases h1 : i.val < c0
  · exact blk0 N c0 c1 c2 c3 hle i h1 (k0 (by omega))
  · by_cases h2 : i.val < c0 + c1
    · exact blk1 N c0 c1 c2 c3 hle i (by omega) h2 (k1 (by omega))
    · by_cases h3 : i.val < c0 + c1 + c2
      · exact blk2 N c0 c1 c2 c3 hle i (by omega) h3 (k2 (by omega))
      · by_cases h4 : i.val < c0 + c1 + c2 + c3
        · exact blk3 N c0 c1 c2 c3 hle i (by omega) h4 (k3 (by omega))
        · exact blk4 N c0 c1 c2 c3 hle i (by omega) (k4 (by omega))

section counting

variable (R : ℕ → ℕ → ℕ → ℕ → ℕ → Prop) [∀ a b c d e, Decidable (R a b c d e)]

/-- The count vectors (c0, c1, c2, c3; c4 = N - c0 - c1 - c2 - c3) of sum N satisfying R. -/
def V (N : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
    Finset.range (N + 1)).filter
    (fun c => c.1 + c.2.1 + c.2.2.1 + c.2.2.2 ≤ N ∧
      R c.1 c.2.1 c.2.2.1 c.2.2.2 (N - (c.1 + c.2.1 + c.2.2.1 + c.2.2.2)))

lemma mem_V (N c0 c1 c2 c3 : ℕ) :
    (c0, c1, c2, c3) ∈ V R N ↔
      c0 + c1 + c2 + c3 ≤ N ∧ R c0 c1 c2 c3 (N - (c0 + c1 + c2 + c3)) := by
  simp only [V, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, h1, h2⟩

lemma V_split (Q : ℕ → ℕ → ℕ → ℕ → ℕ → Prop) [∀ a b c d e, Decidable (Q a b c d e)] (N : ℕ) :
    (V R N).card = (V (fun a b c d e => R a b c d e ∧ Q a b c d e) N).card +
      (V (fun a b c d e => R a b c d e ∧ ¬ Q a b c d e) N).card := by
  have h := Finset.card_filter_add_card_filter_not (s := V R N)
    (fun c : ℕ × ℕ × ℕ × ℕ =>
      Q c.1 c.2.1 c.2.2.1 c.2.2.2 (N - (c.1 + c.2.1 + c.2.2.1 + c.2.2.2)))
  have e1 : (V R N).filter (fun c : ℕ × ℕ × ℕ × ℕ =>
      Q c.1 c.2.1 c.2.2.1 c.2.2.2 (N - (c.1 + c.2.1 + c.2.2.1 + c.2.2.2))) =
      V (fun a b c d e => R a b c d e ∧ Q a b c d e) N := by
    ext ⟨c0, c1, c2, c3⟩
    simp only [Finset.mem_filter, mem_V]
    tauto
  have e2 : (V R N).filter (fun c : ℕ × ℕ × ℕ × ℕ =>
      ¬ Q c.1 c.2.1 c.2.2.1 c.2.2.2 (N - (c.1 + c.2.1 + c.2.2.1 + c.2.2.2))) =
      V (fun a b c d e => R a b c d e ∧ ¬ Q a b c d e) N := by
    ext ⟨c0, c1, c2, c3⟩
    simp only [Finset.mem_filter, mem_V]
    tauto
  rw [e1, e2] at h
  omega

lemma shift0 (K : ℕ)
    (hR : ∀ c0 c1 c2 c3 c4, K ≤ c0 → (R (c0 + 1) c1 c2 c3 c4 ↔ R c0 c1 c2 c3 c4)) (N : ℕ) :
    (V R (N + 1)).card + (V (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ c0 < K) N).card =
      (V R N).card + (V (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ c0 ≤ K) (N + 1)).card := by
  have A : (V R (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ c0 ≤ K) (N + 1)).card +
      (V (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ ¬ c0 ≤ K) (N + 1)).card :=
    V_split R (fun c0 _ _ _ _ => c0 ≤ K) (N + 1)
  have B : (V R N).card =
      (V (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ c0 < K) N).card +
      (V (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ ¬ c0 < K) N).card :=
    V_split R (fun c0 _ _ _ _ => c0 < K) N
  have C : (V (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ ¬ c0 ≤ K) (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ ¬ c0 < K) N).card := by
    apply Finset.card_nbij' (fun c => (c.1 - 1, c.2.1, c.2.2.1, c.2.2.2))
      (fun c => (c.1 + 1, c.2.1, c.2.2.1, c.2.2.2))
    · rintro ⟨c0, c1, c2, c3⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have h1 : 1 ≤ c0 := by omega
      have e : N + 1 - (c0 + c1 + c2 + c3) = N - (c0 - 1 + c1 + c2 + c3) := by omega
      rw [e] at hr
      have hr2 : R (c0 - 1 + 1) c1 c2 c3 (N - (c0 - 1 + c1 + c2 + c3)) := by
        rw [Nat.sub_add_cancel h1]
        exact hr
      exact (mem_V _ N (c0 - 1) c1 c2 c3).2
        ⟨by omega, (hR (c0 - 1) c1 c2 c3 _ (by omega)).1 hr2, by omega⟩
    · rintro ⟨c0, c1, c2, c3⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have e : N - (c0 + c1 + c2 + c3) = N + 1 - (c0 + 1 + c1 + c2 + c3) := by omega
      rw [e] at hr
      exact (mem_V _ (N + 1) (c0 + 1) c1 c2 c3).2
        ⟨by omega, (hR c0 c1 c2 c3 _ (by omega)).2 hr, by omega⟩
    · rintro ⟨c0, c1, c2, c3⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      show (c0 - 1 + 1, c1, c2, c3) = (c0, c1, c2, c3)
      rw [Nat.sub_add_cancel (show 1 ≤ c0 by omega)]
    · rintro ⟨c0, c1, c2, c3⟩ h
      show (c0 + 1 - 1, c1, c2, c3) = (c0, c1, c2, c3)
      rw [Nat.add_sub_cancel]
  omega

lemma shift1 (K : ℕ)
    (hR : ∀ c0 c1 c2 c3 c4, K ≤ c1 → (R c0 (c1 + 1) c2 c3 c4 ↔ R c0 c1 c2 c3 c4)) (N : ℕ) :
    (V R (N + 1)).card + (V (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ c1 < K) N).card =
      (V R N).card + (V (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ c1 ≤ K) (N + 1)).card := by
  have A : (V R (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ c1 ≤ K) (N + 1)).card +
      (V (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ ¬ c1 ≤ K) (N + 1)).card :=
    V_split R (fun _ c1 _ _ _ => c1 ≤ K) (N + 1)
  have B : (V R N).card =
      (V (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ c1 < K) N).card +
      (V (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ ¬ c1 < K) N).card :=
    V_split R (fun _ c1 _ _ _ => c1 < K) N
  have C : (V (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ ¬ c1 ≤ K) (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ ¬ c1 < K) N).card := by
    apply Finset.card_nbij' (fun c => (c.1, c.2.1 - 1, c.2.2.1, c.2.2.2))
      (fun c => (c.1, c.2.1 + 1, c.2.2.1, c.2.2.2))
    · rintro ⟨c0, c1, c2, c3⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have h1 : 1 ≤ c1 := by omega
      have e : N + 1 - (c0 + c1 + c2 + c3) = N - (c0 + (c1 - 1) + c2 + c3) := by omega
      rw [e] at hr
      have hr2 : R c0 (c1 - 1 + 1) c2 c3 (N - (c0 + (c1 - 1) + c2 + c3)) := by
        rw [Nat.sub_add_cancel h1]
        exact hr
      exact (mem_V _ N c0 (c1 - 1) c2 c3).2
        ⟨by omega, (hR c0 (c1 - 1) c2 c3 _ (by omega)).1 hr2, by omega⟩
    · rintro ⟨c0, c1, c2, c3⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have e : N - (c0 + c1 + c2 + c3) = N + 1 - (c0 + (c1 + 1) + c2 + c3) := by omega
      rw [e] at hr
      exact (mem_V _ (N + 1) c0 (c1 + 1) c2 c3).2
        ⟨by omega, (hR c0 c1 c2 c3 _ (by omega)).2 hr, by omega⟩
    · rintro ⟨c0, c1, c2, c3⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      show (c0, c1 - 1 + 1, c2, c3) = (c0, c1, c2, c3)
      rw [Nat.sub_add_cancel (show 1 ≤ c1 by omega)]
    · rintro ⟨c0, c1, c2, c3⟩ h
      show (c0, c1 + 1 - 1, c2, c3) = (c0, c1, c2, c3)
      rw [Nat.add_sub_cancel]
  omega

lemma shift2 (K : ℕ)
    (hR : ∀ c0 c1 c2 c3 c4, K ≤ c2 → (R c0 c1 (c2 + 1) c3 c4 ↔ R c0 c1 c2 c3 c4)) (N : ℕ) :
    (V R (N + 1)).card + (V (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ c2 < K) N).card =
      (V R N).card + (V (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ c2 ≤ K) (N + 1)).card := by
  have A : (V R (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ c2 ≤ K) (N + 1)).card +
      (V (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ ¬ c2 ≤ K) (N + 1)).card :=
    V_split R (fun _ _ c2 _ _ => c2 ≤ K) (N + 1)
  have B : (V R N).card =
      (V (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ c2 < K) N).card +
      (V (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ ¬ c2 < K) N).card :=
    V_split R (fun _ _ c2 _ _ => c2 < K) N
  have C : (V (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ ¬ c2 ≤ K) (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ ¬ c2 < K) N).card := by
    apply Finset.card_nbij' (fun c => (c.1, c.2.1, c.2.2.1 - 1, c.2.2.2))
      (fun c => (c.1, c.2.1, c.2.2.1 + 1, c.2.2.2))
    · rintro ⟨c0, c1, c2, c3⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have h1 : 1 ≤ c2 := by omega
      have e : N + 1 - (c0 + c1 + c2 + c3) = N - (c0 + c1 + (c2 - 1) + c3) := by omega
      rw [e] at hr
      have hr2 : R c0 c1 (c2 - 1 + 1) c3 (N - (c0 + c1 + (c2 - 1) + c3)) := by
        rw [Nat.sub_add_cancel h1]
        exact hr
      exact (mem_V _ N c0 c1 (c2 - 1) c3).2
        ⟨by omega, (hR c0 c1 (c2 - 1) c3 _ (by omega)).1 hr2, by omega⟩
    · rintro ⟨c0, c1, c2, c3⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have e : N - (c0 + c1 + c2 + c3) = N + 1 - (c0 + c1 + (c2 + 1) + c3) := by omega
      rw [e] at hr
      exact (mem_V _ (N + 1) c0 c1 (c2 + 1) c3).2
        ⟨by omega, (hR c0 c1 c2 c3 _ (by omega)).2 hr, by omega⟩
    · rintro ⟨c0, c1, c2, c3⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      show (c0, c1, c2 - 1 + 1, c3) = (c0, c1, c2, c3)
      rw [Nat.sub_add_cancel (show 1 ≤ c2 by omega)]
    · rintro ⟨c0, c1, c2, c3⟩ h
      show (c0, c1, c2 + 1 - 1, c3) = (c0, c1, c2, c3)
      rw [Nat.add_sub_cancel]
  omega

lemma shift3 (K : ℕ)
    (hR : ∀ c0 c1 c2 c3 c4, K ≤ c3 → (R c0 c1 c2 (c3 + 1) c4 ↔ R c0 c1 c2 c3 c4)) (N : ℕ) :
    (V R (N + 1)).card + (V (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ c3 < K) N).card =
      (V R N).card + (V (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ c3 ≤ K) (N + 1)).card := by
  have A : (V R (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ c3 ≤ K) (N + 1)).card +
      (V (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ ¬ c3 ≤ K) (N + 1)).card :=
    V_split R (fun _ _ _ c3 _ => c3 ≤ K) (N + 1)
  have B : (V R N).card =
      (V (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ c3 < K) N).card +
      (V (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ ¬ c3 < K) N).card :=
    V_split R (fun _ _ _ c3 _ => c3 < K) N
  have C : (V (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ ¬ c3 ≤ K) (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ ¬ c3 < K) N).card := by
    apply Finset.card_nbij' (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2 - 1))
      (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2 + 1))
    · rintro ⟨c0, c1, c2, c3⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have h1 : 1 ≤ c3 := by omega
      have e : N + 1 - (c0 + c1 + c2 + c3) = N - (c0 + c1 + c2 + (c3 - 1)) := by omega
      rw [e] at hr
      have hr2 : R c0 c1 c2 (c3 - 1 + 1) (N - (c0 + c1 + c2 + (c3 - 1))) := by
        rw [Nat.sub_add_cancel h1]
        exact hr
      exact (mem_V _ N c0 c1 c2 (c3 - 1)).2
        ⟨by omega, (hR c0 c1 c2 (c3 - 1) _ (by omega)).1 hr2, by omega⟩
    · rintro ⟨c0, c1, c2, c3⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have e : N - (c0 + c1 + c2 + c3) = N + 1 - (c0 + c1 + c2 + (c3 + 1)) := by omega
      rw [e] at hr
      exact (mem_V _ (N + 1) c0 c1 c2 (c3 + 1)).2
        ⟨by omega, (hR c0 c1 c2 c3 _ (by omega)).2 hr, by omega⟩
    · rintro ⟨c0, c1, c2, c3⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      show (c0, c1, c2, c3 - 1 + 1) = (c0, c1, c2, c3)
      rw [Nat.sub_add_cancel (show 1 ≤ c3 by omega)]
    · rintro ⟨c0, c1, c2, c3⟩ h
      show (c0, c1, c2, c3 + 1 - 1) = (c0, c1, c2, c3)
      rw [Nat.add_sub_cancel]
  omega

lemma shift4 (K : ℕ)
    (hR : ∀ c0 c1 c2 c3 c4, K ≤ c4 → (R c0 c1 c2 c3 (c4 + 1) ↔ R c0 c1 c2 c3 c4)) (N : ℕ) :
    (V R (N + 1)).card + (V (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ c4 < K) N).card =
      (V R N).card + (V (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ c4 ≤ K) (N + 1)).card := by
  have A : (V R (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ c4 ≤ K) (N + 1)).card +
      (V (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ ¬ c4 ≤ K) (N + 1)).card :=
    V_split R (fun _ _ _ _ c4 => c4 ≤ K) (N + 1)
  have B : (V R N).card =
      (V (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ c4 < K) N).card +
      (V (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ ¬ c4 < K) N).card :=
    V_split R (fun _ _ _ _ c4 => c4 < K) N
  have C : V (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ ¬ c4 ≤ K) (N + 1) =
      V (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ ¬ c4 < K) N := by
    ext ⟨c0, c1, c2, c3⟩
    rw [mem_V, mem_V]
    constructor
    · rintro ⟨hle, hr, hk⟩
      have e : N + 1 - (c0 + c1 + c2 + c3) = N - (c0 + c1 + c2 + c3) + 1 := by omega
      rw [e] at hr
      exact ⟨by omega, (hR c0 c1 c2 c3 _ (by omega)).1 hr, by omega⟩
    · rintro ⟨hle, hr, hk⟩
      have e : N + 1 - (c0 + c1 + c2 + c3) = N - (c0 + c1 + c2 + c3) + 1 := by omega
      rw [e]
      exact ⟨by omega, (hR c0 c1 c2 c3 _ (by omega)).2 hr, by omega⟩
  rw [C] at A
  omega

/-- No vector of large sum when every coordinate is bounded. -/
lemma bdd (b0 b1 b2 b3 b4 : ℕ)
    (hb : ∀ c0 c1 c2 c3 c4, R c0 c1 c2 c3 c4 → c0 ≤ b0 ∧ c1 ≤ b1 ∧ c2 ≤ b2 ∧ c3 ≤ b3 ∧ c4 ≤ b4)
    (N : ℕ) (hN : b0 + b1 + b2 + b3 + b4 < N) : (V R N).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro ⟨c0, c1, c2, c3⟩ h
  rw [mem_V] at h
  have := hb _ _ _ _ _ h.2
  omega

lemma lev4 (b0 b1 b2 b3 : ℕ)
    (hb : ∀ c0 c1 c2 c3 c4, R c0 c1 c2 c3 c4 → c0 ≤ b0 ∧ c1 ≤ b1 ∧ c2 ≤ b2 ∧ c3 ≤ b3)
    (h4 : ∀ c0 c1 c2 c3 c4, 2 ≤ c4 → (R c0 c1 c2 c3 (c4 + 1) ↔ R c0 c1 c2 c3 c4))
    (N : ℕ) (hN : b0 + b1 + b2 + b3 + 2 ≤ N) : (V R (N + 1)).card = (V R N).card := by
  have s0 := shift4 R 2 h4 N
  have z1 := bdd (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ c4 < 2) b0 b1 b2 b3 1
    (fun c0 c1 c2 c3 c4 h => by
      have := hb _ _ _ _ _ h.1
      have := h.2
      omega) N (by omega)
  have z2 := bdd (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ c4 ≤ 2) b0 b1 b2 b3 2
    (fun c0 c1 c2 c3 c4 h => by
      have := hb _ _ _ _ _ h.1
      have := h.2
      omega) (N + 1) (by omega)
  omega

lemma lev3 (b0 b1 b2 : ℕ)
    (hb : ∀ c0 c1 c2 c3 c4, R c0 c1 c2 c3 c4 → c0 ≤ b0 ∧ c1 ≤ b1 ∧ c2 ≤ b2)
    (h3 : ∀ c0 c1 c2 c3 c4, 2 ≤ c3 → (R c0 c1 c2 (c3 + 1) c4 ↔ R c0 c1 c2 c3 c4))
    (h4 : ∀ c0 c1 c2 c3 c4, 2 ≤ c4 → (R c0 c1 c2 c3 (c4 + 1) ↔ R c0 c1 c2 c3 c4))
    (N : ℕ) (hN : b0 + b1 + b2 + 3 ≤ N) :
    (V R (N + 2)).card + (V R N).card = 2 * (V R (N + 1)).card := by
  have s0 := shift3 R 2 h3 N
  have s1 := shift3 R 2 h3 (N + 1)
  have z1 := lev4 (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ c3 ≤ 2) b0 b1 b2 2
    (fun c0 c1 c2 c3 c4 h => by
      have := hb _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 h => and_congr_left' (h4 c0 c1 c2 c3 c4 h)) (N + 1) (by omega)
  have z2 := lev4 (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ c3 < 2) b0 b1 b2 1
    (fun c0 c1 c2 c3 c4 h => by
      have := hb _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 h => and_congr_left' (h4 c0 c1 c2 c3 c4 h)) N (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at s1 z1
  omega

lemma lev2 (b0 b1 : ℕ)
    (hb : ∀ c0 c1 c2 c3 c4, R c0 c1 c2 c3 c4 → c0 ≤ b0 ∧ c1 ≤ b1)
    (h2 : ∀ c0 c1 c2 c3 c4, 2 ≤ c2 → (R c0 c1 (c2 + 1) c3 c4 ↔ R c0 c1 c2 c3 c4))
    (h3 : ∀ c0 c1 c2 c3 c4, 2 ≤ c3 → (R c0 c1 c2 (c3 + 1) c4 ↔ R c0 c1 c2 c3 c4))
    (h4 : ∀ c0 c1 c2 c3 c4, 2 ≤ c4 → (R c0 c1 c2 c3 (c4 + 1) ↔ R c0 c1 c2 c3 c4))
    (N : ℕ) (hN : b0 + b1 + 4 ≤ N) :
    (V R (N + 3)).card + 3 * (V R (N + 1)).card = 3 * (V R (N + 2)).card + (V R N).card := by
  have s0 := shift2 R 2 h2 N
  have s1 := shift2 R 2 h2 (N + 1)
  have s2 := shift2 R 2 h2 (N + 2)
  have z1 := lev3 (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ c2 ≤ 2) b0 b1 2
    (fun c0 c1 c2 c3 c4 h => by
      have := hb _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 h => and_congr_left' (h3 c0 c1 c2 c3 c4 h))
    (fun c0 c1 c2 c3 c4 h => and_congr_left' (h4 c0 c1 c2 c3 c4 h)) (N + 1) (by omega)
  have z2 := lev3 (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ c2 < 2) b0 b1 1
    (fun c0 c1 c2 c3 c4 h => by
      have := hb _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 h => and_congr_left' (h3 c0 c1 c2 c3 c4 h))
    (fun c0 c1 c2 c3 c4 h => and_congr_left' (h4 c0 c1 c2 c3 c4 h)) N (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at s1 s2 z1
  omega

lemma lev1 (b0 : ℕ)
    (hb : ∀ c0 c1 c2 c3 c4, R c0 c1 c2 c3 c4 → c0 ≤ b0)
    (h1 : ∀ c0 c1 c2 c3 c4, 2 ≤ c1 → (R c0 (c1 + 1) c2 c3 c4 ↔ R c0 c1 c2 c3 c4))
    (h2 : ∀ c0 c1 c2 c3 c4, 2 ≤ c2 → (R c0 c1 (c2 + 1) c3 c4 ↔ R c0 c1 c2 c3 c4))
    (h3 : ∀ c0 c1 c2 c3 c4, 2 ≤ c3 → (R c0 c1 c2 (c3 + 1) c4 ↔ R c0 c1 c2 c3 c4))
    (h4 : ∀ c0 c1 c2 c3 c4, 2 ≤ c4 → (R c0 c1 c2 c3 (c4 + 1) ↔ R c0 c1 c2 c3 c4))
    (N : ℕ) (hN : b0 + 5 ≤ N) :
    (V R (N + 4)).card + 6 * (V R (N + 2)).card + (V R N).card =
      4 * (V R (N + 3)).card + 4 * (V R (N + 1)).card := by
  have s0 := shift1 R 2 h1 N
  have s1 := shift1 R 2 h1 (N + 1)
  have s2 := shift1 R 2 h1 (N + 2)
  have s3 := shift1 R 2 h1 (N + 3)
  have z1 := lev2 (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ c1 ≤ 2) b0 2
    (fun c0 c1 c2 c3 c4 h => by
      have := hb _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 h => and_congr_left' (h2 c0 c1 c2 c3 c4 h))
    (fun c0 c1 c2 c3 c4 h => and_congr_left' (h3 c0 c1 c2 c3 c4 h))
    (fun c0 c1 c2 c3 c4 h => and_congr_left' (h4 c0 c1 c2 c3 c4 h)) (N + 1) (by omega)
  have z2 := lev2 (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ c1 < 2) b0 1
    (fun c0 c1 c2 c3 c4 h => by
      have := hb _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 h => and_congr_left' (h2 c0 c1 c2 c3 c4 h))
    (fun c0 c1 c2 c3 c4 h => and_congr_left' (h3 c0 c1 c2 c3 c4 h))
    (fun c0 c1 c2 c3 c4 h => and_congr_left' (h4 c0 c1 c2 c3 c4 h)) N (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at s1 s2 s3 z1
  omega

/-- The fifth difference of the count vanishes from N = 7 on. -/
lemma lev0
    (h0 : ∀ c0 c1 c2 c3 c4, 3 ≤ c0 → (R (c0 + 1) c1 c2 c3 c4 ↔ R c0 c1 c2 c3 c4))
    (h1 : ∀ c0 c1 c2 c3 c4, 2 ≤ c1 → (R c0 (c1 + 1) c2 c3 c4 ↔ R c0 c1 c2 c3 c4))
    (h2 : ∀ c0 c1 c2 c3 c4, 2 ≤ c2 → (R c0 c1 (c2 + 1) c3 c4 ↔ R c0 c1 c2 c3 c4))
    (h3 : ∀ c0 c1 c2 c3 c4, 2 ≤ c3 → (R c0 c1 c2 (c3 + 1) c4 ↔ R c0 c1 c2 c3 c4))
    (h4 : ∀ c0 c1 c2 c3 c4, 2 ≤ c4 → (R c0 c1 c2 c3 (c4 + 1) ↔ R c0 c1 c2 c3 c4))
    (N : ℕ) (hN : 7 ≤ N) :
    (V R (N + 5)).card + 10 * (V R (N + 3)).card + 5 * (V R (N + 1)).card =
      5 * (V R (N + 4)).card + 10 * (V R (N + 2)).card + (V R N).card := by
  have s0 := shift0 R 3 h0 N
  have s1 := shift0 R 3 h0 (N + 1)
  have s2 := shift0 R 3 h0 (N + 2)
  have s3 := shift0 R 3 h0 (N + 3)
  have s4 := shift0 R 3 h0 (N + 4)
  have z1 := lev1 (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ c0 ≤ 3) 3
    (fun c0 c1 c2 c3 c4 h => h.2)
    (fun c0 c1 c2 c3 c4 h => and_congr_left' (h1 c0 c1 c2 c3 c4 h))
    (fun c0 c1 c2 c3 c4 h => and_congr_left' (h2 c0 c1 c2 c3 c4 h))
    (fun c0 c1 c2 c3 c4 h => and_congr_left' (h3 c0 c1 c2 c3 c4 h))
    (fun c0 c1 c2 c3 c4 h => and_congr_left' (h4 c0 c1 c2 c3 c4 h)) (N + 1) (by omega)
  have z2 := lev1 (fun c0 c1 c2 c3 c4 => R c0 c1 c2 c3 c4 ∧ c0 < 3) 2
    (fun c0 c1 c2 c3 c4 h => by
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 h => and_congr_left' (h1 c0 c1 c2 c3 c4 h))
    (fun c0 c1 c2 c3 c4 h => and_congr_left' (h2 c0 c1 c2 c3 c4 h))
    (fun c0 c1 c2 c3 c4 h => and_congr_left' (h3 c0 c1 c2 c3 c4 h))
    (fun c0 c1 c2 c3 c4 h => and_congr_left' (h4 c0 c1 c2 c3 c4 h)) N (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at s1 s2 s3 s4 z1
  omega

end counting

lemma inv0 : ∀ c0 c1 c2 c3 c4, 3 ≤ c0 → (mc (c0 + 1) c1 c2 c3 c4 ↔ mc c0 c1 c2 c3 c4) := by
  intro c0 c1 c2 c3 c4 h
  have e1 : 0 < c0 + 1 ↔ 0 < c0 := by omega
  have e2 : 3 ≤ c0 + 1 ↔ 3 ≤ c0 := by omega
  simp only [mc, e1, e2]

lemma inv1 : ∀ c0 c1 c2 c3 c4, 2 ≤ c1 → (mc c0 (c1 + 1) c2 c3 c4 ↔ mc c0 c1 c2 c3 c4) := by
  intro c0 c1 c2 c3 c4 h
  have e1 : 0 < c1 + 1 ↔ 0 < c1 := by omega
  have e2 : 2 ≤ c1 + 1 ↔ 2 ≤ c1 := by omega
  simp only [mc, e1, e2]

lemma inv2 : ∀ c0 c1 c2 c3 c4, 2 ≤ c2 → (mc c0 c1 (c2 + 1) c3 c4 ↔ mc c0 c1 c2 c3 c4) := by
  intro c0 c1 c2 c3 c4 h
  have e1 : 0 < c2 + 1 ↔ 0 < c2 := by omega
  have e2 : 2 ≤ c2 + 1 ↔ 2 ≤ c2 := by omega
  simp only [mc, e1, e2]

lemma inv3 : ∀ c0 c1 c2 c3 c4, 2 ≤ c3 → (mc c0 c1 c2 (c3 + 1) c4 ↔ mc c0 c1 c2 c3 c4) := by
  intro c0 c1 c2 c3 c4 h
  have e1 : 0 < c3 + 1 ↔ 0 < c3 := by omega
  have e2 : 2 ≤ c3 + 1 ↔ 2 ≤ c3 := by omega
  simp only [mc, e1, e2]

lemma inv4 : ∀ c0 c1 c2 c3 c4, 2 ≤ c4 → (mc c0 c1 c2 c3 (c4 + 1) ↔ mc c0 c1 c2 c3 c4) := by
  intro c0 c1 c2 c3 c4 h
  have e1 : 0 < c4 + 1 ↔ 0 < c4 := by omega
  have e2 : 2 ≤ c4 + 1 ↔ 2 ≤ c4 := by omega
  simp only [mc, e1, e2]

/-- The arrangements correspond to the count vectors satisfying `mc`. -/
lemma a_eq (n : ℕ) : a n = (V mc (n + 2)).card := by
  unfold a
  apply Finset.card_nbij'
    (fun s => (cnt s 1, cnt s 2 - cnt s 1, cnt s 3 - cnt s 2, cnt s 4 - cnt s 3))
    (fun c => st (n + 2) c.1 c.2.1 c.2.2.1 c.2.2.2)
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    obtain ⟨hm, hP⟩ := hs
    have he := st_eq s hm
    have m12 := cnt_mono s 1 2 (by norm_num)
    have m23 := cnt_mono s 2 3 (by norm_num)
    have m34 := cnt_mono s 3 4 (by norm_num)
    have m4 := cnt_le s 4
    have hle : cnt s 1 + (cnt s 2 - cnt s 1) + (cnt s 3 - cnt s 2) + (cnt s 4 - cnt s 3) ≤
        n + 2 := by omega
    refine (mem_V mc (n + 2) (cnt s 1) (cnt s 2 - cnt s 1) (cnt s 3 - cnt s 2)
      (cnt s 4 - cnt s 3)).2 ⟨hle, ?_⟩
    apply P_imp_mc (n + 2) _ _ _ _ hle
    rw [he]
    exact hP
  · rintro ⟨c0, c1, c2, c3⟩ hc
    rw [Finset.mem_coe, mem_V] at hc
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨st_mono _ _ _ _ _, mc_imp_P _ _ _ _ _ hc.1 hc.2⟩
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    exact st_eq s hs.1
  · rintro ⟨c0, c1, c2, c3⟩ hc
    rw [Finset.mem_coe, mem_V] at hc
    obtain ⟨h1, h2, h3, h4⟩ := card_st (n + 2) c0 c1 c2 c3 hc.1
    show (cnt (st (n + 2) c0 c1 c2 c3) 1,
      cnt (st (n + 2) c0 c1 c2 c3) 2 - cnt (st (n + 2) c0 c1 c2 c3) 1,
      cnt (st (n + 2) c0 c1 c2 c3) 3 - cnt (st (n + 2) c0 c1 c2 c3) 2,
      cnt (st (n + 2) c0 c1 c2 c3) 4 - cnt (st (n + 2) c0 c1 c2 c3) 3) = (c0, c1, c2, c3)
    rw [h1, h2, h3, h4]
    have e1 : c0 + c1 - c0 = c1 := by omega
    have e2 : c0 + c1 + c2 - (c0 + c1) = c2 := by omega
    have e3 : c0 + c1 + c2 + c3 - (c0 + c1 + c2) = c3 := by omega
    rw [e1, e2, e3]

lemma v2 : (V mc 2).card = 0 := by decide +kernel
lemma v3 : (V mc 3).card = 1 := by decide +kernel
lemma v4 : (V mc 4).card = 2 := by decide +kernel
lemma v5 : (V mc 5).card = 20 := by decide +kernel
lemma v6 : (V mc 6).card = 66 := by decide +kernel
lemma v7 : (V mc 7).card = 148 := by decide +kernel
lemma v8 : (V mc 8).card = 275 := by decide +kernel
lemma v9 : (V mc 9).card = 457 := by decide +kernel
lemma v10 : (V mc 10).card = 705 := by decide +kernel
lemma v11 : (V mc 11).card = 1031 := by decide +kernel

lemma a0 : a 0 = 0 := (a_eq 0).trans v2
/-- Controls: the entry's first nine terms a(1), ..., a(9). -/
lemma a1 : a 1 = 1 := (a_eq 1).trans v3
lemma a2 : a 2 = 2 := (a_eq 2).trans v4
lemma a3 : a 3 = 20 := (a_eq 3).trans v5
lemma a4 : a 4 = 66 := (a_eq 4).trans v6
lemma a5 : a 5 = 148 := (a_eq 5).trans v7
lemma a6 : a 6 = 275 := (a_eq 6).trans v8
lemma a7 : a 7 = 457 := (a_eq 7).trans v9
lemma a8 : a 8 = 705 := (a_eq 8).trans v10
lemma a9 : a 9 = 1031 := (a_eq 9).trans v11

lemma rec_big (k : ℕ) :
    a (k + 10) + 10 * a (k + 8) + 5 * a (k + 6) =
      5 * a (k + 9) + 10 * a (k + 7) + a (k + 5) := by
  have h := lev0 mc inv0 inv1 inv2 inv3 inv4 (k + 7) (by omega)
  have e10 := a_eq (k + 10)
  have e9 := a_eq (k + 9)
  have e8 := a_eq (k + 8)
  have e7 := a_eq (k + 7)
  have e6 := a_eq (k + 6)
  have e5 := a_eq (k + 5)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h e10 e9 e8 e7 e6 e5
  omega

lemma recur (n : ℕ) (hn : 6 < n) :
    (a n : ℤ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5) := by
  rcases Nat.lt_or_ge n 10 with h | h
  · interval_cases n <;> norm_num [a2, a3, a4, a5, a6, a7, a8, a9]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
    rw [show k + 10 - 1 = k + 9 by omega, show k + 10 - 2 = k + 8 by omega,
      show k + 10 - 3 = k + 7 by omega, show k + 10 - 4 = k + 6 by omega,
      show k + 10 - 5 = k + 5 by omega]
    have := rec_big k
    omega

lemma gf : PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) ^ 5 : PowerSeries ℤ) =
    X * (1 - 3 * X + 20 * X ^ 2 - 24 * X ^ 3 + 3 * X ^ 4 + 4 * X ^ 5) := by
  have e : PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) ^ 5 : PowerSeries ℤ) =
      PowerSeries.mk (fun n => (a n : ℤ))
      - PowerSeries.mk (fun n => (a n : ℤ)) * C 5 * X ^ 1
      + PowerSeries.mk (fun n => (a n : ℤ)) * C 10 * X ^ 2
      - PowerSeries.mk (fun n => (a n : ℤ)) * C 10 * X ^ 3
      + PowerSeries.mk (fun n => (a n : ℤ)) * C 5 * X ^ 4
      - PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 5 := by
    simp only [map_ofNat]
    ring
  have hN : (X * (1 - 3 * X + 20 * X ^ 2 - 24 * X ^ 3 + 3 * X ^ 4 + 4 * X ^ 5) :
      PowerSeries ℤ) =
      C 1 * X ^ 1 - C 3 * X ^ 2 + C 20 * X ^ 3 - C 24 * X ^ 4 + C 3 * X ^ 5 + C 4 * X ^ 6 := by
    simp only [map_one, map_ofNat]
    ring
  rw [e, hN]
  ext m
  simp only [map_add, map_sub, coeff_mul_X_pow', coeff_mk, coeff_C, coeff_mul_C]
  rcases Nat.lt_or_ge m 7 with hm | hm
  · interval_cases m <;> norm_num [a0, a1, a2, a3, a4, a5, a6]
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + 7 := ⟨m - 7, by omega⟩
    have r := recur (j + 7) (by omega)
    simp only [show 1 ≤ j + 7 by omega, show 2 ≤ j + 7 by omega, show 3 ≤ j + 7 by omega,
      show 4 ≤ j + 7 by omega, show 5 ≤ j + 7 by omega, show 6 ≤ j + 7 by omega, if_true,
      show j + 7 - 1 = j + 6 by omega, show j + 7 - 2 = j + 5 by omega,
      show j + 7 - 3 = j + 4 by omega, show j + 7 - 4 = j + 3 by omega,
      show j + 7 - 5 = j + 2 by omega, show j + 7 - 6 = j + 1 by omega] at r ⊢
    simp
    linear_combination r

theorem sol : type_of% @OMA.S_oeis_a183907.main := ⟨gf, recur⟩

end OMA.P183907

theorem OMA.solution : type_of% @OMA.S_oeis_a183907.main := OMA.P183907.sol
