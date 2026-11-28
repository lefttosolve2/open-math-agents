import OMAStatements.S_oeis_a299641
import Mathlib

/-!
# A299641: refutation of the entry's conjectures, taken together

Write T(n) = 17*(n div 4) + (0, 4, 8, 13)[n mod 4]. By induction on n, before step n the placed
numbers are exactly 1, ..., T(n) together with the sums es(k), k < n, and
17k + 9 ≤ es(k) ≤ 17k + 12. So a sum es(k) is met again only in the window T(n)+1, ..., T(n)+5
of a step n = 4k + 2:
* if n mod 4 ≠ 2, none of T(n)+1, ..., T(n)+4 is placed, they are a, b, c, d, and
  es(n) = 4*T(n) + 10 lies in 17n + 9 .. 17n + 12;
* if n = 4q + 2, exactly one of T(n)+1, ..., T(n)+4 is placed, namely es(q); a, b, c, d are
  the other four numbers up to T(n)+5, and es(n) = 5*T(n) + 15 - es(q) lies in the same range.
In both cases d(n) = T(n+1), which gives Wu's recurrence and g.f. (`recur`, `gf`: true).
The same description gives es(1) = 26, then es(6) = 114 (step 6 skips 26), then step 26, which
skips 114 and places 111, 112, 113, 115. So c(26) = 113, and the inequality
17*27 - 3 - 4*c(26) ≤ 3 of the entry's Comments fails: the left side is 4.
-/

namespace OMA.P299641

open OMA.S_oeis_a299641 PowerSeries

lemma leastNew_eq (S : Finset ℕ) (m : ℕ) (hm : 0 < m) (hnot : m ∉ S)
    (hlow : ∀ j, 0 < j → j < m → j ∈ S) : leastNew S = m := by
  unfold leastNew
  apply le_antisymm
  · exact Nat.sInf_le (show m ∈ {k : ℕ | 0 < k ∧ k ∉ S} from ⟨hm, hnot⟩)
  · apply le_csInf (show ({k : ℕ | 0 < k ∧ k ∉ S}).Nonempty from ⟨m, hm, hnot⟩)
    rintro k ⟨hk, hkS⟩
    by_contra h
    exact hkS (hlow k hk (by omega))

/-- One step, when the four least new numbers are known. -/
lemma step_gen (S : Finset ℕ) (a b c d : ℕ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hcd : c < d)
    (hmem : ∀ j, 0 < j → j < d → j ≠ a → j ≠ b → j ≠ c → j ∈ S)
    (hna : a ∉ S) (hnb : b ∉ S) (hnc : c ∉ S) (hnd : d ∉ S) :
    stepA S = a ∧ stepB S = b ∧ stepC S = c ∧ stepD S = d := by
  have hA : stepA S = a :=
    leastNew_eq S a ha hna (fun j hj hlt => hmem j hj (by omega) (by omega) (by omega) (by omega))
  have hB : stepB S = b := by
    unfold stepB
    rw [hA]
    refine leastNew_eq _ b (by omega) ?_ ?_
    · simp only [Finset.mem_insert, not_or]
      exact ⟨by omega, hnb⟩
    · intro j hj hlt
      simp only [Finset.mem_insert]
      by_cases h : j = a
      · exact Or.inl h
      · exact Or.inr (hmem j hj (by omega) h (by omega) (by omega))
  have hC : stepC S = c := by
    unfold stepC
    rw [hB, hA]
    refine leastNew_eq _ c (by omega) ?_ ?_
    · simp only [Finset.mem_insert, not_or]
      exact ⟨by omega, by omega, hnc⟩
    · intro j hj hlt
      simp only [Finset.mem_insert]
      by_cases h : j = b
      · exact Or.inl h
      · by_cases h' : j = a
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr (hmem j hj (by omega) h' h (by omega)))
  have hD : stepD S = d := by
    unfold stepD
    rw [hC, hB, hA]
    refine leastNew_eq _ d (by omega) ?_ ?_
    · simp only [Finset.mem_insert, not_or]
      exact ⟨by omega, by omega, by omega, hnd⟩
    · intro j hj hlt
      simp only [Finset.mem_insert]
      by_cases h : j = c
      · exact Or.inl h
      · by_cases h' : j = b
        · exact Or.inr (Or.inl h')
        · by_cases h'' : j = a
          · exact Or.inr (Or.inr (Or.inl h''))
          · exact Or.inr (Or.inr (Or.inr (hmem j hj hlt h'' h' h)))
  exact ⟨hA, hB, hC, hD⟩

/-- Everything up to T(n) is placed before step n: T(4q + r) = 17q + (0, 4, 8, 13)[r]. -/
def T (n : ℕ) : ℕ := 17 * (n / 4) + 4 * (n % 4) + n % 4 / 3

/-- The sum placed at the end of step n. -/
noncomputable def es (n : ℕ) : ℕ :=
  stepA (placed n) + stepB (placed n) + stepC (placed n) + stepD (placed n)

lemma placed_succ (n : ℕ) : placed (n + 1) = insert (es n) (insert (stepD (placed n))
    (insert (stepC (placed n)) (insert (stepB (placed n))
      (insert (stepA (placed n)) (placed n))))) := rfl

/-- The invariant: what is placed before step n, where the earlier sums are, and the earlier
values of d. -/
abbrev Invt (n : ℕ) : Prop :=
  (∀ x, x ∈ placed n ↔ (0 < x ∧ x ≤ T n) ∨ ∃ k, k < n ∧ x = es k) ∧
  (∀ k, k < n → 17 * k + 9 ≤ es k ∧ es k ≤ 17 * k + 12) ∧
  (∀ k, k < n → stepD (placed k) = T (k + 1))

lemma finish (n a b c d : ℕ) (ih : Invt n)
    (hA : stepA (placed n) = a) (hB : stepB (placed n) = b) (hC : stepC (placed n) = c)
    (hD : stepD (placed n) = d)
    (ha : T n < a ∧ a ≤ T (n + 1)) (hb : T n < b ∧ b ≤ T (n + 1))
    (hc : T n < c ∧ c ≤ T (n + 1)) (hd : d = T (n + 1)) (_hTT : T n < T (n + 1))
    (hcover : ∀ x, T n < x → x ≤ T (n + 1) →
      x = a ∨ x = b ∨ x = c ∨ x = d ∨ ∃ k, k < n ∧ x = es k)
    (hsum : 17 * n + 9 ≤ a + b + c + d ∧ a + b + c + d ≤ 17 * n + 12) : Invt (n + 1) := by
  obtain ⟨hmem, he, hdd⟩ := ih
  have hen : es n = a + b + c + d := by
    unfold es
    rw [hA, hB, hC, hD]
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [placed_succ, hA, hB, hC, hD]
    simp only [Finset.mem_insert, hmem x]
    constructor
    · rintro (h | h | h | h | h | ⟨h1, h2⟩ | ⟨k, hk, hx⟩)
      · exact Or.inr ⟨n, Nat.lt_succ_self n, h⟩
      · left
        omega
      · left
        omega
      · left
        omega
      · left
        omega
      · left
        omega
      · exact Or.inr ⟨k, by omega, hx⟩
    · rintro (⟨h1, h2⟩ | ⟨k, hk, hx⟩)
      · by_cases hx : x ≤ T n
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, hx⟩)))))
        · rcases hcover x (by omega) h2 with h | h | h | h | ⟨k, hk, h⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, h⟩)))))
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, h, hx⟩)))))
        · left
          rw [hx, h]
  · intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
    · exact he k h
    · rw [h, hen]
      exact hsum
  · intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
    · exact hdd k h
    · rw [h, hD, hd]

lemma inv_all : ∀ n, Invt n := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro x
      constructor
      · intro h
        rw [show placed 0 = ∅ from rfl] at h
        exact absurd h (Finset.notMem_empty x)
      · rintro (⟨h1, h2⟩ | ⟨k, hk, _⟩)
        · have h0 : T 0 = 0 := by simp [T]
          omega
        · omega
    · intro k hk
      omega
    · intro k hk
      omega
  | succ n ih =>
    have ih' := ih
    have hTn : T n = 17 * (n / 4) + 4 * (n % 4) + n % 4 / 3 := rfl
    have hTn1 : T (n + 1) = 17 * ((n + 1) / 4) + 4 * ((n + 1) % 4) + (n + 1) % 4 / 3 := rfl
    obtain ⟨hmem, he, hdd⟩ := ih
    have hlow : ∀ j, 0 < j → j ≤ T n → j ∈ placed n :=
      fun j h1 h2 => (hmem j).2 (Or.inl ⟨h1, h2⟩)
    have hfree : ∀ x, T n < x → x ∈ placed n →
        ∃ k, k < n ∧ x = es k ∧ 17 * k + 9 ≤ x ∧ x ≤ 17 * k + 12 := by
      intro x hx hxS
      rcases (hmem x).1 hxS with h | ⟨k, hk, hxk⟩
      · omega
      · have := he k hk
        exact ⟨k, hk, hxk, by omega, by omega⟩
    by_cases hr : n % 4 = 2
    · have hq : n / 4 < n := by omega
      have hs := he (n / 4) hq
      have hsS : es (n / 4) ∈ placed n := (hmem _).2 (Or.inr ⟨n / 4, hq, rfl⟩)
      have hother : ∀ x, T n < x → x ≤ T n + 5 → x ≠ es (n / 4) → x ∉ placed n := by
        intro x h1 h2 h3 hxS
        obtain ⟨k, hk, hxk, hk1, hk2⟩ := hfree x h1 hxS
        have hkq : k = n / 4 := by omega
        rw [hkq] at hxk
        exact h3 hxk
      have hcase : es (n / 4) = T n + 1 ∨ es (n / 4) = T n + 2 ∨ es (n / 4) = T n + 3 ∨
          es (n / 4) = T n + 4 := by omega
      have hin : ∀ j, 0 < j → j ≤ T n ∨ j = es (n / 4) → j ∈ placed n := by
        intro j h1 h2
        rcases h2 with h2 | h2
        · exact hlow j h1 h2
        · rw [h2]
          exact hsS
      rcases hcase with hc | hc | hc | hc
      · obtain ⟨hA, hB, hC, hD⟩ := step_gen (placed n) (T n + 2) (T n + 3) (T n + 4) (T n + 5)
          (by omega) (by omega) (by omega) (by omega)
          (fun j h1 h2 h3 h4 h5 => hin j h1 (by omega))
          (hother _ (by omega) (by omega) (by omega)) (hother _ (by omega) (by omega) (by omega))
          (hother _ (by omega) (by omega) (by omega)) (hother _ (by omega) (by omega) (by omega))
        exact finish n _ _ _ _ ih' hA hB hC hD (by omega) (by omega) (by omega) (by omega)
          (by omega)
          (fun x h1 h2 => by
            have hx : x = T n + 1 ∨ x = T n + 2 ∨ x = T n + 3 ∨ x = T n + 4 ∨ x = T n + 5 := by
              omega
            rcases hx with h | h | h | h | h
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨n / 4, hq, by omega⟩)))
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h))))
          (by omega)
      · obtain ⟨hA, hB, hC, hD⟩ := step_gen (placed n) (T n + 1) (T n + 3) (T n + 4) (T n + 5)
          (by omega) (by omega) (by omega) (by omega)
          (fun j h1 h2 h3 h4 h5 => hin j h1 (by omega))
          (hother _ (by omega) (by omega) (by omega)) (hother _ (by omega) (by omega) (by omega))
          (hother _ (by omega) (by omega) (by omega)) (hother _ (by omega) (by omega) (by omega))
        exact finish n _ _ _ _ ih' hA hB hC hD (by omega) (by omega) (by omega) (by omega)
          (by omega)
          (fun x h1 h2 => by
            have hx : x = T n + 1 ∨ x = T n + 2 ∨ x = T n + 3 ∨ x = T n + 4 ∨ x = T n + 5 := by
              omega
            rcases hx with h | h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨n / 4, hq, by omega⟩)))
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h))))
          (by omega)
      · obtain ⟨hA, hB, hC, hD⟩ := step_gen (placed n) (T n + 1) (T n + 2) (T n + 4) (T n + 5)
          (by omega) (by omega) (by omega) (by omega)
          (fun j h1 h2 h3 h4 h5 => hin j h1 (by omega))
          (hother _ (by omega) (by omega) (by omega)) (hother _ (by omega) (by omega) (by omega))
          (hother _ (by omega) (by omega) (by omega)) (hother _ (by omega) (by omega) (by omega))
        exact finish n _ _ _ _ ih' hA hB hC hD (by omega) (by omega) (by omega) (by omega)
          (by omega)
          (fun x h1 h2 => by
            have hx : x = T n + 1 ∨ x = T n + 2 ∨ x = T n + 3 ∨ x = T n + 4 ∨ x = T n + 5 := by
              omega
            rcases hx with h | h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨n / 4, hq, by omega⟩)))
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h))))
          (by omega)
      · obtain ⟨hA, hB, hC, hD⟩ := step_gen (placed n) (T n + 1) (T n + 2) (T n + 3) (T n + 5)
          (by omega) (by omega) (by omega) (by omega)
          (fun j h1 h2 h3 h4 h5 => hin j h1 (by omega))
          (hother _ (by omega) (by omega) (by omega)) (hother _ (by omega) (by omega) (by omega))
          (hother _ (by omega) (by omega) (by omega)) (hother _ (by omega) (by omega) (by omega))
        exact finish n _ _ _ _ ih' hA hB hC hD (by omega) (by omega) (by omega) (by omega)
          (by omega)
          (fun x h1 h2 => by
            have hx : x = T n + 1 ∨ x = T n + 2 ∨ x = T n + 3 ∨ x = T n + 4 ∨ x = T n + 5 := by
              omega
            rcases hx with h | h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨n / 4, hq, by omega⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h))))
          (by omega)
    · have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 3 := by omega
      have hT4 : T (n + 1) = T n + 4 := by
        rcases h4 with h4 | h4 | h4 <;> omega
      have hsum' : 17 * n + 9 ≤ 4 * T n + 10 ∧ 4 * T n + 10 ≤ 17 * n + 12 := by
        rcases h4 with h4 | h4 | h4 <;> omega
      have hnot : ∀ x, T n < x → x ≤ T n + 4 → x ∉ placed n := by
        intro x h1 h2 hxS
        obtain ⟨k, hk, hxk, hk1, hk2⟩ := hfree x h1 hxS
        rcases h4 with h4 | h4 | h4 <;>
          rcases Nat.lt_trichotomy k (n / 4) with h | h | h <;> omega
      obtain ⟨hA, hB, hC, hD⟩ := step_gen (placed n) (T n + 1) (T n + 2) (T n + 3) (T n + 4)
        (by omega) (by omega) (by omega) (by omega)
        (fun j h1 h2 h3 h4 h5 => hlow j h1 (by omega))
        (hnot _ (by omega) (by omega)) (hnot _ (by omega) (by omega))
        (hnot _ (by omega) (by omega)) (hnot _ (by omega) (by omega))
      exact finish n _ _ _ _ ih' hA hB hC hD (by omega) (by omega) (by omega) (by omega)
        (by omega)
        (fun x h1 h2 => by
          have hx : x = T n + 1 ∨ x = T n + 2 ∨ x = T n + 3 ∨ x = T n + 4 := by omega
          rcases hx with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h))))
        (by omega)

/-- The closed form: d(n) = T(n + 1). -/
lemma d_eq (n : ℕ) : d n = T (n + 1) := by
  unfold d
  obtain ⟨_, _, h⟩ := inv_all (n + 1)
  exact h n (Nat.lt_succ_self n)

/-- Controls: the entry's first nine terms. -/
lemma d0 : d 0 = 4 := by rw [d_eq]; norm_num [T]
lemma d1 : d 1 = 8 := by rw [d_eq]; norm_num [T]
lemma d2 : d 2 = 13 := by rw [d_eq]; norm_num [T]
lemma d3 : d 3 = 17 := by rw [d_eq]; norm_num [T]
lemma d4 : d 4 = 21 := by rw [d_eq]; norm_num [T]
lemma d5 : d 5 = 25 := by rw [d_eq]; norm_num [T]
lemma d6 : d 6 = 30 := by rw [d_eq]; norm_num [T]
lemma d7 : d 7 = 34 := by rw [d_eq]; norm_num [T]
lemma d8 : d 8 = 38 := by rw [d_eq]; norm_num [T]

lemma recur (n : ℕ) (hn : 4 < n) : (d n : ℤ) = d (n - 1) + d (n - 4) - d (n - 5) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  rw [show k + 5 - 1 = k + 4 by omega, show k + 5 - 4 = k + 1 by omega,
    show k + 5 - 5 = k by omega, d_eq, d_eq, d_eq, d_eq]
  have h1 : T (k + 5 + 1) = 17 * ((k + 5 + 1) / 4) + 4 * ((k + 5 + 1) % 4) +
      (k + 5 + 1) % 4 / 3 := rfl
  have h2 : T (k + 4 + 1) = 17 * ((k + 4 + 1) / 4) + 4 * ((k + 4 + 1) % 4) +
      (k + 4 + 1) % 4 / 3 := rfl
  have h3 : T (k + 1 + 1) = 17 * ((k + 1 + 1) / 4) + 4 * ((k + 1 + 1) % 4) +
      (k + 1 + 1) % 4 / 3 := rfl
  have h4 : T (k + 1) = 17 * ((k + 1) / 4) + 4 * ((k + 1) % 4) + (k + 1) % 4 / 3 := rfl
  omega

lemma gf : PowerSeries.mk (fun n => (d n : ℤ)) * (X ^ 5 - X ^ 4 - X + 1 : PowerSeries ℤ) =
    4 * X ^ 3 + 5 * X ^ 2 + 4 * X + 4 := by
  have e : PowerSeries.mk (fun n => (d n : ℤ)) * (X ^ 5 - X ^ 4 - X + 1 : PowerSeries ℤ) =
      PowerSeries.mk (fun n => (d n : ℤ)) * X ^ 5
      - PowerSeries.mk (fun n => (d n : ℤ)) * X ^ 4
      - PowerSeries.mk (fun n => (d n : ℤ)) * X ^ 1
      + PowerSeries.mk (fun n => (d n : ℤ)) := by
    ring
  have hN : (4 * X ^ 3 + 5 * X ^ 2 + 4 * X + 4 : PowerSeries ℤ) =
      C 4 * X ^ 3 + C 5 * X ^ 2 + C 4 * X ^ 1 + C 4 := by
    simp only [map_ofNat]
    ring
  rw [e, hN]
  ext m
  simp only [map_add, map_sub, coeff_mul_X_pow', coeff_mk, coeff_C]
  rcases Nat.lt_or_ge m 5 with hm | hm
  · interval_cases m <;> norm_num [d0, d1, d2, d3, d4]
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + 5 := ⟨m - 5, by omega⟩
    have r := recur (j + 5) (by omega)
    simp only [show 1 ≤ j + 5 by omega, show 2 ≤ j + 5 by omega, show 3 ≤ j + 5 by omega,
      show 4 ≤ j + 5 by omega, show 5 ≤ j + 5 by omega, if_true,
      show j + 5 - 1 = j + 4 by omega, show j + 5 - 2 = j + 3 by omega,
      show j + 5 - 3 = j + 2 by omega, show j + 5 - 4 = j + 1 by omega,
      show j + 5 - 5 = j by omega] at r ⊢
    simp
    linear_combination r

lemma mem_low (n j : ℕ) (h1 : 0 < j) (h2 : j ≤ T n) : j ∈ placed n := by
  obtain ⟨hmem, _, _⟩ := inv_all n
  exact (hmem j).2 (Or.inl ⟨h1, h2⟩)

lemma mem_es (n k : ℕ) (hk : k < n) : es k ∈ placed n := by
  obtain ⟨hmem, _, _⟩ := inv_all n
  exact (hmem _).2 (Or.inr ⟨k, hk, rfl⟩)

lemma es_bounds (k : ℕ) : 17 * k + 9 ≤ es k ∧ es k ≤ 17 * k + 12 := by
  obtain ⟨_, he, _⟩ := inv_all (k + 1)
  exact he k (Nat.lt_succ_self k)

lemma notmem (n x : ℕ) (hx : T n < x) (hne : ∀ k, k < n → x ≠ es k) : x ∉ placed n := by
  obtain ⟨hmem, _, _⟩ := inv_all n
  intro h
  rcases (hmem x).1 h with h' | ⟨k, hk, hxk⟩
  · omega
  · exact hne k hk hxk

/-- Step 1 places 5, 6, 7, 8 and their sum 26. -/
lemma es1 : es 1 = 26 := by
  have hT : T 1 = 4 := by norm_num [T]
  have hne : ∀ x, 5 ≤ x → x ≤ 8 → ∀ k, k < 1 → x ≠ es k := by
    intro x hx1 hx2 k hk hx
    have := es_bounds k
    omega
  obtain ⟨hA, hB, hC, hD⟩ := step_gen (placed 1) 5 6 7 8
    (by omega) (by omega) (by omega) (by omega)
    (fun j h1 h2 h3 h4 h5 => mem_low 1 j h1 (by omega))
    (notmem 1 5 (by omega) (hne 5 (by omega) (by omega)))
    (notmem 1 6 (by omega) (hne 6 (by omega) (by omega)))
    (notmem 1 7 (by omega) (hne 7 (by omega) (by omega)))
    (notmem 1 8 (by omega) (hne 8 (by omega) (by omega)))
  norm_num [es, hA, hB, hC, hD]

/-- Step 6 meets the sum 26 of step 1: it places 27, 28, 29, 30 and their sum 114. -/
lemma es6 : es 6 = 114 := by
  have hT : T 6 = 25 := by norm_num [T]
  have h26 : (26 : ℕ) ∈ placed 6 := by
    have := mem_es 6 1 (by omega)
    rwa [es1] at this
  have hne : ∀ x, 27 ≤ x → x ≤ 30 → ∀ k, k < 6 → x ≠ es k := by
    intro x hx1 hx2 k hk hx
    have := es_bounds k
    by_cases h1 : k = 1
    · rw [h1, es1] at hx
      omega
    · omega
  obtain ⟨hA, hB, hC, hD⟩ := step_gen (placed 6) 27 28 29 30
    (by omega) (by omega) (by omega) (by omega)
    (fun j h1 h2 h3 h4 h5 => by
      by_cases hj : j ≤ 25
      · exact mem_low 6 j h1 (by omega)
      · have h : j = 26 := by omega
        rw [h]
        exact h26)
    (notmem 6 27 (by omega) (hne 27 (by omega) (by omega)))
    (notmem 6 28 (by omega) (hne 28 (by omega) (by omega)))
    (notmem 6 29 (by omega) (hne 29 (by omega) (by omega)))
    (notmem 6 30 (by omega) (hne 30 (by omega) (by omega)))
  norm_num [es, hA, hB, hC, hD]

/-- Step 26 meets the sum 114 of step 6: it places 111, 112, 113, 115. (The step number is a
variable here so that nothing tries to unfold `placed 26`.) -/
lemma c_at (n : ℕ) (hn : n = 26) : stepC (placed n) = 113 := by
  have hT : T n = 110 := by
    rw [hn]
    norm_num [T]
  have h114 : (114 : ℕ) ∈ placed n := by
    have := mem_es n 6 (by omega)
    rwa [es6] at this
  have hne : ∀ x, 111 ≤ x → x ≤ 115 → x ≠ 114 → ∀ k, k < n → x ≠ es k := by
    intro x hx1 hx2 hx3 k hk hx
    have := es_bounds k
    by_cases h6 : k = 6
    · rw [h6, es6] at hx
      omega
    · omega
  obtain ⟨hA, hB, hC, hD⟩ := step_gen (placed n) 111 112 113 115
    (by omega) (by omega) (by omega) (by omega)
    (fun j h1 h2 h3 h4 h5 => by
      by_cases hj : j ≤ 110
      · exact mem_low n j h1 (by omega)
      · have h : j = 114 := by omega
        rw [h]
        exact h114)
    (notmem n 111 (by omega) (hne 111 (by omega) (by omega) (by omega)))
    (notmem n 112 (by omega) (hne 112 (by omega) (by omega) (by omega)))
    (notmem n 113 (by omega) (hne 113 (by omega) (by omega) (by omega)))
    (notmem n 115 (by omega) (hne 115 (by omega) (by omega) (by omega)))
  exact hC

/-- c(26) = 113. -/
lemma c26 : c 26 = 113 := by
  unfold c
  exact c_at 26 rfl

end OMA.P299641

/-- The entry's conjectures, taken together, are false: the inequality for c fails at n = 26,
where 17*27 - 3 - 4*113 = 4 > 3. (Wu's recurrence and g.f. are true: `recur` and `gf` above.) -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a299641.main) := by
  intro h
  have h26 := (h.1 26).2.2.1.2
  rw [OMA.P299641.c26] at h26
  norm_num at h26
