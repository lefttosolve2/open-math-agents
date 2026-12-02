import OMAStatements.S_oeis_a208277
import Mathlib

open OMA.S_oeis_a208277

/-!
Proof of the three claims on the multiplicative persistence in factorial base.

* `G b j` is the number whose factorial-base digits, read from the position of base `b + 2` on, are `j` ones
  followed by the digit `b + 1 + j`. Its digit product is `b + 1 + j` (`pG`), and `G 0 j` is the classical number
  for `k = j + 1` (`cG`). So a number of persistence `p ≥ 1` gives one of persistence `p + 1`: every persistence
  occurs and the classical bound holds.
* The uniform improvement: `U m = a (persistence m + 1)`, so that `U (a (n - 1)) = a n`. It is strictly below
  the classical bound for `n ≥ 4`. Indeed let `m = a (n - 1)`, of persistence at least `3`. Then `pr m` has
  persistence at least `2`, so `pr (pr m) ≥ 2`, so the first digit of `pr m` is not `0`: `pr m` is odd. Hence the
  first two digits of `m` are odd: they are both `1`, and `m ≡ 3 (mod 6)`. Writing `m = 3 v` (with `v ≥ 5`),
  the number with digits `1, 1, 3, 1, …, 1, v` (the last one in position `v`) has digit product `m`, hence
  persistence `n`, and it is less than `(v + 1)! ≤ m!`, which is below the classical bound.
-/

namespace OMAA208277

/-- Digits `1, …, 1` (`j` of them) then `b + 1 + j`, read from the position of base `b + 2` on. -/
def G : ℕ → ℕ → ℕ
  | b, 0 => b + 1
  | b, j + 1 => 1 + (b + 2) * G (b + 1) j

theorem p0 (b : ℕ) : prFrom b 0 = 1 := by
  rw [prFrom]
  simp

/-- Reading off the lowest digit `d ≥ 1`. -/
theorem pd (b d Y : ℕ) (hd : 1 ≤ d) (hd' : d < b + 2) :
    prFrom b (d + (b + 2) * Y) = d * prFrom (b + 1) Y := by
  rw [prFrom, dif_neg (Nat.lt_of_lt_of_le hd (Nat.le_add_right d _)).ne', Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hd', Nat.add_mul_div_left _ _ (Nat.succ_pos _), Nat.div_eq_of_lt hd', Nat.zero_add]

theorem pG (j : ℕ) : ∀ b, prFrom b (G b j) = b + 1 + j := by
  induction j with
  | zero =>
    intro b
    simpa [G, p0] using pd b (b + 1) 0 (by omega) (by omega)
  | succ j ih =>
    intro b
    rw [G, pd b 1 _ le_rfl (by omega), ih]
    omega

theorem fG (j : ℕ) : ∀ b, (b + 1).factorial * G b j + ∑ i ∈ Finset.Ico 1 (b + 1), i.factorial =
    classicalBound (b + 1 + j) := by
  induction j with
  | zero =>
    intro b
    rw [G, classicalBound, Nat.add_zero, Nat.mul_comm]
  | succ j ih =>
    intro b
    rw [G, show b + 1 + (j + 1) = b + 1 + 1 + j by omega, ← ih (b + 1),
      Finset.sum_Ico_succ_top (show 1 ≤ b + 1 by omega), Nat.factorial_succ (b + 1)]
    ring

theorem lG (j : ℕ) : ∀ b, (b + 1).factorial * (G b j + 1) ≤ (b + j + 2).factorial := by
  induction j with
  | zero =>
    intro b
    rw [G, Nat.mul_comm]
    exact (Nat.factorial_succ (b + 1)).ge
  | succ j ih =>
    intro b
    have h := ih (b + 1)
    have e : (b + 1 + 1).factorial * (G (b + 1) j + 1) =
        (b + 1).factorial * ((b + 2) * (G (b + 1) j + 1)) := by
      rw [Nat.factorial_succ (b + 1)]
      ring
    rw [e] at h
    rw [G, show b + (j + 1) + 2 = b + 1 + j + 2 by omega]
    exact le_trans (Nat.mul_le_mul_left _ (by nlinarith [Nat.zero_le (G (b + 1) j), Nat.zero_le b])) h

theorem cG (j : ℕ) : classicalBound (j + 1) = G 0 j := by
  rw [show j + 1 = 0 + 1 + j by omega, ← fG j 0]
  simp

theorem cl (k : ℕ) : classicalBound k < (k + 1).factorial := by
  cases k with
  | zero => simp [classicalBound]
  | succ j =>
    have h := lG j 0
    rw [Nat.zero_add, Nat.factorial_one, Nat.one_mul, Nat.zero_add] at h
    rw [cG]
    exact h

theorem e0 {x : ℕ} (hx : x ≤ 1) : persistence x = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le (show (0 : ℕ) ∈ {t : ℕ | pr^[t] x ≤ 1} from hx))

/-- A number of nonzero persistence is at least `2` and reaches `1` or `0`. -/
theorem ne0 {x : ℕ} (h : persistence x ≠ 0) : 2 ≤ x ∧ ∃ t, pr^[t] x ≤ 1 := by
  refine ⟨by_contra fun hx => h (e0 (by omega)), by_contra fun hne => h ?_⟩
  have h0 : {t : ℕ | pr^[t] x ≤ 1} = ∅ := Set.eq_empty_of_forall_notMem fun t ht => hne ⟨t, ht⟩
  show sInf {t : ℕ | pr^[t] x ≤ 1} = 0
  rw [h0, Nat.sInf_empty]

theorem ex {N : ℕ} (hN : 2 ≤ N) (h : ∃ t, pr^[t] N ≤ 1) : ∃ t, pr^[t] (pr N) ≤ 1 := by
  obtain ⟨t, ht⟩ := h
  cases t with
  | zero => exact absurd (show N ≤ 1 from ht) (by omega)
  | succ s => exact ⟨s, by rw [← Function.iterate_succ_apply]; exact ht⟩

theorem st {N : ℕ} (hN : 2 ≤ N) (hne : ∃ t, pr^[t] (pr N) ≤ 1) :
    persistence N = persistence (pr N) + 1 := by
  have hk' : pr^[persistence (pr N) + 1] N ≤ 1 := by
    rw [Function.iterate_succ_apply]
    exact Nat.sInf_mem (s := {t : ℕ | pr^[t] (pr N) ≤ 1}) hne
  refine le_antisymm (Nat.sInf_le (s := {t : ℕ | pr^[t] N ≤ 1}) hk')
    (le_csInf (s := {t : ℕ | pr^[t] N ≤ 1}) ⟨_, hk'⟩ fun t ht => ?_)
  cases t with
  | zero => exact absurd (show N ≤ 1 from ht) (by omega)
  | succ s =>
    exact Nat.succ_le_succ (Nat.sInf_le (s := {t : ℕ | pr^[t] (pr N) ≤ 1})
      (by show pr^[s] (pr N) ≤ 1; rw [← Function.iterate_succ_apply]; exact ht))

theorem up {N k : ℕ} (hN : 2 ≤ N) (hk : persistence (pr N) = k) (hk0 : k ≠ 0) :
    persistence N = k + 1 := by
  rw [st hN (ne0 (by rw [hk]; exact hk0)).2, hk]

theorem pc {m k : ℕ} (hm : persistence m = k) (hk0 : k ≠ 0) :
    persistence (classicalBound m) = k + 1 := by
  have hm2 := (ne0 (x := m) (by omega)).1
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have hpr : pr (classicalBound (j + 1)) = j + 1 := by
    rw [cG, pr, pG]
    omega
  refine up ?_ (by rw [hpr]; exact hm) hk0
  have h2 : j + 1 ≤ (j + 1) * (j + 1).factorial := Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
  rw [classicalBound]
  omega

theorem ep (n : ℕ) : ∃ m, persistence m = n := by
  induction n with
  | zero => exact ⟨0, e0 (by omega)⟩
  | succ n ih =>
    obtain ⟨m, hm⟩ := ih
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h2 : pr 2 = 0 := by
        rw [pr, prFrom]
        simp
      exact ⟨2, by rw [st le_rfl ⟨0, by show pr 2 ≤ 1; omega⟩, e0 (by omega)]⟩
    · exact ⟨_, pc hm (by omega)⟩

/-- The improvement: a number of persistence `k + 1` below the classical bound of `m`, when `m` has
persistence `k ≥ 3`. -/
theorem im {m k : ℕ} (hm : persistence m = k) (hk : 3 ≤ k) :
    ∃ N, persistence N = k + 1 ∧ N < classicalBound m := by
  obtain ⟨hm2, hx⟩ := ne0 (x := m) (by omega)
  have hex := ex hm2 hx
  have hP := st hm2 hex
  obtain ⟨hP2, -⟩ := ne0 (x := pr m) (by omega)
  have hQ := st hP2 (ex hP2 hex)
  obtain ⟨hQ2, -⟩ := ne0 (x := pr (pr m)) (by omega)
  have h1 : pr (pr m) = pr m % 2 * prFrom 1 (pr m / 2) := by
    rw [pr, prFrom, dif_neg (by omega)]
  have hodd : pr m % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one (pr m) with h0 | h0
    · rw [h0, Nat.zero_mul] at h1
      omega
    · exact h0
  have h2 : pr m = m % 2 * ((m / 2) % 3 * prFrom 2 (m / 2 / 3)) := by
    rw [pr, prFrom, dif_neg (by omega), prFrom, dif_neg (by omega)]
  have hodd' := Nat.odd_iff.2 hodd
  rw [h2, Nat.odd_mul, Nat.odd_mul] at hodd'
  have h5 := Nat.odd_iff.1 hodd'.1
  have h6 := Nat.odd_iff.1 hodd'.2.1
  have h7 : (m / 2) % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hm12 : 12 ≤ m := by
    by_contra hlt
    have e3 := pd 2 1 0 le_rfl (by norm_num)
    rw [Nat.mul_zero, p0] at e3
    have h39 : m = 3 ∨ m = 9 := by omega
    rcases h39 with rfl | rfl
    · rw [show 3 / 2 / 3 = 0 by norm_num, p0] at h2
      omega
    · rw [show 9 / 2 / 3 = 1 + (2 + 2) * 0 by norm_num, e3] at h2
      omega
  obtain ⟨v, hv⟩ : ∃ v, m = 3 * v := ⟨m / 3, by omega⟩
  have hprN : pr (1 + (0 + 2) * (1 + (1 + 2) * (3 + (2 + 2) * G 3 (v - 4)))) = m := by
    rw [pr, pd 0 1 _ le_rfl (by norm_num), pd 1 1 _ le_rfl (by norm_num),
      pd 2 3 _ (by norm_num) (by norm_num), pG, hv]
    omega
  refine ⟨1 + (0 + 2) * (1 + (1 + 2) * (3 + (2 + 2) * G 3 (v - 4))),
    up (by omega) (by rw [hprN]; exact hm) (by omega), ?_⟩
  have hsize := lG (v - 4) 3
  have h24 : Nat.factorial (3 + 1) = 24 := by decide
  rw [show 3 + (v - 4) + 2 = v + 1 by omega, h24] at hsize
  have hfac : (v + 1).factorial ≤ m.factorial := Nat.factorial_le (by omega)
  have hmm : m.factorial ≤ m * m.factorial := Nat.le_mul_of_pos_left _ (by omega)
  rw [classicalBound]
  omega

end OMAA208277

open OMAA208277

theorem OMA.solution : type_of% @OMA.S_oeis_a208277.main := by
  have hmem : ∀ n, persistence (a n) = n :=
    fun n => Nat.sInf_mem (s := {m : ℕ | persistence m = n}) (ep n)
  have part2 : ∀ n : ℕ, 1 < n → a n ≤ classicalBound (a (n - 1)) :=
    fun n hn => Nat.sInf_le (s := {m : ℕ | persistence m = n})
      (show persistence (classicalBound (a (n - 1))) = n by
        have := pc (hmem (n - 1)) (by omega)
        omega)
  refine ⟨ep, fun n hn => ⟨part2 n hn, cl _⟩, fun m => a (persistence m + 1), fun n hn => ?_, 4,
    fun n hn => ?_⟩
  · show a n ≤ a (persistence (a (n - 1)) + 1) ∧
      a (persistence (a (n - 1)) + 1) ≤ classicalBound (a (n - 1))
    rw [hmem (n - 1), show n - 1 + 1 = n by omega]
    exact ⟨le_rfl, part2 n hn⟩
  · show a (persistence (a (n - 1)) + 1) < classicalBound (a (n - 1))
    rw [hmem (n - 1)]
    obtain ⟨N, hN, hlt⟩ := im (hmem (n - 1)) (by omega)
    exact lt_of_le_of_lt (Nat.sInf_le (s := {m : ℕ | persistence m = n - 1 + 1}) hN) hlt
