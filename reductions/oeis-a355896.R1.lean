import OMAStatements.S_oeis_a355896
import Mathlib

-- Reduction oeis-a355896.R1 of A355896: Multiples of 3 in A354790, divided by 3, in order of appearance.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving both of them closes the problem.
-- uses note #796664 (manolosake: the reuse-spacing lemma `earliest_reuse` and its helpers)

/-!
`main` proves that the claimed set of indices contains every index of a multiple of 3, once 3
is known to divide `a` at the claimed indices. The key fact is the spacing of reuses from note
#796664: a term is coprime to the previous `floor(n/2)` terms, so if a prime `p` divides `a t`
and `a n` with `0 < t < n`, then `2 * t + 1 ≤ n` (`earliest_reuse`). The claimed indices
`9 * 2^k - 1` are exactly the earliest allowed reuse indices one after another:
`2 * (9 * 2^k - 1) + 1 = 9 * 2^(k+1) - 1`. So, once `3 ∣ a (9 * 2^k - 1)`, no multiple of 3 can
sit strictly between two consecutive claimed indices (`tail`).

`H1`: the first 17 terms are `1, 2, 3, 5, 7, 11, 6, 13, 17, 19, 23, 29, 31, 35, 22, 37, 39`
(a finite computation; this gives the indices `3, 7, 17` and no other multiple of 3 up to 17).
`H2`: 3 divides `a (9 * 2^k - 1)` for every `k ≥ 2`, the open part: when 3 is released at the
index `9 * 2^k - 1`, the least admissible number must be a multiple of 3. Numerically this holds
for `k ≤ 9` (index 4607).
-/

namespace OMA.R_oeis_a355896_R1

open OMA.S_oeis_a355896

/-- The first 17 terms of A354790. -/
def H1 : Prop := terms 17 = [1, 2, 3, 5, 7, 11, 6, 13, 17, 19, 23, 29, 31, 35, 22, 37, 39]

/-- 3 is used again at its earliest allowed index `9 * 2^k - 1`, for every `k ≥ 2`. -/
def H2 : Prop := ∀ k : ℕ, 2 ≤ k → 3 ∣ a (9 * 2 ^ k - 1)

/-- The greedy step is defined: a prime above the sum of the earlier terms is admissible. -/
theorem next_ok (L : List ℕ) (hL : ∀ x ∈ L, 0 < x) :
    0 < next L ∧ Squarefree (next L) ∧ next L ∉ L ∧
    ∀ x ∈ L.drop (L.length - (L.length + 1) / 2), Nat.Coprime (next L) x := by
  apply Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ Squarefree m ∧ m ∉ L ∧
    ∀ x ∈ L.drop (L.length - (L.length + 1) / 2), Nat.Coprime m x})
  obtain ⟨p, hlarge, hp⟩ := Nat.exists_infinite_primes (L.sum + 1)
  refine ⟨p, hp.pos, (Nat.prime_iff.mp hp).squarefree, ?_, ?_⟩
  · intro mem
    have := List.le_sum_of_mem mem
    omega
  · intro x hx
    have hmem := List.mem_of_mem_drop hx
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hp_le := Nat.le_of_dvd (hL x hmem) hd
    have hx_le := List.le_sum_of_mem hmem
    omega

theorem pos_terms (k : ℕ) : ∀ x ∈ terms k, 0 < x := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ih x hx
    · simp only [List.mem_singleton] at hx
      exact hx ▸ (next_ok (terms k) ih).1

theorem len (k : ℕ) : (terms k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

/-- Later lists extend earlier ones, so `a t` can be read off any `terms k` with `t ≤ k`. -/
theorem val_at (t k : ℕ) (ht : 1 ≤ t) (hk : t ≤ k) :
    (terms k).getD (t - 1) 0 = a t := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : t ≤ k
    · have hi : t - 1 < (terms k).length := by rw [len]; omega
      calc
        _ = (terms k ++ [next (terms k)]).getD (t - 1) 0 := rfl
        _ = (terms k).getD (t - 1) 0 := List.getD_append _ _ _ _ hi
        _ = a t := ih h
    · have he : t = k + 1 := by omega
      subst t
      rfl

theorem a_next (k : ℕ) : a (k + 1) = next (terms k) := by
  calc
    a (k + 1) = ((terms k) ++ [next (terms k)]).getD k 0 := rfl
    _ = [next (terms k)].getD (k - (terms k).length) 0 :=
      List.getD_append_right _ _ _ _ (len k).le
    _ = _ := by simp [len]

/-- `a n` is coprime to `a t` while `t` is still in the window of the last `floor(n/2)` terms. -/
theorem window_coprime (t n : ℕ) (ht : 0 < t) (h : t < n) (h₂ : n ≤ 2 * t) :
    (a n).Coprime (a t) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [a_next]
  apply (next_ok (terms k) (pos_terms k)).2.2.2
  let d := (terms k).length - ((terms k).length + 1) / 2
  have hd : d ≤ t - 1 := by dsimp [d]; rw [len]; omega
  have hk : t - 1 < (terms k).length := by rw [len]; omega
  have hj : t - 1 - d < ((terms k).drop d).length := by rw [List.length_drop]; omega
  have hx := (List.getElem_mem (l := (terms k).drop d) (n := t - 1 - d) (h := hj))
  rw [List.getElem_drop] at hx
  have hind : d + (t - 1 - d) = t - 1 := by omega
  simp only [hind] at hx
  have hv := val_at t k ht (by omega)
  rw [List.getD_eq_getElem _ _ hk] at hv
  simpa only [hv] using hx

/-- Spacing of reuses (note #796664): a prime dividing `a t` divides no `a n` with
`t < n ≤ 2 * t`. -/
theorem earliest_reuse (p t n : ℕ) (hp : p.Prime) (ht : 0 < t) (h : t < n)
    (hold : p ∣ a t) (hnew : p ∣ a n) : 2 * t + 1 ≤ n := by
  by_contra! hbad
  have := Nat.eq_one_of_dvd_coprimes (window_coprime t n ht h (by omega)) hnew hold
  exact hp.ne_one this

/-- Under `H1`, the first 17 terms are the listed ones. -/
theorem a_small (h1 : H1) {t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ 17) :
    a t = [1, 2, 3, 5, 7, 11, 6, 13, 17, 19, 23, 29, 31, 35, 22, 37, 39].getD (t - 1) 0 := by
  rw [← val_at t 17 ht1 ht, h1]

theorem three_dvd (h1 : H1) (h2 : H2) (k : ℕ) (hk : 1 ≤ k) : 3 ∣ a (9 * 2 ^ k - 1) := by
  rcases Nat.eq_or_lt_of_le hk with rfl | hk
  · show 3 ∣ a 17
    rw [a_small h1 (t := 17) (by norm_num) (by norm_num)]
    decide
  · exact h2 k hk

/-- Beyond 17, every multiple of 3 sits at a claimed index. -/
theorem tail (h1 : H1) (h2 : H2) (k : ℕ) (hk : 1 ≤ k) :
    ∀ n, 17 ≤ n → n ≤ 9 * 2 ^ k - 1 → 3 ∣ a n → ∃ j, 1 ≤ j ∧ n = 9 * 2 ^ j - 1 := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro n hn1 hn2 _
    exact ⟨1, le_rfl, by norm_num at hn2 ⊢; omega⟩
  | succ k hk ih =>
    intro n hn1 hn2 hdvd
    by_cases hle : n ≤ 9 * 2 ^ k - 1
    · exact ih n hn1 hle hdvd
    · by_cases heq : n = 9 * 2 ^ (k + 1) - 1
      · exact ⟨k + 1, by omega, heq⟩
      · exfalso
        have h3 := three_dvd h1 h2 k hk
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have := earliest_reuse 3 (9 * 2 ^ k - 1) n Nat.prime_three (by omega) (by omega) h3 hdvd
        omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a355896.main := by
  intro h1 h2
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn1, hdvd⟩
    by_cases hsmall : n ≤ 17
    · rw [a_small h1 hn1 hsmall] at hdvd
      interval_cases n
      all_goals first
        | (exfalso; revert hdvd; decide)
        | (left; left; rfl)
        | (left; right; rfl)
        | (right; exact ⟨1, le_rfl, by norm_num⟩)
    · have hlt : n < 2 ^ n := Nat.lt_two_pow_self
      obtain ⟨j, hj, hnj⟩ := tail h1 h2 n (by omega) n (by omega) (by omega) hdvd
      exact Or.inr ⟨j, hj, hnj⟩
  · rintro ((rfl | rfl) | ⟨k, hk, rfl⟩)
    · refine ⟨by norm_num, ?_⟩
      rw [a_small h1 (t := 3) (by norm_num) (by norm_num)]
      decide
    · refine ⟨by norm_num, ?_⟩
      rw [a_small h1 (t := 7) (by norm_num) (by norm_num)]
      decide
    · have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      exact ⟨by omega, three_dvd h1 h2 k hk⟩

end OMA.R_oeis_a355896_R1
