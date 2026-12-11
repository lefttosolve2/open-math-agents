import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R2

-- Step CollatzConjecture.collatz_conjecture.R1.H2.R2.H1: hypothesis H1 of reduction CollatzConjecture.collatz_conjecture.R1.H2.R2
-- Credit: @Azuchian
--
-- Proof outline. Let m be the least element of the cycle. m is odd (else m/2 is smaller), m is not 1
-- (else n is 1, 2 or 4), and m is not 1 mod 4 (else the third iterate (3m+1)/4 is smaller). So m = 4t+3
-- and w := (3m+1)/2 = 6t+5 is odd. Walking once around the cycle from w, we track the closure identity
--   2^(sum l + e) * y = 3^(len l + 1) * w + 3 * Cf l + 2^(sum l)
-- where l lists the finished halving runs and e counts the halvings since the last odd step. Arriving
-- at m and doing the final odd step plus one halving back to w gives the word bs = l ++ [e] with last
-- run 1, and D * w = C.

namespace OMA_H1_Proof

open CollatzConjecture

/-- The cycle-equation numerator, written recursively. -/
def Cf : List ℕ → ℤ
  | [] => 0
  | b :: l => 3 ^ l.length + 2 ^ b * Cf l

lemma Cf_nonneg (l : List ℕ) : 0 ≤ Cf l := by
  induction l with
  | nil => simp [Cf]
  | cons b l ih => simp only [Cf]; positivity

lemma foldr_eq (l : List ℕ) (k : ℕ) (c : ℤ) :
    List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) (k, c) l
      = (k + l.length, 3 ^ k * Cf l + 2 ^ l.sum * c) := by
  induction l with
  | nil => simp [Cf]
  | cons b l ih =>
    rw [List.foldr_cons, ih]
    simp only [Cf, List.length_cons, List.sum_cons, Prod.mk.injEq]
    constructor
    · ring
    · ring

lemma Cf_append (l : List ℕ) (e : ℕ) : Cf (l ++ [e]) = 3 * Cf l + 2 ^ l.sum := by
  induction l with
  | nil => simp [Cf]
  | cons b l ih =>
    simp only [List.cons_append, Cf, ih, List.length_append, List.length_cons, List.length_nil,
      List.sum_cons]
    ring

lemma step_even (y : ℕ) (h : Even y) : collatzStep y = y / 2 := by
  rw [collatzStep, if_pos h]

lemma step_odd (y : ℕ) (h : ¬ Even y) : collatzStep y = 3 * y + 1 := by
  rw [collatzStep, if_neg h]

lemma even_three_mul_add_one (y : ℕ) (h : ¬ Even y) : Even (3 * y + 1) := by
  obtain ⟨t, rfl⟩ := Nat.not_even_iff_odd.mp h
  exact ⟨3 * t + 2, by ring⟩

lemma step_pos (y : ℕ) (hy : 0 < y) : 0 < collatzStep y := by
  by_cases h : Even y
  · rw [step_even y h]
    obtain ⟨r, rfl⟩ := h
    omega
  · rw [step_odd y h]
    omega

lemma iterate_pos (n : ℕ) (hn : 0 < n) : ∀ j, 0 < collatzStep^[j] n
  | 0 => hn
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    exact step_pos _ (iterate_pos n hn j)

lemma orbit_one : ∀ j, collatzStep^[j] 1 = 1 ∨ collatzStep^[j] 1 = 2 ∨ collatzStep^[j] 1 = 4
  | 0 => Or.inl rfl
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    rcases orbit_one j with h | h | h <;> rw [h] <;> decide

/-- Running form of the cycle equation along an orbit started at the odd number x. -/
def Inv (x y : ℕ) (l : List ℕ) (e : ℕ) : Prop :=
  (∀ d ∈ l, 1 ≤ d) ∧ (e = 0 → Even y) ∧
    (2 : ℤ) ^ (l.sum + e) * y = 3 ^ (l.length + 1) * x + 3 * Cf l + 2 ^ l.sum

lemma inv_start (x : ℕ) (hx : ¬ Even x) : Inv x (3 * x + 1) [] 0 := by
  refine ⟨by simp, fun _ => even_three_mul_add_one x hx, ?_⟩
  simp [Cf]

lemma inv_step (x y : ℕ) (l : List ℕ) (e : ℕ) (h : Inv x y l e) :
    ∃ l' e', Inv x (collatzStep y) l' e' := by
  obtain ⟨hl, he, heq⟩ := h
  by_cases hy : Even y
  · refine ⟨l, e + 1, hl, fun h0 => absurd h0 (by omega), ?_⟩
    rw [step_even y hy]
    obtain ⟨r, rfl⟩ := hy
    have hr : (r + r) / 2 = r := by omega
    rw [hr]
    push_cast at heq ⊢
    linear_combination heq
  · have he1 : 1 ≤ e := by
      by_contra h0
      exact hy (he (by omega))
    refine ⟨l ++ [e], 0, ?_, fun _ => ?_, ?_⟩
    · intro d hd
      rw [List.mem_append] at hd
      rcases hd with hd | hd
      · exact hl d hd
      · simp at hd
        omega
    · rw [step_odd y hy]
      exact even_three_mul_add_one y hy
    · rw [step_odd y hy, Cf_append]
      simp only [List.sum_append, List.sum_cons, List.sum_nil, List.length_append,
        List.length_cons, List.length_nil]
      push_cast
      linear_combination 3 * heq

lemma inv_iter (x : ℕ) (hx : ¬ Even x) :
    ∀ j, ∃ l e, Inv x (collatzStep^[j] (3 * x + 1)) l e
  | 0 => ⟨[], 0, inv_start x hx⟩
  | j + 1 => by
    obtain ⟨l, e, h⟩ := inv_iter x hx j
    rw [Function.iterate_succ_apply']
    exact inv_step _ _ _ _ h

end OMA_H1_Proof

open CollatzConjecture OMA_H1_Proof in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2.H1 := by
  intro n k hn hk hcyc hn1 hn2 hn4
  have hper : Function.IsPeriodicPt collatzStep k n := hcyc
  -- the orbit of n as a finite set, and its least element m = T^[i] n
  set S : Finset ℕ := (Finset.range k).image (fun i => collatzStep^[i] n) with hS
  have hmem : ∀ j, collatzStep^[j] n ∈ S := fun j =>
    Finset.mem_image.mpr ⟨j % k, Finset.mem_range.mpr (Nat.mod_lt _ hk), hper.iterate_mod_apply j⟩
  have hne : S.Nonempty := ⟨_, hmem 0⟩
  set m := S.min' hne with hm
  obtain ⟨i, hik, hi⟩ := Finset.mem_image.mp (S.min'_mem hne)
  rw [Finset.mem_range] at hik
  rw [← hm] at hi
  have hmin : ∀ j, m ≤ collatzStep^[j] m := by
    intro j
    have h := S.min'_le _ (hmem (j + i))
    rw [← hm, Function.iterate_add_apply, hi] at h
    exact h
  have hmpos : 0 < m := by rw [← hi]; exact iterate_pos n hn i
  have hmk : collatzStep^[k] m = m := by
    rw [← hi, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hcyc]
  -- m is odd
  have hmodd : ¬ Even m := by
    intro he
    have h1 := hmin 1
    rw [Function.iterate_one, step_even m he] at h1
    obtain ⟨r, hr⟩ := he
    omega
  -- m is not 1, since n lies on the orbit of m
  have hm1 : m ≠ 1 := by
    intro h1
    have hn' : collatzStep^[k - i] m = n := by
      rw [← hi, ← Function.iterate_add_apply, Nat.sub_add_cancel hik.le, hcyc]
    rw [h1] at hn'
    rcases orbit_one (k - i) with h | h | h <;> rw [h] at hn' <;> omega
  have hm2 : m % 2 = 1 := by
    rcases Nat.even_or_odd m with h | h
    · exact absurd h hmodd
    · exact Nat.odd_iff.mp h
  -- m is 3 mod 4
  have hm3 : m % 4 = 3 := by
    by_contra h4
    have hm' : m = 4 * (m / 4) + 1 := by omega
    set t := m / 4
    have ht : 1 ≤ t := by omega
    have h3 := hmin 3
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at h3
    rw [hm'] at h3
    rw [step_odd (4 * t + 1) (Nat.not_even_iff_odd.mpr ⟨2 * t, by ring⟩),
      step_even (3 * (4 * t + 1) + 1) ⟨6 * t + 2, by ring⟩] at h3
    have e1 : (3 * (4 * t + 1) + 1) / 2 = 6 * t + 2 := by omega
    rw [e1, step_even (6 * t + 2) ⟨3 * t + 1, by ring⟩] at h3
    omega
  have hm' : m = 4 * (m / 4) + 3 := by omega
  set t := m / 4
  have hTm : collatzStep m = 12 * t + 10 := by rw [step_odd m hmodd]; omega
  have hTTm : collatzStep (12 * t + 10) = 6 * t + 5 := by
    rw [step_even _ ⟨6 * t + 5, by ring⟩]; omega
  have hw : collatzStep^[2] m = 6 * t + 5 := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hTm, hTTm]
  have hwodd : ¬ Even (6 * t + 5) := Nat.not_even_iff_odd.mpr ⟨3 * t + 2, by ring⟩
  -- the period is at least 3
  have hk3 : 3 ≤ k := by
    by_contra hk3
    interval_cases k
    · rw [Function.iterate_one, hTm] at hmk; omega
    · rw [hw] at hmk; omega
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  have hmw : collatzStep^[j] (3 * (6 * t + 5) + 1) = m := by
    rw [← step_odd _ hwodd, ← Function.iterate_succ_apply, ← hw, ← Function.iterate_add_apply]
    exact hmk
  obtain ⟨l, e, hl, he, heq⟩ := inv_iter (6 * t + 5) hwodd j
  rw [hmw] at he heq
  have he1 : 1 ≤ e := by
    by_contra h0
    exact hmodd (he (by omega))
  have key : ((2 : ℤ) ^ ((l ++ [e]).sum + 1) - (3 : ℤ) ^ ((l ++ [e]).length + 1)) * ((6 * t + 5 : ℕ) : ℤ)
      = Cf (l ++ [e] ++ [1]) := by
    rw [Cf_append, Cf_append]
    simp only [List.sum_append, List.sum_cons, List.sum_nil, List.length_append,
      List.length_cons, List.length_nil]
    rw [hm'] at heq
    push_cast at heq ⊢
    linear_combination 3 * heq
  have hCpos : 0 < Cf (l ++ [e] ++ [1]) := by
    rw [Cf_append]
    have h0 := Cf_nonneg (l ++ [e])
    have h1 : (0 : ℤ) < 2 ^ (l ++ [e]).sum := by positivity
    linarith
  refine ⟨l ++ [e], ?_⟩
  dsimp only
  rw [foldr_eq]
  simp only [pow_zero, one_mul, mul_zero, add_zero]
  refine ⟨by simp, ?_, ?_, Dvd.intro _ key⟩
  · intro d hd
    rw [List.mem_append] at hd
    rcases hd with hd | hd
    · exact hl d hd
    · simp at hd
      omega
  · by_contra h
    have h' : (2 : ℤ) ^ ((l ++ [e]).sum + 1) - (3 : ℤ) ^ ((l ++ [e]).length + 1) ≤ 0 := not_lt.mp h
    have := mul_nonpos_of_nonpos_of_nonneg h' (Int.natCast_nonneg (6 * t + 5))
    linarith
