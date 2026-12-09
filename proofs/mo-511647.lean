import OMAStatements.S_mo_511647

open scoped BigOperators
open Function

namespace OMA.S_mo_511647

private def start {n : ℕ} (p : Index n) : ℕ := p.val.1.val
private def finish {n : ℕ} (p : Index n) : ℕ := p.val.2.val

private lemma endpoints {n : ℕ} (p : Index n) : start p ≤ finish p := p.property
private lemma finish_lt {n : ℕ} (p : Index n) : finish p < n := p.val.2.isLt

private def advance {n : ℕ} (k : ℕ) (u : Fin n) : Fin n :=
  ⟨(u.val + k) % n, Nat.mod_lt _ (by have := u.isLt; omega)⟩

private def sorted {n : ℕ} (u v : Fin n) : Index n :=
  ⟨(⟨min u.val v.val, (min_le_left ..).trans_lt u.isLt⟩,
    ⟨max u.val v.val, max_lt_iff.mpr ⟨u.isLt, v.isLt⟩⟩),
    (min_le_left ..).trans (le_max_left ..)⟩

private lemma sorted_of_le {n : ℕ} {u v : Fin n} (h : u ≤ v) :
    sorted u v = ⟨(u, v), h⟩ :=
  Subtype.ext (Prod.ext (Fin.ext (min_eq_left h)) (Fin.ext (max_eq_right h)))

private lemma sorted_swap {n : ℕ} (u v : Fin n) : sorted u v = sorted v u :=
  Subtype.ext (Prod.ext (Fin.ext (min_comm ..)) (Fin.ext (max_comm ..)))

private def shift {n : ℕ} (p : Index n) : Index n :=
  sorted (advance 1 p.val.1) (advance 1 p.val.2)

private lemma shift_sorted {n : ℕ} (u v : Fin n) :
    shift (sorted u v) = sorted (advance 1 u) (advance 1 v) := by
  by_cases h : u ≤ v
  · rw [sorted_of_le h]
    rfl
  · rw [sorted_swap u v, sorted_of_le (le_of_not_ge h)]
    exact sorted_swap _ _

private lemma advance_step {n : ℕ} (k : ℕ) (u : Fin n) :
    advance 1 (advance k u) = advance (k + 1) u := by
  apply Fin.ext
  change ((u.val + k) % n + 1) % n = (u.val + (k + 1)) % n
  rw [Nat.mod_add_mod, Nat.add_assoc]

private lemma shift_iterate {n : ℕ} (u v : Fin n) (k : ℕ) :
    shift^[k] (sorted u v) = sorted (advance k u) (advance k v) := by
  induction k with
  | zero =>
    have hz (w : Fin n) : advance 0 w = w := by
      apply Fin.ext
      change (w.val + 0) % n = w.val
      rw [Nat.add_zero, Nat.mod_eq_of_lt w.isLt]
    simp [hz]
  | succ k ih => rw [Function.iterate_succ_apply', ih, shift_sorted, advance_step, advance_step]

private lemma shift_period {n : ℕ} (p : Index n) : shift^[n] p = p := by
  have hadv (w : Fin n) : advance n w = w := by
    apply Fin.ext
    change (w.val + n) % n = w.val
    rw [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt w.isLt]
  have hp := shift_iterate p.val.1 p.val.2 n
  rwa [hadv, hadv, sorted_of_le p.property] at hp

private lemma shift_coordinates {n : ℕ} (p : Index n) :
    (start (shift p), finish (shift p)) =
      if finish p + 1 < n then (start p + 1, finish p + 1)
      else if start p = finish p then (0, 0) else (0, start p + 1) := by
  have hle := endpoints p
  have hlt := finish_lt p
  change (min ((start p + 1) % n) ((finish p + 1) % n),
      max ((start p + 1) % n) ((finish p + 1) % n)) = _
  by_cases h : finish p + 1 < n
  · rw [if_pos h, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega : start p + 1 < n),
      min_eq_left (by omega), max_eq_right (by omega)]
  · have hb : finish p + 1 = n := by omega
    rw [if_neg h, hb, Nat.mod_self]
    by_cases ha : start p = finish p
    · rw [if_pos ha, ha, hb, Nat.mod_self, min_self, max_self]
    · rw [if_neg ha, Nat.mod_eq_of_lt (by omega : start p + 1 < n), Nat.min_zero, Nat.max_zero]

/-- Coefficient of a column (u,v) in the interval sum indexed by (a,b). -/
private def coefficient (a b u v : ℕ) : ℤ :=
  if a = b then if v ≤ b then 1 else 0
  else if a < u ∧ v ≤ b then 1 else 0

private def coordinates (n : ℕ) : Matrix (Index n) (Index n) ℤ :=
  fun p q => coefficient (start p) (finish p) (start q) (finish q)

private lemma product_column {n : ℕ} (M : Matrix (Index n) (Index n) ℤ) (p q : Index n) :
    (M * matrix n) p q = M p (previousPair q) -
      (if 0 < finish q then M p (lastRow (previous q.val.1)) else 0) -
      (if 0 < start q then M p (lastRow (previous q.val.2)) else 0) +
      (if 0 < start q then M p (lastRow (lastIndex q.val.2)) else 0) := by
  by_cases hv : 0 < q.val.2.val <;> by_cases hu : 0 < q.val.1.val <;>
    simp [Matrix.mul_apply, matrix, finish, start, hv, hu, mul_sub, mul_add, mul_ite,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]

private lemma coefficient_step {n a b u v : ℕ} (hab : a ≤ b) (hbn : b < n)
    (huv : u ≤ v) (hvn : v < n) :
    coefficient a b (u - 1) (v - 1) -
      (if 0 < v then coefficient a b (u - 1) (n - 1) else 0) -
      (if 0 < u then coefficient a b (v - 1) (n - 1) else 0) +
      (if 0 < u then coefficient a b (n - 1) (n - 1) else 0) =
    let p := if b + 1 < n then (a + 1, b + 1) else if a = b then (0, 0) else (0, a + 1)
    coefficient p.1 p.2 u v := by
  by_cases hb : b + 1 < n
  · rw [if_pos hb]
    have hbot (i : ℕ) : coefficient a b i (n - 1) = 0 := by
      have hn : ¬ n - 1 ≤ b := by omega
      simp [coefficient, hn]
    simp only [hbot, ite_self, sub_zero, add_zero]
    have hv : v - 1 ≤ b ↔ v ≤ b + 1 := by omega
    by_cases ha : a = b
    · simp [coefficient, ha, hv]
    · have hu : a < u - 1 ↔ a + 1 < u := by omega
      simp [coefficient, ha, hv, hu]
  · rw [if_neg hb]
    have he : b = n - 1 := by omega
    have hv : v - 1 ≤ b := by omega
    by_cases ha : a = b
    · rw [if_pos ha]
      simp only [coefficient, ha, if_true, he, le_refl]
      by_cases hu : 0 < u <;> by_cases hz : 0 < v <;> simp [hu, hz] <;> omega
    · rw [if_neg ha]
      have hlast : a < n - 1 := by omega
      have htop : n - 1 ≤ b := by omega
      have hzero : 0 ≠ a + 1 := by omega
      simp only [coefficient, ha, if_false, hv, htop, and_true, hlast, if_true, hzero]
      by_cases hu : 0 < u
      · have hp : 0 < v := by omega
        simp only [if_pos hu, if_pos hp, sub_self, zero_sub]
        by_cases hlt : a < v - 1
        · have hno : ¬ v ≤ a + 1 := by omega
          simp [hlt, hno]
        · have hyes : v ≤ a + 1 := by omega
          simp [hlt, hyes, Nat.ne_of_gt hu]
      · have hno : ¬ a < u - 1 := by omega
        simp [hu, hno]

private lemma shift_product {n : ℕ} (p q : Index n) :
    (coordinates n * matrix n) p q = coordinates n (shift p) q := by
  rw [product_column]
  have hc := shift_coordinates p
  have hstep := coefficient_step (endpoints p) (finish_lt p) (endpoints q) (finish_lt q)
  change _ = coefficient (start (shift p)) (finish (shift p)) (start q) (finish q)
  rw [show coefficient (start (shift p)) (finish (shift p)) (start q) (finish q) =
      (fun t : ℕ × ℕ => coefficient t.1 t.2 (start q) (finish q))
        (start (shift p), finish (shift p)) from rfl, hc]
  exact hstep

private lemma power_product {n : ℕ} (k : ℕ) (p q : Index n) :
    (coordinates n * matrix n ^ k) p q = coordinates n (shift^[k] p) q := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mul_assoc, Matrix.mul_apply]
    simp_rw [shift_product]
    rw [← Matrix.mul_apply, ih, Function.iterate_succ_apply]

private def intervalRow {n : ℕ} (p : Index n) : Index n :=
  if start p = 0 then ⟨(p.val.2, p.val.2), le_rfl⟩
  else ⟨(previous p.val.1, p.val.2), by
    have := endpoints p
    change start p - 1 ≤ finish p
    omega⟩

private lemma interval_coefficient {n : ℕ} (p q : Index n) :
    coordinates n (intervalRow p) q =
      if start p ≤ start q ∧ finish q ≤ finish p then 1 else 0 := by
  by_cases h : start p = 0
  · simp only [intervalRow, if_pos h]
    change coefficient (finish p) (finish p) (start q) (finish q) = _
    simp [coefficient, h]
  · simp only [intervalRow, if_neg h]
    change coefficient (start p - 1) (finish p) (start q) (finish q) = _
    have hp := endpoints p
    have hne : start p - 1 ≠ finish p := by omega
    have hlt : start p - 1 < start q ↔ start p ≤ start q := by omega
    simp [coefficient, hne, hlt]

private lemma coordinates_cancel {n : ℕ} {M N : Matrix (Index n) (Index n) ℤ}
    (h : coordinates n * M = coordinates n * N) : M = N := by
  ext p j
  suffices ∀ k : ℕ, ∀ i : Index n, finish i - start i = k → M i j = N i j from
    this _ p rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro i hi
    have hs := congrArg (fun K : Matrix (Index n) (Index n) ℤ => K (intervalRow i) j) h
    simp only [Matrix.mul_apply, interval_coefficient, ite_mul, one_mul, zero_mul,
      ← Finset.sum_filter] at hs
    let s : Finset (Index n) := Finset.univ.filter fun q => start i ≤ start q ∧ finish q ≤ finish i
    change (∑ q ∈ s, M q j) = ∑ q ∈ s, N q j at hs
    have hmem : i ∈ s := by simp [s]
    have hsame : (∑ q ∈ s.erase i, M q j) = ∑ q ∈ s.erase i, N q j := by
      refine Finset.sum_congr rfl ?_
      intro q hq
      obtain ⟨hne, hq⟩ := Finset.mem_erase.mp hq
      obtain ⟨hleft, hright⟩ := (Finset.mem_filter.mp hq).2
      have hqle := endpoints q
      have hstrict : finish q - start q < k := by
        by_contra! hc
        have hstart : start q = start i := by omega
        have hfinish : finish q = finish i := by omega
        exact hne (Subtype.ext (Prod.ext (Fin.ext hstart) (Fin.ext hfinish)))
      exact ih _ hstrict q rfl
    have hM := Finset.sum_erase_add s (fun q => M q j) hmem
    have hN := Finset.sum_erase_add s (fun q => N q j) hmem
    omega

end OMA.S_mo_511647

open OMA.S_mo_511647

theorem OMA.solution : type_of% @OMA.S_mo_511647.main := by
  intro n _
  apply coordinates_cancel
  ext p q
  rw [power_product, shift_period, mul_one]
