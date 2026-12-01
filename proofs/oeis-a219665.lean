import OMAStatements.S_oeis_a219665
import Mathlib

namespace OMA.S_oeis_a219665.Pf
open OMA.S_oeis_a219665

theorem digit_eq (x i : ℕ) : digit x i + (i + 1) * (x / (i + 1).factorial) = x / i.factorial := by
  unfold digit
  have e : x / (i + 1).factorial = x / i.factorial / (i + 1) := by
    rw [Nat.factorial_succ, Nat.div_div_eq_div_mul, mul_comm]
  rw [e]
  exact Nat.mod_add_div _ _

theorem I1 (x : ℕ) : ∀ m, ∑ i ∈ Finset.range m, digit x i * i.factorial
    + x / m.factorial * m.factorial = x := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h := congrArg (· * m.factorial) (digit_eq x m)
    rw [Nat.factorial_succ] at h ⊢
    nlinarith

theorem I2 (x : ℕ) : ∀ m, (∑ i ∈ Finset.range m, ((digit x i * (i.factorial - 1) : ℕ) : ℤ))
    = x + ∑ i ∈ Finset.range m, ((i : ℤ) - 1) * ((x / i.factorial : ℕ) : ℤ)
      + ((x / m.factorial : ℕ) : ℤ) * ((m : ℤ) - (m.factorial : ℤ)) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h := digit_eq x m
    have hf : 1 ≤ m.factorial := Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero m)
    have h' : ((digit x m : ℕ) : ℤ) = ((x / m.factorial : ℕ) : ℤ)
        - ((m : ℤ) + 1) * ((x / (m + 1).factorial : ℕ) : ℤ) := by
      rw [← h]; push_cast; ring
    rw [Nat.cast_mul, Nat.cast_sub hf, h', Nat.factorial_succ]
    push_cast
    ring

def P (x m : ℕ) : ℕ := ∑ i ∈ Finset.range m, i * (x / (i + 1).factorial)

theorem parent_eq (x : ℕ) : parent x = P x x := by
  have h := I2 x (x + 1)
  have h0 : x / (x + 1).factorial = 0 :=
    Nat.div_eq_of_lt (lt_of_lt_of_le (Nat.lt_succ_self x) (Nat.self_le_factorial _))
  rw [h0] at h
  have : (parent x : ℤ) = (P x x : ℤ) := by
    unfold parent P
    rw [Nat.cast_sum, h, Finset.sum_range_succ', Nat.cast_sum]
    simp
  exact_mod_cast this

theorem P_ext (x m : ℕ) (hx : x < (m + 1).factorial) : ∀ k, P x (m + k) = P x m := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← add_assoc, P, Finset.sum_range_succ, ← P, ih]
    have : x / (m + k + 1).factorial = 0 := Nat.div_eq_of_lt
      (lt_of_lt_of_le hx (Nat.factorial_le (by omega)))
    rw [this]; simp

theorem parent_eq' (x m : ℕ) (hx : x < (m + 1).factorial) : parent x = P x m := by
  rw [parent_eq]
  rcases le_total m x with h | h
  · have := P_ext x m hx (x - m)
    rw [show m + (x - m) = x by omega] at this
    exact this
  · have := P_ext x x (lt_of_lt_of_le (Nat.lt_succ_self x) (Nat.self_le_factorial _)) (m - x)
    rw [show x + (m - x) = m by omega] at this
    exact this.symm


theorem parent_lt (x : ℕ) (hx : 0 < x) : parent x < x := by
  have h := I1 x (x + 1)
  have h0 : x / (x + 1).factorial = 0 :=
    Nat.div_eq_of_lt (lt_of_lt_of_le (Nat.lt_succ_self x) (Nat.self_le_factorial _))
  rw [h0, zero_mul, add_zero] at h
  unfold parent
  conv_rhs => rw [← h]
  apply Finset.sum_lt_sum
  · intro i _
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  · by_contra hc
    push Not at hc
    have : ∑ i ∈ Finset.range (x + 1), digit x i * i.factorial = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have := hc i hi
      have hf : 0 < i.factorial := Nat.factorial_pos i
      by_contra hne
      have hd : 0 < digit x i := by
        rcases Nat.eq_zero_or_pos (digit x i) with h' | h'
        · rw [h'] at hne; simp at hne
        · exact h'
      have : digit x i * (i.factorial - 1) < digit x i * i.factorial :=
        Nat.mul_lt_mul_of_pos_left (by omega) hd
      omega
    omega

theorem parent_le (x : ℕ) : parent x ≤ x := by
  rcases Nat.eq_zero_or_pos x with h | h
  · subst h; decide
  · exact (parent_lt x h).le

theorem parent_mono {x y : ℕ} (h : x ≤ y) : parent x ≤ parent y := by
  rw [parent_eq' x y (lt_of_le_of_lt h (lt_of_lt_of_le (Nat.lt_succ_self y)
    (Nat.self_le_factorial _))), parent_eq]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.div_le_div_right h)

theorem parent_add (n j : ℕ) (hj : j < n * n.factorial) :
    parent (n.factorial + j) = parent n.factorial + parent j := by
  have hs : (n + 1).factorial = n * n.factorial + n.factorial := by
    rw [Nat.factorial_succ]; ring
  rw [parent_eq' _ n (by omega), parent_eq' _ n (by omega), parent_eq' j n (by omega)]
  unfold P
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [Nat.add_div_of_dvd_right (Nat.factorial_dvd_factorial (by omega)), mul_add]

theorem parent_fact (n : ℕ) (hn : 1 ≤ n) : parent n.factorial = n.factorial - 1 := by
  unfold parent
  rw [Finset.sum_eq_single n]
  · unfold digit
    rw [Nat.div_self (Nat.factorial_pos n), Nat.mod_eq_of_lt (by omega), one_mul]
  · intro i _ hin
    unfold digit
    rcases lt_or_gt_of_ne hin with h | h
    · have : (i + 1) ∣ n.factorial / i.factorial := by
        apply Nat.dvd_div_of_mul_dvd
        rw [mul_comm, ← Nat.factorial_succ]
        exact Nat.factorial_dvd_factorial (by omega)
      rw [Nat.mod_eq_zero_of_dvd this, zero_mul]
    · rw [Nat.div_eq_of_lt ((Nat.factorial_lt (by omega)).mpr h)]
      simp
  · intro h
    exfalso; apply h
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.self_le_factorial n)

theorem parent_zero : parent 0 = 0 := by decide

theorem iter_zero (k : ℕ) : parent^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, parent_zero, ih]

theorem iter_le : ∀ k x, parent^[k] x ≤ x - k := by
  intro k
  induction k with
  | zero => intro x; simp
  | succ k ih =>
    intro x
    rw [Function.iterate_succ_apply]
    rcases Nat.eq_zero_or_pos x with h | h
    · subst h; rw [parent_zero, iter_zero]; simp
    · have := ih (parent x); have := parent_lt x h; omega

theorem depth_zero : depth 0 = 0 := by
  unfold depth
  exact Nat.sInf_eq_zero.mpr (Or.inl rfl)

theorem depth_succ (x : ℕ) (hx : 0 < x) : depth x = depth (parent x) + 1 := by
  unfold depth
  have hS : ∃ k, parent^[k] x = 0 := ⟨x, by have := iter_le x x; omega⟩
  have hT : ∃ k, parent^[k] (parent x) = 0 :=
    ⟨parent x, by have := iter_le (parent x) (parent x); omega⟩
  apply le_antisymm
  · apply Nat.sInf_le
    show parent^[_ + 1] x = 0
    rw [Function.iterate_succ_apply]
    exact Nat.sInf_mem hT
  · have hm : parent^[sInf {k | parent^[k] x = 0}] x = 0 := Nat.sInf_mem hS
    rcases Nat.exists_eq_succ_of_ne_zero (show sInf {k | parent^[k] x = 0} ≠ 0 by
      intro h0; rw [h0] at hm; simp at hm; omega) with ⟨j, hj⟩
    rw [hj, Function.iterate_succ_apply] at hm
    rw [hj]
    exact Nat.succ_le_succ (Nat.sInf_le hm)

theorem depth_iter : ∀ j x, parent^[j] x ≠ 0 → depth x = depth (parent^[j] x) + j := by
  intro j
  induction j with
  | zero => intro x _; simp
  | succ j ih =>
    intro x hx
    rw [Function.iterate_succ_apply] at hx ⊢
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with h | h
      · subst h; rw [parent_zero, iter_zero] at hx; exact absurd rfl hx
      · exact h
    rw [depth_succ x hx0, ih (parent x) hx]
    ring

end OMA.S_oeis_a219665.Pf

open OMA.S_oeis_a219665 OMA.S_oeis_a219665.Pf in
theorem OMA.solution : type_of% @OMA.S_oeis_a219665.main := by
  intro n hn
  set F := n.factorial with hFdef
  have hF6 : 6 ≤ F := by
    have := Nat.factorial_le (show 3 ≤ n by omega)
    simp [Nat.factorial] at this; omega
  have hnF : 18 ≤ n * F := by nlinarith
  have hnF' : 18 ≤ n * n.factorial := hnF
  have p0 : parent F = F - 1 := parent_fact n (by omega)
  have pj : ∀ j, j ≤ 6 → parent (F + j) = parent F + parent j := fun j hj =>
    parent_add n j (by omega)
  have p1 : parent (F + 1) = F - 1 := by
    rw [pj 1 (by norm_num), p0, show parent 1 = 0 by decide]; omega
  have p2 : parent (F + 2) = F := by
    rw [pj 2 (by norm_num), p0, show parent 2 = 1 by decide]; omega
  have p4 : parent (F + 4) = F + 1 := by
    rw [pj 4 (by norm_num), p0, show parent 4 = 2 by decide]; omega
  have p5 : parent (F + 5) = F + 1 := by
    rw [pj 5 (by norm_num), p0, show parent 5 = 2 by decide]; omega
  have p6 : parent (F + 6) = F + 4 := by
    rw [pj 6 (by norm_num), p0, show parent 6 = 5 by decide]; omega
  -- every path from above F + 1 passes through F or F + 1
  have reachC : ∀ y, F + 2 ≤ y → ∃ i, parent^[i] y = F ∨ parent^[i] y = F + 1 := by
    intro y
    induction y using Nat.strong_induction_on with
    | _ y ih =>
      intro hy
      have hm := parent_mono hy
      rw [p2] at hm
      by_cases hc : parent y ≤ F + 1
      · refine ⟨1, ?_⟩
        simp only [Function.iterate_one]; omega
      · obtain ⟨i, hi⟩ := ih (parent y) (parent_lt y (by omega)) (by omega)
        exact ⟨i + 1, by rw [Function.iterate_succ_apply]; exact hi⟩
  have inv : ∀ k y, (F + 4 ≤ y ∨ y = F + 1 ∨ y < F) →
      (F + 4 ≤ parent^[k] y ∨ parent^[k] y = F + 1 ∨ parent^[k] y < F) := by
    intro k
    induction k with
    | zero => intro y h; exact h
    | succ k ih =>
      intro y hy
      rw [Function.iterate_succ_apply]
      apply ih
      rcases hy with h | h | h
      · by_cases h6 : F + 6 ≤ y
        · have := parent_mono h6; omega
        · rcases (show y = F + 4 ∨ y = F + 5 by omega) with e | e
          · rw [e, p4]; omega
          · rw [e, p5]; omega
      · rw [h, p1]; omega
      · have := parent_le y; omega
  have notF : ∀ y, F + 4 ≤ y → ∀ k, parent^[k] y ≠ F := by
    intro y hy k hk
    have := inv k y (Or.inl hy)
    omega
  have through : ∀ y, F + 4 ≤ y → ∃ i, parent^[i] y = F + 1 := by
    intro y hy
    obtain ⟨i, hi⟩ := reachC y (by omega)
    rcases hi with h | h
    · exact absurd h (notF y hy i)
    · exact ⟨i, h⟩
  have dF : depth (F + 1) = depth F := by
    rw [depth_succ (F + 1) (by omega), depth_succ F (by omega), p0, p1]
  have dpos : 0 < depth F := by rw [depth_succ _ (by omega)]; omega
  have hmem : OnTrunk (F + 1) ∧ depth (F + 1) = depth F := by
    refine ⟨?_, dF⟩
    intro M
    obtain ⟨i, hi⟩ := through (M + F + 4) (by omega)
    exact ⟨M + F + 4, by omega, i, hi⟩
  have huniq : ∀ x, OnTrunk x ∧ depth x = depth F → x = F + 1 := by
    rintro x ⟨hx, hdx⟩
    obtain ⟨y, hy, k, hk⟩ := hx (F + 4)
    obtain ⟨i, hi⟩ := through y hy
    have hx0 : x ≠ 0 := by
      intro h0; rw [h0, depth_zero] at hdx; omega
    have e1 := depth_iter k y (by rw [hk]; exact hx0)
    have e2 := depth_iter i y (by rw [hi]; omega)
    rw [hk] at e1; rw [hi] at e2
    have hki : k = i := by omega
    rw [← hk, ← hi, hki]
  unfold trunk
  have : {x : ℕ | OnTrunk x ∧ depth x = depth F} = {F + 1} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · exact huniq x
    · rintro rfl; exact hmem
  rw [this, csInf_singleton]
