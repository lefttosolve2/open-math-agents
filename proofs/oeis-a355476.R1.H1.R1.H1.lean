import OMAReductions.R_oeis_a355476_R1_H1_R1

namespace DivisorMultiplicity
open OMA.S_oeis_a355476

private def past : ℕ → List ℕ
  | 0 => []
  | n+1 => terms n

private def value (n : ℕ) : ℕ := a (n+1)

theorem past_step (n : ℕ) : past (n+1) = value n :: past n := by
  cases n <;> rfl

theorem walk_rule (n : ℕ) : value (n+1) =
    if (past n).count (value n) = 0 then (value n).divisors.card
    else ((past n).count (value n) + 1) * value n := by
  change OMA.S_oeis_a355476.next (past (n+1)) = _
  rw [past_step]
  by_cases h : (past n).count (value n) = 0 <;> simp [OMA.S_oeis_a355476.next, h]

theorem value_pos (n : ℕ) : 0 < value n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [walk_rule]
    split_ifs
    · exact Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr ih.ne'⟩
    · positivity

private def weight (x c : ℕ) : ℚ :=
  if c = 0 then 1 else (x.divisors.card : ℚ) * c.factorial / x

/-- Multiplying the ratios contributed by each distinct visited value. -/
theorem visit_product (n : ℕ) (s : Finset ℕ) (cover : ∀ x ∈ past n, x ∈ s) :
    (value n : ℚ) = ∏ x ∈ s, weight x ((past n).count x) := by
  induction n with
  | zero => simp [value, a, terms, past, weight]
  | succ n ih =>
    classical
    have hx : value n ∈ s := cover _ (by rw [past_step]; exact List.mem_cons_self)
    have sub : ∀ x ∈ past n, x ∈ s := fun x h => cover x (by rw [past_step]; exact List.mem_cons_of_mem _ h)
    have prev := ih sub
    rw [← Finset.mul_prod_erase _ _ hx] at prev ⊢
    have rest : (∏ i ∈ s.erase (value n), weight i ((past (n+1)).count i)) =
        ∏ i ∈ s.erase (value n), weight i ((past n).count i) := by
      apply Finset.prod_congr rfl
      intro i hi
      have hne := (Finset.mem_erase.mp hi).1
      simp [past_step, Ne.symm hne]
    rw [rest, past_step, List.count_cons_self]
    have xpos : (value n : ℚ) ≠ 0 := by exact_mod_cast (value_pos n).ne'
    by_cases hz : (past n).count (value n) = 0
    · rw [hz] at prev ⊢
      rw [show weight (value n) 0 = 1 by rfl, one_mul] at prev
      rw [walk_rule, if_pos hz, ← prev]
      simp [weight, xpos]
    · rw [walk_rule, if_neg hz, Nat.cast_mul, prev]
      simp only [weight, if_neg hz, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one, Nat.add_one_ne_zero, if_false]
      ring

theorem unbounded_values_of_caps (f : ℕ → ℕ)
    (cap : ∀ n x, (past n).count x ≤ f x) : ∀ B, ∃ n, B < value n := by
  intro B
  by_contra! bounded
  let s := Finset.range (B+1)
  let N := (∑ i ∈ s, f i) + 1
  have cover : ∀ n x, x ∈ past n → x ∈ s := by
    intro n
    induction n with
    | zero => simp [past]
    | succ n ih =>
      intro x hx
      rw [past_step, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (bounded _))
      · exact ih _ hx
  have len : ∀ n, (past n).length = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [past_step, ih]
  have small : (past N).toFinset ⊆ s := fun x hx => cover N x (List.mem_toFinset.mp hx)
  have hsum := Finset.sum_le_sum (s := (past N).toFinset) (fun x _ => cap N x)
  have hsum' := Finset.sum_le_sum_of_subset_of_nonneg (f := f) small (fun _ _ _ => Nat.zero_le _)
  rw [List.sum_toFinset_count_eq_length, len] at hsum
  have := hsum.trans hsum'
  dsimp [N] at this
  omega

/-- Under finite visit caps there are arbitrarily large bases whose actual prefix counts
have factorial large enough to outweigh the divisor-count drop on their first visit. -/
theorem factorial_seed (f : ℕ → ℕ) (cap : ∀ n x, (past n).count x ≤ f x) :
    ∀ B : ℕ, ∃ n x : ℕ, B < x ∧ x < x.divisors.card * ((past n).count x).factorial := by
  classical
  intro B
  by_contra! small
  let low := Finset.range (B+1)
  let g (x : ℕ) := 1 + x.divisors.card * (f x).factorial
  let lim := ∏ x ∈ low, g x
  obtain ⟨n,hn⟩ := unbounded_values_of_caps f cap lim
  let s := low ∪ (past n).toFinset
  have hcover : ∀ x ∈ past n, x ∈ s := fun x hx =>
    Finset.mem_union_right _ (List.mem_toFinset.mpr hx)
  have hprod := visit_product n s hcover
  have hlow : low ⊆ s := Finset.subset_union_left
  have hbnd : (value n : ℚ) ≤ lim := calc
    _ = _ := hprod
    _ ≤ ∏ x ∈ s, (if x ∈ low then (g x : ℚ) else 1) := by
      apply Finset.prod_le_prod
      · intro x _
        unfold weight
        split <;> positivity
      · intro x _
        by_cases hz : (past n).count x = 0
        · rw [hz, show weight x 0 = 1 by rfl]
          by_cases h : x ∈ low <;> simp [h,g] <;> positivity
        · have xp : 0 < x := by
            by_contra! h
            have hx : x ∈ past n := List.count_pos_iff.mp (by omega)
            have nozero : ∀ t, 0 ∉ past t := by
              intro t
              induction t with
              | zero => simp [past]
              | succ t ih => simp [past_step, Ne.symm (value_pos t).ne', ih]
            exact nozero n (by simpa [Nat.eq_zero_of_le_zero h] using hx)
          have xpos : (0:ℚ) < x := by exact_mod_cast xp
          simp only [weight, if_neg hz]
          by_cases hx : x ∈ low
          · rw [if_pos hx, div_le_iff₀ xpos]
            exact_mod_cast (show x.divisors.card * ((past n).count x).factorial ≤ g x * x from
              calc
                _ ≤ x.divisors.card * (f x).factorial :=
                  Nat.mul_le_mul_left _ (Nat.factorial_le (cap n x))
                _ ≤ g x := by dsimp [g]; omega
                _ ≤ _ := Nat.le_mul_of_pos_right _ xp)
          · rw [if_neg hx, div_le_iff₀ xpos, one_mul]
            exact_mod_cast small n x (by simpa [low] using hx)
    _ = ∏ x ∈ low, (g x : ℚ) := by
      rw [← Finset.prod_filter]
      congr 1
      ext x
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun hx => ⟨hlow hx, hx⟩⟩
    _ = _ := by simp [lim]
  exact (not_lt_of_ge (by exact_mod_cast hbnd : value n ≤ lim)) hn

end DivisorMultiplicity

theorem OMA.solution : OMA.R_oeis_a355476_R1_H1_R1.H1 := DivisorMultiplicity.factorial_seed
