import OMAStatements.S_oeis_a097155

/- Shorter proof based on the outer-digit decomposition in
   https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a097155.lean
   A positive fixed point grows by at most nine under reversal. Compare
   the outer digits directly. Any positive middle block would make this
   increase too large, even if it consisted entirely of nines. -/

open OMA.S_oeis_a097155

theorem OMA.solution : type_of% @OMA.S_oeis_a097155.main := by
  intro x
  refine ⟨fun h => ?_, by rintro (rfl | rfl) <;> decide⟩
  rcases Nat.eq_zero_or_pos x with hx | hx
  · exact Or.inl hx
  right
  unfold f at h
  have digit : ∀ i ∈ Nat.digits 10 x, i < 10 := fun _ hi => Nat.digits_lt_base (by decide) hi
  have hi : maxDigit x ≤ 9 := List.max_le_of_forall_le (Nat.digits 10 x) 9 fun i e => Nat.le_of_lt_succ (digit i e)
  have lo : 1 ≤ maxDigit x := List.le_max_of_le' 0
    (List.getLast_mem (Nat.digits_ne_nil_iff_ne_zero.mpr hx.ne'))
    (Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 10 hx.ne'))
  have big : 10 ≤ x := by
    by_contra! e
    have : rev x = x := by unfold rev; rw [Nat.digits_of_lt 10 x hx.ne' e]; simp
    omega
  obtain ⟨l, a, hl⟩ := (List.eq_nil_or_concat (Nat.digits 10 (x / 10))).resolve_left
    (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))
  have ds : Nat.digits 10 x = x % 10 :: (l ++ [a]) := by
    rw [Nat.digits_def' (by decide) hx, hl, List.concat_eq_append]
  have ha := digit a (by simp [ds])
  have mid : ∀ i ∈ l, i < 10 := fun i e => digit i (by simp [ds, e])
  have u := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) mid
  have v : Nat.ofDigits 10 l.reverse < 10 ^ l.length := by
    rw [← List.length_reverse]
    exact Nat.ofDigits_lt_base_pow_length (by decide) fun i e => mid i (List.mem_reverse.mp e)
  have X := Nat.ofDigits_digits 10 x
  rw [ds, Nat.ofDigits_cons, Nat.ofDigits_append, Nat.ofDigits_singleton] at X
  have Y : rev x = a + 10 * (Nat.ofDigits 10 l.reverse + 10 ^ l.length * (x % 10)) := by
    simp [rev, ds, Nat.ofDigits_append, Nat.ofDigits_cons]
  have gap (b c : ℕ) (e : b < c) : 10 ^ l.length * b + 10 ^ l.length ≤ 10 ^ l.length * c := by
    simpa only [Nat.mul_succ] using Nat.mul_le_mul_left (10 ^ l.length) (show b.succ ≤ c from e)
  rcases lt_trichotomy a (x % 10) with e | e | e
  · have := gap _ _ e
    have z : Nat.ofDigits 10 l.reverse = 0 := by omega
    have z' : Nat.ofDigits 10 l = 0 := by
      rw [List.eq_replicate_iff.2 ⟨rfl, fun i hi =>
        Nat.digits_zero_of_eq_zero (by decide) z i (List.mem_reverse.mpr hi)⟩]
      simp
    have nil : l = [] := by simpa using (show 10 ^ l.length = 1 by omega)
    subst l
    norm_num [maxDigit, ds] at h X Y
    omega
  · rw [e] at X; omega
  · have := gap _ _ e
    omega
