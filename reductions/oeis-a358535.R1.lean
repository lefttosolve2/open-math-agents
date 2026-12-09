import OMAStatements.S_oeis_a358535

/-! The odd-total growth criterion comes from the public A358535 desk notes
by @perturbedmuffin. We also isolate the existence of fresh admissible terms,
which is necessary to apply the divisibility condition to each greedy step. -/
-- Credit: @sunidhiashtekar
namespace OMA.R_oeis_a358535_R1

open OMA.S_oeis_a358535

/-- Arbitrarily large legal choices suffice to define the greedy minimum
at each nonempty positive prefix. -/
def H1 : Prop := ∀ S T bound : ℕ, 0 < S → ∃ k > bound, T + d k ∣ S + k

/-- The only remaining growth bound is at prefixes with odd total divisor count. -/
def H2 : Prop := ∀ n : ℕ, let l := seqList n
  let T := (l.map d).sum
  Odd T → 2 * l.sum < T * (T + 5)

theorem step_spec (ext : H1) (l : List ℕ) (hs : 0 < l.sum) :
    0 < step l ∧ step l ∉ l ∧ ((l.map d).sum + d (step l)) ∣ (l.sum + step l) := by
  obtain ⟨k, hk, hdiv⟩ := ext l.sum (l.map d).sum l.sum hs
  have hn : k ∉ l := fun h => hk.not_ge (List.single_le_sum (fun a _ => Nat.zero_le a) k h)
  exact Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ k ∉ l ∧ (l.map d).sum + d k ∣ l.sum + k})
    ⟨k, lt_trans hs hk, hn, hdiv⟩

theorem prefix_invariant (ext : H1) (n : ℕ) :
    0 < (seqList n).sum ∧ (seqList n).Nodup ∧
    ((seqList n).map d).sum ∣ (seqList n).sum := by
  induction n with
  | zero => simp [seqList, d]
  | succ n ih =>
    obtain ⟨hpos, hfresh, hdiv⟩ := step_spec ext _ ih.1
    simpa [seqList, List.nodup_append, ih.2.1, hfresh, Nat.add_pos_left ih.1] using
      (show (0 < (seqList n).sum + step (seqList n)) ∧
        (∀ a ∈ seqList n, a ≠ step (seqList n)) ∧
        (List.map d (seqList n)).sum + d (step (seqList n)) ∣
          (seqList n).sum + step (seqList n) from
        ⟨by omega, fun a ha he => hfresh (he ▸ ha), hdiv⟩)

private theorem forbidden {S T : ℕ} (hs : 0 < S) (hst : T ∣ S)
    (hguard : Odd T → 2 * S < T * (T + 5)) : ¬ T + 2 ∣ S + 3 := by
  rintro ⟨v, hv⟩
  obtain ⟨q, hq⟩ := hst
  have ht : 0 < T := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hq; omega
  have ho : Odd T := by
    by_contra h
    obtain ⟨t, he⟩ := Nat.not_odd_iff_even.mp h
    have : S = 2 * (t * q) := by rw [hq, he]; ring
    have : S + 3 = 2 * ((t + 1) * v) := by rw [hv, he]; ring
    omega
  have hg := hguard ho
  have hqpos : 0 < q := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hq; omega
  have hvpos : 0 < v := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hv
  by_cases h1 : q = 1
  · rw [h1, Nat.mul_one] at hq
    by_cases hv1 : v = 1
    · simp [hv1, hq] at hv
    · nlinarith [Nat.mul_le_mul_left T (show 2 ≤ v by omega)]
  have hvq : v < q := by
    by_contra! h
    have htwo : 2 ≤ q := by omega
    nlinarith [Nat.mul_le_mul_left T h]
  have hTq : T * (v + 1) ≤ T * q := Nat.mul_le_mul_left T hvq
  have hlow : T + 5 ≤ 2 * q := by nlinarith
  nlinarith [Nat.mul_le_mul_left T hlow]

private theorem length_seq (n : ℕ) : (seqList n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [seqList, ih]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a358535.main := by
  intro ext h n hn
  match n with
  | 0 => omega
  | 1 => decide
  | m + 2 =>
    have ha : a (m + 2) = step (seqList m) := by
      change (seqList m ++ [step (seqList m)]).getD (m+1) 0 = _
      rw [List.getD_append_right _ _ _ _ (by simp [length_seq]), length_seq, Nat.sub_self]
      rfl
    rw [ha]
    intro hthree
    obtain ⟨hp, _, ht⟩ := prefix_invariant ext m
    have hs := (step_spec ext _ hp).2.2
    rw [hthree, show d 3 = 2 by decide] at hs
    exact forbidden hp ht (h m) hs

end OMA.R_oeis_a358535_R1
