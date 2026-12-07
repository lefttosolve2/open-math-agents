import OMAStatements.S_oeis_a209332

namespace OMA.S_oeis_a209332

private theorem hamming_step (a c : ℕ) :
    hamming a c = hamming (a / 2) (c / 2) + (a + c) % 2 := by
  unfold hamming
  by_cases h : a ^^^ c = 0
  · have hd := Nat.xor_div_two (a := a) (b := c)
    have hm := Nat.xor_mod_two_eq (m := a) (n := c)
    rw [h] at hd hm
    simp [← hd, ← hm, h]
  · rw [Nat.digits_of_two_le_of_pos (by decide : 2 ≤ 2) (Nat.pos_of_ne_zero h),
      List.sum_cons, Nat.xor_div_two, Nat.xor_mod_two_eq, Nat.add_comm]

private theorem hamming_max (j a c : ℕ) (ha : a < 2^j) (hc : c < 2^j) :
    hamming a c ≤ j ∧ (hamming a c = j ↔ a + c = 2^j - 1) := by
  induction j generalizing a c with
  | zero =>
    interval_cases a
    interval_cases c
    decide
  | succ j ih =>
    rw [pow_succ] at ha hc ⊢
    have hp : 0 < 2^j := by positivity
    obtain ⟨hle, heq⟩ := ih (a / 2) (c / 2) (by omega) (by omega)
    rw [hamming_step]
    omega

/-- After dropping lower bits, the distance can decrease by at most one per bit. -/
private def excludes (a c k j : ℕ) : Bool :=
  decide (k < hamming a c ∨ hamming a c + j < k)

/-- Peel the unpaired endpoints of the half-open interval before dividing by two. -/
private def checkRange : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, l, u, _, _ => decide (u ≤ l)
  | f+1, a, l, u, k, j =>
    if u ≤ l then true else
      (l % 2 == 0 || excludes a l k j) &&
      (u % 2 == 0 || excludes a (u - 1) k j) &&
      checkRange f (a / 2) ((l + 1) / 2) (u / 2) k (j + 1)

private theorem checkRange_sound (f a l u k j : ℕ)
    (h : checkRange f a l u k j = true) (c : ℕ) (hl : l ≤ c) (hu : c < u) :
    ¬ (hamming a c ≤ k ∧ k ≤ hamming a c + j) := by
  induction f generalizing a l u j c with
  | zero =>
    simp [checkRange] at h
    omega
  | succ f ih =>
    have hlu : ¬ u ≤ l := by omega
    simp only [checkRange, if_neg hlu, Bool.and_eq_true, Bool.or_eq_true,
      beq_iff_eq, excludes, decide_eq_true_eq] at h
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
    intro hc
    by_cases hleft : c = l ∧ l % 2 ≠ 0
    · obtain ⟨rfl, hp⟩ := hleft
      rcases h₁.resolve_left hp with hh | hh <;> omega
    by_cases hright : c = u - 1 ∧ u % 2 ≠ 0
    · obtain ⟨rfl, hp⟩ := hright
      rcases h₂.resolve_left hp with hh | hh <;> omega
    apply ih _ _ _ _ h₃ (c / 2) (by omega) (by omega)
    rw [hamming_step] at hc
    omega

private theorem hop_eq (a c k : ℕ) (ha : a ≤ c) (hh : hamming a c = k)
    (hmin : ∀ d, a ≤ d → d < c → hamming a d ≠ k) : hop a k = c := by
  apply IsLeast.csInf_eq
  refine ⟨⟨ha, hh⟩, ?_⟩
  intro d hd
  change a ≤ d ∧ hamming a d = k at hd
  exact le_of_not_gt (fun h => hmin d hd.1 h hd.2)

private theorem hop_large (a k : ℕ) (ha : a + a < 2^k) :
    hop a k = 2^k - 1 - a := by
  have hc : 2^k - 1 - a < 2^k := by omega
  have ha' : a < 2^k := by omega
  apply hop_eq
  · omega
  · exact (hamming_max k a _ ha' hc).2.mpr (by omega)
  · intro d _ hd hh
    have := (hamming_max k a d ha' (by omega)).2.mp hh
    omega

private def witness : ℕ := 591763492022329130796

/-- Smallest low word at distance k from the low i bits of the witness.
At each bit choose zero whenever the remaining distance allows it. -/
private def low : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i+1, k =>
    let b := (witness.testBit i).toNat
    let t := (decide (k < b ∨ i + b < k)).toNat
    t * 2^i + low i (k - (b ^^^ t))

/-- The first higher differing bit turns a zero into a one. -/
private def candidate (k : ℕ) : ℕ :=
  let i := ((List.range 72).find? fun j => k ≤ j+1 ∧ !witness.testBit j).getD 72
  (witness / 2^(i+1) * 2 + 1) * 2^i + low i (k-1)

private def divisors : List ℕ :=
  [19, 3, 2, 11, 13, 7, 3, 229, 2, 2, 3, 13, 3, 195731, 3, 5, 113, 89,
   3, 19, 3, 29, 11, 3, 5, 3, 5, 421, 3, 3, 11783, 5, 3, 4231, 11,
   7, 5, 3, 359, 3, 5, 3, 7, 3, 5, 3, 569251, 1697, 11, 13, 2296602157, 5, 3,
   43, 3, 11, 3, 11100208607, 17, 3, 13, 7, 5, 443, 7, 73, 5, 7, 11, 3]

private theorem composite_of_divisor {c p : ℕ} (hp : 1 < p) (hpc : p < c)
    (hd : p ∣ c) : ¬ c.Prime := by
  intro h
  rcases h.eq_one_or_self_of_dvd p hd with h₁ | h₂ <;> omega

set_option maxHeartbeats 0 in
private theorem small_cases (k : ℕ) (hk : 0 < k) (hlt : k < 71) :
    ¬ (hop witness k).Prime := by
  let c := candidate k
  let p := divisors[k-1]?.getD 0
  have cert : witness ≤ c ∧ hamming witness c = k ∧
      checkRange 72 witness witness c k 0 = true ∧ 1 < p ∧ p < c ∧ p ∣ c := by
    dsimp only [c, p]
    interval_cases k <;> decide
  obtain ⟨ha, hh, hc, hp, hpc, hd⟩ := cert
  rw [hop_eq _ _ _ ha hh]
  · exact composite_of_divisor hp hpc hd
  · intro d hl hu he
    exact checkRange_sound _ _ _ _ _ _ hc d hl hu (by omega)

private theorem periodic_divisor (k p d r : ℕ) (hk : k % d = r)
    (hperiod : 2^d ≡ 1 [MOD p]) (hres : witness + 1 ≡ 2^r [MOD p])
    (hle : witness + 1 ≤ 2^k) :
    p ∣ 2^k - 1 - witness := by
  have he : k = d * (k / d) + r := by
    rw [← hk]
    exact (Nat.div_add_mod k d).symm
  have hp : 2^k ≡ 2^r [MOD p] := calc
    2^k = (2^d)^(k/d) * 2^r := by conv_lhs => rw [he, pow_add, pow_mul]
    _ ≡ 1^(k/d) * 2^r [MOD p] := (hperiod.pow _).mul_right _
    _ = 2^r := by simp
  rw [Nat.sub_sub, add_comm 1]
  exact (Nat.modEq_iff_dvd' hle).mp (hres.trans hp.symm)

private theorem large_cases (k : ℕ) (hk : 71 ≤ k) :
    ¬ (hop witness k).Prime := by
  have hpow : 2^71 ≤ 2^k := pow_le_pow_right' (by decide) hk
  have hbound : witness + witness < 2^k :=
    lt_of_lt_of_le (by decide) hpow
  rw [hop_large _ _ hbound]
  have hlarge : 6700417 < 2^k - 1 - witness := by
    have hnum : 6700417 + 1 + witness < 2^71 := by decide
    omega
  have test (p d r : ℕ) (hm : k % d = r)
      (hp : 1 < p) (hp' : p ≤ 6700417)
      (hperiod : 2^d ≡ 1 [MOD p])
      (hres : witness + 1 ≡ 2^r [MOD p]) :
      ¬ (2^k - 1 - witness).Prime :=
    composite_of_divisor hp (lt_of_le_of_lt hp' hlarge)
      (periodic_divisor k p d r hm hperiod hres (by omega))
  have cover : k % 2 = 0 ∨ k % 4 = 1 ∨ k % 8 = 3 ∨ k % 16 = 7 ∨
      k % 32 = 15 ∨ k % 64 = 31 ∨ k % 64 = 63 := by omega
  rcases cover with h | h | h | h | h | h | h
  · apply test 3 _ _ h <;> decide
  · apply test 5 _ _ h <;> decide
  · apply test 17 _ _ h <;> decide
  · apply test 257 _ _ h <;> decide
  · apply test 65537 _ _ h <;> decide
  · apply test 641 _ _ h <;> decide
  · apply test 6700417 _ _ h <;> decide

end OMA.S_oeis_a209332

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a209332.main) := by
  open OMA.S_oeis_a209332 in
  intro h
  obtain ⟨k, hk, hp⟩ := h witness (by decide) ⟨295881746011164565398, by decide⟩
  by_cases hsmall : k < 71
  · exact small_cases k hk hsmall hp
  · exact large_cases k (by omega) hp
