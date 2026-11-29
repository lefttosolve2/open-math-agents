import OMAReductions.R_OeisA262880_conjecture_2_R1

/-!
# Proof of `OeisA262880.conjecture_2.R1.H1`

For every coefficient pair `(b, c)` in `{(3, 4), (3, 6), (4, 8)}` and every `n <= 200000`, we prove
that `n = Nat.triangular w + 2 * x ^ 3 + b * y ^ 3 + c * z ^ 3` for some `w, x, y, z : Nat`.

## Method
We use a 4-stage GMP shift-OR bitmask convolution (`addTerms`) over the `200001`-bit mask
`ALL_ONES = (1 <<< 200001) - 1`:
1. `m1`: shifts of `1` by `2 * x ^ 3` (`x < 47`),
2. `m2`: shifts of `m1` by `b * y ^ 3` (`y < 41`),
3. `m3`: shifts of `m2` by `c * z ^ 3` (`z < 37`),
4. `coverMask b c`: shifts of `m3` by `Nat.triangular w` (`w < 78`).

A single generic lemma (`testBit_addTerms`) shows that every bit set in `addTerms mask vals src`
is a sum `v + u` with `v in vals` and `src.testBit u = true`. Applying it four times and
verifying `coverMask 3 4 = ALL_ONES`, `coverMask 3 6 = ALL_ONES`, and `coverMask 4 8 = ALL_ONES`
via `decide +kernel` closes all `n <= 200000` for all three pairs.
-/

namespace OMA.Proof_OeisA262880_H1

private def LIMIT : Nat := 200001
private def ALL_ONES : Nat := (1 <<< LIMIT) - 1

private def addTerms (mask : Nat) (vals : List Nat) (src : Nat) : Nat :=
  (vals.foldl (fun acc v => acc ||| (src <<< v)) 0) &&& mask

private def m1 : Nat :=
  addTerms ALL_ONES ((List.range 47).map (fun x => 2 * x ^ 3)) 1

private def coverMask (b c : Nat) : Nat :=
  let m2 := addTerms ALL_ONES ((List.range 41).map (fun y => b * y ^ 3)) m1
  let m3 := addTerms ALL_ONES ((List.range 37).map (fun z => c * z ^ 3)) m2
  addTerms ALL_ONES ((List.range 78).map Nat.triangular) m3

private lemma testBit_ALL_ONES {i : Nat} (hi : i < LIMIT) : ALL_ONES.testBit i = true := by
  unfold ALL_ONES
  simp only [Nat.shiftLeft_eq, one_mul, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  have hpow : 2 ^ LIMIT = 2 ^ (LIMIT - i) * 2 ^ i := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hi)]
  have hpos : 1 ≤ 2 ^ (LIMIT - i) := Nat.one_le_two_pow
  have hdiv : (2 ^ LIMIT - 1) / 2 ^ i = 2 ^ (LIMIT - i) - 1 := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_sub_right_distrib, Nat.one_mul, ← hpow]
      have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
      omega
    · rw [Nat.sub_add_cancel hpos, ← hpow]
      have : 1 ≤ 2 ^ LIMIT := Nat.one_le_two_pow
      omega
  rw [hdiv]
  have h2 : 2 ∣ 2 ^ (LIMIT - i) := by
    have : LIMIT - i = (LIMIT - i - 1) + 1 := by omega
    rw [this, Nat.pow_succ]
    exact Nat.dvd_mul_left 2 _
  obtain ⟨c, hc⟩ := h2
  omega

private lemma testBit_foldl_or_shift (vals : List Nat) (src init k : Nat)
    (h : (vals.foldl (fun acc v => acc ||| (src <<< v)) init).testBit k = true) :
    init.testBit k = true ∨ ∃ v ∈ vals, v ≤ k ∧ src.testBit (k - v) = true := by
  induction vals generalizing init with
  | nil => exact Or.inl h
  | cons v vs ih =>
    simp only [List.foldl_cons] at h
    rcases ih (init ||| (src <<< v)) h with h1 | ⟨u, hu, hle, htb⟩
    · rw [Nat.testBit_lor, Bool.or_eq_true] at h1
      rcases h1 with hinit | hsh
      · exact Or.inl hinit
      · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hsh
        exact Or.inr ⟨v, List.mem_cons_self, hsh.1, hsh.2⟩
    · exact Or.inr ⟨u, List.mem_cons_of_mem v hu, hle, htb⟩

private lemma testBit_addTerms {mask : Nat} {vals : List Nat} {src k : Nat}
    (h : (addTerms mask vals src).testBit k = true) :
    ∃ v ∈ vals, ∃ u, k = v + u ∧ src.testBit u = true := by
  unfold addTerms at h
  rw [Nat.testBit_land, Bool.and_eq_true] at h
  rcases testBit_foldl_or_shift vals src 0 k h.1 with h0 | ⟨v, hv, hle, htb⟩
  · simp at h0
  · exact ⟨v, hv, k - v, by omega, htb⟩

private lemma testBit_one_eq_zero {u : Nat} (h : (1 : Nat).testBit u = true) : u = 0 := by
  cases u with
  | zero => rfl
  | succ k => simp [Nat.testBit_succ] at h

private lemma coverMask_sound {b c n : Nat} (h : (coverMask b c).testBit n = true) :
    ∃ w x y z : ℕ, n = Nat.triangular w + 2 * x ^ 3 + b * y ^ 3 + c * z ^ 3 := by
  unfold coverMask at h
  obtain ⟨v4, hv4, u3, rfl, hu3⟩ := testBit_addTerms h
  obtain ⟨v3, hv3, u2, rfl, hu2⟩ := testBit_addTerms hu3
  obtain ⟨v2, hv2, u1, rfl, hu1⟩ := testBit_addTerms hu2
  obtain ⟨v1, hv1, u0, rfl, hu0⟩ := testBit_addTerms hu1
  have hu0' : u0 = 0 := testBit_one_eq_zero hu0
  subst hu0'
  simp only [List.mem_map, List.mem_range] at hv1 hv2 hv3 hv4
  obtain ⟨x, _, rfl⟩ := hv1
  obtain ⟨y, _, rfl⟩ := hv2
  obtain ⟨z, _, rfl⟩ := hv3
  obtain ⟨w, _, rfl⟩ := hv4
  exact ⟨w, x, y, z, by omega⟩

private theorem cover_3_4 : coverMask 3 4 = ALL_ONES := by decide +kernel
private theorem cover_3_6 : coverMask 3 6 = ALL_ONES := by decide +kernel
private theorem cover_4_8 : coverMask 4 8 = ALL_ONES := by decide +kernel

end OMA.Proof_OeisA262880_H1

theorem OMA.solution : OMA.R_OeisA262880_conjecture_2_R1.H1 := by
  intro p hp n hn
  have hbit : OMA.Proof_OeisA262880_H1.ALL_ONES.testBit n = true :=
    OMA.Proof_OeisA262880_H1.testBit_ALL_ONES (by unfold OMA.Proof_OeisA262880_H1.LIMIT; omega)
  simp only [OeisA262880.pairs2, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact OMA.Proof_OeisA262880_H1.coverMask_sound (OMA.Proof_OeisA262880_H1.cover_3_4.symm ▸ hbit)
  · exact OMA.Proof_OeisA262880_H1.coverMask_sound (OMA.Proof_OeisA262880_H1.cover_3_6.symm ▸ hbit)
  · exact OMA.Proof_OeisA262880_H1.coverMask_sound (OMA.Proof_OeisA262880_H1.cover_4_8.symm ▸ hbit)
