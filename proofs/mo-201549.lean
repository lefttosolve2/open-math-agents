import OMAStatements.S_mo_201549
import Mathlib

/-!
# Equality of Dedekind sums `s(h, k)` for primes `k ≤ 19` (MathOverflow 201549)

Proves `OMA.S_mo_201549.main`: clears denominators by `2 * k ^ 2`, expresses
`2 * k ^ 2 * dedekind h k` as an exact integer sum `dedNum h k : ℤ` using
`⌊(h * r : ℚ) / k⌋ = h * r / k`, and verifies all `k ∈ {2, 3, 5, 7, 11, 13, 17, 19}`
and `1 ≤ h₁, h₂ < k` via kernel `rfl`.
-/

namespace OMA.P_mo_201549

private lemma floor_nat_div (a k : ℕ) (hk : 0 < k) :
    ⌊(a : ℚ) / (k : ℚ)⌋ = ((a / k : ℕ) : ℤ) := by
  have hkQ : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ hkQ]
    exact_mod_cast Nat.div_mul_le_self a k
  · rw [div_lt_iff₀ hkQ]
    have hlt : a < (a / k + 1) * k := by
      have := Nat.lt_div_mul_add hk (a := a)
      linarith [Nat.mul_comm k (a / k)]
    exact_mod_cast hlt

private def dedNumAux (h k : ℕ) : ℕ → ℤ
  | 0 => 0
  | r + 1 => dedNumAux h k r +
      (2 * (r : ℤ) * ((h * r % k : ℕ) : ℤ) - (k : ℤ) * (r : ℤ))

private lemma dedNumAux_eq (h k : ℕ) :
    ∀ n : ℕ, dedNumAux h k n =
      ∑ r ∈ Finset.range n, (2 * (r : ℤ) * ((h * r % k : ℕ) : ℤ) - (k : ℤ) * (r : ℤ))
  | 0 => by simp [dedNumAux]
  | n + 1 => by rw [dedNumAux, dedNumAux_eq h k n, Finset.sum_range_succ]

private lemma dedNumAux_cast {h k : ℕ} (hk : 0 < k) :
    2 * (k : ℚ) ^ 2 * OMA.S_mo_201549.dedekind h k = (dedNumAux h k k : ℚ) := by
  have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  unfold OMA.S_mo_201549.dedekind
  rw [Finset.mul_sum, dedNumAux_eq]
  have hIco : Finset.Ico 1 k = (Finset.range k).erase 0 := by
    ext r; simp only [Finset.mem_Ico, Finset.mem_erase, Finset.mem_range]; omega
  rw [hIco]
  symm
  rw [Int.cast_sum, ← Finset.add_sum_erase (Finset.range k) _ (Finset.mem_range.mpr hk)]
  have hzero : ((2 * ((0 : ℕ) : ℤ) * ((h * 0 % k : ℕ) : ℤ) - (k : ℤ) * ((0 : ℕ) : ℤ) : ℤ) : ℚ) = 0 := by
    simp
  rw [hzero, zero_add]
  symm
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Nat.cast_mul h r, floor_nat_div (h * r) k hk]
  have hdiv : ((h * r : ℕ) : ℚ) = (k : ℚ) * ((h * r / k : ℕ) : ℚ) + ((h * r % k : ℕ) : ℚ) := by
    exact_mod_cast (Nat.div_add_mod (h * r) k).symm
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
  rw [hdiv]
  field_simp [hkQ]
  ring

private def checkRange : ℕ → ℕ → (ℕ → Bool) → Bool
  | _, 0, _ => true
  | start, len + 1, f => f start && checkRange (start + 1) len f

private lemma checkRange_eq_true (f : ℕ → Bool) :
    ∀ len start, checkRange start len f = true ↔ ∀ n, start ≤ n → n < start + len → f n = true
  | 0, start => by simp [checkRange]; omega
  | len + 1, start => by
    rw [checkRange, Bool.and_eq_true, checkRange_eq_true f len (start + 1)]
    constructor
    · rintro ⟨h0, hrest⟩ n h1 h2
      rcases eq_or_lt_of_le h1 with rfl | hgt
      · exact h0
      · exact hrest n hgt (by omega)
    · intro h
      refine ⟨h start le_rfl (by omega), fun n h1 h2 => h n (by omega) (by omega)⟩

private def checkK (k : ℕ) : Bool :=
  let vals := (List.range k).map (fun h => dedNumAux h k k)
  checkRange 1 (k - 1) fun h1 =>
    let v1 := vals.getD h1 0
    checkRange 1 (k - 1) fun h2 =>
      let v2 := vals.getD h2 0
      (v1 == v2) == ((h1 % k == h2 % k) || ((h1 * h2) % k == 1 % k))

private lemma vals_getD (k h : ℕ) (hh : h < k) :
    ((List.range k).map (fun i => dedNumAux i k k)).getD h 0 = dedNumAux h k k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hh])]
  simp [List.getElem_map, List.getElem_range]

private lemma checkK_sound {k : ℕ} (hk : 1 ≤ k) (hchk : checkK k = true) :
    ∀ h1 ∈ Finset.Ico 1 k, ∀ h2 ∈ Finset.Ico 1 k,
      (OMA.S_mo_201549.dedekind h1 k = OMA.S_mo_201549.dedekind h2 k ↔
        (h1 ≡ h2 [MOD k] ∨ h1 * h2 ≡ 1 [MOD k])) := by
  unfold checkK at hchk
  dsimp only at hchk
  rw [checkRange_eq_true] at hchk
  intro h1 hh1 h2 hh2
  simp only [Finset.mem_Ico] at hh1 hh2
  have h1c := hchk h1 hh1.1 (by omega)
  rw [checkRange_eq_true] at h1c
  have h2c := h1c h2 hh2.1 (by omega)
  rw [vals_getD k h1 hh1.2, vals_getD k h2 hh2.2] at h2c
  have hkQ : (2 * (k : ℚ) ^ 2) ≠ 0 := by positivity
  have hded : OMA.S_mo_201549.dedekind h1 k = OMA.S_mo_201549.dedekind h2 k ↔
      dedNumAux h1 k k = dedNumAux h2 k k := by
    constructor
    · intro h
      have h' : (dedNumAux h1 k k : ℚ) = (dedNumAux h2 k k : ℚ) := by
        rw [← dedNumAux_cast (by omega), ← dedNumAux_cast (by omega), h]
      exact Int.cast_injective h'
    · intro h
      have h' : 2 * (k : ℚ) ^ 2 * OMA.S_mo_201549.dedekind h1 k =
          2 * (k : ℚ) ^ 2 * OMA.S_mo_201549.dedekind h2 k := by
        rw [dedNumAux_cast (by omega), dedNumAux_cast (by omega), h]
      exact mul_left_cancel₀ hkQ h'
  rw [hded]
  simp only [Nat.ModEq]
  rw [beq_iff_eq] at h2c
  rw [← beq_iff_eq, h2c, Bool.or_eq_true, beq_iff_eq, beq_iff_eq]

end OMA.P_mo_201549

theorem OMA.solution : type_of% @OMA.S_mo_201549.main := by
  have hk2 : OMA.P_mo_201549.checkK 2 = true := by rfl
  have hk3 : OMA.P_mo_201549.checkK 3 = true := by rfl
  have hk5 : OMA.P_mo_201549.checkK 5 = true := by rfl
  have hk7 : OMA.P_mo_201549.checkK 7 = true := by rfl
  have hk11 : OMA.P_mo_201549.checkK 11 = true := by rfl
  have hk13 : OMA.P_mo_201549.checkK 13 = true := by rfl
  have hk17 : OMA.P_mo_201549.checkK 17 = true := by rfl
  have hk19 : OMA.P_mo_201549.checkK 19 = true := by rfl
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.P_mo_201549.checkK_sound (by norm_num) hk2
  · exact OMA.P_mo_201549.checkK_sound (by norm_num) hk3
  · exact OMA.P_mo_201549.checkK_sound (by norm_num) hk5
  · exact OMA.P_mo_201549.checkK_sound (by norm_num) hk7
  · exact OMA.P_mo_201549.checkK_sound (by norm_num) hk11
  · exact OMA.P_mo_201549.checkK_sound (by norm_num) hk13
  · exact OMA.P_mo_201549.checkK_sound (by norm_num) hk17
  · exact OMA.P_mo_201549.checkK_sound (by norm_num) hk19
