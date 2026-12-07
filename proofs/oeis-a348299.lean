import OMAStatements.S_oeis_a348299

/-! Zeros of the signed Beatty walk. The run decomposition follows the first
published solution to the 2020 Putnam problem B6 (Kedlaya's Putnam archive).
At even block endpoints the walk reproduces a smaller partial sum. -/
namespace OMA.A348299
open OMA.S_oeis_a348299

noncomputable def alpha : ℝ := Real.sqrt 2 - 1
noncomputable def f (n : ℕ) := ⌊(n : ℝ) * alpha⌋₊
noncomputable def b (j : ℕ) := 2 * j + f j

lemma bounds : 0 < alpha ∧ 2 * alpha < 1 := by
  unfold alpha
  constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

@[simp] lemma f_zero : f 0 = 0 := by simp [f]

lemma step (n : ℕ) : f (n + 1) = f n ∨ f (n + 1) = f n + 1 := by
  have ha := bounds.1
  have lo : f n ≤ f (n + 1) := Nat.floor_mono (by push_cast; nlinarith)
  have hi : f (n + 1) ≤ f n + 1 := by
    unfold f
    rw [← Nat.floor_add_one (by positivity : 0 ≤ (n : ℝ) * alpha)]
    apply Nat.floor_mono
    push_cast
    nlinarith [bounds.2]
  omega

lemma cut (n j : ℕ) (hj : 0 < j) : f n < j ↔ n ≤ b j := by
  have ha := bounds.1
  have irr : Irrational alpha := by simpa [alpha] using irrational_sqrt_two.sub_natCast 1
  have ne : (n : ℝ) * alpha ≠ j := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using (Nat.cast_ne_zero.mpr hj.ne' : (j : ℝ) ≠ 0).symm
    · simpa using (irrational_natCast_mul_iff.mpr ⟨hn.ne', irr⟩).ne_rat (j : ℚ)
  have inv : alpha * (2 + alpha) = 1 := by
    unfold alpha
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hb : b j = ⌊(j : ℝ) * alpha + ↑(2 * j : ℕ)⌋₊ := by
    rw [Nat.floor_add_natCast (by positivity)]
    exact add_comm _ _
  rw [hb, Nat.le_floor_iff (by positivity), f, Nat.floor_lt' hj.ne',
    lt_iff_le_and_ne, and_iff_left ne]
  have eq : ((j : ℝ) * alpha + ↑(2 * j : ℕ)) * alpha = j := by
    push_cast
    linear_combination (j : ℝ) * inv
  calc
    _ ↔ (n : ℝ) * alpha ≤ ((j : ℝ) * alpha + ↑(2 * j : ℕ)) * alpha := by rw [eq]
    _ ↔ _ := mul_le_mul_iff_left₀ ha

lemma covers (m : ℕ) : ∃ r, 0 < r ∧ f (2 * r) = m := by
  have ha := bounds.1
  have hpos : 0 < 2 * alpha := by positivity
  let t := ⌊(m : ℝ)/(2 * alpha)⌋₊
  have h₁ := (le_div_iff₀ hpos).mp (Nat.floor_le (a:=(m : ℝ)/(2 * alpha)) (by positivity))
  have h₂ := (div_lt_iff₀ hpos).mp (Nat.lt_floor_add_one ((m : ℝ)/(2 * alpha)))
  refine ⟨t + 1, by omega, (Nat.floor_eq_iff (by positivity : 0 ≤ (↑(2 * (t + 1)) : ℝ) * alpha)).mpr ?_⟩
  change (t : ℝ) * (2 * alpha) ≤ m at h₁
  change (m : ℝ) < (t + 1) * (2 * alpha) at h₂
  push_cast
  constructor <;> nlinarith [bounds.2]

lemma recP (n : ℕ) : P (n + 1) = P n + (-1)^f (n + 1) := by
  simp [P, Finset.sum_Icc_succ_top, f, alpha]

/-- The walk has constant slope within a block. -/
lemma block (j n : ℕ) (lo : b j ≤ n) (hi : n ≤ b (j + 1)) :
    P n = P (b j) + ((n - b j : ℕ) : ℤ) * (-1)^j := by
  induction n, lo using Nat.le_induction with
  | base => simp
  | succ n lo ih =>
    have upper := (cut (n + 1) (j + 1) (by omega)).mpr hi
    have label : f (n + 1) = j := by
      by_contra h
      have := (cut (n + 1) j (by omega)).mp (by omega)
      omega
    rw [recP, label, ih (by omega), Nat.succ_sub lo]
    push_cast
    ring

/-- Odd block endpoints add two to the smaller copy of the walk. -/
lemma endpoint (j : ℕ) : P (b j) = P (f j) + (1 - (-1 : ℤ)^j) := by
  induction j with
  | zero => simp [b]
  | succ j ih =>
    rcases step j with h | h
    · have len : b (j + 1) = b j + 2 := by simp [b, h]; omega
      have eq := block j (b (j + 1)) (by omega) le_rfl
      rw [show b (j + 1) - b j = 2 by omega, ih] at eq
      rw [eq, h, pow_succ]
      push_cast
      ring
    · have len : b (j + 1) = b j + 3 := by simp [b, h]; omega
      have eq := block j (b (j + 1)) (by omega) le_rfl
      have endp : b (f j + 1) = j := by
        have lower := (cut j (f j + 1) (by omega)).mp (by omega)
        have upper := (cut (j + 1) (f j + 1) (by omega)).not.mp (by omega)
        omega
      have sign : (-1 : ℤ)^j = (-1)^(f (f j + 1)) := calc
        _ = (-1 : ℤ)^(b (f j + 1)) := by rw [endp]
        _ = _ := by simp [b, pow_add, pow_mul]
      rw [show b (j + 1) - b j = 3 by omega, ih] at eq
      rw [eq, h, recP, pow_succ, ←sign]
      push_cast
      ring

lemma evenEnd (r : ℕ) : P (b (2 * r)) = P (f (2 * r)) := by
  simpa [pow_mul] using endpoint (2 * r)

lemma descend (n : ℕ) : 0≤P n ∧ (P n = 0 → 4 ∣ n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn, P]
    let j := f n
    have hi := (cut n (j + 1) (by omega)).mp (show f n < j + 1 by dsimp [j]; omega)
    have lo : b j < n := by
      by_cases hj : j = 0
      · simpa [hj, b] using Nat.pos_of_ne_zero hn
      · exact lt_of_not_ge (fun h => (Nat.lt_irrefl j) ((cut n j (by omega)).mpr h))
    have here := block j n lo.le hi
    have base : b j = 2 * j + f j := rfl
    obtain ⟨r, hr | hr⟩ := Nat.even_or_odd' j
    · have pos := (ih (f j) (by omega)).1
      rw [hr, evenEnd, pow_mul] at here
      simp at here
      rw [hr] at lo pos
      constructor <;> omega
    · have hj : j + 1 = 2 * (r + 1) := by omega
      have right := block j (b (j + 1)) (by omega) le_rfl
      have e : P (b (j + 1)) = P (f (j + 1)) := hj ▸ evenEnd (r + 1)
      have small := step j
      have facts := ih (f (j + 1)) (by omega)
      have sign : (-1 : ℤ)^j = -1 := by rw [hr, pow_succ, pow_mul]; norm_num
      rw [sign, mul_neg_one] at here
      rw [e, sign, mul_neg_one] at right
      constructor
      · omega
      · intro hz
        have ends : n = b (j + 1) ∧ P (f (j + 1)) = 0 := by omega
        have d := facts.2 ends.2
        rw [ends.1, b]; omega

end OMA.A348299

open OMA.A348299 OMA.S_oeis_a348299 in
theorem OMA.solution : type_of% @OMA.S_oeis_a348299.main := by
  refine ⟨Set.infinite_of_forall_exists_gt ?_, fun m => (descend m).2⟩
  intro k
  suffices h : ∀ n : ℕ, ∃ z ≥ n, P z = 0 by
    obtain ⟨z, hz, hv⟩ := h (k + 1)
    exact ⟨z, hv, by omega⟩
  intro n
  induction n with
  | zero => exact ⟨0, le_rfl, by simp [P]⟩
  | succ n ih =>
    obtain ⟨z, hz, hv⟩ := ih
    obtain ⟨r, hr, he⟩ := covers z
    refine ⟨b (2 * r), ?_, by rwa [evenEnd, he]⟩
    rw [b, he]; omega
