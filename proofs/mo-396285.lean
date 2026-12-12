import OMAStatements.S_mo_396285
import Mathlib
open OMA.S_mo_396285

theorem OMA.S_mo_396285.sumSq_eq (v : ℕ → ℤ) : ∀ n, sumSq v n = ∑ j ∈ Finset.range n, v j ^ 2
  | 0 => rfl
  | n + 1 => by rw [sumSq, OMA.S_mo_396285.sumSq_eq v n, Finset.sum_range_succ]

theorem OMA.S_mo_396285.dotN_eq (u v : ℕ → ℤ) :
    ∀ n, dotN u v n = ∑ j ∈ Finset.range n, u j * v j
  | 0 => rfl
  | n + 1 => by rw [dotN, OMA.S_mo_396285.dotN_eq u v n, Finset.sum_range_succ]

theorem OMA.S_mo_396285.sq_le_sumSq (v : ℕ → ℤ) (n i : ℕ) (hi : i < n) : v i ^ 2 ≤ sumSq v n := by
  rw [OMA.S_mo_396285.sumSq_eq]
  exact Finset.single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg (v j))
    (Finset.mem_range.mpr hi)

theorem OMA.S_mo_396285.abs_bound (a B : ℤ) (h : a ^ 2 ≤ B) : -B ≤ a ∧ a ≤ B := by
  constructor <;> nlinarith [sq_nonneg (a + 1), sq_nonneg (a - 1)]

theorem OMA.S_mo_396285.even_term (x u : ℤ) (hx : ∃ m : ℤ, x = 2 * m + 1) : 2 ∣ (x * u - u ^ 2) := by
  obtain ⟨m, rfl⟩ := hx
  have : 2 ∣ u * (u + 1) := (Int.even_mul_succ_self u).two_dvd
  obtain ⟨c, hc⟩ := this
  exact ⟨m * u - u ^ 2 + c, by linear_combination hc⟩

theorem OMA.S_mo_396285.char_iff (bp bm : ℕ) (x y : ℕ → ℤ) :
    isCharacteristic bp bm x y ↔ allOdd bp bm x y := by
  have key : ∀ u w : ℕ → ℤ, interPair bp bm x y u w - interSq bp bm u w =
      (∑ j ∈ Finset.range bp, (x j * u j - u j ^ 2)) -
        ∑ j ∈ Finset.range bm, (y j * w j - w j ^ 2) := by
    intro u w
    simp only [interPair, interSq, OMA.S_mo_396285.sumSq_eq, OMA.S_mo_396285.dotN_eq,
      Finset.sum_sub_distrib]
    ring
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h (fun j => if j = i then 1 else 0) 0
      rw [key] at this
      simp [Finset.mem_range.mpr hi] at this
      obtain ⟨c, hc⟩ := this
      exact ⟨c, by linarith⟩
    · have := h 0 (fun j => if j = i then 1 else 0)
      rw [key] at this
      simp [Finset.mem_range.mpr hi] at this
      obtain ⟨c, hc⟩ := this
      exact ⟨-c, by linarith⟩
  · rintro ⟨hx, hy⟩ u w
    rw [key]
    refine dvd_sub (Finset.dvd_sum fun j hj => ?_) (Finset.dvd_sum fun j hj => ?_)
    · exact OMA.S_mo_396285.even_term _ _ (hx j (Finset.mem_range.mp hj))
    · exact OMA.S_mo_396285.even_term _ _ (hy j (Finset.mem_range.mp hj))

theorem OMA.S_mo_396285.big_k (a b T : ℤ) (c : ℤ) (hc : 0 < c) :
    ∃ k : ℤ, a - b * k - c * k ^ 2 < T := by
  refine ⟨|a| + |b| + |T| + 1, ?_⟩
  have h1 := le_abs_self a
  have h2 := neg_abs_le b
  have h3 := neg_abs_le T
  have hk : 1 ≤ |a| + |b| + |T| + 1 := by
    have := abs_nonneg a; have := abs_nonneg b; have := abs_nonneg T; linarith
  nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg T, mul_le_mul_of_nonneg_left hk hc.le]

/-- Characteristic vectors are exactly the all-odd ones since x·u − u² ≡ u(x−1) (mod 2); the
box bounds follow from single squares being at most the sum of squares; the shifted and twisted
families change only coordinates 0 and 1, which gives the stated square identities, distinctness,
preserved pairing, and unbounded-below virtual dimension. -/
theorem OMA.solution : type_of% @OMA.S_mo_396285.main := by
  refine ⟨OMA.S_mo_396285.char_iff, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro bp bm x y B D hB hD
    dsimp only
    simp only [swVirtDim4, interSq] at hD
    have hy : sumSq y bm ≤ B - (4 + 5 * (bp : ℤ) - bm + D) := by linarith
    refine ⟨hy, by simp only [totalEnergy]; linarith, fun i hi => ?_, fun j hj => ?_⟩
    · have := OMA.S_mo_396285.sq_le_sumSq x bp i hi
      exact ⟨by linarith, OMA.S_mo_396285.abs_bound _ _ (by linarith)⟩
    · have := OMA.S_mo_396285.sq_le_sumSq y bm j hj
      exact ⟨by linarith, OMA.S_mo_396285.abs_bound _ _ (by linarith)⟩
  · intro bp x y B hB
    refine ⟨rfl, fun i hi => ?_⟩
    have := OMA.S_mo_396285.sq_le_sumSq x bp i hi
    exact ⟨by linarith, OMA.S_mo_396285.abs_bound _ _ (by linarith)⟩
  · intro bp bm hbm x₀ y₀ B hc hB
    obtain ⟨m, rfl⟩ : ∃ m, bm = m + 1 := ⟨bm - 1, by omega⟩
    have hsq : ∀ k : ℤ, sumSq (shiftASD0 y₀ k) (m + 1) = sumSq y₀ (m + 1) + 4 * k * y₀ 0 + 4 * k ^ 2 := by
      intro k
      simp only [OMA.S_mo_396285.sumSq_eq, Finset.sum_range_succ', shiftASD0]
      simp only [Nat.add_one_ne_zero, if_false, if_true]
      ring
    have hodd := (OMA.S_mo_396285.char_iff _ _ _ _).mp hc
    refine ⟨fun k => ?_, fun k₁ k₂ h => ?_, fun k => ?_, fun T => ?_⟩
    · rw [OMA.S_mo_396285.char_iff]
      refine ⟨hodd.1, fun j hj => ?_⟩
      simp only [shiftASD0]
      split_ifs with h0
      · obtain ⟨c, hc⟩ := hodd.2 0 (by omega)
        exact ⟨c + k, by rw [hc]; ring⟩
      · exact hodd.2 j hj
    · have := congrFun h 0
      simp only [shiftASD0, if_true] at this
      linarith
    · simp only [interSq, hsq]; ring
    · obtain ⟨k, hk⟩ := OMA.S_mo_396285.big_k (swVirtDim4 bp (m + 1) x₀ y₀)
        (4 * y₀ 0) T 4 (by norm_num)
      refine ⟨k, ?_⟩
      simp only [swVirtDim4, interSq, hsq] at hk ⊢
      linarith
  · intro bp bm hbp hbm x₀ y₀ ωp ωm α hc
    obtain ⟨m, rfl⟩ : ∃ m, bm = m + 2 := ⟨bm - 2, by omega⟩
    have hsq : ∀ k : ℤ, sumSq (kahlerTwistASD y₀ k) (m + 2) =
        sumSq y₀ (m + 2) + 4 * k * (y₀ 0 - y₀ 1) + 8 * k ^ 2 := by
      intro k
      simp only [OMA.S_mo_396285.sumSq_eq, Finset.sum_range_succ', kahlerTwistASD]
      simp only [Nat.add_one_ne_zero, if_false, if_true, show (0 + 1 : ℕ) = 1 from rfl,
        one_ne_zero, Nat.add_right_cancel_iff, show ∀ j : ℕ, j + 1 + 1 ≠ 1 from fun j => by omega]
      ring
    have hodd := (OMA.S_mo_396285.char_iff _ _ _ _).mp hc
    refine ⟨fun k => ?_, fun k₁ k₂ h => ?_, fun k => ?_, fun k => ?_, fun T => ?_⟩
    · rw [OMA.S_mo_396285.char_iff]
      refine ⟨hodd.1, fun j hj => ?_⟩
      simp only [kahlerTwistASD]
      split_ifs with h0 h1
      · obtain ⟨c, hc⟩ := hodd.2 0 (by omega)
        exact ⟨c + k, by rw [hc]; ring⟩
      · obtain ⟨c, hc⟩ := hodd.2 1 (by omega)
        exact ⟨c - k, by rw [hc]; ring⟩
      · exact hodd.2 j hj
    · have := congrFun h 0
      simp only [kahlerTwistASD, if_true] at this
      linarith
    · simp only [kahlerPairingEqualArea, show 2 ≤ m + 2 by omega, if_true,
        OMA.S_mo_396285.dotN_eq, Finset.sum_range_succ', kahlerTwistASD]
      simp only [Nat.add_one_ne_zero, if_false, if_true, show (0 + 1 : ℕ) = 1 from rfl,
        one_ne_zero, show ∀ j : ℕ, j + 1 + 1 ≠ 1 from fun j => by omega]
      ring
    · simp only [interSq, hsq]; ring
    · obtain ⟨k, hk⟩ := OMA.S_mo_396285.big_k (swVirtDim4 bp (m + 2) x₀ y₀)
        (4 * (y₀ 0 - y₀ 1)) T 8 (by norm_num)
      refine ⟨k, ?_⟩
      simp only [swVirtDim4, interSq, hsq] at hk ⊢
      linarith
