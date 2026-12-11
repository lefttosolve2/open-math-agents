import OMAStatements.S_mo_314715

-- Crux: for every finite type K with decidable equality and every a : K → ℝ,
-- (∀ x : K → ℝ, (∀ k : K, 0 < x k) → 0 < ∑ k : K, x k * a k) ↔
-- (∀ k : K, 0 ≤ a k) ∧ (∃ k : K, a k ≠ 0).

open scoped BigOperators Matrix
open OMA.S_mo_314715 (realEntries chamber inclusion)

private theorem positive_dotProduct_iff {K : Type*} [Fintype K] [DecidableEq K]
    (a : K → ℝ) :
    (∀ x : K → ℝ, (∀ k : K, 0 < x k) → 0 < ∑ k, x k * a k) ↔
      (∀ k : K, 0 ≤ a k) ∧ ∃ k : K, a k ≠ 0 := by
  constructor
  · intro h
    constructor
    · intro i
      by_contra! hi
      let s := ∑ k, a k
      let t := (|s| + 1) / (-a i)
      have ht : 0 < t := div_pos (by positivity) (neg_pos.mpr hi)
      have hta : t * a i = -(|s| + 1) := by
        have heq : t * (-a i) = |s| + 1 := div_mul_cancel₀ _ (neg_ne_zero.mpr hi.ne)
        simpa only [mul_neg, neg_neg] using congrArg (fun x : ℝ => -x) heq
      have hsum : (∑ k, (1 + (if k = i then t else 0)) * a k) = s + t * a i := by
        simp [s, add_mul, Finset.sum_add_distrib, ite_mul, Finset.sum_ite_eq']
      have hp := h (fun k => 1 + if k = i then t else 0) (by
        intro k
        split_ifs <;> positivity)
      change 0 < (∑ k, (1 + (if k = i then t else 0)) * a k) at hp
      rw [hsum, hta] at hp
      linarith only [hp, le_abs_self s]
    · by_contra! hz
      have hp := h (fun _ => 1) (fun _ => zero_lt_one)
      simp [hz] at hp
  · rintro ⟨ha, i, hi⟩ x hx
    exact Finset.sum_pos' (fun k _ => mul_nonneg (hx k).le (ha k))
      ⟨i, Finset.mem_univ i, mul_pos (hx i) (lt_of_le_of_ne (ha i) hi.symm)⟩

private theorem realEntries_mul {K L M : Type*} [Fintype L]
    (X : Matrix K L ℤ) (Y : Matrix L M ℤ) :
    realEntries (X * Y) = realEntries X * realEntries Y := by
  ext i j
  exact RingHom.map_matrix_mul X Y i j (Int.castRingHom ℝ)

private theorem realEntries_one {K : Type*} [DecidableEq K] :
    realEntries (1 : Matrix K K ℤ) = (1 : Matrix K K ℝ) := by
  ext i j
  simp [realEntries, Matrix.one_apply, Int.cast_ite]

theorem OMA.solution : type_of% @OMA.S_mo_314715.main := by
  intro I J _ _ _ _ e C Cinv C' Cinv' hCCinv hCinvC hCinv'C'
  let A := Cinv * (inclusion e * C')
  have hCA : C * A = inclusion e * C' := by
    dsimp only [A]
    rw [← Matrix.mul_assoc, hCCinv, Matrix.one_mul]
  refine ⟨hCA, ?_, ?_⟩
  · intro B hB
    calc
      B = Cinv * (C * B) := by rw [← Matrix.mul_assoc, hCinvC, Matrix.one_mul]
      _ = A := by rw [hB]
  · have hCAr : realEntries C * realEntries A =
        realEntries (inclusion e) * realEntries C' := by
      simpa only [realEntries_mul] using congrArg realEntries hCA
    have hCinvCr : realEntries Cinv * realEntries C = 1 := by
      simpa only [realEntries_mul, realEntries_one] using congrArg realEntries hCinvC
    have hrestrict (w : I → ℝ) : w ᵥ* realEntries (inclusion e) = w ∘ e := by
      funext j
      simp [Matrix.vecMul, dotProduct, realEntries, inclusion, Int.cast_ite, mul_ite,
        Finset.sum_ite_eq']
    have hrow (w : I → ℝ) :
        (w ᵥ* realEntries C) ᵥ* realEntries A = (w ∘ e) ᵥ* realEntries C' := by
      rw [Matrix.vecMul_vecMul, hCAr, ← Matrix.vecMul_vecMul, hrestrict]
    have honto (x : I → ℝ) :
        (x ᵥ* realEntries Cinv) ᵥ* realEntries C = x := by
      rw [Matrix.vecMul_vecMul, hCinvCr, Matrix.vecMul_one]
    constructor
    · intro h i j
      have hp : ∀ x : I → ℝ, (∀ k : I, 0 < x k) → 0 < ∑ k, x k * realEntries A k j := by
        intro x hx
        let w := x ᵥ* realEntries Cinv
        have hwx : w ᵥ* realEntries C = x := honto x
        have hw : w ∈ chamber C := by
          change ∀ k, 0 < (w ᵥ* realEntries C) k
          rw [hwx]
          exact hx
        have hj : 0 < ((w ∘ e) ᵥ* realEntries C') j := h w hw j
        rw [← hrow w, hwx] at hj
        exact hj
      exact Int.cast_nonneg_iff.mp (((positive_dotProduct_iff (fun k => realEntries A k j)).mp hp).1 i)
    · intro h w hw j
      have hcol : ∃ i : I, realEntries A i j ≠ 0 := by
        by_contra! hz
        have hzA (i : I) : A i j = 0 := by
          have hi : (A i j : ℝ) = 0 := hz i
          exact_mod_cast hi
        have hzC' (k : J) : C' k j = 0 := by
          have hentry := congrArg (fun M : Matrix I J ℤ => M (e k) j) hCA
          simpa [Matrix.mul_apply, hzA, inclusion, ite_mul, e.injective.eq_iff,
            Finset.sum_ite_eq] using hentry.symm
        have hdiag := congrArg (fun M : Matrix J J ℤ => M j j) hCinv'C'
        simp [Matrix.mul_apply, hzC', Matrix.one_apply_eq] at hdiag
      have hp : 0 < ∑ k, (w ᵥ* realEntries C) k * realEntries A k j :=
        (positive_dotProduct_iff (fun k => realEntries A k j)).mpr
          ⟨fun k => Int.cast_nonneg (h k j), hcol⟩ _ hw
      change 0 < ((w ∘ e) ᵥ* realEntries C') j
      rw [← hrow w]
      exact hp
