import OMAStatements.S_mo_314715

open OMA.S_mo_314715
open scoped Matrix

variable {I J K : Type*}

private theorem cast_mul [Fintype J] (A : Matrix I J ℤ) (B : Matrix J K ℤ) :
    realEntries (A * B) = realEntries A * realEntries B :=
  Matrix.map_mul (f := Int.castRingHom ℝ)

private theorem cast_one [DecidableEq I] : realEntries (1 : Matrix I I ℤ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

private theorem restrict_weight [Fintype I] [DecidableEq I] (e : J ↪ I) (w : I → ℝ) :
    w ᵥ* realEntries (inclusion e) = w ∘ e := by
  ext j
  rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single (e j)]
  · simp [inclusion]
  · intro i _ hi
    simp [inclusion, hi]
  · simp

private theorem included_entry [Fintype J] [DecidableEq I]
    (e : J ↪ I) (B : Matrix J K ℤ) (j : J) (k : K) :
    (inclusion e * B) (e j) k = B j k := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp [inclusion]
  · intro b _ hb
    have hne : e j ≠ e b := fun h => hb (e.injective h.symm)
    simp [inclusion, hne]
  · simp

/-- A negative entry can be detected by increasing one positive coordinate. -/
private theorem entries_nonnegative [Fintype I] [DecidableEq I] (A : Matrix I J ℝ)
    (h : ∀ x : I → ℝ, (∀ i, 0 < x i) → ∀ j, 0 < (x ᵥ* A) j) :
    ∀ i j, 0 ≤ A i j := by
  intro i j
  by_contra! hneg
  let base := ((1 : I → ℝ) ᵥ* A) j
  let t := (|base| + 1) / (-A i j)
  have hden : 0 < -A i j := neg_pos.mpr hneg
  have ht : 0 < t := div_pos (by positivity) hden
  let x := (1 : I → ℝ) + Pi.single i t
  have hx (k : I) : 0 < x k := by
    by_cases hk : k = i
    · subst k
      simpa [x] using add_pos (zero_lt_one' ℝ) ht
    · simp [x, hk]
  have hpositive := h x hx j
  have ht_mul : t * (-A i j) = |base| + 1 := div_mul_cancel₀ _ hden.ne'
  have hvalue : (x ᵥ* A) j = base + t * A i j := by
    simp [x, base, Matrix.add_vecMul, Matrix.single_vecMul]
  rw [hvalue] at hpositive
  linarith only [hpositive, ht_mul, le_abs_self base]

theorem OMA.solution : type_of% @OMA.S_mo_314715.main := by
  intro I J _ _ _ _ e C Cinv C' Cinv' hC hCinv hCinv'
  let A := Cinv * (inclusion e * C')
  have hA : C * A = inclusion e * C' := by
    rw [show A = Cinv * (inclusion e * C') from rfl, ← Matrix.mul_assoc, hC, Matrix.one_mul]
  have hcoord (w : I → ℝ) :
      (w ᵥ* realEntries C) ᵥ* realEntries A = (w ∘ e) ᵥ* realEntries C' := by
    rw [Matrix.vecMul_vecMul, ← cast_mul, hA, cast_mul, ← Matrix.vecMul_vecMul, restrict_weight]
  refine ⟨hA, ?_, ?_⟩
  · intro B hB
    calc
      B = Cinv * (C * B) := by rw [← Matrix.mul_assoc, hCinv, Matrix.one_mul]
      _ = A := by rw [hB]
  constructor
  · intro h i j
    have hpositive (x : I → ℝ) (hx : ∀ i, 0 < x i) :
        ∀ j, 0 < (x ᵥ* realEntries A) j := by
      let w := x ᵥ* realEntries Cinv
      have hw : w ᵥ* realEntries C = x := by
        change (x ᵥ* realEntries Cinv) ᵥ* realEntries C = x
        rw [Matrix.vecMul_vecMul, ← cast_mul, hCinv, cast_one, Matrix.vecMul_one]
      have hwmem : w ∈ chamber C := by
        change ∀ i, 0 < (w ᵥ* realEntries C) i
        rwa [hw]
      have hproj : ∀ j, 0 < ((w ∘ e) ᵥ* realEntries C') j := h w hwmem
      rwa [← hcoord w, hw] at hproj
    have hr := entries_nonnegative (realEntries A) hpositive i j
    change 0 ≤ (A i j : ℝ) at hr
    exact_mod_cast hr
  · intro h w hw j
    rw [← hcoord w]
    have hpos : ∃ i, 0 < A i j := by
      by_contra! hnpos
      have hzero (i : I) : A i j = 0 := le_antisymm (hnpos i) (h i j)
      have hzero' (k : J) : C' k j = 0 := by
        rw [← included_entry e C' k j, ← hA, Matrix.mul_apply]
        simp [hzero]
      have hjj := congrFun (congrFun hCinv' j) j
      simp [Matrix.mul_apply, hzero'] at hjj
    obtain ⟨i, hi⟩ := hpos
    have hweight (k : I) : 0 < (w ᵥ* realEntries C) k := hw k
    have hentry (k : I) : 0 ≤ (realEntries A) k j := by
      change 0 ≤ (A k j : ℝ)
      exact_mod_cast h k j
    have hentry_pos : 0 < (realEntries A) i j := by
      change 0 < (A i j : ℝ)
      exact_mod_cast hi
    change 0 < ∑ k, (w ᵥ* realEntries C) k * (realEntries A) k j
    exact Finset.sum_pos' (fun k _ => mul_nonneg (hweight k).le (hentry k))
      ⟨i, Finset.mem_univ i, mul_pos (hweight i) hentry_pos⟩
