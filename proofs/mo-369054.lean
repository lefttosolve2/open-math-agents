import OMAStatements.S_mo_369054
import Mathlib

open OMA.S_mo_369054

/-- The explicit Coxeter matrix: superdiagonal ones and a last row of `-1`. -/
def OMA.N369054 (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  fun i j => (if j.val = i.val + 1 then 1 else 0) - (if i.val = m then 1 else 0)

theorem OMA.eq369054 (m : ℕ) : M (m + 1) = OMA.N369054 m := by
  have hdet : (C (m + 1)).det = 1 := by
    rw [Matrix.det_of_upperTriangular]
    · simp [C]
    · intro i j hij
      have hij' : j < i := hij
      simp only [C]
      rw [if_neg (not_le.2 hij')]
  have hCN : C (m + 1) * OMA.N369054 m = -(C (m + 1)).transpose := by
    ext i j
    rw [Matrix.mul_apply]
    have hterm : ∀ k : Fin (m + 1), C (m + 1) i k * OMA.N369054 m k j
        = (if i ≤ k ∧ j.val = k.val + 1 then (1 : ℤ) else 0)
          - (if i ≤ k ∧ k.val = m then (1 : ℤ) else 0) := by
      intro k
      simp only [C, OMA.N369054]
      by_cases h1 : i ≤ k <;> by_cases h2 : j.val = k.val + 1 <;> by_cases h3 : k.val = m <;>
        simp [h1, h2, h3]
    simp only [hterm, Finset.sum_sub_distrib]
    have hS2 : ∑ k : Fin (m + 1), (if i ≤ k ∧ k.val = m then (1 : ℤ) else 0) = 1 := by
      rw [Finset.sum_eq_single (Fin.last m)]
      · rw [if_pos ⟨Fin.le_last i, Fin.val_last m⟩]
      · intro k _ hk
        rw [if_neg]
        rintro ⟨-, h2⟩
        exact hk (Fin.ext h2)
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hS2]
    have hS1 : ∑ k : Fin (m + 1), (if i ≤ k ∧ j.val = k.val + 1 then (1 : ℤ) else 0)
        = if i.val < j.val then 1 else 0 := by
      by_cases hij : i.val < j.val
      · rw [if_pos hij]
        have hk0 : j.val - 1 < m + 1 := by omega
        rw [Finset.sum_eq_single (⟨j.val - 1, hk0⟩ : Fin (m + 1))]
        · rw [if_pos]
          refine ⟨?_, ?_⟩
          · show i.val ≤ j.val - 1
            omega
          · show j.val = j.val - 1 + 1
            omega
        · intro k _ hk
          rw [if_neg]
          rintro ⟨-, h2⟩
          apply hk
          apply Fin.ext
          show k.val = j.val - 1
          omega
        · intro h
          exact absurd (Finset.mem_univ _) h
      · rw [if_neg hij]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [if_neg]
        rintro ⟨h1, h2⟩
        have h1' : i.val ≤ k.val := h1
        omega
    rw [hS1]
    simp only [Matrix.neg_apply, Matrix.transpose_apply, C]
    by_cases hij : i.val < j.val
    · rw [if_pos hij, if_neg (by
        intro h
        have h' : j.val ≤ i.val := h
        omega)]
      norm_num
    · rw [if_neg hij, if_pos (by
        show j.val ≤ i.val
        omega)]
      norm_num
  have hunit : IsUnit (C (m + 1)).det := by
    rw [hdet]
    exact isUnit_one
  show -((C (m + 1))⁻¹ * (C (m + 1)).transpose) = OMA.N369054 m
  rw [← Matrix.mul_neg, ← hCN, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]

theorem OMA.row369054 (m : ℕ) (v : Fin (m + 1) → ℤ) (i : Fin (m + 1)) :
    (OMA.N369054 m).mulVec v i
      = (if h : i.val + 1 < m + 1 then v ⟨i.val + 1, h⟩ else 0)
        - (if i.val = m then ∑ j, v j else 0) := by
  show ∑ j, OMA.N369054 m i j * v j = _
  have hterm : ∀ j : Fin (m + 1), OMA.N369054 m i j * v j
      = (if j.val = i.val + 1 then v j else 0) - (if i.val = m then v j else 0) := by
    intro j
    simp only [OMA.N369054]
    split_ifs <;> ring
  simp only [hterm, Finset.sum_sub_distrib]
  congr 1
  · by_cases h : i.val + 1 < m + 1
    · rw [dif_pos h, Finset.sum_eq_single (⟨i.val + 1, h⟩ : Fin (m + 1))]
      · rw [if_pos rfl]
      · intro j _ hj
        rw [if_neg]
        intro h2
        exact hj (Fin.ext h2)
      · intro h2
        exact absurd (Finset.mem_univ _) h2
    · rw [dif_neg h]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg]
      intro h2
      have := j.isLt
      omega
  · by_cases h : i.val = m
    · simp [h]
    · simp [h]

theorem OMA.sum369054 (m : ℕ) (v : Fin (m + 1) → ℤ) :
    ∑ i, (OMA.N369054 m).mulVec v i = -v 0 := by
  simp only [OMA.row369054, Finset.sum_sub_distrib]
  have h1 : ∑ i : Fin (m + 1), (if h : i.val + 1 < m + 1 then v ⟨i.val + 1, h⟩ else 0)
      = ∑ i : Fin m, v i.succ := by
    rw [Fin.sum_univ_castSucc]
    have hlast : (if h : (Fin.last m).val + 1 < m + 1 then v ⟨(Fin.last m).val + 1, h⟩ else 0)
        = 0 := by
      rw [dif_neg]
      simp
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (Fin.castSucc i).val + 1 < m + 1 := by
      have := i.isLt
      rw [Fin.val_castSucc]
      omega
    rw [dif_pos hi]
    exact congrArg v (Fin.ext rfl)
  have h2 : ∑ i : Fin (m + 1), (if i.val = m then ∑ j, v j else 0) = ∑ j, v j := by
    rw [Finset.sum_eq_single (Fin.last m)]
    · simp
    · intro i _ hi
      rw [if_neg]
      intro h
      exact hi (Fin.ext h)
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [h1, h2, Fin.sum_univ_succ v]
  ring

/-- Extension of a vector to a function of period `m + 2` with total sum zero. -/
def OMA.E369054 (m : ℕ) (v : Fin (m + 1) → ℤ) (i : ℕ) : ℤ :=
  if h : i % (m + 2) < m + 1 then v ⟨i % (m + 2), h⟩ else -∑ j, v j

theorem OMA.shift369054 (m : ℕ) (v : Fin (m + 1) → ℤ) (i : ℕ) :
    OMA.E369054 m ((OMA.N369054 m).mulVec v) i = OMA.E369054 m v (i + 1) := by
  have hr : i % (m + 2) < m + 2 := Nat.mod_lt _ (by omega)
  by_cases h : i % (m + 2) < m + 1
  · have hnext : (i + 1) % (m + 2) = i % (m + 2) + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m + 2),
        Nat.mod_eq_of_lt (by omega : i % (m + 2) + 1 < m + 2)]
    rw [OMA.E369054, dif_pos h, OMA.row369054]
    dsimp only
    by_cases h2 : i % (m + 2) + 1 < m + 1
    · rw [dif_pos h2, if_neg (by omega : ¬ i % (m + 2) = m), sub_zero]
      rw [OMA.E369054, dif_pos (by rw [hnext]; exact h2)]
      exact congrArg v (Fin.ext hnext.symm)
    · have hm : i % (m + 2) = m := by omega
      rw [dif_neg h2, if_pos hm, zero_sub]
      rw [OMA.E369054, dif_neg (by rw [hnext]; omega)]
  · have hr' : i % (m + 2) = m + 1 := by omega
    have hnext : (i + 1) % (m + 2) = 0 := by
      rw [Nat.add_mod, hr', Nat.mod_eq_of_lt (by omega : 1 < m + 2)]
      exact Nat.mod_self _
    rw [OMA.E369054, dif_neg h, OMA.sum369054, neg_neg]
    rw [OMA.E369054, dif_pos (by rw [hnext]; omega)]
    exact congrArg v (Fin.ext hnext.symm)

theorem OMA.iter369054 (m : ℕ) : ∀ (k : ℕ) (v : Fin (m + 1) → ℤ) (i : ℕ),
    OMA.E369054 m ((OMA.N369054 m ^ k).mulVec v) i = OMA.E369054 m v (i + k) := by
  intro k
  induction k with
  | zero =>
    intro v i
    simp
  | succ k ih =>
    intro v i
    rw [pow_succ', ← Matrix.mulVec_mulVec, OMA.shift369054, ih]
    congr 1
    omega

theorem OMA.val369054 (m : ℕ) (v : Fin (m + 1) → ℤ) (j : Fin (m + 1)) :
    OMA.E369054 m v j.val = v j := by
  have hj : j.val % (m + 2) = j.val := Nat.mod_eq_of_lt (by have := j.isLt; omega)
  rw [OMA.E369054, dif_pos (by rw [hj]; exact j.isLt)]
  exact congrArg v (Fin.ext hj)

theorem OMA.solution : type_of% @OMA.S_mo_369054.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [OMA.eq369054]
  constructor
  · have hv : ∀ v : Fin (m + 1) → ℤ, (OMA.N369054 m ^ (m + 1 + 1)).mulVec v = v := by
      intro v
      funext j
      rw [← OMA.val369054 m ((OMA.N369054 m ^ (m + 1 + 1)).mulVec v) j, OMA.iter369054,
        ← OMA.val369054 m v j]
      unfold OMA.E369054
      have hmod : (j.val + (m + 1 + 1)) % (m + 2) = j.val % (m + 2) := Nat.add_mod_right _ _
      simp only [hmod]
    ext i j
    have h1 := congrFun (hv (Pi.single j 1)) i
    rw [Matrix.mulVec_single_one] at h1
    have h2 : (OMA.N369054 m ^ (m + 1 + 1)) i j = (Pi.single j (1 : ℤ) : Fin (m + 1) → ℤ) i := h1
    rw [h2, Matrix.one_apply, Pi.single_apply]
  · intro k hk1 hk2 hone
    have h1 := OMA.iter369054 m k (Pi.single 0 1) 0
    rw [hone, Matrix.one_mulVec, zero_add] at h1
    have h0 : OMA.E369054 m (Pi.single 0 1) 0 = 1 := by
      have h3 := OMA.val369054 m (Pi.single (0 : Fin (m + 1)) (1 : ℤ)) 0
      simpa using h3
    rw [h0] at h1
    have hkmod : k % (m + 2) = k := Nat.mod_eq_of_lt (by omega)
    unfold OMA.E369054 at h1
    by_cases hk : k < m + 1
    · rw [dif_pos (by rw [hkmod]; exact hk)] at h1
      rw [Pi.single_apply, if_neg] at h1
      · exact one_ne_zero h1
      · intro h
        have h4 := congrArg Fin.val h
        simp only [hkmod] at h4
        have h5 : k = 0 := h4
        omega
    · rw [dif_neg (by rw [hkmod]; exact hk)] at h1
      simp at h1
