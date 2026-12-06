import OMAStatements.S_arxiv_2003_09570
import Mathlib

theorem OMA.cov {B : Type*} [CStarAlgebra B] (V : B) (U : unitary B) (n : ℕ)
    (h : V * (U : B) = (↑(U ^ n) : B) * V) (q : ℤ) :
    (↑(U ^ ((n : ℤ) * q)) : B) * V = V * (↑(U ^ q) : B) := by
  have hUinv : (U : B) * ((U⁻¹ : unitary B) : B) = 1 := by
    rw [← Submonoid.coe_mul, mul_inv_cancel]; rfl
  induction q using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [mul_add, mul_one, zpow_add, zpow_add, zpow_one, Submonoid.coe_mul, Submonoid.coe_mul,
      zpow_natCast, mul_assoc, ← h, ← mul_assoc, ih, mul_assoc]
  | pred k ih =>
    have e1 : U ^ ((n : ℤ) * (-(k : ℤ) - 1)) * U ^ n = U ^ ((n:ℤ) * (-(k:ℤ))) := by
      rw [← zpow_natCast, ← zpow_add]; congr 1; ring
    have e2 : U ^ (-(k : ℤ) - 1) = U ^ (-(k:ℤ)) * U⁻¹ := by
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one]
    calc (↑(U ^ ((n : ℤ) * (-(k : ℤ) - 1))) : B) * V
        = (↑(U ^ ((n : ℤ) * (-(k : ℤ) - 1))) : B) * (V * (U : B)) * ((U⁻¹ : unitary B) : B) := by
          rw [mul_assoc, mul_assoc, hUinv, mul_one]
      _ = (↑(U ^ ((n : ℤ) * (-(k : ℤ) - 1)) * U ^ n) : B) * V * ((U⁻¹ : unitary B) : B) := by
          rw [h, Submonoid.coe_mul]; simp only [mul_assoc]
      _ = V * (↑(U ^ (-(k : ℤ) - 1)) : B) := by
          rw [e1, ih, e2, Submonoid.coe_mul, mul_assoc]

theorem OMA.vanish {B : Type*} [CStarAlgebra B] (V : B) (U : unitary B) (n : ℕ)
    (hV : star V * V = 1)
    (hsum : (∑ i ∈ Finset.range n,
        (↑(U ^ i) : B) * V * star V * star ((↑(U ^ i) : B))) = 1)
    (i : ℕ) (hi0 : 0 < i) (hin : i < n) :
    star V * (↑(U ^ i) : B) * V = 0 := by
  let _ := CStarAlgebra.spectralOrder B
  let _ := CStarAlgebra.spectralOrderedRing B
  set b : ℕ → B := fun j => star V * (↑(U ^ j) : B) * V with hb
  have hterm : ∀ j, star V * ((↑(U ^ j) : B) * V * star V * star ((↑(U ^ j) : B))) * V
      = b j * star (b j) := by
    intro j
    simp only [hb, star_mul, star_star]
    simp only [mul_assoc]
  have htot : (∑ j ∈ Finset.range n, b j * star (b j)) = 1 := by
    have := congrArg (fun x => star V * x * V) hsum
    simp only [Finset.mul_sum, Finset.sum_mul, mul_one, hV] at this
    rw [← this]; exact Finset.sum_congr rfl (fun j _ => (hterm j).symm)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_succ'] at htot
  have hb0 : b 0 * star (b 0) = 1 := by
    simp [hb, hV]
  rw [hb0, add_eq_right] at htot
  have h0 : ∀ j ∈ Finset.range m, b (j + 1) * star (b (j + 1)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_star_self_nonneg (b (j + 1)))).mp htot
  have := h0 (i - 1) (Finset.mem_range.mpr (by omega))
  rw [show i - 1 + 1 = i by omega] at this
  exact (CStarRing.mul_star_self_eq_zero_iff _).mp this

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_09570.main := by
  intro B _ S V U _ h1 _ hV hcov hsum n z hz
  have h1n : 1 < (n : ℕ) := h1 _ n.2
  set m : ℕ := (n : ℕ)
  have hm : 0 < (m : ℤ) := by omega
  have hr0 : 0 ≤ z % (m : ℤ) := Int.emod_nonneg _ hm.ne'
  have hrlt : z % (m : ℤ) < m := Int.emod_lt_of_pos _ hm
  have hrne : z % (m : ℤ) ≠ 0 := fun h => hz (Int.dvd_of_emod_eq_zero h)
  have hz' : z = ((z % (m : ℤ)).toNat : ℤ) + (m : ℤ) * (z / (m : ℤ)) := by
    rw [Int.toNat_of_nonneg hr0]; exact (Int.emod_add_mul_ediv z m).symm
  have hU : (↑(U ^ z) : B) = (↑(U ^ (z % (m : ℤ)).toNat) : B) * (↑(U ^ ((m : ℤ) * (z / (m : ℤ)))) : B) := by
    rw [← Submonoid.coe_mul, ← zpow_natCast, ← zpow_add, ← hz']
  rw [hU, mul_assoc, mul_assoc, OMA.cov (V n) U m (hcov n), ← mul_assoc, ← mul_assoc,
    OMA.vanish (V n) U m (hV n) (hsum n) _ (by omega) (by omega), zero_mul]
