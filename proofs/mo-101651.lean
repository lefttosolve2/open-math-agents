import OMAStatements.S_mo_101651
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Max

open OMA.S_mo_101651 Matrix Finset

namespace PrincipalDeletion
variable {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ} {z : Fin n → ℝ}

-- At a zero of a nonnegative vector, a strictly negative edge to a
-- positive entry would make that row of the matrix product negative.
lemma minimum_principle (hM : SingularIrreducibleM M) (hz : ∀ i, 0 < z i)
    (hMz : M *ᵥ z = 0) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ (M *ᵥ x) i) :
    ∃ a : ℝ, x = a • z := by
  obtain ⟨m, _, hm⟩ := exists_min_image univ (fun i => x i / z i) univ_nonempty
  let a := x m / z m
  let y := x - a • z
  have hy (i) : 0 ≤ y i := sub_nonneg.mpr ((le_div_iff₀ (hz i)).mp (hm i (mem_univ _)))
  have hym : y m = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ (hz m).ne').symm
  have hmy : M *ᵥ y = M *ᵥ x := by
    rw [show y = x - a • z from rfl, mulVec_sub, mulVec_smul, hMz, smul_zero, sub_zero]
  let S := univ.filter (fun i => y i = 0)
  have hs (i) : i ∈ S ↔ y i = 0 := by simp [S]
  have hu : S = univ := by
    by_contra h
    obtain ⟨i,hi,j,hj,he⟩ := hM.2.1 S ⟨m,(hs m).mpr hym⟩ h
    have hp : 0 < y j := lt_of_le_of_ne (hy j) (fun h => hj ((hs j).mpr h.symm))
    have hneg : (M *ᵥ y) i < 0 := by
      change (∑ l, M i l * y l) < 0
      refine sum_neg' ?_ ⟨j, mem_univ _, mul_neg_of_neg_of_pos he hp⟩
      intro l _
      by_cases hil : i = l
      · subst l
        simp [(hs i).mp hi]
      · exact mul_nonpos_of_nonpos_of_nonneg (hM.1 i l hil) (hy l)
    rw [hmy] at hneg
    exact (hx i).not_gt hneg
  exact ⟨a, sub_eq_zero.mp (show y = 0 from funext fun i => (hs i).mp (hu ▸ mem_univ i))⟩

lemma rigidity (hM : SingularIrreducibleM M) (hz : ∀ i, 0 < z i)
    (hMz : M *ᵥ z = 0) (x : Fin n → ℝ)
    (hx : (∀ i, 0 ≤ (M *ᵥ x) i) ∨ (∀ i, (M *ᵥ x) i ≤ 0)) : ∃ a : ℝ, x = a • z := by
  rcases hx with h | h
  · exact minimum_principle hM hz hMz x h
  · obtain ⟨a, ha⟩ := minimum_principle hM hz hMz (-x) (by simpa [mulVec_neg] using h)
    exact ⟨-a, by rw [neg_smul, ← ha, neg_neg]⟩

lemma updated_row (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin n) :
    (updated M *ᵥ x) i = (M *ᵥ x) i + ∑ j, x j := by
  rw [updated, add_mulVec, Pi.add_apply]
  simp [mulVec, dotProduct]


lemma invertible_update (hM : SingularIrreducibleM M) (hz : ∀ i, 0 < z i)
    (hMz : M *ᵥ z = 0) : IsUnit (updated M).det := by
  have zero_kernel (x : Fin n → ℝ) (h : updated M *ᵥ x = 0) : x = 0 := by
    have hx (i) : (M *ᵥ x) i + ∑ j, x j = 0 := by rw [← updated_row, h]; rfl
    have hsign : (∀ i, 0 ≤ (M *ᵥ x) i) ∨ (∀ i, (M *ᵥ x) i ≤ 0) := by
      rcases le_total (∑ j, x j) 0 with hsum|hsum
      · exact Or.inl fun i => by linarith [hx i]
      · exact Or.inr fun i => by linarith [hx i]
    obtain ⟨a, rfl⟩ := rigidity hM hz hMz x hsign
    have hs := hx 0
    simp only [mulVec_smul, hMz, mul_zero, Pi.zero_apply, zero_add,
      Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hs
    have hpos : 0 < ∑ i, z i := Finset.sum_pos (fun i _ => hz i) univ_nonempty
    rw [(mul_eq_zero.mp hs).resolve_right hpos.ne', zero_smul]
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y h
  exact sub_eq_zero.mp (zero_kernel (x - y) (by rw [mulVec_sub, h, sub_self]))

lemma recover (M : Matrix (Fin n) (Fin n) ℝ) (hu : IsUnit (updated M).det)
    (x b : Fin n → ℝ) (h : M *ᵥ x = b) :
    (updated M)⁻¹ *ᵥ b + (∑ i, x i) • ((updated M)⁻¹ *ᵥ fun _ => 1) = x := by
  rw [← mulVec_smul, ← mulVec_add]
  have he : b + (∑ i, x i) • (fun _ : Fin n => (1 : ℝ)) = updated M *ᵥ x := by
    funext i
    simp [updated_row,h]
  rw [he, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]

-- A deleted solution has a residual supported on one row. Rigidity forces it to vanish.
lemma restore (hM : SingularIrreducibleM M) {b x y : Fin n → ℝ} (hy : M *ᵥ y = b)
    (i : Fin n) (hx : ∀ j, j ≠ i → (M *ᵥ x) j = b j) : M *ᵥ x = b := by
  obtain ⟨w,hw,hmw⟩ := hM.2.2
  have hzero (j) (hj : j ≠ i) : (M *ᵥ (x-y)) j = 0 := by
    rw [mulVec_sub, Pi.sub_apply, hy, hx j hj, sub_self]
  have hsign : (∀ j, 0 ≤ (M *ᵥ (x-y)) j) ∨ (∀ j, (M *ᵥ (x-y)) j ≤ 0) := by
    rcases le_total 0 ((M *ᵥ (x-y)) i) with hi | hi
    · left; intro j; by_cases hj : j = i
      · exact hj.symm ▸ hi
      · exact (hzero j hj).ge
    · right; intro j; by_cases hj : j = i
      · exact hj.symm ▸ hi
      · exact (hzero j hj).le
  obtain ⟨a, ha⟩ := rigidity hM hw hmw (x-y) hsign
  have h : M *ᵥ (x-y) = 0 := by rw [ha, mulVec_smul, hmw, smul_zero]
  rwa [mulVec_sub, hy, sub_eq_zero] at h


end PrincipalDeletion
open PrincipalDeletion

theorem OMA.solution : type_of% @OMA.S_mo_101651.main := by
  intro n hn M b hM hb
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨z,hz,hMz⟩ := hM.2.2
  obtain ⟨y, hy⟩ := hb
  have hu := invertible_update hM hz hMz
  let u := (updated M)⁻¹ *ᵥ (fun _ => 1)
  let v := (updated M)⁻¹ *ᵥ b
  have hs : 0 < ∑ i, z i := Finset.sum_pos (fun i _ => hz i) univ_nonempty
  have hzu : (∑ i, z i) • u = z := by
    simpa [u] using recover M hu z 0 hMz
  have hpos (i) : 0 < u i := by
    have h : 0 < (∑ i, z i) * u i := by
      change 0 < ((∑ i, z i) • u) i
      rw [hzu]
      exact hz i
    exact pos_of_mul_pos_right h hs.le
  have hMu : M *ᵥ u = 0 := by
    rw [← hzu, mulVec_smul] at hMz
    exact (smul_eq_zero.mp hMz).resolve_left hs.ne'
  have hMv : M *ᵥ v = b := by
    have ha : v + (∑ i, y i) • u = y := recover M hu y b hy
    have he := congrArg (fun w => M *ᵥ w) ha
    simpa [mulVec_add, mulVec_smul, hMu, hy] using he
  have crit (i) : eligible M b i ↔ ∀ j, score M b i ≤ score M b j := by
    change eligible M b i ↔ ∀ j, v i / u i ≤ v j / u j
    constructor
    · rintro ⟨x, hxi, hx, hnon⟩ j
      have hx' := restore hM hy i hx
      have eq : v + (∑ i, x i) • u = x := recover M hu x b hx'
      have eqj (l) : v l + (∑ i, x i) * u l = x l := congrFun eq l
      have eqi : v i / u i = -(∑ i, x i) := by
        apply (div_eq_iff (hpos i).ne').mpr
        rw [neg_mul]
        linarith [eqj i]
      rw [eqi, le_div_iff₀ (hpos j), neg_mul]
      linarith [eqj j, hnon j]
    · intro h
      refine ⟨v - (v i / u i) • u, ?_, ?_, ?_⟩
      · exact sub_eq_zero.mpr (div_mul_cancel₀ _ (hpos i).ne').symm
      · intro j _
        rw [mulVec_sub, mulVec_smul, hMv, hMu, smul_zero, sub_zero]
      · intro j
        exact sub_nonneg.mpr ((le_div_iff₀ (hpos j)).mp (h j))
  obtain ⟨i, _, hi⟩ := exists_min_image univ (score M b) univ_nonempty
  exact ⟨hu.ne_zero, hpos, ⟨i,(crit i).mpr fun j => hi j (mem_univ _)⟩, crit⟩

