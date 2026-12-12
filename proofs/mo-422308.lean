import OMAStatements.S_mo_422308
import Mathlib

/-!
The Fibonacci datum has `d * d = d + 1`, so its FP dimension is `d + 2` with `1.6 < d < 1.62`.
A proper nontrivial fusion-closed subset `S` of `F` gives three distinct objects `1, a ∈ S, b ∉ S`;
dimensions at least one force these to be all objects and `x² + y² = d + 1`.
Closure kills `b` in `a ⊗ a`, forcing `x = 1`, then `y² = d`, and `b ⊗ b` gives an impossible
integer equation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_422308.main := by
  intro C hu h0 h1 I _ _ F hFP
  have hdf : C.dim false = 1 := by rw [← hu]; exact C.dim_unit
  have hd2 : C.dim true * C.dim true = C.dim true + 1 := by
    have h := C.dim_mul true true
    rw [Fintype.sum_bool, h0, h1, hdf] at h
    push_cast at h
    linarith
  have hFPC : OMA.S_mo_422308.FPDim C = C.dim true + 2 := by
    show ∑ i, C.dim i ^ 2 = _
    rw [Fintype.sum_bool, hdf]
    linear_combination hd2
  have hd1 := C.dim_ge_one true
  have hF : ∑ i, F.dim i ^ 2 = C.dim true + 2 := by rw [← hFPC]; exact hFP
  generalize C.dim true = d at hd2 hd1 hF
  have hdl : 1.6 < d := by
    by_contra h
    rw [not_lt] at h
    linarith [mul_nonneg (sub_nonneg.2 h) (by linarith : (0:ℝ) ≤ d + 0.6)]
  have hdu : d < 1.62 := by
    by_contra h
    rw [not_lt] at h
    linarith [mul_nonneg (sub_nonneg.2 h) (by linarith : (0:ℝ) ≤ d + 0.62)]
  intro S hunit _ hmulS
  by_contra hne
  rw [not_or] at hne
  obtain ⟨hne1, hne2⟩ := hne
  obtain ⟨a, haS, hau⟩ : ∃ a ∈ S, a ≠ F.unit := by
    by_contra h
    exact hne1 (Finset.eq_singleton_iff_unique_mem.2
      ⟨hunit, fun x hx => by_contra fun hx' => h ⟨x, hx, hx'⟩⟩)
  obtain ⟨b, hbS⟩ : ∃ b, b ∉ S := by
    by_contra h
    exact hne2 (Finset.eq_univ_iff_forall.2 fun x => by_contra fun hx => h ⟨x, hx⟩)
  have hbu : b ≠ F.unit := fun h => hbS (h ▸ hunit)
  have hba : b ≠ a := fun h => hbS (h ▸ haS)
  have hx1 := F.dim_ge_one a
  have hy1 := F.dim_ge_one b
  have sx := mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hx1)
  have sy := mul_nonneg (sub_nonneg.2 hy1) (sub_nonneg.2 hy1)
  have huniv : (Finset.univ : Finset I) = {F.unit, a, b} := by
    ext c
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_contra hc
    rw [not_or, not_or] at hc
    obtain ⟨h1', h2', h3'⟩ := hc
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({c, F.unit, a, b} : Finset I)) (fun i _ _ => sq_nonneg (F.dim i))
    rw [Finset.sum_insert (by simp [h1', h2', h3']), Finset.sum_insert (by simp [hau.symm, hbu.symm]),
      Finset.sum_insert (by simp [hba.symm]), Finset.sum_singleton, F.dim_unit, hF] at hsub
    have hc1 := F.dim_ge_one c
    linarith [mul_nonneg (sub_nonneg.2 hc1) (sub_nonneg.2 hc1)]
  have hxy : F.dim a ^ 2 + F.dim b ^ 2 = d + 1 := by
    have h := hF
    rw [huniv, Finset.sum_insert (by simp [hau.symm, hbu.symm]),
      Finset.sum_insert (by simp [hba.symm]), Finset.sum_singleton, F.dim_unit] at h
    linarith
  have hx : F.dim a = 1 := by
    have hA := F.dim_mul a a
    rw [huniv, Finset.sum_insert (by simp [hau.symm, hbu.symm]),
      Finset.sum_insert (by simp [hba.symm]), Finset.sum_singleton, F.dim_unit] at hA
    have hmb : F.mul a a b = 0 := by
      by_contra h
      exact hbS (hmulS a haS a haS b (Nat.pos_of_ne_zero h))
    rw [hmb] at hA
    simp only [Nat.cast_zero, zero_mul, add_zero, mul_one] at hA
    have hxd : F.dim a ^ 2 < 1.62 := by linarith
    generalize F.mul a a F.unit = m0 at hA
    generalize F.mul a a a = m1 at hA
    have c0 : (0:ℝ) ≤ m0 := Nat.cast_nonneg m0
    have c1 : (0:ℝ) ≤ m1 := Nat.cast_nonneg m1
    have hm1 : m1 ≤ 1 := by
      by_contra h
      have h2 : (2:ℝ) ≤ m1 := by exact_mod_cast (show 2 ≤ m1 by omega)
      linarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hx1)]
    have hm0 : m0 ≤ 1 := by
      by_contra h
      have h2 : (2:ℝ) ≤ m0 := by exact_mod_cast (show 2 ≤ m0 by omega)
      linarith [mul_nonneg c1 (by linarith : (0:ℝ) ≤ F.dim a)]
    interval_cases m0 <;> interval_cases m1 <;> push_cast at hA <;> linarith
  rw [hx] at hxy
  have hy2 : F.dim b * F.dim b = d := by linarith
  have hyu : F.dim b < 1.28 := by
    by_contra h
    rw [not_lt] at h
    linarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hy1)]
  have hB := F.dim_mul b b
  rw [huniv, Finset.sum_insert (by simp [hau.symm, hbu.symm]),
    Finset.sum_insert (by simp [hba.symm]), Finset.sum_singleton, F.dim_unit, hx, hy2] at hB
  generalize F.mul b b F.unit = n0 at hB
  generalize F.mul b b a = na at hB
  generalize F.mul b b b = nb at hB
  have c0 : (0:ℝ) ≤ n0 := Nat.cast_nonneg n0
  have ca : (0:ℝ) ≤ na := Nat.cast_nonneg na
  have cb : (0:ℝ) ≤ nb := Nat.cast_nonneg nb
  have hyb := mul_nonneg cb (by linarith : (0:ℝ) ≤ F.dim b)
  have hnb : nb ≤ 1 := by
    by_contra h
    have h2 : (2:ℝ) ≤ nb := by exact_mod_cast (show 2 ≤ nb by omega)
    linarith [mul_nonneg (sub_nonneg.2 h2) (by linarith : (0:ℝ) ≤ F.dim b)]
  have hn0 : n0 ≤ 1 := by
    by_contra h
    have h2 : (2:ℝ) ≤ n0 := by exact_mod_cast (show 2 ≤ n0 by omega)
    linarith
  have hna : na ≤ 1 := by
    by_contra h
    have h2 : (2:ℝ) ≤ na := by exact_mod_cast (show 2 ≤ na by omega)
    linarith
  interval_cases n0 <;> interval_cases na <;> interval_cases nb <;> push_cast at hB <;> linarith
