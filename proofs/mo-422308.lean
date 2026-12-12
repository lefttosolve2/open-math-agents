import OMAStatements.S_mo_422308

open OMA.S_mo_422308

namespace OMA.P_mo_422308

lemma a_eq_one (a b : ℝ) (ha1 : 1 ≤ a) (ha2 : a ^ 2 < 2) (p q : ℕ)
    (h : (p : ℝ) * 1 + q * a + 0 * b = a * a) : a = 1 := by
  rcases (show q = 0 ∨ q = 1 ∨ 2 ≤ q by omega) with hq | hq | hq <;>
  rcases (show p = 0 ∨ p = 1 ∨ 2 ≤ p by omega) with hp | hp | hp
  all_goals
    first
    | have hq' : (q : ℝ) = 0 := by exact_mod_cast hq
    | have hq' : (q : ℝ) = 1 := by exact_mod_cast hq
    | have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  all_goals
    first
    | have hp' : (p : ℝ) = 0 := by exact_mod_cast hp
    | have hp' : (p : ℝ) = 1 := by exact_mod_cast hp
    | have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  all_goals nlinarith [sq_nonneg (a - 1), (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]

lemma b_false (b d : ℝ) (hb1 : 1 ≤ b) (hbd : b ^ 2 = d) (hd1 : 1 < d) (hd2 : d < 2)
    (hdd : d ^ 2 = d + 1) (p q r : ℕ)
    (h : (p : ℝ) * 1 + q * 1 + r * b = b * b) : False := by
  have hN : ((p + q : ℕ) : ℝ) + r * b = d := by rw [← hbd, sq]; push_cast; linarith
  generalize p + q = N at hN
  rcases (show r = 0 ∨ r = 1 ∨ 2 ≤ r by omega) with hr | hr | hr <;>
  rcases (show N = 0 ∨ N = 1 ∨ 2 ≤ N by omega) with hN' | hN' | hN'
  all_goals
    first
    | have hr' : (r : ℝ) = 0 := by exact_mod_cast hr
    | have hr' : (r : ℝ) = 1 := by exact_mod_cast hr
    | have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  all_goals
    first
    | have hn' : (N : ℝ) = 0 := by exact_mod_cast hN'
    | have hn' : (N : ℝ) = 1 := by exact_mod_cast hN'
    | have hn' : (2 : ℝ) ≤ N := by exact_mod_cast hN'
  all_goals nlinarith [sq_nonneg (b - 1), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

end OMA.P_mo_422308

theorem OMA.solution : type_of% @OMA.S_mo_422308.main := by
  intro C hCu h1 h2 I _ _ F hF
  have hd1 := C.dim_ge_one true
  have hdu : C.dim false = 1 := by rw [← hCu]; exact C.dim_unit
  have hdm := C.dim_mul true true
  simp only [Fintype.sum_bool, h1, h2, Nat.cast_one, one_mul, hdu] at hdm
  have hFP : ∑ i, F.dim i ^ 2 = C.dim true ^ 2 + 1 := by
    have h := hF
    unfold FPDim at h
    rw [h, Fintype.sum_bool, hdu]; ring
  generalize C.dim true = d at hd1 hdm hFP
  have hdd : d ^ 2 = d + 1 := by nlinarith
  have hdgt : 1 < d := by nlinarith
  have hdlt : d < 2 := by nlinarith
  intro S hu hdual hmul
  by_contra hns
  push_neg at hns
  obtain ⟨x, hxS, hxu⟩ : ∃ x ∈ S, x ≠ F.unit := by
    by_contra h
    push_neg at h
    exact hns.1 (Finset.eq_singleton_iff_unique_mem.mpr ⟨hu, h⟩)
  obtain ⟨y, hyS⟩ : ∃ y, y ∉ S := by
    by_contra h
    push_neg at h
    exact hns.2 (Finset.eq_univ_iff_forall.mpr h)
  have hyu : y ≠ F.unit := fun h => hyS (h ▸ hu)
  have hyx : y ≠ x := fun h => hyS (h ▸ hxS)
  have hsub : ∀ s : Finset I, ∑ i ∈ s, F.dim i ^ 2 ≤ ∑ i, F.dim i ^ 2 := fun s =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun i _ _ => sq_nonneg _)
  have hnotin : F.unit ∉ ({x, y} : Finset I) := by
    simp [Ne.symm hxu, Ne.symm hyu]
  have hthree : ∑ i ∈ ({F.unit, x, y} : Finset I), F.dim i ^ 2
      = 1 + F.dim x ^ 2 + F.dim y ^ 2 := by
    rw [Finset.sum_insert hnotin, Finset.sum_pair (Ne.symm hyx), F.dim_unit]; ring
  have hx1 := F.dim_ge_one x
  have hy1 := F.dim_ge_one y
  have hall : ∀ z, z = F.unit ∨ z = x ∨ z = y := by
    intro z
    by_contra hz
    push_neg at hz
    have hs := hsub {z, F.unit, x, y}
    rw [Finset.sum_insert (by simp [hz.1, hz.2.1, hz.2.2]), hthree] at hs
    have := F.dim_ge_one z
    nlinarith
  have huniv : (Finset.univ : Finset I) = {F.unit, x, y} := by
    ext z
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
    exact hall z
  have hsum : ∀ f : I → ℝ, ∑ k, f k = f F.unit + f x + f y := by
    intro f
    rw [huniv, Finset.sum_insert hnotin, Finset.sum_pair (Ne.symm hyx)]; ring
  have hab : F.dim x ^ 2 + F.dim y ^ 2 = d + 1 := by
    have h := hFP
    rw [hsum, F.dim_unit] at h
    nlinarith
  have hxx := F.dim_mul x x
  rw [hsum, F.dim_unit] at hxx
  have hmxy : F.mul x x y = 0 := by
    by_contra h
    exact hyS (hmul x hxS x hxS y (Nat.pos_of_ne_zero h))
  rw [hmxy, Nat.cast_zero] at hxx
  have ha : F.dim x = 1 :=
    OMA.P_mo_422308.a_eq_one (F.dim x) (F.dim y) hx1 (by nlinarith) (F.mul x x F.unit) (F.mul x x x) (by linarith)
  have hyy := F.dim_mul y y
  rw [hsum, F.dim_unit, ha] at hyy
  exact OMA.P_mo_422308.b_false (F.dim y) d hy1 (by rw [ha] at hab; linarith) hdgt hdlt hdd
    (F.mul y y F.unit) (F.mul y y x) (F.mul y y y) (by linarith)
