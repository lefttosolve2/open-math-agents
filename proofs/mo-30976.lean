import OMAStatements.S_mo_30976

namespace SurgeMO30976
open Matrix OMA.S_mo_30976
variable {n : ℕ}
noncomputable def q (A : (Matrix (Fin n) (Fin n) ℝ)) (x : (Fin n → ℝ)) := x ⬝ᵥ (A *ᵥ x)
noncomputable def C (n : ℕ) : ℝ := (n : ℝ)^2 / ((n : ℝ)^2 - 1)
noncomputable def D (n : ℕ) : ℝ := 2 / ((n : ℝ) + 1)
noncomputable def lo (A : (Matrix (Fin n) (Fin n) ℝ)) := sInf (spectrum ℝ A)
noncomputable def hi (A : (Matrix (Fin n) (Fin n) ℝ)) := sSup (spectrum ℝ A)

lemma symmetric {A : (Matrix (Fin n) (Fin n) ℝ)} (h : A.IsHermitian) : A.IsSymm := by
  change Aᵀ = A
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact h

lemma qsym {A : (Matrix (Fin n) (Fin n) ℝ)} (h : A.IsHermitian) (x y : (Fin n → ℝ)) :
    x ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ x := by
  have ht : Aᵀ = A := symmetric h
  rw [dotProduct_mulVec, ← mulVec_transpose, ht, dotProduct_comm]

lemma cs {A : (Matrix (Fin n) (Fin n) ℝ)} (h : A.PosDef) (x a : (Fin n → ℝ)) :
    (x ⬝ᵥ (A *ᵥ a)) ^ 2 ≤ q A x * q A a := by
  by_cases ha : a = 0
  · simp [ha, q]
  let U := q A a
  let T := x ⬝ᵥ (A *ᵥ a)
  have huv : 0 < U := by simpa only [U, q, star_trivial] using h.dotProduct_mulVec_pos ha
  have hw : a ⬝ᵥ A *ᵥ x = T := qsym h.isHermitian a x
  have hnon := h.posSemidef.dotProduct_mulVec_nonneg (U • x - T • a)
  have hpoly : 0 ≤ U * (U * q A x - T^2) := by
    simp only [star_trivial, mulVec_sub, sub_dotProduct, dotProduct_sub, mulVec_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hw] at hnon
    have he : x ⬝ᵥ A *ᵥ a = T := rfl
    rw [he] at hnon
    change 0 ≤ U * (U * q A x - T * T) - T * (U * T - T * U) at hnon
    convert hnon using 1 <;> ring
  have hn := nonneg_of_mul_nonneg_right hpoly huv
  change T^2 ≤ q A x * U
  rw [mul_comm]
  exact sub_nonneg.mp hn

lemma step_quad {A : (Matrix (Fin n) (Fin n) ℝ)} (h : A.IsHermitian) (a x : (Fin n → ℝ)) :
    q (cutUpdate A a) x = C n * (q A x - D n / q A a * (x ⬝ᵥ A *ᵥ a)^2) := by
  have hw : a ⬝ᵥ A *ᵥ x = x ⬝ᵥ A *ᵥ a := qsym h a x
  simp only [q, cutUpdate, C, D, smul_mulVec, sub_mulVec, dotProduct_sub, dotProduct_smul,
    ← mulVec_mulVec, vecMulVec_mulVec, op_smul_eq_smul, mulVec_smul, hw, smul_eq_mul]
  ring

lemma step_symm {A : (Matrix (Fin n) (Fin n) ℝ)} (h : A.IsHermitian) (a : (Fin n → ℝ)) : (cutUpdate A a).IsHermitian := by
  have hv : (vecMulVec a a).IsHermitian := by rw [IsHermitian, conjTranspose_vecMulVec, star_trivial]
  have hs : (A * vecMulVec a a * A).IsHermitian := by
    simpa only [h.eq] using isHermitian_conjTranspose_mul_mul A hv
  unfold cutUpdate
  exact (h.sub (hs.smul (by simp [IsSelfAdjoint, star_trivial]))).smul
    (by simp [IsSelfAdjoint, star_trivial])

lemma params (hn : 2 ≤ n) : 0 < C n ∧ 0 < D n ∧ 0 < 1 - D n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold C D
  have ha : 0 < (n : ℝ)^2 - 1 := by nlinarith
  have hb : 0 < (n : ℝ) + 1 := by linarith
  refine ⟨div_pos (by positivity) ha, div_pos (by norm_num) hb, ?_⟩
  rw [sub_pos, div_lt_iff₀ hb, one_mul]
  linarith

lemma step_bounds (hn : 2 ≤ n) {A : (Matrix (Fin n) (Fin n) ℝ)} (h : A.PosDef) {a : (Fin n → ℝ)} (ha : a ≠ 0) (x : (Fin n → ℝ)) :
    C n * (1 - D n) * q A x ≤ q (cutUpdate A a) x ∧
      q (cutUpdate A a) x ≤ C n * q A x := by
  obtain ⟨hC,hD,hE⟩ := params hn
  have hap : 0 < q A a := by simpa only [q, star_trivial] using h.dotProduct_mulVec_pos ha
  have hdiv := (div_le_iff₀ hap).mpr (cs h x a)
  have hu := mul_le_mul_of_nonneg_left hdiv (le_of_lt hD)
  have hz : 0 ≤ D n / q A a * (x ⬝ᵥ A *ᵥ a)^2 := by positivity
  rw [step_quad h.isHermitian]
  constructor
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC.le
    linear_combination hu
  · exact mul_le_mul_of_nonneg_left (sub_le_self _ hz) hC.le

lemma step_pd (hn : 2 ≤ n) {A : (Matrix (Fin n) (Fin n) ℝ)} (h : A.PosDef) {a : (Fin n → ℝ)} (ha : a ≠ 0) :
    (cutUpdate A a).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (step_symm h.isHermitian a) (fun x hx => ?_)
  have hq : 0 < q A x := by simpa only [q, star_trivial] using h.dotProduct_mulVec_pos hx
  have hCp := (params hn).1
  have hp := mul_pos (mul_pos hCp (params hn).2.2) hq
  simpa only [q, star_trivial] using hp.trans_le (step_bounds hn h ha x).1

lemma spec_eigen {A : (Matrix (Fin n) (Fin n) ℝ)} {r : ℝ} : r ∈ spectrum ℝ A ↔ ∃ x : (Fin n → ℝ), x ≠ 0 ∧ A *ᵥ x = r • x := by
  rw [spectrum.mem_iff, ← mulVec_injective_iff_isUnit]
  have act (x : (Fin n → ℝ)) : (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) r - A) *ᵥ x = r • x - A *ᵥ x := by
    rw [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, one_mulVec]
  constructor
  · intro h
    rw [Function.Injective] at h
    push Not at h
    obtain ⟨x,y,hxy,hnxy⟩ := h
    refine ⟨x-y, sub_ne_zero.mpr hnxy, ?_⟩
    have hz : (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) r - A) *ᵥ (x-y) = 0 := by rw [mulVec_sub, hxy, sub_self]
    exact (sub_eq_zero.mp ((act _).symm.trans hz)).symm
  · rintro ⟨x,hx,he⟩ h
    apply hx
    apply h
    rw [act, he, sub_self, mulVec_zero]

lemma spec_finite {A : (Matrix (Fin n) (Fin n) ℝ)} (h : A.IsHermitian) : (spectrum ℝ A).Finite := by
  rw [h.spectrum_real_eq_range_eigenvalues]
  exact Set.finite_range _

lemma spec_nonempty [Nonempty (Fin n)] {A : (Matrix (Fin n) (Fin n) ℝ)} (h : A.IsHermitian) : (spectrum ℝ A).Nonempty := by
  rw [h.spectrum_real_eq_range_eigenvalues]
  exact Set.range_nonempty _

lemma lo_pos [Nonempty (Fin n)] {A : (Matrix (Fin n) (Fin n) ℝ)} (h : A.PosDef) : 0 < lo A := by
  have hs : lo A ∈ spectrum ℝ A := (spec_nonempty h.isHermitian).csInf_mem (spec_finite h.isHermitian)
  rw [h.isHermitian.spectrum_real_eq_range_eigenvalues] at hs
  obtain ⟨i,hi⟩ := hs
  rw [← hi]
  exact h.eigenvalues_pos i

lemma hi_pos [Nonempty (Fin n)] {A : (Matrix (Fin n) (Fin n) ℝ)} (h : A.PosDef) : 0 < hi A := by
  have hs : lo A ∈ spectrum ℝ A := (spec_nonempty h.isHermitian).csInf_mem (spec_finite h.isHermitian)
  exact (lo_pos h).trans_le (le_csSup (spec_finite h.isHermitian).bddAbove hs)

lemma shift_lower {A : (Matrix (Fin n) (Fin n) ℝ)} {r : ℝ} (h : A.IsHermitian)
    (hb : ∀ t ∈ spectrum ℝ A, r ≤ t) : (A - r • (1 : (Matrix (Fin n) (Fin n) ℝ))).PosSemidef := by
  have hh : (A - r • (1 : (Matrix (Fin n) (Fin n) ℝ))).IsHermitian := h.sub (isHermitian_one.smul (by simp [IsSelfAdjoint, star_trivial]))
  apply posSemidef_iff_isHermitian_and_spectrum_nonneg.mpr
  refine ⟨hh, fun t ht => ?_⟩
  obtain ⟨x,hx,he⟩ := spec_eigen.mp ht
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_iff_eq_add, ← add_smul] at he
  have hh := hb (t+r) (spec_eigen.mpr ⟨x,hx,he⟩)
  change 0 ≤ t
  linarith

lemma shift_upper {A : (Matrix (Fin n) (Fin n) ℝ)} {r : ℝ} (h : A.IsHermitian)
    (hb : ∀ t ∈ spectrum ℝ A, t ≤ r) : (r • (1 : (Matrix (Fin n) (Fin n) ℝ)) - A).PosSemidef := by
  have hh : (r • (1 : (Matrix (Fin n) (Fin n) ℝ)) - A).IsHermitian := (isHermitian_one.smul (by simp [IsSelfAdjoint, star_trivial])).sub h
  apply posSemidef_iff_isHermitian_and_spectrum_nonneg.mpr
  refine ⟨hh, fun t ht => ?_⟩
  obtain ⟨x,hx,he⟩ := spec_eigen.mp ht
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_iff_eq_add] at he
  have he' : A *ᵥ x = (r - t) • x := by rw [sub_smul, he, add_sub_cancel_left]
  have hh := hb (r-t) (spec_eigen.mpr ⟨x,hx,he'⟩)
  change 0 ≤ t
  linarith

lemma quad_lo_hi {A : (Matrix (Fin n) (Fin n) ℝ)} (h : A.IsHermitian) (x : (Fin n → ℝ)) :
    lo A * (x ⬝ᵥ x) ≤ q A x ∧ q A x ≤ hi A * (x ⬝ᵥ x) := by
  have hl := (shift_lower h (fun t ht => csInf_le (spec_finite h).bddBelow ht)).dotProduct_mulVec_nonneg x
  have hu := (shift_upper h (fun t ht => le_csSup (spec_finite h).bddAbove ht)).dotProduct_mulVec_nonneg x
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hl hu
  exact ⟨sub_nonneg.mp hl, sub_nonneg.mp hu⟩

lemma selfDot_pos {x : (Fin n → ℝ)} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  simpa only [star_trivial] using dotProduct_star_self_pos_iff.mpr hx

lemma spectrum_le_of_quad {A : (Matrix (Fin n) (Fin n) ℝ)} {l u : ℝ}
    (h : ∀ x : (Fin n → ℝ), l * (x ⬝ᵥ x) ≤ q A x ∧ q A x ≤ u * (x ⬝ᵥ x))
    {t : ℝ} (ht : t ∈ spectrum ℝ A) : l ≤ t ∧ t ≤ u := by
  obtain ⟨x,hx,he⟩ := spec_eigen.mp ht
  have hq := h x
  simp only [q, he, dotProduct_smul, smul_eq_mul] at hq
  exact ⟨le_of_mul_le_mul_right hq.1 (selfDot_pos hx), le_of_mul_le_mul_right hq.2 (selfDot_pos hx)⟩

lemma step_extrema [Nonempty (Fin n)] (hn : 2 ≤ n) {A : (Matrix (Fin n) (Fin n) ℝ)} (h : A.PosDef) {a : (Fin n → ℝ)} (ha : a ≠ 0) :
    C n * (1 - D n) * lo A ≤ lo (cutUpdate A a) ∧ hi (cutUpdate A a) ≤ C n * hi A := by
  have hh := step_symm h.isHermitian a
  obtain ⟨hC,_,hD⟩ := params hn
  have hb := fun x => step_bounds hn h ha x
  have hl (x : (Fin n → ℝ)) : C n * (1 - D n) * lo A * (x ⬝ᵥ x) ≤ q (cutUpdate A a) x := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (quad_lo_hi h.isHermitian x).1 (mul_nonneg hC.le hD.le)).trans (hb x).1
  have hu (x : (Fin n → ℝ)) : q (cutUpdate A a) x ≤ C n * hi A * (x ⬝ᵥ x) := by
    rw [mul_assoc]
    exact (hb x).2.trans (mul_le_mul_of_nonneg_left (quad_lo_hi h.isHermitian x).2 hC.le)
  exact ⟨le_csInf (spec_nonempty hh) (fun _ ht => (spectrum_le_of_quad (fun x => ⟨hl x, hu x⟩) ht).1),
    csSup_le (spec_nonempty hh) (fun _ ht => (spectrum_le_of_quad (fun x => ⟨hl x, hu x⟩) ht).2)⟩

lemma invE (hn : 2 ≤ n) : (1 - D n)⁻¹ = ((n : ℝ) + 1) / ((n : ℝ) - 1) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (n : ℝ) + 1 ≠ 0 := by linarith
  have hm : (n : ℝ) - 1 ≠ 0 := by linarith
  have h : 1 - D n = ((n : ℝ) - 1) / ((n : ℝ) + 1) := by unfold D; field_simp; ring
  rw [h, inv_div]

lemma step_cond [Nonempty (Fin n)] (hn : 2 ≤ n) {A : (Matrix (Fin n) (Fin n) ℝ)} (h : A.PosDef) {a : (Fin n → ℝ)} (ha : a ≠ 0) :
    condNum (cutUpdate A a) ≤ (((n : ℝ) + 1) / ((n : ℝ) - 1)) * condNum A := by
  obtain ⟨hl,hu⟩ := step_extrema hn h ha
  obtain ⟨hC,_,hE⟩ := params hn
  have hsmall := mul_pos (mul_pos hC hE) (lo_pos h)
  have hh := hi_pos h
  have hp := lo_pos (step_pd hn h ha)
  change hi (cutUpdate A a) / lo (cutUpdate A a) ≤ _ * (hi A / lo A)
  rw [← invE hn]
  calc
    _ ≤ (C n * hi A) / (C n * (1 - D n) * lo A) := div_le_div₀ (mul_nonneg hC.le hh.le) hu hsmall hl
    _ = _ := by field_simp [hC.ne', hE.ne', (lo_pos h).ne'] <;> ring

lemma upper (hn : 2 ≤ n) (A : (Matrix (Fin n) (Fin n) ℝ)) (h : A.PosDef) (a : ℕ → (Fin n → ℝ)) (ha : ∀ k, a k ≠ 0) (k : ℕ) :
    (shape A a k).PosDef ∧ condNum (shape A a k) ≤
      (((n : ℝ) + 1) / ((n : ℝ) - 1)) ^ k * condNum A := by
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  induction k with
  | zero => simp [shape, h]
  | succ k ih =>
    rw [shape]
    refine ⟨step_pd hn ih.1 (ha k), (step_cond hn ih.1 (ha k)).trans ?_⟩
    rw [pow_succ', mul_assoc]
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact mul_le_mul_of_nonneg_left ih.2 (div_nonneg (by linarith) (by linarith))

lemma step_act (A : (Matrix (Fin n) (Fin n) ℝ)) (a x : (Fin n → ℝ)) :
    cutUpdate A a *ᵥ x = C n • (A *ᵥ x -
      (D n / q A a * (a ⬝ᵥ A *ᵥ x)) • (A *ᵥ a)) := by
  simp only [cutUpdate, C, D, q, smul_mulVec, sub_mulVec, ← mulVec_mulVec, vecMulVec_mulVec,
    op_smul_eq_smul, mulVec_smul, smul_smul]

lemma step_along {A : (Matrix (Fin n) (Fin n) ℝ)} (hn : 2 ≤ n) {a : (Fin n → ℝ)} (ha : a ≠ 0) {v : ℝ} (hv : 0 < v)
    (he : A *ᵥ a = v • a) : cutUpdate A a *ᵥ a = (C n * (1 - D n) * v) • a := by
  have hq : 0 < q A a := by
    rw [q, he, dotProduct_smul, smul_eq_mul]
    exact mul_pos hv (selfDot_pos ha)
  rw [step_act]
  change C n • (A *ᵥ a - (D n / q A a * q A a) • (A *ᵥ a)) = _
  rw [div_mul_cancel₀ _ hq.ne', he, smul_smul, ← sub_smul, smul_smul]
  congr 1
  ring

lemma step_perp {A : (Matrix (Fin n) (Fin n) ℝ)} {a x : (Fin n → ℝ)} {u : ℝ}
    (hx : a ⬝ᵥ x = 0) (he : A *ᵥ x = u • x) : cutUpdate A a *ᵥ x = (C n * u) • x := by
  have hz : a ⬝ᵥ (A *ᵥ x) = 0 := by rw [he, dotProduct_smul, hx, smul_zero]
  rw [step_act, hz, mul_zero, zero_smul, sub_zero, he, smul_smul]

lemma sharp_eigs (hn : 2 ≤ n) {a : (Fin n → ℝ)} (ha : a ≠ 0) (k : ℕ) :
    let A : (Matrix (Fin n) (Fin n) ℝ) := shape 1 (fun _ => a) k
    A *ᵥ a = (C n * (1 - D n))^k • a ∧
      ∀ x : (Fin n → ℝ), a ⬝ᵥ x = 0 → A *ᵥ x = (C n)^k • x := by
  dsimp only
  induction k with
  | zero => simp [shape]
  | succ k ih =>
    simp only [shape, pow_succ']
    obtain ⟨hc,_,he⟩ := params hn
    exact ⟨step_along hn ha (pow_pos (mul_pos hc he) k) ih.1,
      fun x hx => step_perp hx (ih.2 x hx)⟩

lemma exists_perp (hn : 2 ≤ n) {a : (Fin n → ℝ)} (ha : a ≠ 0) : ∃ x : (Fin n → ℝ), x ≠ 0 ∧ a ⬝ᵥ x = 0 := by
  classical
  obtain ⟨i,hi⟩ : ∃ i : Fin n, a i ≠ 0 := by
    by_contra! h
    apply ha
    exact funext h
  letI : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩,
    fun h => by have h' : (0 : ℕ) = 1 := congrArg Fin.val h; omega⟩⟩
  obtain ⟨j,hji⟩ := exists_ne i
  let x : (Fin n → ℝ) := a i • Pi.single j (1 : ℝ) - a j • Pi.single i (1 : ℝ)
  have cv : x j = a i := by simp [x, Pi.single_eq_of_ne hji]
  refine ⟨x, fun hx => hi (by simpa [hx] using cv.symm), ?_⟩
  simp only [x, dotProduct_sub, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
  ring

lemma sharp (hn : 2 ≤ n) {a : (Fin n → ℝ)} (ha : a ≠ 0) (k : ℕ) :
    condNum (shape 1 (fun _ => a) k) = (((n : ℝ) + 1) / ((n : ℝ) - 1)) ^ k := by
  let A : (Matrix (Fin n) (Fin n) ℝ) := shape 1 (fun _ => a) k
  let u := (C n)^k
  let v := (C n * (1 - D n))^k
  obtain ⟨hc,hd,he⟩ := params hn
  have he1 : 1 - D n ≤ 1 := by linarith
  have hvu : v ≤ u := pow_le_pow_left₀ (mul_nonneg hc.le he.le) (mul_le_of_le_one_right hc.le he1) k
  have hA := (upper hn (1 : (Matrix (Fin n) (Fin n) ℝ)) Matrix.PosDef.one (fun _ => a) (fun _ => ha) k).1
  have haA : A *ᵥ a = v • a := (sharp_eigs hn ha k).1
  have hxA (x : (Fin n → ℝ)) (hx : a ⬝ᵥ x = 0) : A *ᵥ x = u • x := (sharp_eigs hn ha k).2 x hx
  have hall (r : ℝ) (hr : r ∈ spectrum ℝ A) : r = u ∨ r = v := by
    by_cases hrv : r = v
    · exact Or.inr hrv
    obtain ⟨x,hx,hxE⟩ := spec_eigen.mp hr
    have H := qsym hA.isHermitian a x
    change a ⬝ᵥ A *ᵥ x = x ⬝ᵥ A *ᵥ a at H
    rw [hxE, haA, dotProduct_smul, dotProduct_smul, dotProduct_comm x a] at H
    simp only [smul_eq_mul] at H
    have hzero : (r - v) * (a ⬝ᵥ x) = 0 := by rw [sub_mul, H, sub_self]
    have hp := (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hrv)
    have heq : r • x = u • x := hxE.symm.trans (hxA x hp)
    have hsub : (r - u) • x = 0 := by rw [sub_smul, heq, sub_self]
    exact Or.inl (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hx))
  have hv : v ∈ spectrum ℝ A := spec_eigen.mpr ⟨a,ha,haA⟩
  obtain ⟨x,hx,hp⟩ := exists_perp hn ha
  have hu : u ∈ spectrum ℝ A := spec_eigen.mpr ⟨x,hx,hxA x hp⟩
  have hmin : lo A = v := le_antisymm (csInf_le (spec_finite hA.isHermitian).bddBelow hv)
    (le_csInf ⟨v,hv⟩ (fun t ht => by rcases hall t ht with rfl|rfl; exacts [hvu, le_rfl]))
  have hmax : hi A = u := le_antisymm
    (csSup_le ⟨u,hu⟩ (fun t ht => by rcases hall t ht with rfl|rfl; exacts [le_rfl, hvu]))
    (le_csSup (spec_finite hA.isHermitian).bddAbove hu)
  change hi A / lo A = _
  rw [hmin, hmax, ← invE hn]
  dsimp only [u,v]
  rw [mul_pow, div_mul_eq_div_div, div_self (pow_ne_zero _ hc.ne'), ← inv_eq_one_div, inv_pow]

end SurgeMO30976

theorem OMA.solution : type_of% @OMA.S_mo_30976.main := by
  intro n hn
  exact ⟨fun S h a ha k => (SurgeMO30976.upper hn S h a ha k).2,
    fun a ha k => SurgeMO30976.sharp hn ha k⟩
