import OMAStatements.S_mo_122594

namespace OMA.X_mo_122594

open Matrix NormedSpace OMA.S_mo_122594
open scoped Matrix.Norms.Operator

private theorem exp_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : Aᵀ = -A) : exp A * (exp A)ᵀ = 1 := by
  rw [← Matrix.exp_transpose, hA, ← Matrix.exp_add_of_commute A (-A) (Commute.refl A).neg_right,
    add_neg_cancel, exp_zero]

private theorem exp_special {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : Aᵀ = -A) : exp A ∈ specialOrthogonalGroup ι ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  refine ⟨exp_orthogonal A hA, ?_⟩
  let B : Matrix ι ι ℝ := (1/2 : ℝ) • A
  have hB : Bᵀ = -B := by simp [B, transpose_smul, hA, smul_neg]
  have hsum : B+B = A := by
    simp only [B, ← add_smul]
    norm_num
  have hdet := congrArg Matrix.det (exp_orthogonal B hB)
  rw [det_mul, det_transpose, det_one] at hdet
  rw [← hsum, Matrix.exp_add_of_commute B B (Commute.refl B), det_mul, hdet]

private theorem plane_action {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e w : ι → ℝ) (he : e ⬝ᵥ e = 1) (hw : w ⬝ᵥ w = 1) (hew : e ⬝ᵥ w = 0) (θ : ℝ) :
    exp (θ • (vecMulVec w e - vecMulVec e w)) *ᵥ e = Real.cos θ • e + Real.sin θ • w := by
  let A : Matrix ι ι ℝ := θ • (vecMulVec w e - vecMulVec e w)
  let V : Matrix ι ι ℝ →L[ℝ] (ι → ℝ) :=
    ({ toFun := fun M => M *ᵥ e
       map_add' := fun M N => add_mulVec M N e
       map_smul' := fun r M => smul_mulVec r M e } : Matrix ι ι ℝ →ₗ[ℝ] (ι → ℝ)).toContinuousLinearMap
  let E : ℂ →L[ℝ] (ι → ℝ) := Complex.reCLM.smulRight e + Complex.imCLM.smulRight w
  let z : ℂ := (θ : ℂ)*Complex.I
  have hwe : w ⬝ᵥ e = 0 := (dotProduct_comm w e).trans hew
  have happ (x : ℂ) : A *ᵥ E x = E (z*x) := by
    change A *ᵥ (x.re • e + x.im • w) = (z*x).re • e + (z*x).im • w
    rw [show A = θ • (vecMulVec w e - vecMulVec e w) by rfl, smul_mulVec, sub_mulVec,
      vecMulVec_mulVec, vecMulVec_mulVec]
    simp only [dotProduct_add, dotProduct_smul, he, hw, hew, hwe, smul_eq_mul, mul_one, mul_zero,
      add_zero, zero_add]
    funext i
    simp [z, Complex.mul_re, Complex.mul_im, Pi.smul_apply, Pi.sub_apply, Pi.add_apply]
    ring
  have hp (j : ℕ) : V (A^j) = E (z^j) := by
    induction j with
    | zero =>
      change (A^0) *ᵥ e = (z^0).re • e + (z^0).im • w
      simp
    | succ j ih =>
      change (A^(j+1))*ᵥ e = E (z^(j+1))
      rw [pow_succ', ← mulVec_mulVec, show A^j *ᵥ e = E (z^j) from ih, happ, pow_succ']
  have hexp : V (exp A) = E (exp z) := by
    simp only [exp_eq_tsum ℝ]
    rw [V.map_tsum (expSeries_summable' (𝕂 := ℝ) A),
      E.map_tsum (expSeries_summable' (𝕂 := ℝ) z)]
    exact tsum_congr fun j => by rw [map_smul, map_smul, hp]
  change V (exp A) = _
  rw [hexp, ← Complex.exp_eq_exp_ℂ]
  change (Complex.exp ((θ:ℂ)*Complex.I)).re • e + (Complex.exp ((θ:ℂ)*Complex.I)).im • w = _
  rw [Complex.exp_mul_I]
  simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

private theorem residual_direction (n : ℕ) (v : Fin (n+2) → ℝ) (hv : v ⬝ᵥ v = 1) :
    let last := Fin.last (n+1)
    let e : Fin (n+2) → ℝ := Pi.single last 1
    ∃ w : Fin (n+2) → ℝ, w last = 0 ∧ w ⬝ᵥ w = 1 ∧
      ∃ θ : ℝ, Real.cos θ • e + Real.sin θ • w = v := by
  intro last e
  let a := v last
  let u := v - a • e
  have he : e last = 1 := by simp [e]
  have hu : u last = 0 := by simp [u, he, a, Pi.sub_apply, Pi.smul_apply]
  have hee : e ⬝ᵥ e = 1 := by simp [e]
  have hve : v ⬝ᵥ e = a := by simp [e, a]
  have hev : e ⬝ᵥ v = a := (dotProduct_comm e v).trans hve
  have huu : u ⬝ᵥ u = 1 - a^2 := by
    dsimp only [u]
    simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      hv, hve, hev, hee]
    ring
  have hn : 0 ≤ u ⬝ᵥ u := by
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
  have ha : -1 ≤ a ∧ a ≤ 1 := by
    constructor <;> nlinarith [show 0 ≤ 1-a^2 from huu ▸ hn]
  let r := Real.sqrt (1-a^2)
  have hr2 : r^2 = 1-a^2 := Real.sq_sqrt (huu ▸ hn)
  have hθ : Real.cos (Real.arccos a) = a := Real.cos_arccos ha.1 ha.2
  have hsin : Real.sin (Real.arccos a) = r := Real.sin_arccos a
  by_cases hr : r = 0
  · let w : Fin (n+2) → ℝ := Pi.single 0 1
    have hne : last ≠ 0 := by
      intro h
      have hval := congrArg Fin.val h
      simp [last] at hval
    refine ⟨w, ?_, ?_, Real.arccos a, ?_⟩
    · simp [w, Pi.single_eq_of_ne hne]
    · simp [w]
    · have huz : u = 0 := dotProduct_self_eq_zero.mp (by rw [huu, ← hr2, hr]; simp)
      rw [hθ, hsin, hr, zero_smul, add_zero]
      exact (sub_eq_zero.mp huz).symm
  · let w : Fin (n+2) → ℝ := r⁻¹ • u
    refine ⟨w, ?_, ?_, Real.arccos a, ?_⟩
    · simp [w, hu, Pi.smul_apply]
    · rw [show w = r⁻¹ • u by rfl, smul_dotProduct, dotProduct_smul, huu, ← hr2]
      simp only [smul_eq_mul]
      field_simp
    · rw [hθ, hsin, show w = r⁻¹ • u by rfl, smul_smul, mul_inv_cancel₀ hr, one_smul]
      dsimp [u]
      abel

private theorem rotation_exists (n : ℕ) (v : Fin (n+2) → ℝ) (hv : v ⬝ᵥ v = 1) :
    ∃ A ∈ hSet (n+1), exp A *ᵥ (Pi.single (Fin.last (n+1)) 1) = v := by
  let last := Fin.last (n+1)
  let e : Fin (n+2) → ℝ := Pi.single last 1
  obtain ⟨w, hwlast, hw, θ, hθ⟩ := residual_direction n v hv
  change w last = 0 at hwlast
  change Real.cos θ • e + Real.sin θ • w = v at hθ
  let A : Matrix (Fin (n+2)) (Fin (n+2)) ℝ := θ • (vecMulVec w e - vecMulVec e w)
  refine ⟨A, ⟨?_, ?_⟩, ?_⟩
  · simp only [A, transpose_smul, transpose_sub, transpose_vecMulVec, ← smul_neg, neg_sub]
  · intro i j hi hj
    simp [A, vecMulVec_apply, e, last, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hj]
  · have hee : e ⬝ᵥ e = 1 := by simp [e]
    have hew : e ⬝ᵥ w = 0 := by simp [e, single_dotProduct, hwlast]
    exact (plane_action e w hee hw hew θ).trans hθ

set_option maxHeartbeats 1000000 in
theorem result : type_of% @OMA.S_mo_122594.main := by
  intro n k
  have hH : H n ≤ specialOrthogonalGroup (Fin (n+1)) ℝ := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨A, hA, rfl⟩
    exact exp_special A hA.1
  refine ⟨?_, ?_⟩
  · intro hk
    cases n with
    | zero =>
      have hdet := (mem_specialOrthogonalGroup_iff.mp hk).2
      rw [det_fin_one] at hdet
      have hk1 : k = 1 := by ext i j; fin_cases i; fin_cases j; simpa using hdet
      subst k
      exact ⟨1, (H 0).one_mem, 1, ⟨(specialOrthogonalGroup (Fin 1) ℝ).one_mem,
        one_mulVec _⟩, (one_mul _).symm⟩
    | succ n =>
      let e : Fin (n+2) → ℝ := Pi.single (Fin.last (n+1)) 1
      let v := k *ᵥ e
      have ho := (mem_orthogonalGroup_iff' _ _).mp (mem_specialOrthogonalGroup_iff.mp hk).1
      have hv : v ⬝ᵥ v = 1 := by
        change (k *ᵥ e) ⬝ᵥ (k *ᵥ e) = 1
        rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, ho, one_mulVec]
        simp [e]
      obtain ⟨A, hA, hrot⟩ := rotation_exists n v hv
      let h := exp A
      have hhH : h ∈ H (n+1) := Submonoid.subset_closure ⟨A, hA, rfl⟩
      have hh := hH hhH
      have hhT : hᵀ ∈ specialOrthogonalGroup (Fin (n+2)) ℝ := by
        rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
        exact ⟨by simpa using (mem_orthogonalGroup_iff' _ _).mp (mem_specialOrthogonalGroup_iff.mp hh).1,
          by simpa only [det_transpose] using (mem_specialOrthogonalGroup_iff.mp hh).2⟩
      have h1 := (mem_orthogonalGroup_iff _ _).mp (mem_specialOrthogonalGroup_iff.mp hh).1
      have h2 := (mem_orthogonalGroup_iff' _ _).mp (mem_specialOrthogonalGroup_iff.mp hh).1
      refine ⟨h, hhH, hᵀ * k, ⟨(specialOrthogonalGroup (Fin (n+2)) ℝ).mul_mem hhT hk, ?_⟩, ?_⟩
      · change (hᵀ*k)*ᵥe = e
        change h*ᵥe = k*ᵥe at hrot
        rw [← mulVec_mulVec, ← hrot, mulVec_mulVec, h2, one_mulVec]
      · rw [← mul_assoc, h1, one_mul]
  · rintro ⟨h, hh, m, hm, rfl⟩
    exact (specialOrthogonalGroup (Fin (n+1)) ℝ).mul_mem (hH hh) hm.1

end OMA.X_mo_122594

theorem OMA.solution : type_of% @OMA.S_mo_122594.main := OMA.X_mo_122594.result
