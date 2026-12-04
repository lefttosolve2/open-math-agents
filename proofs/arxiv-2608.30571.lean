import OMAStatements.S_arxiv_2608_30571
import Mathlib
open Matrix

private lemma transport {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (V : Matrix (Fin n) (Fin m) ℝ) : (Vᵀ * A * V).PosSemidef ↔ ∀ y ∈ Set.range V.mulVec, 0 ≤ y ⬝ᵥ (A *ᵥ y) := by
  rw [posSemidef_iff_dotProduct_mulVec]
  have h : (Vᵀ * A * V).IsHermitian := by
    change (Vᵀ * A * V)ᴴ = _
    simp [conjTranspose_mul, hA.eq, Matrix.mul_assoc] 
    tauto
  simp only [h, true_and, Set.forall_mem_range, star_trivial]
  simp only [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private lemma spectral {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hc : (Finset.univ.filter fun i => hA.eigenvalues i < 0).card = 1) : ∃ (e : Fin n → ℝ) (f : (Fin n → ℝ) →ₗ[ℝ] ℝ), e ⬝ᵥ (A *ᵥ e) < 0 ∧ ∀ x, f x = 0 → 0 ≤ x ⬝ᵥ (A *ᵥ x) := by
  classical
  obtain ⟨k,hk⟩ := Finset.card_eq_one.mp hc
  let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
  let D := diagonal hA.eigenvalues
  have heq : A = U * D * Uᵀ := by simpa [U,D,Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hA.spectral_theorem
  let e := (hA.eigenvectorBasis k).ofLp
  have he : e ≠ 0 := by simpa [e] using (hA.eigenvectorBasis.toBasis.ne_zero k)
  have hneg : hA.eigenvalues k < 0 := by
    have hh : k ∈ Finset.univ.filter (fun i => hA.eigenvalues i < 0) := by rw [hk]; simp
    simpa using hh
  refine ⟨e,(LinearMap.proj k).comp Uᵀ.mulVecLin, ?_, ?_⟩
  · rw [show A *ᵥ e = _ from hA.mulVec_eigenvectorBasis k, dotProduct_smul, smul_eq_mul]
    exact mul_neg_of_neg_of_pos hneg (by simpa using dotProduct_self_star_pos_iff.mpr he)
  · intro x hx
    change (Uᵀ *ᵥ x) k = 0 at hx
    rw [heq, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, ← mulVec_mulVec]
    apply Finset.sum_nonneg
    intro i hi
    rw [mulVec_diagonal]
    by_cases hik : i = k
    · simp [hik,hx]
    · have hh : ¬ hA.eigenvalues i < 0 := by
        intro hh
        have hm : i ∈ Finset.univ.filter (fun j => hA.eigenvalues j < 0) := by grind
        simpa [hk,hik] using hm
      
      nlinarith [mul_nonneg (le_of_not_gt hh) (sq_nonneg ((Uᵀ *ᵥ x) i))]

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_30571.main := by
  intro n A hA b V P hc hb hV h1 h2 h3 h4
  rw [transport hA, hV]
  obtain ⟨e,f,he,hf⟩ := spectral hA hc
  change (∀ y, b ⬝ᵥ y = 0 → 0 ≤ y ⬝ᵥ (A *ᵥ y)) ↔ _
  have ht : Aᵀ = A := by simpa using hA.eq
  have sym (x y : Fin n → ℝ) : x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, ht, dotProduct_comm]
  have orth (g : (Fin n → ℝ) →ₗ[ℝ] ℝ) (hg : ∀ x, g x = 0 → 0 ≤ x ⬝ᵥ (A *ᵥ x)) (u : Fin n → ℝ) (hu : u ⬝ᵥ (A *ᵥ u) < 0) (x : Fin n → ℝ) (hx : x ⬝ᵥ (A *ᵥ u) = 0) : 0 ≤ x ⬝ᵥ (A *ᵥ x) := by
    have hn : g u ≠ 0 := fun h => (not_le.mpr hu) (hg u h)
    let t := g x / g u
    have hz := hg (x - t • u) (by simp [t, div_mul_cancel₀ _ hn])
    simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct, smul_eq_mul, hx, ← sym x u] at hz
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hu.le]
  let p := P *ᵥ b
  have apap (w : Fin n → ℝ) : A *ᵥ (P *ᵥ (A *ᵥ w)) = A *ᵥ w := by simp only [mulVec_mulVec, ← Matrix.mul_assoc, h1]
  constructor
  · intro h
    let z := b - A *ᵥ p
    have hz : A *ᵥ z = 0 := by
      have hpa : A * (A * P) = A := by
        calc A * (A * P) = (A * P * A)ᵀ := by rw [transpose_mul, ht, h3]
             _ = A := by rw [h1,ht]
      simp [z,p,mulVec_sub,mulVec_mulVec,Matrix.mul_assoc,hpa]
    have bz : b ⬝ᵥ z = 0 := by
      by_contra hn
      let t := (b ⬝ᵥ e) / (b ⬝ᵥ z)
      have hh := h (e - t • z) (by simp [dotProduct_sub,dotProduct_smul,t,div_mul_cancel₀ _ hn])
      have hz' : z ⬝ᵥ (A *ᵥ e) = 0 := by rw [sym, hz, dotProduct_zero]
      simp [mulVec_sub,mulVec_smul,hz,sub_dotProduct,smul_dotProduct,hz'] at hh
      linarith
    have zz : z ⬝ᵥ z = 0 := by
      change (b - A *ᵥ p) ⬝ᵥ z = 0
      rw [sub_dotProduct,bz,dotProduct_comm (A *ᵥ p),sym,hz,dotProduct_zero,sub_zero]
    have hap : A *ᵥ p = b := (sub_eq_zero.mp (show z = 0 by simpa using (dotProduct_self_star_eq_zero.mp (by simpa using zz) : z = 0))).symm
    refine ⟨⟨p,hap⟩, ?_⟩
    by_contra! hp
    change 0 < b ⬝ᵥ p at hp
    let t := (b ⬝ᵥ e) / (b ⬝ᵥ p)
    have hh := h (e - t • p) (by simp [t,dotProduct_sub,dotProduct_smul,div_mul_cancel₀ _ hp.ne'])
    have hpe : p ⬝ᵥ (A *ᵥ e) = b ⬝ᵥ e := by rw [sym,hap,dotProduct_comm]
    have htp : t * (b ⬝ᵥ p) = b ⬝ᵥ e := div_mul_cancel₀ _ hp.ne'
    simp only [mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,dotProduct_smul,smul_dotProduct,smul_eq_mul,hap,hpe,dotProduct_comm e b,dotProduct_comm p b,htp] at hh
    nlinarith [mul_nonneg (sq_nonneg t) hp.le, congrArg (t * ·) htp]
  · rintro ⟨⟨w,hw⟩, hp⟩ y hy
    have hap : A *ᵥ p = b := by dsimp [p]; rw [← hw,apap]
    by_contra! hneg
    have hy' := orth f hf y hneg
    have hyp : p ⬝ᵥ (A *ᵥ y) = 0 := by rw [sym,hap,dotProduct_comm,hy]
    have hpp := hy' p hyp
    rw [hap,dotProduct_comm] at hpp
    have heq : b ⬝ᵥ p = 0 := le_antisymm hp hpp
    let t := (b ⬝ᵥ (A *ᵥ y)) / (y ⬝ᵥ (A *ᵥ y))
    let z := b - t • y
    have hz : z ⬝ᵥ (A *ᵥ y) = 0 := by simp [z,t,sub_dotProduct,smul_dotProduct,div_mul_cancel₀ _ hneg.ne]
    have hzb : z ⬝ᵥ b = b ⬝ᵥ b := by simp [z,sub_dotProduct,smul_dotProduct,dotProduct_comm y b,hy]
    have hbpos : 0 < b ⬝ᵥ b := by simpa using dotProduct_self_star_pos_iff.mpr hb
    let c := -(z ⬝ᵥ (A *ᵥ z) + 1) / (2 * (b ⬝ᵥ b))
    have hh := hy' (z + c • p) (by simp [add_dotProduct,smul_dotProduct,hyp,hz])
    have hpz : p ⬝ᵥ (A *ᵥ z) = b ⬝ᵥ b := by rw [sym,hap,hzb]
    simp only [mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,dotProduct_smul,smul_dotProduct,smul_eq_mul,hap,hzb,hpz,dotProduct_comm p b,heq] at hh
    have hcc : c * (2 * (b ⬝ᵥ b)) = -(z ⬝ᵥ (A *ᵥ z) + 1) := div_mul_cancel₀ _ (by positivity)
    linarith
