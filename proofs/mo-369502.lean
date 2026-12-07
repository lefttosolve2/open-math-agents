import OMAStatements.S_mo_369502

/-!
# Proof of OMA.S_mo_369502.main

We classify all 4-dimensional complex Lie subalgebras of `o(4, ℂ)` and `o(3, ℂ) ⋉ ℂ³`.
-/

namespace OMA.Proof_mo_369502

open Matrix OMA.S_mo_369502

section Instances

private lemma omat_ext {n : ℕ} {A B : o n} (h : A.val = B.val) : A = B := by
  cases A; cases B; simp only at h; subst h; rfl

private lemma eucLie_ext {x y : EucLie} (h1 : x.toO = y.toO) (h2 : x.vec = y.vec) : x = y := by
  cases x; cases y; subst h1; subst h2; rfl

/-- Linear embedding `o(n, ℂ) →ₗ[ℂ] Mₙ(ℂ)`. -/
def oValHom (n : ℕ) : o n →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun := OMat.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instFinite_o (n : ℕ) : Module.Finite ℂ (o n) :=
  Module.Finite.of_injective (oValHom n) (fun _ _ h => omat_ext h)

/-- Linear embedding `EucLie →ₗ[ℂ] o(3, ℂ) × ℂ³`. -/
def eucValHom : EucLie →ₗ[ℂ] (o 3 × (Fin 3 → ℂ)) where
  toFun x := (x.toO, x.vec)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instFinite_EucLie : Module.Finite ℂ EucLie :=
  Module.Finite.of_injective eucValHom (fun x y h => by
    apply eucLie_ext
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h)

end Instances

section Cross3AndSO3

/-- Cross product on `ℂ³`. -/
def cross (u v : Fin 3 → ℂ) : Fin 3 → ℂ := fun i =>
  match i with
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => u 2 * v 0 - u 0 * v 2
  | 2 => u 0 * v 1 - u 1 * v 0

/-- Standard complex bilinear dot product on `ℂ³`. -/
def dot3 (u v : Fin 3 → ℂ) : ℂ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

private def b1 : Fin 3 → ℂ := fun i => match i with | 0 => 1 | 1 => 0 | 2 => 0
private def b2 : Fin 3 → ℂ := fun i => match i with | 0 => 0 | 1 => 1 | 2 => 0
private def b3 : Fin 3 → ℂ := fun i => match i with | 0 => 0 | 1 => 0 | 2 => 1
private def hVec : Fin 3 → ℂ := fun i => match i with | 0 => -Complex.I | 1 => 0 | 2 => 0
private def nVec : Fin 3 → ℂ := fun i => match i with | 0 => 0 | 1 => 1 | 2 => Complex.I
private noncomputable def epVec : Fin 3 → ℂ :=
  fun i => match i with | 0 => 0 | 1 => (1 / 2 : ℂ) | 2 => -(Complex.I / 2)

lemma b1_vec_eq : b1 = ![1, 0, 0] := by ext i; fin_cases i <;> rfl
lemma b2_vec_eq : b2 = ![0, 1, 0] := by ext i; fin_cases i <;> rfl
lemma b3_vec_eq : b3 = ![0, 0, 1] := by ext i; fin_cases i <;> rfl
lemma hVec_eq : hVec = ![-Complex.I, 0, 0] := by ext i; fin_cases i <;> rfl
lemma nVec_eq : nVec = ![0, 1, Complex.I] := by ext i; fin_cases i <;> rfl

lemma dot3_comm (u v : Fin 3 → ℂ) : dot3 u v = dot3 v u := by
  simp only [dot3]; ring

lemma dot3_add_left (u v w : Fin 3 → ℂ) : dot3 (u + v) w = dot3 u w + dot3 v w := by
  simp only [dot3, Pi.add_apply]; ring

lemma dot3_add_right (u v w : Fin 3 → ℂ) : dot3 u (v + w) = dot3 u v + dot3 u w := by
  simp only [dot3, Pi.add_apply]; ring

lemma dot3_sub_right (u v w : Fin 3 → ℂ) : dot3 u (v - w) = dot3 u v - dot3 u w := by
  simp only [dot3, Pi.sub_apply]; ring

lemma dot3_smul_left (c : ℂ) (u v : Fin 3 → ℂ) : dot3 (c • u) v = c * dot3 u v := by
  simp only [dot3, Pi.smul_apply, smul_eq_mul]; ring

lemma dot3_smul_right (c : ℂ) (u v : Fin 3 → ℂ) : dot3 u (c • v) = c * dot3 u v := by
  simp only [dot3, Pi.smul_apply, smul_eq_mul]; ring

lemma cross_self (u : Fin 3 → ℂ) : cross u u = 0 := by
  ext i; fin_cases i <;> simp [cross] <;> ring

lemma cross_anticomm (u v : Fin 3 → ℂ) : cross u v = -cross v u := by
  ext i; fin_cases i <;> simp [cross] <;> ring

lemma cross_add_left (u v w : Fin 3 → ℂ) : cross (u + v) w = cross u w + cross v w := by
  ext i; fin_cases i <;> simp [cross] <;> ring

lemma cross_add_right (u v w : Fin 3 → ℂ) : cross u (v + w) = cross u v + cross u w := by
  ext i; fin_cases i <;> simp [cross] <;> ring

lemma cross_sub_right (u v w : Fin 3 → ℂ) : cross u (v - w) = cross u v - cross u w := by
  ext i; fin_cases i <;> simp [cross] <;> ring

lemma cross_neg_right (u v : Fin 3 → ℂ) : cross u (-v) = -cross u v := by
  ext i; fin_cases i <;> simp [cross] <;> ring

lemma cross_smul_left (c : ℂ) (u v : Fin 3 → ℂ) : cross (c • u) v = c • cross u v := by
  ext i; fin_cases i <;> simp [cross] <;> ring

lemma cross_smul_right (c : ℂ) (u v : Fin 3 → ℂ) : cross u (c • v) = c • cross u v := by
  ext i; fin_cases i <;> simp [cross] <;> ring

lemma dot3_cross_self_left (u v : Fin 3 → ℂ) : dot3 u (cross u v) = 0 := by
  simp only [dot3, cross]; ring

lemma dot3_cross_self_right (u v : Fin 3 → ℂ) : dot3 (cross u v) v = 0 := by
  simp only [dot3, cross]; ring

lemma cross_cross (u v w : Fin 3 → ℂ) :
    cross u (cross v w) = dot3 u w • v - dot3 u v • w := by
  ext i; fin_cases i <;> simp [cross, dot3] <;> ring

lemma dot3_cross_swap (u v w : Fin 3 → ℂ) : dot3 u (cross v w) = dot3 (cross u v) w := by
  simp only [dot3, cross]; ring

lemma dot3_cross_cross (u v : Fin 3 → ℂ) :
    dot3 (cross u v) (cross u v) = dot3 u u * dot3 v v - dot3 u v * dot3 u v := by
  simp only [dot3, cross]; ring

lemma hatMat_add (u v : Fin 3 → ℂ) : hatMat (u + v) = hatMat u + hatMat v := by
  apply omat_ext; ext i j
  change (hatMat (u + v)).val i j = (hatMat u).val i j + (hatMat v).val i j
  fin_cases i <;> fin_cases j <;> (simp [hatMat]; first | done | abel)

lemma hatMat_smul (c : ℂ) (u : Fin 3 → ℂ) : hatMat (c • u) = c • hatMat u := by
  apply omat_ext; ext i j
  change (hatMat (c • u)).val i j = c * (hatMat u).val i j
  fin_cases i <;> fin_cases j <;> simp [hatMat]

lemma hatMat_zero : hatMat 0 = 0 := by
  apply omat_ext; ext i j
  change (hatMat 0).val i j = (0 : ℂ)
  fin_cases i <;> fin_cases j <;> simp [hatMat]

lemma hatMat_neg (u : Fin 3 → ℂ) : hatMat (-u) = -hatMat u := by
  apply omat_ext; ext i j
  change (hatMat (-u)).val i j = -(hatMat u).val i j
  fin_cases i <;> fin_cases j <;> simp [hatMat]

lemma hatMat_lie (u v : Fin 3 → ℂ) : ⁅hatMat u, hatMat v⁆ = hatMat (cross u v) := by
  apply omat_ext; ext i j
  change ((hatMat u).val * (hatMat v).val - (hatMat v).val * (hatMat u).val) i j =
    (hatMat (cross u v)).val i j
  fin_cases i <;> fin_cases j <;>
    simp [hatMat, cross, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma hatMat_mulVec (u v : Fin 3 → ℂ) : (hatMat u).val *ᵥ v = cross u v := by
  ext i
  fin_cases i <;>
    simp [hatMat, cross, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- Inverse of `hatMat : (Fin 3 → ℂ) → o 3`. -/
def unhat (A : o 3) : Fin 3 → ℂ := fun i =>
  match i with
  | 0 => A.val 2 1
  | 1 => A.val 0 2
  | 2 => A.val 1 0

lemma hatMat_unhat (A : o 3) : hatMat (unhat A) = A := by
  have hskew : ∀ i j : Fin 3, A.val i j = -A.val j i := fun i j => by
    have h := congrFun (congrFun A.skew j) i
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using h
  have hdiag : ∀ i : Fin 3, A.val i i = 0 := fun i => by
    have h2 : (2 : ℂ) * A.val i i = 0 := by linear_combination hskew i i
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  apply omat_ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hatMat, unhat, hdiag 0, hdiag 1, hdiag 2, hskew 0 1, hskew 2 0, hskew 1 2]

lemma unhat_hatMat (u : Fin 3 → ℂ) : unhat (hatMat u) = u := by
  ext i; fin_cases i <;> simp [unhat, hatMat]

/-- Linear equivalence `o 3 ≃ₗ[ℂ] (Fin 3 → ℂ)`. -/
def unhatEquiv : o 3 ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun := unhat
  invFun := hatMat
  left_inv := hatMat_unhat
  right_inv := unhat_hatMat
  map_add' A B := by ext i; fin_cases i <;> simp [unhat] <;> rfl
  map_smul' c A := by ext i; fin_cases i <;> simp [unhat] <;> rfl

lemma finrank_o3 : Module.finrank ℂ (o 3) = 3 := by
  rw [LinearEquiv.finrank_eq unhatEquiv, Module.finrank_fin_fun]

lemma cross_eq_zero_imp {u v : Fin 3 → ℂ} (hu : u ≠ 0) (h : cross u v = 0) :
    ∃ c : ℂ, v = c • u := by
  have hu0 : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0 := by
    by_contra hnot; push Not at hnot; apply hu; ext i; fin_cases i <;> simp [hnot]
  have hc0 := congrFun h 0
  have hc1 := congrFun h 1
  have hc2 := congrFun h 2
  simp only [cross, Pi.zero_apply] at hc0 hc1 hc2
  rcases hu0 with h0 | h1 | h2
  · refine ⟨v 0 / u 0, ?_⟩
    ext i; fin_cases i
    · simp; field_simp [h0]
    · simp; field_simp [h0]; linear_combination hc2
    · simp; field_simp [h0]; linear_combination -hc1
  · refine ⟨v 1 / u 1, ?_⟩
    ext i; fin_cases i
    · simp; field_simp [h1]; linear_combination -hc2
    · simp; field_simp [h1]
    · simp; field_simp [h1]; linear_combination hc0
  · refine ⟨v 2 / u 2, ?_⟩
    ext i; fin_cases i
    · simp; field_simp [h2]; linear_combination hc1
    · simp; field_simp [h2]; linear_combination -hc0
    · simp; field_simp [h2]

lemma cross_mulVec_adjugate (P : Matrix (Fin 3) (Fin 3) ℂ) (x y : Fin 3 → ℂ) :
    cross (P *ᵥ x) (P *ᵥ y) = P.adjugateᵀ *ᵥ cross x y := by
  ext i
  fin_cases i <;>
    simp [cross, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.adjugate_fin_three] <;>
    ring

lemma det_sq_eq_one_of_orth {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (hP : Pᵀ * P = 1) :
    P.det * P.det = 1 := by
  have h := congrArg Matrix.det hP
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  exact h

lemma conjO_hatMat (P : Matrix (Fin 3) (Fin 3) ℂ) (hP : Pᵀ * P = 1) (u : Fin 3 → ℂ) :
    conjO P hP (hatMat u) = hatMat (P.det • (P *ᵥ u)) := by
  have hP' : P * Pᵀ = 1 := mul_eq_one_comm.mp hP
  have hadj : P.adjugate = P.det • Pᵀ := by
    calc
      P.adjugate = (Pᵀ * P) * P.adjugate := by rw [hP, one_mul]
      _ = Pᵀ * (P * P.adjugate) := by rw [Matrix.mul_assoc]
      _ = Pᵀ * (P.det • (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by rw [Matrix.mul_adjugate]
      _ = P.det • Pᵀ := by simp
  have hadjT : P.adjugateᵀ = P.det • P := by
    rw [hadj, Matrix.transpose_smul, Matrix.transpose_transpose]
  have hdet2 : P.det * P.det = 1 := det_sq_eq_one_of_orth P hP
  have hmv : ∀ w : Fin 3 → ℂ,
      (conjO P hP (hatMat u)).val *ᵥ w = (hatMat (P.det • (P *ᵥ u))).val *ᵥ w := by
    intro w
    let z := Pᵀ *ᵥ w
    have hw : P *ᵥ z = w := by
      dsimp [z]; rw [Matrix.mulVec_mulVec, hP', Matrix.one_mulVec]
    calc
      (conjO P hP (hatMat u)).val *ᵥ w
          = (P * (hatMat u).val * Pᵀ) *ᵥ w := rfl
      _ = P *ᵥ ((hatMat u).val *ᵥ z) := by
            simp only [z, Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = P *ᵥ cross u z := by rw [hatMat_mulVec]
      _ = (P.det * P.det) • (P *ᵥ cross u z) := by rw [hdet2, one_smul]
      _ = P.det • ((P.det • P) *ᵥ cross u z) := by
            rw [Matrix.smul_mulVec, smul_smul]
      _ = P.det • (P.adjugateᵀ *ᵥ cross u z) := by rw [hadjT]
      _ = P.det • cross (P *ᵥ u) (P *ᵥ z) := by rw [cross_mulVec_adjugate]
      _ = cross (P.det • (P *ᵥ u)) w := by rw [hw, cross_smul_left]
      _ = (hatMat (P.det • (P *ᵥ u))).val *ᵥ w := (hatMat_mulVec _ _).symm
  apply omat_ext; ext i j
  have h := congrFun (hmv (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using h

lemma exists_complex_sqrt (z : ℂ) : ∃ w : ℂ, w * w = z := by
  have hdeg : (Polynomial.X ^ 2 - Polynomial.C z).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (by norm_num : 0 < 2) z]
    simp
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C z) hdeg
  refine ⟨w, ?_⟩
  simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hw
  linear_combination hw

lemma exists_so3_of_dot_eq_one {u : Fin 3 → ℂ} (hu : dot3 u u = 1) :
    ∃ (P : Matrix (Fin 3) (Fin 3) ℂ), Pᵀ * P = 1 ∧ P.det = 1 ∧ P *ᵥ b1 = u := by
  let v₁ : Fin 3 → ℂ := fun i => match i with | 0 => 0 | 1 => -u 2 | 2 => u 1
  let v₂ : Fin 3 → ℂ := fun i => match i with | 0 => u 2 | 1 => 0 | 2 => -u 0
  let v₃ : Fin 3 → ℂ := fun i => match i with | 0 => -u 1 | 1 => u 0 | 2 => 0
  have hsum : dot3 v₁ v₁ + dot3 v₂ v₂ + dot3 v₃ v₃ = 2 := by
    have hsum' : dot3 v₁ v₁ + dot3 v₂ v₂ + dot3 v₃ v₃ = 2 * dot3 u u := by
      simp only [dot3, v₁, v₂, v₃]; ring
    rw [hsum', hu, mul_one]
  have hv_ne : dot3 v₁ v₁ ≠ 0 ∨ dot3 v₂ v₂ ≠ 0 ∨ dot3 v₃ v₃ ≠ 0 := by
    by_contra hnot; push Not at hnot
    rw [hnot.1, hnot.2.1, hnot.2.2] at hsum; norm_num at hsum
  have horth1 : dot3 u v₁ = 0 := by simp only [dot3, v₁]; ring
  have horth2 : dot3 u v₂ = 0 := by simp only [dot3, v₂]; ring
  have horth3 : dot3 u v₃ = 0 := by simp only [dot3, v₃]; ring
  have hbuild : ∀ v : Fin 3 → ℂ, dot3 u v = 0 → dot3 v v ≠ 0 →
      ∃ (P : Matrix (Fin 3) (Fin 3) ℂ), Pᵀ * P = 1 ∧ P.det = 1 ∧ P *ᵥ b1 = u := by
    intro v huv hvv
    obtain ⟨c, hc2⟩ := exists_complex_sqrt (dot3 v v)
    have hc0 : c ≠ 0 := fun h => hvv (by rw [← hc2, h, mul_zero])
    let w₂ : Fin 3 → ℂ := c⁻¹ • v
    have hw₂2 : dot3 w₂ w₂ = 1 := by
      rw [dot3_smul_left, dot3_smul_right]
      field_simp [hc0]; rw [← hc2]; ring
    have huw₂ : dot3 u w₂ = 0 := by rw [dot3_smul_right, huv, mul_zero]
    let w₃ : Fin 3 → ℂ := cross u w₂
    have hw₃2 : dot3 w₃ w₃ = 1 := by
      dsimp [w₃]; rw [dot3_cross_cross, hu, hw₂2, huw₂]; norm_num
    have huw₃ : dot3 u w₃ = 0 := dot3_cross_self_left u w₂
    have hw₂w₃ : dot3 w₂ w₃ = 0 := by
      dsimp [w₃]; rw [dot3_comm]; exact dot3_cross_self_right u w₂
    let cols : Fin 3 → (Fin 3 → ℂ) := fun j => match j with | 0 => u | 1 => w₂ | 2 => w₃
    let P : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => cols j i
    refine ⟨P, ?_, ?_, ?_⟩
    · ext j k
      have hmul : (Pᵀ * P) j k = dot3 (cols j) (cols k) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, P, Matrix.of_apply, Fin.sum_univ_three,
          dot3]
      rw [hmul]
      fin_cases j <;> fin_cases k <;> simp [cols, hu, hw₂2, hw₃2, huw₂, huw₃, hw₂w₃, dot3_comm]
    · have hdet : P.det = dot3 u (cross w₂ w₃) := by
        simp only [Matrix.det_fin_three, P, Matrix.of_apply, cols, dot3, cross]
        ring
      rw [hdet, dot3_cross_swap]
      exact hw₃2
    · ext i
      fin_cases i <;>
        simp [P, cols, b1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rcases hv_ne with h | h | h
  · exact hbuild v₁ horth1 h
  · exact hbuild v₂ horth2 h
  · exact hbuild v₃ horth3 h

lemma exists_so3_of_borel_pair {h e : Fin 3 → ℂ} (hh : dot3 h h = -1) (he : dot3 e e = 0)
    (hhe : dot3 h e = 0) (hcross : cross h e = e) (hne : e ≠ 0) :
    ∃ (P : Matrix (Fin 3) (Fin 3) ℂ), Pᵀ * P = 1 ∧ P.det = 1 ∧
      P *ᵥ (-hVec) = h ∧ P *ᵥ nVec = e := by
  have hex : ∃ i : Fin 3, e i ≠ 0 := by
    by_contra hnot; push Not at hnot; exact hne (funext hnot)
  obtain ⟨i₀, hi₀⟩ := hex
  let w : Fin 3 → ℂ := (e i₀)⁻¹ • Pi.single i₀ 1
  have hew : dot3 e w = 1 := by
    rw [dot3_smul_right]
    have hdot : dot3 e (Pi.single i₀ 1) = e i₀ := by fin_cases i₀ <;> simp [dot3]
    rw [hdot, inv_mul_cancel₀ hi₀]
  let w₀ : Fin 3 → ℂ := w + dot3 w h • h
  let α : ℂ := dot3 w₀ w₀
  let ep : Fin 3 → ℂ := w₀ - (1 / 2 * α) • e
  have hw₀h : dot3 w₀ h = 0 := by
    dsimp [w₀]
    simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hh ⊢
    linear_combination (w 0 * h 0 + w 1 * h 1 + w 2 * h 2) * hh
  have hw₀e : dot3 w₀ e = 1 := by
    dsimp [w₀]
    simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hew hhe ⊢
    linear_combination hew + (w 0 * h 0 + w 1 * h 1 + w 2 * h 2) * hhe
  have heph : dot3 ep h = 0 := by
    dsimp [ep]
    simp only [dot3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hw₀h hhe ⊢
    linear_combination hw₀h - (1 / 2 * α) * hhe
  have hepe : dot3 ep e = 1 := by
    dsimp [ep]
    simp only [dot3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hw₀e he ⊢
    linear_combination hw₀e - (1 / 2 * α) * he
  have hepep : dot3 ep ep = 0 := by
    dsimp [ep, α]
    simp only [dot3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hw₀e he ⊢
    linear_combination -(w₀ 0 * w₀ 0 + w₀ 1 * w₀ 1 + w₀ 2 * w₀ 2) * hw₀e +
      (1 / 2 * (w₀ 0 * w₀ 0 + w₀ 1 * w₀ 1 + w₀ 2 * w₀ 2)) ^ 2 * he
  let p₁ : Fin 3 → ℂ := (-Complex.I) • h
  let p₂ : Fin 3 → ℂ := (1 / 2 : ℂ) • e + ep
  let p₃ : Fin 3 → ℂ := (-Complex.I / 2) • e + Complex.I • ep
  have hp₁₁ : dot3 p₁ p₁ = 1 := by
    dsimp [p₁]
    simp only [dot3, Pi.smul_apply, smul_eq_mul] at hh ⊢
    linear_combination (Complex.I ^ 2) * hh - Complex.I_sq
  have hp₂₂ : dot3 p₂ p₂ = 1 := by
    dsimp [p₂]
    simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at he hepe hepep ⊢
    linear_combination (1 / 4 : ℂ) * he + hepe + hepep
  have hp₃₃ : dot3 p₃ p₃ = 1 := by
    have hsub : dot3 p₃ p₃ = (Complex.I ^ 2 / 4) * dot3 e e - Complex.I ^ 2 * dot3 ep e +
        Complex.I ^ 2 * dot3 ep ep := by
      dsimp [p₃]
      simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsub, he, hepe, hepep, Complex.I_sq]
    norm_num
  have hp₁₂ : dot3 p₁ p₂ = 0 := by
    dsimp [p₁, p₂]
    simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hhe heph ⊢
    linear_combination (-Complex.I / 2) * hhe + (-Complex.I) * heph
  have hp₁₃ : dot3 p₁ p₃ = 0 := by
    dsimp [p₁, p₃]
    simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hhe heph ⊢
    linear_combination (-Complex.I * (-Complex.I / 2)) * hhe + (-Complex.I * Complex.I) * heph
  have hp₂₃ : dot3 p₂ p₃ = 0 := by
    dsimp [p₂, p₃]
    simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at he hepe hepep ⊢
    linear_combination (1 / 2 * (-Complex.I / 2)) * he + Complex.I * hepep
  let cols : Fin 3 → (Fin 3 → ℂ) := fun j => match j with | 0 => p₁ | 1 => p₂ | 2 => p₃
  let P : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => cols j i
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · ext j k
    have hmul : (Pᵀ * P) j k = dot3 (cols j) (cols k) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, P, Matrix.of_apply, Fin.sum_univ_three,
        dot3]
    rw [hmul]
    fin_cases j <;> fin_cases k <;>
      simp [cols, hp₁₁, hp₂₂, hp₃₃, hp₁₂, hp₁₃, hp₂₃, dot3_comm]
  · have hdet : P.det = dot3 p₁ (cross p₂ p₃) := by
      simp only [Matrix.det_fin_three, P, Matrix.of_apply, cols, dot3, cross]
      ring
    have hcr23 : cross p₂ p₃ = Complex.I • cross e ep := by
      ext k
      simp only [cross, p₂, p₃, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fin_cases k <;> ring
    rw [hdet, hcr23, dot3_smul_right, dot3_smul_left, dot3_cross_swap, hcross,
      dot3_comm e ep, hepe]
    linear_combination -Complex.I_sq
  · have hmv : P *ᵥ (-hVec) = Complex.I • p₁ := by
      ext j; fin_cases j <;>
        simp [P, cols, hVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
    rw [hmv]
    ext i
    simp only [p₁, Pi.smul_apply, smul_eq_mul]
    linear_combination -Complex.I_sq * h i
  · have hmv : P *ᵥ nVec = p₂ + Complex.I • p₃ := by
      ext j; fin_cases j <;>
        simp [P, cols, nVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
    rw [hmv]
    ext i
    simp only [p₂, p₃, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination Complex.I_sq * ep i - (1 / 2 : ℂ) * Complex.I_sq * e i

lemma exists_so3_of_isotropic {e : Fin 3 → ℂ} (he : dot3 e e = 0) (hne : e ≠ 0) :
    ∃ (P : Matrix (Fin 3) (Fin 3) ℂ), Pᵀ * P = 1 ∧ P.det = 1 ∧ P *ᵥ nVec = e := by
  have hex : ∃ i : Fin 3, e i ≠ 0 := by
    by_contra hnot; push Not at hnot; exact hne (funext hnot)
  obtain ⟨i₀, hi₀⟩ := hex
  let w : Fin 3 → ℂ := (e i₀)⁻¹ • Pi.single i₀ 1
  have hew : dot3 e w = 1 := by
    rw [dot3_smul_right]
    have hdot : dot3 e (Pi.single i₀ 1) = e i₀ := by fin_cases i₀ <;> simp [dot3]
    rw [hdot, inv_mul_cancel₀ hi₀]
  let h := cross w e
  have hh : dot3 h h = -1 := by
    dsimp [h]; rw [dot3_cross_cross, he, mul_zero, zero_sub, dot3_comm w e, hew, mul_one]
  have hhe : dot3 h e = 0 := dot3_cross_self_right w e
  have hcr : cross h e = e := by
    dsimp [h]; rw [cross_anticomm _ e, cross_cross, he, zero_smul, zero_sub, neg_neg,
      hew, one_smul]
  obtain ⟨P, hP, hdet, _, hPn⟩ := exists_so3_of_borel_pair hh he hhe hcr hne
  exact ⟨P, hP, hdet, hPn⟩

lemma o3_simple (I : LieIdeal ℂ (o 3)) : I = ⊥ ∨ I = ⊤ := by
  by_cases hbot : I = ⊥
  · left; exact hbot
  · right
    rw [eq_top_iff]
    intro A _
    have hex : ∃ x : o 3, x ∈ I ∧ x ≠ 0 := by
      by_contra hnot; push Not at hnot; apply hbot; ext x
      simp only [LieSubmodule.mem_bot]
      exact ⟨fun hx => hnot x hx, fun hx => hx ▸ I.zero_mem⟩
    obtain ⟨x, hxI, hx0⟩ := hex
    let u := unhat x
    have hu0 : u ≠ 0 := fun hz => hx0 (by dsimp [u] at hz; rw [← hatMat_unhat x, hz, hatMat_zero])
    have hu_comp : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0 := by
      by_contra hnot; push Not at hnot; apply hu0; ext i; fin_cases i <;> simp [hnot]
    have hcr_mem : ∀ w : Fin 3 → ℂ, hatMat (cross w u) ∈ I := by
      intro w
      rw [← hatMat_lie, hatMat_unhat x]
      exact I.lie_mem hxI
    have hbasis_mem : hatMat b1 ∈ I ∧ hatMat b2 ∈ I ∧ hatMat b3 ∈ I := by
      rcases hu_comp with h0 | h1 | h2
      · have hm2 : hatMat (u 0 • b2) ∈ I := by
          have := I.lie_mem (x := hatMat b1) (hcr_mem b2)
          rw [hatMat_lie] at this
          have heq : cross b1 (cross b2 u) = u 0 • b2 := by
            ext i; fin_cases i <;> simp [cross, b1, b2]
          rwa [heq] at this
        have hm3 : hatMat (u 0 • b3) ∈ I := by
          have := I.lie_mem (x := hatMat b1) (hcr_mem b3)
          rw [hatMat_lie] at this
          have heq : cross b1 (cross b3 u) = u 0 • b3 := by
            ext i; fin_cases i <;> simp [cross, b1, b3]
          rwa [heq] at this
        have hb2 : hatMat b2 ∈ I := by
          have := I.smul_mem (u 0)⁻¹ hm2
          rwa [← hatMat_smul, smul_smul, inv_mul_cancel₀ h0, one_smul] at this
        have hb3 : hatMat b3 ∈ I := by
          have := I.smul_mem (u 0)⁻¹ hm3
          rwa [← hatMat_smul, smul_smul, inv_mul_cancel₀ h0, one_smul] at this
        have hb1 : hatMat b1 ∈ I := by
          have := I.lie_mem (x := hatMat b2) hb3
          rw [hatMat_lie] at this
          have heq : cross b2 b3 = b1 := by ext i; fin_cases i <;> simp [cross, b1, b2, b3]
          rwa [heq] at this
        exact ⟨hb1, hb2, hb3⟩
      · have hm3 : hatMat (u 1 • b3) ∈ I := by
          have := I.lie_mem (x := hatMat b2) (hcr_mem b3)
          rw [hatMat_lie] at this
          have heq : cross b2 (cross b3 u) = u 1 • b3 := by
            ext i; fin_cases i <;> simp [cross, b2, b3]
          rwa [heq] at this
        have hm1 : hatMat (u 1 • b1) ∈ I := by
          have := I.lie_mem (x := hatMat b2) (hcr_mem b1)
          rw [hatMat_lie] at this
          have heq : cross b2 (cross b1 u) = u 1 • b1 := by
            ext i; fin_cases i <;> simp [cross, b1, b2]
          rwa [heq] at this
        have hb3 : hatMat b3 ∈ I := by
          have := I.smul_mem (u 1)⁻¹ hm3
          rwa [← hatMat_smul, smul_smul, inv_mul_cancel₀ h1, one_smul] at this
        have hb1 : hatMat b1 ∈ I := by
          have := I.smul_mem (u 1)⁻¹ hm1
          rwa [← hatMat_smul, smul_smul, inv_mul_cancel₀ h1, one_smul] at this
        have hb2 : hatMat b2 ∈ I := by
          have := I.lie_mem (x := hatMat b3) hb1
          rw [hatMat_lie] at this
          have heq : cross b3 b1 = b2 := by ext i; fin_cases i <;> simp [cross, b1, b2, b3]
          rwa [heq] at this
        exact ⟨hb1, hb2, hb3⟩
      · have hm1 : hatMat (u 2 • b1) ∈ I := by
          have := I.lie_mem (x := hatMat b3) (hcr_mem b1)
          rw [hatMat_lie] at this
          have heq : cross b3 (cross b1 u) = u 2 • b1 := by
            ext i; fin_cases i <;> simp [cross, b1, b3]
          rwa [heq] at this
        have hm2 : hatMat (u 2 • b2) ∈ I := by
          have := I.lie_mem (x := hatMat b3) (hcr_mem b2)
          rw [hatMat_lie] at this
          have heq : cross b3 (cross b2 u) = u 2 • b2 := by
            ext i; fin_cases i <;> simp [cross, b2, b3]
          rwa [heq] at this
        have hb1 : hatMat b1 ∈ I := by
          have := I.smul_mem (u 2)⁻¹ hm1
          rwa [← hatMat_smul, smul_smul, inv_mul_cancel₀ h2, one_smul] at this
        have hb2 : hatMat b2 ∈ I := by
          have := I.smul_mem (u 2)⁻¹ hm2
          rwa [← hatMat_smul, smul_smul, inv_mul_cancel₀ h2, one_smul] at this
        have hb3 : hatMat b3 ∈ I := by
          have := I.lie_mem (x := hatMat b1) hb2
          rw [hatMat_lie] at this
          have heq : cross b1 b2 = b3 := by ext i; fin_cases i <;> simp [cross, b1, b2, b3]
          rwa [heq] at this
        exact ⟨hb1, hb2, hb3⟩
    have hA : A = (unhat A 0) • hatMat b1 + (unhat A 1) • hatMat b2 + (unhat A 2) • hatMat b3 := by
      nth_rw 1 [← hatMat_unhat A]
      rw [← hatMat_smul, ← hatMat_smul, ← hatMat_smul, ← hatMat_add, ← hatMat_add]
      congr 1; ext i; fin_cases i <;> simp [b1, b2, b3, unhat]
    rw [hA]
    exact I.add_mem (I.add_mem (I.smul_mem _ hbasis_mem.1) (I.smul_mem _ hbasis_mem.2.1))
      (I.smul_mem _ hbasis_mem.2.2)

lemma two_dim_o3_basis (B : LieSubalgebra ℂ (o 3)) (hB : Module.finrank ℂ B = 2) :
    ∃ h e : Fin 3 → ℂ, dot3 h h = -1 ∧ dot3 e e = 0 ∧ dot3 h e = 0 ∧
      cross h e = e ∧ e ≠ 0 ∧
      B = LieSubalgebra.lieSpan ℂ (o 3) {hatMat h, hatMat e} := by
  let b : Module.Basis (Fin 2) ℂ B := Module.finBasisOfFinrankEq ℂ B hB
  let x := unhat (b 0).1
  let y := unhat (b 1).1
  have hx0 : hatMat x = (b 0).1 := hatMat_unhat _
  have hy0 : hatMat y = (b 1).1 := hatMat_unhat _
  have hx_ne : x ≠ 0 := by
    intro hz
    have hb0z : b 0 = 0 := by
      ext1; change (b 0).1 = 0; rw [← hx0, hz, hatMat_zero]
    exact b.ne_zero 0 hb0z
  have hcr_ne : cross x y ≠ 0 := by
    intro hcr
    obtain ⟨c, hc⟩ := cross_eq_zero_imp hx_ne hcr
    have hdep : b 1 = c • b 0 := by
      ext1; change (b 1).1 = c • (b 0).1; rw [← hx0, ← hy0, hc, hatMat_smul]
    have hrep := congrFun (congrArg DFunLike.coe (b.repr.map_sub (b 1) (c • b 0))) 1
    rw [sub_eq_zero.mpr hdep, map_zero, Finsupp.coe_zero, Pi.zero_apply] at hrep
    simp [b.repr_self, map_smul] at hrep
  let z : B := ⟨hatMat (cross x y), by
    rw [← hatMat_lie, hx0, hy0]; exact B.lie_mem (b 0).2 (b 1).2⟩
  let a := b.repr z 0
  let c := b.repr z 1
  have hz_eq : z = a • b 0 + c • b 1 := by
    have hs := b.sum_repr z
    rw [Fin.sum_univ_two] at hs
    exact hs.symm
  have hcr_eq : cross x y = a • x + c • y := by
    have h1 : unhat z.1 = cross x y := by simp [z, unhat_hatMat]
    have h2 : unhat (a • b 0 + c • b 1).1 = a • x + c • y := by
      change unhat (a • (b 0).1 + c • (b 1).1) = a • x + c • y
      rw [← hx0, ← hy0, ← hatMat_smul, ← hatMat_smul, ← hatMat_add, unhat_hatMat]
    rw [← h1, ← h2, hz_eq]
  have hac : a ≠ 0 ∨ c ≠ 0 := by
    by_contra hnot; push Not at hnot
    apply hcr_ne
    rw [hcr_eq, hnot.1, hnot.2, zero_smul, zero_smul, add_zero]
  let e := cross x y
  have he_ne : e ≠ 0 := hcr_ne
  have hex_h : ∃ h : Fin 3 → ℂ, cross h e = e ∧ hatMat h ∈ B := by
    rcases hac with ha | hc
    · refine ⟨(-a)⁻¹ • y, ?_, by rw [hatMat_smul, hy0]; exact B.smul_mem _ (b 1).2⟩
      rw [cross_smul_left]
      dsimp [e]; rw [hcr_eq]
      rw [cross_add_right, cross_smul_right, cross_smul_right, cross_self, smul_zero, add_zero,
        cross_anticomm y x, smul_neg, ← hcr_eq]
      ext i; simp; field_simp [ha]
    · refine ⟨c⁻¹ • x, ?_, by rw [hatMat_smul, hx0]; exact B.smul_mem _ (b 0).2⟩
      rw [cross_smul_left]
      dsimp [e]; rw [hcr_eq]
      rw [cross_add_right, cross_smul_right, cross_smul_right, cross_self, smul_zero, zero_add,
        ← hcr_eq, smul_smul, inv_mul_cancel₀ hc, one_smul]
  obtain ⟨h, hcr_he, hhB⟩ := hex_h
  have heB : hatMat e ∈ B := z.2
  have hh_dot_e : dot3 h e = 0 := by rw [← hcr_he]; exact dot3_cross_self_left h e
  have he_dot_e : dot3 e e = 0 := by
    have := dot3_cross_self_right h e
    rwa [hcr_he] at this
  have hh_dot_h : dot3 h h = -1 := by
    have hcr2 : cross h (cross h e) = e := by rw [hcr_he, hcr_he]
    rw [cross_cross, hh_dot_e, zero_smul, zero_sub, ← neg_smul] at hcr2
    have hex_i : ∃ i : Fin 3, e i ≠ 0 := by
      by_contra hnot; push Not at hnot; exact he_ne (funext hnot)
    obtain ⟨i₀, hi₀⟩ := hex_i
    have := congrFun hcr2 i₀
    simp only [Pi.smul_apply, smul_eq_mul] at this
    have : (-dot3 h h - 1) * e i₀ = 0 := by linear_combination this
    rcases mul_eq_zero.mp this with hdot | h0
    · linear_combination -hdot
    · exact absurd h0 hi₀
  have hh_ne : h ≠ 0 := by
    intro hz
    rw [hz] at hh_dot_h
    simp [dot3] at hh_dot_h
  have hB_eq : B = LieSubalgebra.lieSpan ℂ (o 3) {hatMat h, hatMat e} := by
    refine le_antisymm ?_ ?_
    · let h_sub : B := ⟨hatMat h, hhB⟩
      let e_sub : B := ⟨hatMat e, heB⟩
      let pair : Fin 2 → B := fun j => match j with | 0 => h_sub | 1 => e_sub
      have hli : LinearIndependent ℂ pair := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        rw [Fin.sum_univ_two] at hg
        have hg' : g 0 • h + g 1 • e = 0 := by
          have hval : (g 0 • h_sub + g 1 • e_sub).1 = 0 := congrArg Subtype.val hg
          have h1 : unhat (g 0 • h_sub + g 1 • e_sub).1 = g 0 • h + g 1 • e := by
            change unhat (g 0 • hatMat h + g 1 • hatMat e) = g 0 • h + g 1 • e
            rw [← hatMat_smul, ← hatMat_smul, ← hatMat_add, unhat_hatMat]
          rw [← h1, hval]
          ext k; fin_cases k <;> rfl
        have hg1 : g 1 = 0 := by
          have hcr0 := congrArg (cross h) hg'
          have hz_self : cross h 0 = 0 := by ext i; fin_cases i <;> simp [cross]
          rw [cross_add_right, cross_smul_right, cross_smul_right, cross_self, smul_zero,
            zero_add, hcr_he, hz_self] at hcr0
          rcases smul_eq_zero.mp hcr0 with h0 | h0
          · exact h0
          · exact absurd h0 he_ne
        have hg0 : g 0 = 0 := by
          rw [hg1, zero_smul, add_zero] at hg'
          rcases smul_eq_zero.mp hg' with h0 | h0
          · exact h0
          · exact absurd h0 hh_ne
        intro i; fin_cases i <;> assumption
      have hspan_top : Submodule.span ℂ (Set.range pair) = (⊤ : Submodule ℂ B) := by
        refine Submodule.eq_top_of_finrank_eq ?_
        rw [finrank_span_eq_card hli, Fintype.card_fin, hB]
      intro A hA
      have hmem : (⟨A, hA⟩ : B) ∈ Submodule.span ℂ (Set.range pair) := hspan_top ▸ trivial
      have hset : Set.range pair = {h_sub, e_sub} := by
        ext z; simp [pair, Fin.exists_fin_two]; tauto
      rw [hset, Submodule.mem_span_pair] at hmem
      obtain ⟨c₀, c₁, hc⟩ := hmem
      have hA_eq : A = c₀ • hatMat h + c₁ • hatMat e := by
        have hv := congrArg Subtype.val hc.symm
        simpa [h_sub, e_sub] using hv
      rw [hA_eq]
      exact LieSubalgebra.add_mem _
        (LieSubalgebra.smul_mem _ _
          (LieSubalgebra.subset_lieSpan (s := {hatMat h, hatMat e}) (Or.inl rfl)))
        (LieSubalgebra.smul_mem _ _
          (LieSubalgebra.subset_lieSpan (s := {hatMat h, hatMat e}) (Or.inr rfl)))
    · refine LieSubalgebra.lieSpan_le.mpr ?_
      rintro w (rfl | rfl) <;> assumption
  exact ⟨h, e, hh_dot_h, he_dot_e, hh_dot_e, hcr_he, he_ne, hB_eq⟩

lemma exists_so3_conj_borel (B : LieSubalgebra ℂ (o 3)) (hB : Module.finrank ℂ B = 2) :
    ∃ (P : Matrix (Fin 3) (Fin 3) ℂ) (hP : Pᵀ * P = 1), P.det = 1 ∧
      B = (LieSubalgebra.lieSpan ℂ (o 3) {hatMat hVec, hatMat nVec}).map (conjO P hP).toLieHom := by
  obtain ⟨h, e, hh, he, hhe, hcr, hne, rfl⟩ := two_dim_o3_basis B hB
  obtain ⟨P, hP, hdet, hPh, hPn⟩ := exists_so3_of_borel_pair hh he hhe hcr hne
  refine ⟨P, hP, hdet, ?_⟩
  rw [LieSubalgebra.map_lieSpan]
  have himg : (conjO P hP).toLieHom '' {hatMat hVec, hatMat nVec} = {hatMat (-h), hatMat e} := by
    ext A
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, LieEquiv.coe_toLieHom]
    constructor
    · rintro ⟨w, (rfl | rfl), rfl⟩
      · left; rw [conjO_hatMat, hdet, one_smul]
        have : P *ᵥ hVec = -h := by
          have := congrArg Neg.neg hPh
          simpa [Matrix.mulVec_neg] using this
        rw [this, hatMat_neg]
      · right; rw [conjO_hatMat, hdet, one_smul, hPn]
    · rintro (rfl | rfl)
      · refine ⟨hatMat hVec, Or.inl rfl, ?_⟩
        rw [conjO_hatMat, hdet, one_smul]
        have : P *ᵥ hVec = -h := by
          have := congrArg Neg.neg hPh
          simpa [Matrix.mulVec_neg] using this
        rw [this, hatMat_neg]
      · exact ⟨hatMat nVec, Or.inr rfl, by rw [conjO_hatMat, hdet, one_smul, hPn]⟩
  rw [himg]
  refine le_antisymm (LieSubalgebra.lieSpan_le.mpr ?_) (LieSubalgebra.lieSpan_le.mpr ?_)
  · rintro w (rfl | rfl)
    · rw [show hatMat h = (-1 : ℂ) • hatMat (-h) by rw [hatMat_neg]; simp]
      exact Submodule.smul_mem _ (-1 : ℂ) (LieSubalgebra.subset_lieSpan (Or.inl rfl))
    · exact LieSubalgebra.subset_lieSpan (Or.inr rfl)
  · rintro w (rfl | rfl)
    · rw [show hatMat (-h) = (-1 : ℂ) • hatMat h by rw [hatMat_neg]; simp]
      exact Submodule.smul_mem _ (-1 : ℂ) (LieSubalgebra.subset_lieSpan (Or.inl rfl))
    · exact LieSubalgebra.subset_lieSpan (Or.inr rfl)

end Cross3AndSO3

section O4IsomorphismAndQuaternionLift

/-- Inverse components of `phi4Mat`. -/
def unphi4L (A : o 4) : Fin 3 → ℂ := fun i =>
  match i with
  | 0 => -(A.val 0 1 + A.val 2 3)
  | 1 => -(A.val 0 2 + A.val 3 1)
  | 2 => -(A.val 0 3 + A.val 1 2)

def unphi4R (A : o 4) : Fin 3 → ℂ := fun i =>
  match i with
  | 0 => A.val 0 1 - A.val 2 3
  | 1 => A.val 0 2 - A.val 3 1
  | 2 => A.val 0 3 - A.val 1 2

lemma phi4Mat_add (u₁ u₂ v₁ v₂ : Fin 3 → ℂ) :
    phi4Mat (u₁ + u₂) (v₁ + v₂) = phi4Mat u₁ v₁ + phi4Mat u₂ v₂ := by
  apply omat_ext; ext i j
  change (phi4Mat (u₁ + u₂) (v₁ + v₂)).val i j =
    (phi4Mat u₁ v₁).val i j + (phi4Mat u₂ v₂).val i j
  fin_cases i <;> fin_cases j <;> simp [phi4Mat] <;> ring

lemma phi4Mat_smul (c : ℂ) (u v : Fin 3 → ℂ) :
    phi4Mat (c • u) (c • v) = c • phi4Mat u v := by
  apply omat_ext; ext i j
  change (phi4Mat (c • u) (c • v)).val i j = c * (phi4Mat u v).val i j
  fin_cases i <;> fin_cases j <;> simp [phi4Mat] <;> ring

lemma phi4Mat_zero : phi4Mat 0 0 = 0 := by
  apply omat_ext; ext i j
  change (phi4Mat 0 0).val i j = (0 : ℂ)
  fin_cases i <;> fin_cases j <;> simp [phi4Mat]

lemma phi4Mat_split (u v : Fin 3 → ℂ) : phi4Mat u v = phi4Mat u 0 + phi4Mat 0 v := by
  have h := phi4Mat_add u 0 0 v
  simpa using h

private lemma fin3_val0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
private lemma fin3_val1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
private lemma fin3_val2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
private lemma fin4_val0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
private lemma fin4_val1 : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
private lemma fin4_val2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
private lemma fin4_val3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl

lemma phi4Mat_lie (u₁ u₂ v₁ v₂ : Fin 3 → ℂ) :
    ⁅phi4Mat u₁ v₁, phi4Mat u₂ v₂⁆ = phi4Mat (cross u₁ u₂) (cross v₁ v₂) := by
  apply omat_ext; ext i j
  change ((phi4Mat u₁ v₁).val * (phi4Mat u₂ v₂).val -
      (phi4Mat u₂ v₂).val * (phi4Mat u₁ v₁).val) i j =
    (phi4Mat (cross u₁ u₂) (cross v₁ v₂)).val i j
  fin_cases i <;>
    · fin_cases j <;>
        (simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four, phi4Mat,
          Matrix.of_apply, cross, fin4_val0, fin4_val1, fin4_val2, fin4_val3]
         ring)

lemma unphi4L_phi4Mat (u v : Fin 3 → ℂ) : unphi4L (phi4Mat u v) = u := by
  have h0 : unphi4L (phi4Mat u v) 0 = u 0 := by simp [unphi4L, phi4Mat]; ring
  have h1 : unphi4L (phi4Mat u v) 1 = u 1 := by simp [unphi4L, phi4Mat]; ring
  have h2 : unphi4L (phi4Mat u v) 2 = u 2 := by simp [unphi4L, phi4Mat]; ring
  ext i; fin_cases i <;> [exact h0; exact h1; exact h2]

lemma unphi4R_phi4Mat (u v : Fin 3 → ℂ) : unphi4R (phi4Mat u v) = v := by
  have h0 : unphi4R (phi4Mat u v) 0 = v 0 := by simp [unphi4R, phi4Mat]; ring
  have h1 : unphi4R (phi4Mat u v) 1 = v 1 := by simp [unphi4R, phi4Mat]; ring
  have h2 : unphi4R (phi4Mat u v) 2 = v 2 := by simp [unphi4R, phi4Mat]; ring
  ext i; fin_cases i <;> [exact h0; exact h1; exact h2]

lemma phi4Mat_unphi4 (A : o 4) : phi4Mat (unphi4L A) (unphi4R A) = A := by
  have hskew : ∀ i j : Fin 4, A.val i j = -A.val j i := fun i j => by
    have h := congrFun (congrFun A.skew j) i
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using h
  have hdiag : ∀ i : Fin 4, A.val i i = 0 := fun i => by
    have h2 : (2 : ℂ) * A.val i i = 0 := by linear_combination hskew i i
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  apply omat_ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [phi4Mat, Matrix.of_apply, unphi4L, unphi4R, hdiag 0, hdiag 1, hdiag 2, hdiag 3,
      hskew 1 0, hskew 2 0, hskew 3 0, hskew 2 1, hskew 1 3, hskew 3 2,
      fin4_val0, fin4_val1, fin4_val2, fin4_val3] <;> ring

/-- Lie algebra equivalence `(o(3, ℂ) × o(3, ℂ)) ≃ₗ⁅ℂ⁆ o(4, ℂ)`. -/
noncomputable def phi4Equiv : (o 3 × o 3) ≃ₗ⁅ℂ⁆ o 4 where
  toFun p := phi4Mat (unhat p.1) (unhat p.2)
  invFun A := (hatMat (unphi4L A), hatMat (unphi4R A))
  left_inv p := by
    ext1
    · change hatMat (unphi4L (phi4Mat (unhat p.1) (unhat p.2))) = p.1
      rw [unphi4L_phi4Mat, hatMat_unhat]
    · change hatMat (unphi4R (phi4Mat (unhat p.1) (unhat p.2))) = p.2
      rw [unphi4R_phi4Mat, hatMat_unhat]
  right_inv A := by
    change phi4Mat (unhat (hatMat (unphi4L A))) (unhat (hatMat (unphi4R A))) = A
    rw [unhat_hatMat, unhat_hatMat, phi4Mat_unphi4]
  map_add' p q := by
    change phi4Mat (unhat (p.1 + q.1)) (unhat (p.2 + q.2)) =
      phi4Mat (unhat p.1) (unhat p.2) + phi4Mat (unhat q.1) (unhat q.2)
    have h1 : unhat (p.1 + q.1) = unhat p.1 + unhat q.1 := unhatEquiv.map_add p.1 q.1
    have h2 : unhat (p.2 + q.2) = unhat p.2 + unhat q.2 := unhatEquiv.map_add p.2 q.2
    rw [h1, h2, phi4Mat_add]
  map_smul' c p := by
    change phi4Mat (unhat (c • p.1)) (unhat (c • p.2)) =
      (RingHom.id ℂ c) • phi4Mat (unhat p.1) (unhat p.2)
    have h1 : unhat (c • p.1) = c • unhat p.1 := unhatEquiv.map_smul c p.1
    have h2 : unhat (c • p.2) = c • unhat p.2 := unhatEquiv.map_smul c p.2
    rw [h1, h2, phi4Mat_smul, RingHom.id_apply]
  map_lie' {p q} := by
    change phi4Mat (unhat ⁅p.1, q.1⁆) (unhat ⁅p.2, q.2⁆) =
      ⁅phi4Mat (unhat p.1) (unhat p.2), phi4Mat (unhat q.1) (unhat q.2)⁆
    have h1 : unhat ⁅p.1, q.1⁆ = cross (unhat p.1) (unhat q.1) := by
      calc
        unhat ⁅p.1, q.1⁆ = unhat ⁅hatMat (unhat p.1), hatMat (unhat q.1)⁆ := by
          rw [hatMat_unhat, hatMat_unhat]
        _ = cross (unhat p.1) (unhat q.1) := by rw [hatMat_lie, unhat_hatMat]
    have h2 : unhat ⁅p.2, q.2⁆ = cross (unhat p.2) (unhat q.2) := by
      calc
        unhat ⁅p.2, q.2⁆ = unhat ⁅hatMat (unhat p.2), hatMat (unhat q.2)⁆ := by
          rw [hatMat_unhat, hatMat_unhat]
        _ = cross (unhat p.2) (unhat q.2) := by rw [hatMat_lie, unhat_hatMat]
    rw [h1, h2, phi4Mat_lie]

/-- Left quaternion multiplication matrix on `ℂ⁴`. -/
def LQuat (p : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => match i, j with
    | 0, 0 => p 0 | 0, 1 => -p 1 | 0, 2 => -p 2 | 0, 3 => -p 3
    | 1, 0 => p 1 | 1, 1 => p 0  | 1, 2 => -p 3 | 1, 3 => p 2
    | 2, 0 => p 2 | 2, 1 => p 3  | 2, 2 => p 0  | 2, 3 => -p 1
    | 3, 0 => p 3 | 3, 1 => -p 2 | 3, 2 => p 1  | 3, 3 => p 0

/-- Right quaternion multiplication matrix on `ℂ⁴`. -/
def RQuat (p : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => match i, j with
    | 0, 0 => p 0 | 0, 1 => -p 1 | 0, 2 => -p 2 | 0, 3 => -p 3
    | 1, 0 => p 1 | 1, 1 => p 0  | 1, 2 => p 3  | 1, 3 => -p 2
    | 2, 0 => p 2 | 2, 1 => -p 3 | 2, 2 => p 0  | 2, 3 => p 1
    | 3, 0 => p 3 | 3, 1 => p 2  | 3, 2 => -p 1 | 3, 3 => p 0

/-- 3D rotation matrix associated to a unit complex quaternion `p : Fin 4 → ℂ`. -/
def rotQuat (p : Fin 4 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => match i, j with
    | 0, 0 => p 0 * p 0 + p 1 * p 1 - p 2 * p 2 - p 3 * p 3
    | 0, 1 => 2 * (p 1 * p 2 - p 0 * p 3)
    | 0, 2 => 2 * (p 1 * p 3 + p 0 * p 2)
    | 1, 0 => 2 * (p 1 * p 2 + p 0 * p 3)
    | 1, 1 => p 0 * p 0 - p 1 * p 1 + p 2 * p 2 - p 3 * p 3
    | 1, 2 => 2 * (p 2 * p 3 - p 0 * p 1)
    | 2, 0 => 2 * (p 1 * p 3 - p 0 * p 2)
    | 2, 1 => 2 * (p 2 * p 3 + p 0 * p 1)
    | 2, 2 => p 0 * p 0 - p 1 * p 1 - p 2 * p 2 + p 3 * p 3

def dot4 (p q : Fin 4 → ℂ) : ℂ :=
  p 0 * q 0 + p 1 * q 1 + p 2 * q 2 + p 3 * q 3

lemma LQuat_orth {p : Fin 4 → ℂ} (hp : dot4 p p = 1) : (LQuat p)ᵀ * LQuat p = 1 := by
  simp only [dot4] at hp
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp only <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne, ne_eq, Fin.reduceEq, not_false_eq_true, LQuat, Matrix.of_apply,
      Fin.sum_univ_four, fin4_val0, fin4_val1, fin4_val2, fin4_val3]
  all_goals first | exact hp | (rw [← hp]; ring) | ring

lemma RQuat_orth {p : Fin 4 → ℂ} (hp : dot4 p p = 1) : (RQuat p)ᵀ * RQuat p = 1 := by
  simp only [dot4] at hp
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp only <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne, ne_eq, Fin.reduceEq, not_false_eq_true, RQuat, Matrix.of_apply,
      Fin.sum_univ_four, fin4_val0, fin4_val1, fin4_val2, fin4_val3]
  all_goals first | exact hp | (rw [← hp]; ring) | ring

lemma LQuat_comm_phi4_right (p : Fin 4 → ℂ) (v : Fin 3 → ℂ) :
    LQuat p * (phi4Mat 0 v).val = (phi4Mat 0 v).val * LQuat p := by
  ext i j
  fin_cases i <;>
    · fin_cases j <;>
        (simp only [Matrix.mul_apply, Fin.sum_univ_four, LQuat, phi4Mat, Matrix.of_apply,
          Pi.zero_apply, fin4_val0, fin4_val1, fin4_val2, fin4_val3]
         ring)

lemma RQuatT_comm_phi4_left (q : Fin 4 → ℂ) (u : Fin 3 → ℂ) :
    (RQuat q)ᵀ * (phi4Mat u 0).val = (phi4Mat u 0).val * (RQuat q)ᵀ := by
  ext i j
  fin_cases i <;>
    · fin_cases j <;>
        (simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, RQuat, phi4Mat,
          Matrix.of_apply, Pi.zero_apply, fin4_val0, fin4_val1, fin4_val2, fin4_val3]
         ring)

lemma LQuat_conj_phi4_left (p : Fin 4 → ℂ) (u : Fin 3 → ℂ) :
    LQuat p * (phi4Mat u 0).val * (LQuat p)ᵀ = (phi4Mat (rotQuat p *ᵥ u) 0).val := by
  have entry : ∀ (i₀ j₀ : Fin 4),
      (LQuat p * (phi4Mat u 0).val * (LQuat p)ᵀ) i₀ j₀ =
        (phi4Mat (rotQuat p *ᵥ u) 0).val i₀ j₀ := by
    intro i₀ j₀
    fin_cases i₀ <;> fin_cases j₀
    all_goals
      dsimp only
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
      simp only [LQuat, phi4Mat, rotQuat, Matrix.of_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, Pi.zero_apply, fin4_val0, fin4_val1, fin4_val2, fin4_val3]
      ring
  ext i j; exact entry i j

lemma RQuatT_conj_phi4_right (q : Fin 4 → ℂ) (v : Fin 3 → ℂ) :
    (RQuat q)ᵀ * (phi4Mat 0 v).val * RQuat q = (phi4Mat 0 (rotQuat q *ᵥ v)).val := by
  have entry : ∀ (i₀ j₀ : Fin 4),
      ((RQuat q)ᵀ * (phi4Mat 0 v).val * RQuat q) i₀ j₀ =
        (phi4Mat 0 (rotQuat q *ᵥ v)).val i₀ j₀ := by
    intro i₀ j₀
    fin_cases i₀ <;> fin_cases j₀
    all_goals
      dsimp only
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
      simp only [RQuat, phi4Mat, rotQuat, Matrix.of_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, Pi.zero_apply, fin4_val0, fin4_val1, fin4_val2, fin4_val3]
      ring
  ext i j; exact entry i j

lemma conjO_LQuat {p : Fin 4 → ℂ} (hp : dot4 p p = 1) (u v : Fin 3 → ℂ) :
    conjO (LQuat p) (LQuat_orth hp) (phi4Mat u v) = phi4Mat (rotQuat p *ᵥ u) v := by
  have hPT : LQuat p * (LQuat p)ᵀ = 1 := mul_eq_one_comm.mp (LQuat_orth hp)
  rw [phi4Mat_split u v, map_add, phi4Mat_split (rotQuat p *ᵥ u) v]
  congr 1
  · apply omat_ext; exact LQuat_conj_phi4_left p u
  · apply omat_ext
    change LQuat p * (phi4Mat 0 v).val * (LQuat p)ᵀ = (phi4Mat 0 v).val
    rw [LQuat_comm_phi4_right, Matrix.mul_assoc, hPT, Matrix.mul_one]

lemma conjO_RQuatT {q : Fin 4 → ℂ} (hq : dot4 q q = 1) (u v : Fin 3 → ℂ) :
    conjO (RQuat q)ᵀ (by simpa using mul_eq_one_comm.mp (RQuat_orth hq)) (phi4Mat u v) =
      phi4Mat u (rotQuat q *ᵥ v) := by
  have hR : (RQuat q)ᵀ * RQuat q = 1 := RQuat_orth hq
  rw [phi4Mat_split u v, map_add, phi4Mat_split u (rotQuat q *ᵥ v)]
  congr 1
  · apply omat_ext
    change (RQuat q)ᵀ * (phi4Mat u 0).val * ((RQuat q)ᵀ)ᵀ = (phi4Mat u 0).val
    rw [Matrix.transpose_transpose, RQuatT_comm_phi4_left, Matrix.mul_assoc, hR, Matrix.mul_one]
  · apply omat_ext
    change (RQuat q)ᵀ * (phi4Mat 0 v).val * ((RQuat q)ᵀ)ᵀ = (phi4Mat 0 (rotQuat q *ᵥ v)).val
    rw [Matrix.transpose_transpose, RQuatT_conj_phi4_right]

/-- Quaternion multiplication on `Fin 4 → ℂ`. -/
def qmul (p q : Fin 4 → ℂ) : Fin 4 → ℂ := fun i => match i with
  | 0 => p 0 * q 0 - p 1 * q 1 - p 2 * q 2 - p 3 * q 3
  | 1 => p 0 * q 1 + p 1 * q 0 + p 2 * q 3 - p 3 * q 2
  | 2 => p 0 * q 2 - p 1 * q 3 + p 2 * q 0 + p 3 * q 1
  | 3 => p 0 * q 3 + p 1 * q 2 - p 2 * q 1 + p 3 * q 0

lemma dot4_qmul (p q : Fin 4 → ℂ) : dot4 (qmul p q) (qmul p q) = dot4 p p * dot4 q q := by
  simp only [dot4, qmul]; ring

lemma rotQuat_qmul (p q : Fin 4 → ℂ) : rotQuat (qmul p q) = rotQuat p * rotQuat q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [rotQuat, qmul, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply] <;> ring

lemma exists_quat_of_so3_pos (P : Matrix (Fin 3) (Fin 3) ℂ) (hP : Pᵀ * P = 1) (hdet : P.det = 1)
    (ht0 : 1 + P 0 0 + P 1 1 + P 2 2 ≠ 0) :
    ∃ p : Fin 4 → ℂ, dot4 p p = 1 ∧ rotQuat p = P := by
  have hPT : P * Pᵀ = 1 := mul_eq_one_comm.mp hP
  have hadj : P.adjugate = Pᵀ := by
    calc
      P.adjugate = (Pᵀ * P) * P.adjugate := by rw [hP, one_mul]
      _ = Pᵀ * (P * P.adjugate) := by rw [Matrix.mul_assoc]
      _ = Pᵀ * (P.det • (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by rw [Matrix.mul_adjugate]
      _ = Pᵀ := by rw [hdet, one_smul, mul_one]
  have e00 := congrFun (congrFun hP 0) 0
  have e11 := congrFun (congrFun hP 1) 1
  have e22 := congrFun (congrFun hP 2) 2
  have e01 := congrFun (congrFun hP 0) 1
  have e02 := congrFun (congrFun hP 0) 2
  have e12 := congrFun (congrFun hP 1) 2
  have f00 := congrFun (congrFun hPT 0) 0
  have f11 := congrFun (congrFun hPT 1) 1
  have f22 := congrFun (congrFun hPT 2) 2
  have f01 := congrFun (congrFun hPT 0) 1
  have f02 := congrFun (congrFun hPT 0) 2
  have f12 := congrFun (congrFun hPT 1) 2
  have a00 := congrFun (congrFun hadj 0) 0
  have a11 := congrFun (congrFun hadj 1) 1
  have a22 := congrFun (congrFun hadj 2) 2
  have a01 := congrFun (congrFun hadj 0) 1
  have a10 := congrFun (congrFun hadj 1) 0
  have a02 := congrFun (congrFun hadj 0) 2
  have a20 := congrFun (congrFun hadj 2) 0
  have a12 := congrFun (congrFun hadj 1) 2
  have a21 := congrFun (congrFun hadj 2) 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne, ne_eq, zero_ne_one, Fin.reduceEq, not_false_eq_true,
      Fin.sum_univ_three, Matrix.adjugate_fin_three] at *
  simp at a00 a11 a22 a01 a10 a02 a20 a12 a21
  obtain ⟨s0, hs0⟩ := exists_complex_sqrt (1 + P 0 0 + P 1 1 + P 2 2)
  let w := s0 / 2
  have hw2 : 4 * w * w = 1 + P 0 0 + P 1 1 + P 2 2 := by
    dsimp [w]; linear_combination hs0
  have hw0 : w ≠ 0 := fun h => ht0 (by rw [← hw2, h]; norm_num)
  let p : Fin 4 → ℂ := fun i => match i with
    | 0 => w
    | 1 => (P 2 1 - P 1 2) / (4 * w)
    | 2 => (P 0 2 - P 2 0) / (4 * w)
    | 3 => (P 1 0 - P 0 1) / (4 * w)
  let t0 := 1 + P 0 0 + P 1 1 + P 2 2
  have hws : w ^ 2 = t0 / 4 := by linear_combination hw2 / 4
  have hw16 : (16 : ℂ) * w * w = 4 * t0 := by linear_combination 4 * hw2
  refine ⟨p, ?_, ?_⟩
  · apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) ht0)
    have hdot_lhs : 4 * t0 * dot4 p p =
        t0 ^ 2 + (P 2 1 - P 1 2) ^ 2 + (P 0 2 - P 2 0) ^ 2 + (P 1 0 - P 0 1) ^ 2 := by
      rw [← hw16]
      dsimp only [dot4, p]
      field_simp [hw0]
      simp only [show w ^ 4 = (w ^ 2) ^ 2 from by ring, hws]
      ring
    rw [hdot_lhs, mul_one]
    dsimp only [t0]
    linear_combination e00 + e11 + e22 + 2 * a00 + 2 * a11 + 2 * a22
  · have hmul_eq : ∀ a b : ℂ, 4 * t0 * a = 4 * t0 * b → a = b :=
      fun a b h => mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) ht0) h
    have hr00 : rotQuat p 0 0 = P 0 0 := by
      apply hmul_eq
      have h1 : 4 * t0 * rotQuat p 0 0 =
          t0 ^ 2 + (P 2 1 - P 1 2) ^ 2 - (P 0 2 - P 2 0) ^ 2 - (P 1 0 - P 0 1) ^ 2 := by
        rw [← hw16]; dsimp only [rotQuat, Matrix.of_apply, p]; field_simp [hw0]
        simp only [show w ^ 4 = (w ^ 2) ^ 2 from by ring, hws]
        ring
      rw [h1]; dsimp only [t0]
      linear_combination -e00 - 2 * f00 + e11 + e22 + 2 * a00 - 2 * a11 - 2 * a22
    have hr01 : rotQuat p 0 1 = P 0 1 := by
      apply hmul_eq
      have h1 : 4 * t0 * rotQuat p 0 1 =
          2 * ((P 2 1 - P 1 2) * (P 0 2 - P 2 0) - t0 * (P 1 0 - P 0 1)) := by
        rw [← hw16]; dsimp only [rotQuat, Matrix.of_apply, p]; field_simp [hw0]
        simp only [hws]; ring
      rw [h1]; dsimp only [t0]
      linear_combination -2 * e01 - 2 * f01 + 2 * a01 + 2 * a10
    have hr02 : rotQuat p 0 2 = P 0 2 := by
      apply hmul_eq
      have h1 : 4 * t0 * rotQuat p 0 2 =
          2 * ((P 2 1 - P 1 2) * (P 1 0 - P 0 1) + t0 * (P 0 2 - P 2 0)) := by
        rw [← hw16]; dsimp only [rotQuat, Matrix.of_apply, p]; field_simp [hw0]
        simp only [hws]; ring
      rw [h1]; dsimp only [t0]
      linear_combination -2 * e02 - 2 * f02 + 2 * a02 + 2 * a20
    have hr10 : rotQuat p 1 0 = P 1 0 := by
      apply hmul_eq
      have h1 : 4 * t0 * rotQuat p 1 0 =
          2 * ((P 2 1 - P 1 2) * (P 0 2 - P 2 0) + t0 * (P 1 0 - P 0 1)) := by
        rw [← hw16]; dsimp only [rotQuat, Matrix.of_apply, p]; field_simp [hw0]
        simp only [hws]; ring
      rw [h1]; dsimp only [t0]
      linear_combination -2 * e01 - 2 * f01 + 2 * a01 + 2 * a10
    have hr11 : rotQuat p 1 1 = P 1 1 := by
      apply hmul_eq
      have h1 : 4 * t0 * rotQuat p 1 1 =
          t0 ^ 2 - (P 2 1 - P 1 2) ^ 2 + (P 0 2 - P 2 0) ^ 2 - (P 1 0 - P 0 1) ^ 2 := by
        rw [← hw16]; dsimp only [rotQuat, Matrix.of_apply, p]; field_simp [hw0]
        simp only [show w ^ 4 = (w ^ 2) ^ 2 from by ring, hws]
        ring
      rw [h1]; dsimp only [t0]
      linear_combination e00 - e11 - 2 * f11 + e22 - 2 * a00 + 2 * a11 - 2 * a22
    have hr12 : rotQuat p 1 2 = P 1 2 := by
      apply hmul_eq
      have h1 : 4 * t0 * rotQuat p 1 2 =
          2 * ((P 0 2 - P 2 0) * (P 1 0 - P 0 1) - t0 * (P 2 1 - P 1 2)) := by
        rw [← hw16]; dsimp only [rotQuat, Matrix.of_apply, p]; field_simp [hw0]
        simp only [hws]; ring
      rw [h1]; dsimp only [t0]
      linear_combination -2 * e12 - 2 * f12 + 2 * a12 + 2 * a21
    have hr20 : rotQuat p 2 0 = P 2 0 := by
      apply hmul_eq
      have h1 : 4 * t0 * rotQuat p 2 0 =
          2 * ((P 2 1 - P 1 2) * (P 1 0 - P 0 1) - t0 * (P 0 2 - P 2 0)) := by
        rw [← hw16]; dsimp only [rotQuat, Matrix.of_apply, p]; field_simp [hw0]
        simp only [hws]; ring
      rw [h1]; dsimp only [t0]
      linear_combination -2 * e02 - 2 * f02 + 2 * a02 + 2 * a20
    have hr21 : rotQuat p 2 1 = P 2 1 := by
      apply hmul_eq
      have h1 : 4 * t0 * rotQuat p 2 1 =
          2 * ((P 0 2 - P 2 0) * (P 1 0 - P 0 1) + t0 * (P 2 1 - P 1 2)) := by
        rw [← hw16]; dsimp only [rotQuat, Matrix.of_apply, p]; field_simp [hw0]
        simp only [hws]; ring
      rw [h1]; dsimp only [t0]
      linear_combination -2 * e12 - 2 * f12 + 2 * a12 + 2 * a21
    have hr22 : rotQuat p 2 2 = P 2 2 := by
      apply hmul_eq
      have h1 : 4 * t0 * rotQuat p 2 2 =
          t0 ^ 2 - (P 2 1 - P 1 2) ^ 2 - (P 0 2 - P 2 0) ^ 2 + (P 1 0 - P 0 1) ^ 2 := by
        rw [← hw16]; dsimp only [rotQuat, Matrix.of_apply, p]; field_simp [hw0]
        simp only [show w ^ 4 = (w ^ 2) ^ 2 from by ring, hws]
        ring
      rw [h1]; dsimp only [t0]
      linear_combination -e00 + 2 * f00 - e11 + 2 * f11 - 3 * e22 - 2 * a00 - 2 * a11 + 2 * a22
    ext i j
    fin_cases i <;> fin_cases j <;>
      first | exact hr00 | exact hr01 | exact hr02 | exact hr10 | exact hr11 | exact hr12 |
        exact hr20 | exact hr21 | exact hr22

private lemma rotQuat_e1 :
    rotQuat (fun i => match i with | 1 => (1 : ℂ) | _ => 0) =
      Matrix.of fun i j => match i, j with | 0, 0 => 1 | 1, 1 => -1 | 2, 2 => -1 | _, _ => 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotQuat]

private lemma rotQuat_e2 :
    rotQuat (fun i => match i with | 2 => (1 : ℂ) | _ => 0) =
      Matrix.of fun i j => match i, j with | 0, 0 => -1 | 1, 1 => 1 | 2, 2 => -1 | _, _ => 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotQuat]

private lemma rotQuat_e3 :
    rotQuat (fun i => match i with | 3 => (1 : ℂ) | _ => 0) =
      Matrix.of fun i j => match i, j with | 0, 0 => -1 | 1, 1 => -1 | 2, 2 => 1 | _, _ => 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotQuat]

private lemma rotQuat_orth {q0 : Fin 4 → ℂ} (hq0 : dot4 q0 q0 = 1) :
    (rotQuat q0)ᵀ * rotQuat q0 = 1 := by
  simp only [dot4] at hq0
  have hsq : (q0 0 * q0 0 + q0 1 * q0 1 + q0 2 * q0 2 + q0 3 * q0 3) ^ 2 = 1 := by
    rw [hq0]; norm_num
  ext i j; fin_cases i <;> fin_cases j <;> dsimp only <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne, ne_eq, Fin.reduceEq, not_false_eq_true, rotQuat, Matrix.of_apply,
      Fin.sum_univ_three, fin3_val0, fin3_val1, fin3_val2]
  all_goals first | (rw [← hsq]; ring) | ring

private lemma rotQuat_det {q0 : Fin 4 → ℂ} (hq0 : dot4 q0 q0 = 1) :
    (rotQuat q0).det = 1 := by
  simp only [dot4] at hq0
  have hcube : (q0 0 * q0 0 + q0 1 * q0 1 + q0 2 * q0 2 + q0 3 * q0 3) ^ 3 = 1 := by
    rw [hq0]; norm_num
  simp only [Matrix.det_fin_three, rotQuat, Matrix.of_apply]
  rw [← hcube]; ring

private lemma qmul_conj_left {q0 : Fin 4 → ℂ} (hq0 : dot4 q0 q0 = 1) :
    qmul (fun i => match i with | 0 => q0 0 | 1 => -q0 1 | 2 => -q0 2 | 3 => -q0 3) q0 =
      fun i => match i with | 0 => 1 | _ => 0 := by
  simp only [dot4] at hq0
  ext i; fin_cases i <;>
    simp only [qmul, fin4_val0, fin4_val1, fin4_val2, fin4_val3]
  all_goals first | (rw [← hq0]; ring) | ring

private lemma rotQuat_one :
    rotQuat (fun i => match i with | 0 => (1 : ℂ) | _ => 0) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotQuat]

private lemma rotQuat_e1_mul (P : Matrix (Fin 3) (Fin 3) ℂ) :
    rotQuat (fun i => match i with | 1 => (1 : ℂ) | _ => 0) * P =
      Matrix.of fun i j => match i with | 0 => P 0 j | 1 => -P 1 j | 2 => -P 2 j := by
  rw [rotQuat_e1]
  ext i j; fin_cases i <;> fin_cases j <;> dsimp only <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, fin3_val2]

private lemma rotQuat_e2_mul (P : Matrix (Fin 3) (Fin 3) ℂ) :
    rotQuat (fun i => match i with | 2 => (1 : ℂ) | _ => 0) * P =
      Matrix.of fun i j => match i with | 0 => -P 0 j | 1 => P 1 j | 2 => -P 2 j := by
  rw [rotQuat_e2]
  ext i j; fin_cases i <;> fin_cases j <;> dsimp only <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, fin3_val2]

private lemma rotQuat_e3_mul (P : Matrix (Fin 3) (Fin 3) ℂ) :
    rotQuat (fun i => match i with | 3 => (1 : ℂ) | _ => 0) * P =
      Matrix.of fun i j => match i with | 0 => -P 0 j | 1 => -P 1 j | 2 => P 2 j := by
  rw [rotQuat_e3]
  ext i j; fin_cases i <;> fin_cases j <;> dsimp only <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, fin3_val2]

lemma exists_quat_of_so3 (P : Matrix (Fin 3) (Fin 3) ℂ) (hP : Pᵀ * P = 1) (hdet : P.det = 1) :
    ∃ p : Fin 4 → ℂ, dot4 p p = 1 ∧ rotQuat p = P := by
  let t0 := 1 + P 0 0 + P 1 1 + P 2 2
  let t1 := 1 + P 0 0 - P 1 1 - P 2 2
  let t2 := 1 - P 0 0 + P 1 1 - P 2 2
  let t3 := 1 - P 0 0 - P 1 1 + P 2 2
  have htsum : t0 + t1 + t2 + t3 = 4 := by dsimp [t0, t1, t2, t3]; ring
  have hne : t0 ≠ 0 ∨ t1 ≠ 0 ∨ t2 ≠ 0 ∨ t3 ≠ 0 := by
    by_contra hnot; push Not at hnot
    rw [hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2] at htsum; norm_num at htsum
  let reduce : ∀ q0 : Fin 4 → ℂ, dot4 q0 q0 = 1 →
      (1 + (rotQuat q0 * P) 0 0 + (rotQuat q0 * P) 1 1 + (rotQuat q0 * P) 2 2 ≠ 0) →
      ∃ p : Fin 4 → ℂ, dot4 p p = 1 ∧ rotQuat p = P := by
    intro q0 hq0 htq
    have hRq : (rotQuat q0)ᵀ * rotQuat q0 = 1 := rotQuat_orth hq0
    have hdq : (rotQuat q0).det = 1 := rotQuat_det hq0
    have hRP : (rotQuat q0 * P)ᵀ * (rotQuat q0 * P) = 1 := by
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (rotQuat q0)ᵀ (rotQuat q0),
        hRq, one_mul, hP]
    have hdRP : (rotQuat q0 * P).det = 1 := by rw [Matrix.det_mul, hdq, hdet, mul_one]
    obtain ⟨r, hr1, hrP⟩ := exists_quat_of_so3_pos (rotQuat q0 * P) hRP hdRP htq
    let q0inv : Fin 4 → ℂ := fun i => match i with
      | 0 => q0 0 | 1 => -q0 1 | 2 => -q0 2 | 3 => -q0 3
    have hq0inv_dot : dot4 q0inv q0inv = 1 := by
      simpa [dot4, q0inv] using hq0
    have hq0mul : qmul q0inv q0 = fun i => match i with | 0 => 1 | _ => 0 := qmul_conj_left hq0
    refine ⟨qmul q0inv r, ?_, ?_⟩
    · rw [dot4_qmul, hq0inv_dot, hr1, mul_one]
    · rw [rotQuat_qmul, hrP, ← Matrix.mul_assoc, ← rotQuat_qmul, hq0mul, rotQuat_one,
        Matrix.one_mul]
  rcases hne with ht0 | ht1 | ht2 | ht3
  · exact exists_quat_of_so3_pos P hP hdet ht0
  · let q1 : Fin 4 → ℂ := fun i => match i with | 1 => 1 | _ => 0
    apply reduce q1 (by simp [dot4, q1])
    have hmul := rotQuat_e1_mul P
    change 1 + (rotQuat q1 * P) 0 0 + (rotQuat q1 * P) 1 1 + (rotQuat q1 * P) 2 2 ≠ 0
    rw [show q1 = fun i => match i with | 1 => (1 : ℂ) | _ => 0 from rfl, hmul]
    simpa [t1, sub_eq_add_neg] using ht1
  · let q2 : Fin 4 → ℂ := fun i => match i with | 2 => 1 | _ => 0
    apply reduce q2 (by simp [dot4, q2])
    have hmul := rotQuat_e2_mul P
    change 1 + (rotQuat q2 * P) 0 0 + (rotQuat q2 * P) 1 1 + (rotQuat q2 * P) 2 2 ≠ 0
    rw [show q2 = fun i => match i with | 2 => (1 : ℂ) | _ => 0 from rfl, hmul]
    simpa [t2, sub_eq_add_neg] using ht2
  · let q3 : Fin 4 → ℂ := fun i => match i with | 3 => 1 | _ => 0
    apply reduce q3 (by simp [dot4, q3])
    have hmul := rotQuat_e3_mul P
    change 1 + (rotQuat q3 * P) 0 0 + (rotQuat q3 * P) 1 1 + (rotQuat q3 * P) 2 2 ≠ 0
    rw [show q3 = fun i => match i with | 3 => (1 : ℂ) | _ => 0 from rfl, hmul]
    simpa [t3, sub_eq_add_neg] using ht3

lemma exists_o4_of_so3_pair (P₁ P₂ : Matrix (Fin 3) (Fin 3) ℂ)
    (hP₁ : P₁ᵀ * P₁ = 1) (hd₁ : P₁.det = 1) (hP₂ : P₂ᵀ * P₂ = 1) (hd₂ : P₂.det = 1) :
    ∃ (Q : Matrix (Fin 4) (Fin 4) ℂ) (hQ : Qᵀ * Q = 1),
      ∀ u v : Fin 3 → ℂ, conjO Q hQ (phi4Mat u v) = phi4Mat (P₁ *ᵥ u) (P₂ *ᵥ v) := by
  obtain ⟨p, hp, rfl⟩ := exists_quat_of_so3 P₁ hP₁ hd₁
  obtain ⟨q, hq, rfl⟩ := exists_quat_of_so3 P₂ hP₂ hd₂
  let Q : Matrix (Fin 4) (Fin 4) ℂ := LQuat p * (RQuat q)ᵀ
  have hL := LQuat_orth hp
  have hR : ((RQuat q)ᵀ)ᵀ * (RQuat q)ᵀ = 1 := by
    rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.mp (RQuat_orth hq)
  have hQ : Qᵀ * Q = 1 := by
    dsimp [Q]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (LQuat p)ᵀ (LQuat p) _,
      hL, one_mul, hR]
  refine ⟨Q, hQ, fun u v => ?_⟩
  apply omat_ext; ext i j
  have hc1 : LQuat p * (phi4Mat u (rotQuat q *ᵥ v)).val * (LQuat p)ᵀ =
      (phi4Mat (rotQuat p *ᵥ u) (rotQuat q *ᵥ v)).val :=
    congrArg OMat.val (conjO_LQuat hp u (rotQuat q *ᵥ v))
  have hc2 : (RQuat q)ᵀ * (phi4Mat u v).val * RQuat q =
      (phi4Mat u (rotQuat q *ᵥ v)).val := by
    have h := congrArg OMat.val (conjO_RQuatT hq u v)
    change ((RQuat q)ᵀ * (phi4Mat u v).val * ((RQuat q)ᵀ)ᵀ) = (phi4Mat u (rotQuat q *ᵥ v)).val at h
    rwa [Matrix.transpose_transpose] at h
  change (Q * (phi4Mat u v).val * Qᵀ) i j = (phi4Mat (rotQuat p *ᵥ u) (rotQuat q *ᵥ v)).val i j
  have hmul : Q * (phi4Mat u v).val * Qᵀ =
      LQuat p * ((RQuat q)ᵀ * (phi4Mat u v).val * RQuat q) * (LQuat p)ᵀ := by
    dsimp [Q]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  rw [hmul, hc2, hc1]

/-- Reflection `diag(-1, 1, 1, 1) ∈ O(4, ℂ)` swapping the two `o(3, ℂ)` factors. -/
def Jswap : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![-1, 1, 1, 1]

lemma Jswap_orth : Jswapᵀ * Jswap = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Jswap, Matrix.mul_apply, Fin.sum_univ_four]

lemma conjO_Jswap (u v : Fin 3 → ℂ) :
    conjO Jswap Jswap_orth (phi4Mat u v) = phi4Mat v u := by
  apply omat_ext; ext i j
  change (Jswap * (phi4Mat u v).val * Jswapᵀ) i j = (phi4Mat v u).val i j
  fin_cases i <;> fin_cases j <;>
    simp [Jswap, phi4Mat, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

lemma conjO_mul {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℂ) (hP : Pᵀ * P = 1) (hQ : Qᵀ * Q = 1)
    (A : o n) :
    conjO (P * Q) (by
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᵀ P Q, hP, one_mul, hQ]) A =
      conjO P hP (conjO Q hQ A) := by
  apply omat_ext
  change (P * Q) * A.val * (P * Q)ᵀ = P * (Q * A.val * Qᵀ) * Pᵀ
  rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

end O4IsomorphismAndQuaternionLift

section O4Classification

lemma finrank_map_lieEquiv {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℂ L₁]
    [LieRing L₂] [LieAlgebra ℂ L₂] (e : L₁ ≃ₗ⁅ℂ⁆ L₂) (H : LieSubalgebra ℂ L₁) :
    Module.finrank ℂ (H.map e.toLieHom) = Module.finrank ℂ H := by
  let eqv : H ≃ₗ[ℂ] (H.map e.toLieHom) :=
    { toFun := fun x => ⟨e x.1, x.1, x.2, rfl⟩
      invFun := fun y => ⟨e.symm y.1, by
        rcases y.2 with ⟨x, hx, hxy⟩
        have h1 : e.symm y.1 = x := e.symm_apply_eq.mpr hxy.symm
        rwa [h1]⟩
      left_inv := fun x => by ext1; exact e.symm_apply_apply x.1
      right_inv := fun y => by ext1; exact e.apply_symm_apply y.1
      map_add' := fun x y => by ext1; exact e.map_add x.1 y.1
      map_smul' := fun c x => by ext1; exact e.map_smul c x.1 }
  exact eqv.symm.finrank_eq

/-- Product of two Lie subalgebras as a Lie subalgebra of the product Lie algebra. -/
def lieProd {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℂ L₁]
    [LieRing L₂] [LieAlgebra ℂ L₂] (A : LieSubalgebra ℂ L₁) (B : LieSubalgebra ℂ L₂) :
    LieSubalgebra ℂ (L₁ × L₂) where
  toSubmodule := A.toSubmodule.prod B.toSubmodule
  lie_mem' := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨ha₁, hb₁⟩ ⟨ha₂, hb₂⟩
    exact ⟨A.lie_mem ha₁ ha₂, B.lie_mem hb₁ hb₂⟩

@[simp]
lemma mem_lieProd {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℂ L₁]
    [LieRing L₂] [LieAlgebra ℂ L₂] (A : LieSubalgebra ℂ L₁) (B : LieSubalgebra ℂ L₂)
    (p : L₁ × L₂) : p ∈ lieProd A B ↔ p.1 ∈ A ∧ p.2 ∈ B := Iff.rfl

lemma finrank_lie_prod {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℂ L₁]
    [LieRing L₂] [LieAlgebra ℂ L₂] [Module.Finite ℂ L₁] [Module.Finite ℂ L₂]
    (A : LieSubalgebra ℂ L₁) (B : LieSubalgebra ℂ L₂) :
    Module.finrank ℂ (lieProd A B) = Module.finrank ℂ A + Module.finrank ℂ B := by
  let eqv : (A × B) ≃ₗ[ℂ] (lieProd A B) :=
    { toFun := fun p => ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
      invFun := fun p => (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [← eqv.finrank_eq, Module.finrank_prod]

lemma lieSubalgebra_eq_of_le_of_finrank_eq {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [Module.Finite ℂ L] {A B : LieSubalgebra ℂ L} (hle : A ≤ B)
    (hfin : Module.finrank ℂ A = Module.finrank ℂ B) : A = B := by
  have hsub : A.toSubmodule = B.toSubmodule :=
    Submodule.eq_of_le_of_finrank_eq (show A.toSubmodule ≤ B.toSubmodule from hle) hfin
  ext x
  exact iff_of_eq (congrArg (fun M : Submodule ℂ L => x ∈ M) hsub)

lemma lieSubalgebra_eq_top_of_finrank_eq {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [Module.Finite ℂ L] {A : LieSubalgebra ℂ L}
    (hfin : Module.finrank ℂ A = Module.finrank ℂ L) : A = ⊤ := by
  refine lieSubalgebra_eq_of_le_of_finrank_eq le_top ?_
  change Module.finrank ℂ A.toSubmodule = Module.finrank ℂ (⊤ : Submodule ℂ L)
  rw [finrank_top]
  exact hfin

def inlO3 : o 3 →ₗ⁅ℂ⁆ (o 3 × o 3) where
  toFun a := (a, 0)
  map_add' _ _ := by ext1 <;> simp
  map_smul' _ _ := by ext1 <;> simp
  map_lie' := by intro _ _; ext1 <;> simp

def inrO3 : o 3 →ₗ⁅ℂ⁆ (o 3 × o 3) where
  toFun b := (0, b)
  map_add' _ _ := by ext1 <;> simp
  map_smul' _ _ := by ext1 <;> simp
  map_lie' := by intro _ _; ext1 <;> simp

def fstO3 : (o 3 × o 3) →ₗ⁅ℂ⁆ o 3 where
  toFun p := p.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

def sndO3 : (o 3 × o 3) →ₗ⁅ℂ⁆ o 3 where
  toFun p := p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

lemma prod_lieSpan_eq (S₁ S₂ : Set (o 3)) :
    lieProd (LieSubalgebra.lieSpan ℂ (o 3) S₁) (LieSubalgebra.lieSpan ℂ (o 3) S₂) =
      LieSubalgebra.lieSpan ℂ (o 3 × o 3) (inlO3 '' S₁ ∪ inrO3 '' S₂) := by
  let R := LieSubalgebra.lieSpan ℂ (o 3 × o 3) (inlO3 '' S₁ ∪ inrO3 '' S₂)
  refine le_antisymm ?_ ?_
  · have h1 : LieSubalgebra.lieSpan ℂ (o 3) S₁ ≤ R.comap inlO3 := by
      rw [LieSubalgebra.lieSpan_le]
      intro a ha
      exact LieSubalgebra.subset_lieSpan (Or.inl ⟨a, ha, rfl⟩)
    have h2 : LieSubalgebra.lieSpan ℂ (o 3) S₂ ≤ R.comap inrO3 := by
      rw [LieSubalgebra.lieSpan_le]
      intro b hb
      exact LieSubalgebra.subset_lieSpan (Or.inr ⟨b, hb, rfl⟩)
    intro p hp
    have hp1 : (p.1, (0 : o 3)) ∈ R := h1 hp.1
    have hp2 : ((0 : o 3), p.2) ∈ R := h2 hp.2
    have hsum : (p.1, (0 : o 3)) + ((0 : o 3), p.2) = p := by ext1 <;> simp
    rw [← hsum]
    exact R.add_mem hp1 hp2
  · rw [LieSubalgebra.lieSpan_le]
    rintro p (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact ⟨LieSubalgebra.subset_lieSpan ha, (LieSubalgebra.lieSpan ℂ (o 3) S₂).zero_mem⟩
    · exact ⟨(LieSubalgebra.lieSpan ℂ (o 3) S₁).zero_mem, LieSubalgebra.subset_lieSpan hb⟩

lemma lieSpan_b123_eq_top :
    LieSubalgebra.lieSpan ℂ (o 3) {hatMat b1, hatMat b2, hatMat b3} = ⊤ := by
  rw [eq_top_iff]
  intro A _
  let u := unhat A
  have hA : A = u 0 • hatMat b1 + u 1 • hatMat b2 + u 2 • hatMat b3 := by
    nth_rw 1 [← hatMat_unhat A]
    rw [← hatMat_smul, ← hatMat_smul, ← hatMat_smul, ← hatMat_add, ← hatMat_add]
    congr 1; ext i; fin_cases i <;> simp [b1, b2, b3, u]
  rw [hA]
  refine LieSubalgebra.add_mem _ (LieSubalgebra.add_mem _ ?_ ?_) ?_
  · exact LieSubalgebra.smul_mem _ _
      (LieSubalgebra.subset_lieSpan (s := {hatMat b1, hatMat b2, hatMat b3}) (by simp))
  · exact LieSubalgebra.smul_mem _ _
      (LieSubalgebra.subset_lieSpan (s := {hatMat b1, hatMat b2, hatMat b3}) (by simp))
  · exact LieSubalgebra.smul_mem _ _
      (LieSubalgebra.subset_lieSpan (s := {hatMat b1, hatMat b2, hatMat b3}) (by simp))

lemma mem_lieSpan_singleton_iff {L : Type*} [LieRing L] [LieAlgebra ℂ L] (x y : L) :
    y ∈ LieSubalgebra.lieSpan ℂ L {x} ↔ ∃ c : ℂ, y = c • x := by
  let S : LieSubalgebra ℂ L :=
    { toSubmodule := Submodule.span ℂ {x}
      lie_mem' := by
        intro a b ha hb
        change a ∈ Submodule.span ℂ {x} at ha
        change b ∈ Submodule.span ℂ {x} at hb
        rw [Submodule.mem_span_singleton] at ha hb
        rcases ha with ⟨ca, rfl⟩
        rcases hb with ⟨cb, rfl⟩
        rw [lie_smul, smul_lie, lie_self, smul_zero, smul_zero]
        exact Submodule.zero_mem _ }
  have hS : LieSubalgebra.lieSpan ℂ L {x} = S := by
    refine le_antisymm ?_ ?_
    · rw [LieSubalgebra.lieSpan_le]
      intro z hz
      simp only [Set.mem_singleton_iff] at hz
      subst hz
      exact Submodule.subset_span (Set.mem_singleton z)
    · intro z hz
      change z ∈ Submodule.span ℂ {x} at hz
      rw [Submodule.mem_span_singleton] at hz
      rcases hz with ⟨c, rfl⟩
      exact LieSubalgebra.smul_mem _ _ (LieSubalgebra.subset_lieSpan (Set.mem_singleton x))
  rw [hS]
  change y ∈ Submodule.span ℂ {x} ↔ ∃ c : ℂ, y = c • x
  rw [Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩

lemma finrank_lieSpan_singleton {L : Type*} [LieRing L] [LieAlgebra ℂ L] (x : L) (hx : x ≠ 0) :
    Module.finrank ℂ (LieSubalgebra.lieSpan ℂ L {x}) = 1 := by
  have hsub : (LieSubalgebra.lieSpan ℂ L {x}).toSubmodule = Submodule.span ℂ {x} := by
    ext y
    rw [LieSubalgebra.mem_toSubmodule, mem_lieSpan_singleton_iff, Submodule.mem_span_singleton]
    exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩
  change Module.finrank ℂ (LieSubalgebra.lieSpan ℂ L {x}).toSubmodule = 1
  rw [hsub]
  exact finrank_span_singleton hx

lemma one_dim_o3_eq_lieSpan (L : LieSubalgebra ℂ (o 3)) (hL : Module.finrank ℂ L = 1) :
    ∃ u : Fin 3 → ℂ, u ≠ 0 ∧ L = LieSubalgebra.lieSpan ℂ (o 3) {hatMat u} := by
  have hex : ∃ x : o 3, x ∈ L ∧ x ≠ 0 := by
    by_contra hnot; push Not at hnot
    have hbot : L = ⊥ := by
      ext x; simp only [LieSubalgebra.mem_bot]
      exact ⟨fun hx => hnot x hx, fun hx => hx ▸ L.zero_mem⟩
    rw [hbot] at hL
    change Module.finrank ℂ (⊥ : LieSubalgebra ℂ (o 3)).toSubmodule = 1 at hL
    simp at hL
  obtain ⟨x, hxL, hx0⟩ := hex
  let u := unhat x
  have hu0 : u ≠ 0 := fun h => hx0 (by dsimp [u] at h; rw [← hatMat_unhat x, h, hatMat_zero])
  refine ⟨u, hu0, ?_⟩
  refine (lieSubalgebra_eq_of_le_of_finrank_eq ?_ ?_).symm
  · rw [LieSubalgebra.lieSpan_le]
    intro y hy
    simp only [Set.mem_singleton_iff] at hy
    subst hy
    rwa [hatMat_unhat]
  · rw [finrank_lieSpan_singleton (hatMat u) (by rwa [hatMat_unhat]), hL]

lemma borel_cross_hn : cross hVec nVec = -nVec := by
  ext i; fin_cases i <;> simp [cross, hVec, nVec]

lemma borel_cross_he : cross hVec epVec = epVec := by
  ext i; fin_cases i
  · simp [cross, hVec, epVec]
  · simp [cross, hVec, epVec]
    calc
      -(Complex.I * (Complex.I / 2)) = -(Complex.I ^ 2) / 2 := by ring
      _ = 2⁻¹ := by rw [Complex.I_sq]; norm_num
  · simp [cross, hVec, epVec]; ring

lemma borel_cross_ne : cross nVec epVec = hVec := by
  ext i; fin_cases i
  · simp [cross, nVec, epVec, hVec]; ring
  · simp [cross, nVec, epVec, hVec]
  · simp [cross, nVec, epVec, hVec]

lemma mem_borel0_iff (A : o 3) :
    A ∈ LieSubalgebra.lieSpan ℂ (o 3) {hatMat hVec, hatMat nVec} ↔
      ∃ a b : ℂ, A = a • hatMat hVec + b • hatMat nVec := by
  let S : LieSubalgebra ℂ (o 3) :=
    { toSubmodule := Submodule.span ℂ {hatMat hVec, hatMat nVec}
      lie_mem' := by
        intro x y hx hy
        change x ∈ Submodule.span ℂ {hatMat hVec, hatMat nVec} at hx
        change y ∈ Submodule.span ℂ {hatMat hVec, hatMat nVec} at hy
        rw [Submodule.mem_span_pair] at hx hy
        rcases hx with ⟨a₁, b₁, rfl⟩
        rcases hy with ⟨a₂, b₂, rfl⟩
        have hlie : ⁅a₁ • hatMat hVec + b₁ • hatMat nVec, a₂ • hatMat hVec + b₂ • hatMat nVec⁆ =
            (0 : ℂ) • hatMat hVec + (-(a₁ * b₂) + b₁ * a₂) • hatMat nVec := by
          rw [add_lie, lie_add, lie_add, smul_lie, lie_smul, lie_smul, smul_lie, smul_lie,
            lie_smul, smul_lie, lie_smul, lie_self, lie_self, hatMat_lie, borel_cross_hn,
            hatMat_neg, ← lie_skew (hatMat nVec) (hatMat hVec), hatMat_lie, borel_cross_hn,
            hatMat_neg]
          module
        rw [hlie]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))) }
  have hS : LieSubalgebra.lieSpan ℂ (o 3) {hatMat hVec, hatMat nVec} = S := by
    refine le_antisymm ?_ ?_
    · rw [LieSubalgebra.lieSpan_le]
      rintro z (rfl | rfl)
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
    · intro z hz
      change z ∈ Submodule.span ℂ {hatMat hVec, hatMat nVec} at hz
      rw [Submodule.mem_span_pair] at hz
      rcases hz with ⟨a, b, rfl⟩
      exact LieSubalgebra.add_mem _
        (LieSubalgebra.smul_mem _ _
          (LieSubalgebra.subset_lieSpan (s := {hatMat hVec, hatMat nVec}) (Or.inl rfl)))
        (LieSubalgebra.smul_mem _ _
          (LieSubalgebra.subset_lieSpan (s := {hatMat hVec, hatMat nVec}) (Or.inr rfl)))
  rw [hS]
  change A ∈ Submodule.span ℂ {hatMat hVec, hatMat nVec} ↔ _
  rw [Submodule.mem_span_pair]
  exact ⟨fun ⟨a, b, hab⟩ => ⟨a, b, hab.symm⟩, fun ⟨a, b, hab⟩ => ⟨a, b, hab.symm⟩⟩

lemma finrank_borel0 :
    Module.finrank ℂ (LieSubalgebra.lieSpan ℂ (o 3) {hatMat hVec, hatMat nVec}) = 2 := by
  have hsub : (LieSubalgebra.lieSpan ℂ (o 3) {hatMat hVec, hatMat nVec}).toSubmodule =
      Submodule.span ℂ (Set.range ![hatMat hVec, hatMat nVec]) := by
    ext A
    rw [LieSubalgebra.mem_toSubmodule, mem_borel0_iff]
    have hset : Set.range ![hatMat hVec, hatMat nVec] = {hatMat hVec, hatMat nVec} := by
      ext x; simp; tauto
    rw [hset, Submodule.mem_span_pair]
    exact ⟨fun ⟨a, b, hab⟩ => ⟨a, b, hab.symm⟩, fun ⟨a, b, hab⟩ => ⟨a, b, hab.symm⟩⟩
  change Module.finrank ℂ (LieSubalgebra.lieSpan ℂ (o 3) {hatMat hVec, hatMat nVec}).toSubmodule = 2
  rw [hsub]
  have hli : LinearIndependent ℂ ![hatMat hVec, hatMat nVec] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    have hu : g 0 • hVec + g 1 • nVec = 0 := by
      have h1 : unhat (g 0 • hatMat hVec + g 1 • hatMat nVec) = g 0 • hVec + g 1 • nVec := by
        rw [← hatMat_smul, ← hatMat_smul, ← hatMat_add, unhat_hatMat]
      have h2 := congrArg unhat hg
      rw [h1] at h2
      simpa [show unhat (0 : o 3) = 0 from by ext k; fin_cases k <;> rfl] using h2
    have h0 := congrFun hu 0
    have h1 := congrFun hu 1
    simp only [hVec, nVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      mul_zero, add_zero, zero_add, mul_one] at h0 h1
    have hg0 : g 0 = 0 := (mul_eq_zero.mp h0).resolve_right (neg_ne_zero.mpr Complex.I_ne_zero)
    intro i; fin_cases i <;> assumption
  rw [finrank_span_eq_card hli, Fintype.card_fin]

lemma canonO4_eq_phi4_map (i : Fin 3) :
    (i = 0 → canonO4 0 =
      (lieProd (⊤ : LieSubalgebra ℂ (o 3))
        (LieSubalgebra.lieSpan ℂ (o 3) {hatMat b1})).map phi4Equiv.toLieHom) ∧
    (i = 1 → canonO4 1 =
      (lieProd (⊤ : LieSubalgebra ℂ (o 3))
        (LieSubalgebra.lieSpan ℂ (o 3) {hatMat nVec})).map phi4Equiv.toLieHom) ∧
    (i = 2 → canonO4 2 =
      (lieProd (LieSubalgebra.lieSpan ℂ (o 3) {hatMat hVec, hatMat nVec})
        (LieSubalgebra.lieSpan ℂ (o 3) {hatMat hVec, hatMat nVec})).map phi4Equiv.toLieHom) := by
  have hphi : ∀ u v : Fin 3 → ℂ,
      phi4Equiv (inlO3 (hatMat u)) = phi4Mat u 0 ∧
      phi4Equiv (inrO3 (hatMat v)) = phi4Mat 0 v := fun u v =>
    ⟨by change phi4Mat (unhat (hatMat u)) (unhat 0) = phi4Mat u 0
        rw [unhat_hatMat]
        have hz : unhat 0 = 0 := by ext k; fin_cases k <;> rfl
        rw [hz],
     by change phi4Mat (unhat 0) (unhat (hatMat v)) = phi4Mat 0 v
        rw [unhat_hatMat]
        have hz : unhat 0 = 0 := by ext k; fin_cases k <;> rfl
        rw [hz]⟩
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
  · dsimp [canonO4]
    rw [← lieSpan_b123_eq_top, prod_lieSpan_eq, LieSubalgebra.map_lieSpan]
    congr 1
    ext A
    simp only [Set.mem_image, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      LieEquiv.coe_toLieHom]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · refine ⟨inlO3 (hatMat b1), Or.inl ⟨hatMat b1, Or.inl rfl, rfl⟩, ?_⟩
        rw [(hphi b1 0).1, b1_vec_eq]; rfl
      · refine ⟨inlO3 (hatMat b2), Or.inl ⟨hatMat b2, Or.inr (Or.inl rfl), rfl⟩, ?_⟩
        rw [(hphi b2 0).1, b2_vec_eq]; rfl
      · refine ⟨inlO3 (hatMat b3), Or.inl ⟨hatMat b3, Or.inr (Or.inr rfl), rfl⟩, ?_⟩
        rw [(hphi b3 0).1, b3_vec_eq]; rfl
      · refine ⟨inrO3 (hatMat b1), Or.inr ⟨hatMat b1, rfl, rfl⟩, ?_⟩
        rw [(hphi 0 b1).2, b1_vec_eq]; rfl
    · rintro ⟨p, (⟨a, (rfl | rfl | rfl), rfl⟩ | ⟨b, rfl, rfl⟩), rfl⟩
      · left; rw [(hphi b1 0).1, b1_vec_eq]; rfl
      · right; left; rw [(hphi b2 0).1, b2_vec_eq]; rfl
      · right; right; left; rw [(hphi b3 0).1, b3_vec_eq]; rfl
      · right; right; right; rw [(hphi 0 b1).2, b1_vec_eq]; rfl
  · dsimp [canonO4]
    rw [← lieSpan_b123_eq_top, prod_lieSpan_eq, LieSubalgebra.map_lieSpan]
    congr 1
    ext A
    simp only [Set.mem_image, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      LieEquiv.coe_toLieHom]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · refine ⟨inlO3 (hatMat b1), Or.inl ⟨hatMat b1, Or.inl rfl, rfl⟩, ?_⟩
        rw [(hphi b1 0).1, b1_vec_eq]; rfl
      · refine ⟨inlO3 (hatMat b2), Or.inl ⟨hatMat b2, Or.inr (Or.inl rfl), rfl⟩, ?_⟩
        rw [(hphi b2 0).1, b2_vec_eq]; rfl
      · refine ⟨inlO3 (hatMat b3), Or.inl ⟨hatMat b3, Or.inr (Or.inr rfl), rfl⟩, ?_⟩
        rw [(hphi b3 0).1, b3_vec_eq]; rfl
      · refine ⟨inrO3 (hatMat nVec), Or.inr ⟨hatMat nVec, rfl, rfl⟩, ?_⟩
        rw [(hphi 0 nVec).2, nVec_eq]; rfl
    · rintro ⟨p, (⟨a, (rfl | rfl | rfl), rfl⟩ | ⟨b, rfl, rfl⟩), rfl⟩
      · left; rw [(hphi b1 0).1, b1_vec_eq]; rfl
      · right; left; rw [(hphi b2 0).1, b2_vec_eq]; rfl
      · right; right; left; rw [(hphi b3 0).1, b3_vec_eq]; rfl
      · right; right; right; rw [(hphi 0 nVec).2, nVec_eq]; rfl
  · dsimp [canonO4]
    rw [prod_lieSpan_eq, LieSubalgebra.map_lieSpan]
    congr 1
    ext A
    simp only [Set.mem_image, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      LieEquiv.coe_toLieHom]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · refine ⟨inlO3 (hatMat hVec), Or.inl ⟨hatMat hVec, Or.inl rfl, rfl⟩, ?_⟩
        rw [(hphi hVec 0).1, hVec_eq]; rfl
      · refine ⟨inlO3 (hatMat nVec), Or.inl ⟨hatMat nVec, Or.inr rfl, rfl⟩, ?_⟩
        rw [(hphi nVec 0).1, nVec_eq]; rfl
      · refine ⟨inrO3 (hatMat hVec), Or.inr ⟨hatMat hVec, Or.inl rfl, rfl⟩, ?_⟩
        rw [(hphi 0 hVec).2, hVec_eq]; rfl
      · refine ⟨inrO3 (hatMat nVec), Or.inr ⟨hatMat nVec, Or.inr rfl, rfl⟩, ?_⟩
        rw [(hphi 0 nVec).2, nVec_eq]; rfl
    · rintro ⟨p, (⟨a, (rfl | rfl), rfl⟩ | ⟨b, (rfl | rfl), rfl⟩), rfl⟩
      · left; rw [(hphi hVec 0).1, hVec_eq]; rfl
      · right; left; rw [(hphi nVec 0).1, nVec_eq]; rfl
      · right; right; left; rw [(hphi 0 hVec).2, hVec_eq]; rfl
      · right; right; right; rw [(hphi 0 nVec).2, nVec_eq]; rfl

lemma finrank_canonO4 (i : Fin 3) : Module.finrank ℂ (canonO4 i) = 4 := by
  fin_cases i
  · change Module.finrank ℂ (canonO4 0) = 4
    rw [(canonO4_eq_phi4_map 0).1 rfl, finrank_map_lieEquiv, finrank_lie_prod]
    have htop : Module.finrank ℂ (⊤ : LieSubalgebra ℂ (o 3)) = 3 := by
      change Module.finrank ℂ (⊤ : Submodule ℂ (o 3)) = 3
      rw [finrank_top, finrank_o3]
    have hb1_ne : hatMat b1 ≠ 0 := fun h => by
      have h0 : unhat (0 : o 3) = 0 := by ext k; fin_cases k <;> rfl
      have := congrArg unhat h
      rw [unhat_hatMat, h0] at this
      have := congrFun this 0
      simp [b1] at this
    rw [htop, finrank_lieSpan_singleton _ hb1_ne]
  · change Module.finrank ℂ (canonO4 1) = 4
    rw [(canonO4_eq_phi4_map 1).2.1 rfl, finrank_map_lieEquiv, finrank_lie_prod]
    have htop : Module.finrank ℂ (⊤ : LieSubalgebra ℂ (o 3)) = 3 := by
      change Module.finrank ℂ (⊤ : Submodule ℂ (o 3)) = 3
      rw [finrank_top, finrank_o3]
    have hn_ne : hatMat nVec ≠ 0 := fun h => by
      have h0 : unhat (0 : o 3) = 0 := by ext k; fin_cases k <;> rfl
      have := congrArg unhat h
      rw [unhat_hatMat, h0] at this
      have := congrFun this 1
      simp [nVec] at this
    rw [htop, finrank_lieSpan_singleton _ hn_ne]
  · change Module.finrank ℂ (canonO4 2) = 4
    rw [(canonO4_eq_phi4_map 2).2.2 rfl, finrank_map_lieEquiv, finrank_lie_prod, finrank_borel0]

lemma o3_prod_classify (H : LieSubalgebra ℂ (o 3 × o 3)) (hH : Module.finrank ℂ H = 4) :
    (∃ L₁ : LieSubalgebra ℂ (o 3), Module.finrank ℂ L₁ = 1 ∧
      H = lieProd (⊤ : LieSubalgebra ℂ (o 3)) L₁) ∨
    (∃ L₁ : LieSubalgebra ℂ (o 3), Module.finrank ℂ L₁ = 1 ∧
      H = lieProd L₁ (⊤ : LieSubalgebra ℂ (o 3))) ∨
    (∃ B₁ B₂ : LieSubalgebra ℂ (o 3), Module.finrank ℂ B₁ = 2 ∧ Module.finrank ℂ B₂ = 2 ∧
      H = lieProd B₁ B₂) := by
  let I₁ : LieSubalgebra ℂ (o 3) := H.map fstO3
  let I₂ : LieSubalgebra ℂ (o 3) := H.map sndO3
  let K₁ : LieSubalgebra ℂ (o 3) := H.comap inlO3
  let K₂ : LieSubalgebra ℂ (o 3) := H.comap inrO3
  have hr1 : Module.finrank ℂ I₁ + Module.finrank ℂ K₂ = 4 := by
    let f : H →ₗ[ℂ] o 3 :=
      { toFun := fun x => x.1.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hker : Module.finrank ℂ (LinearMap.ker f) = Module.finrank ℂ K₂ := by
      let eqv : LinearMap.ker f ≃ₗ[ℂ] K₂ :=
        { toFun := fun x => ⟨x.1.1.2, by
            have hx : x.1.1.1 = 0 := x.2
            have hmem : ((0 : o 3), x.1.1.2) = x.1.1 := by ext1 <;> [exact hx.symm; rfl]
            change inrO3 x.1.1.2 ∈ H
            rw [show inrO3 x.1.1.2 = x.1.1 from hmem]
            exact x.1.2⟩
          invFun := fun b => ⟨⟨(0, b.1), b.2⟩, rfl⟩
          left_inv := fun x => by
            ext1; ext1; ext1
            · exact (x.2 : x.1.1.1 = 0).symm
            · rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact eqv.finrank_eq
    have hrg : Module.finrank ℂ (LinearMap.range f) = Module.finrank ℂ I₁ := by
      let eqv : LinearMap.range f ≃ₗ[ℂ] I₁ :=
        { toFun := fun y => ⟨y.1, by
            rcases y.2 with ⟨x, hxy⟩
            exact ⟨x.1, x.2, hxy⟩⟩
          invFun := fun y => ⟨y.1, by
            rcases y.2 with ⟨x, hx, hxy⟩
            exact ⟨⟨x, hx⟩, hxy⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact eqv.finrank_eq
    have hsum := LinearMap.finrank_range_add_finrank_ker f
    rw [hrg, hker, hH] at hsum
    exact hsum
  have hr2 : Module.finrank ℂ I₂ + Module.finrank ℂ K₁ = 4 := by
    let f : H →ₗ[ℂ] o 3 :=
      { toFun := fun x => x.1.2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hker : Module.finrank ℂ (LinearMap.ker f) = Module.finrank ℂ K₁ := by
      let eqv : LinearMap.ker f ≃ₗ[ℂ] K₁ :=
        { toFun := fun x => ⟨x.1.1.1, by
            have hx : x.1.1.2 = 0 := x.2
            have hmem : (x.1.1.1, (0 : o 3)) = x.1.1 := by ext1 <;> [rfl; exact hx.symm]
            change inlO3 x.1.1.1 ∈ H
            rw [show inlO3 x.1.1.1 = x.1.1 from hmem]
            exact x.1.2⟩
          invFun := fun a => ⟨⟨(a.1, 0), a.2⟩, rfl⟩
          left_inv := fun x => by
            ext1; ext1; ext1
            · rfl
            · exact (x.2 : x.1.1.2 = 0).symm
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact eqv.finrank_eq
    have hrg : Module.finrank ℂ (LinearMap.range f) = Module.finrank ℂ I₂ := by
      let eqv : LinearMap.range f ≃ₗ[ℂ] I₂ :=
        { toFun := fun y => ⟨y.1, by
            rcases y.2 with ⟨x, hxy⟩
            exact ⟨x.1, x.2, hxy⟩⟩
          invFun := fun y => ⟨y.1, by
            rcases y.2 with ⟨x, hx, hxy⟩
            exact ⟨⟨x, hx⟩, hxy⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact eqv.finrank_eq
    have hsum := LinearMap.finrank_range_add_finrank_ker f
    rw [hrg, hker, hH] at hsum
    exact hsum
  have hK1_le : K₁ ≤ I₁ := fun a ha => ⟨(a, 0), ha, rfl⟩
  have hK2_le : K₂ ≤ I₂ := fun b hb => ⟨(0, b), hb, rfl⟩
  have hI1_le : Module.finrank ℂ I₁ ≤ 3 := by
    change Module.finrank ℂ I₁.toSubmodule ≤ 3
    simpa [finrank_o3] using Submodule.finrank_le I₁.toSubmodule
  have hI2_le : Module.finrank ℂ I₂ ≤ 3 := by
    change Module.finrank ℂ I₂.toSubmodule ≤ 3
    simpa [finrank_o3] using Submodule.finrank_le I₂.toSubmodule
  by_cases hI1_3 : Module.finrank ℂ I₁ = 3
  · left
    have hI1_top : I₁ = ⊤ := lieSubalgebra_eq_top_of_finrank_eq (by rw [hI1_3, finrank_o3])
    have hK2_1 : Module.finrank ℂ K₂ = 1 := by omega
    have hK1_pos : 1 ≤ Module.finrank ℂ K₁ := by omega
    let K1Id : LieIdeal ℂ (o 3) :=
      { toSubmodule := K₁.toSubmodule
        lie_mem := by
          intro a k hk
          have ha : a ∈ I₁ := hI1_top ▸ trivial
          rcases ha with ⟨⟨a', b'⟩, hab, rfl⟩
          have hmem : ⁅(a', b'), (k, (0 : o 3))⁆ ∈ H := H.lie_mem hab hk
          change inlO3 ⁅a', k⁆ ∈ H
          simpa [inlO3] using hmem }
    have hK1_ne : K1Id ≠ ⊥ := by
      intro hbot
      have h0 : Module.finrank ℂ K₁ = 0 := by
        change Module.finrank ℂ K1Id.toSubmodule = 0
        rw [hbot]; simp
      omega
    have hK1_top : K₁ = ⊤ := by
      rcases o3_simple K1Id with hbot | htop
      · exact absurd hbot hK1_ne
      · ext x; exact iff_of_eq (congrArg (fun M : LieIdeal ℂ (o 3) => x ∈ M) htop)
    refine ⟨K₂, hK2_1, ?_⟩
    ext ⟨a, b⟩
    simp only [mem_lieProd, LieSubalgebra.mem_top, true_and]
    constructor
    · intro hab
      have ha : (a, (0 : o 3)) ∈ H := by change a ∈ K₁; rw [hK1_top]; trivial
      have hsub : (a, b) - (a, (0 : o 3)) ∈ H := H.sub_mem hab ha
      change inrO3 b ∈ H
      simpa [inrO3] using hsub
    · intro hb
      have ha : (a, (0 : o 3)) ∈ H := by change a ∈ K₁; rw [hK1_top]; trivial
      have hadd : (a, (0 : o 3)) + ((0 : o 3), b) ∈ H := H.add_mem ha hb
      simpa using hadd
  · by_cases hI2_3 : Module.finrank ℂ I₂ = 3
    · right; left
      have hI2_top : I₂ = ⊤ := lieSubalgebra_eq_top_of_finrank_eq (by rw [hI2_3, finrank_o3])
      have hK1_1 : Module.finrank ℂ K₁ = 1 := by omega
      have hK2_pos : 1 ≤ Module.finrank ℂ K₂ := by omega
      let K2Id : LieIdeal ℂ (o 3) :=
        { toSubmodule := K₂.toSubmodule
          lie_mem := by
            intro b k hk
            have hb : b ∈ I₂ := hI2_top ▸ trivial
            rcases hb with ⟨⟨a', b'⟩, hab, rfl⟩
            have hmem : ⁅(a', b'), ((0 : o 3), k)⁆ ∈ H := H.lie_mem hab hk
            change inrO3 ⁅b', k⁆ ∈ H
            simpa [inrO3] using hmem }
      have hK2_ne : K2Id ≠ ⊥ := by
        intro hbot
        have h0 : Module.finrank ℂ K₂ = 0 := by
          change Module.finrank ℂ K2Id.toSubmodule = 0
          rw [hbot]; simp
        omega
      have hK2_top : K₂ = ⊤ := by
        rcases o3_simple K2Id with hbot | htop
        · exact absurd hbot hK2_ne
        · ext x; exact iff_of_eq (congrArg (fun M : LieIdeal ℂ (o 3) => x ∈ M) htop)
      refine ⟨K₁, hK1_1, ?_⟩
      ext ⟨a, b⟩
      simp only [mem_lieProd, LieSubalgebra.mem_top, and_true]
      constructor
      · intro hab
        have hb : ((0 : o 3), b) ∈ H := by change b ∈ K₂; rw [hK2_top]; trivial
        have hsub : (a, b) - ((0 : o 3), b) ∈ H := H.sub_mem hab hb
        change inlO3 a ∈ H
        simpa [inlO3] using hsub
      · intro ha
        have hb : ((0 : o 3), b) ∈ H := by change b ∈ K₂; rw [hK2_top]; trivial
        have hadd : (a, (0 : o 3)) + ((0 : o 3), b) ∈ H := H.add_mem ha hb
        simpa using hadd
    · right; right
      have hK1_le_fin : Module.finrank ℂ K₁ ≤ Module.finrank ℂ I₁ :=
        Submodule.finrank_mono (show K₁.toSubmodule ≤ I₁.toSubmodule from hK1_le)
      have hK2_le_fin : Module.finrank ℂ K₂ ≤ Module.finrank ℂ I₂ :=
        Submodule.finrank_mono (show K₂.toSubmodule ≤ I₂.toSubmodule from hK2_le)
      have hI1_2 : Module.finrank ℂ I₁ = 2 := by omega
      have hI2_2 : Module.finrank ℂ I₂ = 2 := by omega
      have hK1_2 : Module.finrank ℂ K₁ = 2 := by omega
      have hK2_2 : Module.finrank ℂ K₂ = 2 := by omega
      have hK1_eq : K₁ = I₁ := lieSubalgebra_eq_of_le_of_finrank_eq hK1_le (by omega)
      have hK2_eq : K₂ = I₂ := lieSubalgebra_eq_of_le_of_finrank_eq hK2_le (by omega)
      refine ⟨I₁, I₂, hI1_2, hI2_2, ?_⟩
      ext ⟨a, b⟩
      simp only [mem_lieProd]
      constructor
      · intro hab
        exact ⟨⟨(a, b), hab, rfl⟩, ⟨(a, b), hab, rfl⟩⟩
      · rintro ⟨ha, hb⟩
        rw [← hK1_eq] at ha
        rw [← hK2_eq] at hb
        have hadd : (a, (0 : o 3)) + ((0 : o 3), b) ∈ H := H.add_mem ha hb
        simpa using hadd

lemma map_o4_pair (P₁ P₂ : Matrix (Fin 3) (Fin 3) ℂ) (hP₁ : P₁ᵀ * P₁ = 1) (hd₁ : P₁.det = 1)
    (hP₂ : P₂ᵀ * P₂ = 1) (hd₂ : P₂.det = 1) (A B : LieSubalgebra ℂ (o 3)) :
    ∃ (Q : Matrix (Fin 4) (Fin 4) ℂ) (hQ : Qᵀ * Q = 1),
      (lieProd (A.map (conjO P₁ hP₁).toLieHom) (B.map (conjO P₂ hP₂).toLieHom)).map
        phi4Equiv.toLieHom =
      ((lieProd A B).map phi4Equiv.toLieHom).map (conjO Q hQ).toLieHom := by
  obtain ⟨Q, hQ, hQphi⟩ := exists_o4_of_so3_pair P₁ P₂ hP₁ hd₁ hP₂ hd₂
  refine ⟨Q, hQ, ?_⟩
  have hact : ∀ a b : o 3,
      conjO Q hQ (phi4Equiv (a, b)) = phi4Equiv (conjO P₁ hP₁ a, conjO P₂ hP₂ b) := by
    intro a b
    change conjO Q hQ (phi4Mat (unhat a) (unhat b)) =
      phi4Mat (unhat (conjO P₁ hP₁ a)) (unhat (conjO P₂ hP₂ b))
    rw [hQphi]
    have ha : unhat (conjO P₁ hP₁ a) = P₁ *ᵥ unhat a := by
      nth_rw 1 [← hatMat_unhat a]
      rw [conjO_hatMat, hd₁, one_smul, unhat_hatMat]
    have hb : unhat (conjO P₂ hP₂ b) = P₂ *ᵥ unhat b := by
      nth_rw 1 [← hatMat_unhat b]
      rw [conjO_hatMat, hd₂, one_smul, unhat_hatMat]
    rw [ha, hb]
  ext M
  simp only [LieSubalgebra.mem_map, mem_lieProd, LieEquiv.coe_toLieHom]
  constructor
  · rintro ⟨⟨a', b'⟩, ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, rfl⟩
    refine ⟨phi4Equiv (a, b), ⟨(a, b), ⟨ha, hb⟩, rfl⟩, hact a b⟩
  · rintro ⟨N, ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩, rfl⟩
    refine ⟨(conjO P₁ hP₁ a, conjO P₂ hP₂ b), ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, (hact a b).symm⟩

lemma canonO4_existence (H : LieSubalgebra ℂ (o 4)) (hH : Module.finrank ℂ H = 4) :
    ∃ i : Fin 3, ∃ (P : Matrix (Fin 4) (Fin 4) ℂ) (hP : Pᵀ * P = 1),
      H = (canonO4 i).map (conjO P hP).toLieHom := by
  let H' : LieSubalgebra ℂ (o 3 × o 3) := H.map phi4Equiv.symm.toLieHom
  have hH' : Module.finrank ℂ H' = 4 := by
    rw [finrank_map_lieEquiv, hH]
  have hH_eq : H = H'.map phi4Equiv.toLieHom := by
    ext A
    simp only [H', LieSubalgebra.mem_map, LieEquiv.coe_toLieHom]
    exact ⟨fun hA => ⟨phi4Equiv.symm A, ⟨A, hA, rfl⟩, phi4Equiv.apply_symm_apply A⟩,
      fun ⟨x, ⟨B, hB, hx⟩, hBx⟩ => by rw [← hBx, ← hx, phi4Equiv.apply_symm_apply]; exact hB⟩
  have hconj_top : ∀ (P : Matrix (Fin 3) (Fin 3) ℂ) (hP : Pᵀ * P = 1),
      (⊤ : LieSubalgebra ℂ (o 3)).map (conjO P hP).toLieHom = ⊤ := by
    intro P hP
    rw [eq_top_iff]
    intro x _
    exact ⟨(conjO P hP).symm x, trivial, (conjO P hP).apply_symm_apply x⟩
  have hconj_span1 : ∀ (P : Matrix (Fin 3) (Fin 3) ℂ) (hP : Pᵀ * P = 1) (u : Fin 3 → ℂ),
      P.det = 1 →
      (LieSubalgebra.lieSpan ℂ (o 3) {hatMat u}).map (conjO P hP).toLieHom =
        LieSubalgebra.lieSpan ℂ (o 3) {hatMat (P *ᵥ u)} := by
    intro P hP u hd
    rw [LieSubalgebra.map_lieSpan]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_singleton_iff, LieEquiv.coe_toLieHom]
    exact ⟨by rintro ⟨y, rfl, rfl⟩; rw [conjO_hatMat, hd, one_smul],
      fun hx => ⟨hatMat u, rfl, by rw [hx, conjO_hatMat, hd, one_smul]⟩⟩
  have hL_case : ∀ (L₁ : LieSubalgebra ℂ (o 3)), Module.finrank ℂ L₁ = 1 →
      ∃ i : Fin 3, ∃ (Q : Matrix (Fin 4) (Fin 4) ℂ) (hQ : Qᵀ * Q = 1),
        (lieProd (⊤ : LieSubalgebra ℂ (o 3)) L₁).map phi4Equiv.toLieHom =
          (canonO4 i).map (conjO Q hQ).toLieHom := by
    intro L₁ hL₁
    obtain ⟨v, hv0, rfl⟩ := one_dim_o3_eq_lieSpan L₁ hL₁
    have h1_orth : ((1 : Matrix (Fin 3) (Fin 3) ℂ)ᵀ * 1) = 1 := by simp
    have h1_det : (1 : Matrix (Fin 3) (Fin 3) ℂ).det = 1 := by simp
    by_cases hdot : dot3 v v = 0
    · obtain ⟨P₂, hP₂, hd₂, hPv⟩ := exists_so3_of_isotropic hdot hv0
      obtain ⟨Q, hQ, hmap⟩ := map_o4_pair 1 P₂ h1_orth h1_det hP₂ hd₂
        (⊤ : LieSubalgebra ℂ (o 3)) (LieSubalgebra.lieSpan ℂ (o 3) {hatMat nVec})
      rw [hconj_top 1 h1_orth, hconj_span1 P₂ hP₂ nVec hd₂, hPv,
        ← (canonO4_eq_phi4_map 1).2.1 rfl] at hmap
      exact ⟨1, Q, hQ, hmap⟩
    · obtain ⟨c, hc⟩ := exists_complex_sqrt (dot3 v v)⁻¹
      have hc0 : c ≠ 0 := fun h => by
        have : (dot3 v v)⁻¹ = 0 := by rw [← hc, h, mul_zero]
        exact hdot (inv_eq_zero.mp this)
      let w : Fin 3 → ℂ := c • v
      have hw : dot3 w w = 1 := by
        rw [dot3_smul_left, dot3_smul_right]
        calc
          c * (c * dot3 v v) = (c * c) * dot3 v v := by ring
          _ = (dot3 v v)⁻¹ * dot3 v v := by rw [hc]
          _ = 1 := inv_mul_cancel₀ hdot
      have hspan_eq : LieSubalgebra.lieSpan ℂ (o 3) {hatMat v} =
          LieSubalgebra.lieSpan ℂ (o 3) {hatMat w} := by
        ext x
        simp only [mem_lieSpan_singleton_iff]
        constructor
        · rintro ⟨a, rfl⟩
          refine ⟨a * c⁻¹, ?_⟩
          rw [← hatMat_smul, ← hatMat_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
        · rintro ⟨a, rfl⟩
          refine ⟨a * c, ?_⟩
          rw [← hatMat_smul, ← hatMat_smul, smul_smul]
      obtain ⟨P₂, hP₂, hd₂, hPw⟩ := exists_so3_of_dot_eq_one hw
      obtain ⟨Q, hQ, hmap⟩ := map_o4_pair 1 P₂ h1_orth h1_det hP₂ hd₂
        (⊤ : LieSubalgebra ℂ (o 3)) (LieSubalgebra.lieSpan ℂ (o 3) {hatMat b1})
      rw [hconj_top 1 h1_orth, hconj_span1 P₂ hP₂ b1 hd₂, hPw, ← hspan_eq,
        ← (canonO4_eq_phi4_map 0).1 rfl] at hmap
      exact ⟨0, Q, hQ, hmap⟩
  rcases o3_prod_classify H' hH' with
      ⟨L₁, hL₁, hH'_eq⟩ | ⟨L₁, hL₁, hH'_eq⟩ | ⟨B₁, B₂, hB₁, hB₂, hH'_eq⟩
  · rw [hH_eq, hH'_eq]
    exact hL_case L₁ hL₁
  · obtain ⟨i, Q, hQ, hmap⟩ := hL_case L₁ hL₁
    have hswap : (lieProd L₁ (⊤ : LieSubalgebra ℂ (o 3))).map phi4Equiv.toLieHom =
        ((lieProd (⊤ : LieSubalgebra ℂ (o 3)) L₁).map phi4Equiv.toLieHom).map
          (conjO Jswap Jswap_orth).toLieHom := by
      ext A
      simp only [LieSubalgebra.mem_map, mem_lieProd, LieSubalgebra.mem_top,
        LieEquiv.coe_toLieHom, true_and, and_true]
      constructor
      · rintro ⟨⟨a, b⟩, ha, rfl⟩
        refine ⟨phi4Equiv (b, a), ⟨(b, a), ha, rfl⟩, ?_⟩
        change conjO Jswap Jswap_orth (phi4Mat (unhat b) (unhat a)) =
          phi4Mat (unhat a) (unhat b)
        exact conjO_Jswap _ _
      · rintro ⟨M, ⟨⟨b, a⟩, ha, rfl⟩, rfl⟩
        refine ⟨(a, b), ha, ?_⟩
        change phi4Mat (unhat a) (unhat b) =
          conjO Jswap Jswap_orth (phi4Mat (unhat b) (unhat a))
        exact (conjO_Jswap _ _).symm
    have hJQ : (Jswap * Q)ᵀ * (Jswap * Q) = 1 := by
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Jswapᵀ Jswap Q,
        Jswap_orth, one_mul, hQ]
    refine ⟨i, Jswap * Q, hJQ, ?_⟩
    rw [hH_eq, hH'_eq, hswap, hmap]
    ext A
    simp only [LieSubalgebra.mem_map, LieEquiv.coe_toLieHom]
    constructor
    · rintro ⟨B, ⟨C, hC, rfl⟩, rfl⟩
      exact ⟨C, hC, conjO_mul Jswap Q Jswap_orth hQ C⟩
    · rintro ⟨C, hC, rfl⟩
      exact ⟨conjO Q hQ C, ⟨C, hC, rfl⟩, (conjO_mul Jswap Q Jswap_orth hQ C).symm⟩
  · obtain ⟨P₁, hP₁, hd₁, hB₁_eq⟩ := exists_so3_conj_borel B₁ hB₁
    obtain ⟨P₂, hP₂, hd₂, hB₂_eq⟩ := exists_so3_conj_borel B₂ hB₂
    obtain ⟨Q, hQ, hmap⟩ := map_o4_pair P₁ P₂ hP₁ hd₁ hP₂ hd₂
      (LieSubalgebra.lieSpan ℂ (o 3) {hatMat hVec, hatMat nVec})
      (LieSubalgebra.lieSpan ℂ (o 3) {hatMat hVec, hatMat nVec})
    rw [← hB₁_eq, ← hB₂_eq, ← (canonO4_eq_phi4_map 2).2.2 rfl] at hmap
    refine ⟨2, Q, hQ, ?_⟩
    rw [hH_eq, hH'_eq, hmap]

lemma canonO4_unique (i j : Fin 3)
    (P Q : Matrix (Fin 4) (Fin 4) ℂ) (hP : Pᵀ * P = 1) (hQ : Qᵀ * Q = 1)
    (heq : (canonO4 i).map (conjO P hP).toLieHom = (canonO4 j).map (conjO Q hQ).toLieHom) :
    i = j := by
  let isMetabelian (H : LieSubalgebra ℂ (o 4)) : Prop :=
    ∀ a ∈ H, ∀ b ∈ H, ∀ c ∈ H, ∀ d ∈ H, ⁅⁅a, b⁆, ⁅c, d⁆⁆ = 0
  have hMeta_map : ∀ (H : LieSubalgebra ℂ (o 4)) (R : Matrix (Fin 4) (Fin 4) ℂ) (hR : Rᵀ * R = 1),
      isMetabelian (H.map (conjO R hR).toLieHom) ↔ isMetabelian H := by
    intro H R hR
    constructor
    · intro hm a ha b hb c hc d hd
      apply (conjO R hR).injective
      rw [map_zero]
      simp only [LieHom.map_lie]
      exact hm _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩
    · intro hm
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩
      change ⁅⁅(conjO R hR).toLieHom a, (conjO R hR).toLieHom b⁆,
        ⁅(conjO R hR).toLieHom c, (conjO R hR).toLieHom d⁆⁆ = 0
      rw [← LieHom.map_lie, ← LieHom.map_lie, ← LieHom.map_lie, hm a ha b hb c hc d hd, map_zero]
  have hMeta2 : isMetabelian (canonO4 2) := by
    rw [(canonO4_eq_phi4_map 2).2.2 rfl]
    rintro _ ⟨⟨a₁, b₁⟩, ⟨ha₁, hb₁⟩, rfl⟩ _ ⟨⟨a₂, b₂⟩, ⟨ha₂, hb₂⟩, rfl⟩
      _ ⟨⟨a₃, b₃⟩, ⟨ha₃, hb₃⟩, rfl⟩ _ ⟨⟨a₄, b₄⟩, ⟨ha₄, hb₄⟩, rfl⟩
    change a₁ ∈ LieSubalgebra.lieSpan ℂ (o 3) {hatMat hVec, hatMat nVec} at ha₁
    change b₁ ∈ LieSubalgebra.lieSpan ℂ (o 3) {hatMat hVec, hatMat nVec} at hb₁
    change a₂ ∈ LieSubalgebra.lieSpan ℂ (o 3) {hatMat hVec, hatMat nVec} at ha₂
    change b₂ ∈ LieSubalgebra.lieSpan ℂ (o 3) {hatMat hVec, hatMat nVec} at hb₂
    change a₃ ∈ LieSubalgebra.lieSpan ℂ (o 3) {hatMat hVec, hatMat nVec} at ha₃
    change b₃ ∈ LieSubalgebra.lieSpan ℂ (o 3) {hatMat hVec, hatMat nVec} at hb₃
    change a₄ ∈ LieSubalgebra.lieSpan ℂ (o 3) {hatMat hVec, hatMat nVec} at ha₄
    change b₄ ∈ LieSubalgebra.lieSpan ℂ (o 3) {hatMat hVec, hatMat nVec} at hb₄
    rw [mem_borel0_iff] at ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ ha₄ hb₄
    rcases ha₁ with ⟨x₁, y₁, rfl⟩
    rcases hb₁ with ⟨z₁, w₁, rfl⟩
    rcases ha₂ with ⟨x₂, y₂, rfl⟩
    rcases hb₂ with ⟨z₂, w₂, rfl⟩
    rcases ha₃ with ⟨x₃, y₃, rfl⟩
    rcases hb₃ with ⟨z₃, w₃, rfl⟩
    rcases ha₄ with ⟨x₄, y₄, rfl⟩
    rcases hb₄ with ⟨z₄, w₄, rfl⟩
    have hlie_b : ∀ x₁ y₁ x₂ y₂ : ℂ,
        ⁅x₁ • hatMat hVec + y₁ • hatMat nVec, x₂ • hatMat hVec + y₂ • hatMat nVec⁆ =
          (-(x₁ * y₂) + y₁ * x₂) • hatMat nVec := by
      intro x y x' y'
      rw [add_lie, lie_add, lie_add, smul_lie, lie_smul, lie_smul, smul_lie, smul_lie,
        lie_smul, smul_lie, lie_smul, lie_self, lie_self, hatMat_lie, borel_cross_hn,
        hatMat_neg, ← lie_skew (hatMat nVec) (hatMat hVec), hatMat_lie, borel_cross_hn,
        hatMat_neg]
      module
    have hzero : ⁅⁅(x₁ • hatMat hVec + y₁ • hatMat nVec, z₁ • hatMat hVec + w₁ • hatMat nVec),
          (x₂ • hatMat hVec + y₂ • hatMat nVec, z₂ • hatMat hVec + w₂ • hatMat nVec)⁆,
        ⁅(x₃ • hatMat hVec + y₃ • hatMat nVec, z₃ • hatMat hVec + w₃ • hatMat nVec),
          (x₄ • hatMat hVec + y₄ • hatMat nVec, z₄ • hatMat hVec + w₄ • hatMat nVec)⁆⁆ =
        (0 : o 3 × o 3) := by
      ext1
      · change ⁅⁅x₁ • hatMat hVec + y₁ • hatMat nVec, x₂ • hatMat hVec + y₂ • hatMat nVec⁆,
            ⁅x₃ • hatMat hVec + y₃ • hatMat nVec, x₄ • hatMat hVec + y₄ • hatMat nVec⁆⁆ = 0
        rw [hlie_b, hlie_b, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
      · change ⁅⁅z₁ • hatMat hVec + w₁ • hatMat nVec, z₂ • hatMat hVec + w₂ • hatMat nVec⁆,
            ⁅z₃ • hatMat hVec + w₃ • hatMat nVec, z₄ • hatMat hVec + w₄ • hatMat nVec⁆⁆ = 0
        rw [hlie_b, hlie_b, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
    change ⁅⁅phi4Equiv.toLieHom (x₁ • hatMat hVec + y₁ • hatMat nVec, z₁ • hatMat hVec + w₁ • hatMat nVec),
        phi4Equiv.toLieHom (x₂ • hatMat hVec + y₂ • hatMat nVec, z₂ • hatMat hVec + w₂ • hatMat nVec)⁆,
      ⁅phi4Equiv.toLieHom (x₃ • hatMat hVec + y₃ • hatMat nVec, z₃ • hatMat hVec + w₃ • hatMat nVec),
        phi4Equiv.toLieHom (x₄ • hatMat hVec + y₄ • hatMat nVec, z₄ • hatMat hVec + w₄ • hatMat nVec)⁆⁆ = 0
    rw [← LieHom.map_lie, ← LieHom.map_lie, ← LieHom.map_lie, hzero, map_zero]
  have hNotMeta01 : ∀ k : Fin 3, k = 0 ∨ k = 1 → ¬ isMetabelian (canonO4 k) := by
    intro k hk hm
    have hmem : phi4Mat b1 0 ∈ canonO4 k ∧ phi4Mat b2 0 ∈ canonO4 k ∧ phi4Mat b3 0 ∈ canonO4 k := by
      rcases hk with rfl | rfl <;>
        · dsimp only [canonO4]
          refine ⟨?_, ?_, ?_⟩ <;> apply LieSubalgebra.subset_lieSpan
          · left; rw [b1_vec_eq]; rfl
          · right; left; rw [b2_vec_eq]; rfl
          · right; right; left; rw [b3_vec_eq]; rfl
    have hz := hm _ hmem.2.1 _ hmem.2.2 _ hmem.2.2 _ hmem.1
    rw [phi4Mat_lie, phi4Mat_lie] at hz
    have hc23 : cross b2 b3 = b1 := by ext t; fin_cases t <;> simp [cross, b1, b2, b3]
    have hc31 : cross b3 b1 = b2 := by ext t; fin_cases t <;> simp [cross, b1, b2, b3]
    have hc12 : cross b1 b2 = b3 := by ext t; fin_cases t <;> simp [cross, b1, b2, b3]
    have hself0 : cross (0 : Fin 3 → ℂ) 0 = 0 := by ext t; fin_cases t <;> simp [cross]
    rw [hc23, hc31, hself0, phi4Mat_lie, hc12, hself0] at hz
    have h3 := congrFun (congrArg unphi4L hz) 2
    rw [unphi4L_phi4Mat] at h3
    have h0 : unphi4L (0 : o 4) 2 = 0 := by
      change -((0 : Matrix (Fin 4) (Fin 4) ℂ) 0 3 + (0 : Matrix (Fin 4) (Fin 4) ℂ) 1 2) = 0
      simp
    rw [h0] at h3
    simp [b3] at h3
  let hasNilpCenter (H : LieSubalgebra ℂ (o 4)) : Prop :=
    ∃ z ∈ H, z ≠ 0 ∧ (∀ x ∈ H, ⁅z, x⁆ = 0) ∧ z.val * z.val = 0
  have hNilp_map : ∀ (H : LieSubalgebra ℂ (o 4)) (R : Matrix (Fin 4) (Fin 4) ℂ) (hR : Rᵀ * R = 1),
      hasNilpCenter (H.map (conjO R hR).toLieHom) ↔ hasNilpCenter H := by
    intro H R hR
    have hsq : ∀ z : o 4, (conjO R hR z).val * (conjO R hR z).val = 0 ↔ z.val * z.val = 0 := by
      intro z
      have hmul : (conjO R hR z).val * (conjO R hR z).val = R * (z.val * z.val) * Rᵀ := by
        change (R * z.val * Rᵀ) * (R * z.val * Rᵀ) = R * (z.val * z.val) * Rᵀ
        calc
          (R * z.val * Rᵀ) * (R * z.val * Rᵀ)
              = R * z.val * (Rᵀ * R) * z.val * Rᵀ := by simp only [Matrix.mul_assoc]
          _ = R * (z.val * z.val) * Rᵀ := by rw [hR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [hmul]
      constructor
      · intro h0
        have := congrArg (fun M => Rᵀ * M * R) h0
        simp only [Matrix.mul_zero, Matrix.zero_mul] at this
        calc
          z.val * z.val = (Rᵀ * R) * (z.val * z.val) * (Rᵀ * R) := by rw [hR, one_mul, mul_one]
          _ = Rᵀ * (R * (z.val * z.val) * Rᵀ) * R := by simp only [Matrix.mul_assoc]
          _ = 0 := this
      · intro h0; rw [h0, Matrix.mul_zero, Matrix.zero_mul]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, hne, hcomm, hz2⟩
      refine ⟨z, hz, fun hz0 => hne (by rw [hz0, map_zero]), fun x hx => ?_, (hsq z).mp hz2⟩
      apply (conjO R hR).injective
      rw [LieHom.map_lie, map_zero]
      exact hcomm _ ⟨x, hx, rfl⟩
    · rintro ⟨z, hz, hne, hcomm, hz2⟩
      refine ⟨conjO R hR z, ⟨z, hz, rfl⟩, fun h0 => hne ((conjO R hR).injective (by simpa using h0)),
        ?_, (hsq z).mpr hz2⟩
      rintro _ ⟨x, hx, rfl⟩
      change ⁅(conjO R hR).toLieHom z, (conjO R hR).toLieHom x⁆ = 0
      rw [← LieHom.map_lie, hcomm x hx, map_zero]
  have hNilp1 : hasNilpCenter (canonO4 1) := by
    refine ⟨phi4Mat 0 nVec, ?_, ?_, ?_, ?_⟩
    · dsimp only [canonO4]
      exact LieSubalgebra.subset_lieSpan (by right; right; right; rw [nVec_eq]; rfl)
    · intro h0
      have := congrFun (congrArg unphi4R h0) 1
      rw [unphi4R_phi4Mat] at this
      have hz0 : unphi4R (0 : o 4) 1 = 0 := by
        change (0 : Matrix (Fin 4) (Fin 4) ℂ) 0 2 - (0 : Matrix (Fin 4) (Fin 4) ℂ) 3 1 = 0
        simp
      rw [hz0] at this
      simp [nVec] at this
    · intro x hx
      rw [(canonO4_eq_phi4_map 1).2.1 rfl] at hx
      rcases hx with ⟨⟨a, b⟩, ⟨_, hb⟩, rfl⟩
      change b ∈ LieSubalgebra.lieSpan ℂ (o 3) {hatMat nVec} at hb
      rw [mem_lieSpan_singleton_iff] at hb
      rcases hb with ⟨c, rfl⟩
      change ⁅phi4Mat 0 nVec, phi4Mat (unhat a) (unhat (c • hatMat nVec))⁆ = 0
      have hc : unhat (c • hatMat nVec) = c • nVec := by rw [← hatMat_smul, unhat_hatMat]
      rw [hc, phi4Mat_lie]
      have h0u : cross 0 (unhat a) = 0 := by ext t; fin_cases t <;> simp [cross]
      have hnn : cross nVec (c • nVec) = 0 := by rw [cross_smul_right, cross_self, smul_zero]
      rw [h0u, hnn, phi4Mat_zero]
    · ext t s
      change ((phi4Mat 0 nVec).val * (phi4Mat 0 nVec).val) t s = (0 : ℂ)
      fin_cases t <;> fin_cases s <;> dsimp only <;>
        (simp only [Matrix.mul_apply, Fin.sum_univ_four, phi4Mat, Matrix.of_apply, nVec,
          Pi.zero_apply, fin4_val0, fin4_val1, fin4_val2, fin4_val3]
         first | linear_combination (-1 / 4 : ℂ) * Complex.I_sq | ring)
  have hNotNilp0 : ¬ hasNilpCenter (canonO4 0) := by
    rintro ⟨z, hz, hne, hcomm, hz2⟩
    rw [(canonO4_eq_phi4_map 0).1 rfl] at hz
    rcases hz with ⟨⟨a, b⟩, ⟨_, hb⟩, rfl⟩
    change b ∈ LieSubalgebra.lieSpan ℂ (o 3) {hatMat b1} at hb
    rw [mem_lieSpan_singleton_iff] at hb
    rcases hb with ⟨c, rfl⟩
    have hc : unhat (c • hatMat b1) = c • b1 := by rw [← hatMat_smul, unhat_hatMat]
    change phi4Mat (unhat a) (unhat (c • hatMat b1)) ≠ 0 at hne
    rw [hc] at hne
    have hcomm_u : ∀ w : Fin 3 → ℂ, cross (unhat a) w = 0 := by
      intro w
      have hmw : phi4Mat w 0 ∈ canonO4 0 := by
        rw [(canonO4_eq_phi4_map 0).1 rfl]
        refine ⟨(hatMat w, 0), ⟨trivial, LieSubalgebra.zero_mem _⟩, ?_⟩
        change phi4Mat (unhat (hatMat w)) (unhat 0) = phi4Mat w 0
        have h0 : unhat (0 : o 3) = 0 := by ext t; fin_cases t <;> rfl
        rw [unhat_hatMat, h0]
      have h0 := hcomm (phi4Mat w 0) hmw
      change ⁅phi4Mat (unhat a) (c • b1), phi4Mat w 0⁆ = 0 at h0
      rw [phi4Mat_lie] at h0
      have h0L : unphi4L (0 : o 4) = 0 := by
        ext t; fin_cases t <;>
          (change -((0 : Matrix (Fin 4) (Fin 4) ℂ) _ _ + (0 : Matrix (Fin 4) (Fin 4) ℂ) _ _) = 0; simp)
      have := congrArg unphi4L h0
      rw [unphi4L_phi4Mat, h0L] at this
      exact this
    have ha0 : unhat a = 0 := by
      have h1 := hcomm_u b1
      have h2 := hcomm_u b2
      ext t; fin_cases t
      · simpa [cross, b2] using congrFun h2 2
      · simpa [cross, b1] using congrFun h1 2
      · simpa [cross, b1] using congrFun h1 1
    have h00 := congrFun (congrFun hz2 0) 0
    change ((phi4Mat (unhat a) (c • b1)).val * (phi4Mat (unhat a) (c • b1)).val) 0 0 = 0 at h00
    rw [ha0] at h00 hne
    have h00' : -(c * c / 4) = 0 := by
      rw [← h00]
      simp [Matrix.mul_apply, Fin.sum_univ_four, phi4Mat, b1]
      ring
    have hc2 : c * c = 0 := by linear_combination -4 * h00'
    rcases mul_eq_zero.mp hc2 with hc0 | hc0 <;>
      exact hne (by rw [hc0, zero_smul, phi4Mat_zero])
  have hMeta_iff : isMetabelian (canonO4 i) ↔ isMetabelian (canonO4 j) := by
    rw [← hMeta_map (canonO4 i) P hP, heq, hMeta_map (canonO4 j) Q hQ]
  have hNilp_iff : hasNilpCenter (canonO4 i) ↔ hasNilpCenter (canonO4 j) := by
    rw [← hNilp_map (canonO4 i) P hP, heq, hNilp_map (canonO4 j) Q hQ]
  fin_cases i <;> fin_cases j <;> simp only [fin3_val0, fin3_val1, fin3_val2] at hMeta_iff hNilp_iff
  · rfl
  · exfalso; exact hNotNilp0 (hNilp_iff.mpr hNilp1)
  · exfalso; exact hNotMeta01 0 (Or.inl rfl) (hMeta_iff.mpr hMeta2)
  · exfalso; exact hNotNilp0 (hNilp_iff.mp hNilp1)
  · rfl
  · exfalso; exact hNotMeta01 1 (Or.inr rfl) (hMeta_iff.mpr hMeta2)
  · exfalso; exact hNotMeta01 0 (Or.inl rfl) (hMeta_iff.mp hMeta2)
  · exfalso; exact hNotMeta01 1 (Or.inr rfl) (hMeta_iff.mp hMeta2)
  · rfl

end O4Classification

section EucClassification

def projO : EucLie →ₗ⁅ℂ⁆ o 3 where
  toFun x := x.toO
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

def injV : (Fin 3 → ℂ) →ₗ[ℂ] EucLie where
  toFun v := ⟨0, v⟩
  map_add' _ _ := by apply eucLie_ext <;> [change (0 : o 3) = 0 + 0; rfl]; simp
  map_smul' _ _ := by apply eucLie_ext <;> [change (0 : o 3) = _ • (0 : o 3); rfl]; simp

lemma conjEuc_zero_vec (P : Matrix (Fin 3) (Fin 3) ℂ) (hP : Pᵀ * P = 1) (c v : Fin 3 → ℂ) :
    conjEuc P hP c ⟨0, v⟩ = ⟨0, P *ᵥ v⟩ := by
  apply eucLie_ext
  · exact (conjO P hP).map_zero
  · change P *ᵥ v - (conjO P hP (0 : o 3)).val *ᵥ c = P *ᵥ v
    have hz : conjO P hP (0 : o 3) = 0 := map_zero (conjO P hP)
    rw [hz]
    change P *ᵥ v - (0 : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ c = P *ᵥ v
    simp

lemma conjEuc_comp_trans (P : Matrix (Fin 3) (Fin 3) ℂ) (hP : Pᵀ * P = 1) (c : Fin 3 → ℂ)
    (x : EucLie) :
    conjEuc P hP (P *ᵥ c) x =
      conjEuc P hP 0 (conjEuc (1 : Matrix (Fin 3) (Fin 3) ℂ) (by simp) c x) := by
  have h1 : conjO (1 : Matrix (Fin 3) (Fin 3) ℂ) (by simp) x.toO = x.toO := by
    apply omat_ext; change 1 * x.toO.val * (1 : Matrix (Fin 3) (Fin 3) ℂ)ᵀ = x.toO.val; simp
  have hRv : (conjEuc (1 : Matrix (Fin 3) (Fin 3) ℂ) (by simp) c x).vec = x.vec - x.toO.val *ᵥ c := by
    change (1 : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ x.vec -
      (conjO (1 : Matrix (Fin 3) (Fin 3) ℂ) (by simp) x.toO).val *ᵥ c = _
    rw [h1, Matrix.one_mulVec]
  apply eucLie_ext
  · change conjO P hP x.toO = conjO P hP (conjO 1 (by simp) x.toO)
    rw [h1]
  · change P *ᵥ x.vec - (P * x.toO.val * Pᵀ) *ᵥ (P *ᵥ c) =
      P *ᵥ (conjEuc (1 : Matrix (Fin 3) (Fin 3) ℂ) (by simp) c x).vec -
        (conjO P hP (conjO (1 : Matrix (Fin 3) (Fin 3) ℂ) (by simp) x.toO)).val *ᵥ 0
    rw [hRv, Matrix.mulVec_zero, sub_zero, Matrix.mulVec_sub]
    congr 1
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (P * x.toO.val) Pᵀ P, hP, Matrix.mul_one,
      ← Matrix.mulVec_mulVec]

lemma euc_bracket_hat (u₁ u₂ v₁ v₂ : Fin 3 → ℂ) :
    ⁅(⟨hatMat u₁, v₁⟩ : EucLie), (⟨hatMat u₂, v₂⟩ : EucLie)⁆ =
      ⟨hatMat (cross u₁ u₂), cross u₁ v₂ - cross u₂ v₁⟩ := by
  apply eucLie_ext
  · exact hatMat_lie u₁ u₂
  · change (hatMat u₁).val *ᵥ v₂ - (hatMat u₂).val *ᵥ v₁ = cross u₁ v₂ - cross u₂ v₁
    rw [hatMat_mulVec, hatMat_mulVec]

lemma mem_euc1_iff (u : Fin 3 → ℂ) (x : EucLie) :
    x ∈ LieSubalgebra.lieSpan ℂ EucLie
      {⟨hatMat u, 0⟩, ⟨0, b1⟩, ⟨0, b2⟩, ⟨0, b3⟩} ↔
      ∃ a : ℂ, x.toO = a • hatMat u := by
  let S : LieSubalgebra ℂ EucLie :=
    { toSubmodule :=
        { carrier := {y : EucLie | ∃ a : ℂ, y.toO = a • hatMat u}
          add_mem' := by
            rintro x y ⟨a, ha⟩ ⟨b, hb⟩
            exact ⟨a + b, by change x.toO + y.toO = (a + b) • hatMat u; rw [ha, hb, add_smul]⟩
          zero_mem' := ⟨0, by change (0 : o 3) = (0 : ℂ) • hatMat u; rw [zero_smul]⟩
          smul_mem' := by
            rintro c x ⟨a, ha⟩
            exact ⟨c * a, by change c • x.toO = (c * a) • hatMat u; rw [ha, smul_smul]⟩ }
      lie_mem' := by
        rintro x y ⟨a, ha⟩ ⟨b, hb⟩
        refine ⟨0, ?_⟩
        change ⁅x.toO, y.toO⁆ = (0 : ℂ) • hatMat u
        rw [ha, hb, smul_lie, lie_smul, lie_self, smul_zero, smul_zero, zero_smul] }
  have hS : LieSubalgebra.lieSpan ℂ EucLie {⟨hatMat u, 0⟩, ⟨0, b1⟩, ⟨0, b2⟩, ⟨0, b3⟩} = S := by
    refine le_antisymm ?_ ?_
    · rw [LieSubalgebra.lieSpan_le]
      rintro y (rfl | rfl | rfl | rfl)
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp⟩
    · rintro y ⟨a, ha⟩
      have hy : y = a • ⟨hatMat u, 0⟩ +
          y.vec 0 • ⟨0, b1⟩ + y.vec 1 • ⟨0, b2⟩ + y.vec 2 • ⟨0, b3⟩ := by
        apply eucLie_ext
        · change y.toO = a • hatMat u + y.vec 0 • 0 + y.vec 1 • 0 + y.vec 2 • 0
          simp [ha]
        · change y.vec = a • 0 + y.vec 0 • b1 + y.vec 1 • b2 + y.vec 2 • b3
          ext t; fin_cases t <;> simp [b1, b2, b3]
      rw [hy]
      exact LieSubalgebra.add_mem _ (LieSubalgebra.add_mem _ (LieSubalgebra.add_mem _
        (LieSubalgebra.smul_mem _ _ (LieSubalgebra.subset_lieSpan (Or.inl rfl)))
        (LieSubalgebra.smul_mem _ _ (LieSubalgebra.subset_lieSpan (Or.inr (Or.inl rfl)))))
        (LieSubalgebra.smul_mem _ _ (LieSubalgebra.subset_lieSpan (Or.inr (Or.inr (Or.inl rfl))))))
        (LieSubalgebra.smul_mem _ _ (LieSubalgebra.subset_lieSpan (Or.inr (Or.inr (Or.inr rfl)))))
  rw [hS]; rfl

lemma finrank_euc1 (u : Fin 3 → ℂ) (hu : u ≠ 0) :
    Module.finrank ℂ (LieSubalgebra.lieSpan ℂ EucLie
      {⟨hatMat u, 0⟩, ⟨0, b1⟩, ⟨0, b2⟩, ⟨0, b3⟩}) = 4 := by
  let L := LieSubalgebra.lieSpan ℂ EucLie {⟨hatMat u, 0⟩, ⟨0, b1⟩, ⟨0, b2⟩, ⟨0, b3⟩}
  let g : Fin 4 → L := fun i => match i with
    | 0 => ⟨⟨hatMat u, 0⟩, (mem_euc1_iff u _).mpr ⟨1, by simp⟩⟩
    | 1 => ⟨⟨0, b1⟩, (mem_euc1_iff u _).mpr ⟨0, by simp⟩⟩
    | 2 => ⟨⟨0, b2⟩, (mem_euc1_iff u _).mpr ⟨0, by simp⟩⟩
    | 3 => ⟨⟨0, b3⟩, (mem_euc1_iff u _).mpr ⟨0, by simp⟩⟩
  have hli : LinearIndependent ℂ g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_four] at hc
    have hcO : c 0 • hatMat u = 0 := by
      have h := congrArg (fun x : L => x.1.toO) hc
      change c 0 • hatMat u + c 1 • 0 + c 2 • 0 + c 3 • 0 = 0 at h
      simpa using h
    have hc0 : c 0 = 0 := by
      have hcu : c 0 • u = 0 := by
        have h := congrArg unhat hcO
        rw [← hatMat_smul, unhat_hatMat] at h
        simpa [show unhat (0 : o 3) = 0 from by ext k; fin_cases k <;> rfl] using h
      exact (smul_eq_zero.mp hcu).resolve_right hu
    have hcv : c 1 • b1 + c 2 • b2 + c 3 • b3 = 0 := by
      have h := congrArg (fun x : L => x.1.vec) hc
      change c 0 • 0 + c 1 • b1 + c 2 • b2 + c 3 • b3 = 0 at h
      simpa using h
    have hc1 : c 1 = 0 := by simpa [b1, b2, b3] using congrFun hcv 0
    have hc2 : c 2 = 0 := by simpa [b1, b2, b3] using congrFun hcv 1
    have hc3 : c 3 = 0 := by simpa [b1, b2, b3] using congrFun hcv 2
    intro i; fin_cases i <;> assumption
  have hspan : Submodule.span ℂ (Set.range g) = (⊤ : Submodule ℂ L) := by
    rw [eq_top_iff]
    rintro ⟨y, hy⟩ _
    obtain ⟨a, ha⟩ := (mem_euc1_iff u y).mp hy
    have heq : (⟨y, hy⟩ : L) = a • g 0 + y.vec 0 • g 1 + y.vec 1 • g 2 + y.vec 2 • g 3 := by
      ext1; apply eucLie_ext
      · change y.toO = a • hatMat u + y.vec 0 • 0 + y.vec 1 • 0 + y.vec 2 • 0
        simp [ha]
      · change y.vec = a • 0 + y.vec 0 • b1 + y.vec 1 • b2 + y.vec 2 • b3
        ext t; fin_cases t <;> simp [b1, b2, b3]
    rw [heq]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, rfl⟩))
  change Module.finrank ℂ L = 4
  rw [← finrank_top ℂ L, hspan.symm, finrank_span_eq_card hli, Fintype.card_fin]

lemma mem_canonEuc2_iff (x : EucLie) :
    x ∈ canonEuc 2 ↔
      ∃ a₁ b₁ a₂ b₂ : ℂ,
        x = ⟨a₁ • hatMat hVec + b₁ • hatMat nVec, a₂ • hVec + b₂ • nVec⟩ := by
  let S : LieSubalgebra ℂ EucLie :=
    { toSubmodule :=
        { carrier := {y : EucLie | ∃ a₁ b₁ a₂ b₂ : ℂ,
            y = ⟨a₁ • hatMat hVec + b₁ • hatMat nVec, a₂ • hVec + b₂ • nVec⟩}
          add_mem' := by
            rintro x y ⟨a₁, b₁, a₂, b₂, rfl⟩ ⟨a₁', b₁', a₂', b₂', rfl⟩
            refine ⟨a₁ + a₁', b₁ + b₁', a₂ + a₂', b₂ + b₂', ?_⟩
            apply eucLie_ext
            · change (a₁ • hatMat hVec + b₁ • hatMat nVec) +
                (a₁' • hatMat hVec + b₁' • hatMat nVec) =
                (a₁ + a₁') • hatMat hVec + (b₁ + b₁') • hatMat nVec
              module
            · change (a₂ • hVec + b₂ • nVec) + (a₂' • hVec + b₂' • nVec) =
                (a₂ + a₂') • hVec + (b₂ + b₂') • nVec
              module
          zero_mem' := by
            refine ⟨0, 0, 0, 0, ?_⟩
            apply eucLie_ext
            · change (0 : o 3) = (0 : ℂ) • hatMat hVec + (0 : ℂ) • hatMat nVec; simp
            · change (0 : Fin 3 → ℂ) = (0 : ℂ) • hVec + (0 : ℂ) • nVec; simp
          smul_mem' := by
            rintro c x ⟨a₁, b₁, a₂, b₂, rfl⟩
            refine ⟨c * a₁, c * b₁, c * a₂, c * b₂, ?_⟩
            apply eucLie_ext
            · change c • (a₁ • hatMat hVec + b₁ • hatMat nVec) =
                (c * a₁) • hatMat hVec + (c * b₁) • hatMat nVec
              simp only [smul_add, smul_smul]
            · change c • (a₂ • hVec + b₂ • nVec) = (c * a₂) • hVec + (c * b₂) • nVec
              simp only [smul_add, smul_smul] }
      lie_mem' := by
        rintro x y ⟨a₁, b₁, a₂, b₂, rfl⟩ ⟨a₁', b₁', a₂', b₂', rfl⟩
        refine ⟨0, -(a₁ * b₁') + b₁ * a₁', 0, -(a₁ * b₂') + b₁ * a₂' + (a₁' * b₂ - b₁' * a₂), ?_⟩
        apply eucLie_ext
        · change ⁅a₁ • hatMat hVec + b₁ • hatMat nVec, a₁' • hatMat hVec + b₁' • hatMat nVec⁆ =
            (0 : ℂ) • hatMat hVec + (-(a₁ * b₁') + b₁ * a₁') • hatMat nVec
          rw [add_lie, lie_add, lie_add, smul_lie, lie_smul, lie_smul, smul_lie, smul_lie,
            lie_smul, smul_lie, lie_smul, lie_self, lie_self, hatMat_lie, borel_cross_hn,
            hatMat_neg, ← lie_skew (hatMat nVec) (hatMat hVec), hatMat_lie, borel_cross_hn,
            hatMat_neg]
          module
        · change (a₁ • hatMat hVec + b₁ • hatMat nVec).val *ᵥ (a₂' • hVec + b₂' • nVec) -
              (a₁' • hatMat hVec + b₁' • hatMat nVec).val *ᵥ (a₂ • hVec + b₂ • nVec) =
            (0 : ℂ) • hVec + (-(a₁ * b₂') + b₁ * a₂' + (a₁' * b₂ - b₁' * a₂)) • nVec
          rw [← hatMat_smul, ← hatMat_smul, ← hatMat_add, hatMat_mulVec,
            ← hatMat_smul, ← hatMat_smul, ← hatMat_add, hatMat_mulVec]
          ext t; fin_cases t
          · simp [cross, hVec, nVec]; ring
          · simp [cross, hVec, nVec]; ring_nf
            first | (simp only [Complex.I_sq]; done) | (simp only [Complex.I_sq]; ring)
          · simp [cross, hVec, nVec]; ring }
  have hS : canonEuc 2 = S := by
    refine le_antisymm ?_ ?_
    · simp only [canonEuc, LieSubalgebra.lieSpan_le]
      rintro y (rfl | rfl | rfl | rfl)
      · refine ⟨1, 0, 0, 0, ?_⟩
        apply eucLie_ext
        · change _ = (1 : ℂ) • hatMat hVec + (0 : ℂ) • hatMat nVec
          simp [hVec_eq]; rfl
        · change _ = (0 : ℂ) • hVec + (0 : ℂ) • nVec
          simp
      · refine ⟨0, 1, 0, 0, ?_⟩
        apply eucLie_ext
        · change _ = (0 : ℂ) • hatMat hVec + (1 : ℂ) • hatMat nVec
          simp [nVec_eq]; rfl
        · change _ = (0 : ℂ) • hVec + (0 : ℂ) • nVec
          simp
      · refine ⟨0, 0, 1, 0, ?_⟩
        apply eucLie_ext
        · change _ = (0 : ℂ) • hatMat hVec + (0 : ℂ) • hatMat nVec
          simp
        · change _ = (1 : ℂ) • hVec + (0 : ℂ) • nVec
          simp [hVec_eq]; rfl
      · refine ⟨0, 0, 0, 1, ?_⟩
        apply eucLie_ext
        · change _ = (0 : ℂ) • hatMat hVec + (0 : ℂ) • hatMat nVec
          simp
        · change _ = (0 : ℂ) • hVec + (1 : ℂ) • nVec
          simp [nVec_eq]; rfl
    · rintro y ⟨a₁, b₁, a₂, b₂, rfl⟩
      have hy : (⟨a₁ • hatMat hVec + b₁ • hatMat nVec, a₂ • hVec + b₂ • nVec⟩ : EucLie) =
          a₁ • ⟨hatMat hVec, 0⟩ + b₁ • ⟨hatMat nVec, 0⟩ +
            a₂ • ⟨0, hVec⟩ + b₂ • ⟨0, nVec⟩ := by
        apply eucLie_ext
        · change a₁ • hatMat hVec + b₁ • hatMat nVec =
            a₁ • hatMat hVec + b₁ • hatMat nVec + a₂ • 0 + b₂ • 0
          simp
        · change a₂ • hVec + b₂ • nVec = a₁ • 0 + b₁ • 0 + a₂ • hVec + b₂ • nVec
          simp
      rw [hy]
      dsimp only [canonEuc]
      exact LieSubalgebra.add_mem _ (LieSubalgebra.add_mem _ (LieSubalgebra.add_mem _
        (LieSubalgebra.smul_mem _ _ (LieSubalgebra.subset_lieSpan
          (Or.inl (by apply eucLie_ext; rw [hVec_eq]; rfl; rfl))))
        (LieSubalgebra.smul_mem _ _ (LieSubalgebra.subset_lieSpan
          (Or.inr (Or.inl (by apply eucLie_ext; rw [nVec_eq]; rfl; rfl))))))
        (LieSubalgebra.smul_mem _ _ (LieSubalgebra.subset_lieSpan
          (Or.inr (Or.inr (Or.inl (by apply eucLie_ext; rfl; rw [hVec_eq]; rfl)))))))
        (LieSubalgebra.smul_mem _ _ (LieSubalgebra.subset_lieSpan
          (Or.inr (Or.inr (Or.inr (by apply eucLie_ext; rfl; rw [nVec_eq]; rfl))))))
  rw [hS]; rfl

lemma canonEuc0_eq :
    canonEuc 0 = LieSubalgebra.lieSpan ℂ EucLie
      {⟨hatMat b1, 0⟩, ⟨0, b1⟩, ⟨0, b2⟩, ⟨0, b3⟩} := by
  dsimp only [canonEuc]
  congr 1; ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · left; apply eucLie_ext; rw [b1_vec_eq]; rfl; rfl
    · right; left; apply eucLie_ext; rfl; rw [b1_vec_eq]; rfl
    · right; right; left; apply eucLie_ext; rfl; rw [b2_vec_eq]; rfl
    · right; right; right; apply eucLie_ext; rfl; rw [b3_vec_eq]; rfl
  · rintro (rfl | rfl | rfl | rfl)
    · left; apply eucLie_ext; rw [b1_vec_eq]; rfl; rfl
    · right; left; apply eucLie_ext; rfl; rw [b1_vec_eq]; rfl
    · right; right; left; apply eucLie_ext; rfl; rw [b2_vec_eq]; rfl
    · right; right; right; apply eucLie_ext; rfl; rw [b3_vec_eq]; rfl

lemma canonEuc1_eq :
    canonEuc 1 = LieSubalgebra.lieSpan ℂ EucLie
      {⟨hatMat nVec, 0⟩, ⟨0, b1⟩, ⟨0, b2⟩, ⟨0, b3⟩} := by
  dsimp only [canonEuc]
  congr 1; ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · left; apply eucLie_ext; rw [nVec_eq]; rfl; rfl
    · right; left; apply eucLie_ext; rfl; rw [b1_vec_eq]; rfl
    · right; right; left; apply eucLie_ext; rfl; rw [b2_vec_eq]; rfl
    · right; right; right; apply eucLie_ext; rfl; rw [b3_vec_eq]; rfl
  · rintro (rfl | rfl | rfl | rfl)
    · left; apply eucLie_ext; rw [nVec_eq]; rfl; rfl
    · right; left; apply eucLie_ext; rfl; rw [b1_vec_eq]; rfl
    · right; right; left; apply eucLie_ext; rfl; rw [b2_vec_eq]; rfl
    · right; right; right; apply eucLie_ext; rfl; rw [b3_vec_eq]; rfl

lemma finrank_canonEuc (i : Fin 3) : Module.finrank ℂ (canonEuc i) = 4 := by
  fin_cases i
  · change Module.finrank ℂ (canonEuc 0) = 4
    have hb1_ne : b1 ≠ 0 := fun h => by simpa [b1] using congrFun h 0
    rw [canonEuc0_eq]
    exact finrank_euc1 b1 hb1_ne
  · change Module.finrank ℂ (canonEuc 1) = 4
    have hn_ne : nVec ≠ 0 := fun h => by simpa [nVec] using congrFun h 1
    rw [canonEuc1_eq]
    exact finrank_euc1 nVec hn_ne
  · let g : Fin 4 → canonEuc 2 := fun k => match k with
      | 0 => ⟨⟨hatMat hVec, 0⟩, (mem_canonEuc2_iff _).mpr ⟨1, 0, 0, 0, by
          apply eucLie_ext <;> [change hatMat hVec = (1 : ℂ) • hatMat hVec + (0 : ℂ) • hatMat nVec;
            change (0 : Fin 3 → ℂ) = (0 : ℂ) • hVec + (0 : ℂ) • nVec] <;> simp⟩⟩
      | 1 => ⟨⟨hatMat nVec, 0⟩, (mem_canonEuc2_iff _).mpr ⟨0, 1, 0, 0, by
          apply eucLie_ext <;> [change hatMat nVec = (0 : ℂ) • hatMat hVec + (1 : ℂ) • hatMat nVec;
            change (0 : Fin 3 → ℂ) = (0 : ℂ) • hVec + (0 : ℂ) • nVec] <;> simp⟩⟩
      | 2 => ⟨⟨0, hVec⟩, (mem_canonEuc2_iff _).mpr ⟨0, 0, 1, 0, by
          apply eucLie_ext <;> [change (0 : o 3) = (0 : ℂ) • hatMat hVec + (0 : ℂ) • hatMat nVec;
            change hVec = (1 : ℂ) • hVec + (0 : ℂ) • nVec] <;> simp⟩⟩
      | 3 => ⟨⟨0, nVec⟩, (mem_canonEuc2_iff _).mpr ⟨0, 0, 0, 1, by
          apply eucLie_ext <;> [change (0 : o 3) = (0 : ℂ) • hatMat hVec + (0 : ℂ) • hatMat nVec;
            change nVec = (0 : ℂ) • hVec + (1 : ℂ) • nVec] <;> simp⟩⟩
    have hli : LinearIndependent ℂ g := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_four] at hc
      have hO : c 0 • hVec + c 1 • nVec = 0 := by
        have h := congrArg (fun x : canonEuc 2 => x.1.toO) hc
        change c 0 • hatMat hVec + c 1 • hatMat nVec + c 2 • 0 + c 3 • 0 = 0 at h
        have h' : c 0 • hatMat hVec + c 1 • hatMat nVec = 0 := by simpa using h
        have hu := congrArg unhat h'
        rw [← hatMat_smul, ← hatMat_smul, ← hatMat_add, unhat_hatMat] at hu
        simpa [show unhat (0 : o 3) = 0 from by ext k; fin_cases k <;> rfl] using hu
      have hV : c 2 • hVec + c 3 • nVec = 0 := by
        have h := congrArg (fun x : canonEuc 2 => x.1.vec) hc
        change c 0 • 0 + c 1 • 0 + c 2 • hVec + c 3 • nVec = 0 at h
        simpa using h
      have hc0 : c 0 = 0 := by
        have := congrFun hO 0
        simp [hVec, nVec] at this
        exact this
      have hc1 : c 1 = 0 := by simpa [hVec, nVec] using congrFun hO 1
      have hc2 : c 2 = 0 := by
        have := congrFun hV 0
        simp [hVec, nVec] at this
        exact this
      have hc3 : c 3 = 0 := by simpa [hVec, nVec] using congrFun hV 1
      intro k; fin_cases k <;> assumption
    have hspan : Submodule.span ℂ (Set.range g) = (⊤ : Submodule ℂ (canonEuc 2)) := by
      rw [eq_top_iff]
      rintro ⟨y, hy⟩ _
      obtain ⟨a₁, b₁, a₂, b₂, rfl⟩ := (mem_canonEuc2_iff y).mp hy
      have heq : (⟨⟨a₁ • hatMat hVec + b₁ • hatMat nVec, a₂ • hVec + b₂ • nVec⟩, hy⟩ :
            canonEuc 2) = a₁ • g 0 + b₁ • g 1 + a₂ • g 2 + b₂ • g 3 := by
        ext1; apply eucLie_ext
        · change a₁ • hatMat hVec + b₁ • hatMat nVec =
            a₁ • hatMat hVec + b₁ • hatMat nVec + a₂ • 0 + b₂ • 0
          simp
        · change a₂ • hVec + b₂ • nVec = a₁ • 0 + b₁ • 0 + a₂ • hVec + b₂ • nVec
          simp
      rw [heq]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, rfl⟩))
    change Module.finrank ℂ (canonEuc 2) = 4
    rw [← finrank_top ℂ (canonEuc 2), hspan.symm, finrank_span_eq_card hli, Fintype.card_fin]

lemma hVec_nVec_epVec_basis (v : Fin 3 → ℂ) :
    ∃ a b c : ℂ, v = a • hVec + b • nVec + c • epVec := by
  refine ⟨Complex.I * v 0, (v 1 - Complex.I * v 2) / 2, v 1 + Complex.I * v 2, ?_⟩
  ext i; fin_cases i
  · simp [hVec, nVec, epVec]; linear_combination Complex.I_sq * v 0
  · simp [hVec, nVec, epVec]; ring
  · simp [hVec, nVec, epVec]; linear_combination v 2 * Complex.I_sq

lemma hVec_nVec_epVec_li {a b c : ℂ} (h : a • hVec + b • nVec + c • epVec = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [hVec, nVec, epVec] at h0 h1 h2
  have ha : a = 0 := h0
  have hc1 : b + c / 2 = 0 := by linear_combination h1
  have hc2 : (b - c / 2) * Complex.I = 0 := by linear_combination h2
  have hbc : b - c / 2 = 0 := (mul_eq_zero.mp hc2).resolve_right Complex.I_ne_zero
  have hb : b = 0 := by linear_combination (hc1 + hbc) / 2
  have hc : c = 0 := by linear_combination 2 * hc1 - 2 * hb
  exact ⟨ha, hb, hc⟩

lemma euc_rank_nullity (H : LieSubalgebra ℂ EucLie) (hH : Module.finrank ℂ H = 4) :
    Module.finrank ℂ (H.map projO) +
      Module.finrank ℂ (Submodule.comap injV H.toSubmodule) = 4 := by
  let f : H →ₗ[ℂ] o 3 :=
    { toFun := fun x => x.1.toO
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrg : Module.finrank ℂ (LinearMap.range f) = Module.finrank ℂ (H.map projO) := by
    let eqv : LinearMap.range f ≃ₗ[ℂ] (H.map projO) :=
      { toFun := fun y => ⟨y.1, by rcases y.2 with ⟨x, hx⟩; exact ⟨x.1, x.2, hx⟩⟩
        invFun := fun y => ⟨y.1, by rcases y.2 with ⟨x, hx, hx2⟩; exact ⟨⟨x, hx⟩, hx2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact eqv.finrank_eq
  have hker : Module.finrank ℂ (LinearMap.ker f) =
      Module.finrank ℂ (Submodule.comap injV H.toSubmodule) := by
    let eqv : LinearMap.ker f ≃ₗ[ℂ] Submodule.comap injV H.toSubmodule :=
      { toFun := fun x => ⟨x.1.1.vec, by
          have hx : x.1.1.toO = 0 := x.2
          have hmem : (⟨0, x.1.1.vec⟩ : EucLie) = x.1.1 := by apply eucLie_ext <;> [exact hx.symm; rfl]
          change (⟨0, x.1.1.vec⟩ : EucLie) ∈ H
          rw [hmem]; exact x.1.2⟩
        invFun := fun v => ⟨⟨⟨0, v.1⟩, v.2⟩, rfl⟩
        left_inv := fun x => by
          ext1; ext1; apply eucLie_ext
          · exact (x.2 : x.1.1.toO = 0).symm
          · rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact eqv.finrank_eq
  have hsum := LinearMap.finrank_range_add_finrank_ker f
  rw [hrg, hker, hH] at hsum
  exact hsum

lemma canonEuc_existence (H : LieSubalgebra ℂ EucLie) (hH : Module.finrank ℂ H = 4) :
    ∃ i : Fin 3, ∃ (P : Matrix (Fin 3) (Fin 3) ℂ) (hP : Pᵀ * P = 1) (c : Fin 3 → ℂ),
      H = (canonEuc i).map (conjEuc P hP c).toLieHom := by
  let I : LieSubalgebra ℂ (o 3) := H.map projO
  let K : Submodule ℂ (Fin 3 → ℂ) := Submodule.comap injV H.toSubmodule
  have hrk : Module.finrank ℂ I + Module.finrank ℂ K = 4 := euc_rank_nullity H hH
  have hK_inv : ∀ A ∈ I, ∀ v ∈ K, cross (unhat A) v ∈ K := by
    rintro A ⟨x, hx, rfl⟩ v hv
    have hlie : ⁅x, (⟨0, v⟩ : EucLie)⁆ ∈ H := H.lie_mem hx hv
    have heq : ⁅x, (⟨0, v⟩ : EucLie)⁆ = ⟨0, cross (unhat x.toO) v⟩ := by
      apply eucLie_ext
      · change ⁅x.toO, (0 : o 3)⁆ = 0; rw [lie_zero]
      · change x.toO.val *ᵥ v - (0 : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ x.vec = cross (unhat x.toO) v
        nth_rw 1 [← hatMat_unhat x.toO]
        rw [hatMat_mulVec]; simp
    change (⟨0, cross (unhat x.toO) v⟩ : EucLie) ∈ H
    rwa [← heq]
  have hI_le : Module.finrank ℂ I ≤ 3 :=
    (Submodule.finrank_le I.toSubmodule).trans_eq finrank_o3
  have hK_le : Module.finrank ℂ K ≤ 3 :=
    (Submodule.finrank_le K).trans_eq (Module.finrank_fin_fun ℂ)
  have hI_ne3 : Module.finrank ℂ I ≠ 3 := by
    intro hI3
    have hK1 : Module.finrank ℂ K = 1 := by omega
    have hI_top : I = ⊤ := lieSubalgebra_eq_top_of_finrank_eq (by rw [hI3, finrank_o3])
    have hex : ∃ v : Fin 3 → ℂ, v ∈ K ∧ v ≠ 0 := by
      by_contra hnot; push Not at hnot
      have hbot : K = ⊥ := by
        ext v; simp only [Submodule.mem_bot]
        exact ⟨fun hv => hnot v hv, fun hv => hv ▸ K.zero_mem⟩
      rw [hbot] at hK1; simp at hK1
    obtain ⟨v, hvK, hv0⟩ := hex
    have hK_span : K = Submodule.span ℂ {v} :=
      (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvK))
        (by rw [finrank_span_singleton hv0, hK1])).symm
    have hc_eig : ∀ u : Fin 3 → ℂ, ∃ c : ℂ, cross u v = c • v := by
      intro u
      have huI : hatMat u ∈ I := hI_top ▸ trivial
      have hmem := hK_inv (hatMat u) huI v hvK
      rw [unhat_hatMat, hK_span, Submodule.mem_span_singleton] at hmem
      rcases hmem with ⟨c, hc⟩
      exact ⟨c, hc.symm⟩
    obtain ⟨c₁, hc₁⟩ := hc_eig b1
    obtain ⟨c₂, hc₂⟩ := hc_eig b2
    obtain ⟨c₃, hc₃⟩ := hc_eig b3
    have hcomm_cr : ∀ a b : Fin 3 → ℂ,
        cross (cross a b) v = cross a (cross b v) - cross b (cross a v) := by
      intro a b
      rw [← hatMat_mulVec, ← hatMat_lie,
        show (⁅hatMat a, hatMat b⁆).val =
          (hatMat a).val * (hatMat b).val - (hatMat b).val * (hatMat a).val from rfl,
        Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hatMat_mulVec, hatMat_mulVec, hatMat_mulVec, hatMat_mulVec]
    have hcb1 : cross b2 b3 = b1 := by ext t; fin_cases t <;> simp [cross, b1, b2, b3]
    have hcb2 : cross b3 b1 = b2 := by ext t; fin_cases t <;> simp [cross, b1, b2, b3]
    have hcb3 : cross b1 b2 = b3 := by ext t; fin_cases t <;> simp [cross, b1, b2, b3]
    have hz1 : cross b1 v = 0 := by
      rw [← hcb1, hcomm_cr, hc₂, hc₃, cross_smul_right, cross_smul_right, hc₂, hc₃]
      ext t; simp; ring
    have hz2 : cross b2 v = 0 := by
      rw [← hcb2, hcomm_cr, hc₃, hc₁, cross_smul_right, cross_smul_right, hc₃, hc₁]
      ext t; simp; ring
    apply hv0
    ext t; fin_cases t
    · simpa [cross, b2] using congrFun hz2 2
    · simpa [cross, b1] using congrFun hz1 2
    · simpa [cross, b1] using congrFun hz1 1
  by_cases hI1 : Module.finrank ℂ I = 1
  · have hK3 : Module.finrank ℂ K = 3 := by omega
    have hK_top : K = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hK3, Module.finrank_fin_fun])
    obtain ⟨u, hu0, hI_eq⟩ := one_dim_o3_eq_lieSpan I hI1
    have huI : hatMat u ∈ I := by rw [hI_eq]; exact LieSubalgebra.subset_lieSpan (by simp)
    rcases huI with ⟨⟨A, w⟩, hAw, hAw_eq⟩
    change A = hatMat u at hAw_eq
    have hwK : (⟨0, w⟩ : EucLie) ∈ H := by change w ∈ K; rw [hK_top]; trivial
    have hA0 : (⟨A, 0⟩ : EucLie) ∈ H := by
      convert H.sub_mem hAw hwK using 1
      apply eucLie_ext <;> [change A = A - 0; change (0 : Fin 3 → ℂ) = w - w] <;> simp
    have hH_eq_euc1 : H = LieSubalgebra.lieSpan ℂ EucLie
        {⟨hatMat u, 0⟩, ⟨0, b1⟩, ⟨0, b2⟩, ⟨0, b3⟩} := by
      refine le_antisymm ?_ ?_
      · intro x hx
        rw [mem_euc1_iff]
        have hxI : x.toO ∈ I := ⟨x, hx, rfl⟩
        rw [hI_eq, mem_lieSpan_singleton_iff] at hxI
        exact hxI
      · rw [LieSubalgebra.lieSpan_le]
        rintro y (rfl | rfl | rfl | rfl)
        · rwa [← hAw_eq]
        · change b1 ∈ K; rw [hK_top]; trivial
        · change b2 ∈ K; rw [hK_top]; trivial
        · change b3 ∈ K; rw [hK_top]; trivial
    have hmap_euc1 : ∀ (P : Matrix (Fin 3) (Fin 3) ℂ) (hP : Pᵀ * P = 1) (hd : P.det = 1)
        (u₀ : Fin 3 → ℂ),
        (LieSubalgebra.lieSpan ℂ EucLie {⟨hatMat u₀, 0⟩, ⟨0, b1⟩, ⟨0, b2⟩, ⟨0, b3⟩}).map
          (conjEuc P hP 0).toLieHom =
        LieSubalgebra.lieSpan ℂ EucLie {⟨hatMat (P *ᵥ u₀), 0⟩, ⟨0, b1⟩, ⟨0, b2⟩, ⟨0, b3⟩} := by
      intro P hP hd u₀
      refine le_antisymm ?_ ?_
      · rw [LieSubalgebra.map_le_iff_le_comap, LieSubalgebra.lieSpan_le]
        rintro y (rfl | rfl | rfl | rfl)
        · have : conjEuc P hP 0 ⟨hatMat u₀, 0⟩ = ⟨hatMat (P *ᵥ u₀), 0⟩ := by
            apply eucLie_ext
            · change conjO P hP (hatMat u₀) = hatMat (P *ᵥ u₀)
              rw [conjO_hatMat, hd, one_smul]
            · change P *ᵥ 0 - _ *ᵥ 0 = 0; simp
          change conjEuc P hP 0 ⟨hatMat u₀, 0⟩ ∈ LieSubalgebra.lieSpan ℂ EucLie
            {⟨hatMat (P *ᵥ u₀), 0⟩, ⟨0, b1⟩, ⟨0, b2⟩, ⟨0, b3⟩}
          rw [this]; exact LieSubalgebra.subset_lieSpan (by simp)
        · change conjEuc P hP 0 ⟨0, b1⟩ ∈ LieSubalgebra.lieSpan ℂ EucLie
            {⟨hatMat (P *ᵥ u₀), 0⟩, ⟨0, b1⟩, ⟨0, b2⟩, ⟨0, b3⟩}
          rw [conjEuc_zero_vec, mem_euc1_iff]; exact ⟨0, by simp⟩
        · change conjEuc P hP 0 ⟨0, b2⟩ ∈ LieSubalgebra.lieSpan ℂ EucLie
            {⟨hatMat (P *ᵥ u₀), 0⟩, ⟨0, b1⟩, ⟨0, b2⟩, ⟨0, b3⟩}
          rw [conjEuc_zero_vec, mem_euc1_iff]; exact ⟨0, by simp⟩
        · change conjEuc P hP 0 ⟨0, b3⟩ ∈ LieSubalgebra.lieSpan ℂ EucLie
            {⟨hatMat (P *ᵥ u₀), 0⟩, ⟨0, b1⟩, ⟨0, b2⟩, ⟨0, b3⟩}
          rw [conjEuc_zero_vec, mem_euc1_iff]; exact ⟨0, by simp⟩
      · rw [LieSubalgebra.lieSpan_le]
        rintro y (rfl | rfl | rfl | rfl)
        · refine ⟨⟨hatMat u₀, 0⟩, LieSubalgebra.subset_lieSpan (Or.inl rfl), ?_⟩
          change conjEuc P hP 0 ⟨hatMat u₀, 0⟩ = ⟨hatMat (P *ᵥ u₀), 0⟩
          apply eucLie_ext
          · change conjO P hP (hatMat u₀) = hatMat (P *ᵥ u₀)
            rw [conjO_hatMat, hd, one_smul]
          · change P *ᵥ 0 - _ *ᵥ 0 = 0; simp
        · refine ⟨⟨0, Pᵀ *ᵥ b1⟩, (mem_euc1_iff u₀ _).mpr ⟨0, by simp⟩, ?_⟩
          change conjEuc P hP 0 ⟨0, Pᵀ *ᵥ b1⟩ = ⟨0, b1⟩
          rw [conjEuc_zero_vec, Matrix.mulVec_mulVec, mul_eq_one_comm.mp hP, Matrix.one_mulVec]
        · refine ⟨⟨0, Pᵀ *ᵥ b2⟩, (mem_euc1_iff u₀ _).mpr ⟨0, by simp⟩, ?_⟩
          change conjEuc P hP 0 ⟨0, Pᵀ *ᵥ b2⟩ = ⟨0, b2⟩
          rw [conjEuc_zero_vec, Matrix.mulVec_mulVec, mul_eq_one_comm.mp hP, Matrix.one_mulVec]
        · refine ⟨⟨0, Pᵀ *ᵥ b3⟩, (mem_euc1_iff u₀ _).mpr ⟨0, by simp⟩, ?_⟩
          change conjEuc P hP 0 ⟨0, Pᵀ *ᵥ b3⟩ = ⟨0, b3⟩
          rw [conjEuc_zero_vec, Matrix.mulVec_mulVec, mul_eq_one_comm.mp hP, Matrix.one_mulVec]
    by_cases hdot : dot3 u u = 0
    · obtain ⟨P, hP, hd, hPn⟩ := exists_so3_of_isotropic hdot hu0
      refine ⟨1, P, hP, 0, ?_⟩
      rw [canonEuc1_eq, hmap_euc1 P hP hd nVec, hPn, ← hH_eq_euc1]
    · obtain ⟨c, hc⟩ := exists_complex_sqrt (dot3 u u)⁻¹
      have hc0 : c ≠ 0 := fun h => by
        have : (dot3 u u)⁻¹ = 0 := by rw [← hc, h, mul_zero]
        exact hdot (inv_eq_zero.mp this)
      let w₁ : Fin 3 → ℂ := c • u
      have hw₁ : dot3 w₁ w₁ = 1 := by
        rw [dot3_smul_left, dot3_smul_right]
        calc c * (c * dot3 u u) = (c * c) * dot3 u u := by ring
          _ = (dot3 u u)⁻¹ * dot3 u u := by rw [hc]
          _ = 1 := inv_mul_cancel₀ hdot
      obtain ⟨P, hP, hd, hPb⟩ := exists_so3_of_dot_eq_one hw₁
      refine ⟨0, P, hP, 0, ?_⟩
      rw [canonEuc0_eq, hmap_euc1 P hP hd b1, hPb, hH_eq_euc1]
      ext z
      simp only [mem_euc1_iff]
      constructor
      · rintro ⟨a, ha⟩
        refine ⟨a * c⁻¹, ?_⟩
        rw [ha, ← hatMat_smul, ← hatMat_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
      · rintro ⟨a, ha⟩
        refine ⟨a * c, ?_⟩
        rw [ha, ← hatMat_smul, ← hatMat_smul, smul_smul]
  · -- Case (2, 2): finrank I = 2, finrank K = 2
    have hI2 : Module.finrank ℂ I = 2 := by omega
    obtain ⟨P, hP, hd, hI_eq⟩ := exists_so3_conj_borel I hI2
    have hPT : (Pᵀ)ᵀ * Pᵀ = 1 := by rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.mp hP
    let H₁ : LieSubalgebra ℂ EucLie := H.map (conjEuc Pᵀ hPT 0).toLieHom
    have hH₁_fin : Module.finrank ℂ H₁ = 4 := by
      rw [finrank_map_lieEquiv, hH]
    have hH₁_I : H₁.map projO = LieSubalgebra.lieSpan ℂ (o 3) {hatMat hVec, hatMat nVec} := by
      ext A
      simp only [H₁, LieSubalgebra.mem_map, LieEquiv.coe_toLieHom]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        have hxI : x.toO ∈ I := ⟨x, hx, rfl⟩
        rw [hI_eq, LieSubalgebra.mem_map] at hxI
        rcases hxI with ⟨B, hB, hBA⟩
        change conjO Pᵀ hPT x.toO ∈ _
        have heq : B = conjO Pᵀ hPT x.toO := by
          apply (conjO P hP).injective
          change conjO P hP B = conjO P hP (conjO Pᵀ hPT x.toO)
          have hinv : conjO P hP (conjO Pᵀ hPT x.toO) = x.toO := by
            apply omat_ext
            change P * (Pᵀ * x.toO.val * (Pᵀ)ᵀ) * Pᵀ = x.toO.val
            rw [Matrix.transpose_transpose]
            calc P * (Pᵀ * x.toO.val * P) * Pᵀ
                = (P * Pᵀ) * x.toO.val * (P * Pᵀ) := by simp [mul_assoc]
              _ = x.toO.val := by rw [mul_eq_one_comm.mp hP, one_mul, mul_one]
          rw [hinv]; exact hBA
        rwa [← heq]
      · intro hA
        have hPA : conjO P hP A ∈ I := by rw [hI_eq]; exact ⟨A, hA, rfl⟩
        rcases hPA with ⟨x, hx, hxA⟩
        refine ⟨conjEuc Pᵀ hPT 0 x, ⟨x, hx, rfl⟩, ?_⟩
        change conjO Pᵀ hPT x.toO = A
        have hxO : x.toO = conjO P hP A := hxA
        rw [hxO]
        apply omat_ext
        change Pᵀ * (P * A.val * Pᵀ) * P = A.val
        calc Pᵀ * (P * A.val * Pᵀ) * P = (Pᵀ * P) * A.val * (Pᵀ * P) := by simp [mul_assoc]
          _ = A.val := by rw [hP, one_mul, mul_one]
    let K₁ : Submodule ℂ (Fin 3 → ℂ) := Submodule.comap injV H₁.toSubmodule
    have hrk1 : Module.finrank ℂ (H₁.map projO) + Module.finrank ℂ K₁ = 4 :=
      euc_rank_nullity H₁ hH₁_fin
    have hK₁_fin : Module.finrank ℂ K₁ = 2 := by
      rw [hH₁_I, finrank_borel0] at hrk1; omega
    have hK₁_inv : ∀ A ∈ H₁.map projO, ∀ v ∈ K₁, cross (unhat A) v ∈ K₁ := by
      rintro A ⟨x, hx, rfl⟩ v hv
      have hlie : ⁅x, (⟨0, v⟩ : EucLie)⁆ ∈ H₁ := H₁.lie_mem hx hv
      have heq : ⁅x, (⟨0, v⟩ : EucLie)⁆ = ⟨0, cross (unhat x.toO) v⟩ := by
        apply eucLie_ext
        · change ⁅x.toO, (0 : o 3)⁆ = 0; rw [lie_zero]
        · change x.toO.val *ᵥ v - (0 : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ x.vec = cross (unhat x.toO) v
          nth_rw 1 [← hatMat_unhat x.toO]; rw [hatMat_mulVec]; simp
      change (⟨0, cross (unhat x.toO) v⟩ : EucLie) ∈ H₁
      rwa [← heq]
    have hh_mem : hatMat hVec ∈ H₁.map projO := by
      rw [hH₁_I]; exact LieSubalgebra.subset_lieSpan (by simp)
    have hn_mem : hatMat nVec ∈ H₁.map projO := by
      rw [hH₁_I]; exact LieSubalgebra.subset_lieSpan (by simp)
    have hK₁_le : K₁ ≤ Submodule.span ℂ {hVec, nVec} := by
      intro v hv
      obtain ⟨a, b, c, rfl⟩ := hVec_nVec_epVec_basis v
      have hv1 : cross hVec (a • hVec + b • nVec + c • epVec) ∈ K₁ := by
        simpa [unhat_hatMat] using hK₁_inv (hatMat hVec) hh_mem _ hv
      have hv2 : cross hVec (cross hVec (a • hVec + b • nVec + c • epVec)) ∈ K₁ := by
        simpa [unhat_hatMat] using hK₁_inv (hatMat hVec) hh_mem _ hv1
      have hv1_eq : cross hVec (a • hVec + b • nVec + c • epVec) = (-b) • nVec + c • epVec := by
        rw [cross_add_right, cross_add_right, cross_smul_right, cross_smul_right, cross_smul_right,
          cross_self, smul_zero, zero_add, borel_cross_hn, borel_cross_he, smul_neg, neg_smul]
      have hv2_eq : cross hVec ((-b) • nVec + c • epVec) = b • nVec + c • epVec := by
        rw [cross_add_right, cross_smul_right, cross_smul_right, borel_cross_hn, borel_cross_he,
          smul_neg, neg_smul, neg_neg]
      rw [hv1_eq] at hv1 hv2
      rw [hv2_eq] at hv2
      have hce_mem : c • epVec ∈ K₁ := by
        have hadd := K₁.smul_mem (1 / 2 : ℂ) (K₁.add_mem hv1 hv2)
        convert hadd using 1
        ext t; simp; ring
      have hc0 : c = 0 := by
        by_contra hc_ne
        have hep : epVec ∈ K₁ := by
          have := K₁.smul_mem c⁻¹ hce_mem
          rwa [smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at this
        have hhK : hVec ∈ K₁ := by
          simpa [unhat_hatMat, borel_cross_ne] using hK₁_inv (hatMat nVec) hn_mem epVec hep
        have hnK : nVec ∈ K₁ := by
          have h1 := hK₁_inv (hatMat nVec) hn_mem hVec hhK
          rw [unhat_hatMat, cross_anticomm, borel_cross_hn, neg_neg] at h1
          exact h1
        have hK_top : K₁ = ⊤ := by
          rw [eq_top_iff]
          intro w _
          obtain ⟨a', b', c', rfl⟩ := hVec_nVec_epVec_basis w
          exact K₁.add_mem (K₁.add_mem (K₁.smul_mem a' hhK) (K₁.smul_mem b' hnK))
            (K₁.smul_mem c' hep)
        rw [hK_top, finrank_top, Module.finrank_fin_fun] at hK₁_fin
        omega
      rw [hc0, zero_smul, add_zero, Submodule.mem_span_pair]
      exact ⟨a, b, rfl⟩
    have hK₁_eq : K₁ = Submodule.span ℂ {hVec, nVec} := by
      refine Submodule.eq_of_le_of_finrank_eq hK₁_le ?_
      have hspan_fin : Module.finrank ℂ (Submodule.span ℂ {hVec, nVec}) = 2 := by
        have hli : LinearIndependent ℂ ![hVec, nVec] := by
          rw [Fintype.linearIndependent_iff]
          intro g hg
          rw [Fin.sum_univ_two] at hg
          have h0 := congrFun hg 0
          have h1 := congrFun hg 1
          simp [hVec, nVec] at h0 h1
          have hg0 : g 0 = 0 := h0
          intro t; fin_cases t <;> assumption
        have hset : Set.range ![hVec, nVec] = {hVec, nVec} := by ext z; simp; tauto
        rw [← hset, finrank_span_eq_card hli, Fintype.card_fin]
      rw [hK₁_fin, hspan_fin]
    have hhK : (⟨0, hVec⟩ : EucLie) ∈ H₁ := by
      change hVec ∈ K₁; rw [hK₁_eq]; exact Submodule.subset_span (by simp)
    have hnK : (⟨0, nVec⟩ : EucLie) ∈ H₁ := by
      change nVec ∈ K₁; rw [hK₁_eq]; exact Submodule.subset_span (by simp)
    rcases hh_mem with ⟨⟨Ah, wh⟩, hAh_mem, hAh_eq⟩
    change Ah = hatMat hVec at hAh_eq; subst hAh_eq
    rcases hn_mem with ⟨⟨An, wn⟩, hAn_mem, hAn_eq⟩
    change An = hatMat nVec at hAn_eq; subst hAn_eq
    obtain ⟨ah, bh, c₁, hwh⟩ := hVec_nVec_epVec_basis wh
    obtain ⟨an, bn, c₂, hwn⟩ := hVec_nVec_epVec_basis wn
    have hmem_h : (⟨hatMat hVec, c₁ • epVec⟩ : EucLie) ∈ H₁ := by
      have hsub := H₁.sub_mem hAh_mem (H₁.add_mem (H₁.smul_mem ah hhK) (H₁.smul_mem bh hnK))
      convert hsub using 1
      apply eucLie_ext
      · change hatMat hVec = hatMat hVec - (ah • 0 + bh • 0); simp
      · change c₁ • epVec = wh - (ah • hVec + bh • nVec); rw [hwh]; ext t; simp
    have hmem_n : (⟨hatMat nVec, c₂ • epVec⟩ : EucLie) ∈ H₁ := by
      have hsub := H₁.sub_mem hAn_mem (H₁.add_mem (H₁.smul_mem an hhK) (H₁.smul_mem bn hnK))
      convert hsub using 1
      apply eucLie_ext
      · change hatMat nVec = hatMat nVec - (an • 0 + bn • 0); simp
      · change c₂ • epVec = wn - (an • hVec + bn • nVec); rw [hwn]; ext t; simp
    have hc₂ : c₂ = 0 := by
      have hbr : ⁅(⟨hatMat hVec, c₁ • epVec⟩ : EucLie), (⟨hatMat nVec, c₂ • epVec⟩ : EucLie)⁆ ∈ H₁ :=
        H₁.lie_mem hmem_h hmem_n
      have hbr_eq : ⁅(⟨hatMat hVec, c₁ • epVec⟩ : EucLie), (⟨hatMat nVec, c₂ • epVec⟩ : EucLie)⁆ =
          ⟨-hatMat nVec, c₂ • epVec - c₁ • hVec⟩ := by
        rw [euc_bracket_hat, borel_cross_hn, cross_smul_right, borel_cross_he,
          cross_smul_right, borel_cross_ne, hatMat_neg]
      rw [hbr_eq] at hbr
      have hsum : (⟨-hatMat nVec, c₂ • epVec - c₁ • hVec⟩ : EucLie) +
          ⟨hatMat nVec, c₂ • epVec⟩ + c₁ • ⟨0, hVec⟩ ∈ H₁ :=
        H₁.add_mem (H₁.add_mem hbr hmem_n) (H₁.smul_mem c₁ hhK)
      have h0eq : (⟨-hatMat nVec, c₂ • epVec - c₁ • hVec⟩ : EucLie) +
          ⟨hatMat nVec, c₂ • epVec⟩ + c₁ • ⟨0, hVec⟩ = ⟨0, (2 * c₂) • epVec⟩ := by
        apply eucLie_ext
        · change -hatMat nVec + hatMat nVec + c₁ • 0 = 0; simp
        · change (c₂ • epVec - c₁ • hVec) + c₂ • epVec + c₁ • hVec = (2 * c₂) • epVec
          ext t; simp; ring
      rw [h0eq] at hsum
      have h2c : (2 * c₂) • epVec ∈ K₁ := hsum
      rw [hK₁_eq, Submodule.mem_span_pair] at h2c
      rcases h2c with ⟨a', b', hab'⟩
      have hlin : a' • hVec + b' • nVec + (-(2 * c₂)) • epVec = 0 := by
        rw [hab']; ext t; simp
      have hc0 := (hVec_nVec_epVec_li hlin).2.2
      linear_combination -hc0 / 2
    rw [hc₂, zero_smul] at hmem_n
    let c_tr : Fin 3 → ℂ := (-c₁) • epVec
    have h1_orth : ((1 : Matrix (Fin 3) (Fin 3) ℂ)ᵀ * 1) = 1 := by simp
    let e_tr := conjEuc (1 : Matrix (Fin 3) (Fin 3) ℂ) h1_orth c_tr
    have hsub_le : (canonEuc 2).map e_tr.toLieHom ≤ H₁ := by
      rw [LieSubalgebra.map_le_iff_le_comap, canonEuc, LieSubalgebra.lieSpan_le]
      rintro y (rfl | rfl | rfl | rfl)
      · change e_tr ⟨hatMat ![(-Complex.I : ℂ), 0, 0], 0⟩ ∈ H₁
        have heq : e_tr ⟨hatMat ![(-Complex.I : ℂ), 0, 0], 0⟩ = ⟨hatMat hVec, c₁ • epVec⟩ := by
          have hcO : conjO (1 : Matrix (Fin 3) (Fin 3) ℂ) h1_orth
              (hatMat ![(-Complex.I : ℂ), 0, 0]) = hatMat hVec := by
            apply omat_ext; change (1 : Matrix (Fin 3) (Fin 3) ℂ) * _ * 1ᵀ = _
            simp [hVec_eq]
          apply eucLie_ext
          · exact hcO
          · change (1 : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ 0 -
                (conjO 1 h1_orth (hatMat _)).val *ᵥ c_tr = c₁ • epVec
            rw [hcO, Matrix.mulVec_zero, zero_sub, hatMat_mulVec]
            dsimp only [c_tr]
            rw [cross_smul_right, borel_cross_he]
            ext t; simp
        rw [heq]; exact hmem_h
      · change e_tr ⟨hatMat ![(0 : ℂ), 1, Complex.I], 0⟩ ∈ H₁
        have heq : e_tr ⟨hatMat ![(0 : ℂ), 1, Complex.I], 0⟩ =
            ⟨hatMat nVec, 0⟩ + c₁ • ⟨0, hVec⟩ := by
          have hcO : conjO (1 : Matrix (Fin 3) (Fin 3) ℂ) h1_orth
              (hatMat ![(0 : ℂ), 1, Complex.I]) = hatMat nVec := by
            apply omat_ext; change (1 : Matrix (Fin 3) (Fin 3) ℂ) * _ * 1ᵀ = _
            simp [nVec_eq]
          apply eucLie_ext
          · change conjO 1 h1_orth (hatMat _) = hatMat nVec + c₁ • 0
            rw [smul_zero, add_zero]; exact hcO
          · change (1 : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ 0 -
                (conjO 1 h1_orth (hatMat _)).val *ᵥ c_tr = 0 + c₁ • hVec
            rw [hcO, Matrix.mulVec_zero, zero_sub, hatMat_mulVec]
            dsimp only [c_tr]
            rw [cross_smul_right, borel_cross_ne]
            ext t; simp
        rw [heq]; exact H₁.add_mem hmem_n (H₁.smul_mem c₁ hhK)
      · change e_tr ⟨0, ![(-Complex.I : ℂ), 0, 0]⟩ ∈ H₁
        rw [conjEuc_zero_vec, Matrix.one_mulVec, ← hVec_eq]; exact hhK
      · change e_tr ⟨0, ![(0 : ℂ), 1, Complex.I]⟩ ∈ H₁
        rw [conjEuc_zero_vec, Matrix.one_mulVec, ← nVec_eq]; exact hnK
    have hH₁_eq : (canonEuc 2).map e_tr.toLieHom = H₁ :=
      lieSubalgebra_eq_of_le_of_finrank_eq hsub_le
        (by rw [finrank_map_lieEquiv, finrank_canonEuc 2, hH₁_fin])
    refine ⟨2, P, hP, P *ᵥ c_tr, ?_⟩
    have hback : H = H₁.map (conjEuc P hP 0).toLieHom := by
      ext x
      simp only [H₁, LieSubalgebra.mem_map, LieEquiv.coe_toLieHom]
      constructor
      · intro hx
        refine ⟨conjEuc Pᵀ hPT 0 x, ⟨x, hx, rfl⟩, ?_⟩
        apply eucLie_ext
        · change conjO P hP (conjO Pᵀ hPT x.toO) = x.toO
          apply omat_ext
          change P * (Pᵀ * x.toO.val * (Pᵀ)ᵀ) * Pᵀ = x.toO.val
          rw [Matrix.transpose_transpose]
          calc P * (Pᵀ * x.toO.val * P) * Pᵀ
              = (P * Pᵀ) * x.toO.val * (P * Pᵀ) := by simp [mul_assoc]
            _ = x.toO.val := by rw [mul_eq_one_comm.mp hP, one_mul, mul_one]
        · change P *ᵥ (Pᵀ *ᵥ x.vec - _ *ᵥ 0) - _ *ᵥ 0 = x.vec
          simp [Matrix.mulVec_mulVec, mul_eq_one_comm.mp hP]
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        have heq : conjEuc P hP 0 (conjEuc Pᵀ hPT 0 y) = y := by
          apply eucLie_ext
          · change conjO P hP (conjO Pᵀ hPT y.toO) = y.toO
            apply omat_ext
            change P * (Pᵀ * y.toO.val * (Pᵀ)ᵀ) * Pᵀ = y.toO.val
            rw [Matrix.transpose_transpose]
            calc P * (Pᵀ * y.toO.val * P) * Pᵀ
                = (P * Pᵀ) * y.toO.val * (P * Pᵀ) := by simp [mul_assoc]
              _ = y.toO.val := by rw [mul_eq_one_comm.mp hP, one_mul, mul_one]
          · change P *ᵥ (Pᵀ *ᵥ y.vec - _ *ᵥ 0) - _ *ᵥ 0 = y.vec
            simp [Matrix.mulVec_mulVec, mul_eq_one_comm.mp hP]
        rwa [heq]
    rw [hback, ← hH₁_eq]
    ext x
    simp only [LieSubalgebra.mem_map, LieEquiv.coe_toLieHom]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y, hy, conjEuc_comp_trans P hP c_tr y⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨e_tr y, ⟨y, hy, rfl⟩, (conjEuc_comp_trans P hP c_tr y).symm⟩

lemma canonEuc_unique (i j : Fin 3)
    (P Q : Matrix (Fin 3) (Fin 3) ℂ) (hP : Pᵀ * P = 1) (hQ : Qᵀ * Q = 1) (c d : Fin 3 → ℂ)
    (heq : (canonEuc i).map (conjEuc P hP c).toLieHom =
      (canonEuc j).map (conjEuc Q hQ d).toLieHom) :
    i = j := by
  have hproj_fin : ∀ (k : Fin 3) (R : Matrix (Fin 3) (Fin 3) ℂ) (hR : Rᵀ * R = 1)
      (v : Fin 3 → ℂ),
      Module.finrank ℂ (((canonEuc k).map (conjEuc R hR v).toLieHom).map projO) =
        Module.finrank ℂ ((canonEuc k).map projO) := by
    intro k R hR v
    have hmap : (((canonEuc k).map (conjEuc R hR v).toLieHom).map projO) =
        ((canonEuc k).map projO).map (conjO R hR).toLieHom := by
      ext A
      simp only [LieSubalgebra.mem_map, LieEquiv.coe_toLieHom]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x.toO, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨conjEuc R hR v x, ⟨x, hx, rfl⟩, rfl⟩
    rw [hmap, finrank_map_lieEquiv]
  have hp0 : Module.finrank ℂ ((canonEuc 0).map projO) = 1 := by
    have h0 : (canonEuc 0).map projO = LieSubalgebra.lieSpan ℂ (o 3) {hatMat b1} := by
      ext A
      simp only [LieSubalgebra.mem_map, mem_lieSpan_singleton_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [canonEuc0_eq, mem_euc1_iff] at hx; exact hx
      · rintro ⟨a, rfl⟩
        refine ⟨a • ⟨hatMat b1, 0⟩, ?_, rfl⟩
        rw [canonEuc0_eq, mem_euc1_iff]; exact ⟨a, rfl⟩
    rw [h0]
    exact finrank_lieSpan_singleton _ (fun h => by
      have h0 : unhat (0 : o 3) = 0 := by ext k; fin_cases k <;> rfl
      have := congrFun (congrArg unhat h) 0
      rw [unhat_hatMat, h0] at this; simp [b1] at this)
  have hp1 : Module.finrank ℂ ((canonEuc 1).map projO) = 1 := by
    have h1 : (canonEuc 1).map projO = LieSubalgebra.lieSpan ℂ (o 3) {hatMat nVec} := by
      ext A
      simp only [LieSubalgebra.mem_map, mem_lieSpan_singleton_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [canonEuc1_eq, mem_euc1_iff] at hx; exact hx
      · rintro ⟨a, rfl⟩
        refine ⟨a • ⟨hatMat nVec, 0⟩, ?_, rfl⟩
        rw [canonEuc1_eq, mem_euc1_iff]; exact ⟨a, rfl⟩
    rw [h1]
    exact finrank_lieSpan_singleton _ (fun h => by
      have h0 : unhat (0 : o 3) = 0 := by ext k; fin_cases k <;> rfl
      have := congrFun (congrArg unhat h) 1
      rw [unhat_hatMat, h0] at this; simp [nVec] at this)
  have hp2 : Module.finrank ℂ ((canonEuc 2).map projO) = 2 := by
    have h2 : (canonEuc 2).map projO =
        LieSubalgebra.lieSpan ℂ (o 3) {hatMat hVec, hatMat nVec} := by
      ext A
      simp only [LieSubalgebra.mem_map, mem_borel0_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨a₁, b₁, _, _, rfl⟩ := (mem_canonEuc2_iff x).mp hx
        exact ⟨a₁, b₁, rfl⟩
      · rintro ⟨a, b, rfl⟩
        refine ⟨⟨a • hatMat hVec + b • hatMat nVec, 0⟩, ?_, rfl⟩
        rw [mem_canonEuc2_iff]
        refine ⟨a, b, 0, 0, ?_⟩
        apply eucLie_ext
        · rfl
        · change (0 : Fin 3 → ℂ) = (0 : ℂ) • hVec + (0 : ℂ) • nVec; simp
    rw [h2, finrank_borel0]
  let isNilp3 (H : LieSubalgebra ℂ EucLie) : Prop :=
    ∀ x₁ ∈ H, ∀ x₂ ∈ H, ∀ x₃ ∈ H, ∀ x₄ ∈ H, ⁅x₁, ⁅x₂, ⁅x₃, x₄⁆⁆⁆ = 0
  have hNilp3_map : ∀ (H : LieSubalgebra ℂ EucLie) (R : Matrix (Fin 3) (Fin 3) ℂ) (hR : Rᵀ * R = 1)
      (v : Fin 3 → ℂ),
      isNilp3 (H.map (conjEuc R hR v).toLieHom) ↔ isNilp3 H := by
    intro H R hR v
    constructor
    · intro hn x₁ h₁ x₂ h₂ x₃ h₃ x₄ h₄
      apply (conjEuc R hR v).injective
      rw [map_zero]
      simp only [LieHom.map_lie]
      exact hn _ ⟨x₁, h₁, rfl⟩ _ ⟨x₂, h₂, rfl⟩ _ ⟨x₃, h₃, rfl⟩ _ ⟨x₄, h₄, rfl⟩
    · intro hn
      rintro _ ⟨x₁, h₁, rfl⟩ _ ⟨x₂, h₂, rfl⟩ _ ⟨x₃, h₃, rfl⟩ _ ⟨x₄, h₄, rfl⟩
      change ⁅(conjEuc R hR v).toLieHom x₁,
        ⁅(conjEuc R hR v).toLieHom x₂,
          ⁅(conjEuc R hR v).toLieHom x₃, (conjEuc R hR v).toLieHom x₄⁆⁆⁆ = 0
      rw [← LieHom.map_lie, ← LieHom.map_lie, ← LieHom.map_lie,
        hn x₁ h₁ x₂ h₂ x₃ h₃ x₄ h₄, map_zero]
  have hNilp1 : isNilp3 (canonEuc 1) := by
    rw [canonEuc1_eq]
    intro x₁ h₁ x₂ h₂ x₃ h₃ x₄ h₄
    obtain ⟨a₁, ha₁⟩ := (mem_euc1_iff nVec x₁).mp h₁
    obtain ⟨a₂, ha₂⟩ := (mem_euc1_iff nVec x₂).mp h₂
    obtain ⟨a₃, ha₃⟩ := (mem_euc1_iff nVec x₃).mp h₃
    obtain ⟨a₄, ha₄⟩ := (mem_euc1_iff nVec x₄).mp h₄
    have h34 : ⁅x₃.toO, x₄.toO⁆ = 0 := by
      rw [ha₃, ha₄, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
    apply eucLie_ext
    · change ⁅x₁.toO, ⁅x₂.toO, ⁅x₃.toO, x₄.toO⁆⁆⁆ = 0
      rw [h34, lie_zero, lie_zero]
    · have hx34 : ⁅x₃, x₄⁆ = ⟨0, ⁅x₃, x₄⁆.vec⟩ := by apply eucLie_ext <;> [exact h34; rfl]
      have hact : ∀ (a : ℂ) (x : EucLie) (w : Fin 3 → ℂ), x.toO = a • hatMat nVec →
          ⁅x, (⟨0, w⟩ : EucLie)⁆ = ⟨0, a • cross nVec w⟩ := by
        intro a x w hx
        apply eucLie_ext
        · change ⁅x.toO, (0 : o 3)⁆ = 0; rw [lie_zero]
        · change x.toO.val *ᵥ w - (0 : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ x.vec = a • cross nVec w
          rw [hx, Matrix.zero_mulVec, sub_zero]
          change (a • (hatMat nVec).val) *ᵥ w = a • cross nVec w
          rw [Matrix.smul_mulVec, hatMat_mulVec]
      rw [hx34, hact a₂ x₂ _ ha₂, hact a₁ x₁ _ ha₁]
      change a₁ • cross nVec (a₂ • cross nVec ⁅x₃, x₄⁆.vec) = (0 : Fin 3 → ℂ)
      rw [cross_smul_right, smul_smul]
      have hn3 : ∀ v : Fin 3 → ℂ, cross nVec (cross nVec (cross nVec v)) = 0 := by
        intro v
        have hdot : dot3 nVec nVec = 0 := by
          simp only [dot3, nVec]; ring_nf; simp only [Complex.I_sq]; ring
        rw [cross_cross, hdot, zero_smul, sub_zero, dot3_cross_swap, cross_self]
        simp [dot3]
      have hx34v : ⁅x₃, x₄⁆.vec = a₃ • cross nVec x₄.vec - a₄ • cross nVec x₃.vec := by
        change x₃.toO.val *ᵥ x₄.vec - x₄.toO.val *ᵥ x₃.vec = _
        rw [ha₃, ha₄]
        change (a₃ • (hatMat nVec).val) *ᵥ x₄.vec - (a₄ • (hatMat nVec).val) *ᵥ x₃.vec = _
        rw [Matrix.smul_mulVec, Matrix.smul_mulVec, hatMat_mulVec, hatMat_mulVec]
      rw [hx34v, cross_sub_right, cross_smul_right, cross_smul_right, cross_sub_right,
        cross_smul_right, cross_smul_right, hn3, hn3, smul_zero, smul_zero, sub_self, smul_zero]
  have hNotNilp0 : ¬ isNilp3 (canonEuc 0) := by
    intro hn
    have hg0 : (⟨hatMat b1, 0⟩ : EucLie) ∈ canonEuc 0 := by
      rw [canonEuc0_eq]; exact LieSubalgebra.subset_lieSpan (by simp)
    have hg2 : (⟨0, b2⟩ : EucLie) ∈ canonEuc 0 := by
      rw [canonEuc0_eq]; exact LieSubalgebra.subset_lieSpan (by simp)
    have hz := hn _ hg0 _ hg0 _ hg0 _ hg2
    have hb1_act : ∀ w : Fin 3 → ℂ,
        ⁅(⟨hatMat b1, 0⟩ : EucLie), (⟨0, w⟩ : EucLie)⁆ = ⟨0, cross b1 w⟩ := by
      intro w
      apply eucLie_ext
      · change ⁅hatMat b1, (0 : o 3)⁆ = 0; rw [lie_zero]
      · change (hatMat b1).val *ᵥ w - (0 : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ 0 = cross b1 w
        rw [hatMat_mulVec, Matrix.zero_mulVec, sub_zero]
    have hc12 : cross b1 b2 = b3 := by ext t; fin_cases t <;> simp [cross, b1, b2, b3]
    have hc13 : cross b1 b3 = -b2 := by ext t; fin_cases t <;> simp [cross, b1, b2, b3]
    rw [hb1_act, hb1_act, hb1_act, hc12, hc13, cross_neg_right, hc12] at hz
    have h2 := congrFun (congrArg EucLie.vec hz) 2
    simp [b3] at h2
    change (-1 : ℂ) = (0 : Fin 3 → ℂ) 2 at h2
    simp at h2
  have hproj_eq : Module.finrank ℂ ((canonEuc i).map projO) =
      Module.finrank ℂ ((canonEuc j).map projO) := by
    rw [← hproj_fin i P hP c, heq, hproj_fin j Q hQ d]
  have hNilp_iff : isNilp3 (canonEuc i) ↔ isNilp3 (canonEuc j) := by
    rw [← hNilp3_map (canonEuc i) P hP c, heq, hNilp3_map (canonEuc j) Q hQ d]
  fin_cases i <;> fin_cases j <;> simp only [fin3_val0, fin3_val1, fin3_val2] at hproj_eq hNilp_iff
  · rfl
  · exfalso; exact hNotNilp0 (hNilp_iff.mpr hNilp1)
  · exfalso; rw [hp0, hp2] at hproj_eq; omega
  · exfalso; exact hNotNilp0 (hNilp_iff.mp hNilp1)
  · rfl
  · exfalso; rw [hp1, hp2] at hproj_eq; omega
  · exfalso; rw [hp2, hp0] at hproj_eq; omega
  · exfalso; rw [hp2, hp1] at hproj_eq; omega
  · rfl

end EucClassification

section MainAssembly

theorem part_main : type_of% @OMA.S_mo_369502.main := by
  refine ⟨finrank_canonO4, ?_, finrank_canonEuc, ?_⟩
  · intro H
    constructor
    · intro hH
      obtain ⟨i, P, hP, hi⟩ := canonO4_existence H hH
      refine ⟨i, ⟨P, hP, hi⟩, ?_⟩
      rintro j ⟨Q, hQ, hj⟩
      exact (canonO4_unique i j P Q hP hQ (hi.symm.trans hj)).symm
    · rintro ⟨i, ⟨P, hP, rfl⟩, _⟩
      rw [finrank_map_lieEquiv, finrank_canonO4 i]
  · intro H
    constructor
    · intro hH
      obtain ⟨i, P, hP, c, hi⟩ := canonEuc_existence H hH
      refine ⟨i, ⟨P, hP, c, hi⟩, ?_⟩
      rintro j ⟨Q, hQ, d, hj⟩
      exact (canonEuc_unique i j P Q hP hQ c d (hi.symm.trans hj)).symm
    · rintro ⟨i, ⟨P, hP, c, rfl⟩, _⟩
      rw [finrank_map_lieEquiv, finrank_canonEuc i]

end MainAssembly

end OMA.Proof_mo_369502

theorem OMA.solution : type_of% @OMA.S_mo_369502.main :=
  OMA.Proof_mo_369502.part_main
