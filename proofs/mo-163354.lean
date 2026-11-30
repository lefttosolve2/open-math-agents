import OMAStatements.S_mo_163354

namespace OMA.P_mo_163354

open Polynomial OMA.S_mo_163354

private noncomputable def M : Matrix (Fin 2) (Fin 2) ℝ[X] :=
  ![![X, 1], ![1, 0]]

private noncomputable def Minv : Matrix (Fin 2) (Fin 2) ℝ[X] :=
  ![![0, 1], ![1, -X]]

private lemma M_mul_Minv : M * Minv = 1 := by
  apply Matrix.ext; intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [M, Minv]

private lemma Minv_mul_M : Minv * M = 1 := by
  apply Matrix.ext; intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [M, Minv]

private noncomputable def U : (Matrix (Fin 2) (Fin 2) ℝ[X])ˣ :=
  ⟨M, Minv, M_mul_Minv, Minv_mul_M⟩

private lemma M_sub_Minv : M - Minv = (X : ℝ[X]) • (1 : Matrix (Fin 2) (Fin 2) ℝ[X]) := by
  apply Matrix.ext; intro i j
  rw [Matrix.sub_apply, Matrix.smul_apply]
  fin_cases i <;> fin_cases j <;> simp [M, Minv]

private noncomputable def braidHom (n : ℕ) : B n →* (Matrix (Fin 2) (Fin 2) ℝ[X])ˣ :=
  PresentedGroup.toGroup (f := fun _ : Fin (n - 1) => U) (by
    intro r hr
    rcases hr with ⟨i, j, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> simp)

private noncomputable def skeinSol (n : ℕ) (c : ℝ[X]) (w : B n) : ℝ[X] :=
  ((braidHom n w : Matrix (Fin 2) (Fin 2) ℝ[X]).mulVec ![c, 1]) 1

private lemma skeinSol_one (n : ℕ) (c : ℝ[X]) : skeinSol n c 1 = 1 := by
  simp [skeinSol]

private lemma skeinSol_sigma (n : ℕ) (c : ℝ[X]) (i : Fin (n - 1)) :
    skeinSol n c (σ i) = c := by
  simp [skeinSol, σ, braidHom, U, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma skeinSol_rel (n : ℕ) (c : ℝ[X]) (u v : B n) (i : Fin (n - 1)) :
    skeinSol n c (u * σ i * v) - skeinSol n c (u * (σ i)⁻¹ * v) = X * skeinSol n c (u * v) := by
  unfold skeinSol
  have hσ : (braidHom n (σ i) : Matrix (Fin 2) (Fin 2) ℝ[X]) = M := by
    simp [σ, braidHom, U]
  have hσinv : (braidHom n (σ i)⁻¹ : Matrix (Fin 2) (Fin 2) ℝ[X]) = Minv := by
    rw [map_inv]
    simp [σ, braidHom, U]
  set A : Matrix (Fin 2) (Fin 2) ℝ[X] := (braidHom n u : Matrix (Fin 2) (Fin 2) ℝ[X])
  set C : Matrix (Fin 2) (Fin 2) ℝ[X] := (braidHom n v : Matrix (Fin 2) (Fin 2) ℝ[X])
  have h1 : (braidHom n (u * σ i * v) : Matrix (Fin 2) (Fin 2) ℝ[X]) = A * M * C := by
    simp only [map_mul, Units.val_mul, hσ, A, C]
  have h2 : (braidHom n (u * (σ i)⁻¹ * v) : Matrix (Fin 2) (Fin 2) ℝ[X]) = A * Minv * C := by
    simp only [map_mul, Units.val_mul, hσinv, A, C]
  have h3 : (braidHom n (u * v) : Matrix (Fin 2) (Fin 2) ℝ[X]) = A * C := by
    simp only [map_mul, Units.val_mul, A, C]
  rw [h1, h2, h3]
  have hmat : A * M * C - A * Minv * C = (X : ℝ[X]) • (A * C) := by
    calc A * M * C - A * Minv * C = A * (M - Minv) * C := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = A * ((X : ℝ[X]) • (1 : Matrix (Fin 2) (Fin 2) ℝ[X])) * C := by rw [M_sub_Minv]
      _ = (X : ℝ[X]) • (A * C) := by simp [Matrix.mul_smul, Matrix.smul_mul]
  have hvec : (A * M * C).mulVec ![c, 1] - (A * Minv * C).mulVec ![c, 1] =
      (X : ℝ[X]) • ((A * C).mulVec ![c, 1]) := by
    rw [← Matrix.sub_mulVec, hmat]
    funext k; fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have h1' := congrFun hvec 1
  simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using h1'

end OMA.P_mo_163354

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_163354.main) := by
  rintro ⟨n, hn, h1 | h2⟩
  · rcases h1 with ⟨f, ⟨hf1, hfrel⟩, _⟩
    let i0 : Fin (n - 1) := ⟨0, by omega⟩
    have h0 := hfrel 1 1 i0
    rw [one_mul, hf1] at h0
    have hev := congrArg (Polynomial.eval (0 : ℝ)) h0
    simp at hev
  · rcases h2 with ⟨f, _, huniq⟩
    let i0 : Fin (n - 1) := ⟨0, by omega⟩
    have h0 := huniq (OMA.P_mo_163354.skeinSol n 0)
      ⟨OMA.P_mo_163354.skeinSol_one n 0, OMA.P_mo_163354.skeinSol_rel n 0⟩
    have h1 := huniq (OMA.P_mo_163354.skeinSol n 1)
      ⟨OMA.P_mo_163354.skeinSol_one n 1, OMA.P_mo_163354.skeinSol_rel n 1⟩
    have heq : OMA.P_mo_163354.skeinSol n 0 (OMA.S_mo_163354.σ i0) =
        OMA.P_mo_163354.skeinSol n 1 (OMA.S_mo_163354.σ i0) := by
      rw [h0, h1]
    rw [OMA.P_mo_163354.skeinSol_sigma, OMA.P_mo_163354.skeinSol_sigma] at heq
    exact zero_ne_one heq
