import OMAStatements.S_mo_163354

namespace OMA.P_mo_163354

open OMA.S_mo_163354 Polynomial

/-- `2 × 2` matrices over `ℝ[X]`. -/
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ[X]

/-- The common image of all braid generators. -/
noncomputable def M : Mat := !![X, 1; 1, 0]

/-- The inverse of `M`. -/
noncomputable def Minv : Mat := !![0, 1; 1, -X]

/-- `M` as a unit of the matrix ring. -/
noncomputable def U : Matˣ :=
  ⟨M, Minv,
    by ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two]⟩

lemma M_sub : M - Minv = (X : ℝ[X]) • (1 : Mat) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [M, Minv]

lemma rels (n : ℕ) :
    ∀ r ∈ braidRels n, FreeGroup.lift (fun _ : Fin (n - 1) => U) r = 1 := by
  rintro r ⟨i, j, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ <;>
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of] <;> group

/-- The representation of `B n` sending every Artin generator to `M`. -/
noncomputable def F (n : ℕ) : B n →* Matˣ := PresentedGroup.toGroup (rels n)

lemma F_σ {n : ℕ} (i : Fin (n - 1)) : F n (σ i) = U :=
  PresentedGroup.toGroup.of (rels n)

lemma key (n : ℕ) (u v : B n) (i : Fin (n - 1)) :
    ((F n (u * σ i * v) : Matˣ) : Mat) - ((F n (u * (σ i)⁻¹ * v) : Matˣ) : Mat)
      = (X : ℝ[X]) • ((F n (u * v) : Matˣ) : Mat) := by
  have h1 : ((F n (u * σ i * v) : Matˣ) : Mat)
      = ((F n u : Matˣ) : Mat) * M * ((F n v : Matˣ) : Mat) := by
    rw [map_mul, map_mul, F_σ]; rfl
  have h2 : ((F n (u * (σ i)⁻¹ * v) : Matˣ) : Mat)
      = ((F n u : Matˣ) : Mat) * Minv * ((F n v : Matˣ) : Mat) := by
    rw [map_mul, map_mul, map_inv, F_σ]; rfl
  have h3 : ((F n (u * v) : Matˣ) : Mat)
      = ((F n u : Matˣ) : Mat) * ((F n v : Matˣ) : Mat) := by
    rw [map_mul]; rfl
  rw [h1, h2, h3, ← sub_mul, ← mul_sub, M_sub, mul_smul_comm, mul_one, smul_mul_assoc]

/-- The diagonal entries of the representation: two solutions of the skein relation. -/
noncomputable def fj (n : ℕ) (j : Fin 2) : B n → ℝ[X] :=
  fun b => ((F n b : Matˣ) : Mat) j j

lemma fj_sol (n : ℕ) (j : Fin 2) :
    fj n j 1 = 1 ∧ ∀ (u v : B n) (i : Fin (n - 1)),
      fj n j (u * σ i * v) - fj n j (u * (σ i)⁻¹ * v) = X * fj n j (u * v) := by
  refine ⟨?_, fun u v i => ?_⟩
  · simp [fj]
  · have h := congrFun (congrFun (key n u v i) j) j
    simpa only [fj, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using h

lemma fj_σ {n : ℕ} (j : Fin 2) (i : Fin (n - 1)) : fj n j (σ i) = M j j := by
  unfold fj
  rw [F_σ]
  rfl

end OMA.P_mo_163354

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_163354.main) := by
  rintro ⟨n, hn, h | h⟩
  · obtain ⟨f, ⟨h1, h2⟩, -⟩ := h
    have h3 := congrArg (Polynomial.eval 0) (h2 1 1 ⟨0, by omega⟩)
    simp [h1] at h3
  · have h01 := h.unique (OMA.P_mo_163354.fj_sol n 0) (OMA.P_mo_163354.fj_sol n 1)
    have h3 := congrFun h01 (OMA.S_mo_163354.σ ⟨0, by omega⟩)
    rw [OMA.P_mo_163354.fj_σ, OMA.P_mo_163354.fj_σ] at h3
    simp [OMA.P_mo_163354.M] at h3
