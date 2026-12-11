import OMAStatements.S_mo_52430

open Polynomial OMA.S_mo_52430

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_52430.main) := by
  rintro ⟨F, hcomp, hinj, hconst⟩
  let e₀ : E := Polynomial.aeval (0 : A)
  let s₂ : E := Polynomial.aeval (Polynomial.C (2 : ℚ) * Polynomial.X)
  let s₂_inv : E := Polynomial.aeval (Polynomial.C ((2 : ℚ)⁻¹) * Polynomial.X)
  have hs₂_left : Function.LeftInverse s₂_inv s₂ := by
    intro p
    have hc : s₂_inv.comp s₂ = AlgHom.id ℚ A := by
      apply Polynomial.algHom_ext
      simp only [AlgHom.comp_apply, AlgHom.id_apply, s₂, s₂_inv, aeval_X, map_mul, aeval_C]
      change Polynomial.C (2 : ℚ) * (Polynomial.C ((2 : ℚ)⁻¹) * Polynomial.X) = Polynomial.X
      rw [← mul_assoc, ← map_mul]
      norm_num
    exact AlgHom.congr_fun hc p
  have hs₂_inj : Function.Injective s₂ := hs₂_left.injective
  have he₀_comp : e₀.comp s₂ = e₀ := by
    apply Polynomial.algHom_ext
    simp [e₀, s₂]
  have h2ne : (2 : ℚ) ≠ 0 := by norm_num
  have hC2ne : Polynomial.C (2 : ℚ) ≠ 0 := Polynomial.C_ne_zero.mpr h2ne
  have hXne : (Polynomial.X : A) ≠ 0 := Polynomial.X_ne_zero
  have h1 := hcomp e₀ s₂ (u Polynomial.X hXne)
  rw [he₀_comp, hinj s₂ hs₂_inj Polynomial.X hXne] at h1
  have hs₂X : s₂ Polynomial.X = Polynomial.C (2 : ℚ) * Polynomial.X := by simp [s₂]
  have hu_mul : u (s₂ Polynomial.X) (fun hz => hXne (hs₂_inj (hz.trans (map_zero s₂).symm))) =
      u (Polynomial.C (2 : ℚ)) hC2ne * u Polynomial.X hXne := by
    apply Units.ext
    simp [u, hs₂X, map_mul]
  rw [hu_mul, map_mul, hconst e₀ (2 : ℚ) h2ne] at h1
  have hu1 : u (Polynomial.C (2 : ℚ)) hC2ne = 1 := by
    exact mul_right_cancel (b := F e₀ (u Polynomial.X hXne)) (by simpa using h1.symm)
  have hval : (algebraMap A K) (Polynomial.C (2 : ℚ)) = (algebraMap A K) (Polynomial.C (1 : ℚ)) := by
    have h := congrArg Units.val hu1
    simpa [u] using h
  have hCeq : Polynomial.C (2 : ℚ) = Polynomial.C (1 : ℚ) :=
    IsFractionRing.injective A K hval
  have h21 : (2 : ℚ) = 1 := Polynomial.C_injective hCeq
  norm_num at h21
