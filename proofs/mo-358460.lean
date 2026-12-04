import OMAStatements.S_mo_358460
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_358460.main := by
  classical
  intro _ _ _ n _ _ ρ w f
  have hconv :
      OMA.S_mo_358460.fourier (OMA.S_mo_358460.conv w f) ρ =
        OMA.S_mo_358460.fourier w ρ * OMA.S_mo_358460.fourier f ρ := by
    calc
      OMA.S_mo_358460.fourier (OMA.S_mo_358460.conv w f) ρ =
          Finset.sum Finset.univ (fun g =>
            Finset.sum Finset.univ (fun x =>
              (w g * f (g⁻¹ * x)) • (ρ x : Matrix n n ℂ))) := by
        simp only [OMA.S_mo_358460.fourier, OMA.S_mo_358460.conv,
          Finset.sum_smul]
        rw [Finset.sum_comm]
      _ = Finset.sum Finset.univ (fun g =>
            Finset.sum Finset.univ (fun h =>
              (w g * f h) •
                ((ρ g : Matrix n n ℂ) * (ρ h : Matrix n n ℂ)))) := by
        apply Finset.sum_congr rfl
        intro g _
        symm
        refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ ?_
        intro h
        simp [map_mul]
      _ = OMA.S_mo_358460.fourier w ρ * OMA.S_mo_358460.fourier f ρ := by
        simp only [OMA.S_mo_358460.fourier, Finset.sum_mul, Finset.mul_sum,
          smul_mul_assoc, mul_smul_comm, smul_smul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro h _
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro g _
        rw [mul_comm (w g) (f h), smul_smul]
  have hlaplace :
      OMA.S_mo_358460.fourier (OMA.S_mo_358460.laplacian w f) ρ =
        (Finset.sum Finset.univ w) • OMA.S_mo_358460.fourier f ρ -
          OMA.S_mo_358460.fourier (OMA.S_mo_358460.conv w f) ρ := by
    simp only [OMA.S_mo_358460.fourier, OMA.S_mo_358460.laplacian,
      OMA.S_mo_358460.conv, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, sub_smul, mul_smul, ← Finset.smul_sum]
  rw [hlaplace, hconv]
  rw [sub_mul, smul_mul_assoc, one_mul]
