import OMAStatements.S_mo_328488

namespace D8FourierCounter
open Complex Matrix OMA.S_mo_328488
noncomputable def Z : Square 2 := !![1,0;0,-1]
noncomputable def A : Square 2 := !![0,2;1/2,0]
noncomputable def U : Fin 2 → Square 2 := ![Z,A]
noncomputable def s : ℂ := exp ((Real.pi : ℂ)*I)/(Real.sqrt 2 : ℂ)

lemma phase_two : phase 2= -1 := by
  unfold phase
  simp only [Nat.cast_ofNat]
  have he : 2*(Real.pi : ℂ)/2*I=(Real.pi : ℂ)*I := by ring
  rw [he,Complex.exp_pi_mul_I]

lemma s_sq : s^2=(1/2:ℂ) := by
  have hs : (Real.sqrt 2 : ℂ)^2=(2:ℂ) := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [s,Complex.exp_pi_mul_I,div_pow,hs]
  norm_num

lemma z_sq : Z^2=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Z,pow_two,Matrix.mul_apply,Fin.sum_univ_two]

lemma a_sq : A^2=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [A,pow_two,Matrix.mul_apply,Fin.sum_univ_two]

lemma plus_sq : (Z+A)^2=(2:ℂ) • (1 : Square 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Z,A,pow_two,Matrix.mul_apply,Fin.sum_univ_two]

lemma minus_sq : (Z-A)^2=(2:ℂ) • (1 : Square 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Z,A,pow_two,Matrix.mul_apply,Fin.sum_univ_two]

lemma normal_plus : (s • (Z+A))^2=1 := by
  rw [smul_pow,plus_sq,s_sq,smul_smul]
  norm_num

lemma normal_minus : (s • (Z-A))^2=1 := by
  rw [smul_pow,minus_sq,s_sq,smul_smul]
  norm_num

lemma powers : ∀ k,U k^2=1 := by
  intro k
  fin_cases k
  · exact z_sq
  · exact a_sq

lemma fourier : ∀ l : Fin 2,((exp ((Real.pi : ℂ)/(1:ℝ)*I)/(Real.sqrt 2 : ℂ)) •
    (∑ k : Fin 2,phase 2^(k.val*l.val) • U k))^2=1 := by
  intro l
  fin_cases l
  · simpa [s,U,Fin.sum_univ_two] using normal_plus
  · simpa [s,U,Fin.sum_univ_two,phase_two,sub_eq_add_neg] using normal_minus

lemma diag_self : (diagonal (fun j : Fin 2 => phase 2^j.val))ᴴ=
    diagonal (fun j : Fin 2 => phase 2^j.val) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phase_two,Matrix.conjTranspose_apply,Matrix.diagonal_apply]

lemma no_form (P : Square 2) : A ≠ P*diagonal (fun j : Fin 2 => phase 2^j.val)*Pᴴ := by
  intro h
  have hh : Aᴴ=A := by
    calc
      Aᴴ=(P*diagonal (fun j : Fin 2 => phase 2^j.val)*Pᴴ)ᴴ := congrArg Matrix.conjTranspose h
      _ = P*diagonal (fun j : Fin 2 => phase 2^j.val)*Pᴴ := by
        simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,diag_self,mul_assoc]
      _ = A := h.symm
  have hb := congrArg (fun M : Square 2 => M 0 1) hh
  norm_num [A,Matrix.conjTranspose_apply] at hb
end D8FourierCounter
namespace D8FourierCounter
open Complex Matrix OMA.S_mo_328488
lemma whole : ¬ (∀ (n : ℕ) (hn : 2 ≤ n) (r : ℝ) (U : Fin n → Square n),
    0 < r → (∀ k,U k^n=1) →
    (∀ l : Fin n,((exp ((Real.pi : ℂ)/r*I)/(Real.sqrt n : ℂ)) •
      (∑ k : Fin n,phase n^(k.val*l.val) • U k))^n=1) →
    ∃ P : Square n,Pᴴ*P=1 ∧ P*Pᴴ=1 ∧
      U ⟨1,by omega⟩=P*diagonal (fun j => phase n^j.val)*Pᴴ ∧
      U ⟨2%n,Nat.mod_lt _ (by omega)⟩=
        P*of (fun i j => if j.val=(i.val+1)%n then 1 else 0)*Pᴴ) := by
  intro h
  obtain ⟨P,_,_,hA,_⟩ := h 2 (by decide) 1 U (by norm_num) powers fourier
  apply no_form P
  have hu : U ⟨1,by decide⟩=A := rfl
  exact hu.symm.trans hA
end D8FourierCounter
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328488.main) := D8FourierCounter.whole
