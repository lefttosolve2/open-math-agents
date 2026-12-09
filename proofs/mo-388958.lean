import OMAStatements.S_mo_388958

open OMA.S_mo_388958

namespace OMA.S_mo_388958.Aux

abbrev S : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![(1 : ℂ), 1, 0]

lemma key (e f h : Matrix (Fin 3) (Fin 3) ℂ)
    (h1 : h = e * f - f * e) (h2 : h * e - e * h = (2 : ℂ) • e)
    (h3 : h * f - f * h = (-2 : ℂ) • f)
    (H : ∀ x : Matrix (Fin 3) (Fin 3) ℂ, x * h = h * x ↔ x * S = S * x) : False := by
  have hc : ∀ i j : Fin 3, (i ≠ 2 ∧ j ≠ 2 ∨ i = 2 ∧ j = 2) →
      Matrix.single i j (1 : ℂ) * h = h * Matrix.single i j 1 := by
    intro i j hij
    apply (H _).2
    ext a b
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp_all [Matrix.mul_apply, Matrix.single_apply, Matrix.diagonal_apply]
  have c01 := congrFun (congrFun (hc 0 0 (by decide)) 0) 1
  have c02 := congrFun (congrFun (hc 0 0 (by decide)) 0) 2
  have c10 := congrFun (congrFun (hc 1 1 (by decide)) 1) 0
  have c12 := congrFun (congrFun (hc 1 1 (by decide)) 1) 2
  have c20 := congrFun (congrFun (hc 2 2 (by decide)) 2) 0
  have c21 := congrFun (congrFun (hc 2 2 (by decide)) 2) 1
  have c00 := congrFun (congrFun (hc 0 1 (by decide)) 0) 1
  simp [Matrix.mul_apply, Matrix.single_apply] at c01 c02 c10 c12 c20 c21 c00
  have hd : h = Matrix.diagonal ![h 0 0, h 0 0, h 2 2] := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [c01, c02, c10, c12, c20, c21, c00]
  set α := h 0 0 with hα
  set β := h 2 2 with hβ
  have hne : α ≠ β := by
    intro hab
    have hs : Matrix.single 0 2 (1 : ℂ) * h = h * Matrix.single 0 2 1 := by
      rw [hd, ← hab]
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Matrix.single_apply, Matrix.diagonal_apply]
    have := congrFun (congrFun ((H _).1 hs) 0) 2
    simp [Matrix.mul_apply, Matrix.single_apply, Matrix.diagonal_apply] at this
  rw [hd] at h1 h2 h3
  have E := fun a b => congrFun (congrFun h2 a) b
  have F := fun a b => congrFun (congrFun h3 a) b
  have G := fun a b => congrFun (congrFun h1 a) b
  have e00 := E 0 0
  have e01 := E 0 1
  have e02 := E 0 2
  have e10 := E 1 0
  have e11 := E 1 1
  have e12 := E 1 2
  have e20 := E 2 0
  have e21 := E 2 1
  have e22 := E 2 2
  have f00 := F 0 0
  have f01 := F 0 1
  have f02 := F 0 2
  have f10 := F 1 0
  have f11 := F 1 1
  have f12 := F 1 2
  have f20 := F 2 0
  have f21 := F 2 1
  have f22 := F 2 2
  have g00 := G 0 0
  have g01 := G 0 1
  have g10 := G 1 0
  have g11 := G 1 1
  have g22 := G 2 2
  simp [Matrix.mul_apply, Fin.sum_univ_three] at e00 e01 e02 e10 e11 e12 e20 e21 e22 f00 f01 f02 f10 f11 f12 f20 f21 f22 g00 g01 g10 g11 g22
  have z : ∀ c x : ℂ, c ≠ 0 → c * x = 0 → x = 0 := fun c x hc h => (mul_eq_zero.mp h).resolve_left hc
  have e00z : e 0 0 = 0 := by linear_combination (-1 / 2 : ℂ) * e00
  have e01z : e 0 1 = 0 := by linear_combination (-1 / 2 : ℂ) * e01
  have e10z : e 1 0 = 0 := by linear_combination (-1 / 2 : ℂ) * e10
  have e11z : e 1 1 = 0 := by linear_combination (-1 / 2 : ℂ) * e11
  have e22z : e 2 2 = 0 := by linear_combination (-1 / 2 : ℂ) * e22
  have f00z : f 0 0 = 0 := by linear_combination (1 / 2 : ℂ) * f00
  have f01z : f 0 1 = 0 := by linear_combination (1 / 2 : ℂ) * f01
  have f10z : f 1 0 = 0 := by linear_combination (1 / 2 : ℂ) * f10
  have f11z : f 1 1 = 0 := by linear_combination (1 / 2 : ℂ) * f11
  have f22z : f 2 2 = 0 := by linear_combination (1 / 2 : ℂ) * f22
  simp only [e00z, e01z, e10z, e11z, e22z, f00z, f01z, f10z, f11z, f22z, mul_zero,
    zero_add, add_zero] at g00 g01 g10 g11 g22
  by_cases hA : α - β = 2
  · have e20z : e 2 0 = 0 := z (β - α - 2) _ (by intro h; exact absurd (show (4 : ℂ) = 0 by linear_combination -h - hA) (by norm_num)) (by linear_combination e20)
    have e21z : e 2 1 = 0 := z (β - α - 2) _ (by intro h; exact absurd (show (4 : ℂ) = 0 by linear_combination -h - hA) (by norm_num)) (by linear_combination e21)
    have f02z : f 0 2 = 0 := z (α - β + 2) _ (by intro h; exact absurd (show (4 : ℂ) = 0 by linear_combination h - hA) (by norm_num)) (by linear_combination f02)
    have f12z : f 1 2 = 0 := z (α - β + 2) _ (by intro h; exact absurd (show (4 : ℂ) = 0 by linear_combination h - hA) (by norm_num)) (by linear_combination f12)
    simp only [e20z, e21z, f02z, f12z, mul_zero, add_zero, sub_zero, zero_sub] at g00 g01 g10 g11 g22
    have ha1 : α = e 0 2 * f 2 0 := by linear_combination g00
    have ha2 : α = e 1 2 * f 2 1 := by linear_combination g11
    have ha3 : e 0 2 * f 2 1 = 0 := by linear_combination -g01
    have ha4 : e 1 2 * f 2 0 = 0 := by linear_combination -g10
    have hb : β = -(e 0 2 * f 2 0) - e 1 2 * f 2 1 := by linear_combination g22
    have hsq : α * α = 0 := by
      linear_combination α * ha1 + (e 0 2 * f 2 0) * ha2 + (e 1 2 * f 2 0) * ha3
    have : α = 0 := mul_self_eq_zero.mp hsq
    apply hne
    rw [hb, ← ha1, ← ha2]
    linear_combination 3 * this
  · by_cases hB : α - β = -2
    · have e02z : e 0 2 = 0 := z (α - β - 2) _ (by intro h; exact absurd (show (4 : ℂ) = 0 by linear_combination hB - h) (by norm_num)) (by linear_combination e02)
      have e12z : e 1 2 = 0 := z (α - β - 2) _ (by intro h; exact absurd (show (4 : ℂ) = 0 by linear_combination hB - h) (by norm_num)) (by linear_combination e12)
      have f20z : f 2 0 = 0 := z (β - α + 2) _ (by intro h; exact absurd (show (4 : ℂ) = 0 by linear_combination h + hB) (by norm_num)) (by linear_combination f20)
      have f21z : f 2 1 = 0 := z (β - α + 2) _ (by intro h; exact absurd (show (4 : ℂ) = 0 by linear_combination h + hB) (by norm_num)) (by linear_combination f21)
      simp only [e02z, e12z, f20z, f21z, mul_zero, add_zero, sub_zero, zero_sub] at g00 g01 g10 g11 g22
      have ha1 : α = -(f 0 2 * e 2 0) := by linear_combination g00
      have ha2 : α = -(f 1 2 * e 2 1) := by linear_combination g11
      have ha3 : f 0 2 * e 2 1 = 0 := by linear_combination g01
      have hb : β = e 2 0 * f 0 2 + e 2 1 * f 1 2 := by linear_combination g22
      have ha4 : f 1 2 * e 2 0 = 0 := by linear_combination g10
      have hsq : α * α = 0 := by
        linear_combination α * ha1 - (f 0 2 * e 2 0) * ha2 + (f 1 2 * e 2 0) * ha3
      have : α = 0 := mul_self_eq_zero.mp hsq
      apply hne
      linear_combination -hb + 3 * this - ha1 - ha2
    · have e02z : e 0 2 = 0 := z (α - β - 2) _ (by intro h; exact hA (by linear_combination h)) (by linear_combination e02)
      have e12z : e 1 2 = 0 := z (α - β - 2) _ (by intro h; exact hA (by linear_combination h)) (by linear_combination e12)
      have e20z : e 2 0 = 0 := z (β - α - 2) _ (by intro h; exact hB (by linear_combination -h)) (by linear_combination e20)
      have e21z : e 2 1 = 0 := z (β - α - 2) _ (by intro h; exact hB (by linear_combination -h)) (by linear_combination e21)
      have f02z : f 0 2 = 0 := z (α - β + 2) _ (by intro h; exact hB (by linear_combination h)) (by linear_combination f02)
      have f12z : f 1 2 = 0 := z (α - β + 2) _ (by intro h; exact hB (by linear_combination h)) (by linear_combination f12)
      have f20z : f 2 0 = 0 := z (β - α + 2) _ (by intro h; exact hA (by linear_combination -h)) (by linear_combination f20)
      have f21z : f 2 1 = 0 := z (β - α + 2) _ (by intro h; exact hA (by linear_combination -h)) (by linear_combination f21)
      simp [e02z, e12z, e20z, e21z, f02z, f12z, f20z, f21z] at g00 g22
      apply hne
      exact g00.trans g22.symm

lemma conj_mul (P Q A B : Matrix (Fin 3) (Fin 3) ℂ) (hPQ : P * Q = 1) :
    Q * A * P * (Q * B * P) = Q * (A * B) * P := by
  calc Q * A * P * (Q * B * P) = Q * A * (P * Q) * B * P := by simp only [Matrix.mul_assoc]
    _ = Q * (A * B) * P := by rw [hPQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]

lemma psi_phi (P Q A : Matrix (Fin 3) (Fin 3) ℂ) (hQP : Q * P = 1) :
    Q * (P * A * Q) * P = A := by
  calc Q * (P * A * Q) * P = (Q * P) * A * (Q * P) := by simp only [Matrix.mul_assoc]
    _ = A := by rw [hQP, Matrix.one_mul, Matrix.mul_one]

lemma phi_psi (P Q A : Matrix (Fin 3) (Fin 3) ℂ) (hPQ : P * Q = 1) :
    P * (Q * A * P) * Q = A := by
  calc P * (Q * A * P) * Q = (P * Q) * A * (P * Q) := by simp only [Matrix.mul_assoc]
    _ = A := by rw [hPQ, Matrix.one_mul, Matrix.mul_one]

end OMA.S_mo_388958.Aux

open OMA.S_mo_388958.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_388958.main := by
  intro e f h P Q h1 h2 h3 hPQ hQP H
  have key2 : ∀ A B : Matrix (Fin 3) (Fin 3) ℂ, Q * A * P = Q * B * P ↔ A = B := by
    intro A B
    refine ⟨fun hAB => ?_, fun hAB => by rw [hAB]⟩
    rw [← phi_psi P Q A hPQ, ← phi_psi P Q B hPQ, hAB]
  refine key (Q * e * P) (Q * f * P) (Q * h * P) ?_ ?_ ?_ ?_
  · rw [conj_mul P Q e f hPQ, conj_mul P Q f e hPQ, ← Matrix.sub_mul, ← Matrix.mul_sub, ← h1]
  · rw [conj_mul P Q h e hPQ, conj_mul P Q e h hPQ, ← Matrix.sub_mul, ← Matrix.mul_sub, h2]
    simp
  · rw [conj_mul P Q h f hPQ, conj_mul P Q f h hPQ, ← Matrix.sub_mul, ← Matrix.mul_sub, h3]
    simp
  · intro x
    obtain ⟨y, rfl⟩ : ∃ y, x = Q * y * P := ⟨P * x * Q, (psi_phi P Q x hQP).symm⟩
    have hS : Matrix.diagonal ![(1 : ℂ), 1, 0] =
        Q * (P * Matrix.diagonal ![(1 : ℂ), 1, 0] * Q) * P := (psi_phi P Q _ hQP).symm
    generalize P * Matrix.diagonal ![(1 : ℂ), 1, 0] * Q = T at hS H
    simp only [S]
    rw [hS]
    simp only [conj_mul _ _ _ _ hPQ, key2]
    exact H y
