import OMAStatements.S_mo_414236

open OMA.S_mo_414236
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_414236.main := by
  classical
  intro n S f hf
  constructor
  · constructor
    · rintro ⟨p, hp, hpf⟩
      refine ⟨MvPolynomial.eval (fun _ => 0) p, ?_⟩
      intro a ha
      let q : Polynomial ℂ :=
        MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.C (a i) * Polynomial.X) p
      have hq (t : ℂ) : q.eval t = MvPolynomial.eval (fun i => a i * t) p := by
        have hc : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ :=
          RingHom.ext fun r => by simp
        dsimp [q]
        rw [MvPolynomial.polynomial_eval_eval₂, hc, MvPolynomial.eval₂_id]
        simp
      have hd : q.degree = 0 := by
        by_contra h
        obtain ⟨t, ht⟩ := IsAlgClosed.exists_root q h
        exact hp _ ((hq t).symm.trans ht)
      have he : q.eval 1 = q.eval 0 := by
        rw [Polynomial.eq_C_of_degree_le_zero hd.le]
        simp
      simpa [hq, hpf a ha] using he
    · rintro ⟨c, hc⟩
      by_cases hS : S.Nonempty
      · obtain ⟨a, ha⟩ := hS
        have hn : c ≠ 0 := hc a ha ▸ hf a ha
        exact ⟨MvPolynomial.C c, fun z => by simpa using hn,
          fun z hz => by simpa using (hc z hz).symm⟩
      · refine ⟨1, by simp, ?_⟩
        intro a ha
        exact (hS ⟨a, ha⟩).elim
  · intro hS
    let T := hS.toFinset
    have hs : ∀ a b : Fin n → ℂ, ∃ g : (Fin n → ℂ) → ℂ,
        Differentiable ℂ g ∧ g a = 1 ∧ (a ≠ b → g b = 0) := by
      intro a b
      by_cases hab : a = b
      · exact ⟨fun _ => 1, differentiable_const _, rfl, fun h => (h hab).elim⟩
      · have hi : ∃ i, a i ≠ b i := by
          by_contra h
          push_neg at h
          exact hab (funext h)
        obtain ⟨i, hi⟩ := hi
        refine ⟨fun x => (x i - b i) / (a i - b i), ?_, ?_, ?_⟩
        · rw [show (fun x : Fin n → ℂ => (x i - b i) / (a i - b i)) =
              (fun x => (x i - b i) * (a i - b i)⁻¹) from funext fun _ => div_eq_mul_inv _ _]
          exact ((differentiable_apply i).sub_const (b i)).mul_const _
        · exact div_self (sub_ne_zero.mpr hi)
        · intro _
          simp
    choose g hd hga hgb using hs
    let G (a x : Fin n → ℂ) : ℂ := ∏ b ∈ T.erase a, g a b x
    have hProd (a : Fin n → ℂ) (U : Finset (Fin n → ℂ)) :
        Differentiable ℂ (fun x => ∏ b ∈ U, g a b x) := by
      induction U using Finset.induction_on with
      | empty =>
          simp only [Finset.prod_empty]
          exact differentiable_const _
      | insert b U hb ih =>
          simp_rw [Finset.prod_insert hb]
          exact (hd a b).mul ih
    have hG (a : Fin n → ℂ) : Differentiable ℂ (G a) := hProd a (T.erase a)
    have hGa (a : Fin n → ℂ) : G a a = 1 :=
      Finset.prod_eq_one fun b _ => hga a b
    have hGb (a b : Fin n → ℂ) (hb : b ∈ T) (hab : a ≠ b) : G a b = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hab.symm, hb⟩) (hgb a b hab)
    let L (x : Fin n → ℂ) : ℂ := ∑ a ∈ T, Complex.log (f a) * G a x
    have hL : Differentiable ℂ L :=
      Differentiable.fun_sum fun a _ => (differentiable_const _).mul (hG a)
    have hF : Differentiable ℂ (fun x => Complex.exp (L x)) :=
      Complex.differentiable_exp.comp hL
    refine ⟨fun x => Complex.exp (L x), hF.continuous, hF, fun x => Complex.exp_ne_zero _, ?_⟩
    intro x hx
    have hxT : x ∈ T := hS.mem_toFinset.mpr hx
    have hLx : L x = Complex.log (f x) := by
      dsimp [L]
      rw [Finset.sum_eq_single x]
      · simp [hGa]
      · intro a ha hax
        simp [hGb a x hxT hax]
      · intro h
        contradiction
    change Complex.exp (L x) = f x
    rw [hLx, Complex.exp_log (hf x hx)]
