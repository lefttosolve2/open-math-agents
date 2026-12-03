import OMAStatements.S_mo_459632
import Mathlib

namespace OMA.X_mo_459632
open OMA.S_mo_459632

theorem natDegree_aeval_le {σ : Type*} (g : σ → Polynomial ℚ) (hg : ∀ i, (g i).natDegree ≤ 1)
    (p : MvPolynomial σ ℚ) : (MvPolynomial.aeval g p).natDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine le_trans ?_ (MvPolynomial.le_totalDegree hm)
  unfold Finsupp.prod
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  refine (Polynomial.natDegree_pow_le).trans ?_
  calc m i * (g i).natDegree ≤ m i * 1 := Nat.mul_le_mul_left _ (hg i)
    _ = m i := mul_one _

theorem no_cube (r : ℚ) : r ^ 3 + 2 ≠ 0 := by
  intro h
  have hm : (Polynomial.X ^ 3 + Polynomial.C 2 : Polynomial ℤ).Monic := by
    apply Polynomial.monic_X_pow_add_C
    norm_num
  have hr : Polynomial.aeval r (Polynomial.X ^ 3 + Polynomial.C 2 : Polynomial ℤ) = 0 := by
    rw [map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    simpa using h
  obtain ⟨n, hn⟩ := isInteger_of_is_root_of_monic hm hr
  subst hn
  have h3 : n ^ 3 + 2 = 0 := by
    have h' : ((n : ℚ)) ^ 3 + 2 = 0 := by simpa using h
    exact_mod_cast h'
  rcases (show n ≤ -2 ∨ n = -1 ∨ n = 0 ∨ 1 ≤ n by omega) with h4 | h4 | h4 | h4
  · nlinarith [sq_nonneg n, mul_self_nonneg (n + 2)]
  · subst h4; norm_num at h3
  · subst h4; norm_num at h3
  · nlinarith [sq_nonneg n]

theorem no_lin (q : Polynomial ℚ) (hq : q.natDegree = 1)
    (hd : q ∣ Polynomial.X ^ 3 + 2) : False := by
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have hdeg : q.degree = 1 := by
    rw [Polynomial.degree_eq_natDegree hq0, hq]; rfl
  obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one hdeg
  obtain ⟨c, hc⟩ := hd
  have := congrArg (Polynomial.eval r) hc
  rw [Polynomial.eval_mul, hr.eq_zero, zero_mul] at this
  simp at this
  exact no_cube r this

end OMA.X_mo_459632

open OMA.S_mo_459632 OMA.X_mo_459632 in
theorem OMA.solution : type_of% @OMA.S_mo_459632.main := by
  intro f g _ _ hfg
  have hP : s3 - s21 + s111 =
      (MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 + MvPolynomial.X 2 ^ 3 : MvPolynomial (Fin 3) ℚ) := by
    simp only [s3, s21, s111]; ring
  rw [hP] at hfg
  set ψ : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] Polynomial ℚ :=
    MvPolynomial.aeval (fun i : Fin 3 => if i = 0 then (Polynomial.X : Polynomial ℚ) else 1)
  have hψ1 : ∀ i, ((fun i : Fin 3 => if i = 0 then (Polynomial.X : Polynomial ℚ) else 1) i).natDegree ≤ 1 := by
    intro i
    dsimp only
    split_ifs <;> simp
  have hψP : ψ (MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 + MvPolynomial.X 2 ^ 3) =
      Polynomial.X ^ 3 + 2 := by
    simp [ψ]; ring
  have hprod : ψ f * ψ g = Polynomial.X ^ 3 + 2 := by rw [← map_mul, hfg, hψP]
  have h3 : (Polynomial.X ^ 3 + 2 : Polynomial ℚ).natDegree = 3 := by
    rw [show (2 : Polynomial ℚ) = Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm,
      Polynomial.natDegree_X_pow_add_C]
  have hne : (Polynomial.X ^ 3 + 2 : Polynomial ℚ) ≠ 0 := by
    intro h; rw [h] at h3; simp at h3
  have hf0 : ψ f ≠ 0 := by intro h; rw [h, zero_mul] at hprod; exact hne hprod.symm
  have hg0 : ψ g ≠ 0 := by intro h; rw [h, mul_zero] at hprod; exact hne hprod.symm
  have hsum : (ψ f).natDegree + (ψ g).natDegree = 3 := by
    rw [← Polynomial.natDegree_mul hf0 hg0, hprod, h3]
  have bf : (ψ f).natDegree ≤ f.totalDegree := natDegree_aeval_le _ hψ1 f
  have bg : (ψ g).natDegree ≤ g.totalDegree := natDegree_aeval_le _ hψ1 g
  have hf' : f ≠ 0 := by rintro rfl; simp at hf0
  have hg' : g ≠ 0 := by rintro rfl; simp at hg0
  have htot : f.totalDegree + g.totalDegree ≤ 3 := by
    rw [← MvPolynomial.totalDegree_mul_of_isDomain hf' hg', hfg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ((MvPolynomial.totalDegree_add _ _).trans
      (max_le ?_ ?_)) ?_) <;>
    · refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      simp
  by_contra hcon
  have h1 : f.totalDegree ≠ 0 := fun h => hcon (Or.inl h)
  have h2 : g.totalDegree ≠ 0 := fun h => hcon (Or.inr h)
  have hdf : (ψ f).natDegree = f.totalDegree := by omega
  have hdg : (ψ g).natDegree = g.totalDegree := by omega
  rcases (show (ψ f).natDegree = 1 ∨ (ψ g).natDegree = 1 by omega) with h | h
  · exact no_lin _ h ⟨ψ g, hprod.symm⟩
  · exact no_lin _ h ⟨ψ f, by rw [← hprod, mul_comm]⟩
