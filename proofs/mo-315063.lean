import OMAStatements.S_mo_315063
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace OMA.S_mo_315063

open scoped ComplexOrder

private lemma mul_single_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (k l r c : Fin n) :
    (B * Matrix.single k l (1 : ℂ)) r c = if l = c then B r k else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · simp [Matrix.single_apply]
  · intro m _ hmk
    simp [Ne.symm hmk]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

private lemma det_one_add_smul_mul_single {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (k l : Fin n) (t : ℂ) :
    ((1 : Matrix (Fin n) (Fin n) ℂ) + t • (B * Matrix.single k l (1 : ℂ))).det =
      1 + t * B l k := by
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
    have hdiag :
        ((1 : Matrix (Fin n) (Fin n) ℂ) + t • (B * Matrix.single k l (1 : ℂ))) l l =
          1 + t * B l k := by
      simp [Matrix.add_apply, Matrix.smul_apply]
    have hoff : ∀ c ∈ Finset.univ.erase l,
        ((1 : Matrix (Fin n) (Fin n) ℂ) + t • (B * Matrix.single k l (1 : ℂ))) c c = 1 := by
      intro c hc
      have hlc : l ≠ c := (Finset.mem_erase.mp hc).1.symm
      simp [Matrix.add_apply, Matrix.smul_apply, mul_single_apply, hlc]
    rw [hdiag, Finset.prod_eq_one hoff, mul_one]
  · intro σ _ hσ1
    suffices hzero :
        ∏ c : Fin n,
          ((1 : Matrix (Fin n) (Fin n) ℂ) + t • (B * Matrix.single k l (1 : ℂ))) (σ c) c = 0 by
      rw [hzero, smul_zero]
    have hex : ∃ c : Fin n, c ≠ l ∧ σ c ≠ c := by
      by_contra h
      push Not at h
      apply hσ1
      exact Equiv.ext fun x => by
        by_cases hxl : x = l
        · subst hxl
          by_contra hne
          have hne' : σ x ≠ x := hne
          exact hne' (σ.injective (h (σ x) hne'))
        · exact h x hxl
    obtain ⟨c, hcl, hσc⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ c) ?_
    simp [Matrix.add_apply, Matrix.smul_apply, mul_single_apply, hσc, hcl.symm]
  · intro h1
    exact absurd (Finset.mem_univ 1) h1

private lemma det_add_smul_single {n : ℕ} (M B : Matrix (Fin n) (Fin n) ℂ) (hMB : M * B = 1)
    (k l : Fin n) (t : ℂ) :
    (M + t • Matrix.single k l (1 : ℂ)).det = M.det * (1 + t * B l k) := by
  have hfac :
      M + t • Matrix.single k l (1 : ℂ) =
        M * ((1 : Matrix (Fin n) (Fin n) ℂ) + t • (B * Matrix.single k l (1 : ℂ))) := by
    rw [mul_add, mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, hMB, one_mul]
  rw [hfac, Matrix.det_mul, det_one_add_smul_mul_single]

private lemma mul_single_sq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (B * Matrix.single i j (1 : ℂ)) * (B * Matrix.single i j (1 : ℂ)) =
      B j i • (B * Matrix.single i j (1 : ℂ)) := by
  ext r c
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [mul_single_apply]
  rw [Finset.sum_eq_single j]
  · by_cases hjc : j = c <;> simp [hjc, mul_comm]
  · intro m _ hmj
    simp [Ne.symm hmj]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma sherman_morrison {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (hAB : A * B = 1)
    (i j : Fin n) (s : ℂ) (hs : 1 + s * B j i ≠ 0) :
    (A + s • Matrix.single i j (1 : ℂ)) *
      (((1 : Matrix (Fin n) (Fin n) ℂ) -
        (s / (1 + s * B j i)) • (B * Matrix.single i j (1 : ℂ))) * B) = 1 := by
  set X : Matrix (Fin n) (Fin n) ℂ := B * Matrix.single i j (1 : ℂ)
  set a : ℂ := s / (1 + s * B j i)
  have hfac : A + s • Matrix.single i j (1 : ℂ) = A * (1 + s • X) := by
    rw [mul_add, mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, hAB, one_mul]
  rw [hfac, Matrix.mul_assoc, ← Matrix.mul_assoc (1 + s • X)]
  have hmid : (1 + s • X) * (1 - a • X) = 1 := by
    have hcoeff : s - a - s * (a * B j i) = 0 := by
      simp only [a]
      field_simp [hs]
      ring
    calc (1 + s • X) * (1 - a • X)
        = 1 * 1 - 1 * (a • X) + ((s • X) * 1 - (s • X) * (a • X)) := by
            rw [add_mul, mul_sub, mul_sub]
      _ = 1 - a • X + (s • X - (s * (a * B j i)) • X) := by
            rw [one_mul, mul_one, one_mul, Matrix.smul_mul, Matrix.mul_smul, mul_single_sq,
              smul_smul, smul_smul, mul_assoc]
      _ = 1 + (s - a - s * (a * B j i)) • X := by
            ext r c; simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]; ring
      _ = 1 := by rw [hcoeff, zero_smul, add_zero]
  rw [hmid, one_mul, hAB]

private lemma mul_single_mul_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (i j l k : Fin n) :
    (B * Matrix.single i j (1 : ℂ) * B) l k = B l i * B j k := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp
  · intro m _ hmj
    simp [mul_single_apply, Ne.symm hmj]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma hess_eq {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (hAB : A * B = 1)
    (hdet : A.det ∈ Complex.slitPlane) (i j k l : Fin n) :
    hess A i j k l = -(B l i * B j k) := by
  set g : ℂ → ℂ := fun s => B l k - (s / (1 + s * B j i)) * (B l i * B j k)
  have hcont1 : Continuous (fun s : ℂ => 1 + s * B j i) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hcont2 : Continuous (fun s : ℂ => A.det * (1 + s * B j i)) :=
    continuous_const.mul hcont1
  have hU1 : {s : ℂ | 1 + s * B j i ≠ 0} ∈ nhds (0 : ℂ) :=
    isOpen_ne.preimage hcont1 |>.mem_nhds (by simp)
  have hU2 : {s : ℂ | A.det * (1 + s * B j i) ∈ Complex.slitPlane} ∈ nhds (0 : ℂ) :=
    Complex.isOpen_slitPlane.preimage hcont2 |>.mem_nhds (by simpa using hdet)
  have hev : (fun s : ℂ =>
      deriv (fun t : ℂ => F (A + s • Matrix.single i j 1 + t • Matrix.single k l 1)) 0)
      =ᶠ[nhds (0 : ℂ)] g := by
    filter_upwards [Filter.inter_mem hU1 hU2] with s ⟨hs1, hs2⟩
    set M : Matrix (Fin n) (Fin n) ℂ := A + s • Matrix.single i j (1 : ℂ)
    set M' : Matrix (Fin n) (Fin n) ℂ :=
      ((1 : Matrix (Fin n) (Fin n) ℂ) -
        (s / (1 + s * B j i)) • (B * Matrix.single i j (1 : ℂ))) * B
    have hMM' : M * M' = 1 := sherman_morrison A B hAB i j s hs1
    have hMdet : M.det ∈ Complex.slitPlane := by
      have : M.det = A.det * (1 + s * B j i) := det_add_smul_single A B hAB i j s
      rw [this]
      exact hs2
    have hMdet_ne : M.det ≠ 0 := Complex.slitPlane_ne_zero hMdet
    have hlin : HasDerivAt (fun t : ℂ => M.det * (1 + t * M' l k)) (M.det * M' l k) 0 := by
      have h1 : HasDerivAt (fun t : ℂ => 1 + t * M' l k) (M' l k) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).mul_const (M' l k) |>.const_add 1
      exact h1.const_mul M.det
    have hlog : HasDerivAt (fun t : ℂ => F (M + t • Matrix.single k l (1 : ℂ)))
        (M.det⁻¹ * (M.det * M' l k)) 0 := by
      have hcomp := (Complex.hasDerivAt_log (by simpa using hMdet)).comp 0 hlin
      have hfun : (Complex.log ∘ fun t : ℂ => M.det * (1 + t * M' l k)) =
          fun t : ℂ => F (M + t • Matrix.single k l (1 : ℂ)) := by
        funext t
        rw [Function.comp_apply, F, det_add_smul_single M M' hMM' k l t]
      rw [hfun] at hcomp
      simpa using hcomp
    rw [hlog.deriv, inv_mul_cancel_left₀ hMdet_ne]
    have hM'eq : M' = B - (s / (1 + s * B j i)) • (B * Matrix.single i j (1 : ℂ) * B) := by
      simp only [M', sub_mul, one_mul, Matrix.smul_mul]
    rw [hM'eq, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_single_mul_apply]
  unfold hess
  rw [hev.deriv_eq]
  have hdiv : HasDerivAt (fun s : ℂ => s / (1 + s * B j i)) 1 0 := by
    have hden : HasDerivAt (fun s : ℂ => 1 + s * B j i) (B j i) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).mul_const (B j i) |>.const_add 1
    have hd : HasDerivAt (fun s : ℂ => s / (1 + s * B j i))
        ((1 * (1 + 0 * B j i) - 0 * B j i) / (1 + 0 * B j i) ^ 2) 0 :=
      (hasDerivAt_id (0 : ℂ)).div hden (by simp)
    simpa using hd
  have hg : HasDerivAt g (-(B l i * B j k)) 0 := by
    have hmul : HasDerivAt (fun s : ℂ => s / (1 + s * B j i) * (B l i * B j k))
        (1 * (B l i * B j k)) 0 := hdiv.mul_const (B l i * B j k)
    have hsub : HasDerivAt g (0 - 1 * (B l i * B j k)) 0 :=
      (hasDerivAt_const (0 : ℂ) (B l k)).sub hmul
    simpa using hsub
  exact hg.deriv

private theorem w_main :
    ∀ (n : ℕ) (A P : Matrix (Fin n) (Fin n) ℂ), A.PosDef →
      ∑ i, ∑ j, ∑ k, ∑ l, hess A i j k l * P i j * star (P l k) ≤ 0 := by
  intro n A P hA
  set hH := hA.isHermitian
  set U : Matrix (Fin n) (Fin n) ℂ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hUstarU : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  set ev : Fin n → ℝ := hH.eigenvalues
  have hev : ∀ i, 0 < ev i := fun i => hA.eigenvalues_pos i
  set C : Matrix (Fin n) (Fin n) ℂ :=
    U * Matrix.diagonal (fun i => ((Real.sqrt (ev i))⁻¹ : ℂ)) * star U
  set B : Matrix (Fin n) (Fin n) ℂ := C * C
  have hC_star : star C = C := by
    simp only [C, star_mul, star_star, Matrix.mul_assoc]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij, Ne.symm hij]
  have hB_eq : B = U * Matrix.diagonal (fun i => ((ev i)⁻¹ : ℂ)) * star U := by
    simp only [B, C]
    calc U * Matrix.diagonal (fun i => ((Real.sqrt (ev i))⁻¹ : ℂ)) * star U *
          (U * Matrix.diagonal (fun i => ((Real.sqrt (ev i))⁻¹ : ℂ)) * star U)
        = U * Matrix.diagonal (fun i => ((Real.sqrt (ev i))⁻¹ : ℂ)) * (star U * U) *
          Matrix.diagonal (fun i => ((Real.sqrt (ev i))⁻¹ : ℂ)) * star U := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => ((Real.sqrt (ev i))⁻¹ : ℂ)) *
          Matrix.diagonal (fun i => ((Real.sqrt (ev i))⁻¹ : ℂ))) * star U := by
            rw [hUstarU, mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => ((ev i)⁻¹ : ℂ)) * star U := by
            congr 2
            rw [Matrix.diagonal_mul_diagonal]
            congr 1
            ext i
            have hpos := hev i
            have hsq : Real.sqrt (ev i) * Real.sqrt (ev i) = ev i := Real.mul_self_sqrt hpos.le
            norm_cast
            rw [← mul_inv, hsq]
  have hA_eq : A = U * Matrix.diagonal (fun i => (ev i : ℂ)) * star U := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Function.comp_def] using hH.spectral_theorem
  have hAB : A * B = 1 := by
    rw [hA_eq, hB_eq]
    calc U * Matrix.diagonal (fun i => (ev i : ℂ)) * star U *
          (U * Matrix.diagonal (fun i => ((ev i)⁻¹ : ℂ)) * star U)
        = U * Matrix.diagonal (fun i => (ev i : ℂ)) * (star U * U) *
          Matrix.diagonal (fun i => ((ev i)⁻¹ : ℂ)) * star U := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (ev i : ℂ)) *
          Matrix.diagonal (fun i => ((ev i)⁻¹ : ℂ))) * star U := by
            rw [hUstarU, mul_one]; simp only [Matrix.mul_assoc]
      _ = U * 1 * star U := by
            congr 2
            rw [Matrix.diagonal_mul_diagonal]
            rw [show (1 : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal (fun _ => (1 : ℂ)) from
              Matrix.diagonal_one.symm]
            congr 1
            ext i
            have hne : (ev i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hev i).ne'
            exact mul_inv_cancel₀ hne
      _ = 1 := by rw [mul_one, hUU]
  have hdet : A.det ∈ Complex.slitPlane := Or.inl (Complex.pos_iff.mp hA.det_pos).1
  have hsum :
      ∑ i, ∑ j, ∑ k, ∑ l, hess A i j k l * P i j * star (P l k) =
      -((B * P * B * star P).trace) := by
    have hrew : ∀ i j k l, hess A i j k l * P i j * star (P l k) =
        -(B l i * P i j * B j k * (star P) k l) := by
      intro i j k l
      rw [hess_eq A B hAB hdet i j k l]
      change -(B l i * B j k) * P i j * star (P l k) = -(B l i * P i j * B j k * star (P l k))
      ring
    simp_rw [hrew, Finset.sum_neg_distrib]
    congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
    calc ∑ i, ∑ j, ∑ k, ∑ l, B l i * P i j * B j k * (star P) k l
        = ∑ i, ∑ j, ∑ l, ∑ k, B l i * P i j * B j k * (star P) k l := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ i, ∑ l, ∑ j, ∑ k, B l i * P i j * B j k * (star P) k l := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ l, ∑ i, ∑ j, ∑ k, B l i * P i j * B j k * (star P) k l := Finset.sum_comm
      _ = ∑ l, ∑ k, ∑ j, ∑ i, B l i * P i j * B j k * (star P) k l := by
            refine Finset.sum_congr rfl fun l _ => ?_
            calc ∑ i, ∑ j, ∑ k, B l i * P i j * B j k * (star P) k l
                = ∑ i, ∑ k, ∑ j, B l i * P i j * B j k * (star P) k l := by
                    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = ∑ k, ∑ i, ∑ j, B l i * P i j * B j k * (star P) k l := Finset.sum_comm
              _ = ∑ k, ∑ j, ∑ i, B l i * P i j * B j k * (star P) k l := by
                    refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
  rw [hsum]
  set Q : Matrix (Fin n) (Fin n) ℂ := C * P * C
  have htr : (B * P * B * star P).trace = (Q * star Q).trace := by
    have hQstar : star Q = C * star P * C := by
      simp only [Q, star_mul, hC_star, Matrix.mul_assoc]
    rw [hQstar]
    calc (B * P * B * star P).trace
        = (C * (C * P * C * C * star P)).trace := by
            simp only [B, Matrix.mul_assoc]
      _ = ((C * P * C * C * star P) * C).trace := Matrix.trace_mul_comm _ _
      _ = (Q * (C * star P * C)).trace := by
            simp only [Q, Matrix.mul_assoc]
  rw [htr]
  have hnonneg : (0 : ℂ) ≤ (Q * star Q).trace := by
    rw [Matrix.trace]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_nonneg fun j _ => ?_
    change (0 : ℂ) ≤ Q i j * star (Q i j)
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.le_def,
      Complex.zero_re, Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨sq_nonneg _, rfl⟩
  exact neg_nonpos.mpr hnonneg

end OMA.S_mo_315063

theorem OMA.solution : type_of% @OMA.S_mo_315063.main := OMA.S_mo_315063.w_main
