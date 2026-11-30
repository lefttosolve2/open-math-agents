import OMAStatements.S_mo_420098
import Mathlib

-- Disproof: for A = (x^2, 3xy, y^2) over Z[x, y] the kernel over Q[x, y] is spanned by
-- (3y, -x, 0) and (0, y, -3x), while over Z[x, y] it needs three generators: reading
-- coefficients modulo 3 sends it onto (Z/3)^3, with (y^2, 0, -x^2) giving the third axis.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_420098
open OMA.S_mo_420098 MvPolynomial

/-- A lower bound for `mu`: an additive map `f` to `K^3` that is semilinear on `N` along a ring
map and reaches every coordinate line forces at least three generators. -/
lemma three_le {S M K : Type*} [CommRing S] [AddCommGroup M] [Module S M] [Field K]
    (N : Submodule S M) (f : M →+ (Fin 3 → K)) (c : S →+* K)
    (hne : ∃ m, ∃ g : Fin m → M, Submodule.span S (Set.range g) = N)
    (hf : ∀ v ∈ N, ∀ r : S, f (r • v) = c r • f v)
    (hhit : ∀ i, ∃ v ∈ N, ∃ u : K, u ≠ 0 ∧ f v = Pi.single i u) : 3 ≤ mu N := by
  apply le_csInf hne
  rintro m ⟨g, hg⟩
  have hgN : ∀ j, g j ∈ N := fun j => hg ▸ Submodule.subset_span (Set.mem_range_self j)
  have hW : ∀ v ∈ N, f v ∈ Submodule.span K (Set.range (fun j => f (g j))) := by
    intro v hv
    rw [← hg, Submodule.mem_span_range_iff_exists_fun] at hv
    obtain ⟨a, rfl⟩ := hv
    rw [map_sum]
    refine Submodule.sum_mem _ (fun j _ => ?_)
    rw [hf _ (hgN j)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  have htop : Submodule.span K (Set.range (fun j => f (g j))) = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun K (Fin 3)).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨v, hv, u, hu, hfv⟩ := hhit i
    have : Pi.basisFun K (Fin 3) i = u⁻¹ • f v := by
      rw [hfv, Pi.basisFun_apply]
      ext j
      by_cases hj : j = i
      · subst hj; simp [hu]
      · simp [hj]
    rw [this]
    exact Submodule.smul_mem _ _ (hW v hv)
  have h1 : Module.finrank K (Submodule.span K (Set.range (fun j => f (g j)))) ≤ m := by
    simpa [Set.finrank] using finrank_range_le_card (R := K) (fun j => f (g j))
  rw [htop, finrank_top] at h1
  simpa using h1

lemma mem_ker3 {S : Type*} [CommRing S] (a b c : S) (v : Fin 3 → S) :
    v ∈ LinearMap.ker (Matrix.mulVecLin !![a, b, c]) ↔ a * v 0 + b * v 1 + c * v 2 = 0 := by
  simp [dotProduct, Fin.sum_univ_three, funext_iff]

/-- The counterexample `(x^2, 3xy, y^2)` over `Z[x, y]`. -/
noncomputable def A0 : Matrix (Fin 1) (Fin 3) (MvPolynomial (Fin 2) ℤ) :=
  !![X 0 ^ 2, 3 * X 0 * X 1, X 1 ^ 2]

lemma toQ_A0 : toQ A0 = !![X 0 ^ 2, 3 * X 0 * X 1, X 1 ^ 2] := by
  ext i j; fin_cases i; fin_cases j <;> simp [toQ, A0]

lemma pd3 {R : Type*} [CommRing R] (i : Fin 2) : pderiv i (3 : MvPolynomial (Fin 2) R) = 0 := by
  rw [← map_ofNat C 3]; exact pderiv_C

lemma ker_facts (v : Fin 3 → MvPolynomial (Fin 2) ℤ)
    (h : X 0 ^ 2 * v 0 + 3 * X 0 * X 1 * v 1 + X 1 ^ 2 * v 2 = 0) :
    constantCoeff (v 0) = 0 ∧ constantCoeff (v 1) = 0 ∧
      constantCoeff (pderiv 1 (v 0)) = -3 * constantCoeff (pderiv 0 (v 1)) := by
  have e1 := congrArg (fun p => constantCoeff (pderiv 0 (pderiv 0 p))) h
  have e2 := congrArg (fun p => constantCoeff (pderiv 0 (pderiv 1 p))) h
  have e3 := congrArg (fun p => constantCoeff (pderiv 0 (pderiv 0 (pderiv 1 p)))) h
  simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, pd3, nsmul_eq_mul, map_ofNat] at e1 e2 e3
  refine ⟨e1, e2, by linarith⟩

/-- Ring map `Z[x, y] → Z/3`: the constant term modulo 3. -/
noncomputable def cZ : MvPolynomial (Fin 2) ℤ →+* ZMod 3 :=
  (Int.castRingHom (ZMod 3)).comp constantCoeff

/-- Three coefficients of a vector over `Z[x, y]` modulo 3: of `x` and `y` in the middle entry
and (twice) of `y^2` in the first entry. -/
noncomputable def psiZ : (Fin 3 → MvPolynomial (Fin 2) ℤ) →+ (Fin 3 → ZMod 3) :=
  AddMonoidHom.mk' (fun v => ![((constantCoeff (pderiv 0 (v 1)) : ℤ) : ZMod 3),
      ((constantCoeff (pderiv 1 (v 1)) : ℤ) : ZMod 3),
      ((constantCoeff (pderiv 1 (pderiv 1 (v 0))) : ℤ) : ZMod 3)])
    (by intro a b; ext i; fin_cases i <;> simp)

lemma memA0 (v : Fin 3 → MvPolynomial (Fin 2) ℤ) :
    v ∈ LinearMap.ker (Matrix.mulVecLin A0) ↔
      X 0 ^ 2 * v 0 + 3 * X 0 * X 1 * v 1 + X 1 ^ 2 * v 2 = 0 := by
  rw [A0, mem_ker3]

lemma psiZ_smul : ∀ v ∈ LinearMap.ker (Matrix.mulVecLin A0), ∀ r : MvPolynomial (Fin 2) ℤ,
    psiZ (r • v) = cZ r • psiZ v := by
  intro v hv r
  rw [memA0] at hv
  obtain ⟨h0, h1, h2⟩ := ker_facts v hv
  have h3 : (3 : ZMod 3) = 0 := rfl
  ext i; fin_cases i <;>
    simp [psiZ, cZ, Derivation.leibniz, h0, h1, h2, h3]

lemma kerZ_ge : 3 ≤ mu (LinearMap.ker (Matrix.mulVecLin A0)) := by
  apply three_le _ psiZ cZ
  · exact Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian _)
  · exact psiZ_smul
  · intro i
    fin_cases i
    · refine ⟨![3 * X 1, -X 0, 0], by rw [memA0]; simp; ring, -1, by decide, ?_⟩
      ext j; fin_cases j <;> simp [psiZ, pderiv_X, pd3]
    · refine ⟨![0, X 1, -(3 * X 0)], by rw [memA0]; simp; ring, 1, by decide, ?_⟩
      ext j; fin_cases j <;> simp [psiZ, pderiv_X]
    · refine ⟨![X 1 ^ 2, 0, -(X 0 ^ 2)], by rw [memA0]; simp; ring, 2, by decide, ?_⟩
      ext j; fin_cases j <;>
        simp [psiZ, pderiv_X, Derivation.leibniz_pow, nsmul_eq_mul, map_ofNat]

/-- Three second-order coefficients of a vector over `Q[x, y]` with one entry. -/
noncomputable def psiQ : (Fin 1 → MvPolynomial (Fin 2) ℚ) →+ (Fin 3 → ℚ) :=
  AddMonoidHom.mk' (fun v => ![constantCoeff (pderiv 0 (pderiv 0 (v 0))),
      constantCoeff (pderiv 0 (pderiv 1 (v 0))), constantCoeff (pderiv 1 (pderiv 1 (v 0)))])
    (by intro a b; ext i; fin_cases i <;> simp)

lemma colQ (j : Fin 3) : (toQ A0).transpose j 0 = ![X 0 ^ 2, 3 * X 0 * X 1, X 1 ^ 2] j := by
  rw [Matrix.transpose_apply, toQ_A0]; fin_cases j <;> rfl

lemma spanQ_facts (v : Fin 1 → MvPolynomial (Fin 2) ℚ)
    (hv : v ∈ Submodule.span (MvPolynomial (Fin 2) ℚ) (Set.range (toQ A0).transpose)) :
    constantCoeff (v 0) = 0 ∧ constantCoeff (pderiv 0 (v 0)) = 0 ∧
      constantCoeff (pderiv 1 (v 0)) = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    rw [colQ]
    fin_cases j <;>
      simp [pderiv_X, pd3, Derivation.leibniz, Derivation.leibniz_pow, nsmul_eq_mul]
  | zero => simp
  | add x y _ _ hx hy => simp [hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2]
  | smul a x _ hx => simp [Derivation.leibniz, hx.1, hx.2.1, hx.2.2]

lemma spanQ_eq : mu (Submodule.span (MvPolynomial (Fin 2) ℚ) (Set.range (toQ A0).transpose)) = 3 := by
  have hmem : 3 ∈ {m : ℕ | ∃ g : Fin m → (Fin 1 → MvPolynomial (Fin 2) ℚ),
      Submodule.span (MvPolynomial (Fin 2) ℚ) (Set.range g) =
        Submodule.span (MvPolynomial (Fin 2) ℚ) (Set.range (toQ A0).transpose)} :=
    ⟨(toQ A0).transpose, rfl⟩
  refine le_antisymm (Nat.sInf_le hmem) ?_
  refine three_le _ psiQ constantCoeff ⟨3, hmem⟩ ?_ ?_
  · intro v hv r
    obtain ⟨h0, h1, h2⟩ := spanQ_facts v hv
    ext i; fin_cases i <;> simp [psiQ, Derivation.leibniz, h0, h1, h2]
  · intro i
    refine ⟨(toQ A0).transpose i, Submodule.subset_span (Set.mem_range_self i), ![2, 3, 2] i, by fin_cases i <;> norm_num, ?_⟩
    ext j
    simp only [psiQ, AddMonoidHom.mk'_apply, colQ]
    fin_cases i <;> fin_cases j <;>
      simp [pderiv_X, pd3, Derivation.leibniz, Derivation.leibniz_pow, nsmul_eq_mul, map_ofNat]

lemma kerQ_le : mu (LinearMap.ker (Matrix.mulVecLin (toQ A0))) ≤ 2 := by
  apply Nat.sInf_le
  refine ⟨![![3 * X 1, -X 0, 0], ![0, X 1, -(3 * X 0)]], le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, toQ_A0, mem_ker3]
    fin_cases j <;> simp <;> ring
  · intro v hv
    rw [toQ_A0, mem_ker3] at hv
    have hx : (X 0 : MvPolynomial (Fin 2) ℚ) ∣ v 2 := by
      have hd : (X 0 : MvPolynomial (Fin 2) ℚ) ∣ X 1 ^ 2 * v 2 :=
        ⟨-(X 0 * v 0 + 3 * X 1 * v 1), by linear_combination hv⟩
      rcases (X_prime (R := ℚ) (i := (0 : Fin 2))).dvd_or_dvd hd with h | h
      · exact absurd ((X_prime).dvd_of_dvd_pow h) (by rw [X_dvd_X]; decide)
      · exact h
    obtain ⟨c1, hc1⟩ := hx
    have h2 : X 0 * v 0 + 3 * X 1 * v 1 + X 1 ^ 2 * c1 = 0 := by
      have : (X 0 : MvPolynomial (Fin 2) ℚ) * (X 0 * v 0 + 3 * X 1 * v 1 + X 1 ^ 2 * c1) = 0 := by
        rw [hc1] at hv; linear_combination hv
      exact (mul_eq_zero.mp this).resolve_left (X_ne_zero _)
    have hy : (X 1 : MvPolynomial (Fin 2) ℚ) ∣ v 0 := by
      have hd : (X 1 : MvPolynomial (Fin 2) ℚ) ∣ X 0 * v 0 :=
        ⟨-(3 * v 1 + X 1 * c1), by linear_combination h2⟩
      rcases (X_prime (R := ℚ) (i := (1 : Fin 2))).dvd_or_dvd hd with h | h
      · exact absurd h (by rw [X_dvd_X]; decide)
      · exact h
    obtain ⟨a1, ha1⟩ := hy
    have h3 : X 0 * a1 + 3 * v 1 + X 1 * c1 = 0 := by
      have : (X 1 : MvPolynomial (Fin 2) ℚ) * (X 0 * a1 + 3 * v 1 + X 1 * c1) = 0 := by
        rw [ha1] at h2; linear_combination h2
      exact (mul_eq_zero.mp this).resolve_left (X_ne_zero _)
    have h13 : (C (3⁻¹ : ℚ) : MvPolynomial (Fin 2) ℚ) * 3 = 1 := by
      rw [← map_ofNat C 3, ← C_mul]; norm_num
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨![C 3⁻¹ * a1, -(C 3⁻¹ * c1)], ?_⟩
    funext j; fin_cases j <;> simp [Fin.sum_univ_two]
    · linear_combination ha1.symm + X 1 * a1 * h13
    · linear_combination (-(C (3⁻¹ : ℚ))) * h3 + v 1 * h13
    · linear_combination hc1.symm + X 0 * c1 * h13

theorem solution : ¬ (∀ (n k l : ℕ) (A : Matrix (Fin k) (Fin l) (MvPolynomial (Fin n) ℤ)),
    mu (Submodule.span (MvPolynomial (Fin n) ℚ) (Set.range (toQ A).transpose)) = l →
    mu (LinearMap.ker (Matrix.mulVecLin A)) = mu (LinearMap.ker (Matrix.mulVecLin (toQ A)))) := by
  intro h
  have e := h 2 1 3 A0 spanQ_eq
  have h1 := kerZ_ge
  have h2 := kerQ_le
  omega

end OMA.P_mo_420098

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_420098.main) := OMA.P_mo_420098.solution
