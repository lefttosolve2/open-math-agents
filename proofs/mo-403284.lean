import OMAStatements.S_mo_403284

/-!
# Proof of OMA.S_mo_403284.main

Since `K` has characteristic zero, it is infinite, so any nonconstant polynomial
`f : MvPolynomial (Fin n) K` (`n ≥ 2`) takes distinct values at `0` and some point `p₁ : Fin n → K`.
Substituting `u i = C (p₁ i) * X 0 ^ 2` yields `P(X 0 ^ 2)` where `P(T) = f(T • p₁) ∈ K[T]` has
`P(0) ≠ P(1)`, hence `natDegree P ≥ 1`. Passing to `L = AlgebraicClosure K`, the univariate
polynomial `Q(T) = P_L(T ^ 2)` has `natDegree Q ≥ 2`, so it factors as `(T - C r) * R` over `L`
with both factors non-units. Mapping `T ↦ X 0` pushes this factorization to
`MvPolynomial (Fin n) L`, while the retraction `X 0 ↦ T, X j ↦ 0` (`j ≠ 0`) proves both factors
and `v` remain non-units and nonzero.
-/

namespace OMA.P_mo_403284

private lemma exists_eval_ne_eval_zero {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (f : MvPolynomial (Fin n) K) (hf : ∀ c : K, f ≠ MvPolynomial.C c) :
    ∃ p : Fin n → K, MvPolynomial.eval p f ≠ MvPolynomial.eval 0 f := by
  by_contra h
  push Not at h
  have hfun : ∀ p : Fin n → K,
      MvPolynomial.eval p f = MvPolynomial.eval p (MvPolynomial.C (MvPolynomial.eval 0 f)) := by
    intro p
    simpa using h p
  have heq : f = MvPolynomial.C (MvPolynomial.eval 0 f) := MvPolynomial.funext_iff.mpr hfun
  exact hf (MvPolynomial.eval 0 f) heq

private lemma eval₁_comp_eval₂ {K : Type*} [Field K] {n : ℕ} (i0 : Fin n)
    (p₁ : Fin n → K) (g : MvPolynomial (Fin n) K) :
    let L := AlgebraicClosure K
    let ι : K →+* L := algebraMap K L
    let P : Polynomial K :=
      MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (p₁ i) * Polynomial.X) g
    let Q : Polynomial L := (P.map ι).comp (Polynomial.X ^ 2)
    Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i0) Q =
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp ι)
        (fun i => MvPolynomial.C (ι (p₁ i)) * MvPolynomial.X i0 ^ 2) g := by
  intro L ι
  induction g using MvPolynomial.induction_on with
  | C a => simp [ι]
  | add p q ihp ihq => simp only [map_add, Polynomial.map_add, Polynomial.add_comp] at ihp ihq ⊢; rw [ihp, ihq]
  | mul_X p i ih =>
    simp only [map_mul, MvPolynomial.eval₂Hom_X', Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp] at ih ⊢
    rw [ih]
    simp

private lemma eval_zero_line {K : Type*} [Field K] {n : ℕ} (p₁ : Fin n → K)
    (g : MvPolynomial (Fin n) K) :
    Polynomial.eval 0
        ((MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (p₁ i) * Polynomial.X)) g) =
      MvPolynomial.eval 0 g := by
  have hring :
      (Polynomial.evalRingHom (0 : K)).comp
          (MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (p₁ i) * Polynomial.X)) =
        (MvPolynomial.eval (0 : Fin n → K) : MvPolynomial (Fin n) K →+* K) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    · intro i; simp
  exact DFunLike.congr_fun hring g

private lemma eval_one_line {K : Type*} [Field K] {n : ℕ} (p₁ : Fin n → K)
    (g : MvPolynomial (Fin n) K) :
    Polynomial.eval 1
        ((MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (p₁ i) * Polynomial.X)) g) =
      MvPolynomial.eval p₁ g := by
  have hring :
      (Polynomial.evalRingHom (1 : K)).comp
          (MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (p₁ i) * Polynomial.X)) =
        (MvPolynomial.eval p₁ : MvPolynomial (Fin n) K →+* K) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    · intro i; simp
  exact DFunLike.congr_fun hring g

end OMA.P_mo_403284

theorem OMA.solution : type_of% @OMA.S_mo_403284.main := by
  intro K _ _ n hn f hf
  have hnpos : 0 < n := by omega
  let i0 : Fin n := ⟨0, hnpos⟩
  rcases OMA.P_mo_403284.exists_eval_ne_eval_zero f hf with ⟨p₁, hp₁⟩
  let u : Fin n → MvPolynomial (Fin n) K :=
    fun i => MvPolynomial.C (p₁ i) * MvPolynomial.X i0 ^ 2
  refine ⟨u, ?_⟩
  let L := AlgebraicClosure K
  let ι : K →+* L := algebraMap K L
  let P : Polynomial K :=
    MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (p₁ i) * Polynomial.X) f
  let PL : Polynomial L := P.map ι
  let Q : Polynomial L := PL.comp (Polynomial.X ^ 2)
  let eval₁ : Polynomial L →+* MvPolynomial (Fin n) L :=
    Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i0)
  let π : MvPolynomial (Fin n) L →+* Polynomial L :=
    MvPolynomial.eval₂Hom Polynomial.C (fun i => if i = i0 then Polynomial.X else 0)
  have hπ_eval₁ : ∀ q : Polynomial L, π (eval₁ q) = q := by
    have hcomp : π.comp eval₁ = RingHom.id (Polynomial L) := by
      apply Polynomial.ringHom_ext
      · intro a; simp [π, eval₁]
      · simp [π, eval₁]
    exact DFunLike.congr_fun hcomp
  have hv_eq :
      MvPolynomial.map ι (MvPolynomial.eval₂Hom MvPolynomial.C u f) = eval₁ Q := by
    have hmap :
        (MvPolynomial.map ι).comp (MvPolynomial.eval₂Hom MvPolynomial.C u) =
          MvPolynomial.eval₂Hom (MvPolynomial.C.comp ι)
            (fun i => MvPolynomial.C (ι (p₁ i)) * MvPolynomial.X i0 ^ 2) := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp
      · intro i; simp [u]
    have h1 :
        MvPolynomial.map ι (MvPolynomial.eval₂Hom MvPolynomial.C u f) =
          MvPolynomial.eval₂Hom (MvPolynomial.C.comp ι)
            (fun i => MvPolynomial.C (ι (p₁ i)) * MvPolynomial.X i0 ^ 2) f :=
      DFunLike.congr_fun hmap f
    have h2 :
        eval₁ Q =
          MvPolynomial.eval₂Hom (MvPolynomial.C.comp ι)
            (fun i => MvPolynomial.C (ι (p₁ i)) * MvPolynomial.X i0 ^ 2) f :=
      OMA.P_mo_403284.eval₁_comp_eval₂ i0 p₁ f
    exact h1.trans h2.symm
  have hP0 : P.eval 0 = MvPolynomial.eval 0 f := OMA.P_mo_403284.eval_zero_line p₁ f
  have hP1 : P.eval 1 = MvPolynomial.eval p₁ f := OMA.P_mo_403284.eval_one_line p₁ f
  have hP_deg : 1 ≤ P.natDegree := by
    by_contra hlt
    have h0 : P.natDegree = 0 := by omega
    rw [Polynomial.natDegree_eq_zero] at h0
    rcases h0 with ⟨c, hc⟩
    have heq : P.eval 1 = P.eval 0 := by simp [← hc]
    rw [hP1, hP0] at heq
    exact hp₁ heq
  have hPL_deg : 1 ≤ PL.natDegree := by
    simpa [PL, Polynomial.natDegree_map_eq_of_injective ι.injective] using hP_deg
  have hQ_deg : 2 ≤ Q.natDegree := by
    dsimp only [Q]
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
    omega
  have hQ_ne : Q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hQ_deg
    omega
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root Q (by
    intro hdeg0
    rw [Polynomial.degree_eq_natDegree hQ_ne] at hdeg0
    norm_cast at hdeg0
    omega)
  obtain ⟨R, hQR⟩ := Polynomial.dvd_iff_isRoot.mpr hr
  have hR_ne : R ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hQR
    exact hQ_ne hQR
  have hlin_ne : Polynomial.X - Polynomial.C r ≠ 0 := Polynomial.X_sub_C_ne_zero r
  have hR_deg : 1 ≤ R.natDegree := by
    have hd := congrArg Polynomial.natDegree hQR
    rw [Polynomial.natDegree_mul hlin_ne hR_ne, Polynomial.natDegree_X_sub_C] at hd
    omega
  have hv_fact :
      MvPolynomial.map ι (MvPolynomial.eval₂Hom MvPolynomial.C u f) =
        eval₁ (Polynomial.X - Polynomial.C r) * eval₁ R := by
    rw [hv_eq, hQR, map_mul]
  have hv_ne : MvPolynomial.map ι (MvPolynomial.eval₂Hom MvPolynomial.C u f) ≠ 0 := by
    intro h0
    apply hQ_ne
    rw [← hπ_eval₁ Q, ← hv_eq, h0, map_zero]
  have hv_not_unit : ¬ IsUnit (MvPolynomial.map ι (MvPolynomial.eval₂Hom MvPolynomial.C u f)) := by
    intro hu
    have huQ : IsUnit Q := by
      rw [← hπ_eval₁ Q, ← hv_eq]
      exact hu.map π
    have hd0 : Q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit huQ
    omega
  have hA_not_unit : ¬ IsUnit (eval₁ (Polynomial.X - Polynomial.C r)) := by
    intro hu
    have huL : IsUnit (Polynomial.X - Polynomial.C r) := by
      rw [← hπ_eval₁ (Polynomial.X - Polynomial.C r)]
      exact hu.map π
    have hd0 : (Polynomial.X - Polynomial.C r).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit huL
    rw [Polynomial.natDegree_X_sub_C] at hd0
    omega
  have hB_not_unit : ¬ IsUnit (eval₁ R) := by
    intro hu
    have huR : IsUnit R := by
      rw [← hπ_eval₁ R]
      exact hu.map π
    have hd0 : R.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit huR
    omega
  refine ⟨hv_ne, hv_not_unit, ?_⟩
  intro hirr
  rcases hirr.isUnit_or_isUnit hv_fact with hA | hB
  · exact hA_not_unit hA
  · exact hB_not_unit hB
