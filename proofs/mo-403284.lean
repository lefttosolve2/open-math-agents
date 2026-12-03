import OMAStatements.S_mo_403284

-- Credit: @Oceanswave

/-!
Since `K` has characteristic zero (hence is infinite) and `f` is nonconstant,
`f` takes distinct values at `0` and some `a : Fin n → K`. Restricting `f` along
the quadratic curve `t ↦ a * t^2` (substituting `u i = C (a i) * X 0 ^ 2`) yields
a univariate polynomial in `X 0` of degree `2 * d ≥ 2` over `AlgebraicClosure K`,
which splits off a linear factor and is therefore nonzero, a nonunit, and reducible.
-/

theorem OMA.solution : type_of% @OMA.S_mo_403284.main := by
  intro K _ _ n hn f hf
  let i0 : Fin n := ⟨0, by omega⟩
  have hex : ∃ a : Fin n → K, MvPolynomial.eval a f ≠ MvPolynomial.eval 0 f := by
    by_contra h
    refine hf (MvPolynomial.eval 0 f) (MvPolynomial.funext fun x => ?_)
    rw [MvPolynomial.eval_C]
    by_contra hne
    exact h ⟨x, hne⟩
  rcases hex with ⟨a, ha⟩
  let u : Fin n → MvPolynomial (Fin n) K := fun i =>
    MvPolynomial.C (a i) * MvPolynomial.X i0 ^ 2
  refine ⟨u, ?_⟩
  let L := AlgebraicClosure K
  let ι : K →+* L := algebraMap K L
  let gHom : MvPolynomial (Fin n) K →+* Polynomial K :=
    MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (a i) * Polynomial.X)
  let g : Polynomial K := gHom f
  have hg0 : g.eval 0 = MvPolynomial.eval 0 f := by
    have hcomp : (Polynomial.evalRingHom (0 : K)).comp gHom = MvPolynomial.eval 0 := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [gHom]
      · intro i
        simp [gHom]
    exact congrArg (fun F => F f) hcomp
  have hg1 : g.eval 1 = MvPolynomial.eval a f := by
    have hcomp : (Polynomial.evalRingHom (1 : K)).comp gHom = MvPolynomial.eval a := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [gHom]
      · intro i
        simp [gHom]
    exact congrArg (fun F => F f) hcomp
  have hgdeg : 1 ≤ g.natDegree := by
    by_contra h0
    have hzero : g.natDegree = 0 := by omega
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hzero
    have heq : g.eval 1 = g.eval 0 := by
      rw [hC]
      simp
    exact ha (hg1.symm.trans (heq.trans hg0))
  let h : Polynomial L := (g.map ι).comp (Polynomial.X ^ 2)
  have hhdeg : 2 ≤ h.natDegree := by
    have hmap : (g.map ι).natDegree = g.natDegree :=
      Polynomial.natDegree_map_eq_of_injective ι.injective g
    rw [show h.natDegree = (g.map ι).natDegree * (Polynomial.X ^ 2 : Polynomial L).natDegree
        from Polynomial.natDegree_comp,
      hmap, Polynomial.natDegree_X_pow]
    omega
  let φ : Polynomial L →+* MvPolynomial (Fin n) L :=
    Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i0)
  let ψ : MvPolynomial (Fin n) L →+* Polynomial L :=
    MvPolynomial.eval₂Hom Polynomial.C (fun _ => Polynomial.X)
  have hψφ : ∀ p : Polynomial L, ψ (φ p) = p := by
    have hcomp : ψ.comp φ = RingHom.id (Polynomial L) := by
      apply Polynomial.ringHom_ext
      · intro c
        simp [φ, ψ]
      · simp [φ, ψ]
    intro p
    exact congrArg (fun F => F p) hcomp
  have hφh : φ h = MvPolynomial.map ι (MvPolynomial.eval₂Hom MvPolynomial.C u f) := by
    let lhsHom : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) L :=
      φ.comp ((Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ 2)).comp
        ((Polynomial.mapRingHom ι).comp gHom))
    let rhsHom : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) L :=
      (MvPolynomial.map ι).comp (MvPolynomial.eval₂Hom MvPolynomial.C u)
    have hcomp : lhsHom = rhsHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [lhsHom, rhsHom, gHom, φ]
      · intro i
        simp [lhsHom, rhsHom, gHom, u, φ]
    exact congrArg (fun F => F f) hcomp
  have hnotUnit : ∀ p : Polynomial L, p.natDegree ≠ 0 → ¬ IsUnit (φ p) := by
    intro p hp hu
    have hu' : IsUnit p := by
      have := hu.map ψ
      rwa [hψφ] at this
    have hdeg0 : p.degree = 0 := Polynomial.isUnit_iff_degree_eq_zero.mp hu'
    have hnd0 : p.natDegree = 0 :=
      Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hdeg0)
    exact hp hnd0
  have hhne : h ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hhdeg
    omega
  have hhdeg0 : h.degree ≠ 0 := by
    intro h0
    have hnd0 : h.natDegree = 0 :=
      Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  rcases IsAlgClosed.exists_root h hhdeg0 with ⟨r, hr⟩
  rcases Polynomial.dvd_iff_isRoot.mpr hr with ⟨q, hq⟩
  have hqdeg : 1 ≤ q.natDegree := by
    have hle : h.natDegree ≤ (Polynomial.X - Polynomial.C r).natDegree + q.natDegree := by
      rw [hq]
      exact Polynomial.natDegree_mul_le
    rw [Polynomial.natDegree_X_sub_C] at hle
    omega
  dsimp only
  rw [← hφh]
  refine ⟨?_, hnotUnit h (by omega), ?_⟩
  · intro hv0
    apply hhne
    rw [← hψφ h, hv0, map_zero]
  · intro hirr
    have hmul : φ h = φ (Polynomial.X - Polynomial.C r) * φ q := by
      rw [← map_mul, ← hq]
    rcases hirr.isUnit_or_isUnit hmul with h1 | h2
    · exact hnotUnit (Polynomial.X - Polynomial.C r)
        (by rw [Polynomial.natDegree_X_sub_C]; omega) h1
    · exact hnotUnit q (by omega) h2
