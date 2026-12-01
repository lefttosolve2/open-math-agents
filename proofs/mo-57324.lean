import OMAStatements.S_mo_57324

open OMA.S_mo_57324 Polynomial

universe u

private lemma cross_mul_eq {R : Type*} [CommRing R] [IsDomain R]
    {n d p q p' q' : R} (hd : d ≠ 0)
    (hp : n * q = p * d) (hp' : n * q' = p' * d) : p * q' = p' * q := by
  apply mul_right_cancel₀ hd
  calc
    p * q' * d = (p * d) * q' := by ac_rfl
    _ = (n * q) * q' := by rw [hp]
    _ = (n * q') * q := by ac_rfl
    _ = (p' * d) * q := by rw [hp']
    _ = p' * q * d := by ac_rfl

private lemma hasValue_unique {F : Type u} [Field F] {n d : VarPoly F} (hd : d ≠ 0)
    {a : I → AlgebraicClosure F} {z w : AlgebraicClosure F}
    (hz : hasValue n d a z) (hw : hasValue n d a w) : z = w := by
  let ev := MvPolynomial.eval₂Hom (algebraMap F (AlgebraicClosure F)) a
  obtain ⟨p, q, hp, hq, hz⟩ := hz
  obtain ⟨p', q', hp', hq', hw⟩ := hw
  change ev p = z * ev q at hz
  change ev p' = w * ev q' at hw
  have he := congrArg ev (cross_mul_eq hd hp hp')
  simp only [map_mul] at he
  rw [hz, hw] at he
  exact mul_right_cancel₀ (mul_ne_zero hq hq') (by
    simpa only [mul_assoc, mul_comm (ev q') (ev q)] using he)

private lemma hasValue_of_rename {F : Type u} [Field F] {n d : VarPoly F} (hd : d ≠ 0)
    {g : G} (hg : fixesFraction n d g) {a : I → AlgebraicClosure F}
    {z : AlgebraicClosure F} (hz : hasValue n d (a ∘ (g : I → I)) z) :
    hasValue n d a z := by
  obtain ⟨p, q, hp, hq, hz⟩ := hz
  let ren := MvPolynomial.rename (R := F) (fun i => g i)
  have hden : ren d ≠ 0 :=
    (MvPolynomial.rename_eq_zero_iff_of_injective d g.injective).not.mpr hd
  have hfix : ren n * d = n * ren d := hg
  have hren : ren n * ren q = ren p * ren d := by
    simpa only [map_mul] using congrArg ren hp
  refine ⟨ren p, ren q, cross_mul_eq hden hfix hren, ?_, ?_⟩
  · simpa only [ren, MvPolynomial.eval₂Hom_rename] using hq
  · simpa only [ren, MvPolynomial.eval₂Hom_rename] using hz

-- The degree calculation for a product of linear factors is adapted from `lift_vandermonde` in mo-143764.lean.
private lemma rootPoly_one_natDegree {K : Type u} [Field K] (a : I → K) :
    (rootPoly 1 a).natDegree = 6 := by
  simp [rootPoly, natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (a i))]

private lemma rootPoly_isRoot_iff {K : Type u} [Field K] {c : K} (hc : c ≠ 0)
    {a : I → K} {z : K} : (rootPoly c a).IsRoot z ↔ ∃ i, z = a i := by
  rw [rootPoly, root_mul, isRoot_prod]
  simp [IsRoot, hc, sub_eq_zero]

/-- The sextic with roots of multiplicities five and one is sent to a sextic with a
single distinct root, and sextics with a single distinct root retain that property. -/
theorem OMA.solution : type_of% @OMA.S_mo_57324.main := by
  rintro ⟨F, hF, h⟩
  let _ : Field F := hF
  obtain ⟨n, d, H, r, T, hd, hH, -, htrans, -, -, hT⟩ := h
  let ι := algebraMap F (AlgebraicClosure F)
  let aF : I → F := fun i => if i = 0 then 1 else 0
  let a : I → AlgebraicClosure F := ι ∘ aF
  let P := rootPoly 1 aF
  have hPdeg : P.natDegree = 6 := rootPoly_one_natDegree aF
  have hPlc : P.leadingCoeff = 1 := by
    change P.Monic
    simpa only [P, rootPoly, C_1, one_mul] using monic_prod_X_sub_C aF Finset.univ
  have hPmap : P.map ι = rootPoly (ι P.leadingCoeff) a := by
    rw [hPlc]
    simp [P, a, rootPoly, Polynomial.map_prod]
  obtain ⟨hTPdeg, hinv, hvalues⟩ := hT P hPdeg
  obtain ⟨b, hb, hbPoly⟩ := hvalues a hPmap
  have hb_const : b = fun _ => b 0 := by
    funext i
    obtain ⟨g, hg⟩ := htrans ((r 0).symm 0) ((r i).symm 0)
    have harg : (fun j => a (r 0 j)) = (fun j => a (r i j)) ∘ (g : G) := by
      funext j
      have hidx : r 0 j = 0 ↔ r i ((g : G) j) = 0 := by
        calc
          r 0 j = 0 ↔ j = (r 0).symm 0 := (r 0).eq_symm_apply.symm
          _ ↔ (g : G) j = (g : G) ((r 0).symm 0) := (g : G).injective.eq_iff.symm
          _ ↔ (g : G) j = (r i).symm 0 := by rw [hg]
          _ ↔ r i ((g : G) j) = 0 := (r i).eq_symm_apply
      simp only [a, Function.comp_apply, aF, hidx]
    have hb0 := hb 0
    rw [harg] at hb0
    exact hasValue_unique hd (hb i) (hasValue_of_rename hd ((hH (g : G)).mp g.property) hb0)
  rw [hb_const] at hbPoly
  obtain ⟨c, hc, hcPoly⟩ := (hT (T P) hTPdeg).2.2 (fun _ => b 0) hbPoly
  have hc_const : c = fun _ => c 0 := funext fun i => hasValue_unique hd (hc i) (hc 0)
  rw [hinv, hc_const] at hcPoly
  have hlead : ι P.leadingCoeff ≠ 0 := by simp [hPlc]
  have ha_eq (i : I) : a i = c 0 := by
    have hi : (P.map ι).IsRoot (a i) := by
      rw [hPmap]
      exact (rootPoly_isRoot_iff hlead).2 ⟨i, rfl⟩
    rw [hcPoly] at hi
    obtain ⟨j, hj⟩ := (rootPoly_isRoot_iff hlead).1 hi
    exact hj
  apply (one_ne_zero : (1 : AlgebraicClosure F) ≠ 0)
  simpa [a, aF, show (1 : I) ≠ 0 by decide] using (ha_eq 0).trans (ha_eq 1).symm
