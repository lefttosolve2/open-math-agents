import OMAStatements.S_mo_227550

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_227550.main := by
  classical
  intro G _ _ K a ha _ hinv σ
  let A (g i : G) : K := a (g * i)
  let B (g i : G) : K := σ (a (g * i))
  -- Orbit sums of rational polynomials are invariant under left translation.
  have hrat (P : MvPolynomial G ℚ) :
      (∑ g, aeval (A g) P) = ∑ g, aeval (B g) P := by
    let Q : MvPolynomial G ℚ := ∑ g : G, rename (g * ·) P
    have hQ (k : G) : rename (k * ·) Q = Q := by
      simp only [Q, map_sum, rename_rename, Function.comp_def, ← mul_assoc]
      exact Equiv.sum_comp (Equiv.mulLeft k) (fun g => rename (g * ·) P)
    obtain ⟨q, hq⟩ := hinv Q hQ
    have he : aeval a Q = aeval (fun i => σ (a i)) Q := by
      calc
        aeval a Q = σ (aeval a Q) := by
          rw [hq]
          exact (σ.commutes q).symm
        _ = aeval (fun i => σ (a i)) Q := comp_aeval_apply (f := a) σ.toAlgHom Q
    simpa only [Q, map_sum, aeval_rename, Function.comp_def, A, B] using he
  -- Extending the coefficients to K preserves equality of orbit sums.
  have horbit (P : MvPolynomial G K) :
      (∑ g, aeval (A g) P) = ∑ g, aeval (B g) P := by
    induction P using MvPolynomial.induction_on' with
    | monomial d c =>
      have hm := hrat (monomial d (1 : ℚ))
      simp only [aeval_monomial, map_one, one_mul] at hm
      simpa only [aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply, Finset.mul_sum]
        using congrArg (fun t => c * t) hm
    | add P Q hP hQ =>
      simp only [map_add, Finset.sum_add_distrib, hP, hQ]
  by_contra hn
  push Not at hn
  choose i hi using hn
  have hfirst (g : G) : B 1 (i g) ≠ A g (i g) := by simpa [A, B] using hi g
  have hsecond (g : G) (hg : g ≠ 1) : B 1 1 ≠ B g 1 := by
    simpa [B] using (fun h => hg (ha (σ.injective h)).symm :
      σ (a 1) ≠ σ (a g))
  -- Separate the marked B-point from every A-point and every other B-point.
  let P : MvPolynomial G K :=
    (∏ g : G, (X (i g) - C (A g (i g)))) *
      ∏ g ∈ (Finset.univ : Finset G).erase 1, (X 1 - C (B g 1))
  have heval (v : G → K) :
      aeval v P = (∏ g : G, (v (i g) - A g (i g))) *
        ∏ g ∈ (Finset.univ : Finset G).erase 1, (v 1 - B g 1) := by
    simp [P]
  have hzeroA (g : G) : aeval (A g) P = 0 := by
    rw [heval]
    exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ g) (sub_self _)) _
  have hzeroB (g : G) (hg : g ≠ 1) : aeval (B g) P = 0 := by
    rw [heval]
    exact mul_eq_zero_of_right _
      (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hg, Finset.mem_univ g⟩) (sub_self _))
  have hnonzero : aeval (B 1) P ≠ 0 := by
    rw [heval]
    exact mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun g _ => sub_ne_zero.mpr (hfirst g))
      (Finset.prod_ne_zero_iff.mpr fun g hg => sub_ne_zero.mpr (hsecond g (Finset.ne_of_mem_erase hg)))
  apply hnonzero
  calc
    aeval (B 1) P = ∑ g, aeval (B g) P := by
      symm
      exact Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _) (fun g _ hg => hzeroB g hg)
    _ = ∑ g, aeval (A g) P := (horbit P).symm
    _ = 0 := Finset.sum_eq_zero fun g _ => hzeroA g
