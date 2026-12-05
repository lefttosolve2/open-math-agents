import OMAStatements.S_mo_275077
import Mathlib

/-!
The statement is false: uniqueness fails. For `K = ℂ`, both `ℂ` (with the identity) and `ℂ × ℂ`
(with the diagonal map) are right algebraic closures: every nonconstant polynomial over `ℂ × ℂ`
is a pair of complex polynomials and factors into linear factors componentwise. But `ℂ` is not
ring-isomorphic to `ℂ × ℂ`, since `ℂ × ℂ` has zero divisors.
-/

open OMA.S_mo_275077 Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_275077.main) := by
  intro h
  have hred : ∀ u : ℂ[X], ∃ a u' : ℂ[X], u = a * u' ∧ a.natDegree ≤ 1 ∧
      ((a.natDegree = 1 ∧ u'.natDegree + 1 = u.natDegree) ∨
        (a.natDegree = 0 ∧ u.natDegree = 0 ∧ u'.natDegree = 0)) := by
    intro u
    by_cases hu : u.natDegree = 0
    · exact ⟨1, u, (one_mul u).symm, by simp, Or.inr ⟨by simp, hu, hu⟩⟩
    · have hu0 : u ≠ 0 := by
        rintro rfl
        exact hu Polynomial.natDegree_zero
      have hdeg : u.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hu0]
        exact_mod_cast hu
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root u hdeg
      obtain ⟨u', hu'⟩ := Polynomial.dvd_iff_isRoot.mpr hr
      have hu'0 : u' ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hu'
        exact hu0 hu'
      have hnd : u.natDegree = 1 + u'.natDegree := by
        rw [hu', Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hu'0,
          Polynomial.natDegree_X_sub_C]
      exact ⟨X - C r, u', hu', by rw [Polynomial.natDegree_X_sub_C],
        Or.inl ⟨Polynomial.natDegree_X_sub_C r, by omega⟩⟩
  have hA : ∀ e : ℂ ≃+* ℂ × ℂ, False := by
    intro e
    have hxy : e.symm (1, 0) * e.symm (0, 1) = 0 := by
      rw [← map_mul, Prod.mk_mul_mk, mul_zero, zero_mul, Prod.mk_zero_zero, map_zero]
    rcases mul_eq_zero.mp hxy with hx | hx
    · have h0 := congrArg e hx
      rw [e.apply_symm_apply, map_zero] at h0
      exact one_ne_zero (congrArg Prod.fst h0)
    · have h0 := congrArg e hx
      rw [e.apply_symm_apply, map_zero] at h0
      exact one_ne_zero (congrArg Prod.snd h0)
  have hB : IsAlgClosedRing ℂ := by
    have claim : ∀ n : ℕ, ∀ p : ℂ[X], p.natDegree = n + 1 →
        ∃ factors : List ℂ[X], (∀ q ∈ factors, q.natDegree = 1) ∧ factors.prod = p := by
      intro n
      induction n with
      | zero =>
        intro p hp
        refine ⟨[p], fun q hq => ?_, List.prod_singleton⟩
        rw [List.mem_singleton.mp hq]
        exact hp
      | succ n ih =>
        intro p hp
        obtain ⟨a, p', hpa, -, hcase⟩ := hred p
        rcases hcase with ⟨ha, hp'⟩ | ⟨-, hp0, -⟩
        · obtain ⟨fs, hfs, hprod⟩ := ih p' (by omega)
          refine ⟨a :: fs, ?_, ?_⟩
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hq
            · exact ha
            · exact hfs q hq
          · rw [List.prod_cons, hprod, hpa]
        · omega
    intro p hp
    exact claim (p.natDegree - 1) p (by omega)
  have hC : IsAlgClosedRing (ℂ × ℂ) := by
    obtain ⟨pair, hpair⟩ : ∃ pair : ℂ[X] → ℂ[X] → (ℂ × ℂ)[X],
        ∀ u v j, (pair u v).coeff j = (u.coeff j, v.coeff j) := by
      refine ⟨fun u v => u.map ((RingHom.id ℂ).prod (RingHom.id ℂ)) * C ((1, 0) : ℂ × ℂ) +
        v.map ((RingHom.id ℂ).prod (RingHom.id ℂ)) * C ((0, 1) : ℂ × ℂ), ?_⟩
      intro u v j
      rw [Polynomial.coeff_add, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C,
        Polynomial.coeff_map, Polynomial.coeff_map]
      ext <;> simp
    have hmap1 : ∀ u v, (pair u v).map (RingHom.fst ℂ ℂ) = u := by
      intro u v
      ext j
      rw [Polynomial.coeff_map, hpair]
      rfl
    have hmap2 : ∀ u v, (pair u v).map (RingHom.snd ℂ ℂ) = v := by
      intro u v
      ext j
      rw [Polynomial.coeff_map, hpair]
      rfl
    have hext : ∀ P Q : (ℂ × ℂ)[X], P.map (RingHom.fst ℂ ℂ) = Q.map (RingHom.fst ℂ ℂ) →
        P.map (RingHom.snd ℂ ℂ) = Q.map (RingHom.snd ℂ ℂ) → P = Q := by
      intro P Q h1 h2
      refine Polynomial.ext fun j => Prod.ext ?_ ?_
      · have h3 := Polynomial.ext_iff.mp h1 j
        rw [Polynomial.coeff_map, Polynomial.coeff_map] at h3
        exact h3
      · have h3 := Polynomial.ext_iff.mp h2 j
        rw [Polynomial.coeff_map, Polynomial.coeff_map] at h3
        exact h3
    have hmul : ∀ u v u' v', pair u v * pair u' v' = pair (u * u') (v * v') := by
      intro u v u' v'
      apply hext
      · rw [Polynomial.map_mul, hmap1, hmap1, hmap1]
      · rw [Polynomial.map_mul, hmap2, hmap2, hmap2]
    have hdec : ∀ P, P = pair (P.map (RingHom.fst ℂ ℂ)) (P.map (RingHom.snd ℂ ℂ)) := by
      intro P
      apply hext
      · rw [hmap1]
      · rw [hmap2]
    have hdegle : ∀ u v, (pair u v).natDegree ≤ max u.natDegree v.natDegree := by
      intro u v
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      rw [hpair, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (le_max_left _ _) hj),
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (le_max_right _ _) hj),
        Prod.mk_zero_zero]
    have hdeg1 : ∀ u v : ℂ[X], u.natDegree ≤ 1 → v.natDegree ≤ 1 →
        (u.natDegree = 1 ∨ v.natDegree = 1) → (pair u v).natDegree = 1 := by
      intro u v hu hv h1
      apply le_antisymm
      · exact (hdegle u v).trans (max_le hu hv)
      · apply Polynomial.le_natDegree_of_ne_zero
        rw [hpair]
        intro h0
        rcases h1 with h1 | h1
        · have hu0 : u ≠ 0 := by
            rintro rfl
            rw [Polynomial.natDegree_zero] at h1
            exact zero_ne_one h1
          apply Polynomial.leadingCoeff_ne_zero.mpr hu0
          rw [Polynomial.leadingCoeff, h1]
          exact congrArg Prod.fst h0
        · have hv0 : v ≠ 0 := by
            rintro rfl
            rw [Polynomial.natDegree_zero] at h1
            exact zero_ne_one h1
          apply Polynomial.leadingCoeff_ne_zero.mpr hv0
          rw [Polynomial.leadingCoeff, h1]
          exact congrArg Prod.snd h0
    have claim : ∀ n : ℕ, ∀ u v : ℂ[X], max u.natDegree v.natDegree = n + 1 →
        ∃ factors : List (ℂ × ℂ)[X], (∀ q ∈ factors, q.natDegree = 1) ∧
          factors.prod = pair u v := by
      intro n
      induction n with
      | zero =>
        intro u v huv
        refine ⟨[pair u v], fun q hq => ?_, List.prod_singleton⟩
        rw [List.mem_singleton.mp hq]
        rcases max_cases u.natDegree v.natDegree with hm | hm <;>
          apply hdeg1 <;> omega
      | succ n ih =>
        intro u v huv
        obtain ⟨a, u', hua, ha1, hca⟩ := hred u
        obtain ⟨b, v', hvb, hb1, hcb⟩ := hred v
        have hm1 := max_cases u.natDegree v.natDegree
        have hm2 := max_cases u'.natDegree v'.natDegree
        obtain ⟨fs, hfs, hprod⟩ := ih u' v' (by omega)
        refine ⟨pair a b :: fs, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact hdeg1 a b ha1 hb1 (by omega)
          · exact hfs q hq
        · rw [List.prod_cons, hprod, hmul, ← hua, ← hvb]
    intro P hP
    have hle := hdegle (P.map (RingHom.fst ℂ ℂ)) (P.map (RingHom.snd ℂ ℂ))
    rw [← hdec P] at hle
    obtain ⟨fs, hfs, hprod⟩ := claim
      (max (P.map (RingHom.fst ℂ ℂ)).natDegree (P.map (RingHom.snd ℂ ℂ)).natDegree - 1)
      (P.map (RingHom.fst ℂ ℂ)) (P.map (RingHom.snd ℂ ℂ)) (by omega)
    exact ⟨fs, hfs, hprod.trans (hdec P).symm⟩
  have hD : IsRightAlgebraic (RingHom.id ℂ) := by
    intro α
    refine ⟨X - C α, Polynomial.X_sub_C_ne_zero α, ?_⟩
    rw [show rightEval (RingHom.id ℂ) (X - C α) α = (X - C α).eval₂ (RingHom.id ℂ) α by
      rw [rightEval]; exact Polynomial.eval₂_eq_sum.symm]
    simp
  have hE : IsRightAlgebraic ((RingHom.id ℂ).prod (RingHom.id ℂ)) := by
    intro α
    refine ⟨(X - C α.1) * (X - C α.2),
      mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _), ?_⟩
    rw [show rightEval ((RingHom.id ℂ).prod (RingHom.id ℂ)) ((X - C α.1) * (X - C α.2)) α =
      ((X - C α.1) * (X - C α.2)).eval₂ ((RingHom.id ℂ).prod (RingHom.id ℂ)) α by
      rw [rightEval]; exact Polynomial.eval₂_eq_sum.symm]
    ext <;> simp
  obtain ⟨e, -⟩ := (h (K := ℂ)).2 ℂ (ℂ × ℂ) (RingHom.id ℂ) ((RingHom.id ℂ).prod (RingHom.id ℂ))
    ⟨inferInstance, hB, hD⟩ ⟨inferInstance, hC, hE⟩
  exact hA e
