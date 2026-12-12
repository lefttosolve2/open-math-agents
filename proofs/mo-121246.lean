import OMAStatements.S_mo_121246
import Mathlib

/-!
The Euler derivation is `f ↦ ∑ X_i * ∂_i f`, so Euler's identity from Mathlib gives part 1.
It maps a homogeneous ideal into itself (decompose into homogeneous components), hence
descends to the quotient; the descended map is built from a section of the quotient map.
On a graded module the Euler operator multiplies the `j`-th component by `j`, which gives
the eigenspace statement and uniqueness in characteristic zero; the Leibniz rule is checked
on homogeneous polynomials and homogeneous elements, using that additive maps commute with
integer multiples. In characteristic `p`, `X^p` is homogeneous of degree `p`, not `0`.
-/

open MvPolynomial DirectSum in
open OMA.S_mo_121246 in
theorem OMA.solution : type_of% @OMA.S_mo_121246.main := by
  have hE : ∀ (K : Type) [CommRing K] (σ : Type) [Fintype σ] (f : MvPolynomial σ K),
      eulerDeriv K σ f = ∑ i : σ, X i * pderiv i f := by
    intro K _ σ _ f
    have h := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := K)
      (A := MvPolynomial σ K) (M := MvPolynomial σ K))
      (fun i : σ => (X i : MvPolynomial σ K) • pderiv i) Finset.univ) f
    rw [Finset.sum_apply] at h
    exact h
  have p1 : ∀ (K : Type) [CommRing K] (σ : Type) [Fintype σ] (d : ℕ)
      (f : MvPolynomial σ K), f.IsHomogeneous d → eulerDeriv K σ f = (d : K) • f := by
    intro K _ σ _ d f hf
    rw [hE, hf.sum_X_mul_pderiv]
    exact (Nat.cast_smul_eq_nsmul (R := K) d f).symm
  refine ⟨p1, ?_, ?_, ?_, ?_⟩
  · intro K _ σ _ I hI
    have hpres : ∀ f ∈ I, eulerDeriv K σ f ∈ I := by
      intro f hf
      have h1 : eulerDeriv K σ f = ∑ i ∈ Finset.range (f.totalDegree + 1),
          (i : K) • homogeneousComponent i f := by
        calc eulerDeriv K σ f
            = eulerDeriv K σ (∑ i ∈ Finset.range (f.totalDegree + 1),
                homogeneousComponent i f) := by rw [sum_homogeneousComponent]
          _ = ∑ i ∈ Finset.range (f.totalDegree + 1),
                (i : K) • homogeneousComponent i f := by
              rw [map_sum]
              exact Finset.sum_congr rfl fun i _ =>
                p1 K σ i _ (homogeneousComponent_isHomogeneous i f)
      rw [h1]
      exact I.sum_mem fun i _ => Submodule.smul_of_tower_mem I (i : K) (hI f hf i)
    refine ⟨hpres, ?_⟩
    have hwd : ∀ f g : MvPolynomial σ K, Ideal.Quotient.mk I f = Ideal.Quotient.mk I g →
        Ideal.Quotient.mk I (eulerDeriv K σ f) = Ideal.Quotient.mk I (eulerDeriv K σ g) := by
      intro f g h
      rw [Ideal.Quotient.eq] at h ⊢
      rw [← map_sub]
      exact hpres _ h
    have hsm : ∀ (c : K) (f : MvPolynomial σ K),
        c • Ideal.Quotient.mk I f = Ideal.Quotient.mk I (c • f) :=
      fun c f => (map_smul (Ideal.Quotient.mkₐ K I) c f).symm
    obtain ⟨T, hT⟩ : ∃ T : (MvPolynomial σ K ⧸ I) → (MvPolynomial σ K ⧸ I),
        ∀ f, T (Ideal.Quotient.mk I f) = Ideal.Quotient.mk I (eulerDeriv K σ f) :=
      ⟨fun q => Ideal.Quotient.mk I (eulerDeriv K σ
          (Function.surjInv Ideal.Quotient.mk_surjective q)),
        fun f => hwd _ _ (Function.surjInv_eq Ideal.Quotient.mk_surjective _)⟩
    obtain ⟨L, hL⟩ : ∃ L : (MvPolynomial σ K ⧸ I) →ₗ[K] (MvPolynomial σ K ⧸ I),
        ∀ q, L q = T q :=
      ⟨{ toFun := T
         map_add' := by
           intro a b
           obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
           obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
           rw [← map_add, hT, hT, hT, map_add, map_add]
         map_smul' := by
           intro c a
           obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
           show T (c • Ideal.Quotient.mk I f) = c • T (Ideal.Quotient.mk I f)
           rw [hsm, hT, hT, Derivation.map_smul, hsm] }, fun q => rfl⟩
    refine ⟨Derivation.mk' L ?_, fun f => (hL _).trans (hT f)⟩
    intro a b
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [hL, hL, hL, ← map_mul, hT, hT, hT, Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul]
  · intro K _
    have hQ : (pluckerQuadric24 K).IsHomogeneous 2 := by
      show (X 0 * X 5 - X 1 * X 4 + X 2 * X 3 : MvPolynomial (Fin 6) K).IsHomogeneous 2
      exact (((isHomogeneous_X K 0).mul (isHomogeneous_X K 5)).sub
        ((isHomogeneous_X K 1).mul (isHomogeneous_X K 4))).add
        ((isHomogeneous_X K 2).mul (isHomogeneous_X K 3))
    refine ⟨hQ, ?_, ?_⟩
    · have h := p1 K (Fin 6) 2 _ hQ
      rw [Nat.cast_ofNat] at h
      exact h
    · intro f hf d
      obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hf
      rw [← sum_homogeneousComponent g, Finset.sum_mul, map_sum]
      refine Ideal.sum_mem _ fun j _ => ?_
      rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr
        ((homogeneousComponent_isHomogeneous j g).mul hQ))]
      split_ifs
      · exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
      · exact zero_mem _
  · intro K _ _ M _ _
    have hW : ∀ (l : ℤ) (x : M l), weightEulerOp K M (DirectSum.of M l x)
        = (l : K) • DirectSum.of M l x :=
      fun l x => DirectSum.toModule_lof K l x
    have hcomp : ∀ (m : ⨁ j : ℤ, M j) (j : ℤ),
        (weightEulerOp K M m) j = (j : K) • m j := by
      intro m j
      induction m using DirectSum.induction_on with
      | zero => rw [map_zero, DirectSum.zero_apply, smul_zero]
      | of i x =>
        rw [hW, DirectSum.smul_apply]
        by_cases h : j = i
        · subst h
          rfl
        · rw [DirectSum.of_eq_of_ne i j x h, smul_zero, smul_zero]
      | add a b ha hb =>
        rw [map_add, DirectSum.add_apply, DirectSum.add_apply, ha, hb, smul_add]
    refine ⟨?_, ?_, ?_⟩
    · intro l m
      constructor
      · intro h
        refine ⟨m l, DFinsupp.ext fun j => ?_⟩
        by_cases hj : j = l
        · subst hj
          exact (DirectSum.of_eq_same j (m j)).symm
        · rw [DirectSum.of_eq_of_ne l j (m l) hj]
          have h1 := hcomp m j
          rw [h, DirectSum.smul_apply] at h1
          have h2 : ((l : K) - (j : K)) • m j = 0 := by rw [sub_smul, h1, sub_self]
          rcases smul_eq_zero.mp h2 with h3 | h3
          · exact absurd (Int.cast_injective (sub_eq_zero.mp h3)) (Ne.symm hj)
          · exact h3
      · rintro ⟨x, rfl⟩
        exact hW l x
    · intro T hT
      refine DirectSum.linearMap_ext K (fun i => LinearMap.ext fun x => ?_)
      show T (DirectSum.of M i x) = weightEulerOp K M (DirectSum.of M i x)
      rw [hT, hW]
    · intro σ _ act hact f m
      obtain ⟨h1, h2, h3, h4⟩ := hact
      have hz : ∀ f : MvPolynomial σ K, act f 0 = 0 := by
        intro f
        simpa using h2 f 0 0
      have hz0 : ∀ m : ⨁ j : ℤ, M j, act 0 m = 0 := by
        intro m
        simpa using h1 0 0 m
      have hzs : ∀ (f : MvPolynomial σ K) (l : ℤ) (m : ⨁ j : ℤ, M j),
          act f ((l : K) • m) = (l : K) • act f m := by
        intro f l m
        rw [Int.cast_smul_eq_zsmul (R := K) l m, Int.cast_smul_eq_zsmul (R := K) l (act f m)]
        exact map_zsmul (AddMonoidHom.mk' (act f) (h2 f)) l m
      have hhom : ∀ (d : ℕ) (f : MvPolynomial σ K), f.IsHomogeneous d →
          ∀ m : ⨁ j : ℤ, M j, weightEulerOp K M (act f m)
            = act (eulerDeriv K σ f) m + act f (weightEulerOp K M m) := by
        intro d f hf m
        induction m using DirectSum.induction_on with
        | zero => simp only [hz, map_zero, add_zero]
        | of l x =>
          obtain ⟨y, hy⟩ := h4 d f hf l x
          rw [p1 K σ d f hf, h3, hW l x, hzs, hy, hW, ← add_smul]
          congr 1
          rw [Int.cast_add, Int.cast_natCast, add_comm]
        | add a b ha hb =>
          simp only [h2, map_add, ha, hb]
          abel
      have hsum : ∀ m : ⨁ j : ℤ, M j,
          weightEulerOp K M (act (∑ i ∈ Finset.range (f.totalDegree + 1),
            homogeneousComponent i f) m)
          = act (eulerDeriv K σ (∑ i ∈ Finset.range (f.totalDegree + 1),
              homogeneousComponent i f)) m
            + act (∑ i ∈ Finset.range (f.totalDegree + 1), homogeneousComponent i f)
              (weightEulerOp K M m) := by
        refine Finset.sum_induction _ (fun g : MvPolynomial σ K => ∀ m : ⨁ j : ℤ, M j,
          weightEulerOp K M (act g m)
            = act (eulerDeriv K σ g) m + act g (weightEulerOp K M m)) ?_ ?_ ?_
        · intro a b ha hb m
          simp only [h1, map_add, ha, hb]
          abel
        · intro m
          simp only [hz0, map_zero, add_zero]
        · intro i _ m
          exact hhom i _ (homogeneousComponent_isHomogeneous i f) m
      rw [sum_homogeneousComponent] at hsum
      exact hsum m
  · intro K _ p _ hp
    have hX : ((X 0 : MvPolynomial (Fin 1) K) ^ p).IsHomogeneous p := by
      simpa using (isHomogeneous_X K (0 : Fin 1)).pow p
    refine ⟨?_, ?_⟩
    · rw [p1 K (Fin 1) p _ hX, CharP.cast_eq_zero, zero_smul]
    · intro h0
      have h := h0.inj_right hX (pow_ne_zero p (X_ne_zero 0))
      exact hp.ne_zero h.symm
