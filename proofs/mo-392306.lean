import OMAStatements.S_mo_392306

open OMA.S_mo_392306

namespace OMA.P_mo_392306

instance emptyGL (R : Type) [CommRing R] : Subsingleton (MatrixGL 0 R) :=
  ⟨fun a b => Units.ext (Subsingleton.elim a.val b.val)⟩

lemma evalOne (R : Type) [CommRing R] :
    matrixEvaluation (Int.castRingHom R) (1 : MatrixGL 0 R) =
      (Int.castRingHom R).comp (matrixEvaluation (RingHom.id ℤ) (1 : MatrixGL 0 ℤ)) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [matrixEvaluation]
  · intro i
    cases i with
    | none => simp [matrixEvaluation]
    | some ij => exact Fin.elim0 ij.1

lemma connected (S : Set (MatrixGL 0 Qbar)) : ZariskiConnected S := by
  intro U V hU hV hcov hd
  by_cases h : (1 : MatrixGL 0 Qbar) ∈ U
  · left
    intro x hx
    simpa only [Subsingleton.elim x (1 : MatrixGL 0 Qbar)] using h
  · right
    intro x hx
    rcases hcov hx with hxU | hxV
    · exact (h (Subsingleton.elim x 1 ▸ hxU)).elim
    · exact hxV

lemma closed (H : Subgroup (MatrixGL 0 Qbar)) :
    ZariskiClosed (H : Set (MatrixGL 0 Qbar)) := by
  refine ⟨∅, ?_⟩
  ext g
  have hg : g ∈ H := Subsingleton.elim (1 : MatrixGL 0 Qbar) g ▸ H.one_mem
  simp [matrixZeroSet, hg]

end OMA.P_mo_392306

open OMA.P_mo_392306

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392306.main) := by
  classical
  intro h
  let e := matrixEvaluation (RingHom.id ℤ) (1 : MatrixGL 0 ℤ)
  let E : Set (Coordinates 0 ℤ) := RingHom.ker e
  have he : determinantRelation 0 ∈ E := by
    change e (determinantRelation 0) = 0
    change e (MvPolynomial.X none *
      Matrix.det (Matrix.of (fun i j : Fin 0 => MvPolynomial.X (some (i, j)) : Fin 0 → Fin 0 → Coordinates 0 ℤ)) - 1) = 0
    rw [Matrix.det_isEmpty, mul_one]
    simp [e, matrixEvaluation]
  have hspan : Ideal.span (insert (determinantRelation 0) E) = RingHom.ker e := by
    rw [Set.insert_eq_of_mem he]
    exact Ideal.span_eq _
  have hflat : Module.Flat ℤ (Coordinates 0 ℤ ⧸ Ideal.span (insert (determinantRelation 0) E)) := by
    rw [hspan]
    have hs : Function.Surjective e := by
      intro z
      refine ⟨MvPolynomial.C z, ?_⟩
      simp [e, matrixEvaluation]
    exact Module.Flat.of_linearEquiv (e.quotientKerEquivOfSurjective hs).toAddEquiv.toIntLinearEquiv
  have hone (R : Type) [CommRing R] : (1 : MatrixGL 0 R) ∈ matrixZeroSet (Int.castRingHom R) E := by
    intro q hq
    rw [evalOne]
    change (Int.castRingHom R) (e q) = 0
    rw [RingHom.mem_ker.mp hq, map_zero]
  let G : IntegralModel 0 :=
    { equations := E
      flat := hflat
      one_mem := hone
      mul_mem := by
        intro R _ x y hx hy
        rw [Subsingleton.elim (x * y) 1]
        exact hone R
      inv_mem := by
        intro R _ x hx
        rw [Subsingleton.elim x⁻¹ 1]
        exact hone R }
  have hr : GeometricallyReductive G := by
    refine ⟨connected _, ?_⟩
    intro U hu hc ht hn hi
    exact Subsingleton.elim _ _
  have hk : CompactModuloCenter G := by
    unfold CompactModuloCenter
    infer_instance
  have ht : IsMaximalRationalTorus G ∅ := by
    refine ⟨G.points Qbar, ?_, ?_, ?_⟩
    · ext g
      simp [torusPoints, matrixZeroSet]
    · refine ⟨closed _, connected _, 1, ?_⟩
      intro g hg i j hij
      exact Fin.elim0 i
    · intro L hL htor hle
      exact Subsingleton.elim _ _
  obtain ⟨p, hp, φ, hc, ⟨x, hx⟩, hrest⟩ := h 0 G ∅ hr hk ht
  exact hx (Subsingleton.elim _ _)
