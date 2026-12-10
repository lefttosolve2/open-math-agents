import OMAStatements.S_mo_261908

open CategoryTheory CategoryTheory.Limits Simplicial Filter Set
open scoped Topology

namespace MO261908

abbrev q0 : SSet.{0} := SSet.stdSimplex.obj ⦋0⦌
abbrev q1 : SSet.{0} := SSet.stdSimplex.obj ⦋1⦌
abbrev q2 : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.const _ _ 0

noncomputable def q3 : WidePushoutShape ℕ ⥤ SSet.{0} :=
  WidePushoutShape.wideSpan q0 (fun _ => q1)
    (fun _ => SSet.stdSimplex.map q2)

noncomputable def star : SSet.{0} := colimit q3

noncomputable def vertex : SSet.toTop.obj q0 :=
  (SimplexCategory.toTopHomeo ⦋0⦌).symm (stdSimplex.vertex 0)

noncomputable def q4 (x : SSet.toTop.obj q1) : ℝ :=
  (SimplexCategory.toTopHomeo ⦋1⦌ x).1 1

lemma q5 : Continuous q4 :=
  (continuous_apply 1).comp
    (continuous_subtype_val.comp (SimplexCategory.toTopHomeo ⦋1⦌).continuous)

abbrev q6 : stdSimplex ℝ (Fin 2) := stdSimplex.vertex 0

lemma q7 (x : SSet.toTop.obj q0) : x = vertex := by
  apply (SimplexCategory.toTopHomeo ⦋0⦌).injective
  unfold vertex
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  funext i
  have hi : i = 0 := @Subsingleton.elim (Fin 1) inferInstance _ _
  subst i
  have h := stdSimplex.sum_eq_one (SimplexCategory.toTopHomeo ⦋0⦌ x)
  change (∑ i : Fin 1, (SimplexCategory.toTopHomeo ⦋0⦌ x).1 i) = 1 at h
  rw [Fin.sum_univ_one] at h
  simpa using h

lemma q8 :
    (SSet.toTop.map (SSet.stdSimplex.map q2)).hom vertex =
      (SimplexCategory.toTopHomeo ⦋1⦌).symm q6 := by
  have hv := SimplexCategory.toTopHomeo_symm_naturality_apply q2
    (stdSimplex.vertex (0 : Fin 1))
  rw [stdSimplex.map_vertex] at hv
  exact hv.symm

lemma q9 (x : SSet.toTop.obj q0) :
    q4 ((SSet.toTop.map (SSet.stdSimplex.map q2)).hom x) = 0 := by
  rw [q7 x, q8]
  unfold q4
  rw [Homeomorph.apply_symm_apply]
  change (Pi.single (0 : Fin 2) (1 : ℝ)) 1 = 0
  norm_num

lemma qa {U : Set (stdSimplex ℝ (Fin 2))}
    (hU : U ∈ 𝓝 q6) :
    ∃ x ∈ U, x.1 1 ≠ 0 := by
  classical
  by_contra! h
  have hsub : U ⊆ {q6} := by
    intro x hx
    apply Set.mem_singleton_iff.mpr
    have hsum := stdSimplex.sum_eq_one x
    rw [Fin.sum_univ_two] at hsum
    change x.1 0 + x.1 1 = 1 at hsum
    rw [h x hx, add_zero] at hsum
    apply Subtype.ext
    funext i
    fin_cases i
    · simpa [q6] using hsum
    · simpa [q6] using h x hx
  have hnhds : ({q6} : Set (stdSimplex ℝ (Fin 2))) ∈
      𝓝 q6 := mem_of_superset hU hsub
  have hopen : IsOpen ({q6} : Set (stdSimplex ℝ (Fin 2))) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ rfl
    exact hnhds
  let _ : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  have hall := IsClopen.eq_univ ⟨isClosed_singleton, hopen⟩
    (Set.singleton_nonempty q6)
  have hmem : (stdSimplex.vertex 1 : stdSimplex ℝ (Fin 2)) ∈
      ({q6} : Set (stdSimplex ℝ (Fin 2))) := by rw [hall]; trivial
  have heq := congrArg (fun x : stdSimplex ℝ (Fin 2) => x.1 1)
    (Set.mem_singleton_iff.mp hmem)
  norm_num [q6] at heq

noncomputable def qb : Cocone (q3 ⋙ SSet.toTop) :=
  SSet.toTop.mapCocone (colimit.cocone q3)

noncomputable def qc : IsColimit qb :=
  isColimitOfPreserves SSet.toTop (colimit.isColimit q3)

noncomputable def qd : SSet.toTop.obj star := (qb.ι.app none).hom vertex

noncomputable def qe (n : ℕ) : SSet.toTop.obj q1 ⟶ SSet.toTop.obj star :=
  qb.ι.app (some n)

lemma qf (n : ℕ) :
    (qe n).hom ((SimplexCategory.toTopHomeo ⦋1⦌).symm q6) = qd := by
  rw [← q8]
  have h := qb.w (WidePushoutShape.Hom.init n)
  exact ConcreteCategory.congr_hom h vertex

noncomputable def qg (a : ℕ → ℝ) : Cocone (q3 ⋙ SSet.toTop) :=
  WidePushoutShape.mkCocone
    (TopCat.ofHom ⟨fun _ => 0, continuous_const⟩ : _ ⟶ TopCat.of ℝ)
    (fun n => TopCat.ofHom ⟨fun x => a n * q4 x,
      continuous_const.mul q5⟩)
    (by
      intro n
      apply TopCat.hom_ext
      ext x
      change a n * q4 ((SSet.toTop.map (SSet.stdSimplex.map q2)).hom x) = 0
      calc
        _ = a n * 0 := congrArg (fun r : ℝ => a n * r) (q9 x)
        _ = 0 := mul_zero _)

lemma qh : ¬ WeaklyLocallyCompactSpace (SSet.toTop.obj star) := by
  classical
  intro h
  let _ := h
  obtain ⟨K, hK, hn⟩ := exists_compact_mem_nhds qd
  have hbranch (n : ℕ) : ∃ x : SSet.toTop.obj q1,
      (qe n).hom x ∈ K ∧ q4 x ≠ 0 := by
    let e := (SimplexCategory.toTopHomeo ⦋1⦌).symm
    have hc : Continuous (fun x => (qe n).hom (e x)) :=
      (qe n).hom.continuous.comp e.continuous
    have hpre : (fun x => (qe n).hom (e x)) ⁻¹' K ∈ 𝓝 q6 :=
      hc.continuousAt.preimage_mem_nhds (by rwa [qf])
    obtain ⟨x, hx, hzero⟩ := qa hpre
    refine ⟨e x, hx, ?_⟩
    simpa [e, q4] using hzero
  choose p hp hne using hbranch
  let a (n : ℕ) : ℝ := (n : ℝ) / q4 (p n)
  let f : SSet.toTop.obj star ⟶ TopCat.of ℝ := qc.desc (qg a)
  have hf (n : ℕ) : f.hom ((qe n).hom (p n)) = (n : ℝ) := by
    have he := ConcreteCategory.congr_hom (qc.fac (qg a) (some n)) (p n)
    change f.hom ((qe n).hom (p n)) = a n * q4 (p n) at he
    exact he.trans (div_mul_cancel₀ _ (hne n))
  obtain ⟨b, hb⟩ := hK.bddAbove_image f.hom.continuous.continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt b
  exact (not_lt_of_ge (hb ⟨_, hp n, hf n⟩)) hn

end MO261908

theorem OMA.solution : type_of% @OMA.S_mo_261908.main := by
  refine ⟨MO261908.star, ?_, MO261908.qh⟩
  intro h
  let _ := h
  exact MO261908.qh inferInstance
