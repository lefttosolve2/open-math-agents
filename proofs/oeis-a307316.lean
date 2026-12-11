import OMAStatements.S_oeis_a307316

namespace OMA.S_oeis_a307316

open scoped BigOperators Sym2
open Finset MvPolynomial

noncomputable section

private abbrev Exp (n : ℕ) := Edge n →₀ ℕ

private def degreeAt {n : ℕ} (a : Exp n) (v : Fin n) : ℕ :=
  ∑ e : Edge n, if v ∈ e.val then a e else 0

private def active {n : ℕ} (a : Exp n) : Finset (Fin n) :=
  univ.filter (fun v => 0 < degreeAt a v)

private lemma mem_active {n : ℕ} {a : Exp n} {v : Fin n} :
    v ∈ active a ↔ ∃ e ∈ a.support, v ∈ e.val := by
  classical
  change v ∈ univ.filter (fun v => 0 < degreeAt a v) ↔ _
  simp only [mem_filter, mem_univ, true_and]
  unfold degreeAt
  rw [Finset.sum_pos_iff_of_nonneg (fun i _ => Nat.zero_le _)]
  simp only [Finset.mem_univ, true_and, Finsupp.mem_support_iff]
  constructor
  · rintro ⟨e, he⟩
    split at he
    · exact ⟨e, Nat.ne_of_gt he, ‹v ∈ e.val›⟩
    · omega
  · rintro ⟨e, he, hv⟩
    exact ⟨e, by simp [hv, Nat.pos_of_ne_zero he]⟩

private abbrev Active {n : ℕ} (a : Exp n) := (↑(active a) : Type)

private def activePair {n : ℕ} (a : Exp n) (e : a.support) : Sym2 (Active a) :=
  e.val.val.pmap (fun v hv => ⟨v, mem_active.mpr ⟨e.val, e.property, hv⟩⟩)
    (fun _ h => h)

private lemma activePair_map_val {n : ℕ} (a : Exp n) (e : a.support) :
    (activePair a e).map Subtype.val = e.val.val := by
  rcases e with ⟨⟨e, he⟩, hs⟩
  induction e using Sym2.ind
  rfl

private def edgeVariable {n : ℕ} (e : Sym2 (Fin n)) : PolynomialRing n := by
  classical
  exact if h : e.IsDiag then 0 else X ⟨e, h⟩

private lemma edgeVariable_of_edge {n : ℕ} (e : Edge n) :
    edgeVariable e.val = X e := by
  simp [edgeVariable, e.property]

private lemma edgeVariable_diag {n : ℕ} (u : Fin n) :
    edgeVariable s(u,u) = 0 := by
  simp [edgeVariable]

-- Sum over all maps of the active vertices to particle indices; a collapsed edge contributes zero.
private def mappedMonomial {m n : ℕ} (a : Exp m) (f : Active a → Fin n) :
    PolynomialRing n :=
  ∏ e : a.support, edgeVariable ((activePair a e).map f) ^ a e.val

private def homPolynomial {m : ℕ} (n : ℕ) (a : Exp m) : PolynomialRing n :=
  ∑ f : Active a → Fin n, mappedMonomial a f

private lemma sum_degreeAt {n : ℕ} (a : Exp n) :
    (∑ v : Fin n, degreeAt a v) = 2 * ∑ e : Edge n, a e := by
  classical
  unfold degreeAt
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := he
    simp only [Sym2.mem_iff]
    rw [← Finset.sum_filter]
    have hfilter : (univ.filter (fun x : Fin n => x = u ∨ x = v)) = {u, v} := by
      ext x
      simp
    rw [hfilter, sum_pair huv]
    omega

private lemma card_active_le {n : ℕ} (a : Exp n) :
    (active a).card ≤ 2 * ∑ e : Edge n, a e := by
  classical
  rw [← sum_degreeAt]
  calc
    (active a).card = ∑ _ ∈ active a, 1 := by simp
    _ ≤ ∑ v ∈ active a, degreeAt a v :=
      Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
    _ ≤ ∑ v : Fin n, degreeAt a v := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)


private lemma activePair_nonDiag {n : ℕ} (a : Exp n) (e : a.support) :
    ¬ (activePair a e).IsDiag := by
  intro h
  have hm := h.map (f := Subtype.val)
  rw [activePair_map_val] at hm
  exact e.val.property hm

private lemma activePair_mem {n : ℕ} (a : Exp n) (e : a.support) (v : Active a) :
    v ∈ activePair a e ↔ v.val ∈ e.val.val := by
  rw [← activePair_map_val a e, Sym2.mem_map]
  constructor
  · intro hv
    exact ⟨v, hv, rfl⟩
  · rintro ⟨u, hu, heq⟩
    rwa [Subtype.ext heq] at hu

private def imagesNonDiag {m n : ℕ} (a : Exp m) (f : Active a → Fin n) : Prop :=
  ∀ e : a.support, ¬ ((activePair a e).map f).IsDiag

private def imageEdge {m n : ℕ} {a : Exp m} {f : Active a → Fin n}
    (h : imagesNonDiag a f) (e : a.support) : Edge n :=
  ⟨(activePair a e).map f, h e⟩

private def imageExp {m n : ℕ} {a : Exp m} {f : Active a → Fin n}
    (h : imagesNonDiag a f) : Exp n :=
  ∑ e : a.support, Finsupp.single (imageEdge h e) (a e.val)

private lemma imageExp_apply {m n : ℕ} {a : Exp m} {f : Active a → Fin n}
    (h : imagesNonDiag a f) (e : Edge n) :
    imageExp h e = ∑ z : a.support, if imageEdge h z = e then a z.val else 0 := by
  classical
  simp [imageExp, Finsupp.single_apply]

private lemma imageExp_total {m n : ℕ} {a : Exp m} {f : Active a → Fin n}
    (h : imagesNonDiag a f) : (∑ e : Edge n, imageExp h e) = ∑ e : Edge m, a e := by
  classical
  simp_rw [imageExp_apply]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, mem_univ, if_true]
  calc
    (∑ e : a.support, a e.val) = ∑ e ∈ a.support, a e := Finset.sum_attach _ _
    _ = ∑ e : Edge m, a e := Finset.sum_subset (Finset.subset_univ _)
      fun e _ he => Finsupp.notMem_support_iff.mp he

private lemma imagesNonDiag_of_injective {m n : ℕ} {a : Exp m} {f : Active a → Fin n}
    (hf : Function.Injective f) : imagesNonDiag a f := by
  intro e
  rw [Sym2.isDiag_map hf]
  exact activePair_nonDiag a e

private lemma mappedMonomial_eq_monomial {m n : ℕ} {a : Exp m} {f : Active a → Fin n}
    (h : imagesNonDiag a f) : mappedMonomial a f = monomial (imageExp h) (1 : ℚ) := by
  classical
  unfold mappedMonomial imageExp
  have hs (s : Finset (↑a.support)) :
      (∏ e ∈ s, edgeVariable ((activePair a e).map f) ^ a e.val) =
        monomial (∑ e ∈ s, Finsupp.single (imageEdge h e) (a e.val)) (1 : ℚ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert e s he ih =>
      rw [prod_insert he, sum_insert he, ih]
      change edgeVariable (imageEdge h e).val ^ a e.val * _ = _
      rw [edgeVariable_of_edge (imageEdge h e), X_pow_eq_monomial, monomial_mul]
      simp
  exact hs univ

private lemma mappedMonomial_eq_zero {m n : ℕ} {a : Exp m} {f : Active a → Fin n}
    (h : ¬ imagesNonDiag a f) : mappedMonomial a f = 0 := by
  classical
  unfold imagesNonDiag at h
  push Not at h
  obtain ⟨e, he⟩ := h
  apply Finset.prod_eq_zero (mem_univ e)
  have hpos := Finsupp.mem_support_iff.mp e.property
  simp [edgeVariable, he, zero_pow hpos]

private lemma active_image {m n : ℕ} {a : Exp m} {f : Active a → Fin n}
    (h : imagesNonDiag a f) : active (imageExp h) = univ.image f := by
  classical
  ext v
  rw [mem_active, Finset.mem_image]
  simp only [mem_univ, true_and, Finsupp.mem_support_iff]
  constructor
  · rintro ⟨e, he, hv⟩
    obtain ⟨z, hz, hza⟩ : ∃ z : a.support, imageEdge h z = e ∧ a z.val ≠ 0 := by
      by_contra! h0
      apply he
      rw [imageExp_apply]
      refine sum_eq_zero fun z _ => ?_
      split
      · exact h0 z ‹imageEdge h z = e›
      · rfl
    subst e
    change v ∈ (activePair a z).map f at hv
    obtain ⟨u, _, hu⟩ := Sym2.mem_map.mp hv
    exact ⟨u, hu⟩
  · rintro ⟨u, rfl⟩
    obtain ⟨e, he, hmem⟩ := mem_active.mp u.property
    let z : ↑a.support := ⟨e, he⟩
    refine ⟨imageEdge h z, ?_, ?_⟩
    · rw [imageExp_apply]
      exact Nat.ne_of_gt ((Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mpr
        ⟨z, mem_univ z, by simpa [z] using Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he)⟩)
    · exact Sym2.mem_map.mpr ⟨u, (activePair_mem a z u).mpr hmem, rfl⟩

private lemma image_card_lt_or_inj {m n : ℕ} {a : Exp m} {f : Active a → Fin n}
    (h : imagesNonDiag a f) :
    (active (imageExp h)).card < (active a).card ∨ Function.Injective f := by
  classical
  rw [active_image h]
  by_cases hi : Set.InjOn f (↑(univ : Finset (Active a)))
  · exact Or.inr fun _ _ h => hi (by simp) (by simp) h
  · left
    have hh := (Finset.card_image_le (s := (univ : Finset (Active a))) (f := f))
    have he := (Finset.card_image_iff (s := (univ : Finset (Active a))) (f := f))
    rw [← he] at hi
    simpa using lt_of_le_of_ne hh hi


private lemma relabel_comp {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    relabel (σ.trans τ) = relabel τ ∘ relabel σ := by
  funext e
  apply Subtype.ext
  exact congrFun (Sym2.map_comp (f := σ) (g := τ)) e.val

private lemma rename_edgeVariable {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Sym2 (Fin n)) :
    rename (relabel σ) (edgeVariable e) = edgeVariable (e.map σ) := by
  classical
  by_cases h : e.IsDiag
  · simp [edgeVariable, h, h.map]
  · let e' : Edge n := ⟨e, h⟩
    change rename (relabel σ) (edgeVariable e'.val) =
      edgeVariable (relabel σ e').val
    simp [edgeVariable_of_edge]

private lemma rename_mappedMonomial {m n : ℕ} (a : Exp m) (f : Active a → Fin n)
    (σ : Equiv.Perm (Fin n)) :
    rename (relabel σ) (mappedMonomial a f) = mappedMonomial a (σ ∘ f) := by
  simp [mappedMonomial, map_prod, map_pow, rename_edgeVariable, Sym2.map_map]

private lemma homPolynomial_invariant {m n : ℕ} (a : Exp m) (σ : Equiv.Perm (Fin n)) :
    rename (relabel σ) (homPolynomial n a) = homPolynomial n a := by
  simp only [homPolynomial, map_sum, rename_mappedMonomial]
  exact Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Active a)) σ) _ _ (fun _ => rfl)

private lemma mappedMonomial_homogeneous {m n : ℕ} (a : Exp m) (f : Active a → Fin n) :
    (mappedMonomial a f).IsHomogeneous (∑ e : Edge m, a e) := by
  classical
  by_cases h : imagesNonDiag a f
  · rw [mappedMonomial_eq_monomial h]
    apply isHomogeneous_monomial
    rw [Finsupp.degree_eq_sum, imageExp_total]
  · rw [mappedMonomial_eq_zero h]
    exact isHomogeneous_zero _ _ _

private lemma homPolynomial_mem {m n d : ℕ} {a : Exp m}
    (ha : (∑ e : Edge m, a e) = d) :
    homPolynomial n a ∈ symmetricHomogeneous n d := by
  refine ⟨?_, ?_⟩
  · change (homPolynomial n a).IsHomogeneous d
    rw [← ha]
    exact IsHomogeneous.sum _ _ _ fun f _ => mappedMonomial_homogeneous a f
  · apply (Submodule.mem_iInf _).mpr
    intro σ
    change rename (relabel σ) (homPolynomial n a) - homPolynomial n a = 0
    rw [homPolynomial_invariant, sub_self]

private lemma mappedMonomial_subtype {n : ℕ} (a : Exp n) :
    mappedMonomial a (Subtype.val : Active a → Fin n) = monomial a (1 : ℚ) := by
  classical
  unfold mappedMonomial
  simp only [activePair_map_val, edgeVariable_of_edge]
  exact (Finset.prod_attach a.support (fun e => X e ^ a e)).trans
    (prod_X_pow_eq_monomial (R := ℚ) (s := a))

private lemma mappedMonomial_injective {n : ℕ} {a : Exp n} {f : Active a → Fin n}
    (hf : Function.Injective f) :
    ∃ σ : Equiv.Perm (Fin n),
      mappedMonomial a f = rename (relabel σ) (monomial a (1 : ℚ)) := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair Subtype.val f Subtype.val_injective hf
  refine ⟨σ, ?_⟩
  rw [← mappedMonomial_subtype a, rename_mappedMonomial]
  congr 1
  exact (funext hσ).symm

private def symmetrize {n : ℕ} : PolynomialRing n →ₗ[ℚ] PolynomialRing n :=
  ∑ σ : Equiv.Perm (Fin n), (rename (relabel σ)).toLinearMap

private lemma symmetrize_apply {n : ℕ} (p : PolynomialRing n) :
    symmetrize p = ∑ σ : Equiv.Perm (Fin n), rename (relabel σ) p := by
  simp [symmetrize, LinearMap.sum_apply]

private lemma symmetrize_rename {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : PolynomialRing n) :
    symmetrize (rename (relabel σ) p) = symmetrize p := by
  simp only [symmetrize_apply]
  refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun τ => ?_
  rw [rename_rename, ← relabel_comp]
  rfl

private lemma symmetrize_of_invariant {n : ℕ} {p : PolynomialRing n}
    (hp : ∀ σ : Equiv.Perm (Fin n), rename (relabel σ) p = p) :
    symmetrize p = (Fintype.card (Equiv.Perm (Fin n)) : ℚ) • p := by
  simp [symmetrize_apply, hp, Nat.cast_smul_eq_nsmul]

private lemma expOf_iso {n d : ℕ} {a b : Leafless n d}
    (h : ∃ σ : Equiv.Perm (Fin n),
      Finsupp.mapDomain (relabel σ) (Finsupp.equivFunOnFinite.symm (fun e => (a.val e).val)) =
        Finsupp.equivFunOnFinite.symm (fun e => (b.val e).val)) :
    (graphIso n d).r a b := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨σ, fun e => Fin.ext ?_⟩
  have hi : Function.Injective (relabel σ) := by
    intro e e' he
    have hz := congrArg (relabel σ.symm) he
    have he0 (x : Edge n) : relabel σ.symm (relabel σ x) = x := by
      apply Subtype.ext
      change (x.val.map σ).map σ.symm = x.val
      rw [Sym2.map_map]
      have hh : (σ.symm : Fin n → Fin n) ∘ σ = id := funext σ.symm_apply_apply
      rw [hh, Sym2.map_id]
      rfl
    rwa [he0, he0] at hz
  have he := DFunLike.congr_fun hσ (relabel σ e)
  rw [Finsupp.mapDomain_apply hi] at he
  simpa using he.symm


private def qmk (n : ℕ) : PolynomialRing n →ₐ[ℚ] PolynomialRing n ⧸ momentumIdeal n :=
  Ideal.Quotient.mkₐ ℚ (momentumIdeal n)

private lemma sum_edgeVariable {n : ℕ} (u : Fin n) :
    (∑ v : Fin n, edgeVariable s(u,v)) =
      ∑ e : Edge n, if u ∈ e.val then X e else 0 := by
  classical
  let s := (univ : Finset (Fin n)).erase u
  have hs : (∑ v ∈ s, edgeVariable s(u,v)) = ∑ v : Fin n, edgeVariable s(u,v) := by
    have hh := Finset.sum_erase_add (univ : Finset (Fin n))
      (fun v => edgeVariable s(u,v)) (Finset.mem_univ u)
    simpa [s, edgeVariable_diag] using hh
  rw [← hs, ← Finset.sum_filter]
  apply Finset.sum_bij (fun v hv =>
    (⟨s(u,v), fun h => (Finset.mem_erase.mp hv).1 ((Sym2.mk_isDiag_iff.mp h).symm)⟩ : Edge n))
  · intro v hv
    simp
  · intro v hv w hw he
    have hh : s(u,v) = s(u,w) := congrArg Subtype.val he
    have hh' := (Sym2.mk_eq_mk_iff (p := (u,v)) (q := (u,w))).mp hh
    rcases hh' with h | h
    · exact congrArg Prod.snd h
    · have h1 := congrArg Prod.fst h
      exact ((Finset.mem_erase.mp hw).1 h1.symm).elim
  · intro e he
    obtain ⟨v, hv⟩ := Sym2.mem_iff_exists.mp (Finset.mem_filter.mp he).2
    have hne : v ≠ u := by
      intro h
      apply e.property
      simp [hv, h]
    exact ⟨v, Finset.mem_erase.mpr ⟨hne, mem_univ v⟩, Subtype.ext hv.symm⟩
  · intro v hv
    exact edgeVariable_of_edge ⟨s(u,v), fun h =>
      (Finset.mem_erase.mp hv).1 ((Sym2.mk_isDiag_iff.mp h).symm)⟩

private lemma sum_qmk_edgeVariable {n : ℕ} (u : Fin n) :
    ∑ v : Fin n, qmk n (edgeVariable s(u,v)) = 0 := by
  rw [← map_sum, sum_edgeVariable]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  unfold momentumIdeal
  exact Ideal.subset_span ⟨u, rfl⟩

private lemma degree_one_edge {n : ℕ} (a : Exp n) (v : Active a)
    (hv : degreeAt a v = 1) :
    ∃ e : a.support, a e.val = 1 ∧ v ∈ activePair a e ∧
      ∀ z : a.support, z ≠ e → v ∉ activePair a z := by
  classical
  let b := a.filter (fun e => v.val ∈ e.val)
  have hb : b.sum (fun _ k => k) = 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simpa [b, Finsupp.filter_apply, degreeAt] using hv
  obtain ⟨e, he⟩ := (Finsupp.sum_eq_one_iff b).mp hb
  have he' := DFunLike.congr_fun he e
  simp only [b, Finsupp.filter_apply, Finsupp.single_eq_same] at he'
  split at he'
  next hmem =>
    let z : ↑a.support := ⟨e, Finsupp.mem_support_iff.mpr (by omega)⟩
    refine ⟨z, he', (activePair_mem a z v).mpr hmem, ?_⟩
    intro q hq hqv
    have hne : e ≠ q.val := fun hh => hq (Subtype.ext hh.symm)
    have hbot := DFunLike.congr_fun he q.val
    have hmem' := (activePair_mem a q v).mp hqv
    simp [b, Finsupp.filter_apply, hmem', Finsupp.single_apply, hne,
      Finsupp.mem_support_iff.mp q.property] at hbot
  next _ => omega

-- Summing first over the index of a degree-one vertex produces a star relation.
private lemma leaf_hom_zero {n : ℕ} (a : Exp n) (v : Fin n) (hv : degreeAt a v = 1) :
    qmk n (homPolynomial n a) = 0 := by
  classical
  let x : Active a := ⟨v, by simp [active, hv]⟩
  obtain ⟨e, he, hex, huniq⟩ := degree_one_edge a x hv
  obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hex
  have hyx : y ≠ x := by
    intro h
    exact (activePair_nonDiag a e) (by simp [hy, h])
  let E := Equiv.funSplitAt x (Fin n)
  rw [homPolynomial, map_sum]
  calc
    (∑ f : Active a → Fin n, qmk n (mappedMonomial a f)) =
        ∑ p : Fin n × ({z : Active a // z ≠ x} → Fin n),
          qmk n (mappedMonomial a (E.symm p)) :=
      Fintype.sum_equiv E _ _ (by simp)
    _ = 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine sum_eq_zero fun g _ => ?_
      let f0 := E.symm (g ⟨y, hyx⟩, g)
      let factor := ∏ z ∈ (univ : Finset (↑a.support)).erase e,
        qmk n (edgeVariable ((activePair a z).map f0)) ^ a z.val
      have hterm (j : Fin n) :
          qmk n (mappedMonomial a (E.symm (j,g))) =
            qmk n (edgeVariable s(g ⟨y, hyx⟩,j)) * factor := by
        unfold mappedMonomial
        rw [map_prod, ← Finset.mul_prod_erase _ _ (mem_univ e), map_pow, he, pow_one]
        congr 1
        · rw [hy, Sym2.map_mk]
          simp [E, Equiv.funSplitAt_symm_apply, hyx, Sym2.eq_swap]
        · refine Finset.prod_congr rfl fun z hz => ?_
          rw [map_pow]
          congr 2
          congr 1
          apply Sym2.map_congr
          intro u hu
          have hux : u ≠ x := fun h => huniq z (Finset.mem_erase.mp hz).1 (h ▸ hu)
          simp [f0, E, Equiv.funSplitAt_symm_apply, hux]
      simp_rw [hterm]
      rw [← Finset.sum_mul, sum_qmk_edgeVariable, zero_mul]


private def expOf {n d : ℕ} (a : Leafless n d) : Exp n :=
  Finsupp.equivFunOnFinite.symm (fun e => (a.val e).val)

private lemma expOf_apply {n d : ℕ} (a : Leafless n d) (e : Edge n) :
    expOf a e = (a.val e).val := rfl

private lemma expOf_total {n d : ℕ} (a : Leafless n d) :
    (∑ e : Edge n, expOf a e) = d := a.property.1

private lemma expOf_noleaf {n d : ℕ} (a : Leafless n d) (v : Fin n) :
    degreeAt (expOf a) v ≠ 1 := a.property.2 v

private def toLeafless {n d : ℕ} (a : Exp n) (ha : (∑ e : Edge n, a e) = d)
    (h : ∀ v, degreeAt a v ≠ 1) : Leafless n d :=
  ⟨fun e => ⟨a e, by
    have hc : a e ≤ ∑ i : Edge n, a i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ e)
    omega⟩, ha, h⟩

private lemma expOf_toLeafless {n d : ℕ} (a : Exp n) (ha : (∑ e : Edge n, a e) = d)
    (h : ∀ v, degreeAt a v ≠ 1) : expOf (toLeafless a ha h) = a := by
  ext e
  rfl

private def homClass {n d : ℕ} (a : Leafless n d) : PolynomialRing n ⧸ momentumIdeal n :=
  qmk n (homPolynomial n (expOf a))

private def homSpan (n d : ℕ) : Submodule ℚ (PolynomialRing n ⧸ momentumIdeal n) :=
  Submodule.span ℚ (Set.range (homClass (n := n) (d := d)))

private lemma homClass_mem_restricted {n d : ℕ} (a : Leafless n d) :
    homClass a ∈ restrictedPolynomials n d :=
  Submodule.mem_map.mpr ⟨_, homPolynomial_mem (expOf_total a), rfl⟩

private lemma qmk_hom_mem_span {n d : ℕ} (a : Exp n) (ha : (∑ e : Edge n, a e) = d) :
    qmk n (homPolynomial n a) ∈ homSpan n d := by
  classical
  by_cases h : ∀ v, degreeAt a v ≠ 1
  · rw [← expOf_toLeafless a ha h]
    exact Submodule.subset_span ⟨toLeafless a ha h, rfl⟩
  · push Not at h
    obtain ⟨v, hv⟩ := h
    rw [leaf_hom_zero a v hv]
    exact Submodule.zero_mem _

-- Injective maps give copies of the original monomial after averaging. Other nonzero terms
-- use fewer active vertices, so induction replaces them by leafless graph polynomials.
private lemma symmetrized_monomials_in_span {n d : ℕ} (a : Exp n)
    (ha : (∑ e : Edge n, a e) = d) :
    qmk n (symmetrize (monomial a (1 : ℚ))) ∈ homSpan n d := by
  classical
  generalize hN : (active a).card = k
  induction k using Nat.strong_induction_on generalizing a with
  | h k ih =>
    let z := qmk n (symmetrize (monomial a (1 : ℚ)))
    let S := homSpan n d
    let t : Finset (Active a → Fin n) := univ.filter Function.Injective
    let u : Finset (Active a → Fin n) := univ \ t
    let g (f : Active a → Fin n) := qmk n (symmetrize (mappedMonomial a f))
    have ht : 0 < t.card := by
      apply Finset.card_pos.mpr
      refine ⟨Subtype.val, ?_⟩
      simp [t, Subtype.val_injective]
    have hgood : (∑ f ∈ t, g f) = (t.card : ℚ) • z := by
      calc
        _ = ∑ _f ∈ t, z := by
          refine sum_congr rfl fun f hf => ?_
          obtain ⟨σ, hσ⟩ := mappedMonomial_injective ((mem_filter.mp hf).2)
          simp [g, z, hσ, symmetrize_rename]
        _ = _ := by simp [Nat.cast_smul_eq_nsmul]
    have hbad : (∑ f ∈ u, g f) ∈ S := by
      refine S.sum_mem fun f hf => ?_
      have hi : ¬ Function.Injective f := by
        simpa [u, t] using (mem_sdiff.mp hf).2
      by_cases hn : imagesNonDiag a f
      · obtain hh | hfalse := image_card_lt_or_inj hn
        · simpa [g, mappedMonomial_eq_monomial hn] using
            ih _ (hh.trans_le hN.le) (imageExp hn) ((imageExp_total hn).trans ha) rfl
        · exact (hi hfalse).elim
      · simp [g, mappedMonomial_eq_zero hn]
    have hall : (∑ f, g f) ∈ S := by
      simp only [g, ← map_sum]
      change qmk n (symmetrize (homPolynomial n a)) ∈ S
      rw [symmetrize_of_invariant (homPolynomial_invariant a)]
      exact S.smul_mem _ (qmk_hom_mem_span a ha)
    have hsplit : (∑ f ∈ u, g f) + ∑ f ∈ t, g f = ∑ f, g f :=
      Finset.sum_sdiff (Finset.subset_univ t)
    have hscaled : (t.card : ℚ) • z ∈ S := by
      rw [← hgood, ← add_sub_cancel_left (∑ f ∈ u, g f) (∑ f ∈ t, g f), hsplit]
      exact S.sub_mem hall hbad
    have hnonzero : (t.card : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
    have h := S.smul_mem ((t.card : ℚ)⁻¹) hscaled
    simpa [smul_smul, hnonzero] using h

private lemma homSpan_eq_restricted (n d : ℕ) :
    homSpan n d = restrictedPolynomials n d := by
  classical
  apply le_antisymm
  · exact Submodule.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact homClass_mem_restricted a)
  · rintro _ ⟨p, hp, rfl⟩
    change qmk n p ∈ homSpan n d
    have hhom : p.IsHomogeneous d := hp.1
    have hinv (σ : Equiv.Perm (Fin n)) : rename (relabel σ) p = p := by
      have hh := (Submodule.mem_iInf _).mp hp.2 σ
      exact sub_eq_zero.mp (show rename (relabel σ) p - p = 0 from hh)
    have hscale : qmk n (symmetrize p) ∈ homSpan n d := by
      rw [p.as_sum]
      simp only [map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      have hdega := hhom (Finsupp.mem_support_iff.mp ha)
      have hdega' : (∑ e : Edge n, a e) = d := by
        rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
        change (Finsupp.weight (1 : Edge n → ℕ)) a = d
        exact hdega
      have hm := symmetrized_monomials_in_span a hdega'
      have hmon : monomial a (coeff a p) = coeff a p • monomial a (1 : ℚ) := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [hmon, map_smul, map_smul]
      exact (homSpan n d).smul_mem _ hm
    rw [symmetrize_of_invariant hinv] at hscale
    have hc : (Fintype.card (Equiv.Perm (Fin n)) : ℚ) ≠ 0 := by positivity
    have hh := (homSpan n d).smul_mem
      ((Fintype.card (Equiv.Perm (Fin n)) : ℚ)⁻¹) hscale
    simpa [smul_smul, hc] using hh


private def weightedEdge {n m : ℕ} (F : Fin n → Fin m) (w : Fin n → ℚ) :
    Sym2 (Fin n) → PolynomialRing m :=
  Sym2.lift ⟨fun u v => C (w u * w v) * edgeVariable s(F u,F v),
    fun u v => by
      change C (w u * w v) * edgeVariable s(F u,F v) = _
      rw [mul_comm (w u) (w v), Sym2.eq_swap]⟩

private def weightedEval {n m : ℕ} (F : Fin n → Fin m) (w : Fin n → ℚ) :
    PolynomialRing n →ₐ[ℚ] PolynomialRing m :=
  aeval (fun e : Edge n => weightedEdge F w e.val)

private lemma weightedEval_edgeVariable {n m : ℕ} (F : Fin n → Fin m) (w : Fin n → ℚ)
    (e : Sym2 (Fin n)) : weightedEval F w (edgeVariable e) = weightedEdge F w e := by
  classical
  by_cases he : e.IsDiag
  · have he' := e.diag_diagElem he
    rw [← he']
    simp [weightedEdge, edgeVariable_diag, Sym2.diag]
  · let e' : Edge n := ⟨e, he⟩
    change weightedEval F w (edgeVariable e'.val) = weightedEdge F w e'.val
    rw [edgeVariable_of_edge]
    exact aeval_X _ _

private lemma sum_by_value {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq β] [CommSemiring R]
    (F : α → β) (w : α → R) (p : β → R) :
    (∑ j, w j * p (F j)) =
      ∑ b, (∑ j, if F j = b then w j else 0) * p b := by
  classical
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun j _ => by simp

private def weightedQuotientEval {n m : ℕ} (F : Fin n → Fin m) (w : Fin n → ℚ)
    (hw : ∀ v, (∑ j : Fin n, if F j = v then w j else 0) = 0) :
    PolynomialRing n ⧸ momentumIdeal n →ₐ[ℚ] PolynomialRing m := by
  classical
  refine Ideal.Quotient.liftₐ _ (weightedEval F w) ?_
  intro x hx
  have hi : momentumIdeal n ≤ RingHom.ker (weightedEval F w).toRingHom := by
    unfold momentumIdeal
    apply Ideal.span_le.mpr
    rintro _ ⟨v, rfl⟩
    change weightedEval F w (∑ e : Edge n, if v ∈ e.val then X e else 0) = 0
    rw [← sum_edgeVariable, map_sum]
    simp only [weightedEval_edgeVariable, weightedEdge, Sym2.lift_mk, map_mul, mul_assoc]
    rw [← Finset.mul_sum,
      sum_by_value F (fun j => C (w j)) (fun b => edgeVariable s(F v,b))]
    have hm (b : Fin m) :
        (∑ j : Fin n, if F j = b then C (w j) else 0) = (0 : PolynomialRing m) := by
      calc
        _ = C (∑ j : Fin n, if F j = b then w j else 0) := by
          rw [map_sum]
          refine sum_congr rfl fun j _ => ?_
          split <;> simp_all
        _ = 0 := by rw [hw, map_zero]
    simp [hm]
  exact hi hx

private lemma weightedQuotientEval_mk {n m : ℕ} (F : Fin n → Fin m) (w : Fin n → ℚ)
    (hw : ∀ v, (∑ j : Fin n, if F j = v then w j else 0) = 0) (p : PolynomialRing n) :
    weightedQuotientEval F w hw (qmk n p) = weightedEval F w p := rfl

private lemma weightedEdge_map {n m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (F : Fin n → Fin m) (w : Fin n → ℚ) (f : α → Fin n) (e : Sym2 α)
    (he : ¬ e.IsDiag) :
    weightedEdge F w (e.map f) =
      C (∏ u : α, if u ∈ e then w (f u) else 1) * edgeVariable (e.map (F ∘ f)) := by
  classical
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := he
    simp only [Sym2.map_mk, weightedEdge, Sym2.lift_mk, Function.comp_apply]
    congr 2
    rw [← Finset.prod_filter]
    have hf : (univ.filter (fun x : α => x ∈ s(u,v))) = {u,v} := by
      ext x
      simp [Sym2.mem_iff]
    rw [hf, Finset.prod_pair huv]

private lemma degreeAt_active_sum {n : ℕ} (a : Exp n) (u : Active a) :
    (∑ e : a.support, if u ∈ activePair a e then a e.val else 0) = degreeAt a u := by
  classical
  simp only [activePair_mem]
  calc
    _ = ∑ e ∈ a.support, if u.val ∈ e.val then a e else 0 := Finset.sum_attach _ _
    _ = _ := sum_subset (subset_univ _) fun e _ he => by
      simp [Finsupp.notMem_support_iff.mp he]

private lemma weightedEval_mappedMonomial {n m r : ℕ} (F : Fin n → Fin m) (w : Fin n → ℚ)
    (a : Exp r) (f : Active a → Fin n) :
    weightedEval F w (mappedMonomial a f) =
      C (∏ u : Active a, w (f u) ^ degreeAt a u) * mappedMonomial a (F ∘ f) := by
  classical
  simp only [mappedMonomial, map_prod, map_pow, weightedEval_edgeVariable]
  have he (e : a.support) := weightedEdge_map F w f (activePair a e) (activePair_nonDiag a e)
  simp_rw [he, mul_pow]
  rw [Finset.prod_mul_distrib]
  congr 1
  simp only [← map_pow, ← map_prod]
  congr 1
  simp_rw [← Finset.prod_pow]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun u _ => ?_
  simp_rw [ite_pow]
  rw [← degreeAt_active_sum a u, ← Finset.prod_pow_eq_pow_sum]
  simp [apply_ite]

private lemma sum_over_maps {α β γ R : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq γ]
    [CommSemiring R] (F : β → γ) (w : α → β → R) (p : (α → γ) → R) :
    (∑ f : α → β, (∏ u : α, w u (f u)) * p (F ∘ f)) =
      ∑ g : α → γ, (∏ u : α, ∑ j : β, if F j = g u then w u j else 0) * p g := by
  classical
  simp_rw [Fintype.prod_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun f _ => ?_
  have hp (g : α → γ) :
      (∏ u : α, if F (f u) = g u then w u (f u) else 0) =
        if F ∘ f = g then ∏ u : α, w u (f u) else 0 := by
    split
    · rename_i h
      subst g
      simp
    · rename_i h
      obtain ⟨u, hu⟩ : ∃ u, F (f u) ≠ g u := by
        by_contra! h0
        exact h (funext h0)
      exact Finset.prod_eq_zero (mem_univ u) (if_neg hu)
  simp only [hp, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]

private lemma weightedEval_homPolynomial {n m r : ℕ} (F : Fin n → Fin m) (w : Fin n → ℚ)
    (a : Exp r) (moment : ℕ → ℚ)
    (hw : ∀ v k, 0 < k → (∑ j : Fin n, if F j = v then w j ^ k else 0) = moment k) :
    weightedEval F w (homPolynomial n a) =
      (∏ u : Active a, moment (degreeAt a u)) • homPolynomial m a := by
  classical
  rw [homPolynomial, map_sum]
  simp_rw [weightedEval_mappedMonomial F w a, map_prod]
  rw [sum_over_maps F (fun (u : Active a) j => C (w j ^ degreeAt a u)) (mappedMonomial a)]
  have hm (v : Fin m) (u : Active a) :
      (∑ j : Fin n, if F j = v then C (w j ^ degreeAt a u) else 0) =
        (C (moment (degreeAt a u)) : PolynomialRing m) := by
    have hpos : 0 < degreeAt a u := (mem_filter.mp u.property).2
    rw [← hw v _ hpos, map_sum]
    refine sum_congr rfl fun x _ => ?_
    split <;> simp_all
  simp_rw [hm]
  rw [← map_prod, ← Finset.mul_sum]
  simp [homPolynomial, Algebra.smul_def]

-- Each test vertex has three copies with weights whose sum vanishes. Their higher power
-- sums do not vanish, so evaluating through this substitution detects leafless polynomials.
private def cloneMoment (k : ℕ) : ℚ := 2 + (-2 : ℚ) ^ k

private lemma cloneMoment_nonzero {k : ℕ} (hk : 2 ≤ k) : cloneMoment k ≠ 0 := by
  intro h
  have hh : (-2 : ℚ) ^ k = -2 := by unfold cloneMoment at h; linarith
  have ha := congrArg abs hh
  have hbig : (4 : ℚ) ≤ 2 ^ k := by
    calc
      (4 : ℚ) = 2 ^ (2 : ℕ) := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hk
  rw [abs_pow] at ha
  norm_num at ha
  linarith

private lemma clone_parameters {n m : ℕ} (hm : 0 < m) (hn : 3 * m ≤ n) :
    ∃ (F : Fin n → Fin m) (w : Fin n → ℚ),
      ∀ (v : Fin m) k, 0 < k →
        (∑ j : Fin n, if F j = v then w j ^ k else 0) = cloneMoment k := by
  classical
  let E : Fin n ≃ (Fin m × Fin 3) ⊕ Fin (n - 3 * m) :=
    Fintype.equivOfCardEq (by simp; omega)
  let f : (Fin m × Fin 3) ⊕ Fin (n - 3 * m) → Fin m :=
    Sum.elim Prod.fst (fun _ => ⟨0, hm⟩)
  let w : (Fin m × Fin 3) ⊕ Fin (n - 3 * m) → ℚ :=
    Sum.elim (fun p => if p.2 = 2 then -2 else 1) (fun _ => 0)
  refine ⟨f ∘ E, w ∘ E, fun v k hk => ?_⟩
  change (∑ j : Fin n, if f (E j) = v then w (E j) ^ k else 0) = _
  rw [Fintype.sum_equiv E _ (fun j => if f j = v then w j ^ k else 0) (fun _ => rfl)]
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, f, w, cloneMoment, zero_pow hk.ne',
    Fin.sum_univ_three, Finset.sum_ite_irrel]
  ring


private def edgePerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Edge n) where
  toFun := relabel σ
  invFun := relabel σ.symm
  left_inv e := by
    apply Subtype.ext
    change (e.val.map σ).map σ.symm = e.val
    rw [Sym2.map_map]
    have h : (σ.symm : Fin n → Fin n) ∘ σ = id := funext σ.symm_apply_apply
    rw [h, Sym2.map_id]
    rfl
  right_inv e := by
    apply Subtype.ext
    change (e.val.map σ.symm).map σ = e.val
    rw [Sym2.map_map]
    have h : (σ : Fin n → Fin n) ∘ σ.symm = id := funext σ.apply_symm_apply
    rw [h, Sym2.map_id]
    rfl

private lemma homPolynomial_of_relabel {n m : ℕ} {a b : Exp n}
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ e : Edge n, b (relabel σ e) = a e) :
    homPolynomial m b = homPolynomial m a := by
  classical
  let E : (↑a.support) ≃ (↑b.support) := (edgePerm σ).subtypeEquiv fun e => by
    change e ∈ a.support ↔ relabel σ e ∈ b.support
    simp [Finsupp.mem_support_iff, hσ]
  have ha (v : Fin n) : v ∈ active a ↔ σ v ∈ active b := by
    rw [mem_active, mem_active]
    constructor
    · rintro ⟨e, he, hv⟩
      refine ⟨relabel σ e, ?_, ?_⟩
      · simpa [Finsupp.mem_support_iff, hσ] using he
      · exact Sym2.mem_map.mpr ⟨v, hv, rfl⟩
    · rintro ⟨e, he, hv⟩
      let u := (edgePerm σ).symm e
      have hu : relabel σ u = e := (edgePerm σ).apply_symm_apply e
      rw [← hu] at he hv
      refine ⟨u, ?_, ?_⟩
      · simpa [Finsupp.mem_support_iff, hσ] using he
      · obtain ⟨z, hz, heq⟩ := Sym2.mem_map.mp hv
        rwa [σ.injective heq] at hz
  let V : Active a ≃ Active b := σ.subtypeEquiv ha
  have hp (e : a.support) : (activePair a e).map V = activePair b (E e) := by
    apply Sym2.map.injective Subtype.val_injective
    rw [Sym2.map_map, activePair_map_val]
    change (activePair a e).map (σ ∘ Subtype.val) = e.val.val.map σ
    rw [← Sym2.map_map, activePair_map_val]
  unfold homPolynomial
  apply Fintype.sum_equiv (Equiv.arrowCongr V.symm (Equiv.refl (Fin m)))
  intro f
  unfold mappedMonomial
  symm
  apply Fintype.prod_equiv E
  intro e
  have he : a e.val = b (E e).val := (hσ e.val).symm
  rw [he, ← hp, Sym2.map_map]
  rfl

private lemma homClass_of_iso {n d : ℕ} {a b : Leafless n d} (h : (graphIso n d).r a b) :
    homClass a = homClass b := by
  obtain ⟨σ, hσ⟩ := h
  have hh (e : Edge n) : expOf b (relabel σ e) = expOf a e :=
    congrArg Fin.val (hσ e)
  unfold homClass
  rw [homPolynomial_of_relabel σ hh]

private lemma coeff_mappedMonomial_nonneg {r m : ℕ} {a : Exp r}
    (f : Active a → Fin m) (b : Exp m) : 0 ≤ coeff b (mappedMonomial a f) := by
  classical
  by_cases h : imagesNonDiag a f
  · rw [mappedMonomial_eq_monomial h, coeff_monomial]
    split <;> norm_num
  · simp [mappedMonomial_eq_zero h]

private lemma coeff_hom_pos_iff {r m : ℕ} (a : Exp r) (b : Exp m) :
    0 < coeff b (homPolynomial m a) ↔
      ∃ f : Active a → Fin m, ∃ h : imagesNonDiag a f, imageExp h = b := by
  classical
  simp only [homPolynomial, coeff_sum]
  rw [Finset.sum_pos_iff_of_nonneg (fun f _ => coeff_mappedMonomial_nonneg f b)]
  simp only [mem_univ, true_and]
  apply exists_congr
  intro f
  by_cases h : imagesNonDiag a f
  · by_cases he : imageExp h = b <;> simp [mappedMonomial_eq_monomial h, coeff_monomial, h, he]
  · simp [mappedMonomial_eq_zero h, h]

private lemma iso_of_common_injective_image {n d m : ℕ} (hm : m ≤ n)
    (a b : Leafless n d)
    {f : Active (expOf a) → Fin m} {g : Active (expOf b) → Fin m}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (h : imageExp (imagesNonDiag_of_injective hf) = imageExp (imagesNonDiag_of_injective hg)) :
    (graphIso n d).r a b := by
  let emb : Fin m → Fin n := Fin.castLE hm
  have hemb : Function.Injective emb := Fin.castLE_injective hm
  obtain ⟨σ, hσ⟩ := mappedMonomial_injective (hemb.comp hf)
  obtain ⟨τ, hτ⟩ := mappedMonomial_injective (hemb.comp hg)
  have hh :
      mappedMonomial (expOf a) f = mappedMonomial (expOf b) g := by
    simpa only [mappedMonomial_eq_monomial (imagesNonDiag_of_injective hf),
      mappedMonomial_eq_monomial (imagesNonDiag_of_injective hg), h]
  have hp := congrArg (weightedEval emb (fun _ => 1)) hh
  simp only [weightedEval_mappedMonomial, one_pow, prod_const_one, map_one, one_mul, hσ, hτ] at hp
  have ht := congrArg (rename (relabel τ.symm)) hp
  rw [rename_rename, rename_rename, ← relabel_comp, ← relabel_comp] at ht
  have hright : relabel (τ.trans τ.symm) = id := by
    funext e
    apply Subtype.ext
    change e.val.map (τ.symm ∘ τ) = e.val
    have he : (τ.symm : Fin n → Fin n) ∘ τ = id := funext τ.symm_apply_apply
    rw [he, Sym2.map_id]
    rfl
  rw [hright, rename_id_apply, rename_monomial] at ht
  have hx : Finsupp.mapDomain (relabel (σ.trans τ.symm)) (expOf a) = expOf b := by
    simpa using (monomial_eq_monomial_iff _ _ _ _).mp ht
  exact expOf_iso ⟨σ.trans τ.symm, hx⟩


private abbrev GraphClass (n d : ℕ) := Quotient (graphIso n d)

private def classRep {n d : ℕ} (i : GraphClass n d) : Leafless n d :=
  Quotient.out i

private def classPolynomial {n d : ℕ} (i : GraphClass n d) :
    PolynomialRing n ⧸ momentumIdeal n := homClass (classRep i)

private lemma classPolynomial_span (n d : ℕ) :
    Submodule.span ℚ (Set.range (classPolynomial (n := n) (d := d))) =
      restrictedPolynomials n d := by
  rw [← homSpan_eq_restricted]
  congr 1
  apply Set.Subset.antisymm
  · rintro p ⟨i, rfl⟩
    exact ⟨classRep i, rfl⟩
  · rintro p ⟨a, rfl⟩
    let i : GraphClass n d := Quotient.mk _ a
    have hi : (graphIso n d).r (classRep i) a :=
      Quotient.exact (Quotient.out_eq i)
    exact ⟨i, homClass_of_iso hi⟩

private lemma classPolynomial_independent {n d m : ℕ} (hm : 0 < m)
    (hm' : 2 * d ≤ m) (hn : 3 * m ≤ n) :
    LinearIndependent ℚ (classPolynomial (n := n) (d := d)) := by
  classical
  let I := GraphClass n d
  letI : Finite (Leafless n d) := by unfold Leafless; infer_instance
  letI : Finite I := Finite.of_surjective (Quotient.mk (graphIso n d)) Quotient.mk_surjective
  letI : Fintype I := Fintype.ofFinite _
  obtain ⟨F, w, hw⟩ := clone_parameters hm hn
  have hw1 (v : Fin m) : (∑ j : Fin n, if F j = v then w j else 0) = 0 := by
    simpa [cloneMoment] using hw v 1 (by decide)
  let E := weightedQuotientEval F w hw1
  let a (i : I) := expOf (classRep i)
  let c (i : I) : ℚ := ∏ u : Active (a i), cloneMoment (degreeAt (a i) u)
  have hc (i : I) : c i ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro u _
    apply cloneMoment_nonzero
    have hpos : 0 < degreeAt (a i) u := (mem_filter.mp u.property).2
    have hne := expOf_noleaf (classRep i) u.val
    change degreeAt (a i) u ≠ 1 at hne
    omega
  have hE (i : I) : E (classPolynomial i) = c i • homPolynomial m (a i) := by
    exact (weightedQuotientEval_mk F w hw1 _).trans (weightedEval_homPolynomial F w _ _ hw)
  apply Fintype.linearIndependent_iff.mpr
  intro μ hμ x
  by_contra hx
  let s : Finset I := univ.filter (fun i => μ i ≠ 0)
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image s (fun i => (active (a i)).card)
    ⟨x, by simp [s, hx]⟩
  have hcard : Fintype.card (Active (a i)) ≤ Fintype.card (Fin m) := by
    simp only [Fintype.card_coe, Fintype.card_fin]
    refine (card_active_le (a i)).trans ?_
    rw [expOf_total]
    exact hm'
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  let hfi := imagesNonDiag_of_injective f.injective
  let b := imageExp hfi
  have hb : (active b).card = (active (a i)).card := by
    rw [active_image hfi, Finset.card_image_of_injective _ f.injective, card_univ, Fintype.card_coe]
  have hci : coeff b (homPolynomial m (a i)) ≠ 0 :=
    ne_of_gt ((coeff_hom_pos_iff _ _).mpr ⟨f, hfi, rfl⟩)
  -- At maximal support size the chosen coefficient can only come from an isomorphic graph.
  have hzero (j : I) (hj : j ≠ i) : μ j * (c j * coeff b (homPolynomial m (a j))) = 0 := by
    by_cases hμj : μ j = 0
    · simp [hμj]
    have hmax' := hmax j (by simp [s, hμj])
    suffices h0 : coeff b (homPolynomial m (a j)) = 0 by simp [h0]
    by_contra hne
    have hp : 0 < coeff b (homPolynomial m (a j)) := by
      apply lt_of_le_of_ne _ (fun h => hne h.symm)
      simp only [homPolynomial, coeff_sum]
      exact Finset.sum_nonneg fun g _ => coeff_mappedMonomial_nonneg g b
    obtain ⟨g, hgi, hgb⟩ := (coeff_hom_pos_iff _ _).mp hp
    obtain hlt | hg := image_card_lt_or_inj hgi
    · rw [hgb, hb] at hlt
      exact (not_lt_of_ge hmax' hlt).elim
    · have heq : imageExp hfi = imageExp (imagesNonDiag_of_injective hg) := hgb.symm
      have hrel := iso_of_common_injective_image (show m ≤ n by omega)
        (classRep i) (classRep j) f.injective hg heq
      exact hj (by simpa [classRep, Quotient.out_eq] using (Quotient.sound hrel).symm)
  have hEq : ∑ j : I, μ j * (c j * coeff b (homPolynomial m (a j))) = 0 := by
    have h := congrArg (fun y => coeff b (E y)) hμ
    simpa only [map_sum, map_smul, hE, coeff_sum, coeff_smul, smul_eq_mul,
      map_zero, coeff_zero] using h
  have hne : μ i ≠ 0 := (mem_filter.mp hi).2
  rw [Finset.sum_eq_single_of_mem i (mem_univ i) (fun j _ hj => hzero j hj)] at hEq
  exact (mul_ne_zero hne (mul_ne_zero (hc i) hci)) hEq

private lemma stable_dimension {n d m : ℕ} (hm : 0 < m) (hm' : 2 * d ≤ m)
    (hn : 3 * m ≤ n) :
    Module.finrank ℚ (restrictedPolynomials n d) = Nat.card (GraphClass n d) := by
  classical
  let I := GraphClass n d
  letI : Finite (Leafless n d) := by unfold Leafless; infer_instance
  letI : Finite I := Finite.of_surjective (Quotient.mk (graphIso n d)) Quotient.mk_surjective
  letI : Fintype I := Fintype.ofFinite _
  let W := restrictedPolynomials n d
  let v (i : I) : W := ⟨classPolynomial i, homClass_mem_restricted (classRep i)⟩
  have hli : LinearIndependent ℚ v :=
    LinearIndependent.of_comp W.subtype (classPolynomial_independent hm hm' hn)
  have hspan : ⊤ ≤ Submodule.span ℚ (Set.range v) := by
    have hmap : (Submodule.span ℚ (Set.range v)).map W.subtype = Submodule.map W.subtype ⊤ := by
      rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
      exact classPolynomial_span n d
    exact le_of_eq ((Submodule.map_injective_of_injective W.subtype_injective) hmap).symm
  let B : Module.Basis I ℚ W := Module.Basis.mk hli hspan
  exact (Module.finrank_eq_card_basis B).trans Nat.card_eq_fintype_card.symm

end
end OMA.S_oeis_a307316

theorem OMA.solution : type_of% @OMA.S_oeis_a307316.main := by
  intro d
  refine ⟨3 * (2 * d + 1), by omega, ?_⟩
  intro n hn
  exact OMA.S_oeis_a307316.stable_dimension (m := 2 * d + 1) (by omega) (by omega) hn
