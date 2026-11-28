import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3

/-!
# Points on line components of a bounded-degree algebraic curve

We prove `Erdos101.erdos_101.R1.H2.R3.H1`: for any `S : Finset ℝ²` with `NonCollinearFor 5 S`
and any nonzero polynomial `F : MvPolynomial (Fin 2) ℝ` of total degree at most `d`, at most
`4 * d` points of `S` lie on lines contained in `{F = 0}`. Indeed, `{F = 0}` contains at most
`d` lines via `finSuccEquiv`, and each line meets `S` in at most `4` points.
-/

section Proof42012

open EuclideanGeometry MvPolynomial
open scoped Classical Finset Polynomial

private lemma degree_subst_le' {σ : Type*} (F : MvPolynomial σ ℝ) (u : σ → Polynomial ℝ)
    (hu : ∀ i, (u i).natDegree ≤ 1) :
    ((eval₂Hom Polynomial.C u) F).natDegree ≤ F.totalDegree := by
  let φ := eval₂Hom Polynomial.C u
  have he : φ F = ∑ v ∈ F.support, φ (monomial v (coeff v F)) := by
    simpa only [map_sum] using congrArg φ F.as_sum
  change (φ F).natDegree ≤ _
  rw [he]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro v hv
  change ((eval₂Hom Polynomial.C u) (monomial v (coeff v F))).natDegree ≤ _
  rw [eval₂Hom_monomial]
  calc
    _ ≤ (Polynomial.C (coeff v F)).natDegree +
        (v.prod (fun i e => (u i)^e)).natDegree := Polynomial.natDegree_mul_le
    _ = (v.prod (fun i e => (u i)^e)).natDegree := by simp
    _ ≤ ∑ i ∈ v.support, ((u i)^(v i)).natDegree := Polynomial.natDegree_prod_le ..
    _ ≤ ∑ i ∈ v.support, v i := Finset.sum_le_sum fun i _ =>
      (Polynomial.natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left (v i) (hu i))
    _ ≤ F.totalDegree := le_totalDegree hv

private lemma eval_subst_eq' {σ : Type*} (F : MvPolynomial σ ℝ) (u : σ → Polynomial ℝ) (t : ℝ) :
    (((eval₂Hom Polynomial.C u) F).eval t) = eval (fun i => (u i).eval t) F := by
  exact (polynomial_eval_eval₂ Polynomial.C u F).trans (by
    have he : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℝ := by ext; simp
    rw [he, eval₂_id])

private lemma unique_eval_eq' (Q : MvPolynomial (Fin 1) ℝ) (t : ℝ) :
    ((uniqueAlgEquiv ℝ (Fin 1)) Q).eval t = eval (fun _ => t) Q := by
  simpa only [uniqueAlgEquiv_apply, coe_eval₂Hom, Polynomial.eval_X] using
    eval_subst_eq' Q (fun _ => Polynomial.X) t

private lemma poly_eq_zero_of_forall_eval' {p : Polynomial ℝ} (h : ∀ t : ℝ, p.eval t = 0) :
    p = 0 := by
  by_contra hp
  let S : Finset ℝ := (Finset.range (p.natDegree + 1)).image (fun k : ℕ => (k : ℝ))
  have hS_card : S.card = p.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hsub : S.val ⊆ p.roots := by
    intro t ht
    exact (Polynomial.mem_roots hp).mpr (h t)
  have hle := Polynomial.card_le_degree_of_subset_roots hsub
  omega

private lemma line_charts' {a b : ℝ²} (hne : a ≠ b) :
    (∃ c : ℝ, ∀ p : ℝ², p ∈ line[ℝ, a, b] ↔ p 1 = c) ∨
    (∃ m c : ℝ, ∀ p : ℝ², p ∈ line[ℝ, a, b] ↔ p 0 = m * p 1 + c) := by
  have param (p : ℝ²) : p ∈ line[ℝ, a, b] ↔
      ∃ t : ℝ, ∀ i, p i = a i + t * (b i - a i) := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨t, fun i => ?_⟩
      simp [AffineMap.lineMap_apply_module]
      ring
    · rintro ⟨t, ht⟩
      refine ⟨t, ?_⟩
      ext i
      simp [AffineMap.lineMap_apply_module]
      rw [ht i]
      ring
  by_cases hy : b 1 = a 1
  · have hx : b 0 - a 0 ≠ 0 := by
      intro he
      apply hne
      ext i
      fin_cases i
      · exact (sub_eq_zero.mp he).symm
      · exact hy.symm
    left
    refine ⟨a 1, fun p => (param p).trans ?_⟩
    constructor
    · rintro ⟨t, ht⟩
      simpa [hy] using ht 1
    · intro hp
      refine ⟨(p 0 - a 0) / (b 0 - a 0), ?_⟩
      intro i
      fin_cases i
      · dsimp; field_simp; ring
      · simpa [hy] using hp
  · have hd : b 1 - a 1 ≠ 0 := sub_ne_zero.mpr hy
    let m := (b 0 - a 0) / (b 1 - a 1)
    have hm : m * (b 1 - a 1) = b 0 - a 0 := div_mul_cancel₀ _ hd
    right
    refine ⟨m, a 0 - m * a 1, fun p => (param p).trans ?_⟩
    constructor
    · rintro ⟨t, ht⟩
      rw [ht 0, ht 1]
      linear_combination -t * hm
    · intro hp
      let t := (p 1 - a 1) / (b 1 - a 1)
      have ht : t * (b 1 - a 1) = p 1 - a 1 := div_mul_cancel₀ _ hd
      refine ⟨t, ?_⟩
      intro i
      fin_cases i
      · dsimp
        linear_combination hp + m * ht - t * hm
      · dsimp
        linarith

private lemma line_contained_code' {L : AffineSubspace ℝ ℝ²}
    (hspan : ∃ x y : ℝ², x ≠ y ∧ L = line[ℝ, x, y])
    (F : MvPolynomial (Fin 2) ℝ) (hF : F ≠ 0)
    (hvan : ∀ p : ℝ², p ∈ L → eval (fun i => p i) F = 0) :
    let P := (finSuccEquiv ℝ 1) F
    let g := (uniqueAlgEquiv ℝ (Fin 1)) P.leadingCoeff
    ∃ z ∈ P.roots.toFinset.disjSum g.roots.toFinset, ∀ p : ℝ², p ∈ L ↔ match z with
      | .inl q => p 0 = eval (fun _ => p 1) q
      | .inr c => p 1 = c := by
  let P := (finSuccEquiv ℝ 1) F
  let g := (uniqueAlgEquiv ℝ (Fin 1)) P.leadingCoeff
  change ∃ z ∈ P.roots.toFinset.disjSum g.roots.toFinset, ∀ p : ℝ², p ∈ L ↔ match z with
      | .inl q => p 0 = eval (fun _ => p 1) q
      | .inr c => p 1 = c
  have hP : P ≠ 0 := fun h => hF ((finSuccEquiv ℝ 1).injective
    (h.trans (map_zero (finSuccEquiv ℝ 1)).symm))
  have hg : g ≠ 0 := fun h => (Polynomial.leadingCoeff_ne_zero.mpr hP)
    ((uniqueAlgEquiv ℝ (Fin 1)).injective (h.trans (map_zero (uniqueAlgEquiv ℝ (Fin 1))).symm))
  obtain ⟨a, b, hab, rfl⟩ := hspan
  obtain ⟨c, hlevel⟩ | ⟨m, c, hgraph⟩ := line_charts' hab
  · let e := eval (fun _ : Fin 1 => c)
    have hx (x : ℝ) : (P.map e).eval x = eval (Fin.cases x (fun _ : Fin 1 => c)) F := by
      calc
        _ = e (P.eval (C x)) := by
          simpa only [e, eval_C] using Polynomial.eval_map_apply (p := P) e (C x)
        _ = _ := by
          simpa only [e, P, eval_C] using
            eval_polynomial_eval_finSuccEquiv (x := fun _ : Fin 1 => c) F (C x)
    have hzero : P.map e = 0 := by
      apply poly_eq_zero_of_forall_eval'
      intro x
      rw [hx]
      let p : ℝ² := !₂[x, c]
      have hpL : p ∈ line[ℝ, a, b] := (hlevel p).mpr (by simp [p])
      have heq : (fun i => Fin.cases x (fun _ : Fin 1 => c) i) = fun i => p i := by
        funext i
        fin_cases i
        · simp [p]
        · rfl
      rw [heq]
      exact hvan p hpL
    have hg0 : g.eval c = 0 := by
      rw [show g.eval c = e P.leadingCoeff from unique_eval_eq' _ _]
      have hh := congrArg (fun W : Polynomial ℝ => W.coeff P.natDegree) hzero
      simpa only [Polynomial.coeff_map, Polynomial.coeff_zero, Polynomial.leadingCoeff] using hh
    refine ⟨.inr c, ?_, hlevel⟩
    simpa using (Polynomial.mem_roots hg).mpr hg0
  · let q : MvPolynomial (Fin 1) ℝ := C m * X 0 + C c
    let u : Fin 2 → Polynomial ℝ :=
      Fin.cases (Polynomial.C m * Polynomial.X + Polynomial.C c) (fun _ => Polynomial.X)
    let W := (eval₂Hom Polynomial.C u) F
    have hW : W = 0 := by
      apply poly_eq_zero_of_forall_eval'
      intro y
      rw [show W.eval y = _ from eval_subst_eq' F u y]
      let p : ℝ² := !₂[m * y + c, y]
      have hpL : p ∈ line[ℝ, a, b] := (hgraph p).mpr (by simp [p])
      have he : (fun i => (u i).eval y) = fun i => p i := by
        funext i
        fin_cases i
        · simp [u, p]
        · exact Polynomial.eval_X
      rw [he]
      exact hvan p hpL
    have hroot : P.eval q = 0 := by
      apply MvPolynomial.funext
      intro y
      rw [map_zero, eval_polynomial_eval_finSuccEquiv]
      have he : (fun i => Fin.cases (eval y q) y i) = fun i => (u i).eval (y 0) := by
        funext i
        fin_cases i
        · simp [q, u]
        · exact (Polynomial.eval_X (x := y 0)).symm
      rw [he, ← eval_subst_eq' F u (y 0)]
      change W.eval (y 0) = 0
      rw [hW, Polynomial.eval_zero]
    refine ⟨.inl q, ?_, ?_⟩
    · simpa using (Polynomial.mem_roots hP).mpr hroot
    · intro p
      simpa [q] using hgraph p

private lemma lines_contained_le_deg (d : ℕ) (F : MvPolynomial (Fin 2) ℝ)
    (hF : F ≠ 0) (hd : F.totalDegree ≤ d)
    (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, (∃ x y : ℝ², x ≠ y ∧ L = line[ℝ, x, y]) ∧
      ∀ p : ℝ², p ∈ L → eval (fun i => p i) F = 0) :
    A.card ≤ d := by
  let P := (MvPolynomial.finSuccEquiv ℝ 1) F
  let g := (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)) P.leadingCoeff
  let codes := P.roots.toFinset.disjSum g.roots.toFinset
  have hP : P ≠ 0 := fun h => hF ((MvPolynomial.finSuccEquiv ℝ 1).injective
    (h.trans (map_zero (MvPolynomial.finSuccEquiv ℝ 1)).symm))
  let carrier (z : MvPolynomial (Fin 1) ℝ ⊕ ℝ) : Set ℝ² := {p | match z with
    | .inl q => p 0 = MvPolynomial.eval (fun _ => p 1) q
    | .inr c => p 1 = c}
  have h (L : A) : ∃ z ∈ codes, ∀ p : ℝ², p ∈ L.val ↔ p ∈ carrier z :=
    line_contained_code' (hA L.val L.property).1 F hF (hA L.val L.property).2
  choose z hz hdesc using h
  let enc (L : A) : codes := ⟨z L, hz L⟩
  have hinj : Function.Injective enc := by
    intro L M he
    have hcode : z L = z M := congrArg Subtype.val he
    exact Subtype.ext (SetLike.ext fun p =>
      (hdesc L p).trans (hcode ▸ (hdesc M p).symm))
  have hcount : A.card ≤ codes.card := by simpa using Fintype.card_le_of_injective enc hinj
  have hdeg : g.natDegree ≤ P.leadingCoeff.totalDegree :=
    degree_subst_le' P.leadingCoeff (fun _ => Polynomial.X) (by simp)
  have hlead : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hl := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le F P.natDegree hlead
  change P.leadingCoeff.totalDegree + P.natDegree ≤ F.totalDegree at hl
  calc
    A.card ≤ codes.card := hcount
    _ = P.roots.toFinset.card + g.roots.toFinset.card := Finset.card_disjSum ..
    _ ≤ P.natDegree + g.natDegree := Nat.add_le_add
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' g))
    _ ≤ F.totalDegree := by omega
    _ ≤ d := hd

private lemma line_points_le_four (S : Finset ℝ²) (hNC : NonCollinearFor 5 (S : Set ℝ²))
    (a b : ℝ²) : (S.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra! hgt
  obtain ⟨U, hU, hsize⟩ := Finset.exists_subset_card_eq
    (show 5 ≤ (S.filter (fun p => p ∈ line[ℝ, a, b])).card by omega)
  apply hNC (U : Set ℝ²) (Finset.coe_subset.mpr (hU.trans (Finset.filter_subset ..)))
    U.finite_toSet (by simpa using hsize)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b -ᵥ a, ?_⟩
  intro p hp
  have hl : p ∈ line[ℝ, a, b] := (Finset.mem_filter.mp (hU hp)).2
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hl
  exact ⟨t, ht.symm.trans (AffineMap.lineMap_apply a b t)⟩

end Proof42012

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3.H1 := by
  classical
  intro d F hF hd S hNC
  let P_pred : ℝ² → Prop := fun p => ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
    ∀ q : ℝ², q ∈ line[ℝ, x, y] → MvPolynomial.eval (fun i => q i) F = 0
  let S₁ := S.filter P_pred
  have hex (p : ↥S₁) : ∃ L : AffineSubspace ℝ ℝ²,
      p.val ∈ L ∧ (∃ x y : ℝ², x ≠ y ∧ L = line[ℝ, x, y]) ∧
      ∀ q : ℝ², q ∈ L → MvPolynomial.eval (fun i => q i) F = 0 := by
    obtain ⟨_, x, y, hxy, hpL, hvan⟩ := Finset.mem_filter.mp p.property
    exact ⟨line[ℝ, x, y], hpL, ⟨x, y, hxy, rfl⟩, hvan⟩
  choose L_of hL_mem hL_span hL_van using hex
  let A : Finset (AffineSubspace ℝ ℝ²) := S₁.attach.image L_of
  have hA_card : A.card ≤ d := by
    apply lines_contained_le_deg d F hF hd A
    intro L hL
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hL
    exact ⟨hL_span p, hL_van p⟩
  have hsub : S₁ ⊆ A.biUnion (fun L => S.filter (fun q => q ∈ L)) := by
    intro p hp
    refine Finset.mem_biUnion.mpr ⟨L_of ⟨p, hp⟩, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, hL_mem ⟨p, hp⟩⟩
  have hsec : ∀ L ∈ A, (S.filter (fun q => q ∈ L)).card ≤ 4 := by
    intro L hL
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨x, y, _, hEq⟩ := hL_span p
    rw [hEq]
    exact line_points_le_four S hNC x y
  calc
    S₁.card ≤ (A.biUnion (fun L => S.filter (fun q => q ∈ L))).card := Finset.card_le_card hsub
    _ ≤ A.card * 4 := Finset.card_biUnion_le_card_mul A _ 4 hsec
    _ ≤ d * 4 := Nat.mul_le_mul_right 4 hA_card
    _ = 4 * d := Nat.mul_comm d 4
