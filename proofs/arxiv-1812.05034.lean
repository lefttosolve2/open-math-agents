import OMAStatements.S_arxiv_1812_05034

/-!
In the connected rank-two example the frozen variable occurs quadratically
in the first exchange relation. The frozen row remains even under every
mutation, so sign reversal of the frozen variable fixes every mutable
cluster variable. It fails the frozen-variable condition of Section 2.5.
-/

open scoped BigOperators

noncomputable section

namespace ClusterCoefficientSign

open OMA.S_arxiv_1812_05034

private abbrev P := MvPolynomial (Index 2 1) ℚ
private abbrev K := Ambient 2 1

private def signSubstitution : P →+* P :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (Sum.elim (fun i => MvPolynomial.X (.inl i)) (fun j => -MvPolynomial.X (.inr j)))

private theorem sign_involution : signSubstitution.comp signSubstitution = RingHom.id P := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [signSubstitution]
  · intro i
    cases i <;> simp [signSubstitution]

private theorem sign_injective : Function.Injective signSubstitution := by
  intro x y h
  have he (z : P) : signSubstitution (signSubstitution z) = z :=
    DFunLike.congr_fun sign_involution z
  rw [← he x, ← he y, h]

private def flip : K →+* K := IsFractionRing.lift
  (g := (algebraMap P K).comp signSubstitution)
  ((IsFractionRing.injective P K).comp sign_injective)

private theorem flip_mutable (i : Fin 2) :
    flip (coordinate (.inl i)) = coordinate (.inl i) := by
  unfold flip coordinate
  simp [IsFractionRing.lift_algebraMap, signSubstitution]

private theorem flip_frozen (j : Fin 1) :
    flip (coordinate (.inr j)) = -coordinate (.inr j) := by
  unfold flip coordinate
  simp [IsFractionRing.lift_algebraMap, signSubstitution]

private def B : ExMatrix 2 1 :=
  Sum.elim ![![0, 1], ![-1, 0]] (fun _ => ![2, 0])

private theorem dataB : ExchangeData B := by
  constructor
  · refine ⟨fun _ => 1, fun _ => by norm_num, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i j
    fin_cases i <;> fin_cases j
    · exact .refl
    · exact .single (by decide)
    · exact .single (by decide)
    · exact .refl

private theorem even_positive {z : ℤ} (h : Even z) : Even (positivePart z) := by
  unfold positivePart
  by_cases hz : 0 ≤ z
  · rwa [max_eq_left hz]
  · rw [max_eq_right (le_of_not_ge hz)]
    exact ⟨0, by norm_num⟩

private theorem even_exponent {z : ℤ} (h : Even z) :
    Even (positivePart z).toNat := by
  have he := even_positive h
  rcases he with ⟨a, ha⟩
  refine ⟨a.toNat, ?_⟩
  have hp : 0 ≤ positivePart z := le_max_right _ _
  omega

private theorem fixed_clusters (w : List (Fin 2)) :
    (∀ i, flip ((seed B w).cluster i) = (seed B w).cluster i) ∧
      (∀ j, Even ((seed B w).matrix (.inr 0) j)) := by
  induction w with
  | nil =>
    refine ⟨flip_mutable, ?_⟩
    intro j
    fin_cases j <;> decide
  | cons k w ih =>
    let s := seed B w
    let entries : Index 2 1 → K := Sum.elim s.cluster (fun j => coordinate (.inr j))
    have hex (sgn : ℤ) :
        flip (∏ j, entries j ^ (positivePart (sgn * s.matrix j k)).toNat) =
          ∏ j, entries j ^ (positivePart (sgn * s.matrix j k)).toNat := by
      rw [map_prod]
      apply Finset.prod_congr rfl
      intro j _
      rw [map_pow]
      cases j with
      | inl i =>
        change flip (s.cluster i) ^ _ = s.cluster i ^ _
        rw [ih.1 i]
      | inr i =>
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        change flip (coordinate (.inr (0 : Fin 1))) ^ _ = coordinate (.inr (0 : Fin 1)) ^ _
        rw [flip_frozen]
        exact (even_exponent ((ih.2 k).mul_left sgn)).neg_pow _
    constructor
    · intro i
      change flip ((s.mutate k).cluster i) = (s.mutate k).cluster i
      unfold Seed.mutate
      dsimp only
      split
      · rw [map_div₀, map_add, hex 1, hex (-1), ih.1 k]
      · exact ih.1 i
    · intro j
      change Even ((s.mutate k).matrix (.inr 0) j)
      unfold Seed.mutate
      dsimp only
      split
      · exact (ih.2 j).neg
      · exact ((ih.2 j).add ((even_positive (ih.2 k).neg).mul_right _)).add
          ((ih.2 k).mul_right _)

private theorem flip_closed :
    clusterRing B ≤ (clusterRing B).comap flip := by
  apply Subring.closure_le.mpr
  intro a ha
  change flip a ∈ clusterRing B
  rcases ha with ⟨j, rfl | rfl⟩ | ⟨w, i, rfl⟩
  · rw [flip_frozen]
    exact (clusterRing B).neg_mem (Subring.subset_closure (Or.inl ⟨j, Or.inl rfl⟩))
  · rw [map_inv₀, flip_frozen, inv_neg]
    exact (clusterRing B).neg_mem (Subring.subset_closure (Or.inl ⟨j, Or.inr rfl⟩))
  · rw [(fixed_clusters w).1 i]
    exact Subring.subset_closure (Or.inr ⟨w, i, rfl⟩)

private def restricted : clusterRing B →+* clusterRing B :=
  (flip.comp (clusterRing B).subtype).codRestrict (clusterRing B) (fun a => flip_closed a.property)

private theorem coeff_nonzero : (coordinate (.inr (0 : Fin 1)) : K) ≠ 0 :=
  by simp [coordinate]

end ClusterCoefficientSign

open OMA.S_arxiv_1812_05034 ClusterCoefficientSign in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1812_05034.main) := by
  intro h
  have hm : MapsCluster restricted [] [] (Equiv.refl _) := by
    intro i
    refine ⟨Subring.subset_closure (Or.inr ⟨[], i, rfl⟩), ?_⟩
    exact (fixed_clusters []).1 i
  obtain ⟨_, ⟨e, he⟩, _⟩ := (h 2 1 (by decide) B dataB restricted).mpr ⟨[], [], _, hm⟩
  obtain ⟨_, hh⟩ := he 0
  have eh : e 0 = 0 := Subsingleton.elim _ _
  change flip (coordinate (.inr (0 : Fin 1))) = _ at hh
  rw [flip_frozen, eh] at hh
  have hz : (2 : K) * coordinate (.inr (0 : Fin 1)) = 0 := by linear_combination -hh
  exact coeff_nonzero ((mul_eq_zero.mp hz).resolve_left (by norm_num))

