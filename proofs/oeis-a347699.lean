import OMAStatements.S_oeis_a347699

open OMA.S_oeis_a347699
variable {k l : ℕ}

private def singles (k : ℕ) : Columns k :=
  (Finset.univ.val : Multiset (Fin k)).map singletonColumn

private theorem singles_card (k : ℕ) : (singles k).card = k := by
  simp [singles]

private theorem singleton_injective : Function.Injective (@singletonColumn k) := by
  intro i j h
  have he := congrArg Subtype.val h
  simpa [singletonColumn] using he

private theorem singles_le (m : minimalCovers k l) : singles k ≤ m.val := by
  have hnodup : (singles k).Nodup :=
    Finset.univ.nodup.map singleton_injective
  apply (Multiset.le_iff_subset hnodup).mpr
  · intro s hs
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hs
    exact m.property.2 i

private theorem singles_relabel (σ : Equiv.Perm (Fin k)) :
    (singles k).map (relabel σ) = singles k := by
  unfold singles
  rw [Multiset.map_map]
  have hfun : relabel σ ∘ singletonColumn = singletonColumn ∘ σ := by
    funext i
    apply Subtype.ext
    simp [relabel, singletonColumn]
  rw [hfun, ← Multiset.map_map]
  change ((Finset.univ.map σ.toEmbedding).val).map singletonColumn = _
  simp

private def addSingles (m : nonzeroMatrices k l) : minimalCovers k l :=
  ⟨singles k + m.val, by
    constructor
    · simp [singles_card, m.property]
    · intro i
      apply Multiset.mem_add.mpr
      exact Or.inl (Multiset.mem_map.mpr ⟨i, by simp, rfl⟩)⟩

private theorem eq_orbit (a b : nonzeroMatrices k l) :
    matrixRel a b ↔ coverRel (addSingles a) (addSingles b) := by
  constructor
  · rintro ⟨σ, h⟩
    refine ⟨σ, ?_⟩
    simpa [addSingles, singles_relabel] using
      congrArg (fun t => singles k + t) h
  · rintro ⟨σ, h⟩
    refine ⟨σ, ?_⟩
    simpa [addSingles, singles_relabel] using h

private theorem addSingles_bijective :
    Function.Bijective (@addSingles k l) := by
  constructor
  · intro a b h
    apply Subtype.ext
    simpa [addSingles] using congrArg Subtype.val h
  · intro m
    have h : singles k ≤ m.val := singles_le m
    obtain ⟨t, ht⟩ := le_iff_exists_add.mp h
    have hc := congrArg Multiset.card ht
    simp [singles_card, m.property.1] at hc
    refine ⟨⟨t, hc.symm⟩, Subtype.ext ?_⟩
    exact ht.symm

theorem OMA.solution : type_of% @OMA.S_oeis_a347699.main := by
  intro k l _
  let e := Equiv.ofBijective (@addSingles k l) addSingles_bijective
  exact ⟨Quot.congr e (fun a b => eq_orbit a b)⟩
