import OMAStatements.S_mo_369159

open Set

theorem OMA.solution : type_of% @OMA.S_mo_369159.main := by
  classical
  let X := ℕ → Bool
  let _ : TopologicalSpace X := ⊥
  let _ : DiscreteTopology X := ⟨rfl⟩
  refine ⟨X, inferInstance, inferInstance, ?_, ?_⟩
  · intro hs
    let _ : SigmaCompactSpace X := hs
    have hc : (univ : Set X).Countable := by
      rw [← iUnion_compactCovering X]
      exact countable_iUnion (fun n => (isCompact_iff_finite.mp (isCompact_compactCovering X n)).countable)
    let _ : Countable X := countable_univ_iff.mp hc
    obtain ⟨f, hf⟩ := exists_surjective_nat X
    obtain ⟨n, hn⟩ := hf (fun i => !(f i i))
    have h := congrFun hn n
    change f n n = !(f n n) at h
    cases he : f n n <;> rw [he] at h <;> contradiction
  · intro p hp
    let ext (n : ℕ) : StoneCech X → Bool :=
      stoneCechExtend (g := fun x : X => x n) continuous_of_discreteTopology
    have hext (n : ℕ) : Continuous (ext n) := continuous_stoneCechExtend _
    have hunit (n : ℕ) (x : X) : ext n (stoneCechUnit x) = x n :=
      stoneCechExtend_stoneCechUnit _ _
    let Y := ↥(range (stoneCechUnit : X → StoneCech X) ∪ {p})
    let candidate : X := fun n => ext n p
    let A (n : ℕ) : Set Y := (fun q : Y => ext n q.val) ⁻¹' {ext n p}
    let B : Set Y := Subtype.val ⁻¹' ({stoneCechUnit candidate}ᶜ : Set (StoneCech X))
    have hA : IsGδ (⋂ n, A n) :=
      IsGδ.iInter_of_isOpen fun n =>
        (isOpen_discrete _).preimage ((hext n).comp continuous_subtype_val)
    have hB : IsGδ B :=
      (isClosed_singleton.isOpen_compl.preimage continuous_subtype_val).isGδ
    show IsGδ (Subtype.val ⁻¹' {p} : Set Y)
    have heq : (Subtype.val ⁻¹' {p} : Set Y) = (⋂ n, A n) ∩ B := by
      apply Set.ext
      intro q
      simp only [mem_preimage, mem_singleton_iff]
      constructor
      · intro h
        have hq : q.val = p := h
        refine ⟨mem_iInter.mpr (fun n => ?_), ?_⟩
        · change ext n q.val = ext n p
          rw [hq]
        · change q.val ≠ stoneCechUnit candidate
          exact fun he => hp ⟨candidate, he.symm.trans hq⟩
      · rintro ⟨ha, hb⟩
        rcases q.property with ⟨x, hx⟩ | hp'
        · exfalso
          have hxc : x = candidate := by
            funext n
            have hq : ext n q.val = ext n p := mem_iInter.mp ha n
            simpa [← hx, hunit, candidate] using hq
          exact hb (hxc ▸ hx.symm)
        · exact hp'
    rw [heq]
    exact hA.inter hB
