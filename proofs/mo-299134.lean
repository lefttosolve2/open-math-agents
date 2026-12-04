import OMAStatements.S_mo_299134

namespace OMA.Mo299134Proof

open Set S_mo_299134

lemma unit_mem_closure_image_iff {S : Type} [TopologicalSpace S] [DiscreteTopology S]
    (D : Set S) (y : S) : stoneCechUnit y ∈ closure (stoneCechUnit '' D) ↔ y ∈ D := by
  classical
  constructor
  · intro hy
    let indicator (x : S) : Bool := if x ∈ D then true else false
    have hc : Continuous indicator := continuous_of_discreteTopology
    let C : Set (StoneCech S) := stoneCechExtend hc ⁻¹' ({true} : Set Bool)
    have hclosed : IsClosed C := isClosed_singleton.preimage (continuous_stoneCechExtend hc)
    have himage : stoneCechUnit '' D ⊆ C := by
      rintro _ ⟨x, hx, rfl⟩
      change stoneCechExtend hc (stoneCechUnit x) ∈ ({true} : Set Bool)
      simp [indicator, hx]
    have h := closure_minimal himage hclosed hy
    change stoneCechExtend hc (stoneCechUnit y) ∈ ({true} : Set Bool) at h
    by_contra hyD
    simp [indicator, hyD] at h
  · intro hy
    exact subset_closure ⟨y, hy, rfl⟩

abbrev NonemptyFinset := {s : Finset ℕ // s.Nonempty}

def disjointUnion (a b : NonemptyFinset) : Option NonemptyFinset :=
  if Disjoint a.val b.val then
    some ⟨a.val ∪ b.val, a.property.mono Finset.subset_union_left⟩
  else none

lemma disjointUnion_associative : associative disjointUnion := by
  intro a b c
  by_cases hab : Disjoint a.val b.val <;> by_cases hac : Disjoint a.val c.val <;>
    by_cases hbc : Disjoint b.val c.val <;>
    simp [disjointUnion, hab, hac, hbc, Finset.union_assoc]

lemma adequate_univ : adequate (productRelation disjointUnion 1) univ := by
  classical
  intro F _
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (F.biUnion fun x => (x 0).val)
  let y : NonemptyFinset := ⟨{n}, Finset.singleton_nonempty n⟩
  refine ⟨fun _ => y, mem_univ _, ?_⟩
  intro x hx
  have hdisj (i : Fin 1) : Disjoint (x i).val ({n} : Finset ℕ) := by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact Finset.disjoint_singleton_right.mpr
      (fun h => hn (Finset.mem_biUnion.mpr ⟨x, hx, h⟩))
  refine ⟨fun i => ⟨(x i).val ∪ {n}, (x i).property.mono Finset.subset_union_left⟩, ?_⟩
  intro i
  simp [disjointUnion, y, hdisj]

end OMA.Mo299134Proof

open Set OMA.S_mo_299134 OMA.Mo299134Proof

theorem OMA.solution : type_of% @OMA.S_mo_299134.main := by
  constructor
  · intro hall
    let : TopologicalSpace NonemptyFinset := ⊥
    have : DiscreteTopology NonemptyFinset := ⟨rfl⟩
    have hcofinal : cofinalDomains (productRelation disjointUnion 1) univ univ := by
      intro F hF
      exact ⟨F, hF, fun _ _ hy => hy⟩
    have included :=
      hall NonemptyFinset 1 disjointUnion disjointUnion_associative univ univ
        (by intro _ _ _ _ _ _; exact mem_univ _) adequate_univ hcofinal
        (fun _ => mem_univ _) ⟨Subset.rfl, by intro _ _ _ _ _ _; exact mem_univ _⟩
        adequate_univ hcofinal
    let x : Fin 1 → NonemptyFinset := fun _ => ⟨{0}, Finset.singleton_nonempty 0⟩
    have hpoint : stoneCechUnit x ∈ betaDomains (productRelation disjointUnion 1) univ :=
      included ⟨x, mem_univ _, rfl⟩
    obtain ⟨z, hz⟩ := (unit_mem_closure_image_iff _ _).mp (hpoint x (mem_univ x))
    have hs := hz (0 : Fin 1)
    simp [disjointUnion, x] at hs
  · intro S _ _ mul _ y
    have hisSome (x : S) : y ∈ rightDomain (fun a b c => mul a b = some c) x ↔
        (mul x y).isSome := by
      change (∃ z, mul x y = some z) ↔ (mul x y).isSome
      cases mul x y <;> simp
    constructor
    · intro hy x
      exact (hisSome x).mp ((unit_mem_closure_image_iff _ _).mp (hy x (mem_univ x)))
    · intro hy x _
      exact (unit_mem_closure_image_iff _ _).mpr ((hisSome x).mpr (hy x))
