import OMAStatements.S_mo_423749

/-!
Code a countable basis by positive coordinates. Upper cones in the Cantor cube
are compact. A σ-compact envelope of the excluded codes, disjoint from all the
included upper cones, makes each desired subset a countable intersection of
open positive-coordinate tests. This reduces the Q-space question to one-sided
separation of points from a compact family. See Banakh, σ-continuous functions
and related cardinal characteristics of the continuum, Theorem 2, for the
related two-sided compact-separation cardinal.
-/
open Set OMA.S_mo_423749
open scoped Cardinal

namespace OMA.R_mo_423749_R1

def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [SecondCountableTopology X] [T1Space X],
    ∃ c : X → (ℕ → Bool), (∀ i, IsOpen {x : X | c x i = true}) ∧
      ∀ x y, (∀ i, c x i = true → c y i = true) → x = y

def H2 : Prop :=
  ∀ (A : Set (ℕ → Bool)) (D : Set (Set (ℕ → Bool))),
    #A < q0Card → #D < q0Card → (∀ d ∈ D, IsCompact d) →
    (∀ d ∈ D, Disjoint A d) →
    ∃ K : ℕ → Set (ℕ → Bool), (∀ n, IsCompact (K n)) ∧
      (∀ x ∈ A, ∃ n, x ∈ K n) ∧ ∀ n, ∀ d ∈ D, Disjoint (K n) d

lemma positiveOpen {X : Type} [TopologicalSpace X] (c : X → ℕ → Bool)
    (hc : ∀ i, IsOpen {x : X | c x i = true}) (M : Set (Finset ℕ)) :
    IsOpen {x : X | ∃ a ∈ M, ∀ i ∈ a, c x i = true} := by
  have h : {x : X | ∃ a ∈ M, ∀ i ∈ a, c x i = true} =
      ⋃ a ∈ M, ⋂ i ∈ a, {x : X | c x i = true} := by
    ext x
    simp
  rw [h]
  exact isOpen_biUnion fun a _ => isOpen_biInter_finset fun i _ => hc i

lemma realsNotQ : ¬ IsQSpace ℝ := by
  intro h
  exact (not_isMeagre_of_isGδ_of_dense (h (Set.range ((↑) : ℚ → ℝ))) Rat.denseRange_cast)
    eventually_residual_irrational

lemma avoidsCompact {K : Set (ℕ → Bool)} (hK : IsCompact K) (x : (ℕ → Bool)) :
    (∀ z ∈ K, ¬ (∀ i, x i = true → z i = true)) ↔ ∃ a ∈ {a : Finset ℕ | ∀ z ∈ K, ∃ i ∈ a, z i ≠ true}, ∀ i ∈ a, x i = true := by
  classical
  constructor
  · intro h
    let b : Set ℕ := {i | x i = true}
    let U (i : ℕ) : Set (ℕ → Bool) := {z | z i ≠ true}
    have ho (i : ℕ) : IsOpen (U i) := by
      exact (isOpen_discrete ({true}ᶜ : Set Bool)).preimage (continuous_apply (A := fun _ : ℕ => Bool) i)
    have hc : K ⊆ ⋃ i ∈ b, U i := by
      intro z hz
      have hn := h z hz
      simp only [not_forall] at hn
      obtain ⟨i, hi⟩ := hn
      push Not at hi
      exact Set.mem_iUnion₂.mpr ⟨i, hi.1, hi.2⟩
    obtain ⟨a, ha, hfin, hcover⟩ := hK.elim_finite_subcover_image (fun i _ => ho i) hc
    refine ⟨hfin.toFinset, ?_, ?_⟩
    · intro z hz
      obtain ⟨i, hia, hiz⟩ := Set.mem_iUnion₂.mp (hcover hz)
      exact ⟨i, hfin.mem_toFinset.mpr hia, hiz⟩
    · intro i hi
      exact ha (hfin.mem_toFinset.mp hi)
  · rintro ⟨a, ha, hx⟩ z hz h
    obtain ⟨i, hi, hc⟩ := ha z hz
    exact hc (h i (hx i hi))

lemma compact_cone (x : (ℕ → Bool)) : IsCompact {z : ℕ → Bool | (∀ i, x i = true → z i = true)} := by
  have eq : {z : ℕ → Bool | (∀ i, x i = true → z i = true)} = ⋂ i ∈ {j | x j = true}, {z : (ℕ → Bool) | z i = true} := by
    ext z
    simp
  rw [eq]
  exact (isClosed_biInter fun i _ => (isClosed_singleton (x := true)).preimage
    (continuous_apply (A := fun _ : ℕ => Bool) i)).isCompact


lemma smallQ (coding : H1) (separate : H2) (X : Type) [TopologicalSpace X]
    [SecondCountableTopology X] [T1Space X] (hX : #X < q0Card) : IsQSpace X := by
  classical
  obtain ⟨c, op, anti⟩ := coding X
  intro S
  let A := c '' Sᶜ
  let cone (x : X) : Set (ℕ → Bool) := {z | ∀ i, c x i = true → z i = true}
  let D := cone '' S
  have hs (T : Set X) : #T < q0Card := (Cardinal.mk_set_le T).trans_lt hX
  have ha : #A < q0Card := Cardinal.mk_image_le.trans_lt (hs _)
  have hd : #D < q0Card := Cardinal.mk_image_le.trans_lt (hs _)
  have hcompact : ∀ d ∈ D, IsCompact d := by
    rintro _ ⟨x, _, rfl⟩
    exact compact_cone (c x)
  have hdis : ∀ d ∈ D, Disjoint A d := by
    rintro _ ⟨x, hx, rfl⟩
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨y, hy, rfl⟩ hxy
    exact hy ((anti x y hxy) ▸ hx)
  obtain ⟨K, hK, bad, good⟩ := separate A D ha hd hcompact hdis
  let M (n : ℕ) := {a : Finset ℕ | ∀ z ∈ K n, ∃ i ∈ a, z i ≠ true}
  have eq : S = ⋂ n, {x | ∃ a ∈ M n, ∀ i ∈ a, c x i = true} := by
    ext x
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · intro hx n
      apply (avoidsCompact (hK n) (c x)).mp
      intro z hz hext
      exact Set.disjoint_left.mp (good n _ (mem_image_of_mem cone hx)) hz hext
    · intro h
      by_contra hn
      obtain ⟨n, hxn⟩ := bad _ (mem_image_of_mem c hn)
      exact (avoidsCompact (hK n) (c x)).mpr (h n) _ hxn (fun _ hi => hi)
  rw [eq]
  exact IsGδ.iInter_of_isOpen fun n => positiveOpen c op (M n)

theorem main : H1 → H2 → type_of% @OMA.S_mo_423749.main := by
  intro h₁ h₂
  let A : Set Cardinal := {c | ∃ (X : Type) (t : TopologicalSpace X),
    @TopologicalSpace.MetrizableSpace X t ∧ @TopologicalSpace.SeparableSpace X t ∧
      ¬ @IsQSpace X t ∧ #X = c}
  let B : Set Cardinal := {c | ∃ (X : Type) (t : TopologicalSpace X),
    @SecondCountableTopology X t ∧ @T1Space X t ∧ ¬ @IsQSpace X t ∧ #X = c}
  let D : Set Cardinal := {c | ∃ (X : Type) (t : TopologicalSpace X),
    @SecondCountableTopology X t ∧ @T2Space X t ∧ ¬ @IsQSpace X t ∧ #X = c}
  have ha : A.Nonempty := ⟨#ℝ, ℝ, inferInstance, inferInstance, inferInstance, realsNotQ, rfl⟩
  have had : A ⊆ D := by
    rintro _ ⟨X,t,hm,hs,hq,rfl⟩
    let := TopologicalSpace.pseudoMetrizableSpaceUniformity X
    have := TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated X
    exact ⟨X,t,UniformSpace.secondCountable_of_separable X,inferInstance,hq,rfl⟩
  have hdb : D ⊆ B := by
    rintro _ ⟨X,t,hm,hs,hq,rfl⟩
    exact ⟨X,t,hm,inferInstance,hq,rfl⟩
  have hl : q0Card ≤ sInf B := by
    apply le_csInf (ha.mono (had.trans hdb))
    rintro _ ⟨X,t,hm,hs,hq,rfl⟩
    exact le_of_not_gt fun hlt => hq (smallQ h₁ h₂ X hlt)
  have hbd : sInf B ≤ sInf D := csInf_le_csInf (OrderBot.bddBelow B) (ha.mono had) hdb
  have hda : sInf D ≤ sInf A := csInf_le_csInf (OrderBot.bddBelow D) ha had
  exact ⟨le_antisymm (hbd.trans hda) hl, le_antisymm hda (hl.trans hbd)⟩

end OMA.R_mo_423749_R1
