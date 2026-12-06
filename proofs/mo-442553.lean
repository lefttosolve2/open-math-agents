import OMAStatements.S_mo_442553
import Mathlib

/-!
# Proof for MathOverflow 442553

Proves both parts of `OMA.S_mo_442553.main`:
1. When `X` is compact, `canonical : Quotient (quasicomponentSetoid X) → ProDiscrete X` is a
   continuous bijection from a compact space to a T2 space, hence a homeomorphism.
2. In general surjectivity can fail: on the Sigma-product `X = {f : ℝ → Bool // countable supp}`,
   every discrete quotient `Q` is finite, and the all-`true` point `fAll ∉ X` lies in the
   `ℝ → Bool` closure of a unique fiber `Q.proj ⁻¹' {a Q}` for each `Q`, yielding a compatible
   family `a ∈ ProDiscrete X` outside `Set.range canonical`.
-/

namespace OMA.P_mo_442553

open Set OMA.S_mo_442553

private def clopenQuot {X : Type*} [TopologicalSpace X] {U : Set X} (hU : IsClopen U) :
    DiscreteQuotient X where
  toSetoid := {
    r := fun x y => (x ∈ U ↔ y ∈ U)
    iseqv := ⟨fun _ => Iff.rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩
  }
  isOpen_setOfPred_rel x := by
    by_cases hx : x ∈ U
    · convert hU.isOpen using 1
      ext y
      simp [hx]
    · convert hU.isClosed.isOpen_compl using 1
      ext y
      simp [hx]

private lemma canonical_continuous {X : Type*} [TopologicalSpace X] :
    Continuous (canonical (X := X)) := by
  have hp : Continuous (pointFamily (X := X)) :=
    Continuous.subtype_mk (continuous_pi fun Q : DiscreteQuotient X => Q.proj_continuous) _
  exact hp.quotient_lift _

private lemma canonical_injective {X : Type*} [TopologicalSpace X] :
    Function.Injective (canonical (X := X)) := by
  refine Quotient.ind₂ fun x y hxy => ?_
  apply Quotient.sound
  intro U hU
  let Q := clopenQuot hU
  have hQ : Q.proj x = Q.proj y := congrArg (fun p => p.1 Q) hxy
  exact Quotient.eq.mp hQ

private lemma canonical_surjective_of_compact {X : Type*} [TopologicalSpace X] [CompactSpace X] :
    Function.Surjective (canonical (X := X)) := by
  intro a
  let F : DiscreteQuotient X → Set X := fun Q => Q.proj ⁻¹' {a.1 Q}
  have hclosed : ∀ Q, IsClosed (F Q) :=
    fun Q => isClosed_singleton.preimage Q.proj_continuous
  have hfin : ∀ S : Finset (DiscreteQuotient X), (⋂ Q ∈ S, F Q).Nonempty := by
    intro S
    let Q₀ : DiscreteQuotient X := S.inf id
    obtain ⟨x, hx⟩ := Q₀.proj_surjective (a.1 Q₀)
    refine ⟨x, Set.mem_iInter₂.mpr fun Q hQ => ?_⟩
    have hle : Q₀ ≤ Q := Finset.inf_le hQ
    change Q.proj x = a.1 Q
    rw [← a.2 Q₀ Q hle, ← hx]
    exact (DiscreteQuotient.ofLE_proj hle x).symm
  have hinter : (⋂ Q : DiscreteQuotient X, F Q).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subfamily_closed F hclosed
      (by rw [Set.univ_inter]; exact h)
    obtain ⟨x, hx⟩ := hfin S
    exact (Set.eq_empty_iff_forall_notMem.mp hS x) ⟨trivial, hx⟩
  obtain ⟨x, hx⟩ := hinter
  refine ⟨Quotient.mk (quasicomponentSetoid X) x, ?_⟩
  apply Subtype.ext
  funext Q
  exact Set.mem_iInter.mp hx Q

private abbrev SigmaSpace : Type := {f : ℝ → Bool // {r : ℝ | f r = true}.Countable}

private def fAll : ℝ → Bool := fun _ => true

private lemma sigmaSpace_dense_pi :
    Dense (Set.range (Subtype.val : SigmaSpace → (ℝ → Bool))) := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨g, hgU⟩ := hUne
  rw [isOpen_pi_iff] at hU
  obtain ⟨I, u, hmem, hIu⟩ := hU g hgU
  let x : SigmaSpace := ⟨fun r => if r ∈ I then g r else false, by
    refine I.countable_toSet.mono fun r hr => ?_
    change (if r ∈ I then g r else false) = true at hr
    by_contra hrI
    rw [if_neg (mt Finset.mem_coe.mpr hrI)] at hr
    cases hr⟩
  refine ⟨x.1, hIu fun r hrI => ?_, ⟨x, rfl⟩⟩
  change (if r ∈ I then g r else false) ∈ u r
  rw [if_pos (Finset.mem_coe.mp hrI)]
  exact (hmem r hrI).2

private lemma discreteQuotient_finite_of_sigma (Q : DiscreteQuotient SigmaSpace) :
    Finite Q := by
  by_contra hinf
  have : Infinite Q := not_finite_iff_infinite.mp hinf
  let c : ℕ → Q := Infinite.natEmbedding Q
  have hc : Function.Injective c := (Infinite.natEmbedding Q).injective
  have hx_exists : ∀ n : ℕ, ∃ x : SigmaSpace, Q.proj x = c n :=
    fun n => Q.proj_surjective (c n)
  choose x hx using hx_exists
  let S : Set ℝ := ⋃ n : ℕ, {r : ℝ | (x n).1 r = true}
  have hS : S.Countable := Set.countable_iUnion fun n => (x n).2
  let K : Set (ℝ → Bool) := {g | ∀ r ∉ S, g r = false}
  have hK_closed : IsClosed K := by
    have hK_eq : K = ⋂ r : {r : ℝ // r ∉ S}, {g : ℝ → Bool | g r.1 = false} := by
      ext g; simp [K]
    rw [hK_eq]
    exact isClosed_iInter fun r => isClosed_eq (continuous_apply r.1) continuous_const
  have hK_compact : IsCompact K := hK_closed.isCompact
  let toK : K → SigmaSpace := fun g =>
    ⟨g.1, hS.mono fun r hr => by
      by_contra hrS
      have := g.2 r hrS
      simp [this] at hr⟩
  have htoK_cont : Continuous toK := Continuous.subtype_mk continuous_subtype_val _
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
    (fun q : Q => (fun g : K => Q.proj (toK g)) ⁻¹' {q})
    (fun q => (isOpen_discrete _).preimage (Q.proj_continuous.comp htoK_cont))
    (fun g _ => Set.mem_iUnion.mpr ⟨Q.proj (toK g), rfl⟩)
  have hsub : Set.range c ⊆ (T : Set Q) := by
    rintro _ ⟨n, rfl⟩
    have hxK : (x n).1 ∈ K := fun r hrS => by
      by_contra hrt
      apply hrS
      exact Set.mem_iUnion.mpr ⟨n, by simpa using hrt⟩
    have hmem := hT (Set.mem_univ (⟨(x n).1, hxK⟩ : K))
    rw [Set.mem_iUnion₂] at hmem
    obtain ⟨q, hqT, hqn⟩ := hmem
    have hqeq : Q.proj (toK ⟨(x n).1, hxK⟩) = q := hqn
    change c n ∈ (T : Set Q)
    rw [← hx n]
    simpa [toK, hqeq] using hqT
  exact (Set.infinite_range_of_injective hc).mono hsub T.finite_toSet

private lemma open_pi_witness_sigma {U : Set SigmaSpace} (hU : IsOpen U) {x : SigmaSpace}
    (hx : x ∈ U) :
    ∃ G : Finset ℝ, ∀ y : SigmaSpace, (∀ r ∈ G, y.1 r = x.1 r) → y ∈ U := by
  rw [isOpen_induced_iff] at hU
  obtain ⟨W, hW, hWU⟩ := hU
  have hxW : x.1 ∈ W := by rwa [← hWU] at hx
  rw [isOpen_pi_iff] at hW
  obtain ⟨G, u, hmem, hGu⟩ := hW x.1 hxW
  refine ⟨G, fun y hy => ?_⟩
  rw [← hWU]
  exact hGu fun r hrG => by simpa [hy r hrG] using (hmem r hrG).2

private lemma step_at_fAll
    (F : Finset ℝ) (C : Set SigmaSpace) (hCopen : IsOpen C)
    (hcl : fAll ∈ closure (Subtype.val '' C)) :
    ∃ (G : Finset ℝ) (w : SigmaSpace), F ⊆ G ∧ w ∈ C ∧
      (∀ r ∈ F, w.1 r = true) ∧ ∀ r ∉ G, w.1 r = false := by
  let N : Set (ℝ → Bool) := {g | ∀ r ∈ F, g r = true}
  have hN_open : IsOpen N := by
    have hN_eq : N = ⋂ r : {r : ℝ // r ∈ F}, (fun g : ℝ → Bool => g r.1) ⁻¹' ({true} : Set Bool) := by
      ext g; simp [N]
    rw [hN_eq]
    exact isOpen_iInter_of_finite fun r =>
      (isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply r.1)
  have hfN : fAll ∈ N := fun _ _ => rfl
  obtain ⟨g, hgN, x, hxC, rfl⟩ := (mem_closure_iff.mp hcl) N hN_open hfN
  obtain ⟨G₀, hG₀⟩ := open_pi_witness_sigma hCopen hxC
  let G : Finset ℝ := F ∪ G₀
  let w : SigmaSpace := ⟨fun r => if r ∈ G then x.1 r else false,
    G.countable_toSet.mono fun r hr => by
      change (if r ∈ G then x.1 r else false) = true at hr
      by_contra hrG
      rw [if_neg (mt Finset.mem_coe.mpr hrG)] at hr
      cases hr⟩
  refine ⟨G, w, Finset.subset_union_left, ?_, fun r hrF => ?_, fun r hrG => ?_⟩
  · apply hG₀
    intro r hrG₀
    dsimp [w]
    rw [if_pos (Finset.mem_union.mpr (Or.inr hrG₀))]
  · have hrG : r ∈ G := Finset.mem_union.mpr (Or.inl hrF)
    simp only [w, hrG, ↓reduceIte]
    exact hgN r hrF
  · simp only [w, hrG, ↓reduceIte]

private noncomputable def clusterBuild
    (C₁ C₂ : Set SigmaSpace) (hC₁ : IsOpen C₁) (hC₂ : IsOpen C₂)
    (hc₁ : fAll ∈ closure (Subtype.val '' C₁)) (hc₂ : fAll ∈ closure (Subtype.val '' C₂)) :
    ℕ → Σ F : Finset ℝ,
      {p : Finset ℝ × Finset ℝ × SigmaSpace × SigmaSpace //
        F ⊆ p.1 ∧ p.1 ⊆ p.2.1 ∧
        p.2.2.1 ∈ C₁ ∧ (∀ r ∈ F, p.2.2.1.1 r = true) ∧ (∀ r ∉ p.1, p.2.2.1.1 r = false) ∧
        p.2.2.2 ∈ C₂ ∧ (∀ r ∈ p.1, p.2.2.2.1 r = true) ∧ (∀ r ∉ p.2.1, p.2.2.2.1 r = false)}
  | 0 =>
    let h1 := step_at_fAll ∅ C₁ hC₁ hc₁
    let G := Classical.choose h1
    let x := Classical.choose (Classical.choose_spec h1)
    let hx := Classical.choose_spec (Classical.choose_spec h1)
    let h2 := step_at_fAll G C₂ hC₂ hc₂
    let H := Classical.choose h2
    let y := Classical.choose (Classical.choose_spec h2)
    let hy := Classical.choose_spec (Classical.choose_spec h2)
    ⟨∅, ⟨(G, H, x, y), hx.1, hy.1, hx.2.1, hx.2.2.1, hx.2.2.2, hy.2.1, hy.2.2.1, hy.2.2.2⟩⟩
  | n + 1 =>
    let prev := (clusterBuild C₁ C₂ hC₁ hC₂ hc₁ hc₂ n).2.1.2.1
    let h1 := step_at_fAll prev C₁ hC₁ hc₁
    let G := Classical.choose h1
    let x := Classical.choose (Classical.choose_spec h1)
    let hx := Classical.choose_spec (Classical.choose_spec h1)
    let h2 := step_at_fAll G C₂ hC₂ hc₂
    let H := Classical.choose h2
    let y := Classical.choose (Classical.choose_spec h2)
    let hy := Classical.choose_spec (Classical.choose_spec h2)
    ⟨prev, ⟨(G, H, x, y), hx.1, hy.1, hx.2.1, hx.2.2.1, hx.2.2.2, hy.2.1, hy.2.2.1, hy.2.2.2⟩⟩

private lemma exists_unique_cluster_at_fAll (Q : DiscreteQuotient SigmaSpace) :
    ∃! c : Q, fAll ∈ closure (Subtype.val '' (Q.proj ⁻¹' {c})) := by
  have : Finite Q := discreteQuotient_finite_of_sigma Q
  have hex : ∃ c : Q, fAll ∈ closure (Subtype.val '' (Q.proj ⁻¹' {c})) := by
    have huniv : (Set.univ : Set (ℝ → Bool)) ⊆
        ⋃ c : Q, closure (Subtype.val '' (Q.proj ⁻¹' {c})) := by
      have hX : (Set.range (Subtype.val : SigmaSpace → (ℝ → Bool))) ⊆
          ⋃ c : Q, closure (Subtype.val '' (Q.proj ⁻¹' {c})) := by
        rintro _ ⟨x, rfl⟩
        exact Set.mem_iUnion.mpr ⟨Q.proj x, subset_closure ⟨x, rfl, rfl⟩⟩
      have hclosed : IsClosed (⋃ c : Q, closure (Subtype.val '' (Q.proj ⁻¹' {c}))) :=
        isClosed_iUnion_of_finite fun _ => isClosed_closure
      calc
        (Set.univ : Set (ℝ → Bool)) = closure (Set.range (Subtype.val : SigmaSpace → (ℝ → Bool))) :=
          sigmaSpace_dense_pi.closure_eq.symm
        _ ⊆ ⋃ c : Q, closure (Subtype.val '' (Q.proj ⁻¹' {c})) := closure_minimal hX hclosed
    exact Set.mem_iUnion.mp (huniv trivial)
  obtain ⟨c₁, hc₁⟩ := hex
  refine ⟨c₁, hc₁, fun c₂ hc₂ => ?_⟩
  by_contra hne
  let C₁ : Set SigmaSpace := Q.proj ⁻¹' {c₁}
  let C₂ : Set SigmaSpace := Q.proj ⁻¹' {c₂}
  have hC₁_open : IsOpen C₁ := (isOpen_discrete _).preimage Q.proj_continuous
  have hC₂_open : IsOpen C₂ := (isOpen_discrete _).preimage Q.proj_continuous
  let build := clusterBuild C₁ C₂ hC₁_open hC₂_open hc₁ hc₂
  let F : ℕ → Finset ℝ := fun n => (build n).1
  have hF_succ : ∀ n, F (n + 1) = (build n).2.1.2.1 := fun _ => rfl
  have hF_mono : Monotone F := by
    refine monotone_nat_of_le_succ fun n => ?_
    rw [hF_succ n]
    have hp := (build n).2.2
    exact hp.1.trans hp.2.1
  let U : Set ℝ := ⋃ n : ℕ, (F n : Set ℝ)
  have hU_ct : U.Countable := Set.countable_iUnion fun n => (F n).countable_toSet
  classical
  let z : SigmaSpace := ⟨fun r => if r ∈ U then true else false, by
    refine hU_ct.mono fun r hr => ?_
    by_contra hrU
    simp only [Set.mem_ofPred_eq, hrU, ↓reduceIte] at hr
    contradiction⟩
  let Cz : Set SigmaSpace := Q.proj ⁻¹' {Q.proj z}
  have hCz_open : IsOpen Cz := (isOpen_discrete _).preimage Q.proj_continuous
  obtain ⟨K, hK⟩ := open_pi_witness_sigma hCz_open (rfl : Q.proj z = Q.proj z)
  let K₀ := K.filter (fun r => r ∈ U)
  have hKN : ∃ N : ℕ, ∀ r ∈ K₀, r ∈ F N := by
    have hex : ∀ r : ℝ, r ∈ K₀ → ∃ n : ℕ, r ∈ F n := fun r hr => by
      rw [Finset.mem_filter] at hr
      exact Set.mem_iUnion.mp hr.2
    choose n hn using hex
    refine ⟨K₀.attach.sup (fun p => n p.1 p.2), fun r hr => ?_⟩
    have hle : n r hr ≤ K₀.attach.sup (fun p : {r // r ∈ K₀} => n p.1 p.2) :=
      Finset.le_sup (f := fun p : {r // r ∈ K₀} => n p.1 p.2) (Finset.mem_attach K₀ ⟨r, hr⟩)
    exact hF_mono hle (hn r hr)
  obtain ⟨N, hN⟩ := hKN
  let xN := (build N).2.1.2.2.1
  let yN := (build N).2.1.2.2.2
  have hxN_prop := (build N).2.2
  have hxN_agree : ∀ r ∈ K, xN.1 r = z.1 r := by
    intro r hrK
    by_cases hrU : r ∈ U
    · have hrFN : r ∈ F N := hN r (Finset.mem_filter.mpr ⟨hrK, hrU⟩)
      have hxt : xN.1 r = true := hxN_prop.2.2.2.1 r hrFN
      simp [z, hrU, hxt]
    · have hrG : r ∉ (build N).2.1.1 := by
        intro hrG
        apply hrU
        exact Set.mem_iUnion.mpr ⟨N + 1, by rw [hF_succ]; exact hxN_prop.2.1 hrG⟩
      have hxf : xN.1 r = false := hxN_prop.2.2.2.2.1 r hrG
      simp [z, hrU, hxf]
  have hyN_agree : ∀ r ∈ K, yN.1 r = z.1 r := by
    intro r hrK
    by_cases hrU : r ∈ U
    · have hrFN : r ∈ F N := hN r (Finset.mem_filter.mpr ⟨hrK, hrU⟩)
      have hrG : r ∈ (build N).2.1.1 := hxN_prop.1 hrFN
      have hyt : yN.1 r = true := hxN_prop.2.2.2.2.2.2.1 r hrG
      simp [z, hrU, hyt]
    · have hrH : r ∉ (build N).2.1.2.1 := by
        intro hrH
        apply hrU
        exact Set.mem_iUnion.mpr ⟨N + 1, by rw [hF_succ]; exact hrH⟩
      have hyf : yN.1 r = false := hxN_prop.2.2.2.2.2.2.2 r hrH
      simp [z, hrU, hyf]
  have h1 : Q.proj xN = Q.proj z := hK xN hxN_agree
  have h2 : Q.proj yN = Q.proj z := hK yN hyN_agree
  have hc1 : Q.proj xN = c₁ := hxN_prop.2.2.1
  have hc2 : Q.proj yN = c₂ := hxN_prop.2.2.2.2.2.1
  exact hne (hc2.symm.trans (h2.trans (h1.symm.trans hc1)))

private theorem proof_main :
    (∀ (X : Type u) [TopologicalSpace X] [CompactSpace X],
      ∃ e : Quotient (quasicomponentSetoid X) ≃ₜ ProDiscrete X,
        (e : Quotient (quasicomponentSetoid X) → ProDiscrete X) = canonical) ∧
    (∃ (X : Type) (_ : TopologicalSpace X), ¬ Function.Surjective (canonical (X := X))) := by
  constructor
  · intro X _ _
    have : CompactSpace (Quotient (quasicomponentSetoid X)) := Quotient.compactSpace
    let e0 : Quotient (quasicomponentSetoid X) ≃ ProDiscrete X :=
      Equiv.ofBijective canonical ⟨canonical_injective, canonical_surjective_of_compact⟩
    have he : Continuous e0 := canonical_continuous
    exact ⟨he.homeoOfEquivCompactToT2, rfl⟩
  · refine ⟨SigmaSpace, inferInstance, ?_⟩
    let aFun : (Q : DiscreteQuotient SigmaSpace) → Q :=
      fun Q => Classical.choose (exists_unique_cluster_at_fAll Q)
    have haCompat : ∀ (A B : DiscreteQuotient SigmaSpace) (h : A ≤ B),
        DiscreteQuotient.ofLE h (aFun A) = aFun B := by
      intro A B h
      have hA : fAll ∈ closure (Subtype.val '' (A.proj ⁻¹' {aFun A})) :=
        (Classical.choose_spec (exists_unique_cluster_at_fAll A)).1
      have hsub : Subtype.val '' (A.proj ⁻¹' {aFun A}) ⊆
          Subtype.val '' (B.proj ⁻¹' {DiscreteQuotient.ofLE h (aFun A)}) := by
        rintro g ⟨x, hx, rfl⟩
        refine ⟨x, ?_, rfl⟩
        change B.proj x = DiscreteQuotient.ofLE h (aFun A)
        rw [← hx]
        exact (DiscreteQuotient.ofLE_proj h x).symm
      have hB : fAll ∈ closure (Subtype.val '' (B.proj ⁻¹' {DiscreteQuotient.ofLE h (aFun A)})) :=
        closure_mono hsub hA
      exact (Classical.choose_spec (exists_unique_cluster_at_fAll B)).2
        (DiscreteQuotient.ofLE h (aFun A)) hB
    let a : ProDiscrete SigmaSpace := ⟨aFun, haCompat⟩
    intro hsurj
    obtain ⟨qx, hqx⟩ := hsurj a
    obtain ⟨x, rfl⟩ := Quotient.exists_rep qx
    have hct : ¬ (Set.univ : Set ℝ).Countable := Cardinal.not_countable_real
    have hex : ∃ r₀ : ℝ, x.1 r₀ = false := by
      by_contra hnone
      push Not at hnone
      apply hct
      refine x.2.mono fun r _ => ?_
      simpa using Bool.eq_true_of_not_eq_false (hnone r)
    obtain ⟨r₀, hr₀⟩ := hex
    let U₀ : Set SigmaSpace := {f | f.1 r₀ = false}
    have hU₀_clopen : IsClopen U₀ := by
      refine ⟨isClosed_eq ((continuous_apply r₀).comp continuous_subtype_val) continuous_const, ?_⟩
      change IsOpen (((fun g : ℝ → Bool => g r₀) ∘ Subtype.val) ⁻¹' ({false} : Set Bool))
      exact (isOpen_discrete ({false} : Set Bool)).preimage
        ((continuous_apply r₀).comp continuous_subtype_val)
    let Q₀ := clopenQuot hU₀_clopen
    have haQ₀ : Q₀.proj x = aFun Q₀ := congrArg (fun p => p.1 Q₀) hqx
    have hcl : fAll ∈ closure (Subtype.val '' (Q₀.proj ⁻¹' {Q₀.proj x})) := by
      rw [haQ₀]
      exact (Classical.choose_spec (exists_unique_cluster_at_fAll Q₀)).1
    have hsub : Subtype.val '' (Q₀.proj ⁻¹' {Q₀.proj x}) ⊆ {g : ℝ → Bool | g r₀ = false} := by
      rintro _ ⟨y, hy, rfl⟩
      have hrel : y ∈ U₀ ↔ x ∈ U₀ := Quotient.eq.mp hy
      exact hrel.mpr hr₀
    have hcl2 : fAll ∈ closure {g : ℝ → Bool | g r₀ = false} := closure_mono hsub hcl
    have hclosed : IsClosed {g : ℝ → Bool | g r₀ = false} :=
      isClosed_eq (continuous_apply r₀) continuous_const
    rw [hclosed.closure_eq] at hcl2
    simp [fAll] at hcl2

end OMA.P_mo_442553

/-- Proves `OMA.S_mo_442553.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_442553.main :=
  @OMA.P_mo_442553.proof_main
