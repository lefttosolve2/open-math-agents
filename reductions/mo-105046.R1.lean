import OMAStatements.S_mo_105046

-- Reduction mo-105046.R1 of confusion about rational maps and Fatou components
-- Credit: @SirMacke
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- H1 and H2 are two classical facts (connected complement of a simply connected domain, open
-- mapping theorem on the sphere). main carries out the source's argument: separate the
-- complementary component from the poles by an open set V with frontier in U, show
-- f(V) ⊆ f(U) by connectedness of the complement of f(U), and conclude with the invariance
-- of the Fatou set.

namespace OMA.R_mo_105046_R1

open Topology Set OMA.S_mo_105046

/-- An open simply connected subset of the Riemann sphere that is bounded away from `∞`
has connected complement. -/
def H1 : Prop :=
  ∀ W : Set (OnePoint ℂ), IsOpen W → SimplyConnectedSpace W →
    OnePoint.infty ∉ closure W → IsPreconnected Wᶜ

/-- Open mapping theorem on the Riemann sphere: a non-constant rational map is an open map. -/
def H2 : Prop :=
  ∀ f : OnePoint ℂ → OnePoint ℂ, Continuous f →
    (∃ r : RatFunc ℂ, ∀ z : ℂ, r.denom.eval z ≠ 0 →
      f (z : OnePoint ℂ) = ((r.eval (RingHom.id ℂ) z : ℂ) : OnePoint ℂ)) →
    (∃ a b, f a ≠ f b) → IsOpenMap f

lemma slice_mem {x : OnePoint ℂ} {W : Set (OnePoint ℂ × OnePoint ℂ)}
    (hW : W ∈ 𝓝ˢ (diagonal (OnePoint ℂ))) : {y | (x, y) ∈ W} ∈ 𝓝 x :=
  (Continuous.prodMk_right x).continuousAt.preimage_mem_nhds
    (mem_nhdsSet_iff_forall.1 hW (x, x) rfl)

lemma fatou_of_image {f : OnePoint ℂ → OnePoint ℂ} (hf : Continuous f) {a : OnePoint ℂ}
    (ha : f a ∈ fatouSet f) : a ∈ fatouSet f := by
  obtain ⟨N, hN, h⟩ := ha
  refine ⟨f ⁻¹' N, hf.continuousAt.preimage_mem_nhds hN, fun x hx W hW => ?_⟩
  obtain ⟨V', hV', h'⟩ := h (f x) hx W hW
  refine ⟨{y | (x, y) ∈ W} ∩ f ⁻¹' V',
    Filter.inter_mem (slice_mem hW) (hf.continuousAt.preimage_mem_nhds hV'), ?_⟩
  intro n y hy
  cases n with
  | zero => exact hy.1
  | succ n =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact h' n (f y) hy.2

lemma image_fatou {f : OnePoint ℂ → OnePoint ℂ} (hf : IsOpenMap f) {a : OnePoint ℂ}
    (ha : a ∈ fatouSet f) : f a ∈ fatouSet f := by
  obtain ⟨N, hN, h⟩ := ha
  refine ⟨f '' N, hf.image_mem_nhds hN, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ W hW
  obtain ⟨V, hV, h'⟩ := h x hx W hW
  refine ⟨f '' V, hf.image_mem_nhds hV, ?_⟩
  rintro n _ ⟨y, hy, rfl⟩
  have := h' (n + 1) y hy
  rwa [Function.iterate_succ_apply, Function.iterate_succ_apply] at this

lemma fatou_of_const {f : OnePoint ℂ → OnePoint ℂ} (hc : ∀ a b, f a = f b) (z : OnePoint ℂ) :
    z ∈ fatouSet f := by
  refine ⟨univ, Filter.univ_mem, fun x _ W hW => ⟨{y | (x, y) ∈ W}, slice_mem hW, ?_⟩⟩
  intro n y hy
  cases n with
  | zero => exact hy
  | succ n =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hc (f^[n] x) (f^[n] y)]
    exact subset_of_mem_nhdsSet hW rfl

lemma exists_nhd {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {U P : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ Uᶜ) (hP : IsClosed P) (hPU : P ⊆ Uᶜ)
    (hd : Disjoint P (connectedComponentIn Uᶜ x)) :
    ∃ V : Set X, IsOpen V ∧ connectedComponentIn Uᶜ x ⊆ V ∧ frontier V ⊆ U ∧
      Disjoint (closure V) P := by
  have hK : IsCompact (Uᶜ : Set X) := hU.isClosed_compl.isCompact
  have : CompactSpace (Uᶜ : Set X) := isCompact_iff_compactSpace.1 hK
  rw [connectedComponentIn_eq_image hx] at hd ⊢
  set x' : (Uᶜ : Set X) := ⟨x, hx⟩
  set P' : Set (Uᶜ : Set X) := Subtype.val ⁻¹' P
  have hP' : IsCompact P' := (hP.preimage continuous_subtype_val).isCompact
  have hempty : P' ∩ ⋂ s : {s : Set (Uᶜ : Set X) // IsClopen s ∧ x' ∈ s}, (s : Set _) = ∅ := by
    rw [← connectedComponent_eq_iInter_isClopen]
    ext y
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hy hy'
    exact Set.disjoint_left.1 hd hy ⟨y, hy', rfl⟩
  obtain ⟨u, hu⟩ := hP'.elim_finite_subfamily_closed _ (fun s => s.2.1.1) hempty
  set C' : Set (Uᶜ : Set X) := ⋂ i ∈ u, (i : Set _) with hC'
  have hC'clopen : IsClopen C' := isClopen_biInter_finset fun i _ => i.2.1
  have hcc : connectedComponent x' ⊆ C' := by
    rw [connectedComponent_eq_iInter_isClopen]
    intro y hy
    simp only [hC', mem_iInter] at hy ⊢
    exact fun i _ => hy i
  have hCc : IsCompact (Subtype.val '' C') := hC'clopen.1.isCompact.image continuous_subtype_val
  have hDc : IsCompact (Subtype.val '' C'ᶜ) :=
    hC'clopen.2.isClosed_compl.isCompact.image continuous_subtype_val
  have hdisj : Disjoint (Subtype.val '' C') (Subtype.val '' C'ᶜ) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    exact hb (Subtype.val_injective hab ▸ ha)
  obtain ⟨V, V2, hV, hV2, hCV, hDV2, hVV2⟩ := SeparatedNhds.of_isCompact_isCompact hCc hDc hdisj
  have hcl : closure V ⊆ V2ᶜ :=
    closure_minimal (fun y hy hy2 => Set.disjoint_left.1 hVV2 hy hy2) hV2.isClosed_compl
  refine ⟨V, hV, (image_mono hcc).trans hCV, ?_, ?_⟩
  · intro y hy
    by_contra hyU
    by_cases hyC : (⟨y, hyU⟩ : (Uᶜ : Set X)) ∈ C'
    · have : y ∈ V := hCV ⟨_, hyC, rfl⟩
      rw [frontier, hV.interior_eq] at hy
      exact hy.2 this
    · exact hcl hy.1 (hDV2 ⟨_, hyC, rfl⟩)
  · rw [Set.disjoint_left]
    intro y hy hyP
    have hyU : y ∈ Uᶜ := hPU hyP
    by_cases hyC : (⟨y, hyU⟩ : (Uᶜ : Set X)) ∈ C'
    · have : (⟨y, hyU⟩ : (Uᶜ : Set X)) ∈ P' ∩ C' := ⟨hyP, hyC⟩
      rw [hu] at this
      exact this
    · exact hcl hy (hDV2 ⟨_, hyC, rfl⟩)

theorem main : H1 → H2 → type_of% @OMA.S_mo_105046.main := by
  intro h1 h2 f hf U hU hUF hUc _ hsc hinf x hx ⟨j, hjB, hjJ⟩
  by_contra hno
  replace hno : ∀ z ∈ connectedComponentIn Uᶜ x, f z ≠ OnePoint.infty :=
    fun z hz hfz => hno ⟨z, hz, hfz⟩
  have hP : IsClosed (f ⁻¹' {OnePoint.infty}) := isClosed_singleton.preimage hf.1
  have hPU : f ⁻¹' {OnePoint.infty} ⊆ Uᶜ := by
    intro z hz hzU
    exact hinf (subset_closure ⟨z, hzU, hz⟩)
  have hd : Disjoint (f ⁻¹' {OnePoint.infty}) (connectedComponentIn Uᶜ x) := by
    rw [Set.disjoint_left]
    intro z hz hzB
    exact hno z hzB hz
  obtain ⟨V, hV, hBV, hfr, hclP⟩ := exists_nhd hU hx hP hPU hd
  apply hjJ
  apply fatou_of_image hf.1
  by_cases hc : ∀ a b, f a = f b
  · exact fatou_of_const hc _
  have hc' : ∃ a b, f a ≠ f b := by
    by_contra h
    exact hc fun a b => by_contra fun hab => h ⟨a, b, hab⟩
  have hopen : IsOpenMap f := h2 f hf.1 hf.2 hc'
  have hsub : f '' V ⊆ f '' U := by
    by_contra hsub
    obtain ⟨w, hwV, hwU⟩ := Set.not_subset.1 hsub
    have hpre : IsPreconnected (f '' U)ᶜ := h1 (f '' U) (hopen U hU) hsc hinf
    have hcomp : IsClosed (f '' closure V) := (isClosed_closure.isCompact.image hf.1).isClosed
    have hinfV : OnePoint.infty ∉ f '' closure V := by
      rintro ⟨t, ht, hft⟩
      exact Set.disjoint_left.1 hclP ht hft
    obtain ⟨y, -, hy1, hy2⟩ := hpre (f '' V) (f '' closure V)ᶜ (hopen V hV) hcomp.isOpen_compl
      (by
        intro y hy
        by_cases hyc : y ∈ f '' closure V
        · obtain ⟨t, ht, rfl⟩ := hyc
          by_cases htV : t ∈ V
          · exact Or.inl ⟨t, htV, rfl⟩
          · exfalso
            apply hy
            refine ⟨t, hfr ?_, rfl⟩
            rw [frontier, hV.interior_eq]
            exact ⟨ht, htV⟩
        · exact Or.inr hyc)
      ⟨w, hwU, hwV⟩ ⟨OnePoint.infty, fun h => hinf (subset_closure h), hinfV⟩
    exact hy2 (image_mono subset_closure hy1)
  obtain ⟨u, huU, hu⟩ := hsub ⟨j, hBV hjB, rfl⟩
  rw [← hu]
  exact image_fatou hopen (hUF huU)

end OMA.R_mo_105046_R1
