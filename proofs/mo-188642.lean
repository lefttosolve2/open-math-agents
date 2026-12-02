import OMAStatements.S_mo_188642
import Mathlib

namespace OMAProof
open Set

theorem cont_union {Z : Type*} [TopologicalSpace Z] {f : Z → ℝ} {s t : Set Z}
    (hs : IsClosed s) (ht : IsClosed t)
    (h1 : ContinuousOn f s) (h2 : ContinuousOn f t) : ContinuousOn f (s ∪ t) := by
  rw [continuousOn_iff_isClosed] at h1 h2 ⊢
  intro c hc
  obtain ⟨u1, hu1, e1⟩ := h1 c hc
  obtain ⟨u2, hu2, e2⟩ := h2 c hc
  refine ⟨(u1 ∩ s) ∪ (u2 ∩ t), (hu1.inter hs).union (hu2.inter ht), ?_⟩
  ext x
  have a1 := Set.ext_iff.mp e1 x
  have a2 := Set.ext_iff.mp e2 x
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_preimage] at a1 a2 ⊢
  tauto

theorem ext_step {X : Type*} [TopologicalSpace X] {Z : Type*} [TopologicalSpace Z]
    [CompactSpace Z] [T2Space Z] (ι : Z → X) (hι : Continuous ι) (hinj : Function.Injective ι)
    (A B : Set X) (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (h : X → ℝ) (h0 : ∀ x ∈ A, h x = 0) (h1 : ∀ x ∈ B, h x = 1)
    (S : Set Z) (hS : IsClosed S) (hc : ContinuousOn (h ∘ ι) S) :
    ∃ h' : X → ℝ, (∀ x ∈ A, h' x = 0) ∧ (∀ x ∈ B, h' x = 1) ∧ Continuous (h' ∘ ι) ∧
      ∀ y ∈ S, h' (ι y) = h (ι y) := by
  classical
  have hA' : IsClosed (ι ⁻¹' A) := hA.preimage hι
  have hB' : IsClosed (ι ⁻¹' B) := hB.preimage hι
  have hC : IsClosed (S ∪ (ι ⁻¹' A ∪ ι ⁻¹' B)) := hS.union (hA'.union hB')
  have hcC : ContinuousOn (h ∘ ι) (S ∪ (ι ⁻¹' A ∪ ι ⁻¹' B)) := by
    refine cont_union hS (hA'.union hB') hc ?_
    refine cont_union hA' hB' ?_ ?_
    · exact (continuousOn_const (c := (0:ℝ))).congr (fun y hy => h0 _ hy)
    · exact (continuousOn_const (c := (1:ℝ))).congr (fun y hy => h1 _ hy)
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq hC ⟨_, hcC.restrict⟩
  have hFe : ∀ y ∈ S ∪ (ι ⁻¹' A ∪ ι ⁻¹' B), F y = h (ι y) := fun y hy => by
    have := congrArg (fun φ : C(↥(S ∪ (ι ⁻¹' A ∪ ι ⁻¹' B)), ℝ) => φ ⟨y, hy⟩) hF
    simpa using this
  let h' : X → ℝ := fun x => if x ∈ A then 0 else if x ∈ B then 1 else
    if hx : ∃ y, ι y = x then F hx.choose else 0
  have key : ∀ y, h' (ι y) = F y := by
    intro y
    by_cases ha : ι y ∈ A
    · simp only [h', if_pos ha]; rw [hFe y (Or.inr (Or.inl ha)), h0 _ ha]
    by_cases hb : ι y ∈ B
    · simp only [h', if_neg ha, if_pos hb]; rw [hFe y (Or.inr (Or.inr hb)), h1 _ hb]
    have hx : ∃ y', ι y' = ι y := ⟨y, rfl⟩
    simp only [h', if_neg ha, if_neg hb, dif_pos hx]
    rw [hinj hx.choose_spec]
  refine ⟨h', fun x hx => by simp [h', hx], fun x hx => ?_, ?_, fun y hy => ?_⟩
  · have : x ∉ A := fun h => Set.disjoint_left.mp hAB h hx
    simp [h', this, hx]
  · have : h' ∘ ι = F := funext key
    rw [this]; exact F.continuous
  · rw [key y, hFe y (Or.inl hy)]

end OMAProof

open OMAProof in
theorem OMA.solution : type_of% @OMA.S_mo_188642.main := by
  intro X _ Y _ _ _ g ι hg hι hgι hinj hcov hfin
  classical
  have hgz : ∀ n z, ι (n + 1) (g n z) = ι n z := fun n z => congrFun (hgι n) z
  have hclosed : ∀ s : Set X, (∀ n, IsClosed (ι n ⁻¹' s)) → IsClosed s := fun s h => by
    rw [← isOpen_compl_iff]
    exact hfin _ fun n => by rw [Set.preimage_compl]; exact (h n).isOpen_compl
  have hT1 : T1Space X := ⟨fun x => hclosed _ fun n => Set.Subsingleton.isClosed
    (fun a ha b hb => hinj n (by
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at ha hb; rw [ha, hb]))⟩
  have hx : ∀ x, ∃ n, x ∈ Set.range (ι n) := fun x => by
    have : x ∈ ⋃ n, Set.range (ι n) := by rw [hcov]; trivial
    simpa using this
  have rng : ∀ n m, n ≤ m → ∀ z, ∃ w, ι m w = ι n z := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact fun z => ⟨z, rfl⟩
    | succ m _ ih =>
      intro z
      obtain ⟨w, hw⟩ := ih z
      exact ⟨g m w, by rw [hgz]; exact hw⟩
  have hNormal : NormalSpace X := by
    refine ⟨fun A B hA hB hAB => ?_⟩
    let Q : ∀ n, (X → ℝ) → Prop := fun n h =>
      (∀ x ∈ A, h x = 0) ∧ (∀ x ∈ B, h x = 1) ∧ Continuous (h ∘ ι n)
    have base : ∃ h, Q 0 h := by
      obtain ⟨h', a, b, c, -⟩ := ext_step (ι 0) (hι 0) (hinj 0) A B hA hB hAB
        (fun x => if x ∈ B then 1 else 0)
        (fun x hx => by
          have : x ∉ B := fun h => Set.disjoint_left.mp hAB hx h
          simp [this])
        (fun x hx => by simp [hx]) ∅ isClosed_empty (continuousOn_empty _)
      exact ⟨h', a, b, c⟩
    have step : ∀ n (h : X → ℝ), ∃ h', Q n h → Q (n+1) h' ∧ ∀ z, h' (ι n z) = h (ι n z) := by
      intro n h
      by_cases hq : Q n h
      · obtain ⟨q0, q1, q2⟩ := hq
        have hcont : ContinuousOn (h ∘ ι (n+1)) (Set.range (g n)) := by
          rw [continuousOn_iff_isClosed]
          intro t ht
          refine ⟨g n '' ((h ∘ ι n) ⁻¹' t), ((ht.preimage q2).isCompact.image (hg n)).isClosed, ?_⟩
          ext y; constructor
          · rintro ⟨hy, z, rfl⟩
            refine ⟨⟨z, ?_, rfl⟩, z, rfl⟩
            simpa [Set.mem_preimage, hgz] using hy
          · rintro ⟨⟨z, hz, rfl⟩, -⟩
            refine ⟨?_, z, rfl⟩
            simpa [Set.mem_preimage, hgz] using hz
        obtain ⟨h', a, b, c, d⟩ := ext_step (ι (n+1)) (hι (n+1)) (hinj (n+1)) A B hA hB hAB
          h q0 q1 _ (isCompact_range (hg n)).isClosed hcont
        exact ⟨h', fun _ => ⟨⟨a, b, c⟩, fun z => by rw [← hgz]; exact d _ ⟨z, rfl⟩⟩⟩
      · exact ⟨h, fun hq' => absurd hq' hq⟩
    choose st hst using step
    obtain ⟨h₀, hh₀⟩ := base
    let seq : ℕ → X → ℝ := fun n => Nat.rec h₀ (fun n h => st n h) n
    have hQ : ∀ n, Q n (seq n) := by
      intro n
      induction n with
      | zero => exact hh₀
      | succ n ih => exact (hst n (seq n) ih).1
    have mono : ∀ n m, n ≤ m → ∀ z, seq m (ι n z) = seq n (ι n z) := by
      intro n m hnm
      induction m, hnm using Nat.le_induction with
      | base => exact fun z => rfl
      | succ m hm ih =>
        intro z
        obtain ⟨w, hw⟩ := rng n m hm z
        have e1 : seq (m+1) (ι m w) = seq m (ι m w) := (hst m (seq m) (hQ m)).2 w
        rw [← hw, e1, hw, ih]
    let f : X → ℝ := fun x => seq (hx x).choose x
    have key : ∀ n z, f (ι n z) = seq n (ι n z) := by
      intro n z
      have hk0 := (hx (ι n z)).choose_spec
      show seq (hx (ι n z)).choose (ι n z) = _
      generalize (hx (ι n z)).choose = k at hk0 ⊢
      obtain ⟨w, hw⟩ := hk0
      rcases le_total k n with hk | hk
      · rw [← hw, mono _ _ hk w]
      · rw [mono _ _ hk z]
    have hf : Continuous f := continuous_def.2 fun s hs => hfin _ fun n => by
      have : ι n ⁻¹' (f ⁻¹' s) = (seq n ∘ ι n) ⁻¹' s := by
        ext z; simp [key]
      rw [this]; exact hs.preimage (hQ n).2.2
    refine ⟨f ⁻¹' Set.Iio (1/2), f ⁻¹' Set.Ioi (1/2), isOpen_Iio.preimage hf,
      isOpen_Ioi.preimage hf, fun x hxA => ?_, fun x hxB => ?_, ?_⟩
    · obtain ⟨n, z, rfl⟩ := hx x
      simp only [Set.mem_preimage, Set.mem_Iio, key, (hQ n).1 _ hxA]; norm_num
    · obtain ⟨n, z, rfl⟩ := hx x
      simp only [Set.mem_preimage, Set.mem_Ioi, key, (hQ n).2.1 _ hxB]; norm_num
    · exact Set.disjoint_left.2 fun x h1 h2 => by
        simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi] at h1 h2; linarith
  have hT4 : T4Space X := { toT1Space := hT1, toNormalSpace := hNormal }
  have hPC : ParacompactSpace X := by
    refine ⟨fun α s hs hsc => ?_⟩
    have hp : ∀ p : X, ∃ a, p ∈ s a := fun p => by
      have : p ∈ ⋃ a, s a := by rw [hsc]; trivial
      simpa using this
    choose a ha using hp
    have hO : ∀ p : X, ∃ O, IsOpen O ∧ p ∈ O ∧ closure O ⊆ s (a p) := fun p => by
      obtain ⟨u, hu, h1, h2⟩ := normal_exists_closure_subset isClosed_singleton (hs (a p))
        (Set.singleton_subset_iff.2 (ha p))
      exact ⟨u, hu, h1 rfl, h2⟩
    choose O hOo hpO hOc using hO
    have hT : ∀ n, ∃ T : Finset X, Set.range (ι n) ⊆ ⋃ x ∈ T, O x := fun n =>
      (isCompact_range (hι n)).elim_finite_subcover O hOo
        (fun p _ => Set.mem_iUnion.2 ⟨p, hpO p⟩)
    choose T hT using hT
    have hcO : ∀ p, ∃ m, ∃ x ∈ T m, p ∈ O x := fun p => by
      obtain ⟨m, z, rfl⟩ := hx p
      have := hT m ⟨z, rfl⟩
      simp only [Set.mem_iUnion] at this
      obtain ⟨x, hxT, hp⟩ := this
      exact ⟨m, x, hxT, hp⟩
    rcases isEmpty_or_nonempty X with hX | hX
    · exact ⟨PEmpty, fun b => b.elim, fun b => b.elim, Set.eq_univ_of_forall fun p => isEmptyElim p,
        fun p => isEmptyElim p, fun b => b.elim⟩
    obtain ⟨p0⟩ := hX
    have hrne : (⋃ n, ((T n : Set X))).Nonempty := by
      obtain ⟨m, x, hxT, -⟩ := hcO p0
      exact ⟨x, Set.mem_iUnion.2 ⟨m, hxT⟩⟩
    obtain ⟨f, hf⟩ := (Set.countable_iUnion fun n => (T n).countable_toSet).exists_eq_range hrne
    have hcov' : ∀ p, ∃ n, p ∈ O (f n) := fun p => by
      obtain ⟨m, x, hxT, hp⟩ := hcO p
      have : x ∈ Set.range f := hf ▸ Set.mem_iUnion.2 ⟨m, hxT⟩
      obtain ⟨n, rfl⟩ := this
      exact ⟨n, hp⟩
    let W : ℕ → Set X := fun n => s (a (f n)) \ ⋃ k ∈ Finset.range n, closure (O (f k))
    refine ⟨ULift ℕ, fun i => W i.down,
      fun i => (hs _).sdiff (isClosed_biUnion_finset fun k _ => isClosed_closure), ?_, ?_,
      fun i => ⟨a (f i.down), Set.diff_subset⟩⟩
    · refine Set.eq_univ_of_forall fun p => ?_
      have hex : ∃ n, p ∈ closure (O (f n)) := (hcov' p).imp fun n h => subset_closure h
      refine Set.mem_iUnion.2 ⟨ULift.up (Nat.find hex), hOc _ (Nat.find_spec hex), ?_⟩
      simp only [Set.mem_iUnion, Finset.mem_range, not_exists]
      intro k hk
      exact Nat.find_min hex hk
    · intro p
      obtain ⟨n, hn⟩ := hcov' p
      refine ⟨O (f n), (hOo _).mem_nhds hn, ?_⟩
      refine ((Set.finite_Iic n).preimage ULift.down_injective.injOn).subset ?_
      rintro i ⟨q, hq1, hq2⟩
      simp only [Set.mem_preimage, Set.mem_Iic]
      by_contra hlt
      push_neg at hlt
      exact hq1.2 (Set.mem_iUnion₂.2 ⟨n, Finset.mem_range.2 hlt, subset_closure hq2⟩)
  refine ⟨inferInstance, hNormal, hPC, fun κ U hU hUc => ?_⟩
  exact PartitionOfUnity.exists_isSubordinate isClosed_univ U hU (by rw [hUc])
