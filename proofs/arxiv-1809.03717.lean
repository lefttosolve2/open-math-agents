import OMAStatements.S_arxiv_1809_03717
import Mathlib

open Set Function OMA.S_arxiv_1809_03717

private def orbitClosure {T : Type*} [TopologicalSpace T] (f : T → T) (x : T) :=
  closure (range fun n : ℕ => f^[n] x)

private lemma orbit_self {T : Type*} [TopologicalSpace T] (f : T → T) (x : T) :
    x ∈ orbitClosure f x := subset_closure ⟨0,rfl⟩

private lemma orbit_stable {T : Type*} [TopologicalSpace T] {f : T → T}
    (hf : Continuous f) (x : T) : MapsTo f (orbitClosure f x) (orbitClosure f x) := by
  apply MapsTo.closure _ hf
  rintro _ ⟨n,rfl⟩
  exact ⟨n+1, iterate_succ_apply' f n x⟩

private lemma orbit_subset {T : Type*} [TopologicalSpace T] {f : T → T}
    {K : Set T} (hc : IsClosed K) (hm : MapsTo f K K) {x} (hx : x ∈ K) :
    orbitClosure f x ⊆ K := by
  apply closure_minimal _ hc
  rintro _ ⟨n,rfl⟩
  exact hm.iterate n hx

/-- Intersections of decreasing chains provide the lower bounds needed for
a minimal nonempty closed forward-invariant set. -/
private lemma minimal_system {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {f : T → T} {S : Set T} (hne : S.Nonempty) (hc : IsClosed S) (hm : MapsTo f S S) :
    ∃ K ⊆ S, K.Nonempty ∧ IsClosed K ∧ MapsTo f K K ∧
      ∀ L ⊆ K, L.Nonempty → IsClosed L → MapsTo f L L → L = K := by
  let family : Set (Set T) := {L | L.Nonempty ∧ IsClosed L ∧ MapsTo f L L}
  have hchain (c : Set (Set T)) (h : c ⊆ family) (chain : IsChain (· ⊆ ·) c)
      (ne : c.Nonempty) : ∃ L ∈ family, ∀ U ∈ c, L ⊆ U := by
    let : Nonempty c := ⟨⟨ne.choose,ne.choose_spec⟩⟩
    let K := ⋂ U : c, U.val
    have sub (U : c) : K ⊆ U.val := iInter_subset _ U
    refine ⟨K, ⟨?_,isClosed_iInter (fun U => (h U.property).2.1),?_⟩,
      fun U hU => sub ⟨U,hU⟩⟩
    · apply IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      · intro i j
        rcases chain.total i.property j.property with hij|hji
        · exact ⟨i,Subset.rfl,hij⟩
        · exact ⟨j,hji,Subset.rfl⟩
      · exact fun U => (h U.property).1
      · exact fun U => (h U.property).2.1.isCompact
      · exact fun U => (h U.property).2.1
    · intro x hx
      exact mem_iInter.mpr fun U => (h U.property).2.2 (sub U hx)
  obtain ⟨K, hKS, hK⟩ := zorn_superset_nonempty family hchain S ⟨hne,hc,hm⟩
  exact ⟨K,hKS,hK.prop.1,hK.prop.2.1,hK.prop.2.2,
    fun L hL hn hc' hm' => hK.eq_of_le ⟨hn,hc',hm'⟩ hL⟩

/-- In a countable compact minimal system, some singleton is open by Baire.
Every forward orbit hits it, including the orbit that starts just after it. -/
private lemma countable_periodic {T : Type*} [TopologicalSpace T] [CompactSpace T]
    [T2Space T] {f : T → T} (hf : Injective f) {K : Set T}
    (hc : IsClosed K) (hm : MapsTo f K K)
    (hd : ∀ x ∈ K, orbitClosure f x = K) {x : T} (hx : x ∈ K)
    [Countable K] : ∃ n : ℕ, 0 < n ∧ f^[n] x = x := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc.isCompact
  let : Nonempty K := ⟨⟨x,hx⟩⟩
  obtain ⟨u, v, hv⟩ := nonempty_interior_of_iUnion_of_closed
    (fun i : K => isClosed_singleton (x := i)) (by ext; simp)
  have hvu : v = u := (show v ∈ ({u} : Set K) from interior_subset hv)
  subst v
  have hopen : IsOpen ({u} : Set K) := by
    rw [← interior_eq_iff_isOpen]
    exact Subset.antisymm interior_subset (singleton_subset_iff.mpr hv)
  obtain ⟨U,hU,hpre⟩ := isOpen_induced_iff.mp hopen
  have huU : u.val ∈ U := show u ∈ Subtype.val ⁻¹' U by rw [hpre]; exact mem_singleton _
  have hits (a : T) (ha : a ∈ K) : ∃ n : ℕ, f^[n] a = u.val := by
    have hu : u.val ∈ orbitClosure f a := by rw [hd a ha]; exact u.property
    obtain ⟨z,hzU,n,rfl⟩ := mem_closure_iff.mp hu U hU huU
    let w : K := ⟨f^[n] a, hm.iterate n ha⟩
    have hw : w ∈ Subtype.val ⁻¹' U := hzU
    rw [hpre] at hw
    exact ⟨n,congrArg Subtype.val (show w = u from hw)⟩
  obtain ⟨n,hn⟩ := hits x hx
  obtain ⟨k,hk⟩ := hits (f u.val) (hm u.property)
  refine ⟨k+1,by omega, hf.iterate n ?_⟩
  rw [← iterate_add_apply, Nat.add_comm, iterate_add_apply, hn, iterate_succ_apply, hk]

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_03717.main := by
  intro d A B _ _ _ _ _ _ X Y hXc hYc hX hY φ hφ onto commute v y hy
  let : CompactSpace X := isCompact_iff_compactSpace.mp hXc.isCompact
  let f := shiftOn X hX v
  let g := shiftOn Y hY v
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    exact continuous_pi fun p => (continuous_apply (p+v)).comp (continuous_subtype_val (p := (· ∈ X)))
  have hg : Continuous g := by
    apply Continuous.subtype_mk
    exact continuous_pi fun p => (continuous_apply (p+v)).comp (continuous_subtype_val (p := (· ∈ Y)))
  have hinj : Injective f := by
    intro x z he
    apply Subtype.ext
    funext p
    have eq := congrFun (congrArg Subtype.val he) (p-v)
    simpa [f,shiftOn,shift] using eq
  let S := φ ⁻¹' orbitClosure g y
  obtain ⟨a,ha⟩ := onto y
  have haS : a ∈ S := by change φ a ∈ orbitClosure g y; rw [ha]; exact orbit_self g y
  have hS : MapsTo f S S := by
    intro x hx
    change φ (f x) ∈ orbitClosure g y
    rw [commute v x]
    exact orbit_stable hg y hx
  obtain ⟨K,hKS,hne,hc,hm,hmin⟩ := minimal_system ⟨a,haS⟩
    (isClosed_closure.preimage hφ) hS
  have hd (x) (hx : x ∈ K) : orbitClosure f x = K :=
    hmin _ (orbit_subset hc hm hx) ⟨x,orbit_self f x⟩ isClosed_closure (orbit_stable hf x)
  have him : MapsTo g (φ '' K) (φ '' K) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨f x,hm hx,commute v x⟩
  obtain ⟨z,hz⟩ := hne
  have hsub := orbit_subset (hc.isCompact.image hφ).isClosed him
    (mem_image_of_mem φ hz)
  have heq : orbitClosure g (φ z) = orbitClosure g y := hy _ (hKS hz)
  rw [heq] at hsub
  obtain ⟨x,hx,hφx⟩ := hsub (orbit_self g y)
  refine ⟨x,hφx,?_,?_⟩
  · intro w hw
    change w ∈ orbitClosure f x at hw
    rw [hd x hx] at hw
    exact (hd w hw).trans (hd x hx).symm
  · intro hcount
    let : Countable X := hcount.to_subtype
    exact countable_periodic hinj hc hm hd hx
