import OMAStatements.S_mo_120508

/-!
# A prescribed proximal lift and central-set partitions

Source: https://mathoverflow.net/questions/120508
Credit: @changeMa37

The closure of the forward iterates, in the topology of pointwise convergence,
supplies an idempotent whose value gives the recurrent lift to the colored shift.
-/

open Set Function TopologicalSpace
open OMA.S_mo_120508

namespace OMA.CentralDynamics

private def iterates {X : Type*} (T : X → X) : Set (X → X) :=
  range fun n : ℕ ↦ T^[n]

private def envelope {X : Type*} [TopologicalSpace X] (T : X → X) : Set (X → X) :=
  closure (iterates T)

private theorem iterate_mem {X : Type*} [TopologicalSpace X] (T : X → X) (n : ℕ) :
    T^[n] ∈ envelope T := subset_closure ⟨n, rfl⟩

private theorem continuous_right {X : Type*} [TopologicalSpace X] (g : X → X) :
    Continuous (fun f : X → X ↦ f ∘ g) :=
  continuous_pi fun x ↦ continuous_apply (g x)

private theorem maps_closure {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {A : Set X} {B : Set Y} (hf : Continuous f) (hB : IsClosed B)
    (h : MapsTo f A B) : MapsTo f (closure A) B := by
  intro x hx
  exact (closure_minimal h (hB.preimage hf)) hx

private theorem comp_mem {X : Type*} [TopologicalSpace X] {T : X → X} (hT : Continuous T)
    {f g : X → X} (hf : f ∈ envelope T) (hg : g ∈ envelope T) : f ∘ g ∈ envelope T := by
  have left_iterate (n : ℕ) : (T^[n]) ∘ g ∈ envelope T := by
    refine maps_closure (continuous_pi fun x ↦ (hT.iterate n).comp (continuous_apply x))
      isClosed_closure ?_ hg
    rintro _ ⟨m, rfl⟩
    change (T^[n]) ∘ (T^[m]) ∈ envelope T
    rw [← Function.iterate_add]
    exact iterate_mem T (n + m)
  refine maps_closure (continuous_right g) isClosed_closure ?_ hf
  rintro _ ⟨n, rfl⟩
  exact left_iterate n

private theorem image_closure_of_compact {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hf : Continuous f) (s : Set X) :
    f '' closure s = closure (f '' s) :=
  le_antisymm (image_closure_subset_closure_image hf)
    (closure_minimal (image_mono subset_closure) (hf.isClosedMap _ isClosed_closure))

private theorem orbit_image {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] {S : X → X} {T : Y → Y} {π : X → Y}
    (hπ : Continuous π) (h : Semiconj π S T) (x : X) :
    (fun g : X → X ↦ π (g x)) '' envelope S = orbitClosure T (π x) := by
  have heval : Continuous (fun g : X → X ↦ π (g x)) := hπ.comp (continuous_apply x)
  rw [envelope, image_closure_of_compact heval, orbitClosure]
  congr 1
  ext w
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, (h.iterate_right n x).symm⟩
  · rintro ⟨n, rfl⟩
    exact ⟨S^[n], ⟨n, rfl⟩, h.iterate_right n x⟩

private theorem orbit_image_eval {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (T : X → X) (x : X) : (fun g : X → X ↦ g x) '' envelope T = orbitClosure T x :=
  orbit_image (S := T) (T := T) (π := id) continuous_id (fun _ ↦ rfl) x

private theorem fiber_respected {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {S : X → X} {T : Y → Y} {π : X → Y} (hπ : Continuous π) (h : Semiconj π S T)
    {a : X → X} (ha : a ∈ envelope S) {x y : X} (hxy : π x = π y) : π (a x) = π (a y) := by
  apply closure_minimal ?_ (isClosed_eq (hπ.comp (continuous_apply x))
    (hπ.comp (continuous_apply y))) ha
  rintro _ ⟨n, rfl⟩
  exact (h.iterate_right n x).trans <| (congrArg (T^[n]) hxy).trans (h.iterate_right n y).symm

private theorem minimal_left_ideal {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {S : X → X} (hS : Continuous S) (K : Set (X → X)) (hK : IsClosed K)
    (hKn : K.Nonempty) (hKi : ∀ a ∈ K, ∀ b ∈ envelope S, b ∘ a ∈ K) :
    ∃ I : Set (X → X), IsClosed I ∧ I.Nonempty ∧ I ⊆ K ∧
      ∀ a ∈ I, (fun b ↦ b ∘ a) '' envelope S = I := by
  let candidates : Set (Set (X → X)) :=
    {D | IsClosed D ∧ D.Nonempty ∧ D ⊆ K ∧ ∀ a ∈ D, ∀ b ∈ envelope S, b ∘ a ∈ D}
  have hexists : ∃ D, Minimal (· ∈ candidates) D := by
    refine zorn_superset _ fun c hcs hc ↦ ?_
    obtain rfl | hcn := c.eq_empty_or_nonempty
    · exact ⟨K, ⟨hK, hKn, Subset.rfl, hKi⟩, by simp⟩
    refine ⟨⋂₀ c, ⟨isClosed_sInter fun J hJ ↦ (hcs hJ).1, ?_, ?_, ?_⟩,
      fun J hJ ↦ sInter_subset_of_mem hJ⟩
    · rw [Set.sInter_eq_iInter]
      exact @IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        _ _ _ hcn.coe_sort ((↑) : c → Set (X → X))
        (DirectedOn.directed_val (IsChain.directedOn hc.symm))
        (fun i ↦ (hcs i.prop).2.1) (fun i ↦ (hcs i.prop).1.isCompact)
        (fun i ↦ (hcs i.prop).1)
    · obtain ⟨J, hJ⟩ := hcn
      exact (sInter_subset_of_mem hJ).trans (hcs hJ).2.2.1
    · intro a ha b hb
      exact mem_sInter.mpr fun J hJ ↦ (hcs hJ).2.2.2 a (mem_sInter.mp ha J hJ) b hb
  obtain ⟨I, hI⟩ := hexists
  obtain ⟨hIc, hIn, hIK, hIi⟩ := hI.prop
  refine ⟨I, hIc, hIn, hIK, fun a ha ↦ ?_⟩
  have hsub : (fun b ↦ b ∘ a) '' envelope S ⊆ I := by
    rintro _ ⟨b, hb, rfl⟩
    exact hIi a ha b hb
  apply hI.eq_of_subset _ hsub
  refine ⟨(isClosed_closure.isCompact.image (continuous_right a)).isClosed,
    ⟨_, ⟨_, iterate_mem S 0, rfl⟩⟩, hsub.trans hIK, ?_⟩
  rintro _ ⟨b, hb, rfl⟩ c hc
  exact ⟨c ∘ b, comp_mem hS hc hb, rfl⟩

private theorem recurrent_lift {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    {S : X → X} {T : Y → Y} {π : X → Y} (hS : Continuous S) (hπ : Continuous π)
    (h : Semiconj π S T) (x y : X)
    (hr : uniformlyRecurrent T (π y)) (hp : proximal T (π x) (π y)) :
    ∃ z : X, π z = π y ∧ uniformlyRecurrent S z ∧ proximal S x z ∧ z ∈ orbitClosure S x := by
  let F : (X → X) → Y × Y := fun f ↦ (π (f x), π (f y))
  have hF : Continuous F :=
    (hπ.comp (continuous_apply x)).prodMk (hπ.comp (continuous_apply y))
  have hF_image : F '' envelope S =
      closure (range fun n : ℕ ↦ ((T^[n]) (π x), (T^[n]) (π y))) := by
    rw [envelope, image_closure_of_compact hF]
    congr 1
    ext v
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, Prod.ext (h.iterate_right n x).symm (h.iterate_right n y).symm⟩
    · rintro ⟨n, rfl⟩
      exact ⟨S^[n], ⟨n, rfl⟩, Prod.ext (h.iterate_right n x) (h.iterate_right n y)⟩
  obtain ⟨w, hw⟩ := hp
  rw [← hF_image] at hw
  obtain ⟨p, hpE, hpair⟩ := hw
  have hp_same : π (p x) = π (p y) := by
    exact (congrArg Prod.fst hpair).trans (congrArg Prod.snd hpair).symm
  let K : Set (X → X) := (fun a ↦ a ∘ p) '' envelope S
  have hK : IsClosed K := (isClosed_closure.isCompact.image (continuous_right p)).isClosed
  have hKi : ∀ a ∈ K, ∀ b ∈ envelope S, b ∘ a ∈ K := by
    rintro _ ⟨a, ha, rfl⟩ b hb
    exact ⟨b ∘ a, comp_mem hS hb ha, rfl⟩
  obtain ⟨I, hIc, ⟨a, ha⟩, hIK, hIa⟩ :=
    minimal_left_ideal hS K hK ⟨_, ⟨_, iterate_mem S 0, rfl⟩⟩ hKi
  have hIE : I ⊆ envelope S := by
    intro b hb
    obtain ⟨d, hd, rfl⟩ := hIK hb
    exact comp_mem hS hd hpE
  have hy_mem : π (a y) ∈ orbitClosure T (π y) := by
    rw [← orbit_image hπ h]
    exact ⟨a, hIE ha, rfl⟩
  have hy_back : π y ∈ orbitClosure T (π (a y)) := by
    rw [hr _ hy_mem]
    exact subset_closure ⟨0, rfl⟩
  rw [← orbit_image hπ h] at hy_back
  obtain ⟨b, hb, hb_back⟩ := hy_back
  let J : Set (X → X) := I ∩ {b | π (b y) = π y}
  have hJn : J.Nonempty := by
    refine ⟨b ∘ a, ?_, hb_back⟩
    rw [← hIa a ha]
    exact ⟨b, hb, rfl⟩
  have hJc : IsCompact J :=
    (hIc.inter (isClosed_eq (hπ.comp (continuous_apply y)) continuous_const)).isCompact
  let : Semigroup (X → X) := { mul := Function.comp, mul_assoc := fun _ _ _ ↦ rfl }
  have hJm : ∀ a ∈ J, ∀ b ∈ J, a * b ∈ J := by
    intro s hs t ht
    change s ∘ t ∈ J
    refine ⟨?_, ?_⟩
    · rw [← hIa t ht.1]
      exact ⟨s, hIE hs.1, rfl⟩
    · exact (fiber_respected hπ h (hIE hs.1) ht.2).trans hs.2
  obtain ⟨e, he, heed⟩ := exists_idempotent_in_compact_subsemigroup
    continuous_right J hJn hJc hJm
  change e ∘ e = e at heed
  have he_base : π (e x) = π y := by
    obtain ⟨a', ha', he'⟩ := hIK he.1
    change a' ∘ p = e at he'
    calc
      π (e x) = π (a' (p x)) := by rw [← he']; rfl
      _ = π (a' (p y)) := fiber_respected hπ h ha' hp_same
      _ = π y := (congrArg (fun d : X → X ↦ π (d y)) he').trans he.2
  have horbit (d : X → X) (hd : d ∈ I) :
      orbitClosure S (d x) = (fun g ↦ g x) '' I := by
    rw [← orbit_image_eval S (d x), ← hIa d hd, image_image]
    rfl
  refine ⟨e x, he_base, ?_, ?_, ?_⟩
  · intro z hz
    rw [horbit e he.1] at hz ⊢
    obtain ⟨d, hd, rfl⟩ := hz
    exact horbit d hd
  · refine ⟨e x, ?_⟩
    let G : (X → X) → X × X := fun a' ↦ (a' x, a' (e x))
    have hG : Continuous G := (continuous_apply x).prodMk (continuous_apply (e x))
    have hG_mem : G e ∈ closure (G '' iterates S) :=
      image_closure_subset_closure_image hG ⟨e, hIE he.1, rfl⟩
    change (e x, e (e x)) ∈ _ at hG_mem
    have hed : e (e x) = e x := congrFun heed x
    rw [hed] at hG_mem
    exact closure_mono (by rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨n, rfl⟩) hG_mem
  · rw [← orbit_image_eval]
    exact ⟨e, hIE he.1, rfl⟩

private theorem positive_orbit_mem {X : Type*} [TopologicalSpace X] [T2Space X] {T : X → X}
    {x z : X} (hz : z ∈ orbitClosure T x) (hr : uniformlyRecurrent T z) :
    z ∈ closure (range fun n : ℕ ↦ (T^[n + 1]) x) := by
  by_cases heq : x = z
  · subst x
    have ht : T z ∈ orbitClosure T z := subset_closure ⟨1, rfl⟩
    have hzz : z ∈ orbitClosure T (T z) := by
      rw [hr _ ht]
      exact subset_closure ⟨0, rfl⟩
    simpa only [orbitClosure, iterate_succ_apply] using hzz
  · let C := closure (range fun n : ℕ ↦ (T^[n + 1]) x)
    have hc : IsClosed (insert x C) := by
      rw [Set.insert_eq]
      exact isClosed_singleton.union isClosed_closure
    have hsub : range (fun n : ℕ ↦ (T^[n]) x) ⊆ insert x C := by
      rintro _ ⟨n, rfl⟩
      cases n with
      | zero => exact mem_insert _ _
      | succ n => exact mem_insert_of_mem _ (subset_closure ⟨n, rfl⟩)
    have hz' := closure_minimal hsub hc hz
    exact (mem_insert_iff.mp hz').resolve_left (Ne.symm heq)

theorem partition : type_of% @OMA.S_mo_120508.main := by
  classical
  intro q S B hc hcover _
  obtain ⟨X, top, hcompact, hmetrizable, T, x, y, U, hT, hy, hp, hU, hyU, hS⟩ := hc
  let : TopologicalSpace X := top
  let : CompactSpace X := hcompact
  let : MetrizableSpace X := hmetrizable
  let Ω := ℕ → Fin (q + 1)
  let ξ (n : ℕ) : Fin (q + 1) :=
    if h : ∃ i : Fin q, n ∈ B i then (Classical.choose h).succ else 0
  let T' : X × Ω → X × Ω := fun z ↦ (T z.1, fun i ↦ z.2 (i + 1))
  have hT' : Continuous T' :=
    (hT.comp continuous_fst).prodMk
      (continuous_pi fun i ↦ (continuous_apply (i + 1)).comp continuous_snd)
  have hf : Semiconj (Prod.fst : X × Ω → X) T' T := fun _ ↦ rfl
  obtain ⟨w, hw, hrec, hprox, horbit⟩ :=
    recurrent_lift hT' continuous_fst hf (x, ξ) (y, ξ) hy hp
  let V : Set (X × Ω) := U ×ˢ {s | s 0 = w.2 0}
  have hCyl : IsOpen {s : Ω | s 0 = w.2 0} := by
    change IsOpen ((fun s : Ω ↦ s 0) ⁻¹' ({w.2 0} : Set (Fin (q + 1))))
    exact (isOpen_discrete _).preimage (continuous_apply 0)
  have hV : IsOpen V := hU.prod hCyl
  have hwV : w ∈ V := by
    refine ⟨?_, rfl⟩
    rw [show w.1 = y from hw]
    exact hyU
  have color_iter (n j : ℕ) : ((T'^[n]) (x, ξ)).2 j = ξ (j + n) := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih =>
        rw [iterate_succ_apply']
        change ((T'^[n]) (x, ξ)).2 (j + 1) = ξ (j + (n + 1))
        rw [ih]
        congr 1
        omega
  have hpos := positive_orbit_mem horbit hrec
  obtain ⟨_, htime, ⟨n, rfl⟩⟩ := mem_closure_iff.mp hpos _ hV hwV
  have hnU : (T^[n + 1]) x ∈ U := by
    rw [← hf.iterate_right (n + 1) (x, ξ)]
    exact htime.1
  have hnS : n + 1 ∈ S := by rw [hS]; exact ⟨Nat.succ_pos _, hnU⟩
  have hnB : ∃ i : Fin q, n + 1 ∈ B i := by
    rw [← hcover] at hnS
    exact mem_iUnion.mp hnS
  let i := Classical.choose hnB
  have hcolor : w.2 0 = i.succ := by
    have hh := htime.2
    change ((T'^[n+1]) (x, ξ)).2 0 = w.2 0 at hh
    rw [color_iter, zero_add] at hh
    exact hh.symm.trans (by simp [ξ, hnB, i])
  let A := {m | 0 < m ∧ (T'^[m]) (x, ξ) ∈ V}
  refine ⟨i, A, ?_, ?_⟩
  · intro m hm
    have hh : ξ m = i.succ := by
      have ht : ((T'^[m]) (x, ξ)).2 0 = w.2 0 := hm.2.2
      rwa [color_iter, zero_add, hcolor] at ht
    by_cases hmB : ∃ j : Fin q, m ∈ B j
    · have he : (Classical.choose hmB).succ = i.succ := by simpa [ξ, hmB] using hh
      rw [← Fin.succ_inj.mp he]
      exact Classical.choose_spec hmB
    · have he : (0 : Fin (q + 1)) = i.succ := by simpa [ξ, hmB] using hh
      exact (Fin.succ_ne_zero i he.symm).elim
  · exact ⟨X × Ω, inferInstance, inferInstance, inferInstance, T', (x, ξ), w, V,
      hT', hrec, hprox, hV, hwV, rfl⟩

end OMA.CentralDynamics

theorem OMA.solution : type_of% @OMA.S_mo_120508.main := OMA.CentralDynamics.partition
