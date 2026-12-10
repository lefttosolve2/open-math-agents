import OMAStatements.S_mo_49500
import Mathlib

-- Problem: mo-49500
-- Upstream: https://mathoverflow.net/questions/49500
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_49500

open OMA.S_mo_49500
open Set

abbrev topo {X : Type} (T : TopSpace X) : TopologicalSpace X where
  IsOpen := T.IsOpen
  isOpen_univ := T.isOpen_univ
  isOpen_inter := fun _ _ => T.isOpen_inter
  isOpen_sUnion := fun _ => T.isOpen_sUnion

theorem closed_eq {X : Type} (T : TopSpace X) (F : Set X) :
    S_mo_49500.IsClosed T F ↔ @IsClosed X (topo T) F := by
  let : TopologicalSpace X := topo T
  exact ⟨fun h => ⟨h⟩, fun h => h.isOpen_compl⟩

theorem cont_eq {X Y : Type} (T : TopSpace X) (R : TopSpace Y) (f : X → Y) :
    S_mo_49500.Continuous T R f ↔ @Continuous X Y (topo T) (topo R) f := by
  let : TopologicalSpace X := topo T
  let : TopologicalSpace Y := topo R
  exact ⟨fun h => ⟨h⟩, fun h => h.isOpen_preimage⟩

theorem compact_eq {X : Type} (T : TopSpace X) :
    S_mo_49500.IsCompact T ↔ @CompactSpace X (topo T) := by
  classical
  let : TopologicalSpace X := topo T
  constructor
  · intro h
    constructor
    apply isCompact_of_finite_subcover
    intro ι U ho hu
    obtain ⟨L, hL, hc⟩ := h (fun V => ∃ i, U i = V)
      (by rintro V ⟨i, rfl⟩; exact ho i)
      (by
        intro x
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hu (Set.mem_univ x))
        exact ⟨U i, ⟨i, rfl⟩, hi⟩)
    let g : {V // V ∈ L} → ι := fun V => Classical.choose (hL V.1 V.2)
    have hg : ∀ V : {V // V ∈ L}, U (g V) = V.1 :=
      fun V => Classical.choose_spec (hL V.1 V.2)
    let t : Finset ι := (L.toFinset.attach).image (fun V => g ⟨V.1, List.mem_toFinset.mp V.2⟩)
    refine ⟨t, ?_⟩
    intro x _
    obtain ⟨V, hV, hx⟩ := hc x
    apply Set.mem_iUnion.mpr
    refine ⟨g ⟨V,hV⟩, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
    · apply Finset.mem_image.mpr
      exact ⟨⟨V,List.mem_toFinset.mpr hV⟩, by simp, rfl⟩
    · rw [hg]; exact hx
  · intro h C ho hc
    let U : {V // C V} → Set X := Subtype.val
    obtain ⟨t, ht⟩ := h.isCompact_univ.elim_finite_subcover U (fun V => ho V.1 V.2)
      (by
        intro x _
        obtain ⟨V,hV,hx⟩ := hc x
        exact Set.mem_iUnion.mpr ⟨⟨V,hV⟩,hx⟩)
    refine ⟨t.toList.map Subtype.val, ?_, ?_⟩
    · intro V hV
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hV
      exact v.2
    · intro x
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ x))
      obtain ⟨hit, hxi⟩ := Set.mem_iUnion.mp hi
      exact ⟨i.1, List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hit, rfl⟩, hxi⟩

theorem haus_eq {X : Type} (T : TopSpace X) :
    IsHausdorff T ↔ @T2Space X (topo T) := by
  let : TopologicalSpace X := topo T
  rw [t2Space_iff]
  constructor
  · intro h x y hxy
    obtain ⟨U,V,hu,hv,hx,hy,hd⟩ := h x y hxy
    exact ⟨U,V,hu,hv,hx,hy, Set.disjoint_left.mpr (fun z hz hz' => hd z ⟨hz,hz'⟩)⟩
  · intro h x y hxy
    obtain ⟨U,V,hu,hv,hx,hy,hd⟩ := h hxy
    exact ⟨U,V,hu,hv,hx,hy,fun z hz => Set.disjoint_left.mp hd hz.1 hz.2⟩

theorem iter_eq {X : Type} (f : X → X) (n : Nat) (x : X) :
    iter f n x = f^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter, Function.iterate_succ_apply', ih]

theorem iter_mem {X : Type} {f : X → X} {F : Set X}
    (h : IsInvariant f F) {x : X} (hx : F x) (n : Nat) : F (iter f n x) := by
  induction n with
  | zero => exact hx
  | succ n ih => exact h _ ih

theorem iter_add' {X : Type} (f : X → X) (m n : Nat) (x : X) :
    iter f (m+n) x = iter f n (iter f m x) := by
  rw [iter_eq, iter_eq, iter_eq, Nat.add_comm, Function.iterate_add_apply]

theorem orbit_eq {X : Type} (T : TopSpace X) (f : X → X) (x : X) :
    OrbitClosure T f x = @closure X (topo T) (range (fun n => iter f n x)) := by
  let : TopologicalSpace X := topo T
  ext y
  change OrbitClosure T f x y ↔ y ∈ closure _
  rw [mem_closure_iff]
  constructor
  · intro h o ho hy
    obtain ⟨k,hk⟩ := h o ho hy
    exact ⟨_,hk,⟨k,rfl⟩⟩
  · intro h U hU hy
    obtain ⟨z,hz,⟨k,rfl⟩⟩ := h U hU hy
    exact ⟨k,hz⟩

theorem orbit_inv {X : Type} (T : TopSpace X) (f : X → X)
    (hf : S_mo_49500.Continuous T T f) (x : X) : IsInvariant f (OrbitClosure T f x) := by
  let : TopologicalSpace X := topo T
  rw [orbit_eq]
  apply Set.MapsTo.closure _ ((cont_eq T T f).mp hf)
  rintro y ⟨n,rfl⟩
  exact ⟨n+1,rfl⟩

theorem exists_minimal {X : Type} (T : TopSpace X) (f : X → X)
    (hn : Nonempty X) (hc : S_mo_49500.IsCompact T) : ∃ M, IsMinimal T f M := by
  let : TopologicalSpace X := topo T
  let : CompactSpace X := (compact_eq T).mp hc
  let S : Set (Set X) := {F | F.Nonempty ∧ IsClosed F ∧ IsInvariant f F}
  obtain ⟨M,hM⟩ := zorn_superset S (by
    intro c hcS hchain
    by_cases h : c.Nonempty
    · let : Nonempty c := h.to_subtype
      have hd : DirectedOn (· ⊇ ·) c := by
        intro a ha b hb
        rcases hchain.total ha hb with hab | hba
        · exact ⟨a,ha,Subset.rfl,hab⟩
        · exact ⟨b,hb,hba,Subset.rfl⟩
      have hcl : ∀ s ∈ c, IsClosed s := fun s hs => (hcS hs).2.1
      refine ⟨⋂₀ c, ⟨IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        hd (fun s hs => (hcS hs).1) (fun s hs => (hcl s hs).isCompact) hcl,
        isClosed_sInter hcl, ?_⟩, fun s hs => sInter_subset_of_mem hs⟩
      intro x hx
      exact Set.mem_sInter.mpr fun s hs => (hcS hs).2.2 x (Set.mem_sInter.mp hx s hs)
    · refine ⟨univ, ⟨Set.univ_nonempty, isClosed_univ, fun _ _ => trivial⟩, ?_⟩
      intro s hs
      exact (h ⟨s,hs⟩).elim)
  exact ⟨M, hM.prop.1, (closed_eq T M).mpr hM.prop.2.1, hM.prop.2.2,
    fun F hne hcl hin hsub => hM.le_of_le ⟨hne,(closed_eq T F).mp hcl,hin⟩ hsub⟩

theorem min_ap {X : Type} (T : TopSpace X) (f : X → X)
    (hc : S_mo_49500.IsCompact T) (hf : S_mo_49500.Continuous T T f)
    (M : Set X) (hm : IsMinimal T f M) (x : X) (hx : M x) :
    IsAlmostPeriodic T f x := by
  let : TopologicalSpace X := topo T
  let : CompactSpace X := (compact_eq T).mp hc
  have hfc := (cont_eq T T f).mp hf
  have hMc : IsClosed M := (closed_eq T M).mp hm.2.1
  intro U hU hxU
  have cover : M ⊆ ⋃ n : Nat, (fun y => iter f n y) ⁻¹' U := by
    intro y hy
    have hsub : ∀ z, OrbitClosure T f y z → M z := by
      rw [orbit_eq]
      apply closure_minimal _ hMc
      rintro z ⟨n,rfl⟩
      exact iter_mem hm.2.2.1 hy n
    have hycl : OrbitClosure T f y y := fun V _ hyV => ⟨0,hyV⟩
    have hxc : OrbitClosure T f y x :=
      hm.2.2.2 _ ⟨y,hycl⟩ (by apply (closed_eq T _).mpr; rw [orbit_eq]; exact isClosed_closure)
        (orbit_inv T f hf y) hsub x hx
    obtain ⟨k,hk⟩ := hxc U hU hxU
    exact Set.mem_iUnion.mpr ⟨k,hk⟩
  have ho : ∀ n : Nat, IsOpen ((fun y => iter f n y) ⁻¹' U) := by
    intro n
    simp only [iter_eq]
    exact IsOpen.preimage (hfc.iterate n) (hU : IsOpen U)
  obtain ⟨t,ht⟩ := hMc.isCompact.elim_finite_subcover _ ho cover
  refine ⟨t.sup id, fun m => ?_⟩
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (ht (iter_mem hm.2.2.1 hx m))
  obtain ⟨hjt,hjU⟩ := Set.mem_iUnion.mp hj
  exact ⟨j, Finset.le_sup (f := id) hjt, by rw [iter_add']; exact hjU⟩

theorem ap_min {X : Type} (T : TopSpace X) (f : X → X)
    (hc : S_mo_49500.IsCompact T) (hf : S_mo_49500.Continuous T T f)
    (hh : IsHausdorff T) (x : X) (ha : IsAlmostPeriodic T f x) :
    IsMinimal T f (OrbitClosure T f x) := by
  classical
  let : TopologicalSpace X := topo T
  let : CompactSpace X := (compact_eq T).mp hc
  let : T2Space X := (haus_eq T).mp hh
  have hfc := (cont_eq T T f).mp hf
  refine ⟨⟨x, fun U _ hx => ⟨0,hx⟩⟩, ?_, orbit_inv T f hf x, ?_⟩
  · apply (closed_eq T _).mpr; rw [orbit_eq]; exact isClosed_closure
  · intro F hne hcl hin hsub
    obtain ⟨y,hy⟩ := hne
    have hyo := hsub y hy
    have hFx : F x := by
      by_contra hnx
      have hFcl : IsClosed F := (closed_eq T F).mp hcl
      have hU : IsOpen Fᶜ := hFcl.isOpen_compl
      obtain ⟨V,hvo,hxv,hvs⟩ := normal_exists_closure_subset
        (isClosed_singleton (x := x)) hU (by intro z hz; have hz' : z = x := hz; subst z; exact hnx)
      have hxv' : V x := hxv (by simp)
      obtain ⟨N,hN⟩ := ha V hvo hxv'
      let K : Set X := ⋃ j ∈ Finset.range (N+1), (fun z => iter f j z) ⁻¹' closure V
      have hkcl : IsClosed K := isClosed_biUnion_finset fun j _ => by
        simp only [iter_eq]
        exact isClosed_closure.preimage (hfc.iterate j)
      have hks : range (fun n => iter f n x) ⊆ K := by
        rintro z ⟨m,rfl⟩
        obtain ⟨j,hj,hjv⟩ := hN m
        refine Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
        apply subset_closure
        change V (iter f j (iter f m x))
        rwa [← iter_add']
      have hyK : y ∈ K := closure_minimal hks hkcl (by rw [orbit_eq] at hyo; exact hyo)
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hyK
      obtain ⟨_,hjv⟩ := Set.mem_iUnion.mp hj
      exact hvs hjv (iter_mem hin hy j)
    rw [orbit_eq]
    exact closure_minimal (by rintro z ⟨n,rfl⟩; exact iter_mem hin hFx n) ((closed_eq T F).mp hcl)

end OMA.Aux_mo_49500

namespace OMA.Aux_mo_49500
open OMA.S_mo_49500
open Set

def Agree (n : Nat) (x y : CantorPt) : Prop := ∀ i < n, x i = y i

def prefList (x : CantorPt) (n : Nat) : List Bool := List.ofFn (fun i : Fin n => x i)

theorem cyl_agree (x y : CantorPt) (l : List Bool) (hx : Cyl l x) :
    Cyl l y ↔ Agree l.length y x := by
  constructor
  · intro h i hi
    rw [h i hi, hx i hi]
  · intro h i hi
    rw [h i hi, hx i hi]

theorem prefix_cyl (x y : CantorPt) (n : Nat) :
    Cyl (prefList x n) y ↔ Agree n y x := by
  unfold Cyl Agree prefList
  simp only [List.length_ofFn, List.getElem_ofFn]

theorem cantor_open (U : CantorPt → Prop) :
    CantorIsOpen U ↔ ∀ x, U x → ∃ n, ∀ y, Agree n y x → U y := by
  constructor
  · intro h x hx
    obtain ⟨l,hl,hsub⟩ := h x hx
    exact ⟨l.length,fun y hy => hsub y ((cyl_agree x y l hl).mpr hy)⟩
  · intro h x hx
    obtain ⟨n,hn⟩ := h x hx
    exact ⟨prefList x n,(prefix_cyl x x n).mpr (fun _ _ => rfl),
      fun y hy => hn y ((prefix_cyl x y n).mp hy)⟩

theorem cantor_product (U : Set (Nat → Bool)) :
    CantorIsOpen U ↔ IsOpen U := by
  classical
  have h := cantor_open (fun x : CantorPt => U x)
  constructor
  · intro hU
    apply isOpen_pi_iff.mpr
    have h := h.mp hU
    intro x hx
    obtain ⟨n,hn⟩ := h x hx
    refine ⟨Finset.range n, fun i => {x i}, fun i _ => ⟨isOpen_discrete _, by simp⟩, ?_⟩
    intro y hy
    apply hn y
    intro i hi
    exact hy i (Finset.mem_range.mpr hi)
  · intro hU
    apply h.mpr
    intro x hx
    obtain ⟨I,u,hu,hsub⟩ := isOpen_pi_iff.mp hU x hx
    refine ⟨I.sup id + 1, fun y hy => hsub ?_⟩
    intro i hi
    have hle : i ≤ I.sup id := Finset.le_sup (f := id) hi
    rw [hy i (by omega)]
    exact (hu i hi).2

theorem cantor_top_eq : topo cantorTop = (inferInstanceAs (TopologicalSpace (Nat → Bool))) := by
  apply TopologicalSpace.ext
  funext U
  exact propext (cantor_product U)

theorem cantor_compact : S_mo_49500.IsCompact cantorTop := by
  apply (compact_eq cantorTop).mpr
  rw [cantor_top_eq]
  exact inferInstanceAs (CompactSpace (Nat → Bool))

theorem cantor_haus : IsHausdorff cantorTop := by
  apply (haus_eq cantorTop).mpr
  rw [cantor_top_eq]
  exact inferInstanceAs (T2Space (Nat → Bool))

theorem cyl_open (l : List Bool) : cantorTop.IsOpen (Cyl l) := by
  intro x hx
  exact ⟨l,hx,fun _ hy => hy⟩

theorem cantor_second : IsSecondCountable cantorTop := by
  let L : Nat → List Bool := fun n => (Encodable.decode n).getD []
  refine ⟨fun n => Cyl (L n), fun n => cyl_open (L n), ?_⟩
  intro U hU x hx
  obtain ⟨l,hl,hs⟩ := hU x hx
  refine ⟨Encodable.encode l, ?_⟩
  have hL : L (Encodable.encode l) = l := by simp [L, Encodable.encodek]
  change Cyl (L (Encodable.encode l)) x ∧ ∀ y, Cyl (L (Encodable.encode l)) y → U y
  rw [hL]
  exact ⟨hl,hs⟩

theorem cantor_uncountable : ¬ ∃ g : Nat → CantorPt, ∀ x : CantorPt, ∃ n, g n = x := by
  rintro ⟨g,hg⟩
  obtain ⟨n,hn⟩ := hg (fun i => !(g i i))
  have h := congrFun hn n
  cases hg' : g n n <;> simp [hg'] at h

theorem allTrue_agree {x y : CantorPt} {n : Nat} (h : Agree n x y) :
    allTrueBelow x n = allTrueBelow y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [allTrueBelow,allTrueBelow, ih (fun i hi => h i (by omega)),h n (by omega)]

theorem odo_agree {x y : CantorPt} {n : Nat} (h : Agree n x y) :
    Agree n (dyadicOdometer x) (dyadicOdometer y) := by
  intro i hi
  have hi' : Agree i x y := fun j hj => h j (by omega)
  simp only [dyadicOdometer, allTrue_agree hi',h i hi]

theorem odo_cont : S_mo_49500.Continuous cantorTop cantorTop dyadicOdometer := by
  intro U hu
  apply (cantor_open _).mpr
  intro x hx
  obtain ⟨n,hn⟩ := (cantor_open U).mp hu _ hx
  exact ⟨n,fun y hy => hn _ (odo_agree hy)⟩

def tail (x : CantorPt) : CantorPt := fun n => x (n+1)

theorem allTrue_tail (x : CantorPt) (n : Nat) :
    allTrueBelow x (n+1) = (x 0 && allTrueBelow (tail x) n) := by
  induction n with
  | zero => simp [allTrueBelow]
  | succ n ih =>
    change (allTrueBelow x (n+1) && x (n+1)) =
      (x 0 && (allTrueBelow (tail x) n && tail x n))
    rw [ih, Bool.and_assoc]
    rfl

theorem odo_zero (x : CantorPt) : dyadicOdometer x 0 = !x 0 := rfl

theorem odo_tail (x : CantorPt) :
    tail (dyadicOdometer x) = if x 0 then dyadicOdometer (tail x) else tail x := by
  funext n
  change dyadicOdometer x (n+1) = (if x 0 then dyadicOdometer (tail x) else tail x) n
  rw [dyadicOdometer,allTrue_tail]
  cases x 0 <;> simp [dyadicOdometer, tail]

theorem odo_two_zero (x : CantorPt) : dyadicOdometer (dyadicOdometer x) 0 = x 0 := by
  simp [odo_zero]

theorem odo_two_tail (x : CantorPt) :
    tail (dyadicOdometer (dyadicOdometer x)) = dyadicOdometer (tail x) := by
  rw [odo_tail,odo_zero,odo_tail]
  cases x 0 <;> simp

theorem iter_even_zero (k : Nat) (x : CantorPt) :
    iter dyadicOdometer (2*k) x 0 = x 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+2 by omega, iter_add']
    change dyadicOdometer (dyadicOdometer (iter dyadicOdometer (2*k) x)) 0 = _
    rw [odo_two_zero,ih]

theorem iter_even_tail (k : Nat) (x : CantorPt) :
    tail (iter dyadicOdometer (2*k) x) = iter dyadicOdometer k (tail x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+2 by omega, iter_add']
    change tail (dyadicOdometer (dyadicOdometer (iter dyadicOdometer (2*k) x))) = _
    rw [odo_two_tail,ih,iter]

theorem odo_dense_prefix (n : Nat) (x y : CantorPt) :
    ∃ k : Nat, Agree n (iter dyadicOdometer k x) y := by
  induction n generalizing x y with
  | zero => exact ⟨0,fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | succ n ih =>
    let j : Nat := if x 0 = y 0 then 0 else 1
    let z := iter dyadicOdometer j x
    have hz : z 0 = y 0 := by
      dsimp [z,j]
      split
      · assumption
      · rename_i h
        change dyadicOdometer x 0 = y 0
        rw [odo_zero]
        cases hx : x 0 <;> cases hy : y 0 <;> simp_all
    obtain ⟨k,hk⟩ := ih (tail z) (tail y)
    refine ⟨j+2*k, ?_⟩
    rw [iter_add']
    change Agree (n+1) (iter dyadicOdometer (2*k) z) y
    intro i hi
    cases i with
    | zero => rw [iter_even_zero,hz]
    | succ i =>
      have h := hk i (by omega)
      rw [← iter_even_tail] at h
      exact h

theorem odo_aperiodic (x : CantorPt) (k : Nat) (hk : 0 < k) :
    iter dyadicOdometer k x ≠ x := by
  induction k using Nat.strong_induction_on generalizing x with
  | h k ih =>
    intro heq
    have hkmod : k % 2 = 0 := by
      by_contra hn
      have he : k = 2*(k/2)+1 := by omega
      have h := congrFun heq 0
      rw [he, iter_add'] at h
      change dyadicOdometer (iter dyadicOdometer (2*(k/2)) x) 0 = x 0 at h
      rw [odo_zero, iter_even_zero] at h
      cases hx : x 0 <;> simp [hx] at h
    have he : k = 2*(k/2) := by omega
    have h := congrArg tail heq
    rw [he,iter_even_tail] at h
    exact ih (k/2) (by omega) (tail x) (by omega) h

theorem odo_min : IsMinimal cantorTop dyadicOdometer (fun _ => True) := by
  classical
  refine ⟨⟨fun _ => false,trivial⟩, ?_, fun _ _ => trivial, ?_⟩
  · apply (closed_eq cantorTop univ).mpr
    exact @isClosed_univ CantorPt (topo cantorTop)
  · intro F hne hcl hin _ y _
    obtain ⟨x,hx⟩ := hne
    by_contra hy
    obtain ⟨n,hn⟩ := (cantor_open _).mp hcl y hy
    obtain ⟨k,hk⟩ := odo_dense_prefix n x y
    exact hn _ hk (iter_mem hin hx k)

theorem nat_witness : IsHausdorff discreteNatTop ∧ IsSecondCountable discreteNatTop ∧
    S_mo_49500.Continuous discreteNatTop discreteNatTop Nat.succ ∧
    ¬ ∃ M : Nat → Prop, IsMinimal discreteNatTop Nat.succ M := by
  refine ⟨?_,?_,fun _ _ => trivial,?_⟩
  · intro x y h
    exact ⟨fun z => z=x, fun z => z=y, trivial,trivial,rfl,rfl,
      fun z hz => h (hz.1.symm.trans hz.2)⟩
  · exact ⟨fun n x => x=n,fun _ => trivial,fun U _ x hx => ⟨x,rfl,fun y hy => hy ▸ hx⟩⟩
  · rintro ⟨M,hm⟩
    obtain ⟨n,hn⟩ := hm.1
    let F : Nat → Prop := fun m => M m ∧ n < m
    have hF : ∃ x, F x := ⟨n+1,hm.2.2.1 n hn,by omega⟩
    have hi : IsInvariant Nat.succ F := fun m hm' => ⟨hm.2.2.1 m hm'.1,by omega⟩
    exact Nat.lt_irrefl n (hm.2.2.2 F hF trivial hi (fun _ h => h.1) n hn).2

end OMA.Aux_mo_49500

theorem OMA.solution : type_of% @OMA.S_mo_49500.main := by
  open OMA.Aux_mo_49500 in
  refine ⟨?_,?_,?_,cantor_uncountable,cantor_compact,cantor_haus,cantor_second,
    odo_cont,odo_aperiodic,odo_min,nat_witness⟩
  · intro X T f hn hc _ _
    exact exists_minimal T f hn hc
  · intro X T f hc hf
    exact ⟨min_ap T f hc hf, ap_min T f hc hf⟩
  · intro U TU σ u₀ _ _ _ _ X TX f hn hc _ _
    exact exists_minimal TX f hn hc
