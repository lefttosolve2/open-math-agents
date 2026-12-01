import OMAStatements.S_mo_42084

namespace OMA

open S_mo_42084

open Finset

open Function

private abbrev CommutingPairs (α : Type*) :=
  {fg : (α → α) × (α → α) // Function.Commute fg.2 fg.1}

private abbrev CommutingWith {α : Type*} (f : α → α) :=
  {g : α → α // Function.Commute g f}

private theorem card_sum_fibers {X Y : Type*} [Finite X] [Fintype Y] (q : X → Y) :
    Nat.card X = ∑ y : Y, Nat.card {x : X // q x = y} := by
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv q).symm, Nat.card_sigma]

private noncomputable def shortestPeriod {α : Type*} (f : α → α) : ℕ :=
  sInf {j : ℕ | 0 < j ∧ ∃ x, IsPeriodicPt f j x}

private def shortestPoints {α : Type*} (f : α → α) : Set α :=
  {x | IsPeriodicPt f (shortestPeriod f) x}

private def hasIsolatedCycle {α : Type*} (f : α → α) : Prop :=
  ∃ x ∈ shortestPoints f, ∀ (y : α) (i : ℕ), f^[i] y = x → y ∈ shortestPoints f

private theorem shortestPeriod_spec {α : Type*} [Finite α] [Nonempty α] (f : α → α) :
    0 < shortestPeriod f ∧ (shortestPoints f).Nonempty := by
  change shortestPeriod f ∈ {j : ℕ | 0 < j ∧ ∃ x, IsPeriodicPt f j x}
  apply Nat.sInf_mem
  let x : α := Classical.choice inferInstance
  obtain ⟨i, j, hne, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => f^[i] x)
  change f^[i] x = f^[j] x at h
  wlog hij : i < j generalizing i j
  · exact this j i hne.symm h.symm (by omega)
  refine ⟨j - i, Nat.sub_pos_of_lt hij, f^[i] x, ?_⟩
  change f^[j - i] (f^[i] x) = f^[i] x
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le, ← h]

private theorem shortestPoint_period {α : Type*} [Finite α] [Nonempty α] {f : α → α} {x : α}
    (hx : x ∈ shortestPoints f) : minimalPeriod f x = shortestPeriod f := by
  have h : IsPeriodicPt f (shortestPeriod f) x := hx
  have hp := (shortestPeriod_spec f).1
  exact (h.minimalPeriod_le hp).antisymm (Nat.sInf_le
    ⟨h.minimalPeriod_pos hp, x, isPeriodicPt_minimalPeriod f x⟩)

private def forwardOrbit {α : Type*} (f : α → α) (x : α) : Set α :=
  Set.range fun i : ℕ => f^[i] x

private theorem reaches_back {α : Type*} [Finite α] [Nonempty α] {f : α → α} {x y : α}
    (hx : x ∈ shortestPoints f) (hy : y ∈ forwardOrbit f x) :
    x ∈ forwardOrbit f y := by
  obtain ⟨i, rfl⟩ := hy
  have hp : 0 < minimalPeriod f x := by rw [shortestPoint_period hx]; exact (shortestPeriod_spec f).1
  refine ⟨minimalPeriod f x - i % minimalPeriod f x, ?_⟩
  change f^[minimalPeriod f x - i % minimalPeriod f x] (f^[i] x) = x
  rw [← (iterate_mod_minimalPeriod_eq (f := f) (x := x) (n := i)),
    ← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.mod_lt i hp).le, iterate_minimalPeriod]

private theorem iterate_eq_of_shortest_points {α : Type*} [Finite α] [Nonempty α]
    {f : α → α} {x y : α} (hx : x ∈ shortestPoints f) (hy : y ∈ shortestPoints f)
    {i j : ℕ} (h : f^[i] x = f^[j] x) : f^[i] y = f^[j] y := by
  have he := (shortestPoint_period hx).trans (shortestPoint_period hy).symm
  have hp : 0 < minimalPeriod f x := by rw [shortestPoint_period hx]; exact (shortestPeriod_spec f).1
  have hmod : i % minimalPeriod f x = j % minimalPeriod f x := by
    apply (iterate_eq_iterate_iff_of_lt_minimalPeriod (Nat.mod_lt i hp) (Nat.mod_lt j hp)).mp
    rwa [iterate_mod_minimalPeriod_eq, iterate_mod_minimalPeriod_eq]
  calc
    f^[i] y = f^[i % minimalPeriod f y] y := iterate_mod_minimalPeriod_eq.symm
    _ = f^[j % minimalPeriod f y] y := by rw [← he, hmod]
    _ = f^[j] y := iterate_mod_minimalPeriod_eq

private theorem isolated_orbit_iff {α : Type*} [Finite α] [Nonempty α] {f : α → α} {x : α}
    (hx : x ∈ shortestPoints f)
    (hclean : ∀ (y : α) (i : ℕ), f^[i] y = x → y ∈ shortestPoints f) (y : α) :
    f y ∈ forwardOrbit f x ↔ y ∈ forwardOrbit f x := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := reaches_back hx h
    have hy := hclean y (i + 1) (by rwa [Function.iterate_succ_apply])
    have hfy : f y ∈ forwardOrbit f y := ⟨1, by simp⟩
    obtain ⟨j, hj⟩ := reaches_back hy hfy
    obtain ⟨k, hk⟩ := h
    refine ⟨j + k, ?_⟩
    change f^[j + k] x = y
    change f^[k] x = f y at hk
    rw [Function.iterate_add_apply, hk]
    exact hj
  · rintro ⟨i, rfl⟩
    exact ⟨i + 1, Function.iterate_succ_apply' f i x⟩

private noncomputable def replaceOnCycle {α : Type*} (f g : α → α) (x w : α) (z : α) : α := by
  classical
  exact if h : z ∈ forwardOrbit f x then f^[Classical.choose h] w else g z

private theorem replace_iterate {α : Type*} [Finite α] [Nonempty α] {f g : α → α} {x w : α}
    (hx : x ∈ shortestPoints f) (hw : w ∈ shortestPoints f) (i : ℕ) :
    replaceOnCycle f g x w (f^[i] x) = f^[i] w := by
  classical
  have hi : f^[i] x ∈ forwardOrbit f x := ⟨i, rfl⟩
  rw [replaceOnCycle, dif_pos hi]
  exact iterate_eq_of_shortest_points hx hw (Classical.choose_spec hi)

private theorem replace_commutes {α : Type*} [Finite α] [Nonempty α] {f g : α → α} {x w : α}
    (hx : x ∈ shortestPoints f) (hw : w ∈ shortestPoints f)
    (hclean : ∀ (y : α) (i : ℕ), f^[i] y = x → y ∈ shortestPoints f)
    (hg : Function.Commute g f) : Function.Commute (replaceOnCycle f g x w) f := by
  classical
  intro z
  by_cases hz : z ∈ forwardOrbit f x
  · obtain ⟨i, rfl⟩ := hz
    change replaceOnCycle f g x w (f (f^[i] x)) = f (replaceOnCycle f g x w (f^[i] x))
    rw [← Function.iterate_succ_apply' f i x, replace_iterate hx hw, replace_iterate hx hw,
      Function.iterate_succ_apply']
  · have hzf : f z ∉ forwardOrbit f x := fun h => hz ((isolated_orbit_iff hx hclean z).mp h)
    simp [replaceOnCycle, hz, hzf, hg z]

private theorem replace_restore {α : Type*} [Finite α] [Nonempty α] {f g : α → α} {x w : α}
    (hx : x ∈ shortestPoints f) (hg : Function.Commute g f) :
    replaceOnCycle f (replaceOnCycle f g x w) x (g x) = g := by
  classical
  funext z
  by_cases hz : z ∈ forwardOrbit f x
  · obtain ⟨i, rfl⟩ := hz
    rw [replace_iterate hx (IsPeriodicPt.map hx hg)]
    exact (hg.iterate_right i x).symm
  · simp [replaceOnCycle, hz]

-- On a shortest cycle without incoming branches, the value of g at one point can
-- be chosen freely among all shortest-cycle points, with equally large fibers.
private theorem isolated_cycle_dvd {α : Type*} [Finite α] [Nonempty α] {f : α → α}
    (hc : hasIsolatedCycle f) : Nat.card (shortestPoints f) ∣ Nat.card (CommutingWith f) := by
  classical
  obtain ⟨x, hx, hclean⟩ := hc
  let S := shortestPoints f
  let : Fintype S := Fintype.ofFinite S
  let eval (g : CommutingWith f) : S := ⟨g.val x, IsPeriodicPt.map hx g.property⟩
  let Fiber (w : S) := {g : CommutingWith f // eval g = w}
  let update (w v : S) (g : Fiber v) : Fiber w :=
    ⟨⟨replaceOnCycle f g.val.val x w, replace_commutes hx w.property hclean g.val.property⟩,
      Subtype.ext (by simpa [eval] using replace_iterate (g := g.val.val) hx w.property 0)⟩
  have restore (w v : S) (g : Fiber v) : update v w (update w v g) = g := by
    apply Subtype.ext
    apply Subtype.ext
    change replaceOnCycle f (replaceOnCycle f g.val.val x w) x v = g.val.val
    have hv : g.val.val x = v := congrArg Subtype.val g.property
    rw [← hv]
    exact replace_restore hx g.val.property
  let v : S := ⟨x, hx⟩
  have hcount (w : S) : Nat.card (Fiber w) = Nat.card (Fiber v) :=
    Nat.card_congr ⟨update v w, update w v, restore v w, restore w v⟩
  refine ⟨Nat.card (Fiber v), ?_⟩
  rw [card_sum_fibers eval]
  change (∑ w : S, Nat.card (Fiber w)) = _
  simp_rw [hcount]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  rfl

private def relabelMap {α : Type*} (e : Equiv.Perm α) (f : α → α) : α → α :=
  fun x => e (f (e.symm x))

private theorem semiconj_relabelMap {α : Type*} (e : Equiv.Perm α) (f : α → α) :
    Semiconj e f (relabelMap e f) := by
  intro x
  simp [relabelMap]

private theorem periodic_relabel_iff {α : Type*} (e : Equiv.Perm α) (f : α → α) (i : ℕ) (x : α) :
    IsPeriodicPt (relabelMap e f) i (e x) ↔ IsPeriodicPt f i x := by
  change (relabelMap e f)^[i] (e x) = e x ↔ f^[i] x = x
  rw [← (semiconj_relabelMap e f).iterate_right i x, e.injective.eq_iff]

private theorem shortestPeriod_relabel {α : Type*} (e : Equiv.Perm α) (f : α → α) :
    shortestPeriod (relabelMap e f) = shortestPeriod f := by
  unfold shortestPeriod
  congr 1
  ext i
  change (0 < i ∧ ∃ x, IsPeriodicPt (relabelMap e f) i x) ↔ (0 < i ∧ ∃ x, IsPeriodicPt f i x)
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨x, (periodic_relabel_iff e f i x).mp hy⟩
  · rintro ⟨x, hx⟩
    exact ⟨e x, (periodic_relabel_iff e f i x).mpr hx⟩

private theorem shortestPoints_relabel_iff {α : Type*} (e : Equiv.Perm α) (f : α → α) (x : α) :
    e x ∈ shortestPoints (relabelMap e f) ↔ x ∈ shortestPoints f := by
  simp only [shortestPoints, Set.mem_ofPred_eq, shortestPeriod_relabel, periodic_relabel_iff]

private theorem shortestPoints_card_relabel {α : Type*} (e : Equiv.Perm α) (f : α → α) :
    Nat.card (shortestPoints (relabelMap e f)) = Nat.card (shortestPoints f) :=
  (Nat.card_congr (Equiv.subtypeEquiv e fun x => (shortestPoints_relabel_iff e f x).symm)).symm

private theorem isolated_relabel_iff {α : Type*} (e : Equiv.Perm α) (f : α → α) :
    hasIsolatedCycle (relabelMap e f) ↔ hasIsolatedCycle f := by
  have h := semiconj_relabelMap e f
  constructor
  · rintro ⟨y, hy, hclean⟩
    obtain ⟨x, rfl⟩ := e.surjective y
    refine ⟨x, (shortestPoints_relabel_iff e f x).mp hy, fun z i hi => ?_⟩
    apply (shortestPoints_relabel_iff e f z).mp
    apply hclean (e z) i
    rw [← h.iterate_right i z, hi]
  · rintro ⟨x, hx, hclean⟩
    refine ⟨e x, (shortestPoints_relabel_iff e f x).mpr hx, fun y i hi => ?_⟩
    obtain ⟨z, rfl⟩ := e.surjective y
    apply (shortestPoints_relabel_iff e f z).mpr
    apply hclean z i
    apply e.injective
    exact (h.iterate_right i z).trans hi

private def relabelPairs {α : Type*} (e : Equiv.Perm α) (fg : CommutingPairs α) : CommutingPairs α :=
  ⟨(relabelMap e fg.val.1, relabelMap e fg.val.2), fun x => by
    change relabelMap e fg.val.2 (relabelMap e fg.val.1 x) =
      relabelMap e fg.val.1 (relabelMap e fg.val.2 x)
    simpa only [relabelMap, Equiv.symm_apply_apply] using congrArg e (fg.property (e.symm x))⟩

private theorem relabelPairs_one {α : Type*} (fg : CommutingPairs α) : relabelPairs 1 fg = fg := rfl

private theorem relabelPairs_mul {α : Type*} (a b : Equiv.Perm α) (fg : CommutingPairs α) :
    relabelPairs (a * b) fg = relabelPairs a (relabelPairs b fg) := rfl

private def relabelPairsEquiv {α : Type*} (e : Equiv.Perm α) : CommutingPairs α ≃ CommutingPairs α where
  toFun := relabelPairs e
  invFun := relabelPairs e⁻¹
  left_inv fg := by rw [← relabelPairs_mul, inv_mul_cancel, relabelPairs_one]
  right_inv fg := by rw [← relabelPairs_mul, mul_inv_cancel, relabelPairs_one]

private abbrev AttachedPairs {α : Type*} (s : Set α) :=
  {fg : CommutingPairs α // shortestPoints fg.val.1 = s ∧ ¬ hasIsolatedCycle fg.val.1}

private abbrev attachedAction {α : Type*} (s : Set α) [DecidablePred (· ∈ s)] :
    MulAction (Equiv.Perm s) (AttachedPairs s) where
  smul e fg := ⟨relabelPairs (Equiv.Perm.ofSubtype e) fg.val, by
    let u : Equiv.Perm α := Equiv.Perm.ofSubtype e
    change shortestPoints (relabelMap u fg.val.val.1) = s ∧ ¬ hasIsolatedCycle (relabelMap u fg.val.val.1)
    refine ⟨?_, fun h => fg.property.2 ((isolated_relabel_iff u _).mp h)⟩
    ext x
    obtain ⟨y, rfl⟩ := u.surjective x
    rw [shortestPoints_relabel_iff, fg.property.1]
    exact (Equiv.Perm.ofSubtype_apply_mem_iff_mem e y).symm⟩
  one_smul fg := by
    apply Subtype.ext
    change relabelPairs (Equiv.Perm.ofSubtype (1 : Equiv.Perm s)) fg.val = fg.val
    rw [map_one, relabelPairs_one]
  mul_smul e d fg := by
    apply Subtype.ext
    change relabelPairs (Equiv.Perm.ofSubtype (e * d)) fg.val =
      relabelPairs (Equiv.Perm.ofSubtype e) (relabelPairs (Equiv.Perm.ofSubtype d) fg.val)
    rw [map_mul, relabelPairs_mul]

-- A relabeling supported on the shortest cycles and commuting with f must fix
-- each point reached from outside those cycles, by following an iterate of f.
private theorem attached_stabilizer {α : Type*} {s : Set α} [DecidablePred (· ∈ s)]
    (fg : AttachedPairs s) (e : Equiv.Perm s)
    (he : relabelPairs (Equiv.Perm.ofSubtype e) fg.val = fg.val) : e = 1 := by
  let f := fg.val.val.1
  let u : Equiv.Perm α := Equiv.Perm.ofSubtype e
  have hfg : relabelMap u f = f := congrArg (fun z : CommutingPairs α => z.val.1) he
  have hcomm := semiconj_relabelMap u f
  rw [hfg] at hcomm
  apply Equiv.ext
  intro x
  have hxs : (x : α) ∈ shortestPoints f := by rw [fg.property.1]; exact x.property
  have hno : ¬ ∀ (y : α) (i : ℕ), f^[i] y = x → y ∈ shortestPoints f :=
    fun H => fg.property.2 ⟨x, hxs, H⟩
  obtain ⟨y, i, hy, hout⟩ : ∃ (y : α) (i : ℕ), f^[i] y = x ∧ y ∉ shortestPoints f := by
    obtain ⟨y, hy⟩ := not_forall.mp hno
    obtain ⟨i, hi⟩ := not_forall.mp hy
    exact ⟨y, i, Classical.not_imp.mp hi⟩
  have hyout : y ∉ s := by rwa [fg.property.1] at hout
  have hyfix : u y = y := Equiv.Perm.ofSubtype_apply_of_not_mem e hyout
  have hfix := hcomm.iterate_right i y
  rw [hy, hyfix, hy] at hfix
  apply Subtype.ext
  change (e x : α) = x
  simpa only [u, Equiv.Perm.ofSubtype_apply_coe] using hfix

-- The orbit count for an action with injective orbit maps follows the argument in
-- Erdos1160.erdos_1160.variants.sum.R1.H2.R1.H2.R2.H3.
private theorem card_dvd_of_free_action {G X : Type*} [Group G] [Finite G] [Finite X]
    [MulAction G X] (h : ∀ x : X, Function.Injective (fun g : G => g • x)) : Nat.card G ∣ Nat.card X := by
  classical
  have hcard (x : X) : Nat.card G = Nat.card (MulAction.orbit G x) := by
    let f (g : G) : MulAction.orbit G x := ⟨g • x, ⟨g, rfl⟩⟩
    have onto : Function.Surjective f := by
      rintro ⟨y, ⟨g, rfl⟩⟩
      exact ⟨g, rfl⟩
    exact Nat.card_congr (Equiv.ofBijective f ⟨fun _ _ hg => h x (congrArg Subtype.val hg), onto⟩)
  let : Fintype (MulAction.orbitRel.Quotient G X) := Fintype.ofFinite _
  rw [Nat.card_congr (MulAction.selfEquivSigmaOrbits G X), Nat.card_sigma]
  exact Finset.dvd_sum fun q _ => dvd_of_eq (hcard q.out)

private theorem attached_pairs_dvd {α : Type*} [Finite α] (s : Set α) (hs : s.Nonempty) :
    Nat.card s ∣ Nat.card (AttachedPairs s) := by
  classical
  let : MulAction (Equiv.Perm s) (AttachedPairs s) := attachedAction s
  have hfree (fg : AttachedPairs s) : Function.Injective (fun e : Equiv.Perm s => e • fg) := by
    intro a b h
    change a • fg = b • fg at h
    have hb : (b⁻¹ * a) • fg = fg := by rw [mul_smul, h, inv_smul_smul]
    have he : b⁻¹ * a = 1 := attached_stabilizer fg _ (congrArg Subtype.val hb)
    have := congrArg (b * ·) he
    simpa [mul_assoc] using this
  have hn : 0 < Nat.card s := by
    let : Nonempty s := Set.nonempty_coe_sort.mpr hs
    exact Nat.card_pos
  exact (by rw [Nat.card_perm]; exact Nat.dvd_factorial hn le_rfl : Nat.card s ∣ Nat.card (Equiv.Perm s)).trans
    (card_dvd_of_free_action hfree)

private abbrev RootedPairs {α : Type*} (m : ℕ) (x : α) :=
  {fg : CommutingPairs α // Nat.card (shortestPoints fg.val.1) = m ∧ x ∈ shortestPoints fg.val.1}

-- The two cases use the shortest cycles of f, as in Holloway and Shattuck,
-- Commuting pairs of functions on a finite set, Theorem 3.9.
private theorem rooted_pairs_dvd {α : Type*} [Finite α] [Nonempty α] (m : ℕ) (x : α) :
    m ∣ Nat.card (RootedPairs m x) := by
  classical
  let F := {f : α → α // Nat.card (shortestPoints f) = m ∧ x ∈ shortestPoints f ∧ hasIsolatedCycle f}
  let S := {s : Set α // Nat.card s = m ∧ x ∈ s}
  let isIsolated (a : RootedPairs m x) := hasIsolatedCycle a.val.val.1
  let clean : {a : RootedPairs m x // isIsolated a} ≃ Σ f : F, CommutingWith f.val :=
    { toFun := fun a => ⟨⟨a.val.val.val.1, a.val.property.1, a.val.property.2, a.property⟩,
        ⟨a.val.val.val.2, a.val.val.property⟩⟩
      invFun := fun z => ⟨⟨⟨(z.1.val, z.2.val), z.2.property⟩, z.1.property.1, z.1.property.2.1⟩,
        z.1.property.2.2⟩
      left_inv := by rintro ⟨⟨⟨⟨f, g⟩, hg⟩, hr⟩, hc⟩; rfl
      right_inv := by rintro ⟨⟨f, hf⟩, ⟨g, hg⟩⟩; rfl }
  let attached : {a : RootedPairs m x // ¬ isIsolated a} ≃ Σ s : S, AttachedPairs s.val :=
    { toFun := fun a => ⟨⟨shortestPoints a.val.val.val.1, a.val.property⟩,
        ⟨a.val.val, rfl, a.property⟩⟩
      invFun := fun z => ⟨⟨z.2.val, by rw [z.2.property.1]; exact z.1.property⟩, z.2.property.2⟩
      left_inv := by rintro ⟨⟨fg, hr⟩, ha⟩; rfl
      right_inv := by
        rintro ⟨⟨s, hs⟩, ⟨fg, he, ha⟩⟩
        change shortestPoints fg.val.1 = s at he
        subst s
        rfl }
  let : Fintype F := Fintype.ofFinite F
  let : Fintype S := Fintype.ofFinite S
  rw [← Nat.card_congr (Equiv.sumCompl isIsolated), Nat.card_sum, Nat.card_congr clean,
    Nat.card_congr attached, Nat.card_sigma, Nat.card_sigma]
  apply Nat.dvd_add
  · apply Finset.dvd_sum
    intro f _
    have h := isolated_cycle_dvd f.property.2.2
    rwa [f.property.1] at h
  · apply Finset.dvd_sum
    intro s _
    have h := attached_pairs_dvd s.val ⟨x, s.property.2⟩
    rwa [s.property.1] at h

-- Marking a shortest-cycle point gives m markings per pair, and all choices
-- of the marked label have equally many pairs by relabeling.
private theorem stratum_dvd {α : Type*} [Fintype α] [Nonempty α] (m : ℕ) :
    Nat.card α ∣ Nat.card {fg : CommutingPairs α // Nat.card (shortestPoints fg.val.1) = m} := by
  classical
  let X := {fg : CommutingPairs α // Nat.card (shortestPoints fg.val.1) = m}
  change Nat.card α ∣ Nat.card X
  by_cases hm : m = 0
  · let : IsEmpty X := ⟨fun z => by
      let : Nonempty (shortestPoints z.val.val.1) := Set.nonempty_coe_sort.mpr (shortestPeriod_spec _).2
      exact Nat.card_pos.ne' (z.property.trans hm)⟩
    simp
  let : Fintype X := Fintype.ofFinite X
  let x₀ : α := Classical.choice inferInstance
  let e : (Σ z : X, shortestPoints z.val.val.1) ≃ (Σ x : α, RootedPairs m x) :=
    { toFun := fun z => ⟨z.2.val, ⟨z.1.val, z.1.property, z.2.property⟩⟩
      invFun := fun z => ⟨⟨z.2.val, z.2.property.1⟩, ⟨z.1, z.2.property.2⟩⟩
      left_inv := by rintro ⟨⟨fg, hf⟩, ⟨x, hx⟩⟩; rfl
      right_inv := by rintro ⟨x, ⟨fg, hf, hx⟩⟩; rfl }
  have hleft : Nat.card (Σ z : X, shortestPoints z.val.val.1) = Nat.card X * m := by
    rw [Nat.card_sigma]
    simp only [fun z : X => z.property, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card]
    rfl
  have hright : Nat.card (Σ x : α, RootedPairs m x) = Nat.card α * Nat.card (RootedPairs m x₀) := by
    have hcount (x : α) : Nat.card (RootedPairs m x) = Nat.card (RootedPairs m x₀) := by
      let u : Equiv.Perm α := Equiv.swap x x₀
      refine Nat.card_congr (Equiv.subtypeEquiv (relabelPairsEquiv u) fun fg => ?_)
      change (Nat.card (shortestPoints fg.val.1) = m ∧ x ∈ shortestPoints fg.val.1) ↔
        (Nat.card (shortestPoints (relabelMap u fg.val.1)) = m ∧
          x₀ ∈ shortestPoints (relabelMap u fg.val.1))
      rw [shortestPoints_card_relabel, ← show u x = x₀ from Equiv.swap_apply_left x x₀,
        shortestPoints_relabel_iff]
    rw [Nat.card_sigma]
    simp only [hcount, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    rfl
  obtain ⟨c, hc⟩ := rooted_pairs_dvd m x₀
  refine ⟨c, mul_right_cancel₀ hm ?_⟩
  rw [← hleft, Nat.card_congr e, hright, hc]
  ac_rfl

private theorem commuting_pairs_dvd {α : Type*} [Fintype α] [Nonempty α] :
    Nat.card α ∣ Nat.card (CommutingPairs α) := by
  classical
  let size (fg : CommutingPairs α) : Fin (Nat.card α + 1) :=
    ⟨Nat.card (shortestPoints fg.val.1), Nat.lt_succ_of_le
      (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)⟩
  rw [card_sum_fibers size]
  apply Finset.dvd_sum
  intro m _
  have e : {fg : CommutingPairs α // size fg = m} ≃
      {fg : CommutingPairs α // Nat.card (shortestPoints fg.val.1) = m.val} :=
    Equiv.subtypeEquiv (Equiv.refl _) (by
      intro fg
      change size fg = m ↔ (size fg).val = m.val
      exact ⟨congrArg Fin.val, fun h => Fin.ext h⟩)
  rw [Nat.card_congr e]
  exact stratum_dvd m.val

private theorem cp_dvd (n : ℕ) (hn : 0 < n) : n ∣ cp n := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let e : {fg : (Fin n → Fin n) × (Fin n → Fin n) // fg.1 ∘ fg.2 = fg.2 ∘ fg.1} ≃
      CommutingPairs (Fin n) :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun fg => ⟨fun h => fun x => (congrFun h x).symm,
      fun h => funext (fun x => (h x).symm)⟩)
  unfold cp
  rw [← Nat.card_eq_fintype_card, Nat.card_congr e]
  simpa only [Nat.card_fin] using (commuting_pairs_dvd (α := Fin n))

private theorem factorization_mul_apply (p x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) :
    (x * y).factorization p = x.factorization p + y.factorization p := by
  simp [Nat.factorization_mul hx hy]

private theorem factorization_factorial_pred (p n : ℕ) (hn : 0 < n) :
    n.factorial.factorization p = n.factorization p + (n - 1).factorial.factorization p := by
  conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ]
  rw [show n - 1 + 1 = n by omega, factorization_mul_apply p _ _ hn.ne' (Nat.factorial_ne_zero _)]

private theorem factorization_factorial_mul_pred {p a : ℕ} (hp : p.Prime) (ha : 0 < a) :
    ((p * a - 1).factorial).factorization p = (a - 1).factorial.factorization p + (a - 1) := by
  have h := Nat.factorization_factorial_mul (n := a) hp
  rw [factorization_factorial_pred p _ (Nat.mul_pos hp.pos ha),
    factorization_factorial_pred p a ha,
    factorization_mul_apply p _ _ hp.ne_zero ha.ne', hp.factorization_self] at h
  omega

private theorem factorial_factorization_mono (p : ℕ) {a b : ℕ} (hab : a ≤ b) :
    a.factorial.factorization p ≤ b.factorial.factorization p :=
  Nat.factorization_le_factorization_of_dvd_right (Nat.factorial_dvd_factorial hab)
    (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)

private theorem factorial_factorization_add (p a b : ℕ) :
    a.factorial.factorization p + b.factorial.factorization p ≤ (a + b).factorial.factorization p := by
  rw [← factorization_mul_apply p _ _ (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
  exact Nat.factorization_le_factorization_of_dvd_right
    (Nat.factorial_mul_factorial_dvd_factorial_add _ _) (by positivity) (Nat.factorial_ne_zero _)

private theorem cycle_block_factorization {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ∀ k : ℕ, 0 < k →
      a * k.factorization p + a.factorial.factorization p ≤ (k * a).factorial.factorization p := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases h : p ∣ k
    · obtain ⟨b, rfl⟩ := h
      have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
      have hlt : b < p * b := by
        have := Nat.mul_le_mul_right b hp.two_le
        omega
      have hi := ih b hlt hb
      rw [mul_assoc, Nat.factorization_factorial_mul hp,
        factorization_mul_apply p _ _ hp.ne_zero hb.ne', hp.factorization_self, Nat.mul_add,
        Nat.mul_one]
      have hab : a ≤ b * a := by simpa using Nat.mul_le_mul_right a hb
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd h, Nat.mul_zero, zero_add]
      exact factorial_factorization_mono p (by simpa using Nat.mul_le_mul_right a hk)

-- A block of cycles of equal length can absorb the loss of the last factorial factor
-- at p, except for cycles of length p and for 4-cycles at p = 2.
private theorem cycle_block_pred_factorization {p a : ℕ} (hp : p.Prime) (ha : 0 < a) :
    ∀ k : ℕ, 2 ≤ k → k ≠ p → ¬ (p = 2 ∧ k = 4) →
      a * k.factorization p + a.factorial.factorization p ≤ (k * a - 1).factorial.factorization p := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk hkp hex
    by_cases h : p ∣ k
    · obtain ⟨b, rfl⟩ := h
      have hb : 2 ≤ b := by
        by_contra! hsmall
        interval_cases b
        · simp at hk
        · simp at hkp
      have hbpos : 0 < b := by omega
      have hlt : b < p * b := by
        have := Nat.mul_le_mul_right b hp.two_le
        omega
      have hba := Nat.mul_pos hbpos ha
      rw [mul_assoc, factorization_factorial_mul_pred hp hba,
        factorization_mul_apply p _ _ hp.ne_zero hbpos.ne', hp.factorization_self, Nat.mul_add,
        Nat.mul_one]
      by_cases hbp : b = p
      · subst b
        have hp3 : 3 ≤ p := by
          by_contra! hsmall
          have hp2 := hp.two_le
          have he : p = 2 := by omega
          exact hex ⟨he, by rw [he]⟩
        rw [factorization_factorial_mul_pred hp ha, hp.factorization_self,
          factorization_factorial_pred p a ha]
        have := Nat.factorization_lt p ha.ne'
        have := Nat.mul_le_mul_right a hp3
        omega
      · by_cases hb4 : p = 2 ∧ b = 4
        · obtain ⟨rfl, rfl⟩ := hb4
          rw [show (4 : ℕ) = 2 * 2 by decide, mul_assoc,
            factorization_factorial_mul_pred hp (by positivity),
            factorization_factorial_mul_pred hp ha, factorization_factorial_pred 2 a ha]
          have hv : Nat.factorization 4 2 = 2 := by
            simpa using Nat.factorization_pow_self (n := 2) hp
          change a + a * (4 : ℕ).factorization 2 + _ ≤ _
          rw [hv]
          have := Nat.factorization_lt 2 ha.ne'
          omega
        · have hi := ih b hlt hb hbp hb4
          have := Nat.mul_le_mul_right a hb
          omega
    · rw [Nat.factorization_eq_zero_of_not_dvd h, Nat.mul_zero, zero_add]
      apply factorial_factorization_mono
      have := Nat.mul_le_mul_right a hk
      omega

private theorem four_cycle_block_factorization {a : ℕ} (ha : 0 < a) :
    a * (4 : ℕ).factorization 2 + a.factorial.factorization 2 + 1 ≤
      (4 * a).factorial.factorization 2 := by
  have hp : Nat.Prime 2 := Nat.prime_two
  have hv : Nat.factorization 4 2 = 2 := by
    simpa using Nat.factorization_pow_self (n := 2) hp
  rw [hv, show (4 : ℕ) = 2 * 2 by decide, mul_assoc,
    Nat.factorization_factorial_mul hp, Nat.factorization_factorial_mul hp]
  omega

-- The centralizer computation uses the same cycle inventory as mo-111770.
private theorem centralizerCard_formula {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    centralizerCard σ = (n - σ.cycleType.sum).factorial *
      ∏ k ∈ σ.cycleType.toFinset, k ^ σ.cycleType.count k * (σ.cycleType.count k).factorial := by
  classical
  let e : {τ : Equiv.Perm (Fin n) // τ * σ = σ * τ} ≃ Subgroup.centralizer {σ} :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun _ => Subgroup.mem_centralizer_singleton_iff.symm)
  unfold centralizerCard
  rw [Fintype.card_congr e, ← Nat.card_eq_fintype_card, Equiv.Perm.nat_card_centralizer,
    Fintype.card_fin, Finset.prod_multiset_count, Finset.prod_mul_distrib, mul_assoc]

private theorem centralizer_cycle_type (n : ℕ) (hn : 0 < n) (σ : Equiv.Perm (Fin n))
    (h : ¬ centralizerCard σ ∣ (n - 1).factorial) :
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ∀ k ∈ σ.cycleType, k = p) ∨
    (4 ∣ n ∧ ∀ k ∈ σ.cycleType, k = 2 ∨ k = 4) := by
  classical
  let m := σ.cycleType
  let r := n - m.sum
  let B (k : ℕ) := k * m.count k
  let C (k : ℕ) := k ^ m.count k * (m.count k).factorial
  have hsum : r + ∑ k ∈ m.toFinset, B k = n := by
    have hs : m.sum ≤ n := by simpa [m] using σ.sum_cycleType_le
    have hw : m.sum = ∑ k ∈ m.toFinset, B k := by
      simpa [B, nsmul_eq_mul, Nat.mul_comm] using Finset.sum_multiset_count m
    rw [← hw]
    exact Nat.sub_add_cancel hs
  have hlen (k : ℕ) (hk : k ∈ m.toFinset) : 2 ≤ k :=
    Equiv.Perm.two_le_of_mem_cycleType (Multiset.mem_toFinset.mp hk)
  have hC (k : ℕ) (hk : k ∈ m.toFinset) : C k ≠ 0 := by
    have := hlen k hk
    dsimp [C]
    positivity
  have hc : centralizerCard σ = r.factorial * ∏ k ∈ m.toFinset, C k := centralizerCard_formula σ
  have hc0 : centralizerCard σ ≠ 0 := by
    rw [hc]
    exact mul_ne_zero (Nat.factorial_ne_zero _) (Finset.prod_ne_zero_iff.mpr hC)
  have hbad : ¬ (centralizerCard σ).factorization ≤ (n - 1).factorial.factorization :=
    fun hh => h ((Nat.factorization_le_iff_dvd hc0 (Nat.factorial_ne_zero _)).mp hh)
  obtain ⟨p, hpbad⟩ : ∃ p, (n - 1).factorial.factorization p < (centralizerCard σ).factorization p := by
    by_contra! H
    exact hbad (fun p => H p)
  have hp : p.Prime := by
    by_contra hh
    rw [Nat.factorization_eq_zero_of_not_prime (centralizerCard σ) hh] at hpbad
    omega
  have hvalue (k : ℕ) (hk : k ∈ m.toFinset) :
      (C k).factorization p = m.count k * k.factorization p + (m.count k).factorial.factorization p := by
    have := hlen k hk
    simp [C, Nat.factorization_mul (show k ^ m.count k ≠ 0 by positivity) (Nat.factorial_ne_zero _),
      Nat.factorization_pow]
  have hrest (s : Finset ℕ) (hs : s ⊆ m.toFinset) :
      (r.factorial * ∏ k ∈ s, C k).factorization p ≤
        (r + ∑ k ∈ s, B k).factorial.factorization p := by
    rw [factorization_mul_apply p _ _ (Nat.factorial_ne_zero _)
      (Finset.prod_ne_zero_iff.mpr fun k hk => hC k (hs hk)),
      Nat.factorization_prod_apply (fun k hk => hC k (hs hk))]
    calc
      _ ≤ r.factorial.factorization p + ∑ k ∈ s, (B k).factorial.factorization p := by
        refine Nat.add_le_add_left (Finset.sum_le_sum fun k hk => ?_) _
        rw [hvalue k (hs hk)]
        exact cycle_block_factorization hp _ k (by have := hlen k (hs hk); omega)
      _ ≤ _ := by
        rw [← Nat.factorization_prod_apply (fun k _ => Nat.factorial_ne_zero (B k)),
          ← factorization_mul_apply p _ _ (Nat.factorial_ne_zero _)
            (Finset.prod_ne_zero_iff.mpr fun k _ => Nat.factorial_ne_zero (B k))]
        exact Nat.factorization_le_factorization_of_dvd_right
          ((Nat.mul_dvd_mul_left _ (Nat.prod_factorial_dvd_factorial_sum s B)).trans
            (Nat.factorial_mul_factorial_dvd_factorial_add _ _))
          (by positivity) (Nat.factorial_ne_zero _)
  have hall := hrest m.toFinset Subset.rfl
  rw [hsum, ← hc] at hall
  have hpn : p ∣ n := by
    by_contra hh
    rw [factorization_factorial_pred p n hn, Nat.factorization_eq_zero_of_not_dvd hh, zero_add] at hall
    omega
  have hsplit (k : ℕ) (hk : k ∈ m.toFinset) :
      (centralizerCard σ).factorization p =
        (C k).factorization p + (r.factorial * ∏ i ∈ m.toFinset.erase k, C i).factorization p := by
    rw [hc, ← Finset.mul_prod_erase m.toFinset C hk, ← mul_left_comm (C k),
      factorization_mul_apply p _ _ (hC k hk)]
    exact mul_ne_zero (Nat.factorial_ne_zero _)
      (Finset.prod_ne_zero_iff.mpr fun i hi => hC i (Finset.mem_of_mem_erase hi))
  have hm (k : ℕ) (hk : k ∈ m.toFinset) : k = p ∨ (p = 2 ∧ k = 4) := by
    by_contra hh
    have hkp : k ≠ p := fun h => hh (Or.inl h)
    have hex : ¬ (p = 2 ∧ k = 4) := fun h => hh (Or.inr h)
    have ha : 0 < m.count k := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hk)
    have hb : 0 < B k := Nat.mul_pos (by have := hlen k hk; omega) ha
    have hv := cycle_block_pred_factorization hp ha k (hlen k hk) hkp hex
    change _ ≤ (B k - 1).factorial.factorization p at hv
    rw [hsplit k hk, hvalue k hk] at hpbad
    have ha' := hrest (m.toFinset.erase k) (Finset.erase_subset _ _)
    have hsum' := Finset.add_sum_erase m.toFinset B hk
    have hg := factorial_factorization_add p (B k - 1) (r + ∑ i ∈ m.toFinset.erase k, B i)
    rw [show B k - 1 + (r + ∑ i ∈ m.toFinset.erase k, B i) = n - 1 by omega] at hg
    omega
  by_cases hn4 : p = 2 ∧ 4 ∣ n
  · right
    refine ⟨hn4.2, fun k hk => ?_⟩
    simpa [hn4.1] using hm k (Multiset.mem_toFinset.mpr hk)
  · left
    refine ⟨p, hp, hpn, fun k hk => ?_⟩
    have hk' := Multiset.mem_toFinset.mpr hk
    rcases hm k hk' with hk_eq | ⟨hp2, hk4⟩
    · exact hk_eq
    · exfalso
      subst p
      subst k
      have hsmall : n.factorization 2 ≤ 1 := by
        by_contra! hh
        exact hn4 ⟨rfl, (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mpr hh⟩
      have hv := four_cycle_block_factorization
        (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hk'))
      have hsum' := Finset.add_sum_erase m.toFinset B hk'
      have ha' := hrest (m.toFinset.erase 4) (Finset.erase_subset _ _)
      have hg := factorial_factorization_add 2 (B 4) (r + ∑ i ∈ m.toFinset.erase 4, B i)
      rw [show B 4 + (r + ∑ i ∈ m.toFinset.erase 4, B i) = n by omega,
        factorization_factorial_pred 2 n hn] at hg
      rw [hsplit 4 hk', hvalue 4 hk'] at hpbad
      change m.count 4 * (4 : ℕ).factorization 2 + (m.count 4).factorial.factorization 2 + 1 ≤
        (B 4).factorial.factorization 2 at hv
      omega

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_42084.main :=
  ⟨cp_dvd, centralizer_cycle_type⟩
