import OMAStatements.S_mo_252219

/-
Crux for arbitrary universe levels u and v

  ∀ (a : BundleIso trivialBundle.{u,v} trivialBundle.{u,v}),
    a.pullback project ≠ timeGauge.{u,v}.

The base and structure group are universe lifts of Coord 1, with the group
law given by addition. The trivial cocycle has one chart. The time gauge
takes the real coordinate times the first basis vector.
-/

open Set OMA.S_mo_252219
open scoped Manifold ContDiff

universe u v

noncomputable section

private abbrev V := Coord 1
private abbrev Lift := ULift V
private abbrev I := 𝓘(ℝ, V)
private abbrev K := I.prod 𝓘(ℝ, ℝ)

private theorem downOpen : Topology.IsOpenEmbedding (ULift.down : Lift.{u} → V) :=
  Homeomorph.ulift.isOpenEmbedding

local instance : ChartedSpace V Lift.{u} := downOpen.singletonChartedSpace

local instance : IsManifold I ∞ Lift.{u} := downOpen.isManifold_singleton

local instance : Group Lift.{u} := inferInstanceAs (Group (Multiplicative Lift.{u}))

private theorem smoothDown : ContMDiff I I ∞ (ULift.down : Lift.{u} → V) :=
  contMDiff_isOpenEmbedding downOpen

private theorem smoothUp : ContMDiff I I ∞ (ULift.up : V → Lift.{u}) := by
  have h := contMDiffOn_isOpenEmbedding_symm (I := I) (n := ∞) downOpen.{u}
  have hSurj : Function.Surjective (ULift.down : Lift.{u} → V) := fun x => ⟨⟨x⟩, rfl⟩
  rw [hSurj.range_eq] at h
  rw [← contMDiffOn_univ]
  apply h.congr
  intro x hx
  let e := downOpen.{u}.toOpenPartialHomeomorph ULift.down
  have htarget : x ∈ e.target := by
    change x ∈ (downOpen.{u}.toOpenPartialHomeomorph ULift.down).target
    rw [downOpen.{u}.toOpenPartialHomeomorph_target, hSurj.range_eq]
    exact hx
  have he : (e.symm x).down = x := by
    simpa only [e, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply] using
      e.right_inv htarget
  exact (congrArg ULift.up he).symm

local instance : LieGroup I ∞ Lift.{u} where
  toIsManifold := inferInstance
  contMDiff_mul := by
    change ContMDiff (I.prod I) I ∞ (fun p : Lift.{u} × Lift.{u} =>
      ULift.up (p.1.down + p.2.down))
    have hfst : ContMDiff (I.prod I) I ∞ (fun p : Lift.{u} × Lift.{u} => p.1.down) :=
      smoothDown.comp contMDiff_fst
    have hsnd : ContMDiff (I.prod I) I ∞ (fun p : Lift.{u} × Lift.{u} => p.2.down) :=
      smoothDown.comp contMDiff_snd
    exact smoothUp.comp (hfst.add hsnd)
  contMDiff_inv := by
    change ContMDiff I I ∞ (fun x : Lift.{u} => ULift.up (-x.down))
    have hs : ContMDiff I I ∞ (fun x : V => -x) := contMDiff_id.neg
    exact smoothUp.comp (hs.comp smoothDown)

private def trivialBundle : BundleCocycle (M := Lift.{u}) (G := Lift.{v}) I I where
  Index := PUnit
  U := fun _ => univ
  isOpen_U := fun _ => isOpen_univ
  covers := fun _ => ⟨PUnit.unit, mem_univ _⟩
  transition := fun _ _ => ⟨fun _ => 1, contMDiff_const.contMDiffOn,
    fun _ _ => rfl⟩
  identity := fun _ _ _ => rfl
  cocycle := fun _ _ _ _ _ _ _ => one_mul 1

private theorem project : ContMDiff K I ∞ (Prod.fst : Lift.{u} × ℝ → Lift.{u}) := contMDiff_fst

private def axis : V := EuclideanSpace.single 0 1

private def timeGauge :
    BundleIso (trivialBundle.{u,v}.pullback project) (trivialBundle.{u,v}.pullback project) where
  change := fun _ _ => {
    val := fun p => ULift.up (p.2 • axis)
    smooth := by
      have hs : ContDiff ℝ ∞ (fun t : ℝ => t • axis) :=
        contDiff_id.smul contDiff_const
      exact (smoothUp.comp (hs.contMDiff.comp contMDiff_snd)).contMDiffOn
    off_domain := fun x hx => (hx ⟨mem_univ _, mem_univ _⟩).elim
  }
  compatible := by
    intro i i' j j' x hi hi' hj hj'
    change ULift.up (x.2 • axis) = 1 * ULift.up (x.2 • axis) * 1
    rw [one_mul, mul_one]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_252219.main) := by
  intro h
  obtain ⟨a, ha⟩ := (h 1 1 Lift Lift).1 trivialBundle trivialBundle |>.2 timeGauge
  have hval (t : ℝ) :=
    congrArg (fun b : BundleIso (trivialBundle.pullback project) (trivialBundle.pullback project) =>
      (b.change PUnit.unit PUnit.unit).val (ULift.up 0, t)) ha
  have hzero := hval 0
  have hone := hval 1
  change (a.change PUnit.unit PUnit.unit).val (ULift.up 0) = ULift.up ((0 : ℝ) • axis) at hzero
  change (a.change PUnit.unit PUnit.unit).val (ULift.up 0) = ULift.up ((1 : ℝ) • axis) at hone
  have heq : (0 : V) = axis := by
    simpa using congrArg ULift.down (hzero.symm.trans hone)
  have hcoord := congrArg (fun x : V => x 0) heq
  simp [axis] at hcoord
