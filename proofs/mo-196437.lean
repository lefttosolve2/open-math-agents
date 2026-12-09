import OMAStatements.S_mo_196437
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Disproof of full coaction-orbit realization by whisker maps (MO 196437)

We disprove `OMA.S_mo_196437.main` (universe-polymorphically in `u`) by taking `A = A' = S^0`
(`ULift Bool`, basepoint `false`), `X = X' = I` (`ULift [0, 1]`, basepoint `0`), the standard
cofibration `j = j' : S^0 ↪ I` (`false ↦ 0`, `true ↦ 1`), the constant based maps `f = *` and
`g = *`, the constant based homotopy `H = *`, and the generator `ξ : Σ S^0 → C_j` traversing
`[0, 1]` from `0` to `1` on `[0, 1/2]` and the cone over `true` from `0` to `1` on `[1/2, 1]`.

1. **Niceness & cofibration:** `S^0` and `I` are compactly generated Hausdorff, well-pointed, and
   of CW homotopy type (a 2-cell 0-dimensional CW complex and the 1-point 0-dimensional CW complex
   respectively). The inclusion `j : S^0 ↪ I` satisfies both the unbased and based homotopy
   extension properties via explicit radial projection from `(1/2, 2)` onto
   `(I × {0}) ∪ ({0, 1} × I)`.
2. **Winding-number obstruction:** Collapsing `X' = I` to `1 ∈ S^1` and wrapping the cone over
   `true` once around `S^1` via `t ↦ Circle.exp (2 π t)` defines a continuous pointed projection
   `toCircle : C_j → S^1`. For *any* based homotopy `K` from `g ∘ j` to `j' ∘ f`, `toCircle` kills
   `g_K` identically (since `g = *`, `f = *`, and `K` lands in `X' = I`), so along the fundamental
   loop `γ : I → C_j`, `toCircle ∘ g_H ∘ γ` is constantly `1` (lift `0` to `ℝ`, endpoint `0`) while
   `toCircle ∘ (g_K)^ξ ∘ γ` equals `s ↦ Circle.exp (2 π · max 0 (8 s - 7))` (lift starting at `0`
   with endpoint `2 π ≠ 0`), contradicting `IsCoveringMap.liftPath_apply_one_eq_of_homotopicRel`.

(Conceptually, varying the homotopy `K` only translates `[g_K]` by elements in the image of
`q'_* : [Σ A, X'] → [Σ A, C']`, which here is `[S^1, I] = 0 ⊊ ℤ = [S^1, S^1]`.)
-/

namespace OMA.P_mo_196437

open Set
open OMA.S_mo_196437

universe u

/-! ## Part 1: The counterexample spaces `S^0` and `I` and cofibration `j : S^0 ↪ I` -/

private abbrev s0Space : PointedTop.{u} where
  Carrier := ULift.{u} Bool
  base := ULift.up false

private abbrev iSpace : PointedTop.{u} where
  Carrier := ULift.{u} unitInterval
  base := ULift.up 0

private def jMap : PointedMap s0Space.{u} iSpace.{u} where
  toFun b := ULift.up (if b.down then 1 else 0)
  continuous_toFun := continuous_of_discreteTopology
  map_base := rfl

private theorem continuous_bool_if {W Z : Type*} [TopologicalSpace W] [TopologicalSpace Z]
    {p : W → Bool} {f g : W → Z} (hp : Continuous p) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun w => if p w then f w else g w) := by
  rw [continuous_iff_isClosed]
  intro s hs
  have hEq : (fun w => if p w then f w else g w) ⁻¹' s =
      (p ⁻¹' {true} ∩ f ⁻¹' s) ∪ (p ⁻¹' {false} ∩ g ⁻¹' s) := by
    ext w
    cases hw : p w <;> simp [hw]
  rw [hEq]
  exact ((isClosed_discrete {true}).preimage hp |>.inter (hs.preimage hf)).union
    ((isClosed_discrete {false}).preimage hp |>.inter (hs.preimage hg))

private theorem continuous_of_closed_cover_le {W Z : Type*} [TopologicalSpace W]
    [TopologicalSpace Z] {a b : W → ℝ} {f g : W → Z} (ha : Continuous a) (hb : Continuous b)
    (hf : ContinuousOn f {w | a w ≤ b w}) (hg : ContinuousOn g {w | b w ≤ a w})
    (hfg : ∀ w, a w = b w → f w = g w) :
    Continuous (fun w => if a w ≤ b w then f w else g w) := by
  rw [continuous_iff_isClosed]
  intro s hs
  have hEq : (fun w => if a w ≤ b w then f w else g w) ⁻¹' s =
      ({w | a w ≤ b w} ∩ f ⁻¹' s) ∪ ({w | b w ≤ a w} ∩ g ⁻¹' s) := by
    ext w
    by_cases h : a w ≤ b w
    · by_cases h' : b w ≤ a w
      · have heq : f w = g w := hfg w (le_antisymm h h')
        simp [h, h', heq]
      · simp [h, h']
    · have h' : b w ≤ a w := le_of_not_ge h
      simp [h, h']
  rw [hEq]
  exact (hf.preimage_isClosed_of_isClosed (isClosed_le ha hb) hs).union
    (hg.preimage_isClosed_of_isClosed (isClosed_le hb ha) hs)

private theorem isCompactlyGenerated_s0 : CompactlyGeneratedSpace (ULift.{u} Bool) :=
  inferInstance

private theorem isCompactlyGenerated_i : CompactlyGeneratedSpace (ULift.{u} unitInterval) :=
  inferInstance

/-- Any discrete type carries a 0-dimensional `Topology.CWComplex` structure on `univ`. -/
private theorem nonempty_cwComplex_of_discrete (W : Type u) [TopologicalSpace W]
    [DiscreteTopology W] : Nonempty (Topology.CWComplex (Set.univ : Set W)) := by
  let cell : ℕ → Type u
    | 0 => W
    | _ + 1 => PEmpty.{u + 1}
  let map : ∀ n : ℕ, cell n → PartialEquiv (Fin n → ℝ) W
    | 0, w =>
        { toFun := fun _ => w
          invFun := fun _ => Fin.elim0
          source := Set.univ
          target := {w}
          map_source' := fun _ _ => rfl
          map_target' := fun _ _ => trivial
          left_inv' := fun v _ => funext fun i => Fin.elim0 i
          right_inv' := fun _ hy => hy.symm }
    | _ + 1, e => PEmpty.elim e
  have hball0 : Metric.ball (0 : Fin 0 → ℝ) 1 = Set.univ := by
    ext v
    simp [Subsingleton.elim v 0]
  have hcball0 : Metric.closedBall (0 : Fin 0 → ℝ) 1 = Set.univ := by
    ext v
    simp [Subsingleton.elim v 0]
  have hsphere0 : Metric.sphere (0 : Fin 0 → ℝ) 1 = ∅ := by
    ext v
    simp only [Metric.mem_sphere, mem_empty_iff_false, iff_false, Subsingleton.elim v 0, dist_self]
    exact zero_ne_one
  exact ⟨Topology.CWComplex.mk cell map
    (fun n i => by
      cases n with
      | zero => exact hball0.symm
      | succ k => exact PEmpty.elim i)
    (fun n i => by
      cases n with
      | zero => exact continuous_const.continuousOn
      | succ k => exact PEmpty.elim i)
    (fun n i => by
      cases n with
      | zero => exact continuous_const.continuousOn
      | succ k => exact PEmpty.elim i)
    (by
      rintro ⟨n₁, i₁⟩ _ ⟨n₂, i₂⟩ _ hne
      cases n₁ with
      | succ k => exact PEmpty.elim i₁
      | zero =>
          cases n₂ with
          | succ k => exact PEmpty.elim i₂
          | zero =>
              have hi : i₁ ≠ i₂ := fun h => hne (Sigma.ext rfl (heq_of_eq h))
              refine Set.disjoint_left.2 fun x hx₁ hx₂ => hi ?_
              rcases hx₁ with ⟨_, _, rfl⟩
              rcases hx₂ with ⟨_, _, hEq⟩
              exact hEq.symm)
    (fun n i => by
      cases n with
      | zero =>
          refine ⟨fun _ => ∅, ?_⟩
          rw [hsphere0]
          exact Set.mapsTo_empty _ _
      | succ k => exact PEmpty.elim i)
    (fun A _ _ => isClosed_discrete A)
    (by
      ext w
      simp only [mem_iUnion, mem_univ, iff_true]
      refine ⟨0, w, ?_⟩
      rw [hcball0]
      exact ⟨Fin.elim0, trivial, rfl⟩)⟩

private theorem hasCWHomotopyType_s0 : HasCWHomotopyType s0Space.{u} :=
  ⟨ULift.{u} Bool, inferInstance, nonempty_cwComplex_of_discrete (ULift.{u} Bool),
    ⟨ContinuousMap.HomotopyEquiv.refl (ULift.{u} Bool)⟩⟩

private theorem hasCWHomotopyType_i : HasCWHomotopyType iSpace.{u} := by
  refine ⟨PUnit.{u + 1}, inferInstance, nonempty_cwComplex_of_discrete PUnit.{u + 1}, ⟨?_⟩⟩
  refine
    { toFun := ⟨fun _ => PUnit.unit, continuous_const⟩
      invFun := ⟨fun _ => ULift.up 0, continuous_const⟩
      left_inv :=
        ⟨{ toFun := fun tx =>
             ULift.up (projIcc (0 : ℝ) 1 zero_le_one ((tx.1 : ℝ) * (tx.2.down : ℝ)))
           continuous_toFun :=
             continuous_uliftUp.comp (continuous_projIcc.comp
               ((continuous_subtype_val.comp continuous_fst).mul
                 (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_snd))))
           map_zero_left := fun x => by
             apply ULift.ext
             have hmul : ((0 : unitInterval) : ℝ) * (x.down : ℝ) = 0 := zero_mul (x.down : ℝ)
             exact (congrArg (projIcc (0 : ℝ) 1 zero_le_one) hmul).trans
               (projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩)
           map_one_left := fun x => by
             apply ULift.ext
             have hmul : ((1 : unitInterval) : ℝ) * (x.down : ℝ) = (x.down : ℝ) :=
               one_mul (x.down : ℝ)
             exact (congrArg (projIcc (0 : ℝ) 1 zero_le_one) hmul).trans
               (projIcc_of_mem zero_le_one x.down.2) }⟩
      right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }

private theorem isWellPointed_s0 : IsWellPointed s0Space.{u} := by
  intro Y _ φ G _ hG hG0
  let G' : ULift.{u} Bool × unitInterval → Y := fun bt =>
    if bt.1.down then φ (ULift.up true) else G (PUnit.unit, bt.2)
  have hcont : Continuous G' :=
    continuous_bool_if (continuous_uliftDown.comp continuous_fst) continuous_const
      (hG.comp (continuous_const.prodMk continuous_snd))
  refine ⟨G', hcont, fun b => ?_, fun _ t => rfl⟩
  rcases b with ⟨false | true⟩
  · exact hG0 PUnit.unit
  · rfl

/-- Helper: clamped real into `unitInterval`. -/
private noncomputable def clamp01 (r : ℝ) : unitInterval :=
  projIcc (0 : ℝ) 1 zero_le_one r

private theorem clamp01_eq {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : (clamp01 r : ℝ) = r :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨h0, h1⟩)

private theorem clamp01_zero : clamp01 0 = 0 :=
  Subtype.ext (clamp01_eq le_rfl zero_le_one)

private theorem clamp01_one : clamp01 1 = 1 :=
  Subtype.ext (clamp01_eq zero_le_one le_rfl)

private theorem continuous_clamp01 : Continuous clamp01 := by
  unfold clamp01
  exact continuous_projIcc

private theorem isWellPointed_i : IsWellPointed iSpace.{u} := by
  intro Y _ φ G hφ hG hG0
  let leftFn : ULift.{u} unitInterval × unitInterval → Y := fun xt =>
    G (PUnit.unit, clamp01 (((xt.2 : ℝ) - 2 * (xt.1.down : ℝ)) / (1 - (xt.1.down : ℝ))))
  let rightFn : ULift.{u} unitInterval × unitInterval → Y := fun xt =>
    φ (ULift.up (clamp01 ((2 * (xt.1.down : ℝ) - (xt.2 : ℝ)) / (2 - (xt.2 : ℝ)))))
  let G' : ULift.{u} unitInterval × unitInterval → Y := fun xt =>
    if 2 * (xt.1.down : ℝ) ≤ (xt.2 : ℝ) then leftFn xt else rightFn xt
  have hx : Continuous (fun xt : ULift.{u} unitInterval × unitInterval => (xt.1.down : ℝ)) :=
    continuous_subtype_val.comp (continuous_uliftDown.comp continuous_fst)
  have ht : Continuous (fun xt : ULift.{u} unitInterval × unitInterval => (xt.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hcontL : ContinuousOn leftFn
      {xt : ULift.{u} unitInterval × unitInterval | 2 * (xt.1.down : ℝ) ≤ (xt.2 : ℝ)} := by
    have hden : ∀ xt ∈ {xt : ULift.{u} unitInterval × unitInterval |
        2 * (xt.1.down : ℝ) ≤ (xt.2 : ℝ)}, (1 : ℝ) - (xt.1.down : ℝ) ≠ 0 := by
      intro xt hxt
      have hle : 2 * (xt.1.down : ℝ) ≤ (xt.2 : ℝ) := hxt
      have ht1 : (xt.2 : ℝ) ≤ 1 := xt.2.2.2
      linarith
    have hdiv : ContinuousOn
        (fun xt : ULift.{u} unitInterval × unitInterval =>
          ((xt.2 : ℝ) - 2 * (xt.1.down : ℝ)) / (1 - (xt.1.down : ℝ)))
        {xt | 2 * (xt.1.down : ℝ) ≤ (xt.2 : ℝ)} :=
      (ht.sub (continuous_const.mul hx)).continuousOn.div
        (continuous_const.sub hx).continuousOn hden
    exact hG.comp_continuousOn
      (continuousOn_const.prodMk (continuous_clamp01.comp_continuousOn hdiv))
  have hcontR : Continuous rightFn := by
    have hdiv : Continuous (fun xt : ULift.{u} unitInterval × unitInterval =>
        (2 * (xt.1.down : ℝ) - (xt.2 : ℝ)) / (2 - (xt.2 : ℝ))) :=
      (continuous_const.mul hx |>.sub ht).div (continuous_const.sub ht) fun xt => by
        have ht1 : (xt.2 : ℝ) ≤ 1 := xt.2.2.2
        linarith
    exact hφ.comp (continuous_uliftUp.comp (continuous_clamp01.comp hdiv))
  have hcont : Continuous G' := by
    refine continuous_of_closed_cover_le (continuous_const.mul hx) ht hcontL hcontR.continuousOn
      fun xt hEq => ?_
    dsimp only [leftFn, rightFn]
    have h1 : ((xt.2 : ℝ) - 2 * (xt.1.down : ℝ)) / (1 - (xt.1.down : ℝ)) = 0 := by
      rw [hEq, sub_self, zero_div]
    have h2 : (2 * (xt.1.down : ℝ) - (xt.2 : ℝ)) / (2 - (xt.2 : ℝ)) = 0 := by
      rw [hEq, sub_self, zero_div]
    rw [h1, h2, clamp01_zero]
    exact hG0 PUnit.unit
  refine ⟨G', hcont, fun x => ?_, fun _ t => ?_⟩
  · dsimp only [G', leftFn, rightFn]
    have hx0 : 0 ≤ (x.down : ℝ) := x.down.2.1
    have hx1 : (x.down : ℝ) ≤ 1 := x.down.2.2
    split_ifs with h
    · have hxz : (x.down : ℝ) = 0 := by
        change 2 * (x.down : ℝ) ≤ 0 at h
        linarith
      have hxEq : x = ULift.up 0 := ULift.ext _ _ (Subtype.ext hxz)
      subst hxEq
      have hz : ((0 : ℝ) - 2 * (0 : ℝ)) / (1 - (0 : ℝ)) = 0 := by norm_num
      change G (PUnit.unit, clamp01 (((0 : ℝ) - 2 * 0) / (1 - 0))) = φ (ULift.up 0)
      rw [hz, clamp01_zero]
      exact hG0 PUnit.unit
    · have hval : (2 * (x.down : ℝ) - 0) / (2 - 0) = (x.down : ℝ) := by ring
      have hc : clamp01 (x.down : ℝ) = x.down := Subtype.ext (clamp01_eq hx0 hx1)
      change φ (ULift.up (clamp01 ((2 * (x.down : ℝ) - 0) / (2 - 0)))) = φ x
      rw [hval, hc]
  · change (if 2 * ((0 : unitInterval) : ℝ) ≤ (t : ℝ) then
        G (PUnit.unit, clamp01 (((t : ℝ) - 2 * 0) / (1 - 0)))
      else
        φ (ULift.up (clamp01 ((2 * 0 - (t : ℝ)) / (2 - (t : ℝ)))))) = G (PUnit.unit, t)
    have hle : (2 : ℝ) * ((0 : unitInterval) : ℝ) ≤ (t : ℝ) := by
      change 2 * (0 : ℝ) ≤ (t : ℝ)
      linarith [t.2.1]
    rw [if_pos hle]
    have hval : ((t : ℝ) - 2 * 0) / (1 - 0) = (t : ℝ) := by ring
    have hc : clamp01 (t : ℝ) = t := Subtype.ext (clamp01_eq t.2.1 t.2.2)
    rw [hval, hc]

private theorem isNice_s0 : IsNiceBasedSpace s0Space.{u} :=
  ⟨isCompactlyGenerated_s0, inferInstance, isWellPointed_s0, hasCWHomotopyType_s0⟩

private theorem isNice_i : IsNiceBasedSpace iSpace.{u} :=
  ⟨isCompactlyGenerated_i, inferInstance, isWellPointed_i, hasCWHomotopyType_i⟩

/-- Unbased homotopy extension property for `jMap : S^0 ↪ I`, via radial projection from
`(1/2, 2)`. -/
private theorem hasHomotopyExtension_jMap : HasHomotopyExtension jMap.{u}.toFun := by
  intro Y _ φ G hφ hG hG0
  let fL : ULift.{u} unitInterval × unitInterval → Y := fun xt =>
    G (ULift.up false,
      clamp01 (2 - (2 - (xt.2 : ℝ)) / (1 - 2 * (xt.1.down : ℝ))))
  let fM : ULift.{u} unitInterval × unitInterval → Y := fun xt =>
    φ (ULift.up (clamp01 (1 / 2 + (2 * (xt.1.down : ℝ) - 1) / (2 - (xt.2 : ℝ)))))
  let fR : ULift.{u} unitInterval × unitInterval → Y := fun xt =>
    G (ULift.up true,
      clamp01 (2 - (2 - (xt.2 : ℝ)) / (2 * (xt.1.down : ℝ) - 1)))
  let midR : ULift.{u} unitInterval × unitInterval → Y := fun xt =>
    if 4 * (1 - (xt.1.down : ℝ)) ≤ (xt.2 : ℝ) then fR xt else fM xt
  let G' : ULift.{u} unitInterval × unitInterval → Y := fun xt =>
    if 4 * (xt.1.down : ℝ) ≤ (xt.2 : ℝ) then fL xt else midR xt
  have hx : Continuous (fun xt : ULift.{u} unitInterval × unitInterval => (xt.1.down : ℝ)) :=
    continuous_subtype_val.comp (continuous_uliftDown.comp continuous_fst)
  have ht : Continuous (fun xt : ULift.{u} unitInterval × unitInterval => (xt.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hcontM : Continuous fM := by
    have hdiv : Continuous (fun xt : ULift.{u} unitInterval × unitInterval =>
        1 / 2 + (2 * (xt.1.down : ℝ) - 1) / (2 - (xt.2 : ℝ))) :=
      continuous_const.add <|
        ((continuous_const.mul hx).sub continuous_const).div (continuous_const.sub ht) fun xt => by
          have ht1 : (xt.2 : ℝ) ≤ 1 := xt.2.2.2
          linarith
    exact hφ.comp (continuous_uliftUp.comp (continuous_clamp01.comp hdiv))
  have hcontR : ContinuousOn fR
      {xt : ULift.{u} unitInterval × unitInterval |
        4 * (1 - (xt.1.down : ℝ)) ≤ (xt.2 : ℝ)} := by
    have hdiv : ContinuousOn
        (fun xt : ULift.{u} unitInterval × unitInterval =>
          2 - (2 - (xt.2 : ℝ)) / (2 * (xt.1.down : ℝ) - 1))
        {xt | 4 * (1 - (xt.1.down : ℝ)) ≤ (xt.2 : ℝ)} :=
      continuousOn_const.sub <|
        (continuous_const.sub ht).continuousOn.div
          ((continuous_const.mul hx).sub continuous_const).continuousOn fun xt hxt => by
            have hle : 4 * (1 - (xt.1.down : ℝ)) ≤ (xt.2 : ℝ) := hxt
            have ht1 : (xt.2 : ℝ) ≤ 1 := xt.2.2.2
            linarith
    exact hG.comp_continuousOn
      (continuousOn_const.prodMk (continuous_clamp01.comp_continuousOn hdiv))
  have hcontMidR : Continuous midR :=
    continuous_of_closed_cover_le (continuous_const.mul (continuous_const.sub hx)) ht
      hcontR hcontM.continuousOn fun xt hEq => by
        have ht1 : (xt.2 : ℝ) ≤ 1 := xt.2.2.2
        have hden : 2 * (xt.1.down : ℝ) - 1 ≠ 0 := by linarith
        have hden2 : (2 : ℝ) - (xt.2 : ℝ) ≠ 0 := by linarith
        have h2eq : 2 - (xt.2 : ℝ) = 2 * (2 * (xt.1.down : ℝ) - 1) := by linarith
        have hv1 : 2 - (2 - (xt.2 : ℝ)) / (2 * (xt.1.down : ℝ) - 1) = 0 := by
          rw [h2eq, mul_div_cancel_right₀ 2 hden, sub_self]
        have hv2 : 1 / 2 + (2 * (xt.1.down : ℝ) - 1) / (2 - (xt.2 : ℝ)) = 1 := by
          have hhalf : (2 * (xt.1.down : ℝ) - 1) / (2 - (xt.2 : ℝ)) = 1 / 2 := by
            rw [div_eq_iff hden2]
            linarith
          rw [hhalf]
          norm_num
        dsimp only [fR, fM]
        rw [hv1, hv2, clamp01_zero, clamp01_one]
        exact hG0 (ULift.up true)
  have hcontL : ContinuousOn fL
      {xt : ULift.{u} unitInterval × unitInterval | 4 * (xt.1.down : ℝ) ≤ (xt.2 : ℝ)} := by
    have hdiv : ContinuousOn
        (fun xt : ULift.{u} unitInterval × unitInterval =>
          2 - (2 - (xt.2 : ℝ)) / (1 - 2 * (xt.1.down : ℝ)))
        {xt | 4 * (xt.1.down : ℝ) ≤ (xt.2 : ℝ)} :=
      continuousOn_const.sub <|
        (continuous_const.sub ht).continuousOn.div
          (continuous_const.sub (continuous_const.mul hx)).continuousOn fun xt hxt => by
            have hle : 4 * (xt.1.down : ℝ) ≤ (xt.2 : ℝ) := hxt
            have ht1 : (xt.2 : ℝ) ≤ 1 := xt.2.2.2
            linarith
    exact hG.comp_continuousOn
      (continuousOn_const.prodMk (continuous_clamp01.comp_continuousOn hdiv))
  have hcont : Continuous G' := by
    refine continuous_of_closed_cover_le (continuous_const.mul hx) ht hcontL hcontMidR.continuousOn
      fun xt hEq => ?_
    have ht1 : (xt.2 : ℝ) ≤ 1 := xt.2.2.2
    have hnotR : ¬ (4 * (1 - (xt.1.down : ℝ)) ≤ (xt.2 : ℝ)) := by linarith
    have hden : 1 - 2 * (xt.1.down : ℝ) ≠ 0 := by linarith
    have hden2 : (2 : ℝ) - (xt.2 : ℝ) ≠ 0 := by linarith
    have h2eq : 2 - (xt.2 : ℝ) = 2 * (1 - 2 * (xt.1.down : ℝ)) := by linarith
    have hv1 : 2 - (2 - (xt.2 : ℝ)) / (1 - 2 * (xt.1.down : ℝ)) = 0 := by
      rw [h2eq, mul_div_cancel_right₀ 2 hden, sub_self]
    have hv2 : 1 / 2 + (2 * (xt.1.down : ℝ) - 1) / (2 - (xt.2 : ℝ)) = 0 := by
      have hhalf : (2 * (xt.1.down : ℝ) - 1) / (2 - (xt.2 : ℝ)) = -(1 / 2) := by
        rw [div_eq_iff hden2]
        linarith
      rw [hhalf]
      norm_num
    dsimp only [fL, midR, fM]
    rw [if_neg hnotR, hv1, hv2, clamp01_zero]
    exact hG0 (ULift.up false)
  refine ⟨G', hcont, fun x => ?_, fun a t => ?_⟩
  · have hx0 : 0 ≤ (x.down : ℝ) := x.down.2.1
    have hx1 : (x.down : ℝ) ≤ 1 := x.down.2.2
    dsimp only [G', midR, fL, fR, fM]
    by_cases hL : 4 * (x.down : ℝ) ≤ ((0 : unitInterval) : ℝ)
    · rw [if_pos hL]
      have hxz : (x.down : ℝ) = 0 := by
        change 4 * (x.down : ℝ) ≤ 0 at hL
        linarith
      have hxEq : x = ULift.up 0 := ULift.ext _ _ (Subtype.ext hxz)
      subst hxEq
      have hv : (2 : ℝ) - (2 - 0) / (1 - 2 * 0) = 0 := by norm_num
      change G (ULift.up false, clamp01 (2 - (2 - 0) / (1 - 2 * 0))) = φ (ULift.up 0)
      rw [hv, clamp01_zero]
      exact hG0 (ULift.up false)
    · rw [if_neg hL]
      by_cases hR : 4 * (1 - (x.down : ℝ)) ≤ ((0 : unitInterval) : ℝ)
      · rw [if_pos hR]
        have hx1eq : (x.down : ℝ) = 1 := by
          change 4 * (1 - (x.down : ℝ)) ≤ 0 at hR
          linarith
        have hxEq : x = ULift.up 1 := ULift.ext _ _ (Subtype.ext hx1eq)
        subst hxEq
        have hv : (2 : ℝ) - (2 - 0) / (2 * 1 - 1) = 0 := by norm_num
        change G (ULift.up true, clamp01 (2 - (2 - 0) / (2 * 1 - 1))) = φ (ULift.up 1)
        rw [hv, clamp01_zero]
        exact hG0 (ULift.up true)
      · rw [if_neg hR]
        have hv : (1 : ℝ) / 2 + (2 * (x.down : ℝ) - 1) / (2 - 0) = (x.down : ℝ) := by ring
        have hc : clamp01 (x.down : ℝ) = x.down := Subtype.ext (clamp01_eq hx0 hx1)
        change φ (ULift.up (clamp01 (1 / 2 + (2 * (x.down : ℝ) - 1) / (2 - 0)))) = φ x
        rw [hv, hc]
  · have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    rcases a with ⟨false | true⟩
    · change G' (ULift.up 0, t) = G (ULift.up false, t)
      dsimp only [G', fL]
      have hL : (4 : ℝ) * ((0 : unitInterval) : ℝ) ≤ (t : ℝ) := by
        change 4 * (0 : ℝ) ≤ (t : ℝ)
        linarith
      rw [if_pos hL]
      have hv : 2 - (2 - (t : ℝ)) / (1 - 2 * ((0 : unitInterval) : ℝ)) = (t : ℝ) := by
        change 2 - (2 - (t : ℝ)) / (1 - 2 * 0) = (t : ℝ)
        ring
      rw [hv, show clamp01 (t : ℝ) = t from Subtype.ext (clamp01_eq ht0 ht1)]
    · change G' (ULift.up 1, t) = G (ULift.up true, t)
      dsimp only [G', midR, fR]
      have hnotL : ¬ ((4 : ℝ) * ((1 : unitInterval) : ℝ) ≤ (t : ℝ)) := by
        change ¬ (4 * (1 : ℝ) ≤ (t : ℝ))
        linarith
      have hR : (4 : ℝ) * (1 - ((1 : unitInterval) : ℝ)) ≤ (t : ℝ) := by
        change 4 * (1 - (1 : ℝ)) ≤ (t : ℝ)
        linarith
      rw [if_neg hnotL, if_pos hR]
      have hv : 2 - (2 - (t : ℝ)) / (2 * ((1 : unitInterval) : ℝ) - 1) = (t : ℝ) := by
        change 2 - (2 - (t : ℝ)) / (2 * 1 - 1) = (t : ℝ)
        ring
      rw [hv, show clamp01 (t : ℝ) = t from Subtype.ext (clamp01_eq ht0 ht1)]

private theorem isPointedCofibration_jMap : IsPointedCofibration jMap.{u} := by
  refine ⟨hasHomotopyExtension_jMap, fun Y φ G hG hG0 hGbase => ?_⟩
  obtain ⟨G', hcont, h0, hj⟩ := hasHomotopyExtension_jMap Y.Carrier φ.toFun G
    φ.continuous_toFun hG hG0
  refine ⟨G', hcont, h0, hj, fun t => ?_⟩
  change G' (jMap.toFun (ULift.up false), t) = Y.base
  rw [hj (ULift.up false) t, hGbase t]

/-! ## Part 2: The constant square, the generator `ξ`, and the winding-number obstruction -/

private def constF : PointedMap s0Space.{u} s0Space.{u} where
  toFun _ := ULift.up false
  continuous_toFun := continuous_const
  map_base := rfl

private def constG : PointedMap iSpace.{u} iSpace.{u} where
  toFun _ := ULift.up 0
  continuous_toFun := continuous_const
  map_base := rfl

private def constH :
    PointedHomotopy (constG.{u}.comp jMap.{u}) (jMap.{u}.comp constF.{u}) where
  toFun _ := ULift.up 0
  continuous_toFun := continuous_const
  map_zero _ := rfl
  map_one _ := rfl
  map_base _ := rfl

private theorem continuous_scaleLower : Continuous scaleLower :=
  continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)

private theorem continuous_scaleUpper : Continuous scaleUpper :=
  continuous_projIcc.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)

private theorem scaleLower_zero : scaleLower 0 = 0 :=
  (congrArg (projIcc (0 : ℝ) 1 zero_le_one) (mul_zero (2 : ℝ))).trans
    (projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩)

private theorem scaleLower_half {t : unitInterval} (h : 2 * (t : ℝ) = 1) : scaleLower t = 1 :=
  (congrArg (projIcc (0 : ℝ) 1 zero_le_one) h).trans
    (projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩)

private theorem scaleUpper_half {t : unitInterval} (h : 2 * (t : ℝ) = 1) : scaleUpper t = 0 :=
  (congrArg (projIcc (0 : ℝ) 1 zero_le_one)
    ((congrArg (· - (1 : ℝ)) h).trans (sub_self (1 : ℝ)))).trans
    (projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩)

private theorem scaleUpper_one : scaleUpper 1 = 1 :=
  (congrArg (projIcc (0 : ℝ) 1 zero_le_one) (by norm_num : (2 : ℝ) * 1 - 1 = 1)).trans
    (projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩)

/-- Fundamental loop `γ : I → C_{jMap}` traversing `[0, 1]` on `[0, 1/2]` and the cone over `true`
on `[1/2, 1]`. -/
private noncomputable def fundLoop (s : unitInterval) : (MappingCone jMap.{u}).Carrier :=
  if 2 * (s : ℝ) ≤ 1 then
    Quot.mk (ConeRel jMap.{u}) (Sum.inl (ULift.up (scaleLower s)))
  else
    Quot.mk (ConeRel jMap.{u}) (Sum.inr (ULift.up true, scaleUpper s))

private theorem continuous_fundLoop : Continuous fundLoop.{u} := by
  refine Continuous.if_le
    (continuous_quot_mk.comp (continuous_inl.comp (continuous_uliftUp.comp continuous_scaleLower)))
    (continuous_quot_mk.comp (continuous_inr.comp
      (continuous_const.prodMk continuous_scaleUpper)))
    (continuous_const.mul continuous_subtype_val)
    continuous_const
    fun s hs => ?_
  rw [scaleLower_half hs, scaleUpper_half hs]
  exact Quot.sound (ConeRel.attach (j := jMap.{u}) (ULift.up true))

private theorem fundLoop_zero : fundLoop.{u} 0 = (MappingCone jMap.{u}).base :=
  have hle : (2 : ℝ) * ((0 : unitInterval) : ℝ) ≤ 1 := by
    change 2 * (0 : ℝ) ≤ 1
    norm_num
  (if_pos hle).trans
    (congrArg (fun r => Quot.mk (ConeRel jMap.{u}) (Sum.inl (ULift.up r))) scaleLower_zero)

private theorem fundLoop_one : fundLoop.{u} 1 = (MappingCone jMap.{u}).base :=
  have hnot : ¬ ((2 : ℝ) * ((1 : unitInterval) : ℝ) ≤ 1) := by
    change ¬ (2 * (1 : ℝ) ≤ 1)
    norm_num
  (if_neg hnot).trans
    ((congrArg (fun r => Quot.mk (ConeRel jMap.{u}) (Sum.inr (ULift.up true, r)))
        scaleUpper_one).trans
      (Quot.sound (ConeRel.tip (j := jMap.{u}) (ULift.up true))))

/-- The degree-1 based map `ξ : Σ S^0 → C_{jMap}` sending `(true, s)` to `fundLoop s`. -/
private noncomputable def xiMap :
    PointedMap (ReducedSusp s0Space.{u}) (MappingCone jMap.{u}) where
  toFun :=
    Quot.lift
      (fun bt : ULift.{u} Bool × unitInterval =>
        if bt.1.down then fundLoop.{u} bt.2 else (MappingCone jMap.{u}).base)
      fun _ _ r => by
        cases r with
        | zero a =>
            rcases a with ⟨false | true⟩
            · rfl
            · exact fundLoop_zero
        | one a =>
            rcases a with ⟨false | true⟩
            · rfl
            · exact fundLoop_one
        | base _ => rfl
  continuous_toFun :=
    continuous_quot_lift _
      (continuous_bool_if (continuous_uliftDown.comp continuous_fst)
        (continuous_fundLoop.comp continuous_snd) continuous_const)
  map_base := rfl

/-- Projection `toCircle : C_{jMap} → Circle` collapsing `X' = I` to `1` and wrapping the cone over
`true` around `Circle` via `t ↦ Circle.exp (2 π t)`. -/
private noncomputable def toCircle : (MappingCone jMap.{u}).Carrier → Circle :=
  Quot.lift
    (Sum.elim
      (fun _ => (1 : Circle))
      (fun bt : ULift.{u} Bool × unitInterval =>
        if bt.1.down then Circle.exp (2 * Real.pi * (bt.2 : ℝ)) else 1))
    fun _ _ r => by
      cases r with
      | attach a =>
          rcases a with ⟨false | true⟩
          · rfl
          · change (1 : Circle) = Circle.exp (2 * Real.pi * 0)
            rw [mul_zero, Circle.exp_zero]
      | tip a =>
          rcases a with ⟨false | true⟩
          · rfl
          · change Circle.exp (2 * Real.pi * 1) = 1
            rw [mul_one, Circle.exp_two_pi]
      | base _ => rfl

private theorem continuous_toCircle : Continuous toCircle.{u} :=
  continuous_quot_lift _
    (continuous_const.sumElim
      (continuous_bool_if (continuous_uliftDown.comp continuous_fst)
        (Circle.exp.continuous.comp
          (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))
        continuous_const))

private theorem toCircle_base : toCircle.{u} (MappingCone jMap.{u}).base = 1 := rfl

/-- For *every* based homotopy `K` from `constG ∘ jMap` to `jMap ∘ constF`, `toCircle` sends every
point in the image of `whiskerMap jMap jMap constF constG K` to `1 : Circle`. -/
private theorem toCircle_whiskerMap_eq_one
    (K : PointedHomotopy (constG.{u}.comp jMap.{u}) (jMap.{u}.comp constF.{u}))
    (c : (MappingCone jMap.{u}).Carrier) :
    toCircle.{u} ((whiskerMap jMap.{u} jMap.{u} constF.{u} constG.{u} K).toFun c) = 1 := by
  induction c using Quot.ind with
  | _ z =>
      rcases z with x | ⟨a, t⟩
      · rfl
      · exact
          if ht : 2 * (t : ℝ) ≤ 1 then
            congrArg toCircle.{u} (if_pos ht)
          else
            congrArg toCircle.{u} (if_neg ht)

/-- Exact evaluation of `toCircle ∘ (g_K)^ξ ∘ fundLoop` for any homotopy `K`. -/
private theorem toCircle_coact_fundLoop
    (K : PointedHomotopy (constG.{u}.comp jMap.{u}) (jMap.{u}.comp constF.{u}))
    (s : unitInterval) :
    toCircle.{u}
      ((coactionAction jMap.{u}
          (whiskerMap jMap.{u} jMap.{u} constF.{u} constG.{u} K) xiMap.{u}).toFun
        (fundLoop.{u} s)) =
      Circle.exp (2 * Real.pi * max 0 (8 * (s : ℝ) - 7)) := by
  have hs0 : 0 ≤ (s : ℝ) := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  let gK := whiskerMap jMap.{u} jMap.{u} constF.{u} constG.{u} K
  have hloop_le : ∀ {r : unitInterval}, 2 * (r : ℝ) ≤ 1 →
      fundLoop.{u} r = Quot.mk (ConeRel jMap.{u}) (Sum.inl (ULift.up (scaleLower r))) :=
    fun h => if_pos h
  have hloop_gt : ∀ {r : unitInterval}, ¬ 2 * (r : ℝ) ≤ 1 →
      fundLoop.{u} r = Quot.mk (ConeRel jMap.{u}) (Sum.inr (ULift.up true, scaleUpper r)) :=
    fun h => if_neg h
  by_cases h1 : 2 * (s : ℝ) ≤ 1
  · rw [hloop_le h1]
    have hmax : max (0 : ℝ) (8 * (s : ℝ) - 7) = 0 := max_eq_left (by linarith)
    rw [hmax, mul_zero, Circle.exp_zero]
    exact toCircle_whiskerMap_eq_one K
      (Quot.mk (ConeRel jMap.{u}) (Sum.inl (ULift.up (scaleLower s))))
  · rw [hloop_gt h1]
    set t : unitInterval := scaleUpper s
    have ht : (t : ℝ) = 2 * (s : ℝ) - 1 :=
      clamp01_eq (by linarith) (by linarith)
    have hpinch_le : ∀ {r : unitInterval}, 2 * (r : ℝ) ≤ 1 →
        (conePinch jMap.{u}).toFun
            (Quot.mk (ConeRel jMap.{u}) (Sum.inr (ULift.up true, r))) =
          Quot.mk (WedgeRel (MappingCone jMap.{u}) (ReducedSusp s0Space.{u}))
            (Sum.inl (Quot.mk (ConeRel jMap.{u}) (Sum.inr (ULift.up true, scaleLower r)))) :=
      fun h => if_pos h
    have hpinch_gt : ∀ {r : unitInterval}, ¬ 2 * (r : ℝ) ≤ 1 →
        (conePinch jMap.{u}).toFun
            (Quot.mk (ConeRel jMap.{u}) (Sum.inr (ULift.up true, r))) =
          Quot.mk (WedgeRel (MappingCone jMap.{u}) (ReducedSusp s0Space.{u}))
            (Sum.inr (Quot.mk (SuspRel s0Space.{u}) (ULift.up true, scaleUpper r))) :=
      fun h => if_neg h
    by_cases h2 : 2 * (t : ℝ) ≤ 1
    · have hstep :
          (coactionAction jMap.{u} gK xiMap.{u}).toFun
              (Quot.mk (ConeRel jMap.{u}) (Sum.inr (ULift.up true, t))) =
            gK.toFun (Quot.mk (ConeRel jMap.{u}) (Sum.inr (ULift.up true, scaleLower t))) :=
        congrArg (fun w => (foldMap _).toFun ((wedgeMap gK xiMap.{u}).toFun w)) (hpinch_le h2)
      rw [hstep]
      have hmax : max (0 : ℝ) (8 * (s : ℝ) - 7) = 0 := max_eq_left (by linarith)
      rw [hmax, mul_zero, Circle.exp_zero]
      exact toCircle_whiskerMap_eq_one K
        (Quot.mk (ConeRel jMap.{u}) (Sum.inr (ULift.up true, scaleLower t)))
    · have hstep :
          (coactionAction jMap.{u} gK xiMap.{u}).toFun
              (Quot.mk (ConeRel jMap.{u}) (Sum.inr (ULift.up true, t))) =
            xiMap.{u}.toFun (Quot.mk (SuspRel s0Space.{u}) (ULift.up true, scaleUpper t)) :=
        congrArg (fun w => (foldMap _).toFun ((wedgeMap gK xiMap.{u}).toFun w)) (hpinch_gt h2)
      rw [hstep]
      set w : unitInterval := scaleUpper t
      have hw : (w : ℝ) = 4 * (s : ℝ) - 3 := by
        have hw' : (w : ℝ) = 2 * (t : ℝ) - 1 :=
          clamp01_eq (by linarith) (by linarith)
        linarith
      change toCircle.{u} (fundLoop.{u} w) = _
      by_cases h3 : 2 * (w : ℝ) ≤ 1
      · rw [hloop_le h3]
        have hmax : max (0 : ℝ) (8 * (s : ℝ) - 7) = 0 := max_eq_left (by linarith)
        rw [hmax, mul_zero, Circle.exp_zero]
        rfl
      · rw [hloop_gt h3]
        have hsu : (scaleUpper w : ℝ) = 8 * (s : ℝ) - 7 := by
          have hsu' : (scaleUpper w : ℝ) = 2 * (w : ℝ) - 1 :=
            clamp01_eq (by linarith) (by linarith)
          linarith
        have hmax : max (0 : ℝ) (8 * (s : ℝ) - 7) = 8 * (s : ℝ) - 7 :=
          max_eq_right (by linarith)
        change Circle.exp (2 * Real.pi * (scaleUpper w : ℝ)) = _
        rw [hsu, hmax]

/-- Main contradiction: no based homotopy `K` satisfies `g_{constH} ≃_* (g_K)^{xiMap}`. -/
private theorem no_homotopy_for_xiMap :
    ¬ ∃ K : PointedHomotopy (constG.{u}.comp jMap.{u}) (jMap.{u}.comp constF.{u}),
        PointedHomotopic
          (whiskerMap jMap.{u} jMap.{u} constF.{u} constG.{u} constH.{u})
          (coactionAction jMap.{u}
            (whiskerMap jMap.{u} jMap.{u} constF.{u} constG.{u} K) xiMap.{u}) := by
  rintro ⟨K, ⟨Φ⟩⟩
  let gH := whiskerMap jMap.{u} jMap.{u} constF.{u} constG.{u} constH.{u}
  let gKξ := coactionAction jMap.{u}
    (whiskerMap jMap.{u} jMap.{u} constF.{u} constG.{u} K) xiMap.{u}
  let γ₀ : C(unitInterval, Circle) :=
    ⟨fun s => toCircle.{u} (gH.toFun (fundLoop.{u} s)),
      continuous_toCircle.comp (gH.continuous_toFun.comp continuous_fundLoop)⟩
  let γ₁ : C(unitInterval, Circle) :=
    ⟨fun s => toCircle.{u} (gKξ.toFun (fundLoop.{u} s)),
      continuous_toCircle.comp (gKξ.continuous_toFun.comp continuous_fundLoop)⟩
  have hγ₀ : ∀ s : unitInterval, γ₀ s = 1 := fun s =>
    toCircle_whiskerMap_eq_one constH (fundLoop s)
  have hγ₁ : ∀ s : unitInterval, γ₁ s = Circle.exp (2 * Real.pi * max 0 (8 * (s : ℝ) - 7)) :=
    fun s => toCircle_coact_fundLoop K s
  have hHomRel : γ₀.HomotopicRel γ₁ {0, 1} :=
    ⟨{ toFun := fun ts => toCircle.{u} (Φ.toFun (fundLoop.{u} ts.2, ts.1))
       continuous_toFun :=
         continuous_toCircle.comp (Φ.continuous_toFun.comp
           ((continuous_fundLoop.comp continuous_snd).prodMk continuous_fst))
       map_zero_left := fun s => congrArg toCircle.{u} (Φ.map_zero (fundLoop.{u} s))
       map_one_left := fun s => congrArg toCircle.{u} (Φ.map_one (fundLoop.{u} s))
       prop' := fun t s hs => by
         rcases hs with rfl | rfl
         · change toCircle.{u} (Φ.toFun (fundLoop.{u} 0, t)) = γ₀ 0
           rw [fundLoop_zero, Φ.map_base t, toCircle_base, hγ₀ 0]
         · change toCircle.{u} (Φ.toFun (fundLoop.{u} 1, t)) = γ₀ 1
           rw [fundLoop_one, Φ.map_base t, toCircle_base, hγ₀ 1] }⟩
  have hstart₀ : γ₀ 0 = Circle.exp 0 := (hγ₀ 0).trans Circle.exp_zero.symm
  have hstart₁ : γ₁ 0 = Circle.exp 0 := by
    rw [hγ₁ 0]
    congr 1
    have hmax : max (0 : ℝ) (8 * ((0 : unitInterval) : ℝ) - 7) = 0 := by
      change max (0 : ℝ) (8 * 0 - 7) = 0
      norm_num
    rw [hmax, mul_zero]
  have hcov := Circle.isCoveringMap_exp
  have hendEq : hcov.liftPath γ₀ 0 hstart₀ 1 = hcov.liftPath γ₁ 0 hstart₁ 1 :=
    hcov.liftPath_apply_one_eq_of_homotopicRel hHomRel 0 hstart₀ hstart₁
  let θ₀ : unitInterval → ℝ := fun _ => 0
  have hlift₀ : ⇑(hcov.liftPath γ₀ 0 hstart₀) = θ₀ :=
    hcov.eq_of_comp_eq (hcov.liftPath γ₀ 0 hstart₀).continuous continuous_const
      (funext fun s =>
        (congrFun (hcov.liftPath_lifts γ₀ 0 hstart₀) s).trans
          ((hγ₀ s).trans Circle.exp_zero.symm))
      0 (hcov.liftPath_zero γ₀ 0 hstart₀)
  let θ₁ : unitInterval → ℝ := fun s => 2 * Real.pi * max 0 (8 * (s : ℝ) - 7)
  have hθ₁cont : Continuous θ₁ :=
    continuous_const.mul
      (continuous_const.max ((continuous_const.mul continuous_subtype_val).sub continuous_const))
  have hθ₁zero : θ₁ 0 = 0 := by
    dsimp only [θ₁]
    have hmax : max (0 : ℝ) (8 * ((0 : unitInterval) : ℝ) - 7) = 0 := by
      change max (0 : ℝ) (8 * 0 - 7) = 0
      norm_num
    rw [hmax, mul_zero]
  have hlift₁ : ⇑(hcov.liftPath γ₁ 0 hstart₁) = θ₁ :=
    hcov.eq_of_comp_eq (hcov.liftPath γ₁ 0 hstart₁).continuous hθ₁cont
      (funext fun s =>
        (congrFun (hcov.liftPath_lifts γ₁ 0 hstart₁) s).trans (hγ₁ s))
      0 ((hcov.liftPath_zero γ₁ 0 hstart₁).trans hθ₁zero.symm)
  have h0eq : (0 : ℝ) = θ₁ 1 := by
    calc (0 : ℝ) = θ₀ 1 := rfl
      _ = hcov.liftPath γ₀ 0 hstart₀ 1 := (congrFun hlift₀ 1).symm
      _ = hcov.liftPath γ₁ 0 hstart₁ 1 := hendEq
      _ = θ₁ 1 := congrFun hlift₁ 1
  have hθ₁one : θ₁ 1 = 2 * Real.pi := by
    dsimp only [θ₁]
    have hmax : max (0 : ℝ) (8 * ((1 : unitInterval) : ℝ) - 7) = 1 := by
      change max (0 : ℝ) (8 * 1 - 7) = 1
      norm_num
    rw [hmax, mul_one]
  rw [hθ₁one] at h0eq
  exact Real.two_pi_pos.ne h0eq

end OMA.P_mo_196437

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_196437.main) := fun h =>
  OMA.P_mo_196437.no_homotopy_for_xiMap
    (h OMA.P_mo_196437.s0Space OMA.P_mo_196437.iSpace
      OMA.P_mo_196437.s0Space OMA.P_mo_196437.iSpace
      OMA.P_mo_196437.isNice_s0 OMA.P_mo_196437.isNice_i
      OMA.P_mo_196437.isNice_s0 OMA.P_mo_196437.isNice_i
      OMA.P_mo_196437.jMap OMA.P_mo_196437.jMap
      OMA.P_mo_196437.isPointedCofibration_jMap OMA.P_mo_196437.isPointedCofibration_jMap
      OMA.P_mo_196437.constF OMA.P_mo_196437.constG
      OMA.P_mo_196437.constH OMA.P_mo_196437.xiMap)
