import OMAStatements.S_mo_140143
import Mathlib

/-!
A finite classifying space and its connected covering can be transported to
small carriers. On a proper metric model, unique midpoints determine every
geodesic, and finite bounded orbit displacement plus a bounded orbit net gives
a proper cocompact isometric action.
-/

namespace OMA.R_mo_140143_R1

open OMA.S_mo_140143 Set Metric Topology

private theorem small_of_cw {X : Type*} [TopologicalSpace X]
    [CWComplex (univ : Set X)] [CWComplex.Finite (univ : Set X)] : Small.{0} X := by
  let I := Σ n, Topology.CWComplex.cell (univ : Set X) n
  let _ (n : ℕ) : Finite (Topology.CWComplex.cell (univ : Set X) n) :=
    CWComplex.FiniteType.finite_cell (C := (univ : Set X)) n
  let _ : ∀ n, Small.{0} (Topology.CWComplex.cell (univ : Set X) n) := fun _ => inferInstance
  let _ : Small.{0} I := inferInstance
  apply small_of_surjective (f := fun z : Σ i : I, Fin i.1 → ℝ => CWComplex.map z.1.1 z.1.2 z.2)
  intro x
  have hx : x ∈ ⋃ n, ⋃ j : Topology.CWComplex.cell (univ : Set X) n,
      CWComplex.closedCell (C := (univ : Set X)) n j := by
    exact (CWComplex.union (C := (univ : Set X))).symm ▸ Set.mem_univ x
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hn
  obtain ⟨y, _, hy⟩ := hj
  exact ⟨⟨⟨n, j⟩, y⟩, hy⟩

private def pullMap {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (a : PartialEquiv Z Y) : PartialEquiv Z X where
  toFun := e.symm ∘ a
  invFun := a.symm ∘ e
  source := a.source
  target := e ⁻¹' a.target
  map_source' z hz := by simpa using a.map_source hz
  map_target' _ hx := a.map_target hx
  left_inv' z hz := by simpa using a.left_inv hz
  right_inv' x hx := by simpa using congrArg e.symm (a.right_inv hx)

private theorem pullMap_image {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (a : PartialEquiv Z Y) (s : Set Z) :
    pullMap e a '' s = e ⁻¹' (a '' s) := by
  change (e.symm ∘ a) '' s = _
  rw [image_comp]
  exact e.toEquiv.image_symm_eq_preimage _

private noncomputable abbrev pullCW {X : Type} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CWComplex (univ : Set Y)] [CWComplex.Finite (univ : Set Y)] (e : X ≃ₜ Y) :
    CWComplex (univ : Set X) := by
  let J (n : ℕ) := Topology.CWComplex.cell (univ : Set Y) n
  let _ (n : ℕ) : Finite (J n) := CWComplex.FiniteType.finite_cell (C := (univ : Set Y)) n
  let _ (n : ℕ) : Small.{0} (J n) := inferInstance
  let B (n : ℕ) := Shrink.{0} (J n)
  let q (n : ℕ) : B n ≃ J n := (equivShrink.{0} _).symm
  let a (n : ℕ) (i : B n) := pullMap e (CWComplex.map n (q n i))
  have hb : ∀ᶠ n in Filter.atTop, IsEmpty (B n) :=
    (CWComplex.FiniteDimensional.eventually_isEmpty_cell (C := (univ : Set Y))).mono fun n h =>
      ⟨fun i => h.false (q n i)⟩
  have hf (n : ℕ) : Finite (B n) := Finite.of_injective (q n) (q n).injective
  refine CWComplex.mkFinite univ B a hb hf (fun n i => CWComplex.source_eq n (q n i)) ?_ ?_ ?_ ?_ ?_
  · intro n i
    exact e.symm.continuous.comp_continuousOn (CWComplex.continuousOn n (q n i))
  · intro n i
    exact (CWComplex.continuousOn_symm n (q n i)).comp e.continuous.continuousOn fun _ hx => hx
  · intro i _ j _ hij
    have hne : (⟨i.1, q i.1 i.2⟩ : Σ n, J n) ≠ ⟨j.1, q j.1 j.2⟩ :=
      fun h => hij ((Equiv.sigmaCongrRight q).injective h)
    simp only [a, pullMap_image]
    exact (CWComplex.pairwiseDisjoint' (C := (univ : Set Y)) (mem_univ _) (mem_univ _) hne).preimage e
  · intro n i x hx
    obtain ⟨F, hF⟩ := CWComplex.mapsTo n (q n i)
    obtain ⟨m, hm⟩ := mem_iUnion.mp (hF hx)
    obtain ⟨hmn, hm⟩ := mem_iUnion.mp hm
    obtain ⟨j, hj⟩ := mem_iUnion.mp hm
    obtain ⟨_, hj⟩ := mem_iUnion.mp hj
    refine mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨hmn, mem_iUnion.mpr ⟨(q m).symm j, ?_⟩⟩⟩
    dsimp only [a]
    rw [pullMap_image]
    change e (e.symm (CWComplex.map n (q n i) x)) ∈
      (CWComplex.map m (q m ((q m).symm j))) '' closedBall 0 1
    rw [e.apply_symm_apply, (q m).apply_symm_apply]
    exact hj
  · ext x
    simp only [a, pullMap_image, mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    have hx : e x ∈ ⋃ n, ⋃ j : J n, CWComplex.closedCell (C := (univ : Set Y)) n j := by
      exact (CWComplex.union (C := (univ : Set Y))).symm ▸ Set.mem_univ (e x)
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hn
    refine ⟨n, (q n).symm j, ?_⟩
    rw [(q n).apply_symm_apply]
    exact hj

private theorem pullCW_finite {X : Type} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CWComplex (univ : Set Y)] [CWComplex.Finite (univ : Set Y)] (e : X ≃ₜ Y) :
    (letI := pullCW e; CWComplex.Finite (univ : Set X)) := by
  let J (m : ℕ) := Topology.CWComplex.cell (univ : Set Y) m
  let _ (m : ℕ) : Finite (J m) := CWComplex.FiniteType.finite_cell (C := (univ : Set Y)) m
  let _ (m : ℕ) : Small.{0} (J m) := inferInstance
  let q (m : ℕ) : Shrink.{0} (J m) ≃ J m := (equivShrink.{0} _).symm
  let _ := pullCW e
  let _ : CWComplex.FiniteDimensional (univ : Set X) :=
    ⟨(CWComplex.FiniteDimensional.eventually_isEmpty_cell (C := (univ : Set Y))).mono
      fun m hm => ⟨fun i => hm.false (q m i)⟩⟩
  let _ : CWComplex.FiniteType (univ : Set X) := ⟨fun m => Finite.of_injective (q m) (q m).injective⟩
  exact CWComplex.finite_of_finiteDimensional_finiteType _

private theorem small_of_cover {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    [PathConnectedSpace E] [Small.{0} B] {p : E → B} (hp : IsCoveringMap p) : Small.{0} E := by
  classical
  let b : E := Classical.choice inferInstance
  let γ (x : E) : Path b x := Classical.choice (PathConnectedSpace.joined b x)
  apply small_of_injective (f := fun x => p ∘ γ x)
  intro x y hxy
  have he := hp.eq_of_comp_eq (γ x).continuous (γ y).continuous hxy 0
    ((γ x).source.trans (γ y).source.symm)
  exact (γ x).target.symm.trans ((congrFun he 1).trans (γ y).target)

private noncomputable def piEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) : FundamentalGroup X x ≃* FundamentalGroup Y (e x) := by
  let f := FundamentalGroup.map (⟨e, e.continuous⟩ : C(X, Y)) x
  let g := FundamentalGroup.mapOfEq (⟨e.symm, e.symm.continuous⟩ : C(Y, X)) (e.symm_apply_apply x)
  have hgf : Function.LeftInverse g f := by
    intro q
    change Path.Homotopic.Quotient x x at q
    induction q using Quotient.inductionOn with
    | h p =>
      dsimp only [g]
      rw [FundamentalGroup.mapOfEq_apply]
      change Path.Homotopic.Quotient.mk
        (((p.map e.continuous).map e.symm.continuous).cast (e.symm_apply_apply x).symm
          (e.symm_apply_apply x).symm) = Path.Homotopic.Quotient.mk p
      congr 1
      ext t
      exact e.symm_apply_apply (p t)
  have hfg : Function.RightInverse g f := by
    intro q
    change Path.Homotopic.Quotient (e x) (e x) at q
    induction q using Quotient.inductionOn with
    | h p =>
      let c : C(Y, X) := ⟨e.symm, e.symm.continuous⟩
      have he := FundamentalGroup.mapOfEq_apply c (e.symm_apply_apply x)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
      refine (congrArg f he).trans ?_
      change Path.Homotopic.Quotient.mk
        (((p.map e.symm.continuous).cast (e.symm_apply_apply x).symm
          (e.symm_apply_apply x).symm).map e.continuous) = Path.Homotopic.Quotient.mk p
      congr 1
      ext t
      exact e.apply_symm_apply (p t)
  exact MulEquiv.ofBijective f ⟨hgf.injective, hfg.surjective⟩

private def IsMidpoint {X : Type*} [MetricSpace X] (x y m : X) : Prop :=
  dist x m = dist x y / 2 ∧ dist m y = dist x y / 2

private def Geodesic {X : Type*} [MetricSpace X] (x y : X)
    (γ : Icc (0 : ℝ) (dist x y) → X) : Prop :=
  Isometry γ ∧ γ ⟨0, le_rfl, dist_nonneg⟩ = x ∧ γ ⟨dist x y, dist_nonneg, le_rfl⟩ = y

private theorem geodesic_unique {X : Type*} [MetricSpace X]
    (hm : ∀ x y : X, ∃! m, IsMidpoint x y m)
    {x y : X} {f g : Icc (0 : ℝ) (dist x y) → X}
    (hf : Geodesic x y f) (hg : Geodesic x y g) : f = g := by
  let I := Icc (0 : ℝ) (dist x y)
  let C : Set I := {z | f z = g z}
  let l : I := ⟨0, le_rfl, dist_nonneg⟩
  let r : I := ⟨dist x y, dist_nonneg, le_rfl⟩
  have hC : IsClosed C := isClosed_eq hf.1.continuous hg.1.continuous
  have hl : l ∈ C := hf.2.1.trans hg.2.1.symm
  have hr : r ∈ C := hf.2.2.trans hg.2.2.symm
  have hmid (a b : I) (hab : a ≤ b) (ha : a ∈ C) (hb : b ∈ C) :
      (⟨((a : ℝ) + (b : ℝ)) / 2, by linarith [a.2.1, b.2.1],
        by linarith [a.2.2, b.2.2]⟩ : I) ∈ C := by
    let m : I := ⟨((a : ℝ) + (b : ℝ)) / 2, by linarith [a.2.1, b.2.1],
      by linarith [a.2.2, b.2.2]⟩
    have hab' : (a : ℝ) ≤ b := hab
    have ham : (a : ℝ) ≤ m := by dsimp [m]; linarith
    have hmb : (m : ℝ) ≤ b := by dsimp [m]; linarith
    have h (γ : I → X) (hγ : Isometry γ) : IsMidpoint (γ a) (γ b) (γ m) := by
      unfold IsMidpoint
      rw [hγ.dist_eq, hγ.dist_eq, hγ.dist_eq]
      change |(a : ℝ) - m| = |(a : ℝ) - b| / 2 ∧ |(m : ℝ) - b| = |(a : ℝ) - b| / 2
      rw [abs_of_nonpos (sub_nonpos.mpr ham), abs_of_nonpos (sub_nonpos.mpr hmb),
        abs_of_nonpos (sub_nonpos.mpr hab')]
      constructor <;> dsimp [m] <;> ring
    change f m = g m
    change f a = g a at ha
    change f b = g b at hb
    obtain ⟨q, _, hq⟩ := hm (f a) (f b)
    exact (hq (f m) (h f hf.1)).trans (hq (g m) (by rw [ha, hb]; exact h g hg.1)).symm
  funext t
  change t ∈ C
  rw [← hC.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have approx (k : ℕ) : ∀ (a b : I), a ∈ C → b ∈ C → a ≤ t → t ≤ b →
      ∃ q ∈ C, dist t q ≤ ((b : ℝ) - (a : ℝ)) * (1 / 2 : ℝ) ^ k := by
    induction k with
    | zero =>
      intro a b ha _ hat htb
      refine ⟨a, ha, ?_⟩
      change |(t : ℝ) - a| ≤ _
      have hat' : (a : ℝ) ≤ t := hat
      have htb' : (t : ℝ) ≤ b := htb
      rw [pow_zero, mul_one, abs_of_nonneg (sub_nonneg.mpr hat')]
      exact sub_le_sub_right htb' _
    | succ k ih =>
      intro a b ha hb hat htb
      let m : I := ⟨((a : ℝ) + (b : ℝ)) / 2, by linarith [a.2.1, b.2.1],
        by linarith [a.2.2, b.2.2]⟩
      have hmC : m ∈ C := hmid a b (hat.trans htb) ha hb
      by_cases htm : t ≤ m
      · obtain ⟨q, hq, hbound⟩ := ih a m ha hmC hat htm
        refine ⟨q, hq, hbound.trans_eq ?_⟩
        rw [pow_succ]
        dsimp [m]
        ring
      · obtain ⟨q, hq, hbound⟩ := ih m b hmC hb (le_of_not_ge htm) htb
        refine ⟨q, hq, hbound.trans_eq ?_⟩
        rw [pow_succ]
        dsimp [m]
        ring
  have hD : 0 < dist x y + 1 := by positivity
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε hD) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨q, hq, hb⟩ := approx k l r hl hr t.2.1 t.2.2
  refine ⟨q, hq, hb.trans_lt ?_⟩
  have hk' := (lt_div_iff₀ hD).mp hk
  change (dist x y - 0) * (1 / 2 : ℝ)^k < ε
  have hn : 0 ≤ (1 / 2 : ℝ)^k := by positivity
  rw [mul_comm] at hk'
  nlinarith

universe u

private theorem properCocompact_of_orbit {G X : Type u} [Group G] [MetricSpace X]
    [ProperSpace X] (ρ : G →* (X ≃ᵢ X)) (o : X) (R : ℝ)
    (hfinite : ∀ s : ℝ, {g : G | dist o (ρ g o) ≤ s}.Finite)
    (hnet : ∀ x : X, ∃ g : G, dist x (ρ g o) ≤ R) : ProperCocompact ρ := by
  constructor
  · intro K hK
    obtain ⟨s, hs⟩ := hK.isBounded.subset_closedBall o
    apply (hfinite (s + s)).subset
    rintro g ⟨z, ⟨⟨w, hw, hwz⟩, hz⟩⟩
    have h₁ : dist o z ≤ s := by rw [dist_comm]; exact hs hz
    have h₂ : dist z (ρ g o) ≤ s := by rw [← hwz, (ρ g).dist_eq]; exact hs hw
    exact (dist_triangle o z (ρ g o)).trans (add_le_add h₁ h₂)
  · refine ⟨closedBall o R, isCompact_closedBall o R, eq_univ_of_forall fun x => ?_⟩
    obtain ⟨g, hg⟩ := hnet x
    refine mem_iUnion.mpr ⟨g, (ρ g).symm x, ?_, (ρ g).apply_symm_apply x⟩
    change dist ((ρ g).symm x) o ≤ R
    rw [← (ρ g).dist_eq, (ρ g).apply_symm_apply]
    exact hg

/-- Construct a proper metric model with unique midpoints, a bounded orbit net,
and finitely many group elements of bounded displacement. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [IsMulTorsionFree G], HasFiniteClassifyingSpace G →
    ∃ (X : Type) (_ : MetricSpace X) (_ : ProperSpace X) (ρ : G →* (X ≃ᵢ X))
      (o : X) (R : ℝ),
      (∀ x y : X, ∃! m, IsMidpoint x y m) ∧
      (∀ s : ℝ, {g : G | dist o (ρ g o) ≤ s}.Finite) ∧
      (∀ x : X, ∃ g : G, dist x (ρ g o) ≤ R)

/-- Extend repeated midpoint subdivisions to an isometric real interval in a
proper metric space. -/
def H2 : Prop :=
  ∀ (X : Type) [MetricSpace X] [ProperSpace X],
    (∀ x y : X, ∃ m, IsMidpoint x y m) → ∀ x y : X, ∃ γ, Geodesic x y γ

theorem main : H1 → H2 → type_of% @OMA.S_mo_140143.main := by
  classical
  intro hmodel hgeo G _ _ hG
  obtain ⟨B, _, _, _, _, _, b, E, _, _, p, hp, ⟨hπ⟩⟩ := hG
  let _ : Small.{0} B := small_of_cw
  let _ : Small.{0} E := small_of_cover hp
  let eB : Shrink.{0} B ≃ B := (equivShrink B).symm
  let eE : Shrink.{0} E ≃ E := (equivShrink E).symm
  let _ : TopologicalSpace (Shrink.{0} B) := TopologicalSpace.induced eB inferInstance
  let _ : TopologicalSpace (Shrink.{0} E) := TopologicalSpace.induced eE inferInstance
  let Bhome : Shrink.{0} B ≃ₜ B := eB.toHomeomorphOfIsInducing ⟨rfl⟩
  let Ehome : Shrink.{0} E ≃ₜ E := eE.toHomeomorphOfIsInducing ⟨rfl⟩
  let b' := Bhome.symm b
  let J := FundamentalGroup (Shrink.{0} B) b'
  let eJ : J ≃* G := (piEquiv Bhome.symm b).symm.trans hπ
  let _ : IsMulTorsionFree J := eJ.injective.isMulTorsionFree eJ.toMonoidHom
  let _ : T2Space (Shrink.{0} B) := Bhome.isEmbedding.t2Space
  let _ : PathConnectedSpace (Shrink.{0} B) := Bhome.symm.surjective.pathConnectedSpace Bhome.symm.continuous
  let _ := pullCW Bhome
  let _ := pullCW_finite Bhome
  let _ := Ehome.contractibleSpace
  have hJ : HasFiniteClassifyingSpace J :=
    ⟨Shrink.{0} B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      b', Shrink.{0} E, inferInstance, inferInstance, Bhome.symm ∘ (p ∘ Ehome),
      (hp.comp_homeomorph Ehome).homeomorph_comp Bhome.symm, ⟨MulEquiv.refl J⟩⟩
  obtain ⟨X, _, _, ρ, o, R, hm, hfinite, hnet⟩ := hmodel J hJ
  let L := ULift X
  let i : L ≃ᵢ X := ⟨Equiv.ulift, fun _ _ => rfl⟩
  let ρ' : G →* (L ≃ᵢ L) := {
    toFun := fun g => (i.trans (ρ (eJ.symm g))).trans i.symm
    map_one' := by ext z; simp [i]
    map_mul' := by intro a b; ext z; simp }
  have hi (g : G) (z : L) : i (ρ' g z) = ρ (eJ.symm g) (i z) :=
    i.apply_symm_apply _
  let _ : ProperSpace L := ⟨fun z s => by
    have he : closedBall z s = i.symm '' closedBall (i z) s := by
      ext a
      constructor
      · intro ha
        refine ⟨i a, ?_, i.symm_apply_apply a⟩
        rwa [mem_closedBall, i.dist_eq]
      · rintro ⟨w, hw, rfl⟩
        rwa [mem_closedBall, ← i.dist_eq, i.apply_symm_apply]
    rw [he]
    exact (isCompact_closedBall _ _).image i.symm.continuous⟩
  refine ⟨L, inferInstance, ρ', ⟨i.symm o⟩, ?_, ?_⟩
  · intro x y
    obtain ⟨γ, hg, hx, hy⟩ := hgeo X (fun a b => (hm a b).exists) (i x) (i y)
    let γ' : Icc (0 : ℝ) (dist x y) → L := i.symm ∘ γ
    have hγ' : Geodesic x y γ' :=
      ⟨i.symm.isometry.comp hg, congrArg i.symm hx |>.trans (i.symm_apply_apply x),
        congrArg i.symm hy |>.trans (i.symm_apply_apply y)⟩
    have hm' (a b : L) : ∃! m, IsMidpoint a b m := by
      obtain ⟨m, h, hh⟩ := hm (i a) (i b)
      refine ⟨i.symm m, h, fun t ht => i.injective ?_⟩
      rw [i.apply_symm_apply]
      exact hh (i t) ht
    exact ⟨γ', hγ', fun δ hδ => geodesic_unique hm' hδ hγ'⟩
  · apply properCocompact_of_orbit ρ' (i.symm o) R
    · intro s
      have he : {g : G | dist (i.symm o) (ρ' g (i.symm o)) ≤ s} =
          eJ.symm ⁻¹' {g : J | dist o (ρ g o) ≤ s} := by
        ext g
        simp only [mem_ofPred_eq, mem_preimage]
        rw [← i.dist_eq, hi, i.apply_symm_apply]
      rw [he]
      exact (hfinite s).preimage eJ.symm.injective.injOn
    · intro z
      obtain ⟨g, hg⟩ := hnet (i z)
      refine ⟨eJ g, ?_⟩
      rwa [← i.dist_eq, hi, eJ.symm_apply_apply, i.apply_symm_apply]

end OMA.R_mo_140143_R1
