import OMAStatements.S_mo_495395
import Mathlib

/-!
Finite chains of isotopies with smooth tracks on each closed time interval can
be glued while keeping every slice an embedding. Two shifted smooth clocks
give each junction a constant overlap, so the individual tracks only need to
agree in value at the junction. The hypotheses ask for finite chains for
compact and noncompact source manifolds, respectively.
-/

namespace OMA.R_mo_495395_R1

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff

private abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)

private def Piece (m : ℕ) {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
    [ChartedSpace (E m) M] (f g : N → M) : Prop :=
  ∃ A : N × ℝ → M, ContinuousOn A (univ ×ˢ unitInterval) ∧
    (∀ t ∈ unitInterval, IsEmbedding (fun x => A (x, t))) ∧
    (∀ x, A (x, 0) = f x) ∧ (∀ x, A (x, 1) = g x) ∧
    ∀ x, ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E m) ∞ (fun t => A (x, t)) unitInterval

private def Motion (m : ℕ) {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
    [ChartedSpace (E m) M] (f g : N → M) : Prop :=
  ∃ A : N × ℝ → M, Continuous A ∧ (∀ t, IsEmbedding (fun x => A (x, t))) ∧
    (∀ x, A (x, 0) = f x) ∧ (∀ x, A (x, 1) = g x) ∧
    ∀ x, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E m) ∞ (fun t => A (x, t))

private theorem clock_mem (t : ℝ) : Real.smoothTransition t ∈ unitInterval :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem motion_of_piece {m : ℕ} {N M : Type*} [TopologicalSpace N]
    [TopologicalSpace M] [ChartedSpace (E m) M] {f g : N → M} (h : Piece m f g) :
    Motion m f g := by
  obtain ⟨A, hA, he, h0, h1, hs⟩ := h
  refine ⟨fun z => A (z.1, Real.smoothTransition z.2), ?_, fun t => he _ (clock_mem t),
    fun x => by simpa using h0 x, fun x => by simpa using h1 x, ?_⟩
  · exact hA.comp_continuous (continuous_fst.prodMk
      (Real.smoothTransition.continuous.comp continuous_snd)) (fun z => ⟨mem_univ _, clock_mem _⟩)
  · intro x
    rw [← contMDiffOn_univ]
    exact (hs x).comp Real.smoothTransition.contDiff.contMDiff.contMDiffOn (fun t _ => clock_mem t)

private theorem motion_trans {m : ℕ} {N M : Type*} [TopologicalSpace N]
    [TopologicalSpace M] [ChartedSpace (E m) M] {f g h : N → M}
    (hab : Motion m f g) (hbc : Motion m g h) : Motion m f h := by
  obtain ⟨A, hA, heA, hA0, hA1, hsA⟩ := hab
  obtain ⟨B, hB, heB, hB0, hB1, hsB⟩ := hbc
  let l (t : ℝ) := Real.smoothTransition (3 * t)
  let r (t : ℝ) := Real.smoothTransition (3 * t - 2)
  let C (z : N × ℝ) := if z.2 ≤ 1 / 2 then A (z.1, l z.2) else B (z.1, r z.2)
  have hl : ContDiff ℝ ∞ l := Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hr : ContDiff ℝ ∞ r := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hl1 {t : ℝ} (ht : 1 / 3 ≤ t) : l t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hr0 {t : ℝ} (ht : t ≤ 2 / 3) : r t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have hleft (x : N) {t : ℝ} (ht : t < 2 / 3) : C (x, t) = A (x, l t) := by
    by_cases hm : t ≤ 1 / 2
    · exact if_pos hm
    · simp only [C, if_neg hm, hl1 (by linarith : 1 / 3 ≤ t), hr0 ht.le,
        hA1 x, hB0 x]
  have hright (x : N) {t : ℝ} (ht : 1 / 3 < t) : C (x, t) = B (x, r t) := by
    by_cases hm : t ≤ 1 / 2
    · simp only [C, if_pos hm, hl1 ht.le, hr0 (by linarith : t ≤ 2 / 3),
        hA1 x, hB0 x]
    · exact if_neg hm
  refine ⟨C, ?_, ?_, ?_, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z.2 < 2 / 3
    · refine (hA.comp (continuous_fst.prodMk (hl.continuous.comp continuous_snd))).continuousAt
        |>.congr ?_
      filter_upwards [(continuous_snd.continuousAt.eventually (gt_mem_nhds hz))] with w hw
      exact (hleft w.1 hw).symm
    · refine (hB.comp (continuous_fst.prodMk (hr.continuous.comp continuous_snd))).continuousAt
        |>.congr ?_
      filter_upwards [(continuous_snd.continuousAt.eventually (lt_mem_nhds (by linarith : 1 / 3 < z.2)))]
        with w hw
      exact (hright w.1 hw).symm
  · intro t
    by_cases ht : t ≤ 1 / 2
    · simpa only [C, Prod.snd, Prod.fst, if_pos ht] using heA (l t)
    · simpa only [C, Prod.snd, Prod.fst, if_neg ht] using heB (r t)
  · intro x
    rw [hleft x (by norm_num), show l 0 = 0 by simp [l], hA0]
  · intro x
    rw [hright x (by norm_num), show r 1 = 1 by norm_num [r], hB1]
  · intro x t
    by_cases ht : t < 2 / 3
    · refine ((hsA x).comp hl.contMDiff).contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds ht] with u hu
      exact hleft x hu
    · have ht' : 1 / 3 < t := by linarith
      refine ((hsB x).comp hr.contMDiff).contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds ht'] with u hu
      exact hright x hu

private theorem motion_of_chain {m : ℕ} {N M : Type*} [TopologicalSpace N]
    [TopologicalSpace M] [ChartedSpace (E m) M] {f g : N → M} (hf : IsEmbedding f)
    (h : Relation.ReflTransGen (Piece m) f g) : Motion m f g := by
  induction h with
  | refl => exact ⟨fun z => f z.1, hf.continuous.comp continuous_fst, fun _ => hf,
      fun _ => rfl, fun _ => rfl, fun x => contMDiff_const (c := f x)⟩
  | tail _ h ih => exact motion_trans ih (motion_of_piece h)

private theorem small_of_secondCountable {X : Type*} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] : Small.{0} X := by
  let B := countableBasis X
  apply small_of_injective (f := fun (x : X) (i : ℕ) =>
    ∃ U : B, Encodable.encode U = i ∧ x ∈ U.1)
  intro x y h
  by_contra hxy
  have hx : x ∈ ({y} : Set X)ᶜ := hxy
  obtain ⟨U, hU, hxU, hsub⟩ := (isBasis_countableBasis X).mem_nhds_iff.mp
    (isOpen_compl_singleton.mem_nhds hx)
  let V : B := ⟨U, hU⟩
  obtain ⟨W, hW, hyW⟩ := (Iff.of_eq (congrFun h (Encodable.encode V))).mp ⟨V, rfl, hxU⟩
  have hWV := Encodable.encode_injective hW
  have hyU : y ∈ U := by
    rw [hWV] at hyW
    exact hyW
  exact (hsub hyU) rfl

private abbrev pullCharts {H X Y : Type*} [TopologicalSpace H] [TopologicalSpace X]
    [TopologicalSpace Y] [ChartedSpace H Y] (e : X ≃ₜ Y) : ChartedSpace H X where
  atlas := (fun c => e.toOpenPartialHomeomorph.trans c) '' atlas H Y
  chartAt x := e.toOpenPartialHomeomorph.trans (chartAt H (e x))
  mem_chart_source x := by simp
  chart_mem_atlas x := ⟨_, chart_mem_atlas H (e x), rfl⟩

private theorem pullSmooth {m : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (E m) Y] [IsManifold 𝓘(ℝ, E m) ∞ Y] (e : X ≃ₜ Y) :
    let _ := pullCharts (H := E m) e
    IsManifold 𝓘(ℝ, E m) ∞ X := by
  let _ := pullCharts (H := E m) e
  change IsManifold 𝓘(ℝ, E m) ∞ X
  refine IsManifold.mk' _ _ _ (gr := ⟨?_⟩)
  rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  have he : e.toOpenPartialHomeomorph.symm.trans e.toOpenPartialHomeomorph =
      OpenPartialHomeomorph.refl Y := by rw [← Homeomorph.symm_toOpenPartialHomeomorph,
        ← Homeomorph.trans_toOpenPartialHomeomorph, Homeomorph.symm_trans_self,
        Homeomorph.refl_toOpenPartialHomeomorph]
  simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.trans_assoc, ← OpenPartialHomeomorph.trans_assoc e.toOpenPartialHomeomorph.symm,
    he, OpenPartialHomeomorph.refl_trans] using (contDiffGroupoid ∞ 𝓘(ℝ, E m)).compatible ha hb

private theorem pullSmooth_map {m : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (E m) Y] (e : X ≃ₜ Y) :
    let _ := pullCharts (H := E m) e
    ContMDiff 𝓘(ℝ, E m) 𝓘(ℝ, E m) ∞ e := by
  let _ := pullCharts (H := E m) e
  change ∀ x, ContMDiffAt 𝓘(ℝ, E m) 𝓘(ℝ, E m) ∞ e x
  intro x
  rw [contMDiffAt_iff]
  refine ⟨e.continuous.continuousAt, ?_⟩
  let c := extChartAt 𝓘(ℝ, E m) (e x)
  change ContDiffWithinAt ℝ ∞ (fun u => c (e (e.symm (c.symm u))))
    (range 𝓘(ℝ, E m)) (c (e x))
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_id.congr_of_eventuallyEq
  filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, E m)) (e x)] with u hu
  rw [e.apply_symm_apply]
  exact c.right_inv hu

private def FinitePieces (m : ℕ) (N M : Type) [TopologicalSpace N] [TopologicalSpace M]
    [ChartedSpace (E m) M] : Prop :=
  ∀ F : N × unitInterval → M, Continuous F →
    (∀ t : unitInterval, IsEmbedding (fun x => F (x, t))) →
    Relation.ReflTransGen (Piece m) (fun x => F (x, 0)) (fun x => F (x, 1))

/-- Obtain a finite chain of closed-interval smooth-track pieces for an isotopy
with compact source, preserving its endpoint maps. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (N M : Type) [TopologicalSpace N] [TopologicalSpace M] [T2Space N] [T2Space M]
    [SecondCountableTopology N] [SecondCountableTopology M] [CompactSpace N]
    [ChartedSpace (E n) N] [ChartedSpace (E m) M]
    [IsManifold 𝓘(ℝ, E n) ∞ N] [IsManifold 𝓘(ℝ, E m) ∞ M], FinitePieces m N M

/-- Obtain such finite pieces for noncompact source manifolds. The condition
requires simultaneous control of every point over each piece. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (N M : Type) [TopologicalSpace N] [TopologicalSpace M] [T2Space N] [T2Space M]
    [SecondCountableTopology N] [SecondCountableTopology M] [NoncompactSpace N]
    [ChartedSpace (E n) N] [ChartedSpace (E m) M]
    [IsManifold 𝓘(ℝ, E n) ∞ N] [IsManifold 𝓘(ℝ, E m) ∞ M], FinitePieces m N M

theorem main : H1 → H2 → type_of% @OMA.S_mo_495395.main := by
  intro hcompact hnoncompact n m N M _ _ _ _ _ _ _ _ _ _ h _ ⟨F, hF, heF, hF0, hF1⟩
  let _ : Small.{0} N := small_of_secondCountable
  let _ : Small.{0} M := small_of_secondCountable
  let eN : Shrink.{0} N ≃ N := (equivShrink.{0} N).symm
  let eM : Shrink.{0} M ≃ M := (equivShrink.{0} M).symm
  let _ : TopologicalSpace (Shrink.{0} N) := TopologicalSpace.induced eN inferInstance
  let _ : TopologicalSpace (Shrink.{0} M) := TopologicalSpace.induced eM inferInstance
  let EN : Shrink.{0} N ≃ₜ N := eN.toHomeomorphOfIsInducing ⟨rfl⟩
  let EM : Shrink.{0} M ≃ₜ M := eM.toHomeomorphOfIsInducing ⟨rfl⟩
  let _ : T2Space (Shrink.{0} N) := EN.isEmbedding.t2Space
  let _ : T2Space (Shrink.{0} M) := EM.isEmbedding.t2Space
  let _ : SecondCountableTopology (Shrink.{0} N) := EN.secondCountableTopology
  let _ : SecondCountableTopology (Shrink.{0} M) := EM.secondCountableTopology
  let _ := pullCharts (H := E n) EN
  let _ := pullCharts (H := E m) EM
  let _ := pullSmooth (m := n) EN
  let _ := pullSmooth (m := m) EM
  let f (z : Shrink.{0} N × unitInterval) := EM.symm (F (EN z.1, z.2))
  have hf : Continuous f := EM.symm.continuous.comp
    (hF.comp ((EN.continuous.comp continuous_fst).prodMk continuous_snd))
  have hef (t : unitInterval) : IsEmbedding (fun x => f (x, t)) :=
    EM.symm.isEmbedding.comp ((heF t).comp EN.isEmbedding)
  have pieces : FinitePieces m (Shrink.{0} N) (Shrink.{0} M) := by
    by_cases hN : CompactSpace (Shrink.{0} N)
    · let _ := hN
      exact hcompact n m _ _
    · let _ : NoncompactSpace (Shrink.{0} N) := ⟨fun hu => hN ⟨hu⟩⟩
      exact hnoncompact n m _ _
  obtain ⟨A, hA, heA, hA0, hA1, hsA⟩ := motion_of_chain (hef 0) (pieces f hf hef)
  let G (z : N × unitInterval) := EM (A (EN.symm z.1, z.2.1))
  have hG0 (x : N) : G (x, 0) = h x := by simp [G, hA0, f, hF0]
  have hG1 (x : N) : G (x, 1) = F (x, 1) := by simp [G, hA1, f]
  refine ⟨G, ⟨EM.continuous.comp (hA.comp ((EN.symm.continuous.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))), fun t => EM.isEmbedding.comp
    ((heA t.1).comp EN.symm.isEmbedding), hG0, ?_⟩, ?_⟩
  · simpa only [hG1] using hF1
  · intro x
    have hs := (pullSmooth_map (m := m) EM).comp (hsA (EN.symm x))
    apply hs.contMDiffOn.congr
    intro t ht
    simp [G, projIcc_of_mem zero_le_one ht]

end OMA.R_mo_495395_R1
