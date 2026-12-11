import OMAStatements.S_mo_32785

/-!
# A countable-coordinate reduction of the cylindrical Borel problem

Norm Borel equality gives a countable total family in the dual and Borel codes using
countably many dual coordinates for every subset of a uniformly separated set. The first
hypothesis asks for weak-star sequential compactness of the dual ball using only this
coding data and the Grothendieck property. The second is the classical reflexivity
criterion for weak sequential compactness of the dual ball.
-/

namespace OMA.R_mo_32785_R1

open Filter MeasurableSpace OMA.S_mo_32785 Set Topology
open scoped MeasureTheory

/-- Countable dual coding on uniformly separated subsets of the primal unit ball forces
weak-star subsequence convergence on the dual unit ball of a Grothendieck space. -/
def H1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
    IsGrothendieck E →
    (∃ S : Set (StrongDual ℝ E), S.Countable ∧
      Function.Injective (fun (x : E) (f : S) => f.1 x)) →
    (∀ (ε : ℝ), 0 < ε → ∀ d : Set E, d ⊆ Metric.closedBall 0 1 →
      d.Pairwise (fun x y => ε ≤ dist x y) → ∀ a : Set E, a ⊆ d →
      ∃ S : Set (StrongDual ℝ E), S.Countable ∧
        ∃ b : Set (S → ℝ), MeasurableSet[borel (S → ℝ)] b ∧
          a = d ∩ (fun (x : E) (f : S) => f.1 x) ⁻¹' b) →
    ∀ u : ℕ → StrongDual ℝ E, (∀ n, ‖u n‖ ≤ 1) →
      ∃ (k : ℕ → ℕ) (v : StrongDual ℝ E), StrictMono k ∧ ‖v‖ ≤ 1 ∧
        ∀ x : E, Tendsto (fun n => u (k n) x) atTop (𝓝 (v x))

/-- Weak sequential compactness of the dual unit ball implies reflexivity of the primal space. -/
def H2 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
    (∀ u : ℕ → StrongDual ℝ E, (∀ n, ‖u n‖ ≤ 1) →
      ∃ (k : ℕ → ℕ) (v : StrongDual ℝ E), StrictMono k ∧ ‖v‖ ≤ 1 ∧
        ∀ φ : StrongDual ℝ (StrongDual ℝ E),
          Tendsto (fun n => φ (u (k n))) atTop (𝓝 (φ v))) →
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem exists_countable_coordinates {s : Set E} (hs : MeasurableSet[cylindrical E] s) :
    ∃ S : Set (StrongDual ℝ E), S.Countable ∧
      MeasurableSet[⨆ f : S, MeasurableSpace.comap (fun x : E => f.1 x) (borel ℝ)] s := by
  classical
  change MeasurableSet[⨆ f : StrongDual ℝ E,
    MeasurableSpace.comap (fun x : E => f x) (borel ℝ)] s at hs
  rw [measurableSet_iSup] at hs
  induction hs with
  | basic t ht =>
      obtain ⟨f, hf⟩ := ht
      let S : Set (StrongDual ℝ E) := {f}
      exact ⟨S, countable_singleton f,
        le_iSup (fun g : S => MeasurableSpace.comap (fun x : E => g.1 x) (borel ℝ))
          ⟨f, rfl⟩ _ hf⟩
  | empty =>
      refine ⟨∅, countable_empty, ?_⟩
      let : MeasurableSpace E := ⨆ f : (∅ : Set (StrongDual ℝ E)),
        MeasurableSpace.comap (fun x : E => f.1 x) (borel ℝ)
      exact MeasurableSet.empty
  | compl t _ ih =>
      obtain ⟨S, hS, ht⟩ := ih
      exact ⟨S, hS, ht.compl⟩
  | iUnion t _ ih =>
      choose S hCount hMeas using ih
      let U := ⋃ n, S n
      refine ⟨U, countable_iUnion hCount, MeasurableSet.iUnion fun n => ?_⟩
      have hle : (⨆ f : S n, MeasurableSpace.comap (fun x : E => f.1 x) (borel ℝ)) ≤
          (⨆ f : U, MeasurableSpace.comap (fun x : E => f.1 x) (borel ℝ)) := by
        refine iSup_le fun f => ?_
        exact le_iSup (fun g : U => MeasurableSpace.comap (fun x : E => g.1 x) (borel ℝ))
          ⟨f.1, mem_iUnion.mpr ⟨n, f.2⟩⟩
      exact hle (t n) (hMeas n)

private theorem exists_countable_borel_code {s : Set E} (hs : MeasurableSet[cylindrical E] s) :
    ∃ S : Set (StrongDual ℝ E), S.Countable ∧
      ∃ b : Set (S → ℝ), MeasurableSet[borel (S → ℝ)] b ∧
        (fun (x : E) (f : S) => f.1 x) ⁻¹' b = s := by
  obtain ⟨S, hS, hMeas⟩ := exists_countable_coordinates hs
  let _ : Countable S := hS.to_subtype
  let q (x : E) (f : S) : ℝ := f.1 x
  have heq : (borel (S → ℝ)).comap q =
      ⨆ f : S, MeasurableSpace.comap (fun x : E => f.1 x) (borel ℝ) := by
    rw [← BorelSpace.measurable_eq (α := S → ℝ)]
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]; rfl
  rw [← heq] at hMeas
  obtain ⟨b, hb, hpre⟩ := MeasurableSpace.measurableSet_comap.mp hMeas
  exact ⟨S, hS, b, hb, hpre⟩

private theorem exists_countable_total_dual (hs : MeasurableSet[cylindrical E] ({0} : Set E)) :
    ∃ S : Set (StrongDual ℝ E), S.Countable ∧
      Function.Injective (fun (x : E) (f : S) => f.1 x) := by
  obtain ⟨S, hS, b, _, hb⟩ := exists_countable_borel_code hs
  refine ⟨S, hS, fun x y heq => sub_eq_zero.mp ?_⟩
  have hdiff : (fun f : S => f.1 (x - y)) = fun f : S => f.1 0 := by
    funext f
    have hf : f.1 x = f.1 y := congrFun heq f
    rw [map_sub, hf, sub_self, map_zero]
  have hzero : (0 : E) ∈ ({0} : Set E) := mem_singleton 0
  rw [← hb] at hzero
  have hmem : x - y ∈ ({0} : Set E) := by
    rw [← hb]
    change (fun f : S => f.1 (x - y)) ∈ b
    rw [hdiff]
    exact hzero
  exact mem_singleton_iff.mp hmem

theorem main : H1 → H2 → type_of% @OMA.S_mo_32785.main := by
  intro h1 h2 E _ _ _ hG hEq
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have closed_cylindrical {s : Set E} (hs : IsClosed s) :
      MeasurableSet[cylindrical E] s := by
    rw [hEq]
    exact hs.measurableSet
  apply h2 E
  intro u hu
  obtain ⟨k, v, hk, hv, hEval⟩ := h1 E hG
    (exists_countable_total_dual (closed_cylindrical isClosed_singleton))
    (fun ε hε d _ hd a ha => by
      obtain ⟨S, hS, b, hb, hpre⟩ := exists_countable_borel_code
        (closed_cylindrical (Metric.isClosed_of_pairwise_le_dist hε (hd.mono ha)))
      exact ⟨S, hS, b, hb, by rw [hpre, inter_eq_right.mpr ha]⟩) u hu
  refine ⟨k, v, hk, hv, fun φ => ?_⟩
  have hNull (x : E) : Tendsto (fun n => (u (k n) - v) x) atTop (𝓝 0) := by
    simpa only [sub_apply, sub_self] using (hEval x).sub (tendsto_const_nhds (x := v x))
  have hWeak := hG (fun n => u (k n) - v) hNull φ
  have hSum := hWeak.add (tendsto_const_nhds (x := φ v))
  simpa only [map_sub, sub_add_cancel, zero_add] using hSum

end OMA.R_mo_32785_R1
