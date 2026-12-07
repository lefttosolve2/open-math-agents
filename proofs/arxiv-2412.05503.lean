import OMAStatements.S_arxiv_2412_05503

/-!
Whole-root refutation by the parity obstruction in the permitted step set.
Credit: @MattGaiser. Statement/definitions: @leyanpan, PR #126683.
Source: Liu and Slade, arXiv:2412.05503v2, Conjecture 1.4.
The formal target omits an irreducibility assumption on the lattice steps.
The intended connected-lattice conjecture remains open.
-/

namespace D6.LatticeParity

open OMA.S_arxiv_2412_05503 Filter
open scoped Topology

lemma reachable_label {V A : Type} {G : SimpleGraph V} (f : V → A)
    (hf : ∀ ⦃u v⦄, G.Adj u v → f u = f v) {u v : V}
    (h : G.Reachable u v) : f u = f v := by
  rcases h with ⟨p⟩
  induction p with
  | nil => rfl
  | cons h p ih => exact (hf h).trans ih

lemma configuration_reachable {V : Type} {G : SimpleGraph V} {model : Model}
    {u v : V} {H : G.Subgraph} (h : IsConfiguration model u v H) :
    G.Reachable u v := by
  exact (h.2.2.2.1 ⟨u, h.2.1⟩ ⟨v, h.2.2.1⟩).map H.hom

noncomputable def steps : Finset (Site 9) :=
  Finset.univ.image fun f : Fin 9 → Bool => fun i => if f i then (2 : ℤ) else -2

lemma steps_nonempty : steps.Nonempty := by
  classical
  exact Finset.image_nonempty.mpr Finset.univ_nonempty

lemma zero_not_mem_steps : (0 : Site 9) ∉ steps := by
  classical
  rintro h
  rcases Finset.mem_image.mp h with ⟨f, _, hf⟩
  have h0 := congrFun hf 0
  cases h : f 0 <;> simp [h] at h0

lemma steps_symmetric : IsSymmetric steps := by
  classical
  rintro u hu σ negate
  rcases Finset.mem_image.mp hu with ⟨f, _, rfl⟩
  refine Finset.mem_image.mpr ⟨fun i => if negate i then !(f (σ i)) else f (σ i),
    Finset.mem_univ _, ?_⟩
  ext i
  cases hn : negate i <;> cases hf : f (σ i) <;> simp [hn, hf]

lemma step_parity {u : Site 9} (hu : u ∈ steps) : (u 0 : ZMod 2) = 0 := by
  classical
  rcases Finset.mem_image.mp hu with ⟨f, _, rfl⟩
  cases hf : f 0 <;> norm_num [hf] <;> decide

lemma lattice_label {u v : Site 9} (h : (latticeGraph steps).Adj u v) :
    (u 0 : ZMod 2) = (v 0 : ZMod 2) := by
  rcases h.2 with h | h
  · have hs := step_parity h
    change (((v 0 - u 0 : ℤ) : ZMod 2)) = 0 at hs
    rw [Int.cast_sub] at hs
    exact (sub_eq_zero.mp hs).symm
  · have hs := step_parity h
    change (((u 0 - v 0 : ℤ) : ZMod 2)) = 0 at hs
    rw [Int.cast_sub] at hs
    exact sub_eq_zero.mp hs

lemma lattice_not_reachable :
    ¬ (latticeGraph steps).Reachable 0 (fun _ => 1) := by
  intro h
  have := reachable_label (fun u : Site 9 => (u 0 : ZMod 2))
    (fun {_ _} h => lattice_label h) h
  norm_num at this

def reduction (n : ℕ) : ZMod ((2 * n + 1) + 1) →+* ZMod 2 :=
  ZMod.castHom (by omega) (ZMod 2)

lemma torus_label (n : ℕ) {u v : Torus 9 (2 * n + 1)}
    (h : (torusGraph steps (2 * n + 1)).Adj u v) :
    reduction n (u 0) = reduction n (v 0) := by
  have cast_step (w : Site 9) (hw : w ∈ steps) :
      reduction n (w 0 : ZMod ((2 * n + 1) + 1)) = 0 := by
    simpa only [map_intCast] using step_parity hw
  rcases h.2 with ⟨w, hw, he⟩ | ⟨w, hw, he⟩
  · have hs := congrArg (reduction n) (he 0)
    rw [map_sub, cast_step w hw] at hs
    exact (sub_eq_zero.mp hs).symm
  · have hs := congrArg (reduction n) (he 0)
    rw [map_sub, cast_step w hw] at hs
    exact sub_eq_zero.mp hs

lemma torus_not_reachable (n : ℕ) :
    ¬ (torusGraph steps (2 * n + 1)).Reachable 0 (fun _ => 1) := by
  intro h
  have := reachable_label (fun u : Torus 9 (2 * n + 1) => reduction n (u 0))
    (fun {_ _} h => torus_label n h) h
  norm_num at this

lemma number_eq_zero {V : Type} {G : SimpleGraph V} (model : Model)
    {u v : V} (h : ¬ G.Reachable u v) (m : ℕ) :
    numberWithBonds (G := G) model u v m = 0 := by
  letI : IsEmpty {H : G.Subgraph // IsConfiguration model u v H ∧ H.edgeSet.ncard = m} :=
    ⟨fun H => h (configuration_reachable H.2.1)⟩
  exact Nat.card_of_isEmpty

lemma finite_eq_zero {V : Type} [Finite V] {G : SimpleGraph V} (model : Model)
    {u v : V} (h : ¬ G.Reachable u v) (z : ℝ) :
    finiteTwoPoint G model z u v = 0 := by
  classical
  letI : IsEmpty {H : G.Subgraph // IsConfiguration model u v H} :=
    ⟨fun H => h (configuration_reachable H.2)⟩
  simp [finiteTwoPoint]

lemma infinite_zero (model : Model) (z : ℝ) :
    infiniteTwoPoint steps model z (fun _ => 1) = 0 := by
  simp only [infiniteTwoPoint, number_eq_zero model lattice_not_reachable,
    Nat.cast_zero, zero_mul, tsum_zero]

lemma torus_zero (model : Model) (n : ℕ) (z : ℝ) :
    torusTwoPoint steps model (2 * n + 1) z (fun _ => 1) = 0 := by
  exact finite_eq_zero model (torus_not_reachable n) z

lemma representative_one (n : ℕ) :
    representative (d := 9) (r := 2 * n + 1) (fun _ => 1) = (fun _ => 1) := by
  funext i
  have hperiod : (2 * n + 1) + 1 ≠ 1 := by omega
  simp only [representative, ZMod.val_one'' hperiod]
  split_ifs <;> omega

end D6.LatticeParity

open OMA.S_arxiv_2412_05503 Filter
open scoped Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2412_05503.main) := by
  intro hmain
  obtain ⟨a, b, ha, hb, hs⟩ := hmain 9 (by norm_num) D6.LatticeParity.steps
    D6.LatticeParity.steps_nonempty D6.LatticeParity.zero_not_mem_steps
    D6.LatticeParity.steps_symmetric Model.tree
  have h := (hs 0).1 (fun _ => fun _ => 1)
  have ho : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2 * n + 1; omega) tendsto_id
  have ht := h.comp ho
  have ht' : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 1) := by
    convert ht using 1
    ext n
    simp only [Function.comp_apply, D6.LatticeParity.torus_zero,
      D6.LatticeParity.representative_one, D6.LatticeParity.infinite_zero,
      sub_self, zero_div]
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds ht')
