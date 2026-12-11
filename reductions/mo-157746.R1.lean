import OMAStatements.S_mo_157746

-- Reduction mo-157746.R1 of Is a certain set of periodic solutions of the 2D Navier-Stokes equations closed generically?
-- Credit: @para1lel
-- Split the parameter locus of nonstationary periodic trajectories into closed pieces.

namespace OMA.R_mo_157746_R1

open Filter Set OMA.S_mo_157746
open scoped NNReal

/-- The parameters admitting a nonstationary trajectory of period `kT` form an Fσ set. -/
def H1 : Prop :=
  ∀ L ν : ℝ, 0 < L → 0 < ν →
    ∃ K : ℕ → Set (Solenoidal L × {T : ℝ≥0 // 0 < T}), (∀ n, IsClosed (K n)) ∧
      (⋃ n, K n) = {p | ∃ u : Trajectory L, IsSolution ν p.1.1 u ∧
        (∃ k : ℕ, 0 < k ∧ ∀ t : ℝ≥0, u (t + (k : ℝ≥0) * p.2.1) = u t) ∧
        ∃ t : ℝ≥0, u t ≠ u 0}

/-- For a dense set of forces, base periods avoiding all nonstationary multiples are dense. -/
def H2 : Prop :=
  ∀ L ν : ℝ, 0 < L → 0 < ν →
    Dense {f : Solenoidal L | Dense {T : {T : ℝ≥0 // 0 < T} |
      ∀ u : Trajectory L, IsSolution ν f.1 u →
        (∃ k : ℕ, 0 < k ∧ ∀ t : ℝ≥0, u (t + (k : ℝ≥0) * T.1) = u t) →
        ∀ t : ℝ≥0, u t = u 0}}

theorem main : H1 → H2 → type_of% @OMA.S_mo_157746.main := by
  intro hFσ hsections L ν hL hν
  obtain ⟨K, hclosed, hcover⟩ := hFσ L ν hL hν
  let bad : Set (Solenoidal L × {T : ℝ≥0 // 0 < T}) := {p |
    ∃ u : Trajectory L, IsSolution ν p.1.1 u ∧
      (∃ k : ℕ, 0 < k ∧ ∀ t : ℝ≥0, u (t + (k : ℝ≥0) * p.2.1) = u t) ∧
      ∃ t : ℝ≥0, u t ≠ u 0}
  change (⋃ n, K n) = bad at hcover
  have hdense : Dense badᶜ := by
    refine dense_iff_inter_open.mpr ?_
    intro W hW hne
    obtain ⟨⟨f, T⟩, hp⟩ := hne
    obtain ⟨U, V, hU, hV, hf, hT, hUV⟩ := isOpen_prod_iff.mp hW f T hp
    obtain ⟨force, hforceU, hforce⟩ := (hsections L ν hL hν).inter_open_nonempty U hU ⟨f, hf⟩
    obtain ⟨period, hperiodV, hperiod⟩ := hforce.inter_open_nonempty V hV ⟨T, hT⟩
    refine ⟨(force, period), hUV ⟨hforceU, hperiodV⟩, ?_⟩
    rintro ⟨u, hu, hper, t, ht⟩
    exact ht (hperiod u hu hper t)
  have hres : badᶜ ∈ residual (Solenoidal L × {T : ℝ≥0 // 0 < T}) := by
    rw [← hcover, compl_iUnion]
    refine countable_iInter_mem.mpr fun n => ?_
    apply residual_of_dense_open (hclosed n).isOpen_compl
    exact hdense.mono (compl_subset_compl.mpr ((subset_iUnion K n).trans hcover.subset))
  refine Filter.mem_of_superset hres ?_
  intro p hp
  let S := {v : Trajectory L // IsSolution ν p.1.1 v}
  change IsClosed {u : S | ∃ k : ℕ, 0 < k ∧
    ∀ t : ℝ≥0, u.1 (t + (k : ℝ≥0) * p.2.1) = u.1 t}
  have heq : {u : S | ∃ k : ℕ, 0 < k ∧
      ∀ t : ℝ≥0, u.1 (t + (k : ℝ≥0) * p.2.1) = u.1 t} =
      ⋂ t : ℝ≥0, {u : S | u.1 t = u.1 0} := by
    ext u
    rw [mem_iInter]
    constructor
    · intro hper t
      by_contra ht
      exact hp ⟨u.1, u.2, hper, t, ht⟩
    · intro hconst
      exact ⟨1, Nat.one_pos, fun t => (hconst _).trans (hconst t).symm⟩
  rw [heq]
  exact isClosed_iInter fun t => isClosed_eq
    ((continuous_eval_const t).comp continuous_subtype_val)
    ((continuous_eval_const (0 : ℝ≥0)).comp continuous_subtype_val)

end OMA.R_mo_157746_R1
