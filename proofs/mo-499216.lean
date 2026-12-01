import OMAStatements.S_mo_499216
import Mathlib

/-!
Counterexample: `G = ℤ × ℝ` (written multiplicatively), where `ℤ` carries the right-ray topology
(open sets are the up-sets `Ioi a`, unions and finite intersections) and `ℝ` the usual one.
Addition is continuous, so `G` is a paratopological group, and `Ici n × [y-1, y+1]` is a compact
neighbourhood of `(n, y)` (every open set containing `n` contains `Ici n`).  The closed sets
`A = ℤ × {0}` and `B = ⋃ₙ (-∞, -n] × {1/(n+1)}` are disjoint, but any open `U ⊇ A` contains
`Ici 0 × (-δ, δ)` and any open `V ⊇ B` contains `(0, 1/(n+1))`, so `U ∩ V ≠ ∅`.
-/

namespace OMA.S_mo_499216.Proof

/-- The integers with the right-ray topology. -/
def Z1 : Type := ℤ

instance : AddCommGroup Z1 := inferInstanceAs (AddCommGroup ℤ)
instance : LinearOrder Z1 := inferInstanceAs (LinearOrder ℤ)

instance : TopologicalSpace Z1 := TopologicalSpace.generateFrom {s | ∃ a : Z1, s = Set.Ioi a}

theorem z1_isOpen_Ioi (a : Z1) : IsOpen (Set.Ioi a) :=
  TopologicalSpace.GenerateOpen.basic _ ⟨a, rfl⟩

theorem isUpper_of_isOpen {U : Set Z1} (hU : IsOpen U) {x y : Z1} (hx : x ∈ U) (hxy : x ≤ y) :
    y ∈ U := by
  induction hU generalizing x y with
  | basic s hs =>
    obtain ⟨a, rfl⟩ := hs
    exact lt_of_lt_of_le hx hxy
  | univ => trivial
  | inter s t _ _ ihs iht => exact ⟨ihs hx.1 hxy, iht hx.2 hxy⟩
  | sUnion S _ ih =>
    obtain ⟨s, hs, hxs⟩ := Set.mem_sUnion.mp hx
    exact Set.mem_sUnion.mpr ⟨s, hs, ih s hs hxs hxy⟩

def toZ (a : Z1) : ℤ := a
def ofZ (n : ℤ) : Z1 := n
theorem toZ_add (a b : Z1) : toZ (a + b) = toZ a + toZ b := rfl
theorem toZ_ofZ (n : ℤ) : toZ (ofZ n) = n := rfl
theorem z1_lt (a b : Z1) : a < b ↔ toZ a < toZ b := Iff.rfl
theorem z1_le (a b : Z1) : a ≤ b ↔ toZ a ≤ toZ b := Iff.rfl
theorem toZ_zero : toZ 0 = 0 := rfl

instance : ContinuousAdd Z1 := by
  constructor
  rw [continuous_generateFrom_iff]
  rintro s ⟨c, rfl⟩
  have : (fun p : Z1 × Z1 => p.1 + p.2) ⁻¹' Set.Ioi c =
      ⋃ k : Z1, Set.Ioi k ×ˢ Set.Ioi (ofZ (toZ c - toZ k - 1)) := by
    ext ⟨a, b⟩
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, Set.mem_prod, z1_lt, toZ_add,
      toZ_ofZ]
    constructor
    · intro h
      refine ⟨ofZ (toZ a - 1), ?_, ?_⟩ <;> simp only [toZ_ofZ] <;> omega
    · rintro ⟨k, hk1, hk2⟩
      omega
  rw [this]
  exact isOpen_iUnion fun k => (z1_isOpen_Ioi k).prod (z1_isOpen_Ioi _)

theorem isCompact_Ici' (n : Z1) : IsCompact (Set.Ici n) := by
  apply isCompact_of_finite_subcover
  intro ι U hU hcov
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov (Set.mem_Ici.mpr le_rfl))
  refine ⟨{i}, ?_⟩
  intro y hy
  simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left]
  exact isUpper_of_isOpen (hU i) hi hy

abbrev G := Multiplicative (Z1 × ℝ)

instance : WeaklyLocallyCompactSpace G := by
  constructor
  intro p
  refine ⟨Set.Ici p.1 ×ˢ Metric.closedBall p.2 1,
    (isCompact_Ici' p.1).prod (isCompact_closedBall _ _), ?_⟩
  apply mem_nhds_iff.mpr
  refine ⟨Set.Ici p.1 ×ˢ Metric.ball p.2 1, Set.prod_mono le_rfl Metric.ball_subset_closedBall,
    ?_, ⟨show p.1 ≤ p.1 from le_rfl, Metric.mem_ball_self one_pos⟩⟩
  have : Set.Ici p.1 = Set.Ioi (ofZ (toZ p.1 - 1)) := by
    ext x
    simp only [Set.mem_Ici, Set.mem_Ioi, z1_le, z1_lt, toZ_ofZ]
    omega
  rw [this]
  exact (z1_isOpen_Ioi _).prod Metric.isOpen_ball

end OMA.S_mo_499216.Proof

open OMA.S_mo_499216.Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499216.main) := by
  intro h
  have hN := h G
  -- the two closed sets, viewed in `Z1 × ℝ`
  let A : Set (Z1 × ℝ) := {p | p.2 = 0}
  let Bn : ℕ → Set (Z1 × ℝ) := fun n => Set.Iic (ofZ (-(n : ℤ))) ×ˢ {((n : ℝ) + 1)⁻¹}
  let B : Set (Z1 × ℝ) := ⋃ n, Bn n
  have hA : IsClosed A := isClosed_eq continuous_snd continuous_const
  have hB : IsClosed B := by
    apply LocallyFinite.isClosed_iUnion
    · intro p
      refine ⟨Set.Ioi (ofZ (toZ p.1 - 1)) ×ˢ Set.univ, ?_, ?_⟩
      · apply (((z1_isOpen_Ioi _).prod isOpen_univ)).mem_nhds
        refine ⟨?_, trivial⟩
        show ofZ (toZ p.1 - 1) < p.1
        rw [z1_lt, toZ_ofZ]; omega
      · apply (Set.finite_Iic (Int.toNat (-(toZ p.1)))).subset
        intro n hn
        obtain ⟨q, hq1, hq2⟩ := hn
        have e1 : q.1 ≤ ofZ (-(n : ℤ)) := hq1.1
        have e2 : ofZ (toZ p.1 - 1) < q.1 := hq2.1
        rw [z1_le, toZ_ofZ] at e1
        rw [z1_lt, toZ_ofZ] at e2
        simp only [Set.mem_Iic]
        omega
    · intro n
      apply IsClosed.prod _ isClosed_singleton
      have : (Set.Iic (ofZ (-(n : ℤ))))ᶜ = Set.Ioi (ofZ (-(n : ℤ))) := Set.compl_Iic
      rw [← isOpen_compl_iff, this]
      exact z1_isOpen_Ioi _
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro p hpA hpB
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hpB
    have h1 : p.2 = 0 := hpA
    have h2 : p.2 = ((n : ℝ) + 1)⁻¹ := hn.2
    rw [h1] at h2
    have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    linarith
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := hN.normal A B hA hB hdisj
  -- `U` contains a box around `(0, 0)`
  have h00 : ((0 : Z1), (0 : ℝ)) ∈ U := hAU (show (0 : ℝ) = 0 from rfl)
  obtain ⟨s, hs, t, ht, hst⟩ := mem_nhds_prod_iff.mp (hU.mem_nhds h00)
  obtain ⟨W, hWs, hWo, hW0⟩ := mem_nhds_iff.mp hs
  obtain ⟨δ, hδ, hδt⟩ := Metric.mem_nhds_iff.mp ht
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  -- the point of `B` in row `n`
  have hq : (ofZ (-(n : ℤ)), ((n : ℝ) + 1)⁻¹) ∈ V := by
    apply hBV
    exact Set.mem_iUnion.mpr ⟨n, ⟨Set.mem_Iic.mpr le_rfl, rfl⟩⟩
  obtain ⟨s', hs', t', ht', hst'⟩ := mem_nhds_prod_iff.mp (hV.mem_nhds hq)
  obtain ⟨W', hW's, hW'o, hW'0⟩ := mem_nhds_iff.mp hs'
  -- the common point `(0, 1/(n+1))`
  have hz : ((0 : Z1), ((n : ℝ) + 1)⁻¹) ∈ U := by
    apply hst
    refine ⟨hWs hW0, hδt ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    rw [one_div] at hn
    exact hn
  have hz' : ((0 : Z1), ((n : ℝ) + 1)⁻¹) ∈ V := by
    apply hst'
    refine ⟨hW's (isUpper_of_isOpen hW'o hW'0 ?_), mem_of_mem_nhds ht'⟩
    rw [z1_le, toZ_ofZ, toZ_zero]
    omega
  exact Set.disjoint_left.mp hUV hz hz'
