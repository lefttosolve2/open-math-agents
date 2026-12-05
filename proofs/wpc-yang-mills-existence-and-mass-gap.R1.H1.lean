import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1

/-!
# Step wpc-yang-mills-existence-and-mass-gap.R1.H1

Reduction of `PositiveFiniteMassGap` to a discrete spectral gap.

From natural numbers `k m` witnessing vanishing joint energy-momentum
projection on `(0, 1/(k+1)]` and nonzero projection on `(0, m+1)`,
one reads off `gap := 1/((k:ℝ)+1)` and `cutoff := ((m:ℝ)+1)` to
obtain `PositiveFiniteMassGap`.

The only auxiliary fact is that a `g.IsSimple` gauge group satisfies
`g.n ≥ 1`: when `g.n = 0` the ambient ring is `Matrix (Fin 1) (Fin 1) ℂ`
(isomorphic to `ℂ`, hence commutative), so the Lie algebra — a `ℝ`-submodule
of it — has zero commutator.

Credit: @JingyuanZhao
-/

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills

/-- The `1 × 1` complex matrix ring is commutative. Parameterized over `n`
so that `hn : n = 0` can be substituted, reducing the index type to the
literal `Fin 1`. -/
private theorem mat_one_one_comm {n : ℕ} (hn : n = 0)
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : A * B = B * A := by
  subst hn
  ext i j
  have hi : i = 0 := Fin.ext (by omega)
  have hj : j = 0 := Fin.ext (by omega)
  subst hi hj
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp
  ring

/-- `g.IsSimple` forces `g.n ≥ 1`. When `g.n = 0` the Lie algebra sits in
the commutative `1 × 1` complex matrix ring, so no nonzero commutator
exists. -/
private theorem dimGeqOneOfSimple (g : GaugeGroup) (hg : g.IsSimple) :
    1 ≤ g.n := by
  by_contra hn
  have h0 : g.n = 0 := by omega
  obtain ⟨X, hX, Y, hY, hne⟩ := hg.1
  -- X Y : Matrix (Fin (g.n + 1)); with g.n = 0 the ring is commutative
  have hcomm : X * Y = Y * X :=
    mat_one_one_comm (n := g.n) h0 X Y
  exact hne (sub_eq_zero.mpr hcomm)

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1.H1 := by
  intro hprem g hg
  have h1 : 1 ≤ g.n := dimGeqOneOfSimple g hg
  obtain ⟨C, hreg, order, hmono, T, hT, hcurv, htrans, k, m, hz, hnz⟩ :=
    hprem g h1 hg
  refine ⟨C, hreg, order, hmono, T, hT, hcurv, htrans, ?gap⟩
  refine ⟨1 / ((k : ℝ) + 1), ((m : ℝ) + 1), ?pos_gap, ?pos_cutoff, hz, hnz⟩
  · positivity
  · positivity
