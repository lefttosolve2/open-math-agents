import OMAStatements.S_mo_483734
import Mathlib.Combinatorics.SimpleGraph.Finsubgraph

namespace OMA.R_mo_483734_R1

open OMA.S_mo_483734

private theorem finite_colorable {V : Type} (G : SimpleGraph V) (k : ℕ) :
    G.Colorable k ↔ ∀ s : Finset V, (G.induce (s : Set V)).Colorable k := by
  classical
  constructor
  · rintro ⟨c⟩ s
    exact ⟨SimpleGraph.Coloring.mk (fun v => c v.val) (fun h => c.valid h)⟩
  · intro h
    apply SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom
    intro F hf
    have c := Classical.choice (h hf.toFinset)
    have heq : (hf.toFinset : Set V) = F.verts := hf.coe_toFinset
    rw [heq] at c
    exact SimpleGraph.Coloring.mk c (fun h => c.valid (F.adj_sub h))

/-- The bound given by cubes of side length 1/(n+1) with a period of n+2 cubes
in each coordinate. It is uniform in the finite point configuration. -/
def H1 : Prop :=
  ∀ (n : ℕ) (s : Finset (EuclideanSpace ℝ (Fin n))),
    ((unitDistanceGraph n).induce (s : Set _)).Colorable ((n + 2) ^ n)

/-- A finite obstruction to k colors in dimension n yields a possibly different
finite obstruction to k+1 colors in the next dimension. Only the range below
the cube-coloring bound is needed. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → k + 1 ≤ (n + 2) ^ n →
    (∃ s : Finset (EuclideanSpace ℝ (Fin n)),
      ¬ ((unitDistanceGraph n).induce (s : Set _)).Colorable k) →
    ∃ t : Finset (EuclideanSpace ℝ (Fin (n + 1))),
      ¬ ((unitDistanceGraph (n + 1)).induce (t : Set _)).Colorable (k + 1)

theorem main : H1 → H2 → type_of% @OMA.S_mo_483734.main := by
  classical
  intro cubes lift n hn
  let G := unitDistanceGraph n
  let J := unitDistanceGraph (n + 1)
  have bound : G.Colorable ((n + 2) ^ n) :=
    (finite_colorable G _).mpr (cubes n)
  let m := G.chromaticNumber.toNat
  have eqm : (m : ℕ∞) = G.chromaticNumber :=
    ENat.natCast_toNat (ne_of_lt (bound.chromaticNumber_le.trans_lt (ENat.natCast_lt_top _)))
  have hm : m ≠ 0 := by
    intro h
    obtain ⟨c⟩ := SimpleGraph.colorable_chromaticNumber bound
    have v : Fin m := c 0
    exact Fin.elim0 (h ▸ v)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have eqk : G.chromaticNumber = (k : ℕ∞) + 1 := by
    rw [← eqm, hk, Nat.cast_succ]
  have noColor := (SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mp eqk).2
  have hbad : ∃ s : Finset (EuclideanSpace ℝ (Fin n)),
      ¬ (G.induce (s : Set _)).Colorable k := by
    by_contra! allColor
    exact noColor ((finite_colorable G k).mpr allColor)
  have hbound : k + 1 ≤ (n + 2) ^ n := by
    have hc := bound.chromaticNumber_le
    rw [eqk, ← Nat.cast_succ] at hc
    exact_mod_cast hc
  obtain ⟨t, ht⟩ := lift n k hn hbound hbad
  have hJ : ¬ J.Colorable (k + 1) := fun h => ht ((finite_colorable J _).mp h t)
  have hj : (↑(k + 1) : ℕ∞) < J.chromaticNumber :=
    lt_of_not_ge (fun hj => hJ (SimpleGraph.chromaticNumber_le_iff_colorable.mp hj))
  rw [eqk, ← Nat.cast_succ]
  exact hj

end OMA.R_mo_483734_R1
