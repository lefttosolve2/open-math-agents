import FormalConjectures.ErdosProblems.«102»

/-!
# Erdős 102 (five): separating the combinatorial core from the trivial density range

The target asks `5 ≤ h_c(n)` eventually for every `c > 0`. Two independent pieces suffice.

`H1` is the combinatorial core, stated directly on point sets with no five collinear points: the number
of lines carrying four of the points is `o(n²)`. This is the counting statement behind Erdős Problem 101,
and it is the only place where the geometry lives; it mentions neither `h` nor any density.

`H2` is the complementary density range, and it is a provable counting lemma: for `c > 1/12` no
configuration is admissible at all, so `h_c(n) = ⊤`. The reason is that a line through four points of
`P` contains six of the `n(n-1)/2` pairs of `P`, and two distinct lines share at most one point, so
`6 · richLineCount P ≤ n(n-1)/2`, i.e. `richLineCount P ≤ n(n-1)/12 < n²/12 < c n²`.

`main` proves the case split: below the threshold it hands every admissible configuration to `H1`, which
forbids four-point lines from reaching `c n²` and hence forces a line with five points; above it uses
`h_c(n) = ⊤`.
-/

-- Credit: @xiaoxiaohu1453

namespace OMA.R_Erdos102_erdos_102_variants_five_R3

open EuclideanGeometry Filter

/-- Combinatorial core (the counting content of Erdős 101): a set of `n` points with no five collinear
points spans `o(n²)` lines that contain four of its points. -/
def H1 : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop,
    ∀ P : Finset ℝ², P.card = n →
      (∀ L : AffineSubspace ℝ ℝ², IsLine L → Erdos102.pointsOn P L ≤ 4) →
      Erdos102.richLineCount P < c * (n : ℝ) ^ 2

/-- Trivial density range: for `c > 1/12` no `n`-point set (`n ≥ 1`) carries `c n²` rich lines. -/
def H2 : Prop :=
  ∀ c : ℝ, 1 / 12 < c → ∀ n : ℕ, 1 ≤ n → Erdos102.h c n = ⊤

theorem main : H1 → H2 → type_of% @Erdos102.erdos_102.variants.five := by
  intro h1 h2 c hc
  by_cases hc12 : c ≤ 1 / 12
  · filter_upwards [h1 c hc] with n hn
    refine (Erdos102.le_h_iff c n 5).2 ?_
    intro P hP
    by_cases hex : ∃ L : AffineSubspace ℝ ℝ², IsLine L ∧ 4 < Erdos102.pointsOn P L
    · obtain ⟨L, hL, hgt⟩ := hex
      exact ⟨L, hL, by omega⟩
    · have hAll : ∀ L : AffineSubspace ℝ ℝ², IsLine L → Erdos102.pointsOn P L ≤ 4 := by
        intro L hL
        by_contra hle
        exact hex ⟨L, hL, lt_of_not_ge hle⟩
      exfalso
      have hlt := hn P hP.1 hAll
      have hle := hP.2
      linarith
  · have hc12' : 1 / 12 < c := lt_of_not_ge hc12
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [h2 c hc12' n hn]
    exact le_top

end OMA.R_Erdos102_erdos_102_variants_five_R3
