import OMAReductions.R_Erdos101_erdos_101_R8_H2_R2
import Mathlib.Tactic

-- Reduction Erdos101.erdos_101.R8.H2.R2.H2.R1 of step Erdos101.erdos_101.R8.H2.R2.H2
-- Credit: @JustinFleenor

/-!
# Radial-Ray Exclusion, Coaxal Tangent-Pencil Disjointness, and Concyclic Two-Anchor Codegree Extraction

Reduces `OMA.R_Erdos101_erdos_101_R8_H2_R2.H2` (extremal sparsity of dyadic `D`-near-regular
four-point origin-circle systems `(Sstar, U, W, D)`) by proving two unconditional Apollonian /
radial incidence caps for origin-passing circles `q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1` and
extracting a popular concyclic anchor pair `q1 ≠ q2 ∈ W` via second-moment codegree counting:

Unconditionally proved below:
1. `origin_radial_ray_cap`: for every `q ∈ Sstar`, no concyclic neighbor of `q` across `U` can lie
   on the radial line `q 0 * r 1 - q 1 * r 0 = 0` (`origin_circle_nonradial`), so the radial fiber
   and the `3 * deg_U(q)` concyclic partners of `q` are disjoint in `Sstar`, yielding
   `(Sstar.filter (fun r => q 0 * r 1 - q 1 * r 0 = 0)).card + 3 * deg_U(q) ≤ Sstar.card`.
2. `origin_tangent_pencil_cap`: any two distinct origin-circles `u1 ≠ u2 ∈ U` with collinear
   centers (`u0 0 * u 1 - u0 1 * u 0 = 0`, tangent to a common line at the origin) are disjoint on
   `ℝ² \ {0}`, giving `4 * (U.filter (fun u => u0 0 * u 1 - u0 1 * u 0 = 0)).card ≤ Sstar.card`.

This splits `OMA.R_Erdos101_erdos_101_R8_H2_R2.H2` into:
- `H1`: Concyclic `W`-neighborhood first-moment lower bound `3 * (|W| * D) ≤ ∑ r ∈ Sstar, deg_W(r)`
  and Cauchy-Schwarz second-moment inequality `(∑ deg_W(r))^2 ≤ |Sstar| * ∑ deg_W(r)^2`.
- `H2`: Off-diagonal second-moment extraction of two distinct points `q1 ≠ q2 ∈ W` sharing a heavy
  common concyclic neighborhood in `Sstar`.
- `H3`: Sparsity of dyadic origin-circle arrangements carrying a linear-sized common concyclic
  two-anchor neighborhood `(q1, q2)` alongside the radial-ray and coaxal tangent-pencil bounds.
-/

namespace OMA.R_Erdos101_erdos_101_R8_H2_R2_H2_R1

open EuclideanGeometry
open scoped Classical BigOperators

/-- Concyclic `W`-degree first-moment and Cauchy-Schwarz second-moment bounds over `Sstar`: since
each `q ∈ W` has at least `3 * D` distinct concyclic partners across `U`, the `W`-concyclic degree
sum over `Sstar` is at least `3 * (|W| * D)` and satisfies Cauchy-Schwarz. -/
def H1 : Prop :=
  ∀ (Sstar U W : Finset ℝ²) (D : ℕ), (0 : ℝ²) ∉ Sstar → W ⊆ Sstar →
    (∀ u ∈ U, u ≠ 0 ∧
      (Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 4) →
    (∀ q ∈ W,
      D ≤ (U.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card) →
    let f : ℝ² → ℕ := fun r =>
      (W.filter (fun q => q ≠ r ∧ ∃ u ∈ U,
        q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1 ∧
        r 0 ^ 2 + r 1 ^ 2 = u 0 * r 0 + u 1 * r 1)).card
    3 * (W.card * D) ≤ ∑ r ∈ Sstar, f r ∧
      (∑ r ∈ Sstar, f r) ^ 2 ≤ Sstar.card * ∑ r ∈ Sstar, f r ^ 2

/-- Off-diagonal second-moment concyclic pair extraction: when `∑ r ∈ Sstar, f r ≥ M ≥ 2 * |Sstar|`,
averaging over ordered distinct pairs `(q1, q2) ∈ W.offDiag` produces `q1 ≠ q2 ∈ W` whose common
concyclic neighborhood in `Sstar` has cardinality at least `M^2 / (2 * |Sstar| * |W|^2)`. -/
def H2 : Prop :=
  ∀ (Sstar U W : Finset ℝ²) (M : ℕ), W ⊆ Sstar →
    2 ≤ Sstar.card → 2 * Sstar.card ≤ M →
    let f : ℝ² → ℕ := fun r =>
      (W.filter (fun q => q ≠ r ∧ ∃ u ∈ U,
        q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1 ∧
        r 0 ^ 2 + r 1 ^ 2 = u 0 * r 0 + u 1 * r 1)).card
    M ≤ ∑ r ∈ Sstar, f r →
    (∑ r ∈ Sstar, f r) ^ 2 ≤ Sstar.card * ∑ r ∈ Sstar, f r ^ 2 →
    ∃ q1 ∈ W, ∃ q2 ∈ W, q1 ≠ q2 ∧
      M ^ 2 ≤ 2 * Sstar.card * W.card ^ 2 *
        (Sstar.filter (fun r =>
          (q1 ≠ r ∧ ∃ u ∈ U,
            q1 0 ^ 2 + q1 1 ^ 2 = u 0 * q1 0 + u 1 * q1 1 ∧
            r 0 ^ 2 + r 1 ^ 2 = u 0 * r 0 + u 1 * r 1) ∧
          (q2 ≠ r ∧ ∃ u ∈ U,
            q2 0 ^ 2 + q2 1 ^ 2 = u 0 * q2 0 + u 1 * q2 1 ∧
            r 0 ^ 2 + r 1 ^ 2 = u 0 * r 0 + u 1 * r 1))).card

/-- Extremal sparsity of dyadic origin-circle systems equipped with radial-ray and coaxal
tangent-pencil fiber caps and a popular concyclic anchor pair `q1 ≠ q2 ∈ W`. -/
def H3 : Prop :=
  ∀ ε c : ℝ, 0 < ε → 0 < c → ∃ N : ℕ,
    ∀ (Sstar U W : Finset ℝ²) (D : ℕ) (q1 q2 : ℝ²),
      N ≤ Sstar.card → (0 : ℝ²) ∉ Sstar → W ⊆ Sstar →
      q1 ∈ W → q2 ∈ W → q1 ≠ q2 →
      (∀ u : ℝ², u ≠ 0 →
        (Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card ≤ 4) →
      (∀ u ∈ U, u ≠ 0 ∧
        (Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 4) →
      (∀ q ∈ Sstar,
        (Sstar.filter (fun r => q 0 * r 1 - q 1 * r 0 = 0)).card +
          3 * (U.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card ≤
          Sstar.card) →
      (∀ u0 ∈ U,
        4 * (U.filter (fun u => u0 0 * u 1 - u0 1 * u 0 = 0)).card ≤ Sstar.card) →
      12 * U.card ≤ Sstar.card * (Sstar.card - 1) →
      16 * U.card ^ 2 ≤ Sstar.card *
        ∑ q ∈ Sstar, (U.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card ^ 2 →
      c * (Sstar.card : ℝ) ≤ (W.card : ℝ) →
      c * (Sstar.card : ℝ) ≤ (D : ℝ) → 3 * D ≤ Sstar.card →
      (∀ q ∈ W,
        D ≤ (U.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card ∧
        (U.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card < 2 * D) →
      (9 * c ^ 2 / 2) * (Sstar.card : ℝ) ≤
        (Sstar.filter (fun r =>
          (q1 ≠ r ∧ ∃ u ∈ U,
            q1 0 ^ 2 + q1 1 ^ 2 = u 0 * q1 0 + u 1 * q1 1 ∧
            r 0 ^ 2 + r 1 ^ 2 = u 0 * r 0 + u 1 * r 1) ∧
          (q2 ≠ r ∧ ∃ u ∈ U,
            q2 0 ^ 2 + q2 1 ^ 2 = u 0 * q2 0 + u 1 * q2 1 ∧
            r 0 ^ 2 + r 1 ^ 2 = u 0 * r 0 + u 1 * r 1))).card →
      (U.card : ℝ) ≤ ε * (Sstar.card : ℝ) ^ 2

theorem origin_radial_ray_cap {Sstar U : Finset ℝ²} (h0 : (0 : ℝ²) ∉ Sstar)
    (hU4 : ∀ u ∈ U, u ≠ 0 ∧
      (Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 4)
    {q : ℝ²} (hq : q ∈ Sstar) :
    (Sstar.filter (fun r => q 0 * r 1 - q 1 * r 0 = 0)).card +
      3 * (U.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card ≤ Sstar.card := by
  let Ray := Sstar.filter (fun r => q 0 * r 1 - q 1 * r 0 = 0)
  let Uq := U.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)
  let stars : ℝ² → Finset ℝ² :=
    fun u => (Sstar.filter (fun r => r 0 ^ 2 + r 1 ^ 2 = u 0 * r 0 + u 1 * r 1)).erase q
  have hq0 : q ≠ 0 := fun h => h0 (h ▸ hq)
  have hdisjU : (Uq : Set ℝ²).PairwiseDisjoint stars := by
    intro u1 hu1 u2 hu2 hne
    apply Finset.disjoint_left.mpr
    intro r hr1 hr2
    obtain ⟨hrq, hr1f⟩ := Finset.mem_erase.mp hr1
    obtain ⟨_, hr2f⟩ := Finset.mem_erase.mp hr2
    exact hne (OMA.R_Erdos101_erdos_101_R8_H2_R2.origin_circle_unique_of_pair hq0
      (fun h => h0 (h ▸ (Finset.mem_filter.mp hr1f).1)) hrq.symm
      (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hr1f).2
      (Finset.mem_filter.mp hu2).2 (Finset.mem_filter.mp hr2f).2)
  have hcard : ∀ u ∈ Uq, (stars u).card = 3 := by
    intro u hu
    dsimp only [stars]
    have hqmem : q ∈ Sstar.filter (fun r => r 0 ^ 2 + r 1 ^ 2 = u 0 * r 0 + u 1 * r 1) :=
      Finset.mem_filter.mpr ⟨hq, (Finset.mem_filter.mp hu).2⟩
    rw [Finset.card_erase_of_mem hqmem, (hU4 u (Finset.mem_filter.mp hu).1).2]
  have hdisjRay : Disjoint Ray (Uq.biUnion stars) := by
    apply Finset.disjoint_left.mpr
    intro r hrRay hrB
    have hdet0 : q 0 * r 1 - q 1 * r 0 = 0 := (Finset.mem_filter.mp hrRay).2
    obtain ⟨u, huUq, hru⟩ := Finset.mem_biUnion.mp hrB
    obtain ⟨hrq, hrf⟩ := Finset.mem_erase.mp hru
    have hr0 : r ≠ 0 := fun h => h0 (h ▸ (Finset.mem_filter.mp hrf).1)
    exact OMA.R_Erdos101_erdos_101_R8_H2_R2.origin_circle_nonradial hq0 hr0 hrq.symm
      (Finset.mem_filter.mp huUq).2 (Finset.mem_filter.mp hrf).2 hdet0
  have hsub : Ray ∪ Uq.biUnion stars ⊆ Sstar := by
    intro r hr
    rcases Finset.mem_union.mp hr with hrRay | hrB
    · exact (Finset.mem_filter.mp hrRay).1
    · obtain ⟨u, _, hru⟩ := Finset.mem_biUnion.mp hrB
      exact (Finset.mem_filter.mp (Finset.mem_erase.mp hru).2).1
  calc
    Ray.card + 3 * Uq.card = Ray.card + ∑ u ∈ Uq, (stars u).card := by
      rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = Ray.card + (Uq.biUnion stars).card := by rw [Finset.card_biUnion hdisjU]
    _ = (Ray ∪ Uq.biUnion stars).card := (Finset.card_union_of_disjoint hdisjRay).symm
    _ ≤ Sstar.card := Finset.card_le_card hsub

theorem origin_tangent_pencil_cap {Sstar U : Finset ℝ²} (h0 : (0 : ℝ²) ∉ Sstar)
    (hU4 : ∀ u ∈ U, u ≠ 0 ∧
      (Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 4)
    {u0 : ℝ²} (hu0 : u0 ∈ U) :
    4 * (U.filter (fun u => u0 0 * u 1 - u0 1 * u 0 = 0)).card ≤ Sstar.card := by
  let Pu := U.filter (fun u => u0 0 * u 1 - u0 1 * u 0 = 0)
  let pts : ℝ² → Finset ℝ² :=
    fun u => Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)
  have hu0_ne : u0 ≠ 0 := (hU4 u0 hu0).1
  have hu0_sq : 0 < u0 0 ^ 2 + u0 1 ^ 2 := by
    by_contra hle
    have hx : u0 0 = 0 := by nlinarith [sq_nonneg (u0 0), sq_nonneg (u0 1)]
    have hy : u0 1 = 0 := by nlinarith [sq_nonneg (u0 0), sq_nonneg (u0 1)]
    exact hu0_ne (by ext i; fin_cases i <;> simp [hx, hy])
  have hdisj : (Pu : Set ℝ²).PairwiseDisjoint pts := by
    intro u1 hu1 u2 hu2 hne
    apply Finset.disjoint_left.mpr
    intro q hq1f hq2f
    have hd1 : u0 0 * u1 1 - u0 1 * u1 0 = 0 := (Finset.mem_filter.mp hu1).2
    have hd2 : u0 0 * u2 1 - u0 1 * u2 0 = 0 := (Finset.mem_filter.mp hu2).2
    have hdet_mul : (u0 0 ^ 2 + u0 1 ^ 2) * (u1 0 * u2 1 - u1 1 * u2 0) = 0 := by
      linear_combination (u0 0 * u1 0 + u0 1 * u1 1) * hd2 - (u0 0 * u2 0 + u0 1 * u2 1) * hd1
    have hdet : u1 0 * u2 1 - u1 1 * u2 0 = 0 :=
      (mul_eq_zero.mp hdet_mul).resolve_left (ne_of_gt hu0_sq)
    obtain ⟨hqS, hq1⟩ := Finset.mem_filter.mp hq1f
    have hq2 := (Finset.mem_filter.mp hq2f).2
    have hq0 : q ≠ 0 := fun h => h0 (h ▸ hqS)
    have hq_sq : 0 < q 0 ^ 2 + q 1 ^ 2 := by
      by_contra hle
      have hx : q 0 = 0 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
      have hy : q 1 = 0 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
      exact hq0 (by ext i; fin_cases i <;> simp [hx, hy])
    have hx_mul : (u2 0 - u1 0) * (q 0 ^ 2 + q 1 ^ 2) = 0 := by
      linear_combination u2 0 * hq1 - u1 0 * hq2 - q 1 * hdet
    have hy_mul : (u2 1 - u1 1) * (q 0 ^ 2 + q 1 ^ 2) = 0 := by
      linear_combination u2 1 * hq1 - u1 1 * hq2 + q 0 * hdet
    have hx_eq : u1 0 = u2 0 :=
      (sub_eq_zero.mp ((mul_eq_zero.mp hx_mul).resolve_right (ne_of_gt hq_sq))).symm
    have hy_eq : u1 1 = u2 1 :=
      (sub_eq_zero.mp ((mul_eq_zero.mp hy_mul).resolve_right (ne_of_gt hq_sq))).symm
    exact hne (by ext i; fin_cases i <;> simp [hx_eq, hy_eq])
  have hcard : ∀ u ∈ Pu, (pts u).card = 4 :=
    fun u hu => (hU4 u (Finset.mem_filter.mp hu).1).2
  have hsub : Pu.biUnion pts ⊆ Sstar := by
    intro q hq
    obtain ⟨u, _, hqu⟩ := Finset.mem_biUnion.mp hq
    exact (Finset.mem_filter.mp hqu).1
  calc
    4 * Pu.card = ∑ u ∈ Pu, (pts u).card := by
      rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (Pu.biUnion pts).card := (Finset.card_biUnion hdisj).symm
    _ ≤ Sstar.card := Finset.card_le_card hsub

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R8_H2_R2.H2 := by
  intro h1 h2 h3 ε c hε hc
  obtain ⟨N3, hsparse⟩ := h3 ε c hε hc
  let N0 : ℕ := ⌈2 / (3 * c)⌉₊ + 1
  refine ⟨max N3 (max 2 N0),
    fun Sstar U W D hN h0 hle4 hU4 hpack hcs hWS hWcard hDge hDle hWD hWdeg => ?_⟩
  have hN3 : N3 ≤ Sstar.card := (le_max_left _ _).trans hN
  have hN2 : 2 ≤ Sstar.card := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNN0 : N0 ≤ Sstar.card := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  obtain ⟨hM_sum, hcs_f⟩ := h1 Sstar U W D h0 hWS hU4 (fun q hq => (hWdeg q hq).1)
  let M : ℕ := 3 * (W.card * D)
  have hM_real : (3 * c) * (Sstar.card : ℝ) ^ 2 ≤ (M : ℝ) := by
    have hcast : (M : ℝ) = 3 * ((W.card : ℝ) * (D : ℝ)) := by dsimp only [M]; push_cast; ring
    linarith
  have h2S_lt : 2 / (3 * c) < (Sstar.card : ℝ) := by
    calc
      2 / (3 * c) ≤ (⌈2 / (3 * c)⌉₊ : ℝ) := Nat.le_ceil _
      _ < (N0 : ℝ) := by dsimp only [N0]; push_cast; linarith
      _ ≤ (Sstar.card : ℝ) := by exact_mod_cast hNN0
  have h2_lt_3cS : 2 < (3 * c) * (Sstar.card : ℝ) := by
    have := mul_lt_mul_of_pos_left h2S_lt (by positivity : 0 < 3 * c)
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  have h2S_le_M : 2 * Sstar.card ≤ M := by
    have hSpos : (0 : ℝ) ≤ (Sstar.card : ℝ) := Nat.cast_nonneg _
    have hr : (2 : ℝ) * (Sstar.card : ℝ) ≤ (M : ℝ) := by nlinarith
    exact_mod_cast hr
  obtain ⟨q1, hq1W, q2, hq2W, hq12, hcommon_nat⟩ :=
    h2 Sstar U W M hWS hN2 h2S_le_M hM_sum hcs_f
  let common := Sstar.filter (fun r =>
    (q1 ≠ r ∧ ∃ u ∈ U,
      q1 0 ^ 2 + q1 1 ^ 2 = u 0 * q1 0 + u 1 * q1 1 ∧
      r 0 ^ 2 + r 1 ^ 2 = u 0 * r 0 + u 1 * r 1) ∧
    (q2 ≠ r ∧ ∃ u ∈ U,
      q2 0 ^ 2 + q2 1 ^ 2 = u 0 * q2 0 + u 1 * q2 1 ∧
      r 0 ^ 2 + r 1 ^ 2 = u 0 * r 0 + u 1 * r 1))
  change M ^ 2 ≤ 2 * Sstar.card * W.card ^ 2 * common.card at hcommon_nat
  have hWS_card : W.card ≤ Sstar.card := Finset.card_le_card hWS
  have hcommon_S3 : M ^ 2 ≤ 2 * Sstar.card ^ 3 * common.card := by
    calc
      M ^ 2 ≤ 2 * Sstar.card * W.card ^ 2 * common.card := hcommon_nat
      _ ≤ 2 * Sstar.card * Sstar.card ^ 2 * common.card :=
          Nat.mul_le_mul_right common.card
            (Nat.mul_le_mul_left (2 * Sstar.card) (Nat.pow_le_pow_left hWS_card 2))
      _ = 2 * Sstar.card ^ 3 * common.card := by ring
  have hcommon_real : (9 * c ^ 2 / 2) * (Sstar.card : ℝ) ≤ (common.card : ℝ) := by
    have hcast : (M : ℝ) ^ 2 ≤ 2 * (Sstar.card : ℝ) ^ 3 * (common.card : ℝ) := by
      exact_mod_cast hcommon_S3
    have hM_nonneg : 0 ≤ (3 * c) * (Sstar.card : ℝ) ^ 2 := by positivity
    have hsq : ((3 * c) * (Sstar.card : ℝ) ^ 2) ^ 2 ≤ (M : ℝ) ^ 2 :=
      pow_le_pow_left₀ hM_nonneg hM_real 2
    have h4 : (Sstar.card : ℝ) ^ 3 * ((9 * c ^ 2) * (Sstar.card : ℝ)) ≤
        (Sstar.card : ℝ) ^ 3 * (2 * (common.card : ℝ)) := by
      linarith [show ((3 * c) * (Sstar.card : ℝ) ^ 2) ^ 2 =
          (Sstar.card : ℝ) ^ 3 * ((9 * c ^ 2) * (Sstar.card : ℝ)) by ring,
        show 2 * (Sstar.card : ℝ) ^ 3 * (common.card : ℝ) =
          (Sstar.card : ℝ) ^ 3 * (2 * (common.card : ℝ)) by ring]
    have hS3_pos : (0 : ℝ) < (Sstar.card : ℝ) ^ 3 := by
      have : (0 : ℝ) < (Sstar.card : ℝ) := by exact_mod_cast (by omega : 0 < Sstar.card)
      positivity
    have hlin := le_of_mul_le_mul_left h4 hS3_pos
    linarith
  exact hsparse Sstar U W D q1 q2 hN3 h0 hWS hq1W hq2W hq12 hle4 hU4
    (fun q hq => origin_radial_ray_cap h0 hU4 hq)
    (fun u0 hu0 => origin_tangent_pencil_cap h0 hU4 hu0)
    hpack hcs hWcard hDge hDle hWdeg hcommon_real

end OMA.R_Erdos101_erdos_101_R8_H2_R2_H2_R1
