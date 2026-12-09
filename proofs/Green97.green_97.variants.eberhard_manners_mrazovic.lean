import FormalConjectures.GreensOpenProblems.«97»
import Mathlib.Analysis.Fourier.ZMod

-- Problem: Green97.green_97.variants.eberhard_manners_mrazovic (Rolled up from merged reduction `Green97.green_97.variants.eberhard_manners_mrazovic.R2` and steps (`@wtho704, @apullin`).)
-- Credit: @apullin


-- Reduction Green97.green_97.variants.eberhard_manners_mrazovic.R2
-- Credit: @wtho704
-- Eberhard–Manners–Mrazović, arXiv:1510.05987, Sections 2, 3 and 7.

/-!
# Fourier reduction for additive triples of bijections

The finite Fourier identity reduces the asymptotic to a fixed-cutoff limit
on major arcs and a uniformly small contribution from their complement.
-/

namespace OMA.R_Green97_green_97_variants_eberhard_manners_mrazovic_R2

open Filter Asymptotics
open scoped BigOperators Topology

/-- The fixed-cutoff contribution of frequencies close to a constant vector. -/
def H1 : Prop :=
  let coeff (n : ℕ) [NeZero n] (ξ : Fin n → ZMod n) : ℂ :=
    ∑ π : Fin n ≃ ZMod n, ∏ i, ZMod.stdAddChar (ξ i * π i)
  ∀ M : ℕ, Tendsto (fun n : ℕ ↦
    if hn : n = 0 then 0 else
      letI : NeZero n := ⟨hn⟩
      (∑ ξ : Fin n → ZMod n,
        if ∃ a : ZMod n, (Finset.univ.filter fun i ↦ ξ i ≠ a).card ≤ 2 * M then
          (coeff n ξ ^ 2 * coeff n (-ξ)).re / (n.factorial : ℝ) ^ 3
        else 0) / (n : ℝ))
    (atTop ⊓ principal {n : ℕ | Odd n})
    (𝓝 (∑ j ∈ Finset.range (M + 1), (-(1 / 2) : ℝ) ^ j / (j.factorial : ℝ)))

/-- The complement has arbitrarily small normalized contribution as the cutoff increases. -/
def H2 : Prop :=
  let coeff (n : ℕ) [NeZero n] (ξ : Fin n → ZMod n) : ℂ :=
    ∑ π : Fin n ≃ ZMod n, ∏ i, ZMod.stdAddChar (ξ i * π i)
  ∀ ε > (0 : ℝ), ∃ M₀ : ℕ, ∀ M ≥ M₀,
    ∀ᶠ n : ℕ in atTop ⊓ principal {n : ℕ | Odd n},
      |if hn : n = 0 then 0 else
        letI : NeZero n := ⟨hn⟩
        (∑ ξ : Fin n → ZMod n,
          if ∃ a : ZMod n, (Finset.univ.filter fun i ↦ ξ i ≠ a).card ≤ 2 * M then
            0
          else (coeff n ξ ^ 2 * coeff n (-ξ)).re / (n.factorial : ℝ) ^ 3) / (n : ℝ)| < ε

lemma scalar_orthogonality {n : ℕ} [NeZero n] (t : ZMod n) :
    (∑ a : ZMod n, ZMod.stdAddChar (a * t)) = if t = 0 then (n : ℂ) else 0 := by
  by_cases h : t = 0
  · simp [h, ZMod.card]
  · rw [if_neg h]
    simpa only [AddChar.mulShift_apply, mul_comm _ t] using
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n h)

lemma finite_fourier_count (n : ℕ) [NeZero n] :
    let coeff (ξ : Fin n → ZMod n) : ℂ :=
      ∑ π : Fin n ≃ ZMod n, ∏ i, ZMod.stdAddChar (ξ i * π i)
    (Green97.numAdditiveTriples n : ℂ) * (n : ℂ) ^ n =
      ∑ ξ : Fin n → ZMod n, coeff ξ ^ 2 * coeff (-ξ) := by
  classical
  let E := Fin n ≃ ZMod n
  let phase (ξ x : Fin n → ZMod n) : ℂ := ∏ i, ZMod.stdAddChar (ξ i * x i)
  change _ = ∑ ξ : Fin n → ZMod n, (∑ π : E, phase ξ π) ^ 2 * (∑ π : E, phase (-ξ) π)
  have combine (ξ x y z : Fin n → ZMod n) :
      phase ξ x * phase ξ y * phase (-ξ) z =
        phase ξ (fun i ↦ x i + y i - z i) := by
    dsimp [phase]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [neg_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  have orthogonal (v : Fin n → ZMod n) :
      (∑ ξ : Fin n → ZMod n, phase ξ v) = if v = 0 then (n : ℂ) ^ n else 0 := by
    dsimp [phase]
    rw [← Fintype.prod_sum (fun (i : Fin n) (a : ZMod n) ↦ ZMod.stdAddChar (a * v i))]
    simp_rw [scalar_orthogonality]
    by_cases hv : v = 0
    · simp [hv]
    · have exists_nonzero : ∃ i, v i ≠ 0 := by
        by_contra! h
        exact hv (funext h)
      obtain ⟨i, hi⟩ := exists_nonzero
      rw [if_neg hv]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  have sum_third (a b : E) :
      (∑ c : E, if (fun i ↦ a i + b i - c i) = 0 then (n : ℂ) ^ n else 0) =
        if Function.Bijective (fun i ↦ a i + b i) then (n : ℂ) ^ n else 0 := by
    let f : Fin n → ZMod n := fun i ↦ a i + b i
    have zero_iff (c : E) :
        (fun i ↦ a i + b i - c i) = 0 ↔ (c : Fin n → ZMod n) = f := by
      constructor
      · intro h
        funext i
        exact (sub_eq_zero.mp (congrFun h i)).symm
      · intro h
        funext i
        exact sub_eq_zero.mpr (congrFun h i).symm
    by_cases h : Function.Bijective f
    · let c₀ : E := Equiv.ofBijective f h
      have unique (c : E) : (fun i ↦ a i + b i - c i) = 0 ↔ c = c₀ := by
        rw [zero_iff]
        exact ⟨fun eq ↦ Equiv.ext (congrFun eq), fun eq ↦ by subst c; rfl⟩
      change _ = if Function.Bijective f then _ else _
      rw [if_pos h, Finset.sum_eq_single c₀]
      · rw [if_pos ((unique c₀).mpr rfl)]
      · intro c _ hne
        exact if_neg (fun hz ↦ hne ((unique c).mp hz))
      · simp
    · have none (c : E) : (fun i ↦ a i + b i - c i) ≠ 0 :=
        fun hc ↦ h ((zero_iff c).mp hc ▸ c.bijective)
      change _ = if Function.Bijective f then _ else _
      rw [if_neg h]
      simp only [none, if_false, Finset.sum_const_zero]
  symm
  calc
    _ = ∑ ξ : Fin n → ZMod n, ∑ a : E, ∑ b : E, ∑ c : E,
        phase ξ (fun i ↦ a i + b i - c i) := by
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      simp_rw [pow_two, ← combine, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = ∑ a : E, ∑ b : E, ∑ c : E, ∑ ξ : Fin n → ZMod n,
        phase ξ (fun i ↦ a i + b i - c i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
    _ = ∑ a : E, ∑ b : E, if Function.Bijective (fun i ↦ a i + b i) then
          (n : ℂ) ^ n else 0 := by simp_rw [orthogonal, sum_third]
    _ = (Green97.numAdditiveTriples n : ℂ) * (n : ℂ) ^ n := by
      rw [← Fintype.sum_prod_type' (fun (a b : E) ↦
        if Function.Bijective (fun i ↦ a i + b i) then (n : ℂ) ^ n else 0)]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      unfold Green97.numAdditiveTriples
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma normalized_fourier_count (n : ℕ) [NeZero n] :
    let coeff (ξ : Fin n → ZMod n) : ℂ :=
      ∑ π : Fin n ≃ ZMod n, ∏ i, ZMod.stdAddChar (ξ i * π i)
    (∑ ξ : Fin n → ZMod n, (coeff ξ ^ 2 * coeff (-ξ)).re / (n.factorial : ℝ) ^ 3) /
        (n : ℝ) =
      (Green97.numAdditiveTriples n : ℝ) / ((n.factorial : ℝ) ^ 3 / (n : ℝ) ^ (n - 1)) := by
  have h := congrArg Complex.re (finite_fourier_count n)
  rw [← Nat.cast_pow, ← Nat.cast_mul, Complex.natCast_re,
    Nat.cast_mul, Nat.cast_pow, Complex.re_sum] at h
  dsimp only
  rw [← Finset.sum_div, ← h]
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hp : (n : ℝ) ^ n = (n : ℝ) ^ (n - 1) * (n : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))]
  rw [hp, div_div_eq_mul_div]
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp [hn, hf]

theorem main : H1 → H2 → type_of% @Green97.green_97.variants.eberhard_manners_mrazovic := by
  classical
  intro major minor
  let l : Filter ℕ := atTop ⊓ principal {n : ℕ | Odd n}
  let e : ℝ := Real.exp (-(1 / 2))
  let coeff (n : ℕ) [NeZero n] (ξ : Fin n → ZMod n) : ℂ :=
    ∑ π : Fin n ≃ ZMod n, ∏ i, ZMod.stdAddChar (ξ i * π i)
  let weight (n : ℕ) [NeZero n] (ξ : Fin n → ZMod n) : ℝ :=
    (coeff n ξ ^ 2 * coeff n (-ξ)).re / (n.factorial : ℝ) ^ 3
  let part (majorArc : Bool) (M n : ℕ) : ℝ :=
    if hn : n = 0 then 0 else
      letI : NeZero n := ⟨hn⟩
      (∑ ξ : Fin n → ZMod n,
        if ∃ a : ZMod n, (Finset.univ.filter fun i ↦ ξ i ≠ a).card ≤ 2 * M then
          bif majorArc then weight n ξ else 0
        else bif majorArc then 0 else weight n ξ) / (n : ℝ)
  let partialSum (M : ℕ) : ℝ :=
    ∑ j ∈ Finset.range (M + 1), (-(1 / 2) : ℝ) ^ j / (j.factorial : ℝ)
  let normCount (n : ℕ) : ℝ :=
    (Green97.numAdditiveTriples n : ℝ) / ((n.factorial : ℝ) ^ 3 / (n : ℝ) ^ (n - 1))
  have major' (M : ℕ) : Tendsto (part true M) l (𝓝 (partialSum M)) := major M
  have minor' (ε : ℝ) (hε : 0 < ε) : ∃ M₀ : ℕ, ∀ M ≥ M₀,
      ∀ᶠ n in l, |part false M n| < ε := minor ε hε
  have partial_limit : Tendsto partialSum atTop (𝓝 e) := by
    have series := (NormedSpace.expSeries_div_hasSum_exp (-(1 / 2) : ℝ)).tendsto_sum_nat
    rw [← Real.exp_eq_exp_ℝ] at series
    exact series.comp (tendsto_add_atTop_nat 1)
  have norm_limit : Tendsto normCount l (𝓝 e) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hδ : 0 < ε / 3 := by linarith
    obtain ⟨M₀, hM₀⟩ := minor' (ε / 3) hδ
    obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp partial_limit (ε / 3) hδ
    let M := max M₀ M₁
    have hseries := hM₁ M (le_max_right _ _)
    have hev := (eventually_ge_atTop (1 : ℕ)).filter_mono
      (inf_le_left : l ≤ atTop)
    filter_upwards [Metric.tendsto_nhds.mp (major' M) (ε / 3) hδ,
      hM₀ M (le_max_left _ _), hev] with n hmain htail hn
    have hn₀ : n ≠ 0 := by omega
    let _ : NeZero n := ⟨hn₀⟩
    have eq : part true M n + part false M n = normCount n := by
      simp only [part, dif_neg hn₀]
      rw [← add_div, ← Finset.sum_add_distrib]
      calc
        _ = (∑ ξ : Fin n → ZMod n, weight n ξ) / (n : ℝ) := by
          congr 1
          refine Finset.sum_congr rfl fun ξ _ ↦ ?_
          by_cases hs : ∃ a : ZMod n, (Finset.univ.filter fun i ↦ ξ i ≠ a).card ≤ 2 * M
          · simp only [if_pos hs, Bool.cond_true, Bool.cond_false, add_zero]
          · simp only [if_neg hs, Bool.cond_true, Bool.cond_false, zero_add]
        _ = normCount n := normalized_fourier_count n
    rw [← eq]
    calc
      dist (part true M n + part false M n) e
          ≤ |part false M n| +
            dist (part true M n) (partialSum M) + dist (partialSum M) e := by
        have h₁ := dist_triangle
          (part true M n + part false M n)
          (part true M n) e
        have h₂ := dist_triangle (part true M n) (partialSum M) e
        have ht : dist (part true M n + part false M n)
            (part true M n) = |part false M n| := by
          rw [Real.dist_eq, add_sub_cancel_left]
        linarith
      _ < ε := by linarith
  apply isEquivalent_of_tendsto_one
  have he : e ≠ 0 := Real.exp_ne_zero _
  have scale := norm_limit.div_const e
  rw [div_self he] at scale
  convert scale using 1
  ext n
  simp only [Pi.div_apply, normCount, e]
  ring

end OMA.R_Green97_green_97_variants_eberhard_manners_mrazovic_R2

namespace _Rollup_H1

/-!
# Major-arc cutoff limit for additive triples of bijections

Proves `Green97.green_97.variants.eberhard_manners_mrazovic.R2.H1`: for every cutoff `M : ℕ`,
the normalized major-arc Fourier sum over vectors `ξ : Fin n → ZMod n` differing from some
constant in at most `2 * M` coordinates converges along odd `n → ∞` to
`∑ j ∈ Finset.range (M + 1), (-(1 / 2) : ℝ) ^ j / (j.factorial : ℝ)`.

Proof outline:
1. For odd `n > 4 * M`, the majority value `a : ZMod n` is unique and `∑ x : ZMod n, x = 0`, so
   `coeff n (fun i => a + η i) = coeff n η`; summing over `a` cancels `1 / n`.
2. Grouping by support `S` of size `k ≤ 2 * M` reduces the `k`-th contribution to
   `(1 / k!) * ((n - k)! / n!)^2 * ∑_{v : Fin k → (ZMod n) \ {0}} (injSum v ^ 2 * injSum (-v)).re`.
3. Inclusion-exclusion over edge subsets `A ⊆ pairs k` expresses `injSum(n, k, v)` as an exact
   real sum `∑ A, (-1)^|A| * (if valid A v then n^(compCount A) else 0)`, invariant under `v ↦ -v`.
4. Expanding the cube over triples `(A₁, A₂, A₃)` shows every triple has degree `≤ 0` in `n`,
   with degree `0` attained iff `k = 2 * j` and `A₁ = A₂ = A₃` is a perfect matching of `Fin (2 * j)`,
   yielding `pm(j) / (2 * j)! * (-1)^j = (-(1 / 2))^j / j!`.
-/

namespace OMA.Green97EMMH1

open Filter Finset
open scoped BigOperators Topology Classical

section Combinatorics

/-- The finite set of ordered pairs `(i, j)` in `Fin k` with `i < j`. -/
def pairs (k : ℕ) : Finset (Fin k × Fin k) :=
  Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2

/-- The simple graph on `Fin k` generated by an edge set `A`. -/
def graphOf {k : ℕ} (A : Finset (Fin k × Fin k)) : SimpleGraph (Fin k) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ A ∨ (v, u) ∈ A)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The number of connected components of `graphOf A`. -/
noncomputable def compCount {k : ℕ} (A : Finset (Fin k × Fin k)) : ℕ :=
  Fintype.card (graphOf A).ConnectedComponent

/-- The vertices of `Fin k` lying in a connected component `c` of `graphOf A`. -/
noncomputable def compFinset {k : ℕ} (A : Finset (Fin k × Fin k))
    (c : (graphOf A).ConnectedComponent) : Finset (Fin k) :=
  Finset.univ.filter fun i => (graphOf A).connectedComponentMk i = c

/-- A vector `v : Fin k → ZMod n` is `A`-valid if it sums to `0` on every connected component
of `graphOf A`. -/
def valid {k n : ℕ} (A : Finset (Fin k × Fin k)) (v : Fin k → ZMod n) : Prop :=
  ∀ c : (graphOf A).ConnectedComponent, ∑ i ∈ compFinset A c, v i = 0

/-- An edge set `A ⊆ pairs k` is a perfect matching if every vertex belongs to a unique edge of `A`. -/
def isPerfectMatching {k : ℕ} (A : Finset (Fin k × Fin k)) : Prop :=
  A ⊆ pairs k ∧ ∀ i : Fin k, ∃! p ∈ A, p.1 = i ∨ p.2 = i

/-- The finset of perfect matchings on `Fin (2 * j)`. -/
noncomputable def perfectMatchings (j : ℕ) : Finset (Finset (Fin (2 * j) × Fin (2 * j))) :=
  (pairs (2 * j)).powerset.filter isPerfectMatching

lemma compFinset_nonempty {k : ℕ} (A : Finset (Fin k × Fin k))
    (c : (graphOf A).ConnectedComponent) : (compFinset A c).Nonempty := by
  refine SimpleGraph.ConnectedComponent.ind (fun i => ?_) c
  exact ⟨i, by simp [compFinset]⟩

lemma sum_compFinset_card {k : ℕ} (A : Finset (Fin k × Fin k)) :
    ∑ c : (graphOf A).ConnectedComponent, (compFinset A c).card = k := by
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin k)))
    (t := (Finset.univ : Finset (graphOf A).ConnectedComponent))
    (f := (graphOf A).connectedComponentMk)
    (fun _ _ => Finset.mem_univ _)
  simpa [compFinset] using h.symm

lemma two_mul_compCount_le_of_no_singleton {k : ℕ} (A : Finset (Fin k × Fin k))
    (h : ∀ c : (graphOf A).ConnectedComponent, 2 ≤ (compFinset A c).card) :
    2 * compCount A ≤ k := by
  calc
    2 * compCount A = ∑ _c : (graphOf A).ConnectedComponent, 2 := by
      simp [compCount, mul_comm]
    _ ≤ ∑ c : (graphOf A).ConnectedComponent, (compFinset A c).card :=
      Finset.sum_le_sum fun c _ => h c
    _ = k := sum_compFinset_card A

lemma graphOf_mono {k : ℕ} {A B : Finset (Fin k × Fin k)} (hAB : A ⊆ B) :
    graphOf A ≤ graphOf B := by
  intro u v h
  exact ⟨h.1, h.2.imp (fun h1 => hAB h1) (fun h2 => hAB h2)⟩

lemma mem_compFinset_iff {k : ℕ} (A : Finset (Fin k × Fin k))
    (c : (graphOf A).ConnectedComponent) (i : Fin k) :
    i ∈ compFinset A c ↔ (graphOf A).connectedComponentMk i = c := by
  simp [compFinset]

lemma connectedComponentMk_eq_of_mem {k : ℕ} {A : Finset (Fin k × Fin k)}
    (hA : A ⊆ pairs k) {p : Fin k × Fin k} (hp : p ∈ A) :
    (graphOf A).connectedComponentMk p.1 = (graphOf A).connectedComponentMk p.2 := by
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp (hA hp)).2
  have hadj : (graphOf A).Adj p.1 p.2 := ⟨ne_of_lt hlt, Or.inl hp⟩
  exact SimpleGraph.ConnectedComponent.sound hadj.reachable

lemma eq_on_component_of_edges {k : ℕ} {α : Type*} {A : Finset (Fin k × Fin k)}
    {f : Fin k → α} (hf : ∀ p ∈ A, f p.1 = f p.2)
    {u v : Fin k} (h : (graphOf A).Reachable u v) : f u = f v := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | @cons a b c hab _ ih =>
    have hEq : f a = f b := by
      rcases hab.2 with h1 | h2
      · exact hf (a, b) h1
      · exact (hf (b, a) h2).symm
    exact hEq.trans ih

lemma compFinset_card_eq_two_of_eq {k : ℕ} (A : Finset (Fin k × Fin k))
    (hge : ∀ c : (graphOf A).ConnectedComponent, 2 ≤ (compFinset A c).card)
    (heq : 2 * compCount A = k) (c : (graphOf A).ConnectedComponent) :
    (compFinset A c).card = 2 := by
  by_contra hne
  have hgt : 2 < (compFinset A c).card := lt_of_le_of_ne (hge c) (Ne.symm hne)
  have hlt : ∑ _d : (graphOf A).ConnectedComponent, 2 <
      ∑ d : (graphOf A).ConnectedComponent, (compFinset A d).card :=
    Finset.sum_lt_sum (fun d _ => hge d) ⟨c, Finset.mem_univ c, hgt⟩
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, sum_compFinset_card] at hlt
  change 2 * compCount A < k at hlt
  omega

lemma isPerfectMatching_of_compCount {k : ℕ} {A : Finset (Fin k × Fin k)}
    (hA : A ⊆ pairs k)
    (hge : ∀ c : (graphOf A).ConnectedComponent, 2 ≤ (compFinset A c).card)
    (heq : 2 * compCount A = k) : isPerfectMatching A := by
  refine ⟨hA, fun i => ?_⟩
  let c := (graphOf A).connectedComponentMk i
  have hc2 : (compFinset A c).card = 2 := compFinset_card_eq_two_of_eq A hge heq c
  have hi : i ∈ compFinset A c := by simp [compFinset, c]
  have herase_pos : 0 < ((compFinset A c).erase i).card := by
    rw [Finset.card_erase_of_mem hi, hc2]; omega
  obtain ⟨j, hj_er⟩ := Finset.card_pos.mp herase_pos
  obtain ⟨hij, hj⟩ := Finset.mem_erase.mp hj_er
  have hpair : compFinset A c = {i, j} := by
    have hsub : ({i, j} : Finset (Fin k)) ⊆ compFinset A c := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hi
      · exact hj
    have hcard : ({i, j} : Finset (Fin k)).card = (compFinset A c).card := by
      rw [Finset.card_pair hij.symm, hc2]
    exact (Finset.eq_of_subset_of_card_le hsub hcard.ge).symm
  have hreach : (graphOf A).Reachable i j := by
    have hmk : (graphOf A).connectedComponentMk i = (graphOf A).connectedComponentMk j :=
      ((mem_compFinset_iff A c j).mp hj).symm
    exact SimpleGraph.ConnectedComponent.exact hmk
  obtain ⟨w⟩ := hreach
  have hadj : (graphOf A).Adj i j := by
    cases w with
    | nil => exact absurd rfl hij.symm
    | @cons _ b _ hib _ =>
      have hb : b ∈ compFinset A c := by
        rw [mem_compFinset_iff]
        exact (SimpleGraph.ConnectedComponent.sound hib.reachable).symm
      rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact absurd rfl hib.1
      · exact hib
  rcases hadj.2 with hmem | hmem
  · refine ⟨(i, j), ⟨hmem, Or.inl rfl⟩, ?_⟩
    intro p ⟨hpA, hpi⟩
    have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp (hA hpA)).2
    have hmk1 : (graphOf A).connectedComponentMk p.1 = (graphOf A).connectedComponentMk p.2 :=
      connectedComponentMk_eq_of_mem hA hpA
    have hp1c : p.1 ∈ compFinset A c := by
      rw [mem_compFinset_iff]
      rcases hpi with h1 | h2
      · rw [h1]
      · rw [hmk1, h2]
    have hp2c : p.2 ∈ compFinset A c := by
      rw [mem_compFinset_iff]
      rw [← hmk1]; exact (mem_compFinset_iff A c p.1).mp hp1c
    rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hp1c hp2c
    have hij_lt : i < j := (Finset.mem_filter.mp (hA hmem)).2
    rcases p with ⟨u, w⟩
    dsimp only at hp_lt hp1c hp2c
    rcases hp1c with rfl | rfl <;> rcases hp2c with rfl | rfl <;> first | rfl | omega
  · refine ⟨(j, i), ⟨hmem, Or.inr rfl⟩, ?_⟩
    intro p ⟨hpA, hpi⟩
    have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp (hA hpA)).2
    have hmk1 : (graphOf A).connectedComponentMk p.1 = (graphOf A).connectedComponentMk p.2 :=
      connectedComponentMk_eq_of_mem hA hpA
    have hp1c : p.1 ∈ compFinset A c := by
      rw [mem_compFinset_iff]
      rcases hpi with h1 | h2
      · rw [h1]
      · rw [hmk1, h2]
    have hp2c : p.2 ∈ compFinset A c := by
      rw [mem_compFinset_iff]
      rw [← hmk1]; exact (mem_compFinset_iff A c p.1).mp hp1c
    rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hp1c hp2c
    have hji_lt : j < i := (Finset.mem_filter.mp (hA hmem)).2
    rcases p with ⟨u, w⟩
    dsimp only at hp_lt hp1c hp2c
    rcases hp1c with rfl | rfl <;> rcases hp2c with rfl | rfl <;> first | rfl | omega

lemma adj_mem_pair_of_isPerfectMatching {k : ℕ} {A : Finset (Fin k × Fin k)}
    (hpm : isPerfectMatching A) {p : Fin k × Fin k} (hp : p ∈ A)
    {a b : Fin k} (ha : a = p.1 ∨ a = p.2) (hab : (graphOf A).Adj a b) :
    b = p.1 ∨ b = p.2 := by
  have ha' : p.1 = a ∨ p.2 = a := ha.imp Eq.symm Eq.symm
  rcases hab.2 with h1 | h2
  · have hEq : (a, b) = p := (hpm.2 a).unique ⟨h1, Or.inl rfl⟩ ⟨hp, ha'⟩
    have hb : b = p.2 := congrArg Prod.snd hEq
    exact Or.inr hb
  · have hEq : (b, a) = p := (hpm.2 a).unique ⟨h2, Or.inr rfl⟩ ⟨hp, ha'⟩
    have hb : b = p.1 := congrArg Prod.fst hEq
    exact Or.inl hb

lemma walk_mem_pair_of_isPerfectMatching {k : ℕ} {A : Finset (Fin k × Fin k)}
    (hpm : isPerfectMatching A) {p : Fin k × Fin k} (hp : p ∈ A)
    {a b : Fin k} (w : (graphOf A).Walk a b) (ha : a = p.1 ∨ a = p.2) :
    b = p.1 ∨ b = p.2 := by
  induction w with
  | nil => exact ha
  | @cons u v z huv _ ih => exact ih (adj_mem_pair_of_isPerfectMatching hpm hp ha huv)

lemma compFinset_of_isPerfectMatching {k : ℕ} {A : Finset (Fin k × Fin k)}
    (hpm : isPerfectMatching A) {p : Fin k × Fin k} (hp : p ∈ A) :
    compFinset A ((graphOf A).connectedComponentMk p.1) = {p.1, p.2} := by
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp (hpm.1 hp)).2
  have hadj : (graphOf A).Adj p.1 p.2 := ⟨ne_of_lt hlt, Or.inl hp⟩
  ext x
  rw [mem_compFinset_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact hx.symm
    exact walk_mem_pair_of_isPerfectMatching hpm hp w (Or.inl rfl)
  · rintro (rfl | rfl)
    · rfl
    · exact (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm

lemma compCount_eq_card_of_isPerfectMatching {k : ℕ} {A : Finset (Fin k × Fin k)}
    (hpm : isPerfectMatching A) : compCount A = A.card ∧ 2 * A.card = k := by
  let f : {p // p ∈ A} → (graphOf A).ConnectedComponent :=
    fun p => (graphOf A).connectedComponentMk p.1.1
  have hbij : Function.Bijective f := by
    constructor
    · intro p q hpq
      have hq1 : q.1.1 ∈ compFinset A ((graphOf A).connectedComponentMk p.1.1) := by
        rw [mem_compFinset_iff]; exact hpq.symm
      rw [compFinset_of_isPerfectMatching hpm p.2, Finset.mem_insert, Finset.mem_singleton] at hq1
      have hEq : p.1 = q.1 := (hpm.2 q.1.1).unique ⟨p.2, hq1.imp Eq.symm Eq.symm⟩ ⟨q.2, Or.inl rfl⟩
      exact Subtype.ext hEq
    · intro c
      refine SimpleGraph.ConnectedComponent.ind (fun i => ?_) c
      obtain ⟨p, ⟨hpA, hpi⟩, _⟩ := hpm.2 i
      refine ⟨⟨p, hpA⟩, ?_⟩
      rcases hpi with rfl | rfl
      · rfl
      · exact connectedComponentMk_eq_of_mem hpm.1 hpA
  have hcard : compCount A = A.card := by
    simpa [compCount, Fintype.card_coe] using (Fintype.card_of_bijective hbij).symm
  have h2 : 2 * A.card = k := by
    have hsum := sum_compFinset_card A
    have hcomp2 : ∀ c : (graphOf A).ConnectedComponent, (compFinset A c).card = 2 := by
      intro c
      obtain ⟨⟨p, hpA⟩, rfl⟩ := hbij.2 c
      rw [compFinset_of_isPerfectMatching hpm hpA, Finset.card_pair]
      exact ne_of_lt (Finset.mem_filter.mp (hpm.1 hpA)).2
    simp_rw [hcomp2] at hsum
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at hsum
    change 2 * compCount A = k at hsum
    rw [hcard] at hsum
    exact hsum
  exact ⟨hcard, h2⟩

lemma valid_iff_of_isPerfectMatching {k n : ℕ} {A : Finset (Fin k × Fin k)}
    (hpm : isPerfectMatching A) (v : Fin k → ZMod n) :
    valid A v ↔ ∀ p ∈ A, v p.1 + v p.2 = 0 := by
  constructor
  · intro hv p hp
    have hne : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.mp (hpm.1 hp)).2
    have hc := hv ((graphOf A).connectedComponentMk p.1)
    rw [compFinset_of_isPerfectMatching hpm hp, Finset.sum_pair hne] at hc
    exact hc
  · intro h c
    refine SimpleGraph.ConnectedComponent.ind (fun i => ?_) c
    obtain ⟨p, ⟨hpA, hpi⟩, _⟩ := hpm.2 i
    have hmk : (graphOf A).connectedComponentMk i = (graphOf A).connectedComponentMk p.1 := by
      rcases hpi with rfl | rfl
      · rfl
      · exact (connectedComponentMk_eq_of_mem hpm.1 hpA).symm
    have hne : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.mp (hpm.1 hpA)).2
    rw [hmk, compFinset_of_isPerfectMatching hpm hpA, Finset.sum_pair hne]
    exact h p hpA

lemma compCount_union_lt_of_ne {k : ℕ} {A₁ A₂ A₃ : Finset (Fin k × Fin k)}
    (hpm₁ : isPerfectMatching A₁) (hpm₂ : isPerfectMatching A₂) (hpm₃ : isPerfectMatching A₃)
    (hne : ¬ (A₁ = A₂ ∧ A₁ = A₃)) :
    compCount (A₁ ∪ A₂ ∪ A₃) < compCount A₁ := by
  let U := A₁ ∪ A₂ ∪ A₃
  have hA₁U : A₁ ⊆ U := Finset.subset_union_left.trans Finset.subset_union_left
  let π : (graphOf A₁).ConnectedComponent → (graphOf U).ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE (graphOf_mono hA₁U))
  have hsurj : Function.Surjective π := by
    intro c
    refine SimpleGraph.ConnectedComponent.ind (fun i => ⟨(graphOf A₁).connectedComponentMk i, rfl⟩) c
  have hle : compCount U ≤ compCount A₁ := Fintype.card_le_of_surjective π hsurj
  have hnotinj : ¬ Function.Injective π := by
    intro hinj
    have hex : ∃ B : Finset (Fin k × Fin k), isPerfectMatching B ∧ B ⊆ U ∧ B ≠ A₁ := by
      by_cases h12 : A₁ = A₂
      · refine ⟨A₃, hpm₃, Finset.subset_union_right, fun h => hne ⟨h12, h.symm⟩⟩
      · refine ⟨A₂, hpm₂, Finset.subset_union_right.trans Finset.subset_union_left, Ne.symm h12⟩
    obtain ⟨B, hpmB, hBU, hBne⟩ := hex
    have hcardEq : B.card = A₁.card := by
      have h1 := (compCount_eq_card_of_isPerfectMatching hpm₁).2
      have h2 := (compCount_eq_card_of_isPerfectMatching hpmB).2
      omega
    have hnotSub : ¬ B ⊆ A₁ := fun hsub =>
      hBne (Finset.eq_of_subset_of_card_le hsub hcardEq.ge)
    obtain ⟨p, hpB, hpNotA₁⟩ := Finset.not_subset.mp hnotSub
    have hpU : p ∈ U := hBU hpB
    have hplt : p.1 < p.2 := (Finset.mem_filter.mp (hpmB.1 hpB)).2
    have hUsub : U ⊆ pairs k := by
      intro x hx
      simp only [U, Finset.mem_union] at hx
      rcases hx with (hx | hx) | hx
      · exact hpm₁.1 hx
      · exact hpm₂.1 hx
      · exact hpm₃.1 hx
    have hπeq : π ((graphOf A₁).connectedComponentMk p.1) =
        π ((graphOf A₁).connectedComponentMk p.2) :=
      connectedComponentMk_eq_of_mem hUsub hpU
    have hmkeq : (graphOf A₁).connectedComponentMk p.1 =
        (graphOf A₁).connectedComponentMk p.2 := hinj hπeq
    obtain ⟨q, ⟨hqA₁, hqp1⟩, _⟩ := hpm₁.2 p.1
    have hqlt : q.1 < q.2 := (Finset.mem_filter.mp (hpm₁.1 hqA₁)).2
    have hmkq : (graphOf A₁).connectedComponentMk p.1 =
        (graphOf A₁).connectedComponentMk q.1 := by
      rcases hqp1 with h1 | h2
      · rw [h1]
      · rw [← h2]; exact (connectedComponentMk_eq_of_mem hpm₁.1 hqA₁).symm
    have hp2mem : p.2 ∈ compFinset A₁ ((graphOf A₁).connectedComponentMk q.1) := by
      rw [mem_compFinset_iff, ← hmkq]; exact hmkeq.symm
    rw [compFinset_of_isPerfectMatching hpm₁ hqA₁, Finset.mem_insert, Finset.mem_singleton] at hp2mem
    rcases p with ⟨p1, p2⟩
    rcases q with ⟨q1, q2⟩
    dsimp only at hplt hqlt hqp1 hp2mem
    have hpeqq : (p1, p2) = (q1, q2) := by
      rcases hqp1 with rfl | rfl <;> rcases hp2mem with rfl | rfl <;> first | rfl | omega
    exact hpNotA₁ (hpeqq ▸ hqA₁)
  refine lt_of_le_of_ne hle fun hEq => hnotinj ?_
  exact ((Fintype.bijective_iff_surjective_and_card π).mpr ⟨hsurj, hEq.symm⟩).1

/-- Counting perfect matchings on `Fin (2 * j)`. -/
lemma card_perfectMatchings_mul (j : ℕ) :
    (perfectMatchings j).card * (2 ^ j * j.factorial) = (2 * j).factorial := by
  induction j with
  | zero =>
    have hpm0 : perfectMatchings 0 = {∅} := by
      ext A
      simp only [perfectMatchings, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      constructor
      · intro h
        ext p
        exact Fin.elim0 p.1
      · rintro rfl
        exact ⟨Finset.empty_subset _, Finset.empty_subset _, fun i => Fin.elim0 i⟩
    rw [hpm0]
    norm_num
  | succ j ih =>
    have hstep : (perfectMatchings (j + 1)).card = (2 * j + 1) * (perfectMatchings j).card := by
      let k := 2 * (j + 1)
      let rest (m : Fin (2 * j + 1)) : Finset (Fin k) :=
        ((Finset.univ : Finset (Fin k)).erase 0).erase m.succ
      have hrest_card (m : Fin (2 * j + 1)) : (rest m).card = 2 * j := by
        have h0 : (0 : Fin k) ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ 0
        have hm : m.succ ∈ (Finset.univ : Finset (Fin k)).erase 0 :=
          Finset.mem_erase.mpr ⟨Fin.succ_ne_zero m, Finset.mem_univ _⟩
        rw [Finset.card_erase_of_mem hm, Finset.card_erase_of_mem h0, Finset.card_univ,
          Fintype.card_fin]
        omega
      let emb (m : Fin (2 * j + 1)) : Fin (2 * j) ↪o Fin k :=
        (rest m).orderEmbOfFin (hrest_card m)
      let mapEdge (m : Fin (2 * j + 1)) (p : Fin (2 * j) × Fin (2 * j)) : Fin k × Fin k :=
        (emb m p.1, emb m p.2)
      have hmapEdge_inj (m : Fin (2 * j + 1)) : Function.Injective (mapEdge m) := by
        intro p q hpq
        exact Prod.ext ((emb m).injective (congrArg Prod.fst hpq))
          ((emb m).injective (congrArg Prod.snd hpq))
      let lift (m : Fin (2 * j + 1)) (A : Finset (Fin (2 * j) × Fin (2 * j))) :
          Finset (Fin k × Fin k) :=
        insert (0, m.succ) (A.image (mapEdge m))
      have hemb_mem (m : Fin (2 * j + 1)) (x : Fin (2 * j)) :
          emb m x ≠ 0 ∧ emb m x ≠ m.succ := by
        have hmem : emb m x ∈ rest m := Finset.orderEmbOfFin_mem (rest m) (hrest_card m) x
        rw [Finset.mem_erase, Finset.mem_erase] at hmem
        exact ⟨hmem.2.1, hmem.1⟩
      have hzero_not_mem (m : Fin (2 * j + 1)) (A : Finset (Fin (2 * j) × Fin (2 * j))) :
          (0, m.succ) ∉ A.image (mapEdge m) := by
        intro h
        obtain ⟨p, _, hp⟩ := Finset.mem_image.mp h
        exact (hemb_mem m p.1).1 (congrArg Prod.fst hp)
      have hlift_inj (m : Fin (2 * j + 1)) : Function.Injective (lift m) := by
        intro A B hAB
        have hEqImg : A.image (mapEdge m) = B.image (mapEdge m) := by
          have h1 := congrArg (fun S => S.erase (0, m.succ)) hAB
          simpa only [lift, Finset.erase_insert (hzero_not_mem m A),
            Finset.erase_insert (hzero_not_mem m B)] using h1
        ext p
        constructor <;> intro hp
        · have : mapEdge m p ∈ B.image (mapEdge m) := hEqImg ▸ Finset.mem_image_of_mem _ hp
          obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp this
          exact hmapEdge_inj m hqp ▸ hq
        · have : mapEdge m p ∈ A.image (mapEdge m) := hEqImg.symm ▸ Finset.mem_image_of_mem _ hp
          obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp this
          exact hmapEdge_inj m hqp ▸ hq
      have hlift_mem (m : Fin (2 * j + 1)) {A : Finset (Fin (2 * j) × Fin (2 * j))}
          (hA : A ∈ perfectMatchings j) : lift m A ∈ perfectMatchings (j + 1) := by
        have hpmA : isPerfectMatching A := (Finset.mem_filter.mp hA).2
        have hsub : lift m A ⊆ pairs k := by
          intro p hp
          rw [Finset.mem_insert] at hp
          rcases hp with rfl | hp
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_pos m⟩
          · obtain ⟨q, hqA, rfl⟩ := Finset.mem_image.mp hp
            have hqlt : q.1 < q.2 := (Finset.mem_filter.mp (hpmA.1 hqA)).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (emb m).strictMono hqlt⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hsub, fun i => ?_⟩
        by_cases hi0 : i = 0
        · subst hi0
          refine ⟨(0, m.succ), ⟨Finset.mem_insert_self _ _, Or.inl rfl⟩, ?_⟩
          intro p ⟨hp, hp0⟩
          rw [Finset.mem_insert] at hp
          rcases hp with rfl | hp
          · rfl
          · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
            rcases hp0 with h1 | h2
            · exact absurd h1 (hemb_mem m q.1).1
            · exact absurd h2 (hemb_mem m q.2).1
        · by_cases him : i = m.succ
          · subst him
            refine ⟨(0, m.succ), ⟨Finset.mem_insert_self _ _, Or.inr rfl⟩, ?_⟩
            intro p ⟨hp, hpm'⟩
            rw [Finset.mem_insert] at hp
            rcases hp with rfl | hp
            · rfl
            · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
              rcases hpm' with h1 | h2
              · exact absurd h1 (hemb_mem m q.1).2
              · exact absurd h2 (hemb_mem m q.2).2
          · have hirest : i ∈ rest m :=
              Finset.mem_erase.mpr ⟨him, Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩⟩
            have hrange : i ∈ Set.range (emb m) := by
              rw [Finset.range_orderEmbOfFin]
              exact hirest
            obtain ⟨x, rfl⟩ := hrange
            obtain ⟨q, ⟨hqA, hqx⟩, hquniq⟩ := hpmA.2 x
            refine ⟨mapEdge m q, ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hqA),
              hqx.imp (congrArg (emb m)) (congrArg (emb m))⟩, ?_⟩
            intro p ⟨hp, hpx⟩
            rw [Finset.mem_insert] at hp
            rcases hp with rfl | hp
            · rcases hpx with h1 | h2
              · exact absurd h1.symm (hemb_mem m x).1
              · exact absurd h2.symm (hemb_mem m x).2
            · obtain ⟨r, hrA, rfl⟩ := Finset.mem_image.mp hp
              have hrx : r.1 = x ∨ r.2 = x :=
                hpx.imp (fun h1 => (emb m).injective h1) (fun h2 => (emb m).injective h2)
              rw [hquniq r ⟨hrA, hrx⟩]
      have hunion : perfectMatchings (j + 1) =
          Finset.univ.biUnion fun m : Fin (2 * j + 1) => (perfectMatchings j).image (lift m) := by
        ext B
        rw [Finset.mem_biUnion]
        constructor
        · intro hB
          have hpmB : isPerfectMatching B := (Finset.mem_filter.mp hB).2
          obtain ⟨p₀, ⟨hp₀B, hp₀0⟩, hp₀uniq⟩ := hpmB.2 0
          have hp₀lt : p₀.1 < p₀.2 := (Finset.mem_filter.mp (hpmB.1 hp₀B)).2
          have hp₀1 : p₀.1 = 0 := by
            rcases hp₀0 with h1 | h2
            · exact h1
            · rw [h2] at hp₀lt; exact absurd hp₀lt (Fin.not_lt_zero _)
          have hp₀2_ne : p₀.2 ≠ 0 := by
            intro h; rw [hp₀1, h] at hp₀lt; exact lt_irrefl _ hp₀lt
          let m : Fin (2 * j + 1) := p₀.2.pred hp₀2_ne
          have hm_succ : m.succ = p₀.2 := Fin.succ_pred p₀.2 hp₀2_ne
          have hp₀_eq : p₀ = (0, m.succ) := Prod.ext hp₀1 hm_succ.symm
          rw [hp₀_eq] at hp₀B
          let A : Finset (Fin (2 * j) × Fin (2 * j)) :=
            (pairs (2 * j)).filter fun q => mapEdge m q ∈ B
          have hA_img : lift m A = B := by
            ext p
            rw [Finset.mem_insert, Finset.mem_image]
            constructor
            · rintro (rfl | ⟨q, hqA, rfl⟩)
              · exact hp₀B
              · exact (Finset.mem_filter.mp hqA).2
            · intro hpB
              by_cases hp0 : p = (0, m.succ)
              · exact Or.inl hp0
              · right
                have hp1_ne0 : p.1 ≠ 0 := by
                  intro h; exact hp0 (hp₀_eq ▸ hp₀uniq p ⟨hpB, Or.inl h⟩)
                have hp2_ne0 : p.2 ≠ 0 := by
                  intro h; exact hp0 (hp₀_eq ▸ hp₀uniq p ⟨hpB, Or.inr h⟩)
                have hp1_nem : p.1 ≠ m.succ := by
                  intro h
                  have heq := (hpmB.2 m.succ).unique ⟨hpB, Or.inl h⟩ ⟨hp₀B, Or.inr rfl⟩
                  exact hp0 heq
                have hp2_nem : p.2 ≠ m.succ := by
                  intro h
                  have heq := (hpmB.2 m.succ).unique ⟨hpB, Or.inr h⟩ ⟨hp₀B, Or.inr rfl⟩
                  exact hp0 heq
                have hp1_rest : p.1 ∈ rest m :=
                  Finset.mem_erase.mpr ⟨hp1_nem, Finset.mem_erase.mpr ⟨hp1_ne0, Finset.mem_univ _⟩⟩
                have hp2_rest : p.2 ∈ rest m :=
                  Finset.mem_erase.mpr ⟨hp2_nem, Finset.mem_erase.mpr ⟨hp2_ne0, Finset.mem_univ _⟩⟩
                have hr1 : p.1 ∈ Set.range (emb m) := by
                  rw [Finset.range_orderEmbOfFin]; exact hp1_rest
                have hr2 : p.2 ∈ Set.range (emb m) := by
                  rw [Finset.range_orderEmbOfFin]; exact hp2_rest
                obtain ⟨x, hx⟩ := hr1
                obtain ⟨y, hy⟩ := hr2
                have hplt : p.1 < p.2 := (Finset.mem_filter.mp (hpmB.1 hpB)).2
                have hxylt : x < y := by
                  rw [← hx, ← hy] at hplt
                  exact (emb m).strictMono.lt_iff_lt.mp hplt
                refine ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxylt⟩, ?_⟩, ?_⟩
                · simpa [mapEdge, hx, hy] using hpB
                · exact Prod.ext hx hy
          have hA_pm : A ∈ perfectMatchings j := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
              Finset.filter_subset _ _, fun x => ?_⟩
            obtain ⟨p, ⟨hpB, hpx⟩, hpuniq⟩ := hpmB.2 (emb m x)
            have hp_ne : p ≠ (0, m.succ) := by
              rintro rfl
              rcases hpx with h1 | h2
              · exact (hemb_mem m x).1 h1.symm
              · exact (hemb_mem m x).2 h2.symm
            rw [← hA_img, Finset.mem_insert] at hpB
            rcases hpB with rfl | hpImg
            · exact absurd rfl hp_ne
            · obtain ⟨q, hqA, rfl⟩ := Finset.mem_image.mp hpImg
              refine ⟨q, ⟨hqA, hpx.imp (fun h => (emb m).injective h) (fun h => (emb m).injective h)⟩, ?_⟩
              intro r ⟨hrA, hrx⟩
              have hmapEq : mapEdge m r = mapEdge m q :=
                hpuniq (mapEdge m r) ⟨(Finset.mem_filter.mp hrA).2,
                  hrx.imp (congrArg (emb m)) (congrArg (emb m))⟩
              exact hmapEdge_inj m hmapEq
          exact ⟨m, Finset.mem_univ m, Finset.mem_image.mpr ⟨A, hA_pm, hA_img⟩⟩
        · rintro ⟨m, _, hBm⟩
          obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hBm
          exact hlift_mem m hA
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (2 * j + 1)))
          (fun m => (perfectMatchings j).image (lift m)) := by
        intro m₁ _ m₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro B hB₁ hB₂
        obtain ⟨A₁, _, rfl⟩ := Finset.mem_image.mp hB₁
        obtain ⟨A₂, _, hEq⟩ := Finset.mem_image.mp hB₂
        have hmem : (0, m₁.succ) ∈ lift m₂ A₂ := hEq ▸ Finset.mem_insert_self _ _
        rw [Finset.mem_insert] at hmem
        rcases hmem with hpair | hImg
        · exact hne (Fin.succ_injective _ (congrArg Prod.snd hpair))
        · obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hImg
          exact (hemb_mem m₂ q.1).1 (congrArg Prod.fst hq)
      rw [hunion, Finset.card_biUnion hdisj]
      simp_rw [Finset.card_image_of_injective _ (hlift_inj _)]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hstep]
    have hfac : (2 * (j + 1)).factorial = (2 * j + 2) * ((2 * j + 1) * (2 * j).factorial) := by
      have h1 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
      rw [h1, Nat.factorial_succ, Nat.factorial_succ]
    rw [hfac, ← ih, pow_succ, Nat.factorial_succ]
    ring

end Combinatorics

section FourierReduction

/-- The main Fourier coefficient from `R2`. -/
noncomputable def coeff (n : ℕ) [NeZero n] (ξ : Fin n → ZMod n) : ℂ :=
  ∑ π : Fin n ≃ ZMod n, ∏ i, ZMod.stdAddChar (ξ i * π i)

/-- The injective Fourier sum on `k` coordinates. -/
noncomputable def injSum (n k : ℕ) [NeZero n] (v : Fin k → ZMod n) : ℂ :=
  ∑ φ : Fin k ↪ ZMod n, ∏ j : Fin k, ZMod.stdAddChar (v j * φ j)

/-- The real inclusion-exclusion formula for `injSum`. -/
noncomputable def injSumReal (n k : ℕ) (v : Fin k → ZMod n) : ℝ :=
  ∑ A ∈ (pairs k).powerset,
    (-1 : ℝ) ^ A.card * if valid A v then (n : ℝ) ^ compCount A else 0

lemma stdAddChar_sum {n : ℕ} [NeZero n] {ι : Type*} (s : Finset ι) (f : ι → ZMod n) :
    ZMod.stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.stdAddChar (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

lemma sum_zmod_eq_zero_of_odd {n : ℕ} [NeZero n] (hn : Odd n) :
    (∑ x : ZMod n, x) = 0 := by
  obtain ⟨m, rfl⟩ := hn
  have hneg : (∑ x : ZMod (2 * m + 1), x) = ∑ x : ZMod (2 * m + 1), (-x) :=
    (Fintype.sum_equiv (Equiv.neg (ZMod (2 * m + 1))) (fun x => -x) (fun x => x)
      (fun _ => rfl)).symm
  have h2 : (2 : ZMod (2 * m + 1)) * (∑ x : ZMod (2 * m + 1), x) = 0 := by
    calc
      (2 : ZMod (2 * m + 1)) * (∑ x : ZMod (2 * m + 1), x)
          = (∑ x : ZMod (2 * m + 1), x) + (∑ x : ZMod (2 * m + 1), x) := two_mul _
      _ = (∑ x : ZMod (2 * m + 1), x) + (∑ x : ZMod (2 * m + 1), (-x)) := by rw [← hneg]
      _ = ∑ x : ZMod (2 * m + 1), (x + (-x)) := (Finset.sum_add_distrib).symm
      _ = 0 := by simp
  have hinv : ((m + 1 : ℕ) : ZMod (2 * m + 1)) * (2 : ZMod (2 * m + 1)) = 1 := by
    calc
      ((m + 1 : ℕ) : ZMod (2 * m + 1)) * (2 : ZMod (2 * m + 1))
          = (((m + 1) * 2 : ℕ) : ZMod (2 * m + 1)) := by push_cast; rfl
      _ = (((2 * m + 1) + 1 : ℕ) : ZMod (2 * m + 1)) := by
            rw [show (m + 1) * 2 = (2 * m + 1) + 1 by omega]
      _ = ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) + 1 := by push_cast; rfl
      _ = 1 := by rw [ZMod.natCast_self, zero_add]
  calc
    ∑ x : ZMod (2 * m + 1), x = 1 * ∑ x : ZMod (2 * m + 1), x := (one_mul _).symm
    _ = (((m + 1 : ℕ) : ZMod (2 * m + 1)) * 2) * ∑ x : ZMod (2 * m + 1), x := by rw [hinv]
    _ = ((m + 1 : ℕ) : ZMod (2 * m + 1)) * (2 * ∑ x : ZMod (2 * m + 1), x) := by ring
    _ = 0 := by rw [h2, mul_zero]

lemma coeff_add_const {n : ℕ} [NeZero n] (hn : Odd n) (a : ZMod n) (η : Fin n → ZMod n) :
    coeff n (fun i => a + η i) = coeff n η := by
  unfold coeff
  refine Finset.sum_congr rfl fun π _ => ?_
  have hmul : ∀ i : Fin n, ZMod.stdAddChar ((a + η i) * π i) =
      ZMod.stdAddChar (a * π i) * ZMod.stdAddChar (η i * π i) := by
    intro i
    rw [add_mul, AddChar.map_add_eq_mul]
  simp_rw [hmul, Finset.prod_mul_distrib]
  have hconst : ∏ i : Fin n, ZMod.stdAddChar (a * π i) = 1 := by
    rw [← stdAddChar_sum, ← Finset.mul_sum]
    have hsumπ : (∑ i : Fin n, π i) = ∑ x : ZMod n, x :=
      Fintype.sum_equiv π _ _ (fun _ => rfl)
    rw [hsumπ, sum_zmod_eq_zero_of_odd hn, mul_zero, AddChar.map_zero_eq_one]
  rw [hconst, one_mul]

lemma majority_unique {n M : ℕ} (hMn : 4 * M < n) {ξ : Fin n → ZMod n} {a b : ZMod n}
    (ha : (Finset.univ.filter fun i => ξ i ≠ a).card ≤ 2 * M)
    (hb : (Finset.univ.filter fun i => ξ i ≠ b).card ≤ 2 * M) : a = b := by
  by_contra hab
  have hcov : (Finset.univ : Finset (Fin n)) ⊆
      (Finset.univ.filter fun i => ξ i ≠ a) ∪ (Finset.univ.filter fun i => ξ i ≠ b) := by
    intro i _
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases h : ξ i = a
    · right; exact ⟨Finset.mem_univ i, fun h2 => hab (h.symm.trans h2)⟩
    · left; exact ⟨Finset.mem_univ i, h⟩
  have hcard : n ≤ (Finset.univ.filter fun i => ξ i ≠ a).card +
      (Finset.univ.filter fun i => ξ i ≠ b).card := by
    calc
      n = (Finset.univ : Finset (Fin n)).card := by simp
      _ ≤ ((Finset.univ.filter fun i => ξ i ≠ a) ∪ (Finset.univ.filter fun i => ξ i ≠ b)).card :=
        Finset.card_le_card hcov
      _ ≤ _ := Finset.card_union_le _ _
  omega

lemma major_arc_sum_reduce {n M : ℕ} [NeZero n] (hn : Odd n) (hMn : 4 * M < n) :
    (∑ ξ : Fin n → ZMod n,
      if ∃ a : ZMod n, (Finset.univ.filter fun i => ξ i ≠ a).card ≤ 2 * M then
        (coeff n ξ ^ 2 * coeff n (-ξ)).re / (n.factorial : ℝ) ^ 3
      else 0) / (n : ℝ) =
    ∑ η : Fin n → ZMod n,
      if (Finset.univ.filter fun i => η i ≠ 0).card ≤ 2 * M then
        (coeff n η ^ 2 * coeff n (-η)).re / (n.factorial : ℝ) ^ 3
      else 0 := by
  let W : (Fin n → ZMod n) → ℝ :=
    fun ξ => (coeff n ξ ^ 2 * coeff n (-ξ)).re / (n.factorial : ℝ) ^ 3
  have hWshift : ∀ (a : ZMod n) (η : Fin n → ZMod n), W (fun i => a + η i) = W η := by
    intro a η
    dsimp [W]
    have h1 := coeff_add_const hn a η
    have h2 : -(fun i => a + η i) = fun i => (-a) + (-η) i := by
      funext i; simp [Pi.neg_apply]; ring
    rw [h1, h2, coeff_add_const hn (-a) (-η)]
  have hinner : ∀ ξ : Fin n → ZMod n,
      (if ∃ a : ZMod n, (Finset.univ.filter fun i => ξ i ≠ a).card ≤ 2 * M then W ξ else 0) =
      ∑ a : ZMod n, if (Finset.univ.filter fun i => ξ i ≠ a).card ≤ 2 * M then W ξ else 0 := by
    intro ξ
    by_cases hex : ∃ a : ZMod n, (Finset.univ.filter fun i => ξ i ≠ a).card ≤ 2 * M
    · obtain ⟨a₀, ha₀⟩ := hex
      rw [if_pos ⟨a₀, ha₀⟩, Finset.sum_eq_single a₀]
      · rw [if_pos ha₀]
      · intro b _ hba
        rw [if_neg]
        intro hb
        exact hba (majority_unique hMn hb ha₀)
      · intro h; exact absurd (Finset.mem_univ a₀) h
    · rw [if_neg hex]
      symm
      refine Finset.sum_eq_zero fun a _ => if_neg fun ha => hex ⟨a, ha⟩
  change (∑ ξ : Fin n → ZMod n,
    if ∃ a : ZMod n, (Finset.univ.filter fun i => ξ i ≠ a).card ≤ 2 * M then W ξ else 0) / (n : ℝ) =
    ∑ η : Fin n → ZMod n,
      if (Finset.univ.filter fun i => η i ≠ 0).card ≤ 2 * M then W η else 0
  simp_rw [hinner]
  rw [Finset.sum_comm]
  have hconst_a : ∀ a : ZMod n,
      (∑ ξ : Fin n → ZMod n,
        if (Finset.univ.filter fun i => ξ i ≠ a).card ≤ 2 * M then W ξ else 0) =
      ∑ η : Fin n → ZMod n,
        if (Finset.univ.filter fun i => η i ≠ 0).card ≤ 2 * M then W η else 0 := by
    intro a
    refine (Fintype.sum_equiv (Equiv.addLeft (fun _ : Fin n => a)) _ _ fun η => ?_).symm
    have hfilt : (Finset.univ.filter fun i => a + η i ≠ a) =
        Finset.univ.filter fun i => η i ≠ 0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, add_eq_left]
    have hEqFun : (Equiv.addLeft (fun _ : Fin n => a)) η = fun i => a + η i := rfl
    rw [hEqFun, hWshift a η, hfilt]
  simp_rw [hconst_a, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp [hn0]

/-- Extension count of an embedding `φ : Fin k ↪ ZMod n` to bijections `Fin n ≃ ZMod n`
matching on a fixed embedding `e : Fin k ↪ Fin n`. -/
lemma card_bijections_extending {n k : ℕ} [NeZero n] (e : Fin k ↪ Fin n) (φ : Fin k ↪ ZMod n) :
    (Finset.univ.filter fun π : Fin n ≃ ZMod n => e.trans π.toEmbedding = φ).card =
      (n - k).factorial := by
  let S : Finset (Fin n) := Finset.univ.map e
  let T : Finset (ZMod n) := Finset.univ.map φ
  have hS : S.card = k := by simp [S]
  have hT : T.card = k := by simp [T]
  let α := {i : Fin n // i ∉ S}
  let β := {x : ZMod n // x ∉ T}
  have hα : Fintype.card α = n - k := by
    have h1 : Fintype.card α = (Finset.univ \ S).card := by
      rw [Fintype.card_subtype]
      congr 1; ext i; simp
    rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS]
  have hβ : Fintype.card β = n - k := by
    have h1 : Fintype.card β = (Finset.univ \ T).card := by
      rw [Fintype.card_subtype]
      congr 1; ext x; simp
    rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card, hT]
  let F := {π : Fin n ≃ ZMod n // e.trans π.toEmbedding = φ}
  have hcardF : (Finset.univ.filter fun π : Fin n ≃ ZMod n => e.trans π.toEmbedding = φ).card =
      Fintype.card F := by
    rw [Fintype.card_subtype]
  rw [hcardF]
  let toFun : F → (α ≃ β) := fun ⟨π, hπ⟩ =>
    { toFun := fun ⟨i, hi⟩ => ⟨π i, by
        intro hmem
        obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hmem
        have hπe : π (e j) = φ j := DFunLike.congr_fun hπ j
        have hie : i = e j := π.injective (hj.symm.trans hπe.symm)
        exact hi (hie ▸ Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩)⟩
      invFun := fun ⟨x, hx⟩ => ⟨π.symm x, by
        intro hmem
        obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hmem
        have hπe : π (e j) = φ j := DFunLike.congr_fun hπ j
        have hxeq : x = φ j := by
          calc x = π (π.symm x) := (π.apply_symm_apply x).symm
            _ = π (e j) := congrArg π hj.symm
            _ = φ j := hπe
        exact hx (hxeq ▸ Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩)⟩
      left_inv := fun ⟨i, _⟩ => Subtype.ext (π.symm_apply_apply i)
      right_inv := fun ⟨x, _⟩ => Subtype.ext (π.apply_symm_apply x) }
  let invFun : (α ≃ β) → F := fun σ =>
    let f : Fin n → ZMod n := fun i =>
      if hi : i ∈ S then φ (Classical.choose (Finset.mem_map.mp hi))
      else (σ ⟨i, hi⟩).1
    let g : ZMod n → Fin n := fun x =>
      if hx : x ∈ T then e (Classical.choose (Finset.mem_map.mp hx))
      else (σ.symm ⟨x, hx⟩).1
    have hfe : ∀ j : Fin k, f (e j) = φ j := by
      intro j
      have hjS : e j ∈ S := Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
      simp only [f, dif_pos hjS]
      have hch := (Classical.choose_spec (Finset.mem_map.mp hjS)).2
      exact congrArg φ (e.injective hch)
    have hgφ : ∀ j : Fin k, g (φ j) = e j := by
      intro j
      have hjT : φ j ∈ T := Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
      simp only [g, dif_pos hjT]
      have hch := (Classical.choose_spec (Finset.mem_map.mp hjT)).2
      exact congrArg e (φ.injective hch)
    have hgf : ∀ i : Fin n, g (f i) = i := by
      intro i
      by_cases hi : i ∈ S
      · obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
        rw [hfe j, hgφ j]
      · simp only [f, dif_neg hi, g, dif_neg (σ ⟨i, hi⟩).2]
        exact congrArg Subtype.val (σ.symm_apply_apply ⟨i, hi⟩)
    have hfg : ∀ x : ZMod n, f (g x) = x := by
      intro x
      by_cases hx : x ∈ T
      · obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
        rw [hgφ j, hfe j]
      · simp only [g, dif_neg hx, f, dif_neg (σ.symm ⟨x, hx⟩).2]
        exact congrArg Subtype.val (σ.apply_symm_apply ⟨x, hx⟩)
    ⟨⟨f, g, hgf, hfg⟩, by ext j; exact hfe j⟩
  have hEquiv : F ≃ (α ≃ β) :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun ⟨π, hπ⟩ => by
        apply Subtype.ext
        ext i
        change (if hi : i ∈ S then φ (Classical.choose (Finset.mem_map.mp hi))
          else (toFun ⟨π, hπ⟩ ⟨i, hi⟩).1) = π i
        by_cases hi : i ∈ S
        · rw [dif_pos hi]
          have hch := (Classical.choose_spec (Finset.mem_map.mp hi)).2
          exact (DFunLike.congr_fun hπ _).symm.trans (congrArg π hch)
        · rw [dif_neg hi]
          rfl
      right_inv := fun σ => by
        ext ⟨i, hi⟩
        change (if hi' : i ∈ S then φ (Classical.choose (Finset.mem_map.mp hi'))
          else (σ ⟨i, hi'⟩).1) = (σ ⟨i, hi⟩).1
        rw [dif_neg hi] }
  rw [Fintype.card_congr hEquiv]
  obtain ⟨eαβ⟩ := Fintype.truncEquivOfCardEq (hα.trans hβ.symm)
  rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl α) eαβ.symm), Fintype.card_perm, hα]

lemma coeff_eq_factorial_mul_injSum {n k : ℕ} [NeZero n] (e : Fin k ↪ Fin n)
    (η : Fin n → ZMod n) (hsupp : ∀ i : Fin n, η i ≠ 0 → i ∈ Finset.univ.map e) :
    coeff n η = ((n - k).factorial : ℂ) * injSum n k (fun j => η (e j)) := by
  unfold coeff injSum
  have hprod : ∀ π : Fin n ≃ ZMod n,
      (∏ i : Fin n, ZMod.stdAddChar (η i * π i)) =
      ∏ j : Fin k, ZMod.stdAddChar (η (e j) * π (e j)) := by
    intro π
    calc
      ∏ i : Fin n, ZMod.stdAddChar (η i * π i)
          = ∏ i ∈ Finset.univ.map e, ZMod.stdAddChar (η i * π i) := by
            symm
            refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
            have h0 : η i = 0 := by
              by_contra hne
              exact hi (hsupp i hne)
            simp [h0]
      _ = ∏ j : Fin k, ZMod.stdAddChar (η (e j) * π (e j)) := by
            rw [Finset.prod_map]
  simp_rw [hprod]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun π : Fin n ≃ ZMod n => e.trans π.toEmbedding)
    (t := (Finset.univ : Finset (Fin k ↪ ZMod n)))
    (fun _ _ => Finset.mem_univ _)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  have hconst : ∀ π ∈ Finset.univ.filter (fun π : Fin n ≃ ZMod n => e.trans π.toEmbedding = φ),
      (∏ j : Fin k, ZMod.stdAddChar (η (e j) * π (e j))) =
      ∏ j : Fin k, ZMod.stdAddChar (η (e j) * φ j) := by
    intro π hπ
    have hEq := (Finset.mem_filter.mp hπ).2
    refine Finset.prod_congr rfl fun j _ => ?_
    have hj : π (e j) = φ j := DFunLike.congr_fun hEq j
    rw [hj]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_bijections_extending e φ]

lemma injSum_eq_injSumReal {n k : ℕ} [NeZero n] (v : Fin k → ZMod n) :
    injSum n k v = (injSumReal n k v : ℂ) := by
  unfold injSum injSumReal
  let phase (ψ : Fin k → ZMod n) : ℂ := ∏ j : Fin k, ZMod.stdAddChar (v j * ψ j)
  have hinj_sum : (∑ φ : Fin k ↪ ZMod n, phase φ) =
      ∑ ψ : Fin k → ZMod n, (if Function.Injective ψ then (1 : ℂ) else 0) * phase ψ := by
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun (ψ : Fin k → ZMod n) hψ =>
      (⟨ψ, (Finset.mem_filter.mp hψ).2⟩ : Fin k ↪ ZMod n)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro ψ₁ _ ψ₂ _ h; exact congrArg DFunLike.coe h
    · intro φ _; exact ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, φ.injective⟩, rfl⟩
    · intro ψ _; rfl
  change (∑ φ : Fin k ↪ ZMod n, phase φ) = _
  rw [hinj_sum]
  have hind : ∀ ψ : Fin k → ZMod n,
      (if Function.Injective ψ then (1 : ℂ) else 0) =
      ∑ A ∈ (pairs k).powerset,
        (-1 : ℂ) ^ A.card * if ∀ p ∈ A, ψ p.1 = ψ p.2 then (1 : ℂ) else 0 := by
    intro ψ
    have hiff : Function.Injective ψ ↔ ∀ p ∈ pairs k, ψ p.1 ≠ ψ p.2 := by
      constructor
      · intro hinj p hp hEq
        exact ne_of_lt (Finset.mem_filter.mp hp).2 (hinj hEq)
      · intro h i j hEq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact h (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩) hEq
        · exact h (j, i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩) hEq.symm
    have hprod_eq : (if Function.Injective ψ then (1 : ℂ) else 0) =
        ∏ p ∈ pairs k, (1 + if ψ p.1 = ψ p.2 then (-1 : ℂ) else 0) := by
      by_cases hinj : Function.Injective ψ
      · rw [if_pos hinj]
        symm
        refine Finset.prod_eq_one fun p hp => ?_
        rw [if_neg (hiff.mp hinj p hp), add_zero]
      · rw [if_neg hinj]
        have hex : ∃ p ∈ pairs k, ψ p.1 = ψ p.2 := by
          by_contra hall
          push Not at hall
          exact hinj (hiff.mpr hall)
        obtain ⟨p, hp, hpeq⟩ := hex
        symm
        exact Finset.prod_eq_zero hp (by rw [if_pos hpeq]; ring)
    rw [hprod_eq, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases hA : ∀ p ∈ A, ψ p.1 = ψ p.2
    · rw [if_pos hA, mul_one]
      have hterm : ∀ p ∈ A, (if ψ p.1 = ψ p.2 then (-1 : ℂ) else 0) = -1 :=
        fun p hp => if_pos (hA p hp)
      rw [Finset.prod_congr rfl hterm, Finset.prod_const]
    · rw [if_neg hA, mul_zero]
      push Not at hA
      obtain ⟨p, hp, hpne⟩ := hA
      exact Finset.prod_eq_zero hp (if_neg hpne)
  simp_rw [hind, Finset.sum_mul]
  rw [Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl fun A hA => ?_
  have hAsub : A ⊆ pairs k := Finset.mem_powerset.mp hA
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hsum_comp :
      (∑ ψ ∈ Finset.univ.filter (fun ψ : Fin k → ZMod n => ∀ p ∈ A, ψ p.1 = ψ p.2),
        phase ψ) =
      ∑ f : (graphOf A).ConnectedComponent → ZMod n,
        ∏ c : (graphOf A).ConnectedComponent,
          ZMod.stdAddChar ((∑ i ∈ compFinset A c, v i) * f c) := by
    refine Finset.sum_bij
      (fun ψ hψ c => ψ (compFinset_nonempty A c).choose)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro ψ₁ hψ₁ ψ₂ hψ₂ hEq
      have hp₁ := (Finset.mem_filter.mp hψ₁).2
      have hp₂ := (Finset.mem_filter.mp hψ₂).2
      funext i
      let c := (graphOf A).connectedComponentMk i
      let r := (compFinset_nonempty A c).choose
      have hr : (graphOf A).connectedComponentMk r = c :=
        (mem_compFinset_iff A c r).mp (compFinset_nonempty A c).choose_spec
      have hreach : (graphOf A).Reachable i r := SimpleGraph.ConnectedComponent.exact hr.symm
      calc
        ψ₁ i = ψ₁ r := eq_on_component_of_edges hp₁ hreach
        _ = ψ₂ r := congrFun hEq c
        _ = ψ₂ i := (eq_on_component_of_edges hp₂ hreach).symm
    · intro f _
      refine ⟨fun i => f ((graphOf A).connectedComponentMk i),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p hp => ?_⟩, ?_⟩
      · dsimp only
        rw [connectedComponentMk_eq_of_mem hAsub hp]
      · funext c
        dsimp only
        have hr : (graphOf A).connectedComponentMk (compFinset_nonempty A c).choose = c :=
          (mem_compFinset_iff A c _).mp (compFinset_nonempty A c).choose_spec
        rw [hr]
    · intro ψ hψ
      have hp := (Finset.mem_filter.mp hψ).2
      dsimp only [phase]
      rw [← Finset.prod_fiberwise_of_maps_to
        (g := (graphOf A).connectedComponentMk)
        (t := (Finset.univ : Finset (graphOf A).ConnectedComponent))
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun c _ => ?_
      change (∏ i ∈ compFinset A c, ZMod.stdAddChar (v i * ψ i)) = _
      have hψc : ∀ i ∈ compFinset A c, ψ i = ψ (compFinset_nonempty A c).choose := by
        intro i hi
        have hi_mk : (graphOf A).connectedComponentMk i = c := (mem_compFinset_iff A c i).mp hi
        have hr_mk : (graphOf A).connectedComponentMk (compFinset_nonempty A c).choose = c :=
          (mem_compFinset_iff A c _).mp (compFinset_nonempty A c).choose_spec
        exact eq_on_component_of_edges hp
          (SimpleGraph.ConnectedComponent.exact (hi_mk.trans hr_mk.symm))
      have hrew : (∏ i ∈ compFinset A c, ZMod.stdAddChar (v i * ψ i)) =
          ∏ i ∈ compFinset A c,
            ZMod.stdAddChar (v i * ψ (compFinset_nonempty A c).choose) :=
        Finset.prod_congr rfl fun i hi => by rw [hψc i hi]
      rw [hrew, ← stdAddChar_sum, ← Finset.sum_mul]
  rw [hsum_comp]
  rw [← Fintype.prod_sum
    (fun (c : (graphOf A).ConnectedComponent) (a : ZMod n) =>
      ZMod.stdAddChar ((∑ i ∈ compFinset A c, v i) * a))]
  have horth : ∀ c : (graphOf A).ConnectedComponent,
      (∑ a : ZMod n, ZMod.stdAddChar ((∑ i ∈ compFinset A c, v i) * a)) =
      if (∑ i ∈ compFinset A c, v i) = 0 then (n : ℂ) else 0 := by
    intro c
    have hsc := OMA.R_Green97_green_97_variants_eberhard_manners_mrazovic_R2.scalar_orthogonality
      (n := n) (∑ i ∈ compFinset A c, v i)
    simpa only [mul_comm] using hsc
  simp_rw [horth]
  by_cases hv : valid A v
  · rw [if_pos hv]
    have hprod_n : (∏ c : (graphOf A).ConnectedComponent,
        if (∑ i ∈ compFinset A c, v i) = 0 then (n : ℂ) else 0) =
        ∏ _c : (graphOf A).ConnectedComponent, (n : ℂ) :=
      Finset.prod_congr rfl fun c _ => if_pos (hv c)
    rw [hprod_n, Finset.prod_const, Finset.card_univ]
    push_cast
    rfl
  · rw [if_neg hv]
    unfold valid at hv
    push Not at hv
    obtain ⟨c, hc⟩ := hv
    exact Finset.prod_eq_zero (Finset.mem_univ c) (if_neg hc)

lemma valid_neg_iff {k n : ℕ} (A : Finset (Fin k × Fin k)) (v : Fin k → ZMod n) :
    valid A (-v) ↔ valid A v := by
  unfold valid
  refine forall_congr' fun c => ?_
  simp only [Pi.neg_apply, Finset.sum_neg_distrib, neg_eq_zero]

lemma injSumReal_neg {n k : ℕ} (v : Fin k → ZMod n) :
    injSumReal n k (-v) = injSumReal n k v := by
  unfold injSumReal
  refine Finset.sum_congr rfl fun A _ => ?_
  simp_rw [valid_neg_iff]

lemma group_by_support {n M : ℕ} [NeZero n] (hMn : 2 * M ≤ n) :
    (∑ η : Fin n → ZMod n,
      if (Finset.univ.filter fun i => η i ≠ 0).card ≤ 2 * M then
        (coeff n η ^ 2 * coeff n (-η)).re / (n.factorial : ℝ) ^ 3
      else 0) =
    ∑ k ∈ Finset.range (2 * M + 1),
      (1 / (k.factorial : ℝ)) * (((n - k).factorial : ℝ) / (n.factorial : ℝ)) ^ 2 *
        ∑ v : Fin k → {x : ZMod n // x ≠ 0},
          (injSumReal n k (fun j => (v j).1)) ^ 3 := by
  let W : (Fin n → ZMod n) → ℝ :=
    fun η => (coeff n η ^ 2 * coeff n (-η)).re / (n.factorial : ℝ) ^ 3
  let supp (η : Fin n → ZMod n) : Finset (Fin n) := Finset.univ.filter fun i => η i ≠ 0
  have h1 : (∑ η : Fin n → ZMod n, if (supp η).card ≤ 2 * M then W η else 0) =
      ∑ k ∈ Finset.range (2 * M + 1),
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ∑ η ∈ Finset.univ.filter (fun η : Fin n → ZMod n => supp η = S), W η := by
    rw [← Finset.sum_filter]
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun η : Fin n → ZMod n => (supp η).card)
      (t := Finset.range (2 * M + 1))
      (fun η hη => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hη).2))]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ 2 * M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hfilt_eq : (Finset.univ.filter (fun η : Fin n → ZMod n => (supp η).card ≤ 2 * M)).filter
        (fun η => (supp η).card = k) =
        Finset.univ.filter (fun η : Fin n → ZMod n => (supp η).card = k) := by
      ext η
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro h; omega
    rw [hfilt_eq]
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := supp)
      (t := (Finset.univ : Finset (Fin n)).powersetCard k)
      (fun η hη => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hη).2⟩)]
    refine Finset.sum_congr rfl fun S hS => ?_
    congr 1
    ext η
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hEq
    rw [hEq]
    exact (Finset.mem_powersetCard.mp hS).2
  change (∑ η : Fin n → ZMod n, if (supp η).card ≤ 2 * M then W η else 0) = _
  rw [h1]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ n := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hMn
  have hS_eq : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (∑ η ∈ Finset.univ.filter (fun η : Fin n → ZMod n => supp η = S), W η) =
      (((n - k).factorial : ℝ) / (n.factorial : ℝ)) ^ 3 *
        ∑ v : Fin k → {x : ZMod n // x ≠ 0}, (injSumReal n k (fun j => (v j).1)) ^ 3 := by
    intro S hS
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    let e : Fin k ↪ Fin n := (S.orderEmbOfFin hScard).toEmbedding
    have hmap : Finset.univ.map e = S := by
      ext i
      rw [Finset.mem_map]
      constructor
      · rintro ⟨j, _, rfl⟩
        exact Finset.orderEmbOfFin_mem S hScard j
      · intro hi
        have hr : i ∈ Set.range (S.orderEmbOfFin hScard) := by
          rw [Finset.range_orderEmbOfFin]; exact hi
        obtain ⟨j, hj⟩ := hr
        exact ⟨j, Finset.mem_univ j, hj⟩
    rw [Finset.mul_sum]
    refine Finset.sum_bij
      (fun η hη j => ⟨η (e j), by
        have hmem : e j ∈ supp η := by
          rw [(Finset.mem_filter.mp hη).2, ← hmap]
          exact Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
        exact (Finset.mem_filter.mp hmem).2⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro η₁ hη₁ η₂ hη₂ hEq
      have hS₁ : supp η₁ = S := (Finset.mem_filter.mp hη₁).2
      have hS₂ : supp η₂ = S := (Finset.mem_filter.mp hη₂).2
      funext i
      by_cases hi : i ∈ S
      · rw [← hmap, Finset.mem_map] at hi
        obtain ⟨j, _, rfl⟩ := hi
        exact congrArg Subtype.val (congrFun hEq j)
      · have h10 : η₁ i = 0 := by
          by_contra hne
          exact hi (hS₁ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        have h20 : η₂ i = 0 := by
          by_contra hne
          exact hi (hS₂ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        rw [h10, h20]
    · intro v _
      let η : Fin n → ZMod n := fun i =>
        if hi : i ∈ Finset.univ.map e then (v (Classical.choose (Finset.mem_map.mp hi))).1 else 0
      have hηe : ∀ j : Fin k, η (e j) = (v j).1 := by
        intro j
        have hj : e j ∈ Finset.univ.map e := Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
        simp only [η, dif_pos hj]
        have hch := (Classical.choose_spec (Finset.mem_map.mp hj)).2
        rw [e.injective hch]
      have hηsupp : supp η = S := by
        ext i
        rw [← hmap]
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hne
          by_contra hi
          simp only [η, dif_neg hi] at hne
          exact hne rfl
        · intro hi
          obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
          rw [hηe j]
          exact (v j).2
      refine ⟨η, Finset.mem_filter.mpr ⟨Finset.mem_univ η, hηsupp⟩, ?_⟩
      funext j
      exact Subtype.ext (hηe j)
    · intro η hη
      have hsuppη : supp η = S := (Finset.mem_filter.mp hη).2
      have hsupp1 : ∀ i : Fin n, η i ≠ 0 → i ∈ Finset.univ.map e := by
        intro i hi
        rw [hmap, ← hsuppη]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      have hsupp2 : ∀ i : Fin n, (-η) i ≠ 0 → i ∈ Finset.univ.map e := by
        intro i hi
        exact hsupp1 i (by simpa [Pi.neg_apply] using hi)
      have hc1 := coeff_eq_factorial_mul_injSum e η hsupp1
      have hc2 := coeff_eq_factorial_mul_injSum e (-η) hsupp2
      have hnegv : (fun j => (-η) (e j)) = -(fun j => η (e j)) := rfl
      rw [hnegv, injSum_eq_injSumReal, injSumReal_neg] at hc2
      rw [injSum_eq_injSumReal] at hc1
      dsimp only [W]
      rw [hc1, hc2]
      have hre : ((((n - k).factorial : ℂ) * (injSumReal n k (fun j => η (e j)) : ℂ)) ^ 2 *
          (((n - k).factorial : ℂ) * (injSumReal n k (fun j => η (e j)) : ℂ))).re =
          ((n - k).factorial : ℝ) ^ 3 * (injSumReal n k (fun j => η (e j))) ^ 3 := by
        have hcast : (((n - k).factorial : ℂ) * (injSumReal n k (fun j => η (e j)) : ℂ)) ^ 2 *
            (((n - k).factorial : ℂ) * (injSumReal n k (fun j => η (e j)) : ℂ)) =
            ((((n - k).factorial : ℝ) ^ 3 * (injSumReal n k (fun j => η (e j))) ^ 3 : ℝ) : ℂ) := by
          push_cast; ring
        rw [hcast, Complex.ofReal_re]
      rw [hre]
      ring
  rw [Finset.sum_congr rfl hS_eq, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  congr 1
  have hchoose : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk_le
  have hkf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hnf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hnmkf : ((n - k).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - k)
  have hch_eq : (n.choose k : ℝ) = (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
    field_simp [hkf, hnmkf]
    linarith
  rw [hch_eq]
  field_simp [hkf, hnf, hnmkf]

end FourierReduction

section TripleBounds

/-- Count of nonzero vectors `v : Fin k → (ZMod n) \ {0}` valid for all three edge sets `A₁, A₂, A₃`. -/
noncomputable def validTripleCount (n : ℕ) [NeZero n] {k : ℕ}
    (A₁ A₂ A₃ : Finset (Fin k × Fin k)) : ℕ :=
  (Finset.univ.filter fun v : Fin k → {x : ZMod n // x ≠ 0} =>
    valid A₁ (fun j => (v j).1) ∧
    valid A₂ (fun j => (v j).1) ∧
    valid A₃ (fun j => (v j).1)).card

lemma sum_injSumReal_cube (n k : ℕ) [NeZero n] :
    (∑ v : Fin k → {x : ZMod n // x ≠ 0}, (injSumReal n k (fun j => (v j).1)) ^ 3) =
    ∑ A₁ ∈ (pairs k).powerset, ∑ A₂ ∈ (pairs k).powerset, ∑ A₃ ∈ (pairs k).powerset,
      (-1 : ℝ) ^ (A₁.card + A₂.card + A₃.card) *
      (n : ℝ) ^ (compCount A₁ + compCount A₂ + compCount A₃) *
      (validTripleCount n A₁ A₂ A₃ : ℝ) := by
  let P := (pairs k).powerset
  let f (A : Finset (Fin k × Fin k)) (v : Fin k → {x : ZMod n // x ≠ 0}) : ℝ :=
    (-1 : ℝ) ^ A.card * if valid A (fun j => (v j).1) then (n : ℝ) ^ compCount A else 0
  have hcube : ∀ v : Fin k → {x : ZMod n // x ≠ 0},
      (injSumReal n k (fun j => (v j).1)) ^ 3 =
      ∑ A₁ ∈ P, ∑ A₂ ∈ P, ∑ A₃ ∈ P, f A₁ v * f A₂ v * f A₃ v := by
    intro v
    change (∑ A ∈ P, f A v) ^ 3 = _
    calc
      (∑ A ∈ P, f A v) ^ 3 = (∑ A₁ ∈ P, f A₁ v) * ((∑ A₂ ∈ P, f A₂ v) * (∑ A₃ ∈ P, f A₃ v)) := by
        ring
      _ = ∑ A₁ ∈ P, ∑ A₂ ∈ P, ∑ A₃ ∈ P, f A₁ v * (f A₂ v * f A₃ v) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
      _ = ∑ A₁ ∈ P, ∑ A₂ ∈ P, ∑ A₃ ∈ P, f A₁ v * f A₂ v * f A₃ v := by
        refine Finset.sum_congr rfl fun A₁ _ => Finset.sum_congr rfl fun A₂ _ =>
          Finset.sum_congr rfl fun A₃ _ => by ring
  simp_rw [hcube]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A₂ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A₃ _ => ?_
  have hterm : ∀ v : Fin k → {x : ZMod n // x ≠ 0},
      f A₁ v * f A₂ v * f A₃ v =
      if (valid A₁ (fun j => (v j).1) ∧ valid A₂ (fun j => (v j).1) ∧
          valid A₃ (fun j => (v j).1)) then
        (-1 : ℝ) ^ (A₁.card + A₂.card + A₃.card) *
        (n : ℝ) ^ (compCount A₁ + compCount A₂ + compCount A₃)
      else 0 := by
    intro v
    dsimp only [f]
    by_cases h1 : valid A₁ (fun j => (v j).1) <;>
    by_cases h2 : valid A₂ (fun j => (v j).1) <;>
    by_cases h3 : valid A₃ (fun j => (v j).1) <;>
    simp [h1, h2, h3, pow_add]
    ring
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rfl

lemma validTripleCount_eq_zero_of_singleton {n k : ℕ} [NeZero n] {A₁ A₂ A₃ : Finset (Fin k × Fin k)}
    (h : (∃ c, (compFinset A₁ c).card < 2) ∨
         (∃ c, (compFinset A₂ c).card < 2) ∨
         (∃ c, (compFinset A₃ c).card < 2)) :
    validTripleCount n A₁ A₂ A₃ = 0 := by
  have himp : ∀ A : Finset (Fin k × Fin k), (∃ c, (compFinset A c).card < 2) →
      ∀ v : Fin k → {x : ZMod n // x ≠ 0}, ¬ valid A (fun j => (v j).1) := by
    intro A ⟨c, hc⟩ v hv
    have hne : (compFinset A c).Nonempty := compFinset_nonempty A c
    have hcard1 : (compFinset A c).card = 1 := by
      have hpos : 0 < (compFinset A c).card := Finset.card_pos.mpr hne
      omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard1
    have hsum := hv c
    rw [hi, Finset.sum_singleton] at hsum
    exact (v i).2 hsum
  unfold validTripleCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _ ⟨h1, h2, h3⟩
  rcases h with hA₁ | hA₂ | hA₃
  · exact himp A₁ hA₁ v h1
  · exact himp A₂ hA₂ v h2
  · exact himp A₃ hA₃ v h3

/-- Generic linear-constraint upper bound: `valid A` determines one coordinate per component. -/
lemma card_valid_le {n k : ℕ} [NeZero n] (A : Finset (Fin k × Fin k)) :
    (Finset.univ.filter fun v : Fin k → {x : ZMod n // x ≠ 0} =>
      valid A (fun j => (v j).1)).card ≤ n ^ (k - compCount A) := by
  let rep : (graphOf A).ConnectedComponent → Fin k :=
    fun c => (compFinset_nonempty A c).choose
  have hrep_mem : ∀ c, rep c ∈ compFinset A c :=
    fun c => (compFinset_nonempty A c).choose_spec
  have hrep_inj : Function.Injective rep := by
    intro c₁ c₂ hEq
    have h1 := (mem_compFinset_iff A c₁ (rep c₁)).mp (hrep_mem c₁)
    have h2 := (mem_compFinset_iff A c₂ (rep c₂)).mp (hrep_mem c₂)
    rw [← h1, hEq, h2]
  let R : Finset (Fin k) := Finset.univ.image rep
  have hR_card : R.card = compCount A := by
    rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_univ]
    rfl
  let F := {v : Fin k → {x : ZMod n // x ≠ 0} // valid A (fun j => (v j).1)}
  let rest := {j : Fin k // j ∉ R}
  let restrict : F → (rest → ZMod n) := fun v j => (v.1 j.1).1
  have hrestrict_inj : Function.Injective restrict := by
    intro v₁ v₂ hEq
    apply Subtype.ext
    funext i
    apply Subtype.ext
    by_cases hi : i ∈ R
    · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hi
      have h1 := v₁.2 c
      have h2 := v₂.2 c
      rw [← Finset.add_sum_erase _ _ (hrep_mem c)] at h1 h2
      have hsum_eq : (∑ j ∈ (compFinset A c).erase (rep c), (v₁.1 j).1) =
          ∑ j ∈ (compFinset A c).erase (rep c), (v₂.1 j).1 := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjR : j ∉ R := by
          intro hjR
          obtain ⟨c', _, rfl⟩ := Finset.mem_image.mp hjR
          have hmk : (graphOf A).connectedComponentMk (rep c') = c :=
            (mem_compFinset_iff A c (rep c')).mp (Finset.mem_of_mem_erase hj)
          have hmk' : (graphOf A).connectedComponentMk (rep c') = c' :=
            (mem_compFinset_iff A c' (rep c')).mp (hrep_mem c')
          have hcEq : c' = c := hmk'.symm.trans hmk
          exact (Finset.ne_of_mem_erase hj) (congrArg rep hcEq)
        exact congrFun hEq ⟨j, hjR⟩
      linear_combination h1 - h2 - hsum_eq
    · exact congrFun hEq ⟨i, hi⟩
  have hcard_rest : Fintype.card rest = k - compCount A := by
    have h1 : Fintype.card rest = (Finset.univ \ R).card := by
      rw [Fintype.card_subtype]
      congr 1; ext j; simp
    rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hR_card]
  have hle : Fintype.card F ≤ Fintype.card (rest → ZMod n) :=
    Fintype.card_le_of_injective restrict hrestrict_inj
  rw [Fintype.card_subtype] at hle
  rw [Fintype.card_fun, ZMod.card, hcard_rest] at hle
  exact hle

lemma validTripleCount_le_each {n k : ℕ} [NeZero n] (A₁ A₂ A₃ : Finset (Fin k × Fin k)) :
    validTripleCount n A₁ A₂ A₃ ≤ n ^ (k - compCount A₁) ∧
    validTripleCount n A₁ A₂ A₃ ≤ n ^ (k - compCount A₂) ∧
    validTripleCount n A₁ A₂ A₃ ≤ n ^ (k - compCount A₃) := by
  unfold validTripleCount
  refine ⟨?_, ?_, ?_⟩
  · refine (Finset.card_le_card fun v hv => ?_).trans (card_valid_le A₁)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact hv.1
  · refine (Finset.card_le_card fun v hv => ?_).trans (card_valid_le A₂)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact hv.2.1
  · refine (Finset.card_le_card fun v hv => ?_).trans (card_valid_le A₃)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact hv.2.2

/-- Union-graph upper bound for three perfect matchings: one coordinate per component of `A₁ ∪ A₂ ∪ A₃`. -/
lemma validTripleCount_le_union_of_pm {n k : ℕ} [NeZero n]
    {A₁ A₂ A₃ : Finset (Fin k × Fin k)}
    (hpm₁ : isPerfectMatching A₁) (hpm₂ : isPerfectMatching A₂) (hpm₃ : isPerfectMatching A₃) :
    validTripleCount n A₁ A₂ A₃ ≤ n ^ compCount (A₁ ∪ A₂ ∪ A₃) := by
  let U := A₁ ∪ A₂ ∪ A₃
  let rep : (graphOf U).ConnectedComponent → Fin k :=
    fun c => (compFinset_nonempty U c).choose
  have hrep_mem : ∀ c, rep c ∈ compFinset U c :=
    fun c => (compFinset_nonempty U c).choose_spec
  let F := {v : Fin k → {x : ZMod n // x ≠ 0} //
    valid A₁ (fun j => (v j).1) ∧ valid A₂ (fun j => (v j).1) ∧ valid A₃ (fun j => (v j).1)}
  let evalRep : F → ((graphOf U).ConnectedComponent → ZMod n) :=
    fun v c => (v.1 (rep c)).1
  have hadj_neg : ∀ (v : F) {a b : Fin k}, (graphOf U).Adj a b → (v.1 b).1 = -(v.1 a).1 := by
    intro v a b hab
    have h1 := (valid_iff_of_isPerfectMatching hpm₁ _).mp v.2.1
    have h2 := (valid_iff_of_isPerfectMatching hpm₂ _).mp v.2.2.1
    have h3 := (valid_iff_of_isPerfectMatching hpm₃ _).mp v.2.2.2
    have hpair : ∀ p ∈ U, (v.1 p.1).1 + (v.1 p.2).1 = 0 := by
      intro p hp
      simp only [U, Finset.mem_union] at hp
      rcases hp with (hp | hp) | hp
      · exact h1 p hp
      · exact h2 p hp
      · exact h3 p hp
    rcases hab.2 with h | h
    · have hsum := hpair (a, b) h
      linear_combination hsum
    · have hsum := hpair (b, a) h
      linear_combination hsum
  have hwalk_eq : ∀ (v₁ v₂ : F) {a b : Fin k}, (graphOf U).Walk a b →
      (v₁.1 a).1 = (v₂.1 a).1 → (v₁.1 b).1 = (v₂.1 b).1 := by
    intro v₁ v₂ a b w hstart
    induction w with
    | nil => exact hstart
    | @cons x y z hxy _ ih =>
      exact ih (by rw [hadj_neg v₁ hxy, hadj_neg v₂ hxy, hstart])
  have hinj : Function.Injective evalRep := by
    intro v₁ v₂ hEq
    apply Subtype.ext
    funext i
    apply Subtype.ext
    let c := (graphOf U).connectedComponentMk i
    have hreach : (graphOf U).Reachable (rep c) i := by
      have hmk : (graphOf U).connectedComponentMk (rep c) = (graphOf U).connectedComponentMk i :=
        (mem_compFinset_iff U c (rep c)).mp (hrep_mem c)
      exact SimpleGraph.ConnectedComponent.exact hmk
    obtain ⟨w⟩ := hreach
    exact hwalk_eq v₁ v₂ w (congrFun hEq c)
  have hle : Fintype.card F ≤ Fintype.card ((graphOf U).ConnectedComponent → ZMod n) :=
    Fintype.card_le_of_injective evalRep hinj
  rw [Fintype.card_subtype] at hle
  rw [Fintype.card_fun, ZMod.card] at hle
  exact hle

/-- Exact count when `A₁ = A₂ = A₃ = A` is a perfect matching on `Fin k`. -/
lemma validTripleCount_self_of_pm {n k : ℕ} [NeZero n]
    {A : Finset (Fin k × Fin k)} (hpm : isPerfectMatching A) :
    validTripleCount n A A A = (n - 1) ^ A.card := by
  let F := {v : Fin k → {x : ZMod n // x ≠ 0} // valid A (fun i => (v i).1)}
  have hcard_eq : validTripleCount n A A A = Fintype.card F := by
    unfold validTripleCount
    rw [Fintype.card_subtype]
    congr 1
    ext v
    simp
  rw [hcard_eq]
  let toFun : F → ({p // p ∈ A} → {x : ZMod n // x ≠ 0}) := fun v p => v.1 p.1.1
  let edgeOf (i : Fin k) : {p // p ∈ A} :=
    ⟨(hpm.2 i).choose, (hpm.2 i).choose_spec.1.1⟩
  have hedgeOf_mem (i : Fin k) : (edgeOf i).1.1 = i ∨ (edgeOf i).1.2 = i :=
    (hpm.2 i).choose_spec.1.2
  have hedgeOf_eq {p : Fin k × Fin k} (hp : p ∈ A) {i : Fin k}
      (hi : p.1 = i ∨ p.2 = i) : edgeOf i = ⟨p, hp⟩ :=
    Subtype.ext ((hpm.2 i).choose_spec.2 p ⟨hp, hi⟩).symm
  let invFun : ({p // p ∈ A} → {x : ZMod n // x ≠ 0}) → F := fun g =>
    ⟨fun i =>
      if (edgeOf i).1.1 = i then g (edgeOf i)
      else ⟨-(g (edgeOf i)).1, neg_ne_zero.mpr (g (edgeOf i)).2⟩,
      (valid_iff_of_isPerfectMatching hpm _).mpr fun p hp => by
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp (hpm.1 hp)).2
        have he1 : edgeOf p.1 = ⟨p, hp⟩ := hedgeOf_eq hp (Or.inl rfl)
        have he2 : edgeOf p.2 = ⟨p, hp⟩ := hedgeOf_eq hp (Or.inr rfl)
        have hne : p.1 ≠ p.2 := ne_of_lt hlt
        simp only [he1, he2, ite_true, if_neg hne, add_neg_cancel]⟩
  have hEquiv : F ≃ ({p // p ∈ A} → {x : ZMod n // x ≠ 0}) :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun v => by
        apply Subtype.ext
        funext i
        dsimp only [toFun, invFun]
        split_ifs with h
        · rw [h]
        · have h2 : (edgeOf i).1.2 = i := (hedgeOf_mem i).resolve_left h
          have hv := (valid_iff_of_isPerfectMatching hpm _).mp v.2 (edgeOf i).1 (edgeOf i).2
          apply Subtype.ext
          have hval : (v.1 (edgeOf i).1.2).1 = (v.1 i).1 := congrArg (fun x => (v.1 x).1) h2
          linear_combination hval - hv
      right_inv := fun g => by
        funext ⟨p, hp⟩
        dsimp only [toFun, invFun]
        have he1 : edgeOf p.1 = ⟨p, hp⟩ := hedgeOf_eq hp (Or.inl rfl)
        simp only [he1, ite_true] }
  rw [Fintype.card_congr hEquiv, Fintype.card_fun, Fintype.card_coe]
  have hnz : Fintype.card {x : ZMod n // x ≠ 0} = n - 1 := by
    have h1 : Fintype.card {x : ZMod n // x ≠ 0} = ((Finset.univ : Finset (ZMod n)).erase 0).card := by
      rw [Fintype.card_subtype]
      congr 1; ext x; simp
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  rw [hnz]

end TripleBounds

section Limits

lemma descFactorial_mul_factorial_sub {n k : ℕ} (hk : k ≤ n) :
    n.descFactorial k * (n - k).factorial = n.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkn : k ≤ n := Nat.le_of_succ_le hk
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    rw [Nat.descFactorial_succ]
    have hstep : (n - k) * (n - (k + 1)).factorial = (n - k).factorial := by
      conv_rhs => rw [hsub, Nat.factorial_succ]
      rw [← hsub]
    calc
      (n - k) * n.descFactorial k * (n - (k + 1)).factorial
          = n.descFactorial k * ((n - k) * (n - (k + 1)).factorial) := by ring
      _ = n.descFactorial k * (n - k).factorial := by rw [hstep]
      _ = n.factorial := ih hkn

lemma tendsto_factorial_ratio (k : ℕ) :
    Tendsto (fun n : ℕ => (((n - k).factorial : ℝ) / (n.factorial : ℝ)) * (n : ℝ) ^ k)
      atTop (𝓝 1) := by
  have hprod : Tendsto (fun n : ℕ => ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (n : ℝ)))
      atTop (𝓝 (∏ _i ∈ Finset.range k, (1 : ℝ))) := by
    refine tendsto_finsetProd _ fun i _ => ?_
    have h0 : Tendsto (fun n : ℕ => (i : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub h0
  rw [Finset.prod_const_one] at hprod
  have hinv := hprod.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  rw [inv_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop (k + 1)] with n hn
  have hkn : k ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hdesc : n.descFactorial k * (n - k).factorial = n.factorial :=
    descFactorial_mul_factorial_sub hkn
  have hdesc_prod : (n.descFactorial k : ℝ) = ∏ i ∈ Finset.range k, ((n : ℝ) - (i : ℝ)) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi_le : i ≤ n := le_trans (le_of_lt (Finset.mem_range.mp hi)) hkn
    exact Nat.cast_sub hi_le
  have hprod_n : (∏ i ∈ Finset.range k, (1 - (i : ℝ) / (n : ℝ))) =
      (n.descFactorial k : ℝ) / (n : ℝ) ^ k := by
    rw [hdesc_prod]
    have hfactor : ∀ i ∈ Finset.range k,
        1 - (i : ℝ) / (n : ℝ) = ((n : ℝ) - (i : ℝ)) / (n : ℝ) := fun i _ => by
      field_simp [hnpos.ne']
    rw [Finset.prod_congr rfl hfactor, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_range]
  rw [hprod_n, inv_div]
  have hdesc_r : (n.descFactorial k : ℝ) * ((n - k).factorial : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast hdesc
  have hnf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hdesc_ne : (n.descFactorial k : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hdesc_r
    exact hnf hdesc_r.symm
  field_simp [hnf, hdesc_ne]
  linarith

lemma tendsto_sub_one_div_pow (j : ℕ) :
    Tendsto (fun n : ℕ => (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ j) atTop (𝓝 1) := by
  have hbase : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [Nat.cast_sub hn, Nat.cast_one]
    field_simp [hnpos]
  simpa using hbase.pow j

lemma tendsto_triple_term (k : ℕ) {A₁ A₂ A₃ : Finset (Fin k × Fin k)}
    (hA₁ : A₁ ∈ (pairs k).powerset) (hA₂ : A₂ ∈ (pairs k).powerset)
    (hA₃ : A₃ ∈ (pairs k).powerset) :
    Tendsto (fun n : ℕ =>
      if hn : n = 0 then (0 : ℝ) else
        letI : NeZero n := ⟨hn⟩
        (1 / (k.factorial : ℝ)) * (((n - k).factorial : ℝ) / (n.factorial : ℝ)) ^ 2 *
          ((-1 : ℝ) ^ (A₁.card + A₂.card + A₃.card) *
          (n : ℝ) ^ (compCount A₁ + compCount A₂ + compCount A₃) *
          (validTripleCount n A₁ A₂ A₃ : ℝ)))
      atTop
      (𝓝 (if isPerfectMatching A₁ ∧ A₁ = A₂ ∧ A₁ = A₃ then
        (1 / (k.factorial : ℝ)) * (-1 : ℝ) ^ A₁.card else 0)) := by
  have hA₁sub : A₁ ⊆ pairs k := Finset.mem_powerset.mp hA₁
  have hA₂sub : A₂ ⊆ pairs k := Finset.mem_powerset.mp hA₂
  have hA₃sub : A₃ ⊆ pairs k := Finset.mem_powerset.mp hA₃
  have squeeze_inv : ∀ (f : ℕ → ℝ) (C : ℝ),
      (∀ᶠ n : ℕ in atTop, |f n| ≤ C / (n : ℝ)) → Tendsto f atTop (𝓝 0) := by
    intro f C hbd
    have h0 : Tendsto (fun n : ℕ => C / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact squeeze_zero_norm' hbd h0
  have hfac_lim : Tendsto (fun n : ℕ =>
      ((((n - k).factorial : ℝ) / (n.factorial : ℝ)) * (n : ℝ) ^ k) ^ 2) atTop (𝓝 1) := by
    simpa using (tendsto_factorial_ratio k).pow 2
  have hfac_ev : ∀ᶠ n : ℕ in atTop,
      ((((n - k).factorial : ℝ) / (n.factorial : ℝ)) * (n : ℝ) ^ k) ^ 2 ≤ 2 := by
    filter_upwards [hfac_lim.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))] with n hn
    exact le_of_lt hn
  by_cases hsing : (∃ c, (compFinset A₁ c).card < 2) ∨
      (∃ c, (compFinset A₂ c).card < 2) ∨ (∃ c, (compFinset A₃ c).card < 2)
  · have hnotpm : ¬ (isPerfectMatching A₁ ∧ A₁ = A₂ ∧ A₁ = A₃) := by
      rintro ⟨hpm₁, rfl, rfl⟩
      have hge2 : ∀ c : (graphOf A₁).ConnectedComponent, (compFinset A₁ c).card = 2 := by
        intro c
        refine SimpleGraph.ConnectedComponent.ind (fun i => ?_) c
        obtain ⟨p, ⟨hpA, hpi⟩, _⟩ := hpm₁.2 i
        have hmk : (graphOf A₁).connectedComponentMk i = (graphOf A₁).connectedComponentMk p.1 := by
          rcases hpi with rfl | rfl
          · rfl
          · exact (connectedComponentMk_eq_of_mem hpm₁.1 hpA).symm
        rw [hmk, compFinset_of_isPerfectMatching hpm₁ hpA, Finset.card_pair]
        exact ne_of_lt (Finset.mem_filter.mp (hpm₁.1 hpA)).2
      rcases hsing with ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩ <;> rw [hge2 c] at hc <;> omega
    rw [if_neg hnotpm]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := by omega
    rw [dif_neg hn0]
    have : NeZero n := ⟨hn0⟩
    rw [validTripleCount_eq_zero_of_singleton hsing]
    simp
  · push Not at hsing
    obtain ⟨hge₁, hge₂, hge₃⟩ := hsing
    have hc₁ : 2 * compCount A₁ ≤ k := two_mul_compCount_le_of_no_singleton A₁ hge₁
    have hc₂ : 2 * compCount A₂ ≤ k := two_mul_compCount_le_of_no_singleton A₂ hge₂
    have hc₃ : 2 * compCount A₃ ≤ k := two_mul_compCount_le_of_no_singleton A₃ hge₃
    by_cases hall : 2 * compCount A₁ = k ∧ 2 * compCount A₂ = k ∧ 2 * compCount A₃ = k
    · obtain ⟨heq₁, heq₂, heq₃⟩ := hall
      have hpm₁ : isPerfectMatching A₁ := isPerfectMatching_of_compCount hA₁sub hge₁ heq₁
      have hpm₂ : isPerfectMatching A₂ := isPerfectMatching_of_compCount hA₂sub hge₂ heq₂
      have hpm₃ : isPerfectMatching A₃ := isPerfectMatching_of_compCount hA₃sub hge₃ heq₃
      have hcard₁ : compCount A₁ = A₁.card ∧ 2 * A₁.card = k :=
        compCount_eq_card_of_isPerfectMatching hpm₁
      by_cases heqA : A₁ = A₂ ∧ A₁ = A₃
      · obtain ⟨rfl, rfl⟩ := heqA
        rw [if_pos ⟨hpm₁, rfl, rfl⟩]
        let j := A₁.card
        have hkj : k = 2 * j := hcard₁.2.symm
        have hlim : Tendsto (fun n : ℕ =>
            (1 / (k.factorial : ℝ)) * (-1 : ℝ) ^ j *
            (((((n - k).factorial : ℝ) / (n.factorial : ℝ)) * (n : ℝ) ^ k) ^ 2) *
            ((((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ j))
            atTop (𝓝 ((1 / (k.factorial : ℝ)) * (-1 : ℝ) ^ j * 1 * 1)) :=
          ((tendsto_const_nhds.mul hfac_lim).mul (tendsto_sub_one_div_pow j))
        simp only [mul_one] at hlim
        refine hlim.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : n ≠ 0 := by omega
        rw [dif_neg hn0]
        have : NeZero n := ⟨hn0⟩
        have hnpos : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
        have hvtc : validTripleCount n A₁ A₁ A₁ = (n - 1) ^ j :=
          validTripleCount_self_of_pm hpm₁
        rw [hvtc, hcard₁.1]
        have hsign : (-1 : ℝ) ^ (j + j + j) = (-1 : ℝ) ^ j := by
          have : j + j + j = 2 * j + j := by omega
          rw [this, pow_add, pow_mul]
          norm_num
        change _ = (1 / (k.factorial : ℝ)) * (((n - k).factorial : ℝ) / (n.factorial : ℝ)) ^ 2 *
          ((-1 : ℝ) ^ (j + j + j) * (n : ℝ) ^ (j + j + j) * (((n - 1) ^ j : ℕ) : ℝ))
        rw [hsign, Nat.cast_pow, div_pow]
        have hpow' : ((n : ℝ) ^ k) ^ 2 * ((n : ℝ) ^ j)⁻¹ = (n : ℝ) ^ (j + j + j) := by
          rw [hkj, ← pow_mul]
          have h1 : 2 * j * 2 = (j + j + j) + j := by omega
          rw [h1, pow_add, mul_inv_cancel_right₀ (pow_ne_zero j hnpos)]
        calc
          1 / (k.factorial : ℝ) * (-1 : ℝ) ^ j *
              ((((n - k).factorial : ℝ) / (n.factorial : ℝ)) * (n : ℝ) ^ k) ^ 2 *
              (((n - 1 : ℕ) : ℝ) ^ j / (n : ℝ) ^ j)
              = 1 / (k.factorial : ℝ) * (((n - k).factorial : ℝ) / (n.factorial : ℝ)) ^ 2 *
                ((-1 : ℝ) ^ j * (((n : ℝ) ^ k) ^ 2 * ((n : ℝ) ^ j)⁻¹) * ((n - 1 : ℕ) : ℝ) ^ j) := by
                ring
          _ = 1 / (k.factorial : ℝ) * (((n - k).factorial : ℝ) / (n.factorial : ℝ)) ^ 2 *
                ((-1 : ℝ) ^ j * (n : ℝ) ^ (j + j + j) * ((n - 1 : ℕ) : ℝ) ^ j) := by
                rw [hpow']
      · rw [if_neg (fun h => heqA h.2)]
        have hltU : compCount (A₁ ∪ A₂ ∪ A₃) < compCount A₁ :=
          compCount_union_lt_of_ne hpm₁ hpm₂ hpm₃ heqA
        refine squeeze_inv _ (2 / (k.factorial : ℝ)) ?_
        filter_upwards [eventually_ge_atTop 1, hfac_ev] with n hn hfac2
        have hn0 : n ≠ 0 := by omega
        rw [dif_neg hn0]
        have : NeZero n := ⟨hn0⟩
        have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hkf_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
        have hbd_nat : validTripleCount n A₁ A₂ A₃ ≤ n ^ compCount (A₁ ∪ A₂ ∪ A₃) :=
          validTripleCount_le_union_of_pm hpm₁ hpm₂ hpm₃
        have hbd_r : (validTripleCount n A₁ A₂ A₃ : ℝ) ≤ (n : ℝ) ^ (compCount A₁ - 1) := by
          calc
            (validTripleCount n A₁ A₂ A₃ : ℝ) ≤ (n : ℝ) ^ compCount (A₁ ∪ A₂ ∪ A₃) := by
              exact_mod_cast hbd_nat
            _ ≤ (n : ℝ) ^ (compCount A₁ - 1) :=
              pow_le_pow_right₀ (by exact_mod_cast hn) (by omega)
        have hexp : compCount A₁ + compCount A₂ + compCount A₃ + (compCount A₁ - 1) + 1 = 2 * k := by
          omega
        have hdiv_nn : (0 : ℝ) ≤ ((n - k).factorial : ℝ) / (n.factorial : ℝ) := by positivity
        have hvtc_nn : (0 : ℝ) ≤ (validTripleCount n A₁ A₂ A₃ : ℝ) := Nat.cast_nonneg _
        simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos (one_div_pos.mpr hkf_pos),
          abs_of_nonneg hdiv_nn, abs_of_nonneg hnpos.le, abs_of_nonneg hvtc_nn]
        have hrewrite :
            (((n - k).factorial : ℝ) / (n.factorial : ℝ)) ^ 2 *
            ((n : ℝ) ^ (compCount A₁ + compCount A₂ + compCount A₃) * (validTripleCount n A₁ A₂ A₃ : ℝ)) ≤
            2 / (n : ℝ) := by
          have h1 : (n : ℝ) ^ (compCount A₁ + compCount A₂ + compCount A₃) *
              (validTripleCount n A₁ A₂ A₃ : ℝ) ≤ ((n : ℝ) ^ k) ^ 2 / (n : ℝ) := by
            calc
              (n : ℝ) ^ (compCount A₁ + compCount A₂ + compCount A₃) *
                  (validTripleCount n A₁ A₂ A₃ : ℝ)
                  ≤ (n : ℝ) ^ (compCount A₁ + compCount A₂ + compCount A₃) *
                    (n : ℝ) ^ (compCount A₁ - 1) :=
                    mul_le_mul_of_nonneg_left hbd_r (pow_nonneg hnpos.le _)
              _ = (n : ℝ) ^ (compCount A₁ + compCount A₂ + compCount A₃ + (compCount A₁ - 1)) := by
                    rw [← pow_add]
              _ = ((n : ℝ) ^ k) ^ 2 / (n : ℝ) := by
                    rw [← pow_mul, show k * 2 = 2 * k by ring, ← hexp, pow_succ,
                      mul_div_cancel_right₀ _ hnpos.ne']
          calc
            (((n - k).factorial : ℝ) / (n.factorial : ℝ)) ^ 2 *
                ((n : ℝ) ^ (compCount A₁ + compCount A₂ + compCount A₃) *
                  (validTripleCount n A₁ A₂ A₃ : ℝ))
                ≤ (((n - k).factorial : ℝ) / (n.factorial : ℝ)) ^ 2 * (((n : ℝ) ^ k) ^ 2 / (n : ℝ)) :=
                mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
            _ = ((((n - k).factorial : ℝ) / (n.factorial : ℝ)) * (n : ℝ) ^ k) ^ 2 / (n : ℝ) := by
                ring
            _ ≤ 2 / (n : ℝ) := div_le_div_of_nonneg_right hfac2 hnpos.le
        calc
          1 / (k.factorial : ℝ) * (((n - k).factorial : ℝ) / (n.factorial : ℝ)) ^ 2 *
              ((n : ℝ) ^ (compCount A₁ + compCount A₂ + compCount A₃) *
                (validTripleCount n A₁ A₂ A₃ : ℝ))
              = 1 / (k.factorial : ℝ) * ((((n - k).factorial : ℝ) / (n.factorial : ℝ)) ^ 2 *
                ((n : ℝ) ^ (compCount A₁ + compCount A₂ + compCount A₃) *
                  (validTripleCount n A₁ A₂ A₃ : ℝ))) := by ring
          _ ≤ 1 / (k.factorial : ℝ) * (2 / (n : ℝ)) :=
                mul_le_mul_of_nonneg_left hrewrite (one_div_nonneg.mpr hkf_pos.le)
          _ = 2 / (k.factorial : ℝ) / (n : ℝ) := by ring
    · have hnotpm : ¬ (isPerfectMatching A₁ ∧ A₁ = A₂ ∧ A₁ = A₃) := by
        rintro ⟨hpm₁, rfl, rfl⟩
        have h := compCount_eq_card_of_isPerfectMatching hpm₁
        exact hall ⟨by omega, by omega, by omega⟩
      rw [if_neg hnotpm]
      have hex_max : ∃ cmax : ℕ,
          (∀ n : ℕ, [NeZero n] → validTripleCount n A₁ A₂ A₃ ≤ n ^ (k - cmax)) ∧
          cmax ≤ k ∧
          compCount A₁ + compCount A₂ + compCount A₃ + (k - cmax) + 1 ≤ 2 * k := by
        by_cases h12 : compCount A₂ ≤ compCount A₁
        · by_cases h13 : compCount A₃ ≤ compCount A₁
          · exact ⟨compCount A₁, fun n _ => (validTripleCount_le_each A₁ A₂ A₃).1,
              by omega, by omega⟩
          · exact ⟨compCount A₃, fun n _ => (validTripleCount_le_each A₁ A₂ A₃).2.2,
              by omega, by omega⟩
        · by_cases h23 : compCount A₃ ≤ compCount A₂
          · exact ⟨compCount A₂, fun n _ => (validTripleCount_le_each A₁ A₂ A₃).2.1,
              by omega, by omega⟩
          · exact ⟨compCount A₃, fun n _ => (validTripleCount_le_each A₁ A₂ A₃).2.2,
              by omega, by omega⟩
      obtain ⟨cmax, hbd_vtc, _, hexp_le⟩ := hex_max
      refine squeeze_inv _ (2 / (k.factorial : ℝ)) ?_
      filter_upwards [eventually_ge_atTop 1, hfac_ev] with n hn hfac2
      have hn0 : n ≠ 0 := by omega
      rw [dif_neg hn0]
      have : NeZero n := ⟨hn0⟩
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hkf_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
      have hbd_r : (validTripleCount n A₁ A₂ A₃ : ℝ) ≤ (n : ℝ) ^ (k - cmax) := by
        exact_mod_cast hbd_vtc n
      have hdiv_nn : (0 : ℝ) ≤ ((n - k).factorial : ℝ) / (n.factorial : ℝ) := by positivity
      have hvtc_nn : (0 : ℝ) ≤ (validTripleCount n A₁ A₂ A₃ : ℝ) := Nat.cast_nonneg _
      simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (one_div_pos.mpr hkf_pos),
        abs_of_nonneg hdiv_nn, abs_of_nonneg hnpos.le, abs_of_nonneg hvtc_nn]
      have h1 : (n : ℝ) ^ (compCount A₁ + compCount A₂ + compCount A₃) *
          (validTripleCount n A₁ A₂ A₃ : ℝ) ≤ ((n : ℝ) ^ k) ^ 2 / (n : ℝ) := by
        calc
          (n : ℝ) ^ (compCount A₁ + compCount A₂ + compCount A₃) *
              (validTripleCount n A₁ A₂ A₃ : ℝ)
              ≤ (n : ℝ) ^ (compCount A₁ + compCount A₂ + compCount A₃) * (n : ℝ) ^ (k - cmax) :=
                mul_le_mul_of_nonneg_left hbd_r (pow_nonneg hnpos.le _)
          _ = (n : ℝ) ^ (compCount A₁ + compCount A₂ + compCount A₃ + (k - cmax)) := by
                rw [← pow_add]
          _ ≤ (n : ℝ) ^ (2 * k - 1) :=
                pow_le_pow_right₀ (by exact_mod_cast hn) (by omega)
          _ = ((n : ℝ) ^ k) ^ 2 / (n : ℝ) := by
                have h2k : 2 * k = (2 * k - 1) + 1 := by omega
                rw [← pow_mul, show k * 2 = 2 * k by ring, h2k, pow_succ,
                  mul_div_cancel_right₀ _ hnpos.ne', Nat.add_sub_cancel]
      calc
        1 / (k.factorial : ℝ) * (((n - k).factorial : ℝ) / (n.factorial : ℝ)) ^ 2 *
            ((n : ℝ) ^ (compCount A₁ + compCount A₂ + compCount A₃) *
              (validTripleCount n A₁ A₂ A₃ : ℝ))
            ≤ 1 / (k.factorial : ℝ) * ((((n - k).factorial : ℝ) / (n.factorial : ℝ)) ^ 2 *
              (((n : ℝ) ^ k) ^ 2 / (n : ℝ))) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)) (one_div_nonneg.mpr hkf_pos.le)
        _ = 1 / (k.factorial : ℝ) *
              (((((n - k).factorial : ℝ) / (n.factorial : ℝ)) * (n : ℝ) ^ k) ^ 2 / (n : ℝ)) := by
              ring
        _ ≤ 1 / (k.factorial : ℝ) * (2 / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hfac2 hnpos.le)
                (one_div_nonneg.mpr hkf_pos.le)
        _ = 2 / (k.factorial : ℝ) / (n : ℝ) := by ring

lemma limit_k_sum (k : ℕ) :
    (∑ A₁ ∈ (pairs k).powerset, ∑ A₂ ∈ (pairs k).powerset, ∑ A₃ ∈ (pairs k).powerset,
      if isPerfectMatching A₁ ∧ A₁ = A₂ ∧ A₁ = A₃ then
        (1 / (k.factorial : ℝ)) * (-1 : ℝ) ^ A₁.card else 0) =
    if Even k then (-(1 / 2) : ℝ) ^ (k / 2) / ((k / 2).factorial : ℝ) else 0 := by
  have hcollapse :
      (∑ A₁ ∈ (pairs k).powerset, ∑ A₂ ∈ (pairs k).powerset, ∑ A₃ ∈ (pairs k).powerset,
        if isPerfectMatching A₁ ∧ A₁ = A₂ ∧ A₁ = A₃ then
          (1 / (k.factorial : ℝ)) * (-1 : ℝ) ^ A₁.card else 0) =
      ∑ A₁ ∈ (pairs k).powerset.filter isPerfectMatching,
        (1 / (k.factorial : ℝ)) * (-1 : ℝ) ^ A₁.card := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun A₁ hA₁ => ?_
    by_cases hpm : isPerfectMatching A₁
    · rw [if_pos hpm, Finset.sum_eq_single A₁]
      · rw [Finset.sum_eq_single A₁]
        · simp [hpm]
        · intro A₃ _ hne; simp [Ne.symm hne]
        · intro h; exact absurd hA₁ h
      · intro A₂ _ hne
        refine Finset.sum_eq_zero fun A₃ _ => by simp [Ne.symm hne]
      · intro h; exact absurd hA₁ h
    · rw [if_neg hpm]
      refine Finset.sum_eq_zero fun A₂ _ => Finset.sum_eq_zero fun A₃ _ => by simp [hpm]
  rw [hcollapse]
  by_cases heven : Even k
  · rw [if_pos heven]
    obtain ⟨j, rfl⟩ := heven
    rw [← two_mul]
    have hdiv : (2 * j) / 2 = j := by omega
    rw [hdiv]
    have hcard_each : ∀ A ∈ perfectMatchings j,
        (1 / ((2 * j).factorial : ℝ)) * (-1 : ℝ) ^ A.card =
        (1 / ((2 * j).factorial : ℝ)) * (-1 : ℝ) ^ j := by
      intro A hA
      have hpm : isPerfectMatching A := (Finset.mem_filter.mp hA).2
      have h2 := (compCount_eq_card_of_isPerfectMatching hpm).2
      have hAj : A.card = j := by omega
      rw [hAj]
    change (∑ A ∈ perfectMatchings j, (1 / ((2 * j).factorial : ℝ)) * (-1 : ℝ) ^ A.card) = _
    rw [Finset.sum_congr rfl hcard_each, Finset.sum_const, nsmul_eq_mul]
    have hmul : ((perfectMatchings j).card : ℝ) * (2 ^ j * (j.factorial : ℝ)) =
        ((2 * j).factorial : ℝ) := by
      exact_mod_cast card_perfectMatchings_mul j
    have h2jf : ((2 * j).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2 * j)
    have hjf : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    have h2j : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    have hneg_half : (-(1 / 2) : ℝ) ^ j = (-1 : ℝ) ^ j / (2 : ℝ) ^ j := by
      rw [show (-(1 / 2) : ℝ) = (-1 : ℝ) / 2 by ring, div_pow]
    rw [hneg_half]
    field_simp [h2jf, hjf, h2j]
    linarith
  · rw [if_neg heven]
    refine Finset.sum_eq_zero fun A hA => ?_
    have hpm : isPerfectMatching A := (Finset.mem_filter.mp hA).2
    have h2 := (compCount_eq_card_of_isPerfectMatching hpm).2
    exact absurd ⟨A.card, by omega⟩ heven

lemma sum_even_range_eq (M : ℕ) :
    (∑ k ∈ Finset.range (2 * M + 1),
      if Even k then (-(1 / 2) : ℝ) ^ (k / 2) / ((k / 2).factorial : ℝ) else 0) =
    ∑ j ∈ Finset.range (M + 1), (-(1 / 2) : ℝ) ^ j / (j.factorial : ℝ) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun k _ => k / 2) ?_ ?_ ?_ ?_
  · intro k hk
    have hklt := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    exact Finset.mem_range.mpr (by omega)
  · intro k₁ hk₁ k₂ hk₂ hEq
    obtain ⟨j₁, rfl⟩ := (Finset.mem_filter.mp hk₁).2
    obtain ⟨j₂, rfl⟩ := (Finset.mem_filter.mp hk₂).2
    omega
  · intro j hj
    have hjlt := Finset.mem_range.mp hj
    refine ⟨2 * j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨j, by omega⟩⟩, by omega⟩
  · intro _ _; rfl

end Limits

end OMA.Green97EMMH1

open scoped Topology in
theorem sol : OMA.R_Green97_green_97_variants_eberhard_manners_mrazovic_R2.H1 := by
  dsimp only [OMA.R_Green97_green_97_variants_eberhard_manners_mrazovic_R2.H1]
  intro M
  open Filter Finset OMA.Green97EMMH1 in
  let l : Filter ℕ := atTop ⊓ principal {n : ℕ | Odd n}
  have hlim_atTop :
      Tendsto (fun n : ℕ =>
        ∑ k ∈ Finset.range (2 * M + 1),
          ∑ A₁ ∈ (pairs k).powerset, ∑ A₂ ∈ (pairs k).powerset, ∑ A₃ ∈ (pairs k).powerset,
            if hn : n = 0 then (0 : ℝ) else
              letI : NeZero n := ⟨hn⟩
              (1 / (k.factorial : ℝ)) * (((n - k).factorial : ℝ) / (n.factorial : ℝ)) ^ 2 *
                ((-1 : ℝ) ^ (A₁.card + A₂.card + A₃.card) *
                (n : ℝ) ^ (compCount A₁ + compCount A₂ + compCount A₃) *
                (validTripleCount n A₁ A₂ A₃ : ℝ)))
        atTop
        (𝓝 (∑ j ∈ Finset.range (M + 1), (-(1 / 2) : ℝ) ^ j / (j.factorial : ℝ))) := by
    rw [← sum_even_range_eq M]
    refine tendsto_finsetSum _ fun k _ => ?_
    rw [← limit_k_sum k]
    refine tendsto_finsetSum _ fun A₁ hA₁ =>
      tendsto_finsetSum _ fun A₂ hA₂ =>
        tendsto_finsetSum _ fun A₃ hA₃ =>
          tendsto_triple_term k hA₁ hA₂ hA₃
  have hlim_l := hlim_atTop.mono_left (inf_le_left : l ≤ atTop)
  refine hlim_l.congr' ?_
  have hev_ge : ∀ᶠ n : ℕ in l, 4 * M + 1 ≤ n :=
    (eventually_ge_atTop (4 * M + 1)).filter_mono (inf_le_left : l ≤ atTop)
  have hev_odd : ∀ᶠ n : ℕ in l, Odd n :=
    (eventually_principal.mpr fun _ hn => hn).filter_mono (inf_le_right : l ≤ principal _)
  filter_upwards [hev_ge, hev_odd] with n hge hodd
  have hn0 : n ≠ 0 := by omega
  have : NeZero n := ⟨hn0⟩
  rw [dif_neg hn0]
  have hred := major_arc_sum_reduce (n := n) (M := M) hodd (by omega)
  have hgrp := group_by_support (n := n) (M := M) (by omega)
  change _ = (∑ ξ : Fin n → ZMod n,
    if ∃ a : ZMod n, (Finset.univ.filter fun i => ξ i ≠ a).card ≤ 2 * M then
      (OMA.Green97EMMH1.coeff n ξ ^ 2 * OMA.Green97EMMH1.coeff n (-ξ)).re / (n.factorial : ℝ) ^ 3
    else 0) / (n : ℝ)
  rw [hred, hgrp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sum_injSumReal_cube n k]
  simp_rw [dif_neg hn0, Finset.mul_sum]
end _Rollup_H1

namespace _Rollup_H2

/-! Finite Fourier estimates for the minor arcs of the bijection sum. -/

namespace OMA.Green97Minor

open Finset
open scoped BigOperators Classical

variable {n : ℕ} [NeZero n]

lemma orthogonal (t : ZMod n) :
    (∑ a : ZMod n, ZMod.stdAddChar (a * t)) = if t = 0 then (n : ℂ) else 0 :=
  OMA.R_Green97_green_97_variants_eberhard_manners_mrazovic_R2.scalar_orthogonality t

noncomputable def phase {ι : Type*} [Fintype ι] (ξ x : ι → ZMod n) : ℂ :=
  ∏ i, ZMod.stdAddChar (ξ i * x i)

lemma phase_add {ι : Type*} [Fintype ι] (ξ η x : ι → ZMod n) :
    phase (ξ + η) x = phase ξ x * phase η x := by
  simp only [phase, Pi.add_apply, add_mul, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

lemma phase_sub_right {ι : Type*} [Fintype ι] (ξ x y : ι → ZMod n) :
    phase ξ (x - y) = phase ξ x * phase (-ξ) y := by
  simp only [phase, Pi.sub_apply, Pi.neg_apply, sub_eq_add_neg, mul_add, mul_neg, neg_mul,
    AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

lemma char_conj (a : ZMod n) : star (ZMod.stdAddChar (-a)) = ZMod.stdAddChar a := by
  have h : Complex.normSq (ZMod.stdAddChar a) = 1 := by
    rw [← Complex.sq_norm, AddChar.norm_apply, one_pow]
  rw [AddChar.map_neg_eq_inv, Complex.inv_def, h, inv_one, Complex.ofReal_one,
    mul_one, Complex.star_def]
  exact star_star _

lemma phase_conj {ι : Type*} [Fintype ι] (ξ x : ι → ZMod n) :
    star (phase ξ x) = phase (-ξ) x := by
  change (starRingEnd ℂ) (∏ i, ZMod.stdAddChar (ξ i * x i)) =
    ∏ i, ZMod.stdAddChar ((-ξ) i * x i)
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Pi.neg_apply, neg_mul]
  change star _ = _
  simpa only [neg_neg] using char_conj (-(ξ i * x i))

@[simp] lemma norm_phase {ι : Type*} [Fintype ι] (ξ x : ι → ZMod n) : ‖phase ξ x‖ = 1 := by
  simp [phase, norm_prod, AddChar.norm_apply]

noncomputable def coeff (ξ : Fin n → ZMod n) : ℂ :=
  ∑ π : Fin n ≃ ZMod n, phase ξ π

noncomputable def avg (ξ : Fin n → ZMod n) : ℂ := coeff ξ / (n.factorial : ℂ)

lemma card_bij : Fintype.card (Fin n ≃ ZMod n) = n.factorial := by
  let e : Fin n ≃ ZMod n := (ZMod.finEquiv n)
  simpa using Fintype.card_equiv e

lemma avg_zero : avg (0 : Fin n → ZMod n) = 1 := by
  simp [avg, coeff, phase, card_bij, Nat.factorial_ne_zero]

lemma avg_norm_le_one (ξ : Fin n → ZMod n) : ‖avg ξ‖ ≤ 1 := by
  rw [avg, norm_div, Complex.norm_natCast, div_le_one (by positivity)]
  calc
    ‖coeff ξ‖ ≤ ∑ π : Fin n ≃ ZMod n, ‖phase ξ π‖ := norm_sum_le _ _
    _ = n.factorial := by simp [card_bij]

lemma avg_neg (ξ : Fin n → ZMod n) : avg (-ξ) = star (avg ξ) := by
  change _ = (starRingEnd ℂ) (coeff ξ / (n.factorial : ℂ))
  rw [map_div₀]
  simp only [map_natCast, avg, coeff, map_sum]
  exact congrArg (fun z : ℂ ↦ z / n.factorial) (sum_congr rfl fun π _ ↦ (phase_conj ξ π).symm)

lemma norm_avg_shift (ξ : Fin n → ZMod n) (a : ZMod n) :
    ‖avg (ξ + fun _ ↦ a)‖ = ‖avg ξ‖ := by
  let u : ℂ := ∏ x : ZMod n, ZMod.stdAddChar (a * x)
  have hu : ‖u‖ = 1 := by simp [u, norm_prod, AddChar.norm_apply]
  have hp (π : Fin n ≃ ZMod n) : phase (fun _ ↦ a) π = u :=
    π.prod_comp (fun x ↦ ZMod.stdAddChar (a * x))
  have h : avg (ξ + fun _ ↦ a) = avg ξ * u := by
    simp only [avg, coeff, phase_add, hp, ← sum_mul]
    ring
  rw [h, norm_mul, hu, mul_one]

lemma avg_reindex (ξ : Fin n → ZMod n) (s : Equiv.Perm (Fin n)) :
    avg (ξ ∘ s) = avg ξ := by
  unfold avg coeff
  congr 1
  let t := Equiv.equivCongr s (Equiv.refl (ZMod n))
  rw [← t.sum_comp (fun π : Fin n ≃ ZMod n ↦ phase ξ π)]
  refine sum_congr rfl fun π _ ↦ ?_
  unfold phase
  simpa [t, Function.comp_def] using
    (Equiv.prod_comp s (fun k ↦ ZMod.stdAddChar (ξ k * π (s.symm k))))

noncomputable def supp {ι : Type*} [Fintype ι] (ξ : ι → ZMod n) : Finset ι :=
  univ.filter fun i ↦ ξ i ≠ 0

omit [NeZero n] in
@[simp] lemma mem_supp {ι : Type*} [Fintype ι] {ξ : ι → ZMod n} {i : ι} :
    i ∈ supp ξ ↔ ξ i ≠ 0 := by simp [supp]

noncomputable def atom {ι : Type*} (i : ι) (a : ZMod n) (k : ι) : ZMod n :=
  if k = i then a else 0

noncomputable def merge {ι : Type*} (ξ : ι → ZMod n) (j i : ι) : ι → ZMod n :=
  ξ - atom j (ξ j) + atom i (ξ j)

lemma phase_atom {ι : Type*} [Fintype ι] (i : ι) (a : ZMod n) (x : ι → ZMod n) :
    phase (atom i a) x = ZMod.stdAddChar (a * x i) := by
  unfold phase
  rw [prod_eq_single i (by intro j _ hj; simp [atom, hj]) (by simp)]
  simp [atom]

omit [NeZero n] in
lemma merge_of_not_mem {ι : Type*} [Fintype ι] [DecidableEq ι] (ξ : ι → ZMod n) (j i : ι)
    (hi : i ∉ (supp ξ).erase j) : merge ξ j i = ξ ∘ Equiv.swap j i := by
  by_cases h : i = j
  · subst i
    simp [merge, Equiv.swap_self]
  have hz : ξ i = 0 := by simpa [Finset.mem_erase, h] using hi
  funext k
  by_cases hj : k = j
  · subst k
    simp [merge, atom, hz, Ne.symm h]
  by_cases hk : k = i
  · subst k
    simp [merge, atom, hz, h]
  simp [merge, atom, Equiv.swap_apply_def, hj, hk]

-- Eberhard, Manners and Mrazović, arXiv:1510.05987, Section 6.
-- A swap of two coordinates leaves the average unchanged. Summing over all
-- possible destinations of the last frequency gives zero by orthogonality.
lemma merge_recursion (ξ : Fin n → ZMod n) {j : Fin n} (hj : j ∈ supp ξ) :
    ((n + 1 - (supp ξ).card : ℕ) : ℂ) * avg ξ =
      -∑ i ∈ (supp ξ).erase j, avg (merge ξ j i) := by
  have hphase (π : Fin n ≃ ZMod n) : ∑ i, phase (merge ξ j i) π = 0 := by
    simp only [merge, phase_add, phase_atom, ← mul_sum]
    rw [π.sum_comp fun t ↦ ZMod.stdAddChar (ξ j * t)]
    simp [mul_comm (ξ j), orthogonal, mem_supp.mp hj]
  have hsum : ∑ i, avg (merge ξ j i) = 0 := by
    simp only [avg, coeff, ← sum_div]
    rw [sum_comm]
    simp [hphase]
  have hout (i : Fin n) (hi : i ∈ ((supp ξ).erase j)ᶜ) :
      avg (merge ξ j i) = avg ξ :=
    (congrArg avg (merge_of_not_mem ξ j i (mem_compl.mp hi))).trans (avg_reindex ξ _)
  rw [← sum_add_sum_compl ((supp ξ).erase j)] at hsum
  simp only [sum_congr rfl hout, sum_const, nsmul_eq_mul, card_compl, Fintype.card_fin,
    card_erase_of_mem hj] at hsum
  have hcard : n - ((supp ξ).card - 1) = n + 1 - (supp ξ).card := by
    have := card_pos.mpr ⟨j, hj⟩
    omega
  rw [hcard] at hsum
  exact eq_neg_of_add_eq_zero_right hsum

section Sparse

omit [NeZero n] in
lemma supp_merge {ι : Type*} [Fintype ι] [DecidableEq ι] (ξ : ι → ZMod n) {i j : ι}
    (hi : i ∈ (supp ξ).erase j) :
    supp (merge ξ j i) =
      if ξ i + ξ j = 0 then ((supp ξ).erase j).erase i else (supp ξ).erase j := by
  obtain ⟨hij, hi⟩ := mem_erase.mp hi
  ext k
  by_cases h : ξ i + ξ j = 0 <;> simp only [h, if_true, if_false]
  all_goals
    by_cases hj : k = j
    · subst k
      simp [merge, atom, hij.symm]
    by_cases hk : k = i
    · subst k
      simp [merge, atom, hij, hi, h]
    simp [merge, atom, hj, hk]

omit [NeZero n] in
lemma neg_ne_of_odd (hn : Odd n) {a : ZMod n} (ha : a ≠ 0) : -a ≠ a := by
  intro he
  have hunit : IsUnit (2 : ZMod n) := (ZMod.isUnit_iff_coprime 2 n).mpr hn.coprime_two_right.symm
  apply ha (hunit.mul_left_cancel (b := a) (c := 0) ?_)
  rw [mul_zero, two_mul, ← neg_eq_iff_add_eq_zero]
  exact he

omit [NeZero n] in
lemma count_opposite_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (ξ : ι → ZMod n) {j : ι}
    (hj : ξ j ≠ 0) (hnj : -ξ j ≠ ξ j) :
    ((supp ξ).erase j).filter (fun i ↦ ξ i + ξ j = 0) =
      univ.filter (fun i ↦ ξ i = -ξ j) := by
  ext i
  simp only [mem_filter, mem_erase, mem_univ, true_and,
    ← eq_neg_iff_add_eq_zero]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨fun he ↦ hnj (he ▸ h.symm),
    by rw [mem_supp, h]; exact neg_ne_zero.mpr hj⟩, h⟩⟩

omit [NeZero n] in
lemma some_few_opposites (hn : Odd n) (ξ : Fin n → ZMod n) (h : (supp ξ).Nonempty) :
    ∃ j ∈ supp ξ, 2 * #(((supp ξ).erase j).filter fun i ↦ ξ i + ξ j = 0) ≤ #(supp ξ) := by
  obtain ⟨j, hj⟩ := h
  let t : Finset (Fin n) := univ.filter (fun i ↦ ξ i = -ξ j)
  let u : Finset (Fin n) := univ.filter (fun i ↦ ξ i = ξ j)
  have hj0 := mem_supp.mp hj
  have hjneg := neg_ne_of_odd hn hj0
  have hjcount : (((supp ξ).erase j).filter fun i ↦ ξ i + ξ j = 0) = t :=
    count_opposite_eq ξ hj0 hjneg
  by_cases hsmall : 2 * #t ≤ #(supp ξ)
  · exact ⟨j, hj, hjcount ▸ hsmall⟩
  have hpos : t.Nonempty := card_pos.mp (by omega)
  obtain ⟨i, hi⟩ := hpos
  have hi' : ξ i = -ξ j := (mem_filter.mp hi).2
  have hi0 : ξ i ≠ 0 := by rw [hi']; exact neg_ne_zero.mpr hj0
  have hicount : (((supp ξ).erase i).filter fun k ↦ ξ k + ξ i = 0) = u := by
    rw [count_opposite_eq ξ hi0 (neg_ne_of_odd hn hi0), hi', neg_neg]
  have hdisj : Disjoint t u := disjoint_left.mpr fun k hk hk' ↦
    hjneg (((mem_filter.mp hk).2).symm.trans ((mem_filter.mp hk').2))
  have hs : t ∪ u ⊆ supp ξ := by
    intro k hk
    rw [mem_supp]
    rcases mem_union.mp hk with hk | hk
    · rw [(mem_filter.mp hk).2]; exact neg_ne_zero.mpr hj0
    · rw [(mem_filter.mp hk).2]; exact hj0
  have hcs := card_le_card hs
  rw [card_union_of_disjoint hdisj] at hcs
  exact ⟨i, mem_supp.mpr hi0, by rw [hicount]; omega⟩

lemma avg_single (ξ : Fin n → ZMod n) (hm : #(supp ξ) = 1) : avg ξ = 0 := by
  obtain ⟨j, hj⟩ := card_pos.mp (show 0 < #(supp ξ) by omega)
  have ht : (supp ξ).erase j = ∅ := card_eq_zero.mp (by rw [card_erase_of_mem hj, hm])
  have h := merge_recursion ξ hj
  rw [ht, sum_empty, neg_zero, hm, Nat.add_sub_cancel] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast NeZero.ne n)

lemma avg_sparse_bound_step (hn : Odd n) (ξ : Fin n → ZMod n) {m : ℕ}
    (hm : #(supp ξ) = m + 2) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (low₁ : ∀ η : Fin n → ZMod n, #(supp η) = m + 1 → ‖avg η‖ ≤ A)
    (low₂ : ∀ η : Fin n → ZMod n, #(supp η) = m → ‖avg η‖ ≤ B) :
    ((n + 1 - (m + 2) : ℕ) : ℝ) * ‖avg ξ‖ ≤ (m + 1 : ℕ) * A + ((m + 2 : ℕ) : ℝ) / 2 * B := by
  obtain ⟨j, hj, hcount⟩ := some_few_opposites hn ξ (card_pos.mp (by omega))
  let s := (supp ξ).erase j
  let z := s.filter (fun i ↦ ξ i + ξ j = 0)
  have hs : #s = m + 1 := by simp [s, card_erase_of_mem hj, hm]
  have hc : (2 : ℝ) * #z ≤ (m + 2 : ℕ) := by
    exact_mod_cast (show 2 * #z ≤ m + 2 by simpa [z, s, hm] using hcount)
  have hd (i : Fin n) (hi : i ∈ s) :
      ‖avg (merge ξ j i)‖ ≤ A + if ξ i + ξ j = 0 then B else 0 := by
    have hη := supp_merge ξ hi
    split_ifs with he
    · rw [if_pos he] at hη
      have hηc := congrArg card hη
      rw [card_erase_of_mem hi, hs] at hηc
      exact (low₂ _ hηc).trans (le_add_of_nonneg_left hA)
    · rw [if_neg he] at hη
      simpa using low₁ _ ((congrArg card hη).trans hs)
  have hRec := congrArg norm (merge_recursion ξ hj)
  rw [norm_mul, norm_neg, Complex.norm_natCast, hm] at hRec
  rw [hRec]
  calc
    _ ≤ ∑ i ∈ s, ‖avg (merge ξ j i)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, (A + if ξ i + ξ j = 0 then B else 0) := sum_le_sum hd
    _ = (m + 1 : ℕ) * A + (#z : ℝ) * B := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, hs]
      simp [z, nsmul_eq_mul]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right (show (#z : ℝ) ≤ _ by linarith) hB) _

end Sparse

section SquareMass

open Polynomial

noncomputable def squarePoly (n : ℕ) [NeZero n] : ℂ[X] :=
  ∑ ξ : Fin n → ZMod n, C (↑(‖avg ξ‖ ^ 2) : ℂ) * X ^ (supp ξ).card

noncomputable def squareMass (n : ℕ) [NeZero n] (m : ℕ) : ℝ :=
  ∑ ξ ∈ univ.filter (fun ξ : Fin n → ZMod n ↦ (supp ξ).card = m), ‖avg ξ‖ ^ 2

lemma squarePoly_coeff (m : ℕ) :
    (squarePoly n).coeff m = (squareMass n m : ℂ) := by
  simp only [squarePoly, squareMass, sum_filter, Complex.ofReal_sum, finsetSum_coeff,
    coeff_C_mul, coeff_X_pow]
  refine sum_congr rfl fun ξ _ ↦ ?_
  by_cases h : #(supp ξ) = m
  · simp [h]
  · simp [h, Ne.symm h]

lemma avg_sq_expand (ξ : Fin n → ZMod n) :
    (↑(‖avg ξ‖ ^ 2) : ℂ) =
      ((n.factorial : ℂ)⁻¹)^2 * ∑ π : Fin n ≃ ZMod n, ∑ τ : Fin n ≃ ZMod n,
        phase ξ (fun i ↦ π i - τ i) := by
  rw [Complex.sq_norm, ← Complex.mul_conj]
  change avg ξ * star (avg ξ) = _
  rw [← avg_neg]
  have h : (∑ π : Fin n ≃ ZMod n, ∑ τ : Fin n ≃ ZMod n,
        phase ξ (fun i ↦ π i - τ i)) = coeff ξ * coeff (-ξ) := by
    simp only [coeff]
    rw [sum_mul]
    refine sum_congr rfl fun π _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun τ _ ↦ phase_sub_right ξ π τ
  rw [h]
  unfold avg
  ring

omit [NeZero n] in
lemma support_monomial (ξ : Fin n → ZMod n) :
    (∏ i, if ξ i = 0 then (1 : ℂ[X]) else X) = X ^ (supp ξ).card := by
  rw [supp, ← prod_const, prod_filter]
  refine prod_congr rfl fun i _ ↦ ?_
  by_cases h : ξ i = 0 <;> simp [h]

lemma weighted_orthogonal (x y : Fin n → ZMod n) :
    (∑ ξ : Fin n → ZMod n, C (phase ξ (x - y)) * X ^ (supp ξ).card) =
      ∏ i, ((1 - X : ℂ[X]) + if x i = y i then C (n : ℂ) * X else 0) := by
  simp only [← support_monomial, phase, Pi.sub_apply, map_prod, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin n) (a : ZMod n) ↦
    C (ZMod.stdAddChar (a * (x i - y i))) * (if a = 0 then 1 else X))]
  refine prod_congr rfl fun i _ ↦ ?_
  let f : ZMod n → ℂ[X] := fun a ↦ C (ZMod.stdAddChar (a * (x i - y i))) * X
  have h :
      (∑ a : ZMod n, C (ZMod.stdAddChar (a * (x i - y i))) * (if a = 0 then 1 else X)) =
        1 - X + ∑ a, f a := by
    rw [← sum_erase_add univ _ (mem_univ (0 : ZMod n)),
      ← sum_erase_add univ f (mem_univ (0 : ZMod n))]
    have hs :
        (∑ a ∈ univ.erase (0 : ZMod n),
          C (ZMod.stdAddChar (a * (x i - y i))) * (if a = 0 then 1 else X)) =
          ∑ a ∈ univ.erase 0, f a := by
      refine sum_congr rfl fun a ha ↦ ?_
      simp [f, (mem_erase.mp ha).1]
    have hf0 : f 0 = X := by simp [f]
    rw [hs, hf0]
    simp only [zero_mul, AddChar.map_zero_eq_one, map_one, one_mul, if_true, eq_self]
    ring
  rw [h]
  simp only [f, ← sum_mul, ← map_sum, orthogonal, sub_eq_zero]
  split_ifs <;> simp

lemma sum_agree {R : Type*} [Semiring R] (σ : Fin n ≃ ZMod n) (s : Finset (Fin n)) (z : R) :
    (∑ π : Fin n ≃ ZMod n, if ∀ i ∈ s, π i = σ i then z else 0) =
      ((n - s.card).factorial : R) * z := by
  let e := Equiv.equivCongr (Equiv.refl (Fin n)) σ
  rw [← e.sum_comp (fun π : Fin n ≃ ZMod n ↦ if ∀ i ∈ s, π i = σ i then z else 0)]
  have h (π : Equiv.Perm (Fin n)) :
      (∀ i ∈ s, e π i = σ i) ↔ π ∈ permsOfFinset sᶜ := by
    rw [mem_perms_of_finset_iff]
    have he (i : Fin n) : e π i = σ (π i) := rfl
    simp only [he, σ.injective.eq_iff, mem_compl]
    exact ⟨fun h i hi hs ↦ hi (h i hs), fun h i hi ↦ not_not.mp fun he ↦ h he hi⟩
  simp only [h, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
    nsmul_eq_mul, card_perms_of_finset, card_compl, Fintype.card_fin]

noncomputable def squareTerm (n k : ℕ) : ℂ[X] :=
  C ((n : ℂ)^k / (k.factorial : ℂ)) * X^k * (1-X)^(n-k)

-- The fixed-point expansion is the finite version of sparseval
-- (Eberhard, Manners and Mrazović, arXiv:1510.05987, Section 5).
lemma fixed_subset_poly (σ : Fin n ≃ ZMod n) :
    (∑ π : Fin n ≃ ZMod n, ∏ i,
       ((1 - X : ℂ[X]) + if π i = σ i then C (n : ℂ) * X else 0)) =
        C (n.factorial : ℂ) * ∑ k ∈ range (n + 1), squareTerm n k := by
  let Y : ℂ[X] := 1 - X
  let Z : ℂ[X] := C (n : ℂ) * X
  have hprod (π : Fin n ≃ ZMod n) (s : Finset (Fin n)) :
      (∏ i ∈ s, if π i = σ i then Z else 0) =
        if ∀ i ∈ s, π i = σ i then Z^s.card else 0 := by
    split_ifs with h
    · exact (prod_congr rfl fun i hi ↦ if_pos (h i hi)).trans (prod_const Z)
    · push Not at h
      obtain ⟨i, hi, hne⟩ := h
      exact prod_eq_zero hi (if_neg hne)
  have h₁ :
      (∑ π : Fin n ≃ ZMod n, ∏ i, ((1 - X : ℂ[X]) + if π i = σ i then C (n : ℂ) * X else 0)) =
      ∑ s ∈ (univ : Finset (Fin n)).powerset,
        C (((n - s.card).factorial : ℂ)) * Z^s.card * Y^(n-s.card) := by
    change (∑ π : Fin n ≃ ZMod n, ∏ i, (Y + if π i = σ i then Z else 0)) = _
    simp_rw [add_comm Y, Finset.prod_add, hprod, prod_const,
      card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    rw [sum_comm]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [← sum_mul, sum_agree]
    simp
  rw [h₁, mul_sum]
  rw [← sum_fiberwise_of_maps_to
      (s := (univ : Finset (Fin n)).powerset) (t := range (n + 1)) (g := card)
      (fun s _ ↦ mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ s)))]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  have hs :
      ((univ : Finset (Fin n)).powerset.filter fun s ↦ s.card = k) =
        (univ : Finset (Fin n)).powersetCard k := by
    ext s
    simp
  rw [hs]
  calc
    _ = (n.choose k : ℂ[X]) * (C ((n-k).factorial : ℂ) * Z^k * Y^(n-k)) := by
      have hcard (s : Finset (Fin n)) (hs : s ∈ (univ : Finset (Fin n)).powersetCard k) :
          s.card = k := (mem_powersetCard.mp hs).2
      calc
        _ = ∑ _s ∈ (univ : Finset (Fin n)).powersetCard k,
            C ((n-k).factorial : ℂ) * Z^k * Y^(n-k) :=
          sum_congr rfl fun s hs ↦ by rw [hcard s hs]
        _ = _ := by
          rw [sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]
    _ = _ := by
      have hf : (n.choose k : ℂ) * ((n-k).factorial : ℂ) =
          (n.factorial : ℂ) / (k.factorial : ℂ) := by
        apply (eq_div_iff (by exact_mod_cast Nat.factorial_ne_zero k)).mpr
        exact_mod_cast (show n.choose k * (n-k).factorial * k.factorial = n.factorial from
          by simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Nat.choose_mul_factorial_mul_factorial hkn)
      rw [← Polynomial.C_eq_natCast]
      simp only [squareTerm, Z, Y, mul_pow, ← map_pow]
      calc
        _ = C ((n.choose k : ℂ) * ((n-k).factorial : ℂ) * (n : ℂ)^k) *
            X^k * (1-X)^(n-k) := by simp only [map_mul]; ring
        _ = _ := by
          rw [hf, show (n.factorial : ℂ) / (k.factorial : ℂ) * (n : ℂ)^k =
            (n.factorial : ℂ) * ((n : ℂ)^k / (k.factorial : ℂ)) by ring, map_mul]
          ring

lemma squarePoly_eq :
    squarePoly n = ∑ k ∈ range (n + 1), squareTerm n k := by
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  let A : ℂ[X] := C (((n.factorial : ℂ)⁻¹)^2)
  calc
    squarePoly n = ∑ ξ : Fin n → ZMod n, A * ∑ τ : Fin n ≃ ZMod n,
        ∑ π : Fin n ≃ ZMod n, C (phase ξ (fun i ↦ π i - τ i)) * X ^ (supp ξ).card := by
      unfold squarePoly
      refine sum_congr rfl fun ξ _ ↦ ?_
      simp only [avg_sq_expand, map_mul, map_sum, mul_assoc, sum_mul]
      rw [sum_comm]
    _ = A * ∑ τ : Fin n ≃ ZMod n, ∑ π : Fin n ≃ ZMod n,
        ∑ ξ : Fin n → ZMod n, C (phase ξ (fun i ↦ π i - τ i)) * X ^ (supp ξ).card := by
      rw [← mul_sum, sum_comm]
      congr 1
      refine sum_congr rfl fun τ _ ↦ ?_
      rw [sum_comm]
    _ = _ := by
      simp only [← Pi.sub_def, weighted_orthogonal, fixed_subset_poly, sum_const,
        nsmul_eq_mul, card_univ, card_bij, ← C_eq_natCast, ← mul_assoc, ← map_mul, A]
      rw [show ((n.factorial : ℂ)⁻¹)^2 * (n.factorial : ℂ) * (n.factorial : ℂ) = 1 by
        field_simp, map_one, one_mul]

lemma derivative_one_sub_pow (r : ℕ) :
    (1 - X : ℂ[X]) * derivative ((1 - X : ℂ[X])^r) =
      -C (r : ℂ) * (1 - X : ℂ[X])^r := by
  cases r with
  | zero => simp
  | succ r =>
    rw [derivative_pow_succ, derivative_sub, derivative_one, derivative_X, zero_sub]
    simp only [Nat.cast_succ]
    rw [pow_succ (1-X : ℂ[X]) r]
    ring

lemma squareTerm_deriv_succ {n k : ℕ} (hk : k + 1 ≤ n) :
    (1 - X : ℂ[X])^2 * derivative (squareTerm n (k+1)) =
      C (n : ℂ) * squareTerm n k - C (n : ℂ) * (1-X) * squareTerm n (k+1) := by
  let r := n - (k+1)
  let A := C ((n : ℂ)^(k+1) / ((k+1).factorial : ℂ))
  let B := C ((n : ℂ)^k / (k.factorial : ℂ))
  let N := C (n : ℂ)
  let Y : ℂ[X] := 1 - X
  have hC : A * C (↑(k+1 : ℕ) : ℂ) = N * B := by
    dsimp [A, N, B]
    rw [← map_mul, ← map_mul]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hk : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
    have hf : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    field_simp
  have hN : N = C (↑(k+1 : ℕ) : ℂ) + C (r : ℂ) := by
    rw [← map_add, ← Nat.cast_add]
    exact congrArg (fun j : ℕ ↦ C (j : ℂ)) (by dsimp [r]; omega)
  have hr : n - k = r + 1 := by dsimp [r]; omega
  change Y^2 * derivative (A * X^(k+1) * Y^r) =
    N * (B * X^k * Y^(n-k)) - N * Y * (A * X^(k+1) * Y^r)
  rw [hr, derivative_mul, show derivative (A * X^(k+1)) = A *
      derivative (X^(k+1) : ℂ[X]) by exact derivative_C_mul _ _, derivative_X_pow_succ]
  calc
    _ = A * C (↑(k+1 : ℕ) : ℂ) * X^k * Y^r * Y^2 +
        A * X^(k+1) * Y * (Y * derivative (Y^r)) := by
      simp only [Nat.cast_add, Nat.cast_one]
      ring
    _ = _ := by
      rw [show Y * derivative (Y^r) = -C (r : ℂ) * Y^r from derivative_one_sub_pow r,
        pow_succ Y r]
      simp only [pow_succ X k]
      dsimp only [Y]
      linear_combination ((X : ℂ[X])^k * (1-X)^r * (1-X)) * hC +
        ((X : ℂ[X])^k * (1-X)^r * (1-X) * A * X) * hN

lemma squarePartial_diff (n l : ℕ) (hl : l ≤ n) :
    (1-X : ℂ[X])^2 * derivative (∑ k ∈ range (l+1), squareTerm n k) =
      C (n : ℂ) * X * (∑ k ∈ range (l+1), squareTerm n k) -
        C (n : ℂ) * squareTerm n l := by
  induction l with
  | zero =>
    simp only [sum_range_succ, sum_range_zero, zero_add, squareTerm, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, map_one, mul_one, one_mul, Nat.sub_zero]
    calc
      _ = (1-X) * ((1-X) * derivative ((1-X : ℂ[X])^n)) := by ring
      _ = _ := by rw [derivative_one_sub_pow]; ring
  | succ l ih =>
    rw [sum_range_succ, derivative_add, mul_add, ih (Nat.le_of_succ_le hl),
      squareTerm_deriv_succ hl]
    ring

lemma squarePoly_diff :
    (1-X : ℂ[X])^2 * derivative (squarePoly n) =
      C (n : ℂ) * X * (squarePoly n) -
        C ((n : ℂ) * ((n : ℂ)^n / (n.factorial : ℂ))) * X^n := by
  rw [squarePoly_eq, squarePartial_diff n n le_rfl, squareTerm, Nat.sub_self,
    pow_zero, mul_one, ← mul_assoc, ← map_mul]

lemma squareMass_recurrence {m : ℕ} (hm : m+2 ≤ n) :
    ((m : ℝ)+2) * squareMass n (m+2) =
      (2*((m : ℝ)+1)) * squareMass n (m+1) + ((n : ℝ)-m) * squareMass n m := by
  let F := squarePoly n
  have h := squarePoly_diff (n := n)
  change _ = C (n : ℂ) * X * F - _ at h
  rw [show (1-X : ℂ[X])^2 * derivative F =
    derivative F - C (2 : ℂ) * (X * derivative F) + X * (X * derivative F) by
      norm_num [map_ofNat]; ring, mul_assoc (C (n : ℂ))] at h
  have h' := congrArg (fun p : ℂ[X] ↦ p.coeff (m+1)) h
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_derivative, coeff_X_pow,
    if_neg (show m+1 ≠ n by omega), mul_zero, sub_zero, squarePoly_coeff, F] at h'
  have hx : ((X : ℂ[X]) * derivative F).coeff m = (squareMass n m : ℂ) * (m : ℂ) := by
    cases m with
    | zero => simp
    | succ m =>
      rw [coeff_X_mul, coeff_derivative, squarePoly_coeff, Nat.cast_succ]
  rw [hx] at h'
  have h'' := congrArg Complex.re h'
  norm_num [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
    Nat.cast_add] at h''
  linarith

lemma squareMass_zero : squareMass n 0 = 1 := by
  have hs : univ.filter (fun ξ : Fin n → ZMod n ↦ (supp ξ).card = 0) = {0} := by
    ext ξ
    simp only [mem_filter, mem_univ, true_and, mem_singleton, card_eq_zero]
    constructor
    · intro h
      funext i
      by_contra hi
      have hi' : i ∈ supp ξ := mem_supp.mpr hi
      simp [h] at hi'
    · intro h
      subst ξ
      ext i
      simp
  rw [squareMass, hs, sum_singleton, avg_zero]
  simp

lemma squareMass_one : squareMass n 1 = 0 := by
  unfold squareMass
  apply sum_eq_zero
  intro ξ hξ
  simp [avg_single ξ (mem_filter.mp hξ).2]

end SquareMass

section SparseDecay

noncomputable def binRoot (n m : ℕ) : ℝ := √(n.choose m : ℝ)

lemma binRoot_sq (n m : ℕ) : binRoot n m ^ 2 = n.choose m :=
  Real.sq_sqrt (by positivity)

lemma binRoot_pos {n m : ℕ} (hm : m ≤ n) : 0 < binRoot n m :=
  Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos hm)

lemma binRoot_succ {n k : ℕ} (hk : k ≤ n) :
    ((k : ℝ)+1) * binRoot n (k+1)^2 = ((n : ℝ)-k) * binRoot n k^2 := by
  rw [binRoot_sq, binRoot_sq]
  have h := congrArg (fun t : ℕ ↦ (t : ℝ)) (Nat.choose_succ_right_eq n k)
  push_cast [Nat.cast_sub hk] at h
  simpa only [mul_comm] using h

lemma sparse_ratios {k N a b c : ℝ} (hk : 0 ≤ k) (hN : 4096*(k+2) ≤ N + k)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h₁ : (k+1)*b^2 = N*a^2) (h₂ : (k+2)*c^2 = (N-1)*b^2) :
    32*b ≤ c ∧ N*a ≤ (k+2)*c ∧
      (k+1)*c ≤ ((N-1)*b)/32 ∧ (k+2)/2*c ≤ (23/32)*((N-1)*a) := by
  have hN1 : 0 < N-1 := by linarith
  have hK1 : 0 < k+1 := by positivity
  have hK2 : 0 < k+2 := by positivity
  have h32 : 32*b ≤ c := by
    apply le_of_sq_le_sq _ hc.le
    apply le_of_mul_le_mul_left _ hK2
    calc
      (k+2)*(32*b)^2 = (1024*(k+2))*b^2 := by ring
      _ ≤ (N-1)*b^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg b)
      _ = (k+2)*c^2 := h₂.symm
  have hp : (k+1)*((k+2)*c^2) = (N-1)*(N*a^2) := by
    rw [h₂, mul_left_comm, h₁]
  refine ⟨h32, ?_, ?_, ?_⟩
  · apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_left _ hK1
    calc
      (k+1)*(N*a)^2 = (N*(k+1))*(N*a^2) := by ring
      _ ≤ ((k+2)*(N-1))*(N*a^2) :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hN,hk]) (mul_nonneg (by linarith) (sq_nonneg a))
      _ = (k+1)*((k+2)*c)^2 := by linear_combination -(k+2)*hp
  · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 32)).mpr
    apply le_of_mul_le_mul_right _ hb
    calc
      ((k+1)*c*32)*b = (k+1)*c*(32*b) := by ring
      _ ≤ (k+1)*c*c := mul_le_mul_of_nonneg_left h32 (by positivity)
      _ ≤ (k+2)*c^2 := by simpa [pow_two, mul_assoc] using
        mul_le_mul_of_nonneg_right (show k+1 ≤ k+2 by linarith) (sq_nonneg c)
      _ = (N-1)*b*b := by rw [h₂]; ring
  · have hR : (k+2)*N/4 ≤ (23/32)^2*((k+1)*(N-1)) := calc
      _ ≤ (2*(k+1))*N/4 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (by norm_num)
      _ ≤ (2*(k+1))*((33/32)*(N-1))/4 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by norm_num)
      _ ≤ _ := by nlinarith only [mul_nonneg hK1.le hN1.le]
    apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_left _ hK1
    calc
      (k+1)*((k+2)/2*c)^2 = ((k+2)*N/4)*((N-1)*a^2) := by
        linear_combination ((k+2)/4)*hp
      _ ≤ (23/32)^2*((k+1)*(N-1))*((N-1)*a^2) :=
        mul_le_mul_of_nonneg_right hR (by positivity)
      _ = (k+1)*((23/32)*((N-1)*a))^2 := by ring

lemma sparse_avg_bound (hn : Odd n) (m : ℕ) (hm : 4096*m ≤ n)
    (ξ : Fin n → ZMod n) (hξ : #(supp ξ) = m) :
    ‖avg ξ‖ ≤ (7/8 : ℝ)^m / binRoot n m := by
  induction m using Nat.twoStepInduction generalizing ξ with
  | zero =>
    simpa [binRoot] using avg_norm_le_one ξ
  | one =>
    rw [avg_single ξ hξ, norm_zero]
    exact div_nonneg (by positivity) (Real.sqrt_nonneg _)
  | more m ih₀ ih₁ =>
    let k : ℝ := m
    let N : ℝ := (n : ℝ) - k
    let a := binRoot n m
    let b := binRoot n (m+1)
    let c := binRoot n (m+2)
    have hmn : m+2 ≤ n := by omega
    have ha : 0 < a := binRoot_pos (by omega)
    have hb : 0 < b := binRoot_pos (by omega)
    have hc : 0 < c := binRoot_pos hmn
    have hk : 0 ≤ k := by dsimp [k]; positivity
    have hN : 4096*(k+2) ≤ N + k := by
      dsimp [N,k]
      rw [sub_add_cancel]
      exact_mod_cast hm
    have hN1 : 0 < N-1 := by linarith
    have h₁ : (k+1)*b^2 = N*a^2 := binRoot_succ (by omega)
    have h₂ : (k+2)*c^2 = (N-1)*b^2 := by
      simpa [k,N,b,c,Nat.cast_add,sub_sub,one_add_one_eq_two,add_assoc] using (binRoot_succ (n:=n) (k:=m+1) (by omega))
    obtain ⟨_, _, r₁, r₂⟩ := sparse_ratios hk hN ha hb hc h₁ h₂
    let q : ℝ := 7 / 8
    have hq : 0 ≤ q := by norm_num [q]
    have hD := avg_sparse_bound_step hn ξ hξ (A := q^(m+1)/b) (B := q^m/a)
      (by positivity) (by positivity) (fun η he ↦ ih₁ (by omega) η he)
      (fun η he ↦ ih₀ (by omega) η he)
    have hcst : (((n+1-(m+2) : ℕ) : ℝ)) = N-1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add]
      simp [N,k]
      ring
    rw [hcst, Nat.cast_add, Nat.cast_add, Nat.cast_one] at hD
    change ‖avg ξ‖ ≤ q^(m+2)/c
    apply (le_div_iff₀ hc).mpr
    apply le_of_mul_le_mul_left _ hN1
    calc
      (N-1)*(‖avg ξ‖*c) = c*((N-1)*‖avg ξ‖) := by ring
      _ ≤ c*((k+1)*(q^(m+1)/b)+(k+2)/2*(q^m/a)) :=
        mul_le_mul_of_nonneg_left hD hc.le
      _ = ((k+1)*c)*(q^(m+1)/b)+((k+2)/2*c)*(q^m/a) := by ring
      _ ≤ (((N-1)*b)/32)*(q^(m+1)/b)+((23/32)*((N-1)*a))*(q^m/a) :=
        add_le_add (mul_le_mul_of_nonneg_right r₁ (by positivity))
          (mul_le_mul_of_nonneg_right r₂ (by positivity))
      _ = (N-1)*(q^(m+1)/32 + (23/32)*q^m) := by field_simp
      _ ≤ (N-1)*q^(m+2) := by
        apply mul_le_mul_of_nonneg_left _ hN1.le
        rw [pow_succ q (m+1), pow_succ q m]
        norm_num [q]
        nlinarith only [pow_nonneg hq m]

lemma sparse_square_bound (m : ℕ) (hm : 4096*m ≤ n) :
    squareMass n m ≤ (9/8 : ℝ)^m * binRoot n m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [squareMass_zero, binRoot]
  | one => rw [squareMass_one]; exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  | more m ih₀ ih₁ =>
    let k : ℝ := m
    let N : ℝ := (n : ℝ) - k
    let a := binRoot n m
    let b := binRoot n (m+1)
    let c := binRoot n (m+2)
    have hmn : m+2 ≤ n := by omega
    have ha : 0 < a := binRoot_pos (by omega)
    have hb : 0 < b := binRoot_pos (by omega)
    have hc : 0 < c := binRoot_pos hmn
    have hk : 0 ≤ k := by dsimp [k]; positivity
    have hN : 4096*(k+2) ≤ N + k := by
      dsimp [N,k]
      rw [sub_add_cancel]
      exact_mod_cast hm
    have hN0 : 0 ≤ N := by linarith
    have hK2 : 0 < k+2 := by positivity
    have h₁ : (k+1)*b^2 = N*a^2 := binRoot_succ (by omega)
    have h₂ : (k+2)*c^2 = (N-1)*b^2 := by
      simpa [k,N,b,c,Nat.cast_add,sub_sub,one_add_one_eq_two,add_assoc] using (binRoot_succ (n:=n) (k:=m+1) (by omega))
    obtain ⟨r₁, r₂, _, _⟩ := sparse_ratios hk hN ha hb hc h₁ h₂
    let q : ℝ := 9 / 8
    have hq : 0 ≤ q := by norm_num [q]
    change squareMass n (m+2) ≤ q^(m+2)*c
    apply le_of_mul_le_mul_left _ hK2
    calc
      (k+2)*squareMass n (m+2) =
          2*(k+1)*squareMass n (m+1)+N*squareMass n m := squareMass_recurrence hmn
      _ ≤ 2*(k+1)*(q^(m+1)*b)+N*(q^m*a) :=
        add_le_add (mul_le_mul_of_nonneg_left (ih₁ (by omega)) (by positivity))
          (mul_le_mul_of_nonneg_left (ih₀ (by omega)) hN0)
      _ ≤ ((k+2)*c)*(q^(m+1)/16+q^m) := by
        have hb' : 2*(k+1)*b ≤ (k+2)*c/16 := by
          calc
            _ ≤ 2*(k+2)*b := mul_le_mul_of_nonneg_right (by linarith) hb.le
            _ = (k+2)/16*(32*b) := by ring
            _ ≤ (k+2)/16*c := mul_le_mul_of_nonneg_left r₁ (by positivity)
            _ = _ := by ring
        nlinarith only [mul_le_mul_of_nonneg_right hb' (pow_nonneg hq (m+1)),
          mul_le_mul_of_nonneg_right r₂ (pow_nonneg hq m)]
      _ ≤ (k+2)*(q^(m+2)*c) := by
        rw [show (k+2)*(q^(m+2)*c) = ((k+2)*c)*q^(m+2) by ring]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [pow_succ q (m+1), pow_succ q m]
        norm_num [q]
        nlinarith only [pow_nonneg hq m]

lemma sparse_cube_bound (hn : Odd n) {m : ℕ} (hm : 4096*m ≤ n) :
    (∑ ξ ∈ univ.filter (fun ξ : Fin n → ZMod n ↦ (supp ξ).card = m), ‖avg ξ‖ ^ 3) ≤
      (63/64 : ℝ)^m := by
  have hB : 0 < binRoot n m := binRoot_pos (by omega)
  have hq : 0 ≤ (7/8 : ℝ)^m / binRoot n m := by positivity
  calc
    _ ≤ ∑ ξ ∈ univ.filter (fun ξ : Fin n → ZMod n ↦ (supp ξ).card = m),
        ((7/8 : ℝ)^m / binRoot n m) * ‖avg ξ‖^2 := by
      refine sum_le_sum fun ξ hξ ↦ ?_
      simpa [pow_succ, mul_comm] using mul_le_mul_of_nonneg_right
        (sparse_avg_bound hn m hm ξ (mem_filter.mp hξ).2) (sq_nonneg ‖avg ξ‖)
    _ = ((7/8 : ℝ)^m / binRoot n m) * squareMass n m := by rw [squareMass, mul_sum]
    _ ≤ ((7/8 : ℝ)^m / binRoot n m) * ((9/8 : ℝ)^m * binRoot n m) :=
      mul_le_mul_of_nonneg_left (sparse_square_bound m hm) hq
    _ = (63/64 : ℝ)^m := by rw [show (63/64 : ℝ) = (7/8)*(9/8) by norm_num, mul_pow]; field_simp

end SparseDecay

section Profiles

variable {ι κ β : Type*} [Fintype ι] [Fintype κ] [Fintype β]

noncomputable def profile (g : ι → β) (b : β) : ℕ :=
  #(univ.filter fun i ↦ g i = b)

omit [Fintype β] in
lemma profile_card (g : ι → β) (b : β) [Fintype {i // g i = b}] :
    profile g b = Fintype.card {i // g i = b} := (Fintype.card_subtype _).symm

lemma sum_profile (g : ι → β) : (∑ b, profile g b) = Fintype.card ι := by
  exact (card_eq_sum_card_fiberwise (f:=g) (s:=univ) (t:=univ) (by simp)).symm

omit [Fintype β] in
lemma profile_le (g : ι → β) (b : β) : profile g b ≤ Fintype.card ι := card_le_univ _

omit [Fintype β] in
lemma profile_reindex (g : ι → β) (e : κ ≃ ι) : profile (g ∘ e) = profile g := by
  funext b
  rw [profile_card, profile_card]
  exact Fintype.card_congr (e.subtypeEquiv fun _ ↦ Iff.rfl)

lemma prod_profile {R : Type*} [CommMonoid R] (g : ι → β) (z : β → R) :
    (∏ i, z (g i)) = ∏ b, z b ^ profile g b := by
  rw [← Finset.prod_fiberwise' univ g z]
  simp [profile, prod_const]

variable [DecidableEq ι] [DecidableEq κ] [DecidableEq β]

noncomputable def profileClass (ι : Type*) [Fintype ι] (a : β → ℕ) : Finset (ι → β) :=
  univ.filter fun v ↦ profile v = a

omit [DecidableEq ι] [DecidableEq β] in
@[simp] lemma mem_profileClass {a : β → ℕ} {v : ι → β} :
    v ∈ profileClass ι a ↔ profile v = a := by simp [profileClass]

-- A bijection preserving the colors is a product of bijections on fibers.
def fiberBijections (v : ι → β) (w : κ → β) :
    {e : ι ≃ κ // ∀ i, w (e i) = v i} ≃ (∀ b : β, {i // v i = b} ≃ {j // w j = b}) where
  toFun e b :=
    { toFun := fun i ↦ ⟨e.1 i, (e.2 i).trans i.2⟩
      invFun := fun j ↦ ⟨e.1.symm j, by rw [← e.2, e.1.apply_symm_apply]; exact j.2⟩
      left_inv := fun i ↦ Subtype.ext (e.1.symm_apply_apply i)
      right_inv := fun j ↦ Subtype.ext (e.1.apply_symm_apply j) }
  invFun s :=
    ⟨(Equiv.sigmaFiberEquiv v).symm.trans
        ((Equiv.sigmaCongrRight s).trans (Equiv.sigmaFiberEquiv w)),
      fun i ↦ (s (v i) ⟨i, rfl⟩).2⟩
  left_inv e := Subtype.ext (Equiv.ext fun i ↦ rfl)
  right_inv s := by
    funext b
    apply Equiv.ext
    intro i
    obtain ⟨i, rfl⟩ := i
    rfl

noncomputable def profileEquiv (v : ι → β) (w : κ → β) (h : profile v = profile w) :
    {e : ι ≃ κ // ∀ i, w (e i) = v i} :=
  (fiberBijections v w).symm fun b ↦ Fintype.equivOfCardEq (by
    rw [← profile_card v b, ← profile_card w b, h])

lemma avg_eq_of_profile_eq {v w : Fin n → ZMod n} (h : profile v = profile w) :
    avg v = avg w := by
  let e := profileEquiv v w h
  have he : w ∘ e.1 = v := funext e.2
  rw [← he, avg_reindex]

lemma card_push_fiber (v : ι → β) (w : κ → β) (h : profile w = profile v) :
    #{e : ι ≃ κ | v ∘ e.symm = w} = ∏ b, (profile v b).factorial := by
  let E : {e : ι ≃ κ // v ∘ e.symm = w} ≃ {e : ι ≃ κ // ∀ i, w (e i) = v i} :=
    Equiv.subtypeEquivRight fun e ↦ ⟨fun hw i ↦ by simpa using (congrFun hw (e i)).symm,
      fun he ↦ by funext j; simpa using (he (e.symm j)).symm⟩
  rw [← Fintype.card_subtype, Fintype.card_congr E, Fintype.card_congr (fiberBijections v w),
    Fintype.card_pi]
  exact prod_congr rfl fun b _ ↦ by
    let g := Fintype.equivOfCardEq
      (show Fintype.card {i // v i = b} = Fintype.card {j // w j = b} by
        rw [← profile_card v b, ← profile_card w b, h])
    rw [Fintype.card_equiv g, ← profile_card v b]

lemma sum_push_profile {R : Type*} [Semiring R] (v : ι → β) (f : (κ → β) → R) :
    (∑ e : ι ≃ κ, f (v ∘ e.symm)) =
      ((∏ b, (profile v b).factorial : ℕ) : R) * ∑ w ∈ profileClass κ (profile v), f w := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := fun e : ι ≃ κ ↦ v ∘ e.symm)
    (t := profileClass κ (profile v)) (fun e _ ↦ mem_profileClass.mpr (profile_reindex v e.symm)),
    mul_sum]
  refine sum_congr rfl fun w hw ↦ ?_
  calc
    _ = ∑ e ∈ univ.filter (fun e : ι ≃ κ ↦ v ∘ e.symm = w), f w :=
      sum_congr rfl fun e he ↦ congrArg f (mem_filter.mp he).2
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_push_fiber v w (mem_profileClass.mp hw)]

lemma profileClass_factorial (v : ι → β) (e : ι ≃ κ) :
    (∏ b, (profile v b).factorial) * #(profileClass κ (profile v)) = (Fintype.card ι).factorial := by
  simpa [Fintype.card_equiv e] using (sum_push_profile v (fun _ : κ → β ↦ (1 : ℕ))).symm

noncomputable def profiles (ι β : Type*) [Fintype ι] [Fintype β] [DecidableEq ι] : Finset (β → ℕ) :=
  (univ : Finset (ι → β)).image profile

omit [DecidableEq β] in
lemma sum_by_profile {R : Type*} [AddCommMonoid R] (f : (ι → β) → R) :
    (∑ v, f v) = ∑ a ∈ profiles ι β, ∑ v ∈ profileClass ι a, f v := by
  symm
  calc
    _ = ∑ a ∈ profiles ι β, ∑ v ∈ (univ : Finset (ι → β)).filter (fun v ↦ profile v = a), f v := by
      refine sum_congr rfl fun a _ ↦ sum_congr ?_ (fun _ _ ↦ rfl)
      ext v
      simp
    _ = _ := sum_fiberwise_of_maps_to (g := profile)
      (fun v _ ↦ mem_image_of_mem profile (mem_univ v)) f

lemma sum_coeff_profile (ξ : Fin n → ZMod n) :
    (∑ v ∈ profileClass (ZMod n) (profile ξ), phase v id) =
      (#(profileClass (ZMod n) (profile ξ)) : ℂ) * avg ξ := by
  have h : coeff ξ = ((∏ b, (profile ξ b).factorial : ℕ) : ℂ) *
      ∑ v ∈ profileClass (ZMod n) (profile ξ), phase v id := by
    rw [← sum_push_profile ξ (fun v : ZMod n → ZMod n ↦ phase v id)]
    unfold coeff
    refine sum_congr rfl fun e _ ↦ ?_
    change (∏ i, ZMod.stdAddChar (ξ i * e i)) =
      ∏ x : ZMod n, ZMod.stdAddChar (ξ (e.symm x) * x)
    calc
      _ = ∏ i, ZMod.stdAddChar (ξ (e.symm (e i)) * e i) :=
        prod_congr rfl fun i _ ↦ by rw [e.symm_apply_apply]
      _ = _ := e.prod_comp (fun x ↦ ZMod.stdAddChar (ξ (e.symm x) * x))
  let D : ℕ := ∏ b, (profile ξ b).factorial
  let O := #(profileClass (ZMod n) (profile ξ))
  have hN : D * O = n.factorial := by
    simpa only [Fintype.card_fin] using profileClass_factorial ξ (ZMod.finEquiv n)
  have hN' : (D : ℂ) * (O : ℂ) = (n.factorial : ℂ) := by exact_mod_cast hN
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  change _ = (O : ℂ) * (coeff ξ / (n.factorial : ℂ))
  rw [h]
  change _ = (O : ℂ) * ((D : ℂ) * _ / (n.factorial : ℂ))
  rw [mul_div_assoc, ← mul_assoc, mul_comm (O : ℂ), hN']
  field_simp

end Profiles

section Torus

noncomputable def fourierLinear (z : ZMod n → ℂ) (x : ZMod n) : ℂ :=
  ∑ b, z b * ZMod.stdAddChar (b*x)

lemma cast_norm_sq (z : ℂ) : (↑(‖z‖^2) : ℂ) = z * (starRingEnd ℂ) z := by
  rw [Complex.sq_norm, Complex.mul_conj]

lemma char_pair (a b x : ZMod n) :
    ZMod.stdAddChar (a*x) * (starRingEnd ℂ) (ZMod.stdAddChar (b*x)) =
      ZMod.stdAddChar ((a-b)*x) := by
  have h : (starRingEnd ℂ) (ZMod.stdAddChar (b*x)) = ZMod.stdAddChar (-(b*x)) := by
    change star _ = _
    simpa only [neg_neg] using char_conj (-(b*x))
  rw [h, ← AddChar.map_add_eq_mul]
  congr 1
  ring

lemma fourierLinear_parseval (z : ZMod n → ℂ) :
    (∑ x, ‖fourierLinear z x‖^2) = (n : ℝ) * ∑ b, ‖z b‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_natCast, cast_norm_sq]
  calc
    _ = ∑ x : ZMod n, ∑ a : ZMod n, ∑ b : ZMod n,
        (z a * (starRingEnd ℂ) (z b)) * ZMod.stdAddChar ((a-b)*x) := by
      refine sum_congr rfl fun x _ ↦ ?_
      rw [fourierLinear, map_sum, sum_mul]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun b _ ↦ ?_
      rw [map_mul (starRingEnd ℂ) (z b), ← char_pair]
      ring
    _ = ∑ a : ZMod n, ∑ b : ZMod n, ∑ x : ZMod n,
        (z a * (starRingEnd ℂ) (z b)) * ZMod.stdAddChar ((a-b)*x) := by
      rw [sum_comm]
      exact sum_congr rfl fun a _ ↦ sum_comm
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun a _ ↦ ?_
      simp_rw [← mul_sum, mul_comm (_ - _), orthogonal, sub_eq_zero]
      rw [sum_eq_single a]
      · simp [mul_comm]
      · intro b _ hb
        simp [Ne.symm hb]
      · simp

lemma fourierLinear_product_bound (z : ZMod n → ℂ) (hz : ∑ b, ‖z b‖^2 = 1) :
    ‖∏ x, fourierLinear z x‖ ≤ 1 := by
  have hn : (0:ℝ) < n := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hmean := Real.geom_mean_le_arith_mean (univ : Finset (ZMod n))
    (fun _ ↦ (1:ℝ)) (fun x ↦ ‖fourierLinear z x‖^2)
    (by simp) (by simpa [ZMod.card] using hn) (by intros; positivity)
  have h : (∏ x, ‖fourierLinear z x‖^2) ^ (n:ℝ)⁻¹ ≤ 1 := by
    simpa [ZMod.card, fourierLinear_parseval, hz, hn.ne'] using hmean
  have hm := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h hn.le
  rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hn.ne', Real.rpow_one,
    Real.one_rpow] at hm
  rw [norm_prod]
  apply le_of_sq_le_sq _ zero_le_one
  rwa [← prod_pow, one_pow]

lemma sum_phase_right {p : ℕ} [NeZero p] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ZMod p) :
    (∑ t : ι → ZMod p, phase a t) = if a = 0 then (p:ℂ)^(Fintype.card ι) else 0 := by
  unfold phase
  rw [← Fintype.prod_sum (fun i (x : ZMod p) ↦ ZMod.stdAddChar (a i*x))]
  simp_rw [mul_comm (a _), orthogonal]
  split_ifs with h
  · simp [h]
  · obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra! h'
      exact h (funext h')
    exact prod_eq_zero (mem_univ i) (if_neg hi)

noncomputable def profileProbability (n : ℕ) (a : ZMod n → ℕ) [NeZero n] : ℝ :=
  ∏ b, ((a b : ℝ)/n) ^ a b

lemma profileProbability_pos (a : ZMod n → ℕ) : 0 < profileProbability n a := by
  unfold profileProbability
  apply prod_pos
  intro b _
  by_cases h : a b = 0
  · simp [h]
  · apply pow_pos
    exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero h)
      (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n))

lemma cardProfile_fin_zmod (a : ZMod n → ℕ) :
    #(profileClass (Fin n) a) = #(profileClass (ZMod n) a) := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  apply Fintype.card_congr
  apply (Equiv.arrowCongr (ZMod.finEquiv n) (Equiv.refl (ZMod n))).subtypeEquiv
  intro v
  simp only [mem_profileClass]
  change profile v = a ↔ profile (v ∘ (ZMod.finEquiv n).toEquiv.symm) = a
  rw [profile_reindex]


-- A finite roots-of-unity replacement for the coefficient extraction
-- in Eberhard, Manners and Mrazović, arXiv:1510.05987, Section 4.
lemma norm_avg_profile (ξ : Fin n → ZMod n) :
    (#(profileClass (Fin n) (profile ξ)) : ℝ) * ‖avg ξ‖ *
      √(profileProbability n (profile ξ)) ≤ 1 := by
  let a := profile ξ
  let r : ZMod n → ℝ := fun b ↦ √((a b : ℝ)/n)
  let q := n + 1
  have : NeZero q := ⟨Nat.succ_ne_zero n⟩
  let w : (ZMod n → ZMod q) → ZMod n → ℂ :=
    fun t b ↦ (r b : ℂ) * ZMod.stdAddChar (t b)
  let A : ZMod n → ZMod q := fun b ↦ (a b : ZMod q)
  let R : (ZMod n → ℕ) → ℂ := fun d ↦ ∏ b, (r b : ℂ)^d b
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hw (t : ZMod n → ZMod q) : ∑ b, ‖w t b‖^2 = 1 := by
    have hr (b : ZMod n) : (r b)^2 = (a b : ℝ)/n := Real.sq_sqrt (by positivity)
    have hnonneg (b : ZMod n) : 0 ≤ r b := Real.sqrt_nonneg _
    simp only [w, norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hnonneg _), hr]
    rw [← sum_div, ← Nat.cast_sum]
    have ha : ∑ b, a b = n := by simpa only [Fintype.card_fin] using sum_profile ξ
    rw [ha, div_self hn]
  have hprod (t : ZMod n → ZMod q) :
      (∏ x, fourierLinear (w t) x) =
        ∑ v : ZMod n → ZMod n, R (profile v) * phase (fun b ↦ (profile v b : ZMod q)) t *
          phase v id := by
    simp only [fourierLinear, Fintype.prod_sum, phase, id_eq, w]
    refine sum_congr rfl fun v _ ↦ ?_
    simp only [prod_mul_distrib]
    rw [prod_profile v (fun b ↦ (r b : ℂ)),
      prod_profile v (fun b ↦ ZMod.stdAddChar (t b))]
    simp [R, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  have htest (v : ZMod n → ZMod n) :
      ((fun b ↦ (profile v b : ZMod q)) - A) = 0 ↔ profile v = a := by
    rw [sub_eq_zero]
    constructor
    · intro h
      funext b
      have hb := congrFun h b
      change (profile v b : ZMod q) = (a b : ZMod q) at hb
      have h₁ : profile v b < q := by
        exact Nat.lt_succ_of_le (by simpa [ZMod.card] using profile_le v b)
      have h₂ : a b < q := Nat.lt_succ_of_le (by simpa [a] using profile_le ξ b)
      simpa only [ZMod.val_natCast_of_lt h₁, ZMod.val_natCast_of_lt h₂] using congrArg ZMod.val hb
    · intro h
      rw [h]
  have hsum :
      (∑ t : ZMod n → ZMod q, (∏ x, fourierLinear (w t) x) * phase (-A) t) =
        (q:ℂ)^n * R a * (#(profileClass (ZMod n) a) : ℂ) * avg ξ := by
    simp_rw [hprod, sum_mul]
    rw [sum_comm]
    calc
      _ = ∑ v : ZMod n → ZMod n, (R (profile v) * phase v id) *
          ∑ t : ZMod n → ZMod q, phase ((fun b ↦ (profile v b : ZMod q)) - A) t := by
        refine sum_congr rfl fun v _ ↦ ?_
        rw [mul_sum]
        refine sum_congr rfl fun t _ ↦ ?_
        rw [sub_eq_add_neg, phase_add]
        ring
      _ = (q:ℂ)^n * R a * ∑ v ∈ profileClass (ZMod n) a, phase v id := by
        rw [mul_sum, profileClass, sum_filter]
        refine sum_congr (by ext v; simp) fun v _ ↦ ?_
        rw [sum_phase_right (p := q) ((fun b ↦ (profile v b : ZMod q)) - A)]
        simp only [htest v, ZMod.card]
        split_ifs with h
        · rw [h]; ring
        · simp
      _ = _ := by
        rw [sum_coeff_profile]
        ring
  have hr : ‖R a‖ = √(profileProbability n a) := by
    have hsq : ‖R a‖^2 = profileProbability n a := by
      simp only [R, norm_prod, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), r, profileProbability, ← prod_pow]
      refine prod_congr rfl fun b _ ↦ ?_
      rw [← pow_mul, mul_comm _ 2, pow_mul, Real.sq_sqrt (by positivity)]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hbound :
      ‖∑ t : ZMod n → ZMod q, (∏ x, fourierLinear (w t) x) * phase (-A) t‖ ≤ (q:ℝ)^n :=
    calc
      _ ≤ ∑ t : ZMod n → ZMod q, ‖(∏ x, fourierLinear (w t) x) * phase (-A) t‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _ : ZMod n → ZMod q, (1:ℝ) := by
        refine sum_le_sum fun t _ ↦ ?_
        simpa only [norm_mul, norm_phase, mul_one] using fourierLinear_product_bound (w t) (hw t)
      _ = _ := by simp [ZMod.card]
  rw [hsum, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_natCast,
    Complex.norm_natCast, hr] at hbound
  rw [cardProfile_fin_zmod]
  apply le_of_mul_le_mul_left _ (show 0 < (q : ℝ)^n by positivity)
  nlinarith only [hbound]

end Torus

section ProfileWeights

lemma geom_bound {t : ℝ} (ht : 0 ≤ t) (ht₁ : t < 1) (N : ℕ) :
    (∑ k ∈ range N, t^k) ≤ (1-t)⁻¹ := by
  simpa only [Nat.Ico_zero_eq_range, pow_zero, one_div] using
    (geom_sum_Ico_le_of_lt_one (m := 0) (n := N) ht ht₁)

noncomputable def profileSupp (a : ZMod n → ℕ) : Finset (ZMod n) :=
  univ.filter fun b ↦ a b ≠ 0

@[simp] lemma mem_profileSupp {a : ZMod n → ℕ} {b : ZMod n} :
    b ∈ profileSupp a ↔ a b ≠ 0 := by simp [profileSupp]

lemma profile_data {a : ZMod n → ℕ} (ha : a ∈ profiles (Fin n) (ZMod n)) :
    (∑ b, a b) = n ∧ ∀ b, a b ≤ n := by
  obtain ⟨v, _, rfl⟩ := mem_image.mp ha
  constructor
  · simpa only [Fintype.card_fin] using sum_profile v
  · intro b
    simpa only [Fintype.card_fin] using profile_le v b

lemma sum_weights_le_product (T : Finset (ZMod n → ℕ))
    (hT : ∀ a ∈ T, ∀ b, a b ≤ n) (f : ZMod n → ℕ → ℝ)
    (hf : ∀ b k, 0 ≤ f b k) :
    (∑ a ∈ T, ∏ b, f b (a b)) ≤ ∏ b, ∑ k ∈ range (n+1), f b k := by
  rw [Finset.prod_univ_sum]
  apply sum_le_sum_of_subset_of_nonneg
  · intro a ha
    exact Fintype.mem_piFinset.mpr fun b ↦ mem_range.mpr (Nat.lt_succ_of_le (hT a ha b))
  · intros
    exact prod_nonneg fun b _ ↦ hf b _

lemma card_supported_profiles (S : Finset (ZMod n)) {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) :
    (#((profiles (Fin n) (ZMod n)).filter (fun a ↦ profileSupp a ⊆ S)) : ℝ) * t^n
       ≤ ((1-t)⁻¹)^S.card := by
  let T := (profiles (Fin n) (ZMod n)).filter (fun a ↦ profileSupp a ⊆ S)
  let f : ZMod n → ℕ → ℝ := fun b k ↦ if b ∈ S ∨ k = 0 then t^k else 0
  have hT (a : ZMod n → ℕ) (ha : a ∈ T) (b : ZMod n) : a b ≤ n :=
    (profile_data (mem_filter.mp ha).1).2 b
  have hsum : (∑ a ∈ T, ∏ b, f b (a b)) = (#T : ℝ) * t^n := by
    calc
      _ = ∑ _a ∈ T, t^n := by
        refine sum_congr rfl fun a ha ↦ ?_
        have hsup := (mem_filter.mp ha).2
        have hmass := (profile_data (mem_filter.mp ha).1).1
        calc
          _ = ∏ b, t^(a b) := by
            refine prod_congr rfl fun b _ ↦ ?_
            by_cases h : a b = 0
            · simp [f, h]
            · simp [f, hsup (mem_profileSupp.mpr h)]
          _ = _ := by rw [prod_pow_eq_pow_sum, hmass]
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hGeom := geom_bound ht.le ht₁ (n+1)
  have hprod :
      (∏ b : ZMod n, ∑ k ∈ range (n+1), f b k) ≤
        ∏ b : ZMod n, if b ∈ S then (1-t)⁻¹ else 1 := by
    apply prod_le_prod (fun b _ ↦ sum_nonneg fun k _ ↦ by
      by_cases h : b ∈ S ∨ k = 0 <;> simp [f,h, ht.le, pow_nonneg])
    intro b _
    by_cases h : b ∈ S
    · simpa only [f, h, true_or, if_true] using hGeom
    · rw [sum_eq_single 0]
      · simp [f,h]
      · intro k _ hk
        simp [f,h,hk]
      · simp
  calc
    (#T : ℝ) * t^n ≤ _ := hsum.symm.le.trans (sum_weights_le_product T hT f
      (fun b k ↦ by by_cases h : b ∈ S ∨ k = 0 <;> simp [f,h, ht.le, pow_nonneg]))
    _ ≤ _ := hprod
    _ = _ := by rw [← prod_filter, filter_univ_mem, prod_const]

lemma sum_profile_powers {t d : ℝ} (ht : 0 < t) (ht₁ : t < 1) (hd : 0 ≤ d) :
    t^n * (∑ a ∈ profiles (Fin n) (ZMod n), d^(profileSupp a).card) ≤ (1+d/(1-t))^n := by
  let f : ZMod n → ℕ → ℝ := fun _ k ↦ t^k * if k = 0 then 1 else d
  have hF (a : ZMod n → ℕ) (ha : a ∈ profiles (Fin n) (ZMod n)) :
      t^n * d^(profileSupp a).card = ∏ b, f b (a b) := by
    have h1 : t^n = ∏ b : ZMod n, t^(a b) := by rw [prod_pow_eq_pow_sum, (profile_data ha).1]
    have h2 : d^(profileSupp a).card = ∏ b : ZMod n, if a b = 0 then 1 else d := by
      rw [profileSupp, ← prod_const, prod_filter]
      refine prod_congr rfl fun b _ ↦ ?_
      by_cases h : a b=0 <;> simp [h]
    rw [h1,h2,prod_mul_distrib]
  rw [mul_sum, sum_congr rfl hF]
  have hGeom := geom_bound ht.le ht₁ (n+1)
  have hpos (b : ZMod n) (k : ℕ) : 0 ≤ f b k := by
    apply mul_nonneg (pow_nonneg ht.le _)
    split_ifs <;> positivity
  have hinner (b : ZMod n) : (∑ k ∈ range (n+1), f b k) ≤ 1+d/(1-t) := calc
    _ ≤ ∑ k ∈ range (n+1), ((if k = 0 then 1 else 0) + t^k*d) := by
      refine sum_le_sum fun k _ ↦ ?_
      by_cases h : k = 0 <;> simp [f,h,hd]
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, ← sum_filter]
      have h0 : (range (n+1)).filter (fun k ↦ k = 0) = {0} := by ext k; aesop
      rw [h0, sum_singleton, div_eq_mul_inv, mul_comm d]
      exact add_le_add_right (mul_le_mul_of_nonneg_right hGeom hd) _
  calc
    _ ≤ ∏ b : ZMod n, ∑ k ∈ range (n+1), f b k :=
      sum_weights_le_product _ (fun a ha ↦ (profile_data ha).2) f hpos
    _ ≤ ∏ _ : ZMod n, (1+d/(1-t)) :=
      prod_le_prod (fun b _ ↦ sum_nonneg fun k _ ↦ hpos b k) (fun b _ ↦ hinner b)
    _ = _ := by simp [ZMod.card]

lemma factorial_mode (a b : ℕ) :
    (a:ℝ)^b / (b.factorial : ℝ) ≤ (a:ℝ)^a / (a.factorial : ℝ) := by
  let f : ℕ → ℝ := fun k ↦ (a:ℝ)^k / (k.factorial : ℝ)
  have hpos (k : ℕ) : 0 ≤ f k := by dsimp [f]; positivity
  have hstep (k : ℕ) : f (k+1) = f k * ((a:ℝ)/(↑k+1)) := by
    dsimp [f]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    field_simp
  change f b ≤ f a
  rcases le_total b a with h | h
  · have hmono : ∀ j, b ≤ j → j ≤ a → f b ≤ f j := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact fun _ ↦ le_rfl
      | succ j hj ih =>
        intro hja
        refine (ih (by omega)).trans ?_
        rw [hstep]
        apply le_mul_of_one_le_right (hpos j)
        apply (one_le_div (by positivity : (0:ℝ) < ↑j+1)).mpr
        exact_mod_cast hja
    exact hmono a h le_rfl
  · have hanti : ∀ j, a ≤ j → f j ≤ f a := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj ih =>
        refine le_trans ?_ ih
        rw [hstep]
        apply mul_le_of_le_one_right (hpos j)
        apply (div_le_one (by positivity : (0:ℝ) < ↑j+1)).mpr
        exact_mod_cast (show a ≤ j+1 by omega)
    exact hanti b h

noncomputable def profileMass (p : ZMod n → ℝ) (b : ZMod n → ℕ) : ℝ :=
  (#(profileClass (Fin n) b) : ℝ) * ∏ r, p r ^ b r

lemma profileMass_sum (p : ZMod n → ℝ) (hp : ∑ b, p b = 1) :
    (∑ b ∈ profiles (Fin n) (ZMod n), profileMass p b) = 1 := by
  have hprod (v : Fin n → ZMod n) := prod_profile v p
  have h : (∑ v : Fin n → ZMod n, ∏ i, p (v i)) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) b ↦ p b)]
    simp [hp]
  rw [← h, sum_by_profile]
  refine sum_congr rfl fun b _ ↦ ?_
  unfold profileMass
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun v hv ↦ by rw [hprod, mem_profileClass.mp hv]

lemma profileMass_factorial (a b : ZMod n → ℕ) (hb : b ∈ profiles (Fin n) (ZMod n)) :
    profileMass (fun r ↦ (a r : ℝ)/n) b =
      ((n.factorial : ℝ)/(n:ℝ)^n) * ∏ r, (a r : ℝ)^b r / ((b r).factorial : ℝ) := by
  have hmass := (profile_data hb).1
  have hO : (∏ r, ((b r).factorial : ℝ)) * (#(profileClass (Fin n) b) : ℝ) = n.factorial := by
    obtain ⟨v, _, rfl⟩ := mem_image.mp hb
    exact_mod_cast (show (∏ r, (profile v r).factorial) * #(profileClass (Fin n) (profile v)) =
      n.factorial by simpa only [Fintype.card_fin] using profileClass_factorial v (Equiv.refl _))
  have hf : (∏ r, ((b r).factorial : ℝ)) ≠ 0 := by positivity
  have hO' := (eq_div_iff hf).mpr (show _ = _ from (mul_comm _ _).trans hO)
  unfold profileMass
  rw [hO']
  simp only [div_pow, prod_div_distrib, prod_pow_eq_pow_sum, hmass]
  ring

lemma profile_mass_mode (a b : ZMod n → ℕ) (ha : a ∈ profiles (Fin n) (ZMod n))
    (hb : b ∈ profiles (Fin n) (ZMod n)) :
    profileMass (fun r ↦ (a r : ℝ)/n) b ≤ profileMass (fun r ↦ (a r : ℝ)/n) a := by
  rw [profileMass_factorial _ _ hb, profileMass_factorial _ _ ha]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact prod_le_prod (fun _ _ ↦ by positivity) (fun r _ ↦ factorial_mode (a r) (b r))

lemma profileProbability_lower (a : ZMod n → ℕ) (ha : a ∈ profiles (Fin n) (ZMod n))
    {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) :
    t^n * (1-t)^(profileSupp a).card ≤
      (#(profileClass (Fin n) a) : ℝ) * profileProbability n a := by
  let S := profileSupp a
  let T := (profiles (Fin n) (ZMod n)).filter (fun b ↦ profileSupp b ⊆ S)
  let p : ZMod n → ℝ := fun b ↦ (a b : ℝ)/n
  let E := profileMass p a
  have hE : 0 ≤ E := mul_nonneg (by positivity) (profileProbability_pos a).le
  have hp : ∑ b, p b = 1 := by
    dsimp [p]
    rw [← sum_div, ← Nat.cast_sum, (profile_data ha).1, div_self]
    exact_mod_cast NeZero.ne n
  have hT : (∑ b ∈ T, profileMass p b) = 1 := by
    rw [← profileMass_sum p hp]
    dsimp [T]
    rw [sum_filter]
    refine sum_congr rfl fun b hb ↦ ?_
    split_ifs with h
    · rfl
    · have hx : ∃ r ∈ profileSupp b, r ∉ S := by
        by_contra! hx
        exact h hx
      obtain ⟨r, hrb, hra⟩ := hx
      have h₁ : b r ≠ 0 := mem_profileSupp.mp hrb
      have h₂ : a r = 0 := by simpa only [S, mem_profileSupp, not_not] using hra
      have h₃ : p r ^ b r = 0 := by simp [p,h₂, zero_pow h₁]
      have hz : (∏ b', p b' ^ b b') = 0 := prod_eq_zero (mem_univ r) h₃
      simp [profileMass, hz]
  have hC : 1 ≤ (#T : ℝ) * E := by
    rw [← hT, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun b hb ↦ profile_mass_mode a b ha (mem_filter.mp hb).1
  change t^n*(1-t)^S.card ≤ E
  have hN : (1-t : ℝ) ≠ 0 := by linarith
  calc
    t^n*(1-t)^S.card ≤ (((#T : ℝ) * E)*t^n)*(1-t)^S.card := by
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC
        (pow_nonneg ht.le n)) (pow_nonneg (by linarith : 0 ≤ 1-t) S.card)
      simpa only [one_mul] using hh
    _ = E*((#T : ℝ)*t^n)*(1-t)^S.card := by ring
    _ ≤ E*((1-t)⁻¹)^S.card*(1-t)^S.card :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (card_supported_profiles S ht ht₁) hE)
        (pow_nonneg (by linarith) _)
    _ = E := by rw [inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hN), mul_one]

end ProfileWeights

end OMA.Green97Minor

namespace OMA.Green97Minor

open Finset Filter
open scoped BigOperators Classical Topology

variable {n : ℕ} [NeZero n]

def dense {β : Type*} (n : ℕ) (a : β → ℕ) : Prop :=
  ∀ b, 4096 * a b ≤ 4095 * n

-- A positive count bounded away from n has uniformly small individual weight.
lemma fraction_pow_small {r d : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) (hd : 0 < d) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n → ∀ a : ℕ, 0 < a →
      (a : ℝ)/n ≤ r → ((a : ℝ)/n)^a ≤ d := by
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr₁) d hd
  obtain ⟨N, hN⟩ := exists_nat_gt ((K : ℝ)/d)
  refine ⟨N, fun n hn hn₀ a ha har ↦ ?_⟩
  have hpos : 0 ≤ (a : ℝ)/n := by positivity
  by_cases h : K ≤ a
  · have h' := hK a h
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hr _)] at h'
    exact (pow_le_pow_left₀ hpos har _).trans h'.le
  · have haK : (a : ℝ) ≤ K := by exact_mod_cast (show a ≤ K by omega)
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
    have hKn := (div_lt_iff₀ hd).mp (hN.trans_le hNn)
    calc
      ((a : ℝ)/n)^a ≤ (a : ℝ)/n := by
        simpa only [pow_one] using pow_le_pow_of_le_one hpos (har.trans hr₁.le) ha
      _ ≤ d := (div_le_iff₀ hn').mpr (by linarith only [hKn, haK])

lemma dense_fraction {a : ZMod n → ℕ} (h : dense n a) (b : ZMod n) :
    (a b : ℝ)/n ≤ 4095/4096 := by
  have hb : (4096 : ℝ) * a b ≤ 4095 * n := by exact_mod_cast h b
  apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n))).2
  linarith only [hb]

lemma dense_probability_bounds {a : ZMod n → ℕ} (ha : a ∈ profiles (Fin n) (ZMod n))
    (h : dense n a) {s d : ℝ} (hs : 0 ≤ s) (hs' : (4095/4096 : ℝ) ≤ s^4)
    (hd : 0 ≤ d) (hsmall : ∀ k : ℕ, 0 < k → (k : ℝ)/n ≤ 4095/4096 →
      ((k : ℝ)/n)^k ≤ d^4) :
    √(profileProbability n a) ≤ s^n * d^(profileSupp a).card := by
  let P := profileProbability n a
  let k := (profileSupp a).card
  have hP : 0 ≤ P := (profileProbability_pos a).le
  have h₁ : P ≤ (s^4)^n := by
    rw [← (profile_data ha).1, ← prod_pow_eq_pow_sum]
    exact prod_le_prod (fun b _ ↦ by positivity)
      (fun b _ ↦ pow_le_pow_left₀ (by positivity) ((dense_fraction h b).trans hs') _)
  have h₂ : P ≤ (d^4)^k := by
    rw [show P = ∏ b ∈ profileSupp a, ((a b : ℝ)/n)^(a b) by
      unfold P profileProbability profileSupp
      rw [prod_filter]
      exact prod_congr rfl fun b _ ↦ by by_cases hb : a b = 0 <;> simp [hb]]
    rw [← prod_const]
    exact prod_le_prod (fun b _ ↦ by positivity)
      (fun b hb ↦ hsmall _ (Nat.pos_of_ne_zero (mem_profileSupp.mp hb)) (dense_fraction h b))
  have hsq : P^2 ≤ ((s^n * d^k)^2)^2 := by
    calc
      P^2 ≤ (s^4)^n * (d^4)^k := by
        rw [pow_two]
        exact mul_le_mul h₁ h₂ hP (by positivity)
      _ = ((s^n*d^k)^2)^2 := by
        rw [← pow_mul, ← pow_mul, mul_comm 4 n, mul_comm 4 k, pow_mul, pow_mul, ← mul_pow]
        ring
  have hsz : 0 ≤ s^n * d^k := by positivity
  apply (Real.sqrt_le_iff).mpr ⟨hsz, ?_⟩
  exact (pow_le_pow_iff_left₀ hP (sq_nonneg _) (by decide : 2 ≠ 0)).mp hsq

-- Coefficient extraction and the probability of the multinomial mode give
-- complementary bounds for the cubic mass of a whole profile class.
lemma cube_profile_scaled (ξ : Fin n → ZMod n)
    {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) :
    (∑ v ∈ profileClass (Fin n) (profile ξ), ‖avg v‖^3) *
      (t^n * (1-t)^(profileSupp (profile ξ)).card)^2
      ≤ √(profileProbability n (profile ξ)) := by
  let a := profile ξ
  let c := (#(profileClass (Fin n) a) : ℝ)
  let A := ‖avg ξ‖
  let R := √(profileProbability n a)
  let w := t^n * (1-t)^(profileSupp a).card
  have hA : 0 ≤ A := norm_nonneg _
  have hR : 0 < R := Real.sqrt_pos.2 (profileProbability_pos a)
  have hw : 0 ≤ w := mul_nonneg (pow_nonneg ht.le _) (pow_nonneg (sub_nonneg.mpr ht₁.le) _)
  have he : c*A*R ≤ 1 := norm_avg_profile ξ
  have hwc : w ≤ c*R^2 := by
    rw [show R^2 = profileProbability n a from Real.sq_sqrt (profileProbability_pos a).le]
    have ha : a ∈ profiles (Fin n) (ZMod n) := mem_image_of_mem profile (mem_univ ξ)
    exact profileProbability_lower a ha ht ht₁
  have hwa : w*A ≤ R := calc
    _ ≤ (c*R^2)*A := mul_le_mul_of_nonneg_right hwc hA
    _ = R*(c*A*R) := by ring
    _ ≤ R := by simpa using mul_le_mul_of_nonneg_left he hR.le
  have hsum : (∑ v ∈ profileClass (Fin n) a, ‖avg v‖^3) = c*A^3 := by
    change _ = (#(profileClass (Fin n) a) : ℝ) * A ^ 3
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl (fun v hv ↦ by rw [avg_eq_of_profile_eq (mem_profileClass.mp hv)])
  change (∑ v ∈ profileClass (Fin n) a, ‖avg v‖^3)*w^2 ≤ R
  rw [hsum]
  apply le_of_mul_le_mul_right _ hR
  calc
    _ = (c*A*R)*(w*A)^2 := by ring
    _ ≤ 1*R^2 :=
      mul_le_mul he (pow_le_pow_left₀ (mul_nonneg hw hA) hwa _) (sq_nonneg _) zero_le_one
    _ = R*R := by ring

lemma cube_dense_profile_scaled {a : ZMod n → ℕ} (ha : a ∈ profiles (Fin n) (ZMod n))
    {t s d : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    (hp : √(profileProbability n a) ≤ s^n * d^(profileSupp a).card) :
    (t^n)^2 * (∑ v ∈ profileClass (Fin n) a, ‖avg v‖^3) ≤
      s^n * (d/(1-t)^2)^(profileSupp a).card := by
  let k := (profileSupp a).card
  have ht' : 0 < 1-t := sub_pos.mpr ht₁
  obtain ⟨ξ, _, rfl⟩ := mem_image.mp ha
  have h := (cube_profile_scaled ξ ht ht₁).trans hp
  change (t^n)^2 * (∑ v ∈ profileClass (Fin n) (profile ξ), ‖avg v‖^3) ≤
    s^n * (d/(1-t)^2)^k
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (pow_pos ht' k))
  rw [show s^n * (d/(1-t)^2)^k * ((1-t)^k)^2 = s^n*d^k by
    rw [div_pow, ← pow_mul, mul_comm 2 k, pow_mul,
      mul_assoc, div_mul_cancel₀ _ (by positivity)]]
  rw [mul_pow] at h
  convert h using 1
  ring

lemma cube_dense_sum_bound {t s d : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    (hs : 0 ≤ s) (hs' : (4095/4096 : ℝ) ≤ s^4) (hd : 0 ≤ d)
    (hsmall : ∀ k : ℕ, 0 < k → (k : ℝ)/n ≤ 4095/4096 → ((k : ℝ)/n)^k ≤ d^4) :
    (∑ ξ ∈ univ.filter (fun ξ : Fin n → ZMod n ↦ dense n (profile ξ)), ‖avg ξ‖^3)
      ≤ (s * (1+(d/(1-t)^2)/(1-t))/t^3)^n := by
  let S := profiles (Fin n) (ZMod n)
  let F := fun a : ZMod n → ℕ ↦ ∑ v ∈ profileClass (Fin n) a, ‖avg v‖^3
  let u := d/(1-t)^2
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have heq :
      (∑ ξ ∈ univ.filter (fun ξ : Fin n → ZMod n ↦ dense n (profile ξ)), ‖avg ξ‖^3)
        = ∑ a ∈ S.filter (dense n), F a := by
    rw [sum_filter, sum_by_profile, sum_filter]
    refine sum_congr rfl fun a _ ↦ ?_
    by_cases h : dense n a
    · rw [if_pos h]
      exact sum_congr rfl fun v hv ↦ by rw [mem_profileClass.mp hv, if_pos h]
    · rw [if_neg h]
      exact sum_eq_zero fun v hv ↦ by rw [mem_profileClass.mp hv, if_neg h]
  rw [heq]
  have hb : (t^n)^2 * (∑ a ∈ S.filter (dense n), F a) ≤ s^n * ∑ a ∈ S, u^(profileSupp a).card := by
    rw [mul_sum, mul_sum]
    calc
      _ ≤ ∑ a ∈ S.filter (dense n), s^n * u^(profileSupp a).card := by
        refine sum_le_sum fun a ha ↦ ?_
        have h := mem_filter.mp ha
        exact cube_dense_profile_scaled h.1 ht ht₁ (dense_probability_bounds h.1 h.2 hs hs' hd hsmall)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ by positivity)
  apply le_of_mul_le_mul_left _ (pow_pos (pow_pos ht 3) n)
  calc
    _ = t^n * ((t^n)^2 * ∑ a ∈ S.filter (dense n), F a) := by
      rw [← pow_mul, mul_comm 3 n, pow_mul]
      ring
    _ ≤ t^n * (s^n * ∑ a ∈ S, u^(profileSupp a).card) :=
      mul_le_mul_of_nonneg_left hb (pow_nonneg ht.le _)
    _ = s^n * (t^n * ∑ a ∈ S, u^(profileSupp a).card) := by ring
    _ ≤ s^n * (1+u/(1-t))^n :=
      mul_le_mul_of_nonneg_left (sum_profile_powers ht ht₁ hu) (pow_nonneg hs _)
    _ = _ := by rw [div_pow, mul_pow, mul_div_cancel₀ _ (by positivity)]

lemma dense_cube_decay :
    ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ [NeZero n],
      (∑ ξ ∈ univ.filter (fun ξ : Fin n → ZMod n ↦ dense n (profile ξ)), ‖avg ξ‖^3) ≤ b^n := by
  let s : ℝ := 65535/65536
  let t : ℝ := 1048575/1048576
  let d := (1-t)^4
  let b := s * (1+(d/(1-t)^2)/(1-t))/t^3
  have hd : 0 < d := by norm_num [d,t]
  obtain ⟨N,hN⟩ := fraction_pow_small (r := 4095/4096) (d := d^4)
    (by norm_num) (by norm_num) (pow_pos hd _)
  refine ⟨b, by norm_num [b,s,t,d], by norm_num [b,s,t,d], N, ?_⟩
  intro n hn inst
  exact cube_dense_sum_bound (by norm_num [t]) (by norm_num [t]) (by norm_num [s])
    (by norm_num [s]) hd.le (hN n hn (Nat.pos_of_ne_zero (NeZero.ne n)))

end OMA.Green97Minor

namespace OMA.Green97Minor

open Finset
open scoped BigOperators Classical

variable {n : ℕ} [NeZero n]

def near (M : ℕ) (ξ : Fin n → ZMod n) : Prop :=
  ∃ a : ZMod n, #(univ.filter (fun i ↦ ξ i ≠ a)) ≤ 2*M

omit [NeZero n] in
lemma supp_shift (ξ : Fin n → ZMod n) (a : ZMod n) :
    supp (ξ - fun _ ↦ a) = univ.filter (fun i ↦ ξ i ≠ a) := by
  ext i
  simp [sub_eq_zero]

omit [NeZero n] in
lemma card_supp_shift_add (ξ : Fin n → ZMod n) (a : ZMod n) :
    #(supp (ξ - fun _ ↦ a)) + profile ξ a = n := by
  have h₁ : profile ξ a = #((univ : Finset (Fin n)).filter (fun i ↦ ξ i = a)) := by
    unfold profile
    apply congrArg card
    ext i
    simp only [mem_filter]
  have h₂ : supp (ξ - fun _ ↦ a) =
      (univ : Finset (Fin n)).filter (fun i ↦ ¬ ξ i = a) := by
    ext i
    simp [sub_eq_zero]
  rw [h₁, h₂, add_comm]
  simpa only [card_univ, Fintype.card_fin] using
    card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i ↦ ξ i = a)

lemma norm_avg_shift_sub (ξ : Fin n → ZMod n) (a : ZMod n) :
    ‖avg (ξ - fun _ ↦ a)‖ = ‖avg ξ‖ := by
  rw [sub_eq_add_neg]
  exact norm_avg_shift ξ (-a)

def sparse (M : ℕ) (ξ : Fin n → ZMod n) : Prop :=
  M ≤ #(supp ξ) ∧ 4096 * #(supp ξ) ≤ n

lemma sparse_sum_bound (hn : Odd n) (M : ℕ) :
    (∑ ξ ∈ univ.filter (sparse (n := n) M), ‖avg ξ‖^3) ≤
      (63/64 : ℝ)^M/(1-63/64) := by
  let R := (range (n+1)).filter (fun m ↦ M ≤ m ∧ 4096*m ≤ n)
  have hR : univ.filter (sparse (n := n) M) =
      univ.filter (fun ξ : Fin n → ZMod n ↦ #(supp ξ) ∈ R) := by
    refine filter_congr fun ξ _ ↦ ?_
    have hcard : #(supp ξ) < n+1 :=
      Nat.lt_succ_of_le (by simpa using card_le_univ (s := supp ξ))
    simp [sparse, R, hcard]
  rw [hR, ← sum_fiberwise_eq_sum_filter univ R (fun ξ ↦ #(supp ξ)) (fun ξ ↦ ‖avg ξ‖^3)]
  calc
    _ ≤ ∑ m ∈ R, (63/64 : ℝ)^m :=
      sum_le_sum fun m hm ↦ sparse_cube_bound hn (mem_filter.mp hm).2.2
    _ ≤ ∑ m ∈ Ico M (n+1), (63/64 : ℝ)^m := by
      refine sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) (fun _ _ _ ↦ by positivity)
      exact mem_Ico.mpr ⟨(mem_filter.mp hm).2.1, mem_range.mp (mem_filter.mp hm).1⟩
    _ ≤ _ := geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)

-- Every frequency outside the cutoff is dense or a shift of a sparse
-- frequency. The normalized estimate absorbs the number of shifts.
lemma minor_cube_split (hn : Odd n) (M : ℕ) :
    (∑ ξ ∈ univ.filter (fun ξ : Fin n → ZMod n ↦ ¬ near M ξ), ‖avg ξ‖^3) ≤
      (n : ℝ) * ((63/64 : ℝ)^M/(1-63/64)) +
      ∑ ξ ∈ univ.filter (fun ξ : Fin n → ZMod n ↦ dense n (profile ξ)), ‖avg ξ‖^3 := by
  let W := fun ξ : Fin n → ZMod n ↦ ‖avg ξ‖^3
  let F := fun ξ : Fin n → ZMod n ↦ if sparse M ξ then W ξ else 0
  let G := fun ξ : Fin n → ZMod n ↦ if dense n (profile ξ) then W ξ else 0
  have hF (ξ : Fin n → ZMod n) : 0 ≤ F ξ := by
    unfold F W
    split_ifs <;> positivity
  have hG (ξ : Fin n → ZMod n) : 0 ≤ G ξ := by
    unfold G W
    split_ifs <;> positivity
  have hcover (ξ : Fin n → ZMod n) :
      (if ¬ near M ξ then W ξ else 0) ≤ (∑ a : ZMod n, F (ξ - fun _ ↦ a)) + G ξ := by
    have hS : 0 ≤ ∑ a : ZMod n, F (ξ - fun _ ↦ a) := sum_nonneg fun _ _ ↦ hF _
    by_cases hnear : near M ξ
    · simp only [hnear, not_true_eq_false, if_false]
      exact add_nonneg hS (hG ξ)
    rw [if_pos hnear]
    by_cases h : dense n (profile ξ)
    · simp only [G, if_pos h]
      exact le_add_of_nonneg_left hS
    · unfold dense at h
      push Not at h
      obtain ⟨a, ha⟩ := h
      have hnclose : ¬ #(supp (ξ - fun _ ↦ a)) ≤ 2*M := by
        intro hh
        exact hnear ⟨a, by simpa only [supp_shift] using hh⟩
      have hsum := card_supp_shift_add ξ a
      have hs : sparse M (ξ - fun _ ↦ a) := by
        unfold sparse
        omega
      have hsingle : F (ξ - fun _ ↦ a) ≤ ∑ b : ZMod n, F (ξ - fun _ ↦ b) :=
        single_le_sum (f := fun b : ZMod n ↦ F (ξ - fun _ ↦ b)) (fun _ _ ↦ hF _) (mem_univ a)
      rw [show F (ξ - fun _ ↦ a) = W ξ by
        dsimp only [F,W]
        rw [if_pos hs, norm_avg_shift_sub]] at hsingle
      exact hsingle.trans (le_add_of_nonneg_right (hG ξ))
  have hreindex (a : ZMod n) :
      (∑ ξ : Fin n → ZMod n, F (ξ - fun _ ↦ a)) = ∑ ξ ∈ univ.filter (sparse M), W ξ := by
    rw [sum_filter]
    exact (Equiv.subRight (fun (_ : Fin n) ↦ a)).sum_comp F
  change (∑ ξ ∈ univ.filter (fun ξ ↦ ¬ near M ξ), W ξ) ≤ _
  rw [sum_filter]
  calc
    _ ≤ ∑ ξ : Fin n → ZMod n, ((∑ a : ZMod n, F (ξ - fun _ ↦ a)) + G ξ) :=
      sum_le_sum fun ξ _ ↦ hcover ξ
    _ = (n:ℝ) * (∑ ξ ∈ univ.filter (sparse M), W ξ) + ∑ ξ : Fin n → ZMod n, G ξ := by
      rw [sum_add_distrib, sum_comm]
      simp_rw [hreindex, sum_const, nsmul_eq_mul, card_univ, ZMod.card]
    _ ≤ _ := by
      rw [show (∑ ξ : Fin n → ZMod n, G ξ) =
        ∑ ξ ∈ univ.filter (fun ξ ↦ dense n (profile ξ)), W ξ from (sum_filter _ _).symm]
      exact add_le_add (mul_le_mul_of_nonneg_left (sparse_sum_bound hn M) (Nat.cast_nonneg _)) le_rfl

lemma abs_coeff_weight_le (ξ : Fin n → ZMod n) :
    |(coeff ξ ^ 2 * coeff (-ξ)).re / (n.factorial : ℝ)^3| ≤ ‖avg ξ‖^3 := by
  have he : (avg ξ ^ 2 * avg (-ξ)).re = (coeff ξ ^ 2 * coeff (-ξ)).re / (n.factorial : ℝ)^3 := by
    unfold avg
    rw [div_pow, div_mul_div_comm, ← pow_succ, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
      Complex.div_ofReal_re]
  rw [← he]
  calc
    _ ≤ ‖avg ξ ^ 2 * avg (-ξ)‖ := Complex.abs_re_le_norm _
    _ = ‖avg ξ‖ ^3 := by rw [norm_mul, norm_pow, avg_neg, norm_star, ← pow_succ]

lemma minor_real_bound (hn : Odd n) (M : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hd : (∑ ξ ∈ univ.filter (fun ξ : Fin n → ZMod n ↦ dense n (profile ξ)), ‖avg ξ‖^3) ≤ B) :
    |(∑ ξ : Fin n → ZMod n, if ∃ a : ZMod n, #(univ.filter fun i ↦ ξ i ≠ a) ≤ 2*M then 0 else
        (coeff ξ ^ 2 * coeff (-ξ)).re / (n.factorial : ℝ)^3) / (n:ℝ)|
      ≤ (63/64 : ℝ)^M/(1-63/64) + B := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [abs_div, abs_of_pos hnR]
  apply (div_le_iff₀ hnR).mpr
  calc
    _ ≤ ∑ ξ : Fin n → ZMod n, |if ∃ a : ZMod n, #(univ.filter fun i ↦ ξ i ≠ a) ≤ 2*M then 0 else
        (coeff ξ ^ 2 * coeff (-ξ)).re / (n.factorial : ℝ)^3| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ ξ ∈ univ.filter (fun ξ : Fin n → ZMod n ↦ ¬ near M ξ), ‖avg ξ‖^3 := by
      rw [sum_filter]
      refine sum_le_sum fun ξ _ ↦ ?_
      by_cases h : near M ξ
      · have ha : ∃ a : ZMod n, #(univ.filter fun i ↦ ξ i ≠ a) ≤ 2*M := h
        simp only [if_pos ha, abs_zero, if_neg (not_not_intro h), le_refl]
      · have ha : ¬ ∃ a : ZMod n, #(univ.filter fun i ↦ ξ i ≠ a) ≤ 2*M := h
        rw [if_neg ha, if_pos h]
        exact abs_coeff_weight_le ξ
    _ ≤ (n:ℝ) * ((63/64 : ℝ)^M/(1-63/64)) +
        ∑ ξ ∈ univ.filter (fun ξ : Fin n → ZMod n ↦ dense n (profile ξ)), ‖avg ξ‖^3 :=
      minor_cube_split hn M
    _ ≤ (n:ℝ) * ((63/64 : ℝ)^M/(1-63/64)) + B := add_le_add le_rfl hd
    _ ≤ _ := by
      have hBn := mul_le_mul_of_nonneg_left hn₁ hB
      linarith only [hBn]

end OMA.Green97Minor

open Filter OMA.Green97Minor
open scoped BigOperators Topology

-- The minor-arc split follows Eberhard, Manners and Mrazović,
-- arXiv:1510.05987, Section 7, with both parts bounded in absolute value.
theorem sol : OMA.R_Green97_green_97_variants_eberhard_manners_mrazovic_R2.H2 := by
  unfold OMA.R_Green97_green_97_variants_eberhard_manners_mrazovic_R2.H2
  dsimp only
  intro ε hε
  obtain ⟨b, hb₀, hb₁, N, hN⟩ := dense_cube_decay
  have hsparse := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (63/64 : ℝ))
    (by norm_num) (by norm_num)).div_const (1-63/64 : ℝ)
  rw [zero_div] at hsparse
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hsparse (ε/2) (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one hb₀ hb₁) (ε/2) (half_pos hε)
  refine ⟨M₀, fun M hM ↦ ?_⟩
  have hodd : ∀ᶠ n : ℕ in atTop ⊓ principal {n : ℕ | Odd n}, Odd n :=
    (eventually_principal.mpr (fun _ h ↦ h)).filter_mono inf_le_right
  have hlarge : ∀ᶠ n in atTop ⊓ principal {n : ℕ | Odd n}, max (max N N₁) 1 ≤ n :=
    (eventually_ge_atTop _).filter_mono inf_le_left
  filter_upwards [hodd, hlarge] with n hn hnlarge
  have hn₀ : n ≠ 0 := by omega
  rw [dif_neg hn₀]
  let _ : NeZero n := ⟨hn₀⟩
  have hB : 0 ≤ b^n := pow_nonneg hb₀ _
  have hD := minor_real_bound hn M hB (hN n (by omega))
  have hS := hM₀ M hM
  have hT := hN₁ n (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hS
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hB] at hT
  exact hD.trans_lt (by linarith only [hS, hT])
end _Rollup_H2

theorem OMA.solution : type_of% @Green97.green_97.variants.eberhard_manners_mrazovic :=
  OMA.R_Green97_green_97_variants_eberhard_manners_mrazovic_R2.main _Rollup_H1.sol _Rollup_H2.sol
