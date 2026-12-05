import FormalConjectures.Millennium.BSD

-- Reduction WeierstrassCurve.Affine.Rat.strongBSD.R2 of The Birch and Swinnerton-Dyer (BSD) Conjecture — strongBSD
-- Credit: @JonathanGehret

/-!
# Analytic-rank split for Strong BSD over Q

We decompose `WeierstrassCurve.Affine.Rat.strongBSD` into three orthogonal pieces over `ℚ`:
- `H1`: Hasse-Weil analytic continuation `HasAnalyticContinuation E L` (modularity over `ℚ`) with
  finite natural vanishing order `meromorphicOrderAt L 1 = (n : ℕ)`;
- `H2`: Strong BSD over `ℚ` in the analytic rank `n <= 1` regime (Gross-Zagier-Kolyvagin /
  Iwasawa theory);
- `H3`: Strong BSD over `ℚ` in the analytic rank `2 <= n` regime (the open higher-rank regime).

Inside `main`, we upgrade `HasAnalyticContinuation` to `HasMeromorphicContinuation`, dispatch
`n <= 1` versus `2 <= n`, and also record witness-independence of the central order and trailing
coefficient via `HasseWeil.HasMeromorphicContinuation.unique`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_strongBSD_R2

open WeierstrassCurve.Affine WeierstrassCurve.Affine.NumberField HasseWeil

/-- Hasse-Weil analytic continuation over `ℚ` with finite natural vanishing order at `s = 1`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ (L : ℂ → ℂ) (n : ℕ), HasAnalyticContinuation E L ∧ meromorphicOrderAt L 1 = n

/-- Strong BSD over `ℚ` in the analytic rank `<= 1` regime. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (n : ℕ),
    HasAnalyticContinuation E L → n ≤ 1 → meromorphicOrderAt L 1 = n →
      Module.finrank ℤ E.Point = n ∧
      Finite E.tateShafarevich ∧
      meromorphicTrailingCoeffAt L 1 = bsdQuotient E

/-- Strong BSD over `ℚ` in the analytic rank `>= 2` regime. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (n : ℕ),
    HasAnalyticContinuation E L → 2 ≤ n → meromorphicOrderAt L 1 = n →
      Module.finrank ℤ E.Point = n ∧
      Finite E.tateShafarevich ∧
      meromorphicTrailingCoeffAt L 1 = bsdQuotient E

/-- Two meromorphic continuations of `L(E, s)` have the same order at `s = 1`. -/
lemma meromorphicOrderAt_unique (E : WeierstrassCurve.Affine ℚ) {L L' : ℂ → ℂ}
    (hL : HasMeromorphicContinuation E L) (hL' : HasMeromorphicContinuation E L') :
    meromorphicOrderAt L 1 = meromorphicOrderAt L' 1 :=
  meromorphicOrderAt_congr (hL.unique hL' 1)

/-- Two meromorphic continuations of `L(E, s)` have the same trailing coefficient at `s = 1`. -/
lemma meromorphicTrailingCoeffAt_unique (E : WeierstrassCurve.Affine ℚ) {L L' : ℂ → ℂ}
    (hL : HasMeromorphicContinuation E L) (hL' : HasMeromorphicContinuation E L') :
    meromorphicTrailingCoeffAt L 1 = meromorphicTrailingCoeffAt L' 1 :=
  meromorphicTrailingCoeffAt_congr_nhdsNE (hL.unique hL' 1)

theorem main : H1 → H2 → H3 → type_of% @WeierstrassCurve.Affine.Rat.strongBSD := by
  intro h1 h2 h3 E _
  obtain ⟨L, n, hL, hord⟩ := h1 E
  have hmer : HasMeromorphicContinuation E L := hL.hasMeromorphicContinuation
  have hres :
      Module.finrank ℤ E.Point = n ∧
      Finite E.tateShafarevich ∧
      meromorphicTrailingCoeffAt L 1 = bsdQuotient E := by
    by_cases hn : n ≤ 1
    · exact h2 E L n hL hn hord
    · exact h3 E L n hL (by omega) hord
  obtain ⟨hrk, hsha, hcoeff⟩ := hres
  refine ⟨L, hmer, ?_, hsha, hcoeff⟩
  rw [hord, hrk]

end OMA.R_WeierstrassCurve_Affine_Rat_strongBSD_R2
