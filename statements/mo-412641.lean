import Mathlib

/-!
# Tightness of the convex-mixture Le Cam bound for identity testing

Source: https://mathoverflow.net/questions/412641

For every finite alphabet, null distribution and separation threshold, the
Le Cam and minimax sample thresholds at risk `1/3` agree up to a universal
factor. The two implications at every sample size express the comparison
without taking a minimum of an empty set. For a nonempty alternative, the
fixed-sample minimax risk equals Le Cam's numerical lower bound exactly when
one randomized test has the stated null rejection probability and uniform
power. The mixtures are centered at the null sample law; their total
variation from the null is half their L1 norm.
-/

namespace OMA.S_mo_412641

open scoped BigOperators

/-- A probability mass function on a finite set. -/
def IsLaw {Ω : Type} [Fintype Ω] (p : Ω → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

noncomputable def tv {Ω : Type} [Fintype Ω] (p q : Ω → ℝ) : ℝ :=
  (∑ x, |p x - q x|) / 2

def alternative {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (ε : ℝ) (q : Ω → ℝ) : Prop :=
  IsLaw q ∧ ε ≤ tv q p

def iid {Ω ι : Type} [Fintype ι] (p : Ω → ℝ) (s : ι → Ω) : ℝ :=
  ∏ i, p (s i)

def mean {S : Type} [Fintype S] (p t : S → ℝ) : ℝ :=
  ∑ x, p x * t x

/-- A randomized tester is specified by its rejection probability on each sample. -/
def test {S : Type} (t : S → ℝ) : Prop :=
  ∀ x, t x ∈ Set.Icc (0 : ℝ) 1

noncomputable def minimaxRisk {Ω : Type} [Fintype Ω]
    (p : Ω → ℝ) (ε : ℝ) (n : ℕ) : ℝ :=
  sInf {r | ∃ t : (Fin n → Ω) → ℝ, test t ∧ mean (iid p) t ≤ r ∧
    ∀ q, alternative p ε q → 1 - r ≤ mean (iid q) t}

def centeredMixtures {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (ε : ℝ) (n : ℕ) :
    Set ((Fin n → Ω) → ℝ) :=
  convexHull ℝ {v | ∃ q, alternative p ε q ∧ v = iid q - iid p}

/-- The infimum of the total variations from the null over alternative mixtures. -/
noncomputable def mixtureDistance {Ω : Type} [Fintype Ω]
    (p : Ω → ℝ) (ε : ℝ) (n : ℕ) : ℝ :=
  sInf ((fun v => tv v 0) '' centeredMixtures p ε n)

/-- The numerical Le Cam bound for use when the alternative is nonempty. -/
noncomputable def leCamBound {Ω : Type} [Fintype Ω]
    (p : Ω → ℝ) (ε : ℝ) (n : ℕ) : ℝ :=
  (1 - mixtureDistance p ε n) / 2

/-- Le Cam's numerical bound is at most `1/3` precisely when every mixture
has total variation at least `1/3` from the null sample law. -/
def leCamThreshold {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (ε : ℝ) (n : ℕ) : Prop :=
  ∀ v ∈ centeredMixtures p ε n, (1 : ℝ) / 3 ≤ tv v 0

theorem main :
    ∀ {Ω : Type} [Fintype Ω] (p : Ω → ℝ), IsLaw p →
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ n : ℕ,
        (minimaxRisk p ε n ≤ 1 / 3 → leCamThreshold p ε n) ∧
        (leCamThreshold p ε n → minimaxRisk p ε (9 * n) ≤ 1 / 3) ∧
        ((∃ q, alternative p ε q) →
          leCamBound p ε n ≤ minimaxRisk p ε n ∧
          (minimaxRisk p ε n = leCamBound p ε n ↔
            ∃ t : (Fin n → Ω) → ℝ, test t ∧
              mean (iid p) t = (1 - mixtureDistance p ε n) / 2 ∧
              ∀ q, alternative p ε q →
                (1 + mixtureDistance p ε n) / 2 ≤ mean (iid q) t)) := by
  sorry

end OMA.S_mo_412641
