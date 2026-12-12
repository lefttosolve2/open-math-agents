import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_R1

/-!
Reduction of `BollobasEldridgeCatlinConjecture.bollobas_eldridge_catlin_conjecture.R1.H2` by
deriving unconditional structural lower bounds on order, endpoint degrees, and non-isolated
minimum red degree from the link-counting inequalities, then splitting the `Δ = 3` boundary
from `Δ ≥ 4`.

From `(Δ_R + 1)(Δ_B + 1) ≤ n + 1`, `3 ≤ Δ_R, Δ_B`, and `n ≤ d_R(p) Δ_B + d_B(p) Δ_R` for
`p ∈ {x, y}` we prove unconditionally:
1. `15 ≤ n`, and `24 ≤ n` whenever `4 ≤ Δ_R` and `4 ≤ Δ_B`.
2. `2 ≤ R.degree p` and `2 ≤ B.degree p` for both `p ∈ {x, y}` (hence `R` has no degree-`1`
   vertices at all: `∀ a b, R.Adj a b → 2 ≤ R.degree a`).
3. `5 ≤ R.degree p + B.degree p` for `p ∈ {x, y}`, strengthening to `6 ≤ R.degree p + B.degree p`
   whenever `4 ≤ Δ_R` and `4 ≤ Δ_B`.
-/

namespace OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_R1_H2_R1

open SimpleGraph BollobasEldridgeCatlinConjecture

private lemma endpoint_degree_invariants {ΔR ΔB dR dB n : ℕ}
    (hΔR : 3 ≤ ΔR) (hΔB : 3 ≤ ΔB) (hdR : dR ≤ ΔR) (hdB : dB ≤ ΔB)
    (hprod : (ΔR + 1) * (ΔB + 1) ≤ n + 1)
    (hlink : n ≤ dR * ΔB + dB * ΔR) :
    15 ≤ n ∧ 2 ≤ dR ∧ 2 ≤ dB ∧ 5 ≤ dR + dB := by
  have h16 : 16 ≤ (ΔR + 1) * (ΔB + 1) := by
    have := Nat.mul_le_mul (show 4 ≤ ΔR + 1 by omega) (show 4 ≤ ΔB + 1 by omega)
    simpa using this
  have hn15 : 15 ≤ n := by omega
  have hlow : ΔR * ΔB + ΔR + ΔB ≤ dR * ΔB + dB * ΔR := by
    have hmul : (ΔR + 1) * (ΔB + 1) = ΔR * ΔB + ΔR + ΔB + 1 := by ring
    omega
  have hdR2 : 2 ≤ dR := by
    by_contra hlt
    have hle1 : dR ≤ 1 := by omega
    have h1 : dR * ΔB ≤ 1 * ΔB := Nat.mul_le_mul_right ΔB hle1
    have h2 : dB * ΔR ≤ ΔB * ΔR := Nat.mul_le_mul_right ΔR hdB
    have hcomm : ΔB * ΔR = ΔR * ΔB := Nat.mul_comm ΔB ΔR
    omega
  have hdB2 : 2 ≤ dB := by
    by_contra hlt
    have hle1 : dB ≤ 1 := by omega
    have h1 : dR * ΔB ≤ ΔR * ΔB := Nat.mul_le_mul_right ΔB hdR
    have h2 : dB * ΔR ≤ 1 * ΔR := Nat.mul_le_mul_right ΔR hle1
    omega
  have hsum5 : 5 ≤ dR + dB := by
    by_contra hlt
    have h22 : dR = 2 ∧ dB = 2 := by omega
    rcases h22 with ⟨rfl, rfl⟩
    have hle_prod : ΔR * ΔB ≤ ΔR + ΔB := by omega
    have h4 : 4 ≤ (ΔR - 1) * (ΔB - 1) := by
      have := Nat.mul_le_mul (show 2 ≤ ΔR - 1 by omega) (show 2 ≤ ΔB - 1 by omega)
      simpa using this
    have hexp : (ΔR - 1) * (ΔB - 1) + ΔR + ΔB = ΔR * ΔB + 1 := by
      zify [show 1 ≤ ΔR by omega, show 1 ≤ ΔB by omega]
      ring
    omega
  exact ⟨hn15, hdR2, hdB2, hsum5⟩

private lemma high_degree_invariants {ΔR ΔB dR dB n : ℕ}
    (hΔR : 4 ≤ ΔR) (hΔB : 4 ≤ ΔB) (hdR : dR ≤ ΔR) (hdB : dB ≤ ΔB)
    (hprod : (ΔR + 1) * (ΔB + 1) ≤ n + 1)
    (hlink : n ≤ dR * ΔB + dB * ΔR) :
    24 ≤ n ∧ 6 ≤ dR + dB := by
  have h25 : 25 ≤ (ΔR + 1) * (ΔB + 1) := by
    have := Nat.mul_le_mul (show 5 ≤ ΔR + 1 by omega) (show 5 ≤ ΔB + 1 by omega)
    simpa using this
  have hn24 : 24 ≤ n := by omega
  obtain ⟨_, hdR2, hdB2, hsum5⟩ :=
    endpoint_degree_invariants (by omega) (by omega) hdR hdB hprod hlink
  have hlow : ΔR * ΔB + ΔR + ΔB ≤ dR * ΔB + dB * ΔR := by
    have hmul : (ΔR + 1) * (ΔB + 1) = ΔR * ΔB + ΔR + ΔB + 1 := by ring
    omega
  have hsum6 : 6 ≤ dR + dB := by
    by_contra hlt
    have hcases : (dR = 2 ∧ dB = 3) ∨ (dR = 3 ∧ dB = 2) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hle_prod : ΔR * ΔB ≤ 2 * ΔR + ΔB := by omega
      have h6 : 6 ≤ (ΔR - 1) * (ΔB - 2) := by
        have := Nat.mul_le_mul (show 3 ≤ ΔR - 1 by omega) (show 2 ≤ ΔB - 2 by omega)
        simpa using this
      have hexp : (ΔR - 1) * (ΔB - 2) + 2 * ΔR + ΔB = ΔR * ΔB + 2 := by
        zify [show 1 ≤ ΔR by omega, show 2 ≤ ΔB by omega]
        ring
      omega
    · have hle_prod : ΔR * ΔB ≤ ΔR + 2 * ΔB := by omega
      have h6 : 6 ≤ (ΔR - 2) * (ΔB - 1) := by
        have := Nat.mul_le_mul (show 2 ≤ ΔR - 2 by omega) (show 3 ≤ ΔB - 1 by omega)
        simpa using this
      have hexp : (ΔR - 2) * (ΔB - 1) + ΔR + 2 * ΔB = ΔR * ΔB + 2 := by
        zify [show 2 ≤ ΔR by omega, show 1 ≤ ΔB by omega]
        ring
      omega
  exact ⟨hn24, hsum6⟩

/-- Boundary case `Δ(R) = 3` or `Δ(B) = 3` with minimum red non-isolated degree `≥ 2`, endpoint
degrees `≥ 2`, endpoint degree sums `≥ 5`, and `|V| ≥ 15`. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (R B : SimpleGraph V)
    [DecidableRel R.Adj] [DecidableRel B.Adj] (x y : V),
    3 ≤ R.maxDegree → 3 ≤ B.maxDegree → (R.maxDegree = 3 ∨ B.maxDegree = 3) →
    ¬R.IsAcyclic → ¬B.IsAcyclic →
    (R.maxDegree + 1) * (B.maxDegree + 1) ≤ Fintype.card V + 1 →
    15 ≤ Fintype.card V → R.Adj x y → B.Adj x y →
    (∀ a b, R.Adj a b → R.degree x ≤ R.degree a) →
    (∀ a b, R.Adj a b → 2 ≤ R.degree a) →
    2 ≤ R.degree x → 2 ≤ R.degree y → 2 ≤ B.degree x → 2 ≤ B.degree y →
    5 ≤ R.degree x + B.degree x → 5 ≤ R.degree y + B.degree y →
    (∀ a b, R.Adj a b → B.Adj a b → (a = x ∧ b = y) ∨ (a = y ∧ b = x)) →
    (∀ p q, (p = x ∧ q = y) ∨ (p = y ∧ q = x) →
      let links := fun w =>
        (∑ z ∈ R.neighborFinset p, if B.Adj z w then 1 else 0) +
        (∑ z ∈ B.neighborFinset p, if R.Adj z w then 1 else 0)
      let clean := Finset.univ.filter fun w =>
        ¬R.Adj p w ∧ ¬B.Adj p w ∧ ¬R.Adj q w ∧ ¬B.Adj q w ∧ links w = 1
      Fintype.card V ≤ R.degree p * B.maxDegree + B.degree p * R.maxDegree ∧
      2 + 2 * (Fintype.card V + 1 - (R.maxDegree + 1) * (B.maxDegree + 1)) ≤ clean.card) →
    Packs R B

/-- Higher-degree case `Δ(R) ≥ 4` and `Δ(B) ≥ 4` with minimum red non-isolated degree `≥ 2`,
endpoint degrees `≥ 2`, endpoint degree sums `≥ 6`, and `|V| ≥ 24`. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (R B : SimpleGraph V)
    [DecidableRel R.Adj] [DecidableRel B.Adj] (x y : V),
    4 ≤ R.maxDegree → 4 ≤ B.maxDegree → ¬R.IsAcyclic → ¬B.IsAcyclic →
    (R.maxDegree + 1) * (B.maxDegree + 1) ≤ Fintype.card V + 1 →
    24 ≤ Fintype.card V → R.Adj x y → B.Adj x y →
    (∀ a b, R.Adj a b → R.degree x ≤ R.degree a) →
    (∀ a b, R.Adj a b → 2 ≤ R.degree a) →
    2 ≤ R.degree x → 2 ≤ R.degree y → 2 ≤ B.degree x → 2 ≤ B.degree y →
    6 ≤ R.degree x + B.degree x → 6 ≤ R.degree y + B.degree y →
    (∀ a b, R.Adj a b → B.Adj a b → (a = x ∧ b = y) ∨ (a = y ∧ b = x)) →
    (∀ p q, (p = x ∧ q = y) ∨ (p = y ∧ q = x) →
      let links := fun w =>
        (∑ z ∈ R.neighborFinset p, if B.Adj z w then 1 else 0) +
        (∑ z ∈ B.neighborFinset p, if R.Adj z w then 1 else 0)
      let clean := Finset.univ.filter fun w =>
        ¬R.Adj p w ∧ ¬B.Adj p w ∧ ¬R.Adj q w ∧ ¬B.Adj q w ∧ links w = 1
      Fintype.card V ≤ R.degree p * B.maxDegree + B.degree p * R.maxDegree ∧
      2 + 2 * (Fintype.card V + 1 - (R.maxDegree + 1) * (B.maxDegree + 1)) ≤ clean.card) →
    Packs R B

theorem main : H1 → H2 →
    OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_R1.H2 := by
  intro h1 h2 V _ _ R B _ _ x y hR3 hB3 hRcyc hBcyc hprod hRxy hBxy hmin honly hend
  have hx_link := (hend x y (Or.inl ⟨rfl, rfl⟩)).1
  have hy_link := (hend y x (Or.inr ⟨rfl, rfl⟩)).1
  obtain ⟨hn15, hRx2, hBx2, hxsum5⟩ := endpoint_degree_invariants hR3 hB3
    (R.degree_le_maxDegree x) (B.degree_le_maxDegree x) hprod hx_link
  obtain ⟨_, hRy2, hBy2, hysum5⟩ := endpoint_degree_invariants hR3 hB3
    (R.degree_le_maxDegree y) (B.degree_le_maxDegree y) hprod hy_link
  have hall2 : ∀ a b, R.Adj a b → 2 ≤ R.degree a :=
    fun a b hab => hRx2.trans (hmin a b hab)
  by_cases h3 : R.maxDegree = 3 ∨ B.maxDegree = 3
  · exact h1 R B x y hR3 hB3 h3 hRcyc hBcyc hprod hn15 hRxy hBxy hmin hall2
      hRx2 hRy2 hBx2 hBy2 hxsum5 hysum5 honly hend
  · push Not at h3
    have hR4 : 4 ≤ R.maxDegree := by omega
    have hB4 : 4 ≤ B.maxDegree := by omega
    obtain ⟨hn24, hxsum6⟩ := high_degree_invariants hR4 hB4
      (R.degree_le_maxDegree x) (B.degree_le_maxDegree x) hprod hx_link
    obtain ⟨_, hysum6⟩ := high_degree_invariants hR4 hB4
      (R.degree_le_maxDegree y) (B.degree_le_maxDegree y) hprod hy_link
    exact h2 R B x y hR4 hB4 hRcyc hBcyc hprod hn24 hRxy hBxy hmin hall2
      hRx2 hRy2 hBx2 hBy2 hxsum6 hysum6 honly hend

end OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_R1_H2_R1
