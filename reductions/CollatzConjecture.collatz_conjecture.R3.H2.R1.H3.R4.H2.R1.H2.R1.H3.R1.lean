import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R4_H2_R1_H2_R1

-- Reduction CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R4.H2.R1.H2.R1.H3.R1
-- of step CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R4.H2.R1.H2.R1.H3
-- Credit: @Twalways

/-!
# Mazur (2026) Two-Stage Unweighted Terminal Mass & Offset-Domination Reduction

This reduction implements Mazur's two-stage history/terminal decomposition (`Maps/OffsetBound`,
`Maps/ConcatAdmissible`, `Terminal/UnweightedMass`, `Terminal/SourceWindow`):

Given a suffix-free finite tree `H` of 3-adic admissible history words from `M` (each with
endpoint `R h = (2^(h.sum) * M - off(h)) / 3^|h|`) and, for every `h ∈ H`, a finite family `V h`
of 3-adic admissible terminal words `v` from `R h` satisfying:
1. **Offset domination** (`2 * 3^|v| <= 2^|v| * R h`), which forces `off(v) < (1/2) * 2^(v.sum) * R h`,
2. **Pure weight-band placement** (`3^|v| * 2^(j-(W-1)) <= 2^(v.sum) * R h < 3^|v| * 2^j`, with
   **zero offset terms**),

* `H1` (**Two-stage history-terminal mass theorem**, provable unconditionally): the concatenated
  family `F = {v ++ h | h ∈ H, v ∈ V h}` is 3-adic admissible from `M`, lands inside `[2^(j-W), 2^j)`,
  and achieves the exact Mazur unweighted terminal mass double sum
  `Υ = ∑_{h ∈ H} ω(h) * ∑_{v ∈ V h} ω(v) >= 1 / c`.
* `H2` (**Mazur 2026 two-stage unweighted terminal mass survival**): there exist universal
  `(B, q, y, W, c)` such that every odd non-Syracuse-periodic `M > B` in `M ≡ y (mod 3^q)`
  admits such two-stage pairs `(H, V)` of double-sum mass `>= 1 / c` at every scale `j >= k1`.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R4_H2_R1_H2_R1_H3_R1

open CollatzConjecture
open Classical

/-- Two-stage history-terminal mass & offset-domination theorem (Mazur `OffsetBound` +
`ConcatAdmissible` + `UnweightedMass` + `SourceWindow`): any suffix-free history family `H`
from `M` paired with offset-dominated pure-weight-band terminal families `V h` yields a single-stage
3-adic admissible word family `F` in `[2^(j-W), 2^j)` of the same critical weight `>= 1 / c`. -/
def H1 : Prop :=
  ∀ (M j W c : ℕ) (H : Finset (List ℕ)) (V : List ℕ → Finset (List ℕ)),
    2 ≤ W → W ≤ j → 0 < c →
    (∀ h1 ∈ H, ∀ h2 ∈ H, h1 <:+ h2 → h1 = h2) →
    (∀ h ∈ H, (∀ e ∈ h, 1 ≤ e) ∧
      let offH := (h.foldr (fun e (p : ℕ × ℕ) => (3 * p.1, p.1 + 2 ^ e * p.2)) (1, 0)).2
      offH ≤ 2 ^ h.sum * M ∧ 3 ^ h.length ∣ (2 ^ h.sum * M - offH) ∧
      ∀ v ∈ V h, (∀ e ∈ v, 1 ≤ e) ∧
        let R := (2 ^ h.sum * M - offH) / 3 ^ h.length
        let offV := (v.foldr (fun e (p : ℕ × ℕ) => (3 * p.1, p.1 + 2 ^ e * p.2)) (1, 0)).2
        2 * 3 ^ v.length ≤ 2 ^ v.length * R ∧
        3 ^ v.length * 2 ^ (j - (W - 1)) ≤ 2 ^ v.sum * R ∧
        2 ^ v.sum * R < 3 ^ v.length * 2 ^ j ∧
        3 ^ v.length ∣ (2 ^ v.sum * R - offV)) →
    (1 : ℚ) ≤ (c : ℚ) * ∑ h ∈ H,
      (((3 ^ h.length : ℕ) : ℚ) / ((2 ^ h.sum : ℕ) : ℚ)) *
      ∑ v ∈ V h, ((3 ^ v.length : ℕ) : ℚ) / ((2 ^ v.sum : ℕ) : ℚ) →
    ∃ F : Finset (List ℕ),
      (∀ w ∈ F, (∀ e ∈ w, 1 ≤ e) ∧
        let offW := (w.foldr (fun e (p : ℕ × ℕ) => (3 * p.1, p.1 + 2 ^ e * p.2)) (1, 0)).2
        3 ^ w.length * 2 ^ (j - W) + offW ≤ 2 ^ w.sum * M ∧
        2 ^ w.sum * M < 3 ^ w.length * 2 ^ j + offW ∧
        3 ^ w.length ∣ (2 ^ w.sum * M - offW)) ∧
      (1 : ℚ) ≤ (c : ℚ) * ∑ w ∈ F, ((3 ^ w.length : ℕ) : ℚ) / ((2 ^ w.sum : ℕ) : ℚ)

/-- Mazur (2026) two-stage unweighted terminal mass survival: there exist universal `(B, q, y, W, c)`
such that every odd non-Syracuse-periodic `M > B` in `M ≡ y (mod 3^q)` admits, at every large scale
`j >= k1`, a suffix-free history family `H` and offset-dominated pure-weight-band terminal families
`V h` whose unweighted terminal mass double sum is at least `1 / c`. -/
def H2 : Prop :=
  ∃ (B q y W c : ℕ), 2 ≤ W ∧ 0 < c ∧
    ∀ M : ℕ, B < M → M % 2 = 1 → M % 3 ^ q = y % 3 ^ q →
      (∀ u : List ℕ, u ≠ [] → (∀ e ∈ u, 1 ≤ e) →
        3 ^ u.length * M +
          (u.foldr (fun e (p : ℕ × ℕ) => (3 * p.1, p.1 + 2 ^ e * p.2)) (1, 0)).2 ≠
          2 ^ u.sum * M) →
      ∃ k1 : ℕ, W ≤ k1 ∧ ∀ j : ℕ, k1 ≤ j →
        ∃ (H : Finset (List ℕ)) (V : List ℕ → Finset (List ℕ)),
          (∀ h1 ∈ H, ∀ h2 ∈ H, h1 <:+ h2 → h1 = h2) ∧
          (∀ h ∈ H, (∀ e ∈ h, 1 ≤ e) ∧
            let offH := (h.foldr (fun e (p : ℕ × ℕ) => (3 * p.1, p.1 + 2 ^ e * p.2)) (1, 0)).2
            offH ≤ 2 ^ h.sum * M ∧ 3 ^ h.length ∣ (2 ^ h.sum * M - offH) ∧
            ∀ v ∈ V h, (∀ e ∈ v, 1 ≤ e) ∧
              let R := (2 ^ h.sum * M - offH) / 3 ^ h.length
              let offV := (v.foldr (fun e (p : ℕ × ℕ) => (3 * p.1, p.1 + 2 ^ e * p.2)) (1, 0)).2
              2 * 3 ^ v.length ≤ 2 ^ v.length * R ∧
              3 ^ v.length * 2 ^ (j - (W - 1)) ≤ 2 ^ v.sum * R ∧
              2 ^ v.sum * R < 3 ^ v.length * 2 ^ j ∧
              3 ^ v.length ∣ (2 ^ v.sum * R - offV)) ∧
          (1 : ℚ) ≤ (c : ℚ) * ∑ h ∈ H,
            (((3 ^ h.length : ℕ) : ℚ) / ((2 ^ h.sum : ℕ) : ℚ)) *
            ∑ v ∈ V h, ((3 ^ v.length : ℕ) : ℚ) / ((2 ^ v.sum : ℕ) : ℚ)

theorem main :
    H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R4_H2_R1_H2_R1.H3 := by
  intro h1 h2
  obtain ⟨B, q, y, W, c, hW2, hc, hcore⟩ := h2
  refine ⟨B, q, y, W, c, by omega, hc, fun M hBM hModd hMy hMnp => ?_⟩
  obtain ⟨k1, hk1, hwin⟩ := hcore M hBM hModd hMy hMnp
  refine ⟨k1, hk1, fun j hj => ?_⟩
  obtain ⟨H, V, hsf, hHV, hmass⟩ := hwin j hj
  exact h1 M j W c H V hW2 (le_trans hk1 hj) hc hsf hHV hmass

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R4_H2_R1_H2_R1_H3_R1
