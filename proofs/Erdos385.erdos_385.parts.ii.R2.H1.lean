import OMAReductions.R_Erdos385_erdos_385_parts_ii_R2

/-!
Step `H1` of reduction `Erdos385.erdos_385.parts.ii.R2` (Erdős 385): the bridge from the witness core
"for every `M` there is eventually a composite `m < n` with `n + M ≤ m + p(m)`" to
`F(n) - n → ∞`, where `F(n) = sSup {m + p(m) : m < n, m composite}` and `p(m) = m.minFac`.

Mathematical content. The set defining `F n` is nonempty (it contains the witness `m + p(m)`) and
bounded above by `2n`, since `m < n` and `p(m) ≤ m`. Hence its supremum dominates every member
(`le_csSup`), so for the witness of the core

  `F(n) ≥ m + p(m) ≥ n + M`,

i.e. `F(n) - n ≥ M`. As `M` was arbitrary, `F(n) - n → ∞`. The step is the comparison "the extremal
value is at least any exhibited member", which is what turns the individual witnesses of the core into
the divergence of the truncated maximum; the open core `H2` is untouched.
-/

open Filter

theorem OMA.solution : OMA.R_Erdos385_erdos_385_parts_ii_R2.H1 := by
  intro H
  rw [tendsto_atTop]
  intro M
  filter_upwards [H M] with n hn
  obtain ⟨m, hcomp, hmn, hM⟩ := hn
  have hm0 : 0 < m := by have := hcomp.1; omega
  have hbdd : BddAbove {k + k.minFac | (k < n) (_ : k.Composite)} := by
    refine bddAbove_def.mpr ⟨2 * n, ?_⟩
    rintro x ⟨k, hkn, hkc, hkx⟩
    subst hkx
    have hk0 : 0 < k := by have := hkc.1; omega
    have := Nat.minFac_le hk0
    omega
  have hmem : m + m.minFac ∈ {k + k.minFac | (k < n) (_ : k.Composite)} := ⟨m, hmn, hcomp, rfl⟩
  have hkey : m + m.minFac ≤ Erdos385.F n := le_csSup hbdd hmem
  omega
