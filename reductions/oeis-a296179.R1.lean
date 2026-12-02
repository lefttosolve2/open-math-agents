import OMAStatements.S_oeis_a296179

/-!
The two crossings can disagree only when a full-turn angle lies in the
closed interval from the outer angle at k+2 to the reflected angle at k.
The endpoints matter: the outer crossing uses a strict inequality, whereas
the inner crossing uses a floor. H1 gives termination with an explicit bound.
For the underlying geometric comparison, see Wolfdieter Lang,
Notes on the Discrete Theodorus Spiral, section C, https://oeis.org/A296181/a296181.pdf.
-/

namespace OMA.R_oeis_a296179_R1

open OMA.S_oeis_a296179

/-- After a square number of increments the outer angle is at least half
the square root of their number. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m → (m : ℝ) / 2 ≤ phi (m ^ 2 + 1)

/-- No positive whole-turn angle falls in the closed gap. -/
def H2 : Prop := ∀ k n : ℕ, 1 ≤ k → 1 ≤ n →
    phi (k + 2) ≤ 2 * Real.pi * n → phiHat k < 2 * Real.pi * n

lemma phi_step {k : ℕ} (hk : 1 ≤ k) : phi (k + 1) = phi k + alpha k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [phi, Nat.succ_sub_one]
  rw [Finset.sum_Icc_succ_top (by omega)]

private lemma reflected {k : ℕ} (hk : 1 ≤ k) : phiHat k = phi (k + 1) + alpha k := by
  unfold phiHat
  linarith [phi_step hk]

private lemma outer_le_inner {k : ℕ} (hk : 1 ≤ k) : phi (k + 2) ≤ phiHat k := by
  rw [reflected hk, phi_step (show 1 ≤ k + 1 by omega)]
  apply add_le_add_right
  apply Real.arctan_strictMono.monotone
  apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by exact_mod_cast hk))
  exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)

private theorem two_step_offset (growth : H1) (gap : H2) (n : ℕ) :
    b (n + 1) + 2 = bp (n + 1) := by
  let t : ℝ := 2 * Real.pi * (n + 1 : ℕ)
  have ht : 0 < t := by dsimp [t]; positivity
  have hex : ∃ k : ℕ, 0 < k ∧ t < phi (k + 1) := by
    obtain ⟨m, hm⟩ := exists_nat_gt (2 * t + 1)
    have hpos : (0 : ℝ) < m := by linarith
    have hm₁ : 1 ≤ m := by exact_mod_cast hpos
    exact ⟨m ^ 2, by positivity, by linarith [growth m hm₁]⟩
  let K := Nat.find hex
  have hK : 0 < K ∧ t < phi (K + 1) := Nat.find_spec hex
  have hmin (j : ℕ) (hj : 0 < j) (hjK : j < K) : phi (j + 1) ≤ t := by
    exact le_of_not_gt fun h => Nat.find_min hex hjK ⟨hj, h⟩
  have hK₂ : 2 ≤ K := by
    by_contra! h
    have h1 : K = 1 := by omega
    have hfirst : phi 2 = Real.arctan 1 := by norm_num [phi, alpha]
    have hlt : t < Real.arctan 1 := by simpa only [h1, hfirst] using hK.2
    have hn : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    have htπ : 2 * Real.pi ≤ t := by dsimp [t]; nlinarith [Real.pi_pos]
    linarith [Real.arctan_lt_pi_div_two 1, Real.pi_pos]
  let k := K - 1
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hkK : k + 1 = K := by dsimp [k]; omega
  have hbefore := hmin k hk (by omega)
  have hafter : t < phi (k + 2) := by simpa only [← hkK] using hK.2
  have hlow : t < phiHat k := hafter.trans_le (outer_le_inner hk)
  have hhigh : phiHat k < t + 2 * Real.pi := by
    rw [reflected hk]
    linarith [Real.arctan_lt_pi_div_two (1 / Real.sqrt k), Real.pi_pos,
      show alpha k = Real.arctan (1 / Real.sqrt k) from rfl]
  have hden : 0 < 2 * Real.pi := by positivity
  have hinner : ⌊phiHat k / (2 * Real.pi)⌋ = ((n + 1 : ℕ) : ℤ) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor
    · apply (le_div_iff₀ hden).mpr
      dsimp [t] at hlow
      push_cast at hlow
      linarith
    · apply (div_lt_iff₀ hden).mpr
      dsimp [t] at hhigh
      push_cast at hhigh
      linarith
  have hfirstInner : sInf {j : ℕ | 0 < j ∧
      ⌊phiHat j / (2 * Real.pi)⌋ = ((n + 1 : ℕ) : ℤ)} = k := by
    apply le_antisymm (Nat.sInf_le (show 0 < k ∧ _ from ⟨hk, hinner⟩))
    apply le_csInf (show {j : ℕ | 0 < j ∧
      ⌊phiHat j / (2 * Real.pi)⌋ = ((n + 1 : ℕ) : ℤ)}.Nonempty from ⟨k, hk, hinner⟩)
    rintro j ⟨hj, hfloor⟩
    by_contra! hjk
    have hjbefore := hmin (j + 1) (by omega) (by omega)
    have hlt := gap j (n + 1) hj (by omega) hjbefore
    have hlo := (Int.floor_eq_iff.mp hfloor).1
    apply (not_le_of_gt hlt)
    have := (le_div_iff₀ hden).mp hlo
    push_cast at this ⊢
    linarith
  have houter' : sInf {j : ℕ | 0 < j ∧ t < phi (j + 1)} = K := by
    apply le_antisymm (Nat.sInf_le hK)
    exact le_csInf hex (fun _ h => Nat.find_min' hex h)
  have houter : bp (n + 1) = K := by
    simpa only [bp, t, Nat.cast_add, Nat.cast_one] using houter'
  rw [houter]
  change (sInf {j : ℕ | 0 < j ∧ ⌊phiHat j / (2 * Real.pi)⌋ = ((n + 1 : ℕ) : ℤ)}) - 1 + 2 = K
  rw [hfirstInner]
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a296179.main := by
  intro growth gap n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  have h₁ := two_step_offset growth gap j
  have h₂ := two_step_offset growth gap (j + 1)
  change b (j + 1 + 1) - b (j + 1) = bp (j + 1 + 1) - bp (j + 1)
  omega

end OMA.R_oeis_a296179_R1
