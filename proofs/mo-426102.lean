import OMAStatements.S_mo_426102

/-!
Write `A`, `B` for the two processes. The rectangle `0 ≤ k ≤ 1/2 ≤ l ≤ 1` is stable under both,
`A (0, 1) = (0, 1)`, `B (0, 1) = (1/2, 1/2)` and `B (A (1/2, 1/2)) = A (1/2, 1/2)`.

Define steps of level `n` between points of the orbit: level `0` has the single step
`(0, 1) → (1/2, 1/2)`; a step `P → P'` of level `n` gives the steps `A P → A P'` and
`B (A P') → B (A P)` of level `n + 1`. The steps of level `n` form a chain from `(0, 1)` to
`(1/2, 1/2)` (the two halves meet at `A (1/2, 1/2)`), so any property that distinguishes the two
end points distinguishes the two ends of some step (`ivt`).

Along a step `k` increases and `l` decreases, and the size `3 Δk + 2 |Δl|` is multiplied by at
most `5/6` at each level (`step_props`): for `x = Δk`, `y = |Δl|` the process `A` gives
`Δk ≤ x / 2` and `|Δl| ≤ y / 2 + x / 2`.

Apply `ivt` to the property `l - r k > 0`, true at `(0, 1)` and false at `(1/2, 1/2)`. We get a
step of arbitrarily small size with `l - r k > 0` at one end and `≤ 0` at the other. At the end
`T = (k, l)` where it is `≤ 0` we have `r k ≥ l ≥ 1/2`, so `k ≥ 1 / (2 r) > 0`, and
`|l - r k|` is at most `(1 + r)` times the size of the step, hence `|l / k - r| < ε`.
-/

namespace MO426102

open OMA.S_mo_426102

/-- Being in the orbit of `(0, 1)`. -/
abbrev Reach (p : ℝ × ℝ) : Prop :=
  Relation.ReflTransGen (fun x y : ℝ × ℝ => y = aProcess x ∨ y = bProcess x) (0, 1) p

theorem a_fst (p : ℝ × ℝ) : (aProcess p).1 = p.1 / (2 * (1 + p.1)) := rfl

theorem a_snd (p : ℝ × ℝ) : (aProcess p).2 = 1 / 2 + p.2 / (2 * (1 + p.1)) := rfl

theorem b_fst (p : ℝ × ℝ) : (bProcess p).1 = p.2 - 1 / 2 := rfl

theorem b_snd (p : ℝ × ℝ) : (bProcess p).2 = p.1 + 1 / 2 := rfl

theorem a_start : aProcess (0, 1) = (0, 1) := by
  rw [Prod.ext_iff, a_fst, a_snd]
  constructor <;> norm_num

theorem b_start : bProcess (0, 1) = (1 / 2, 1 / 2) := by
  rw [Prod.ext_iff, b_fst, b_snd]
  constructor <;> norm_num

theorem ba_mid : bProcess (aProcess (1 / 2, 1 / 2)) = aProcess (1 / 2, 1 / 2) := by
  rw [Prod.ext_iff, b_fst, b_snd, a_fst, a_snd]
  constructor <;> norm_num

/-- The steps of level `n`. -/
inductive Step : ℕ → ℝ × ℝ → ℝ × ℝ → Prop
  | zero : Step 0 (0, 1) (1 / 2, 1 / 2)
  | a {n : ℕ} {P P' : ℝ × ℝ} : Step n P P' → Step (n + 1) (aProcess P) (aProcess P')
  | ba {n : ℕ} {P P' : ℝ × ℝ} :
      Step n P P' → Step (n + 1) (bProcess (aProcess P')) (bProcess (aProcess P))

theorem ivt (n : ℕ) : ∀ Q : ℝ × ℝ → Prop, ¬ (Q (0, 1) ↔ Q (1 / 2, 1 / 2)) →
    ∃ P P', Step n P P' ∧ ¬ (Q P ↔ Q P') := by
  induction n with
  | zero =>
    intro Q hQ
    exact ⟨_, _, Step.zero, hQ⟩
  | succ n ih =>
    intro Q hQ
    by_cases hm : Q (0, 1) ↔ Q (aProcess (1 / 2, 1 / 2))
    · have h2 : ¬ (Q (bProcess (aProcess (0, 1))) ↔
          Q (bProcess (aProcess (1 / 2, 1 / 2)))) := by
        rw [a_start, b_start, ba_mid]
        intro h3
        exact hQ (hm.trans h3.symm)
      obtain ⟨P, P', hS, hne⟩ := ih (fun p => Q (bProcess (aProcess p))) h2
      exact ⟨_, _, Step.ba hS, fun h4 => hne h4.symm⟩
    · have h2 : ¬ (Q (aProcess (0, 1)) ↔ Q (aProcess (1 / 2, 1 / 2))) := by
        rw [a_start]
        exact hm
      obtain ⟨P, P', hS, hne⟩ := ih (fun p => Q (aProcess p)) h2
      exact ⟨_, _, Step.a hS, hne⟩

/-- The stable rectangle. -/
def InR (p : ℝ × ℝ) : Prop := 0 ≤ p.1 ∧ p.1 ≤ 1 / 2 ∧ 1 / 2 ≤ p.2 ∧ p.2 ≤ 1

theorem inR_a {p : ℝ × ℝ} (h : InR p) : InR (aProcess p) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hd : (0 : ℝ) < 2 * (1 + p.1) := by linarith
  have hq : 0 ≤ p.2 / (2 * (1 + p.1)) := div_nonneg (by linarith) hd.le
  have hq2 : p.2 / (2 * (1 + p.1)) ≤ 1 / 2 := by
    rw [div_le_iff₀ hd]
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [a_fst]
    exact div_nonneg h1 hd.le
  · rw [a_fst, div_le_iff₀ hd]
    linarith
  · rw [a_snd]
    linarith
  · rw [a_snd]
    linarith

theorem inR_b {p : ℝ × ℝ} (h : InR p) : InR (bProcess p) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [b_fst]
    linarith
  · rw [b_fst]
    linarith
  · rw [b_snd]
    linarith
  · rw [b_snd]
    linarith

theorem key_bounds (k l k' l' : ℝ) (hk0 : 0 ≤ k) (hkk : k ≤ k') (hl1 : l ≤ 1) (hl0 : 0 ≤ l)
    (hll : l' ≤ l) :
    0 ≤ k' / (2 * (1 + k')) - k / (2 * (1 + k)) ∧
    k' / (2 * (1 + k')) - k / (2 * (1 + k)) ≤ (k' - k) / 2 ∧
    0 ≤ l / (2 * (1 + k)) - l' / (2 * (1 + k')) ∧
    l / (2 * (1 + k)) - l' / (2 * (1 + k')) ≤ (l - l') / 2 + (k' - k) / 2 := by
  have hk'0 : 0 ≤ k' := le_trans hk0 hkk
  have hk1 : (0 : ℝ) < 1 + k := by linarith
  have hk1' : (0 : ℝ) < 1 + k' := by linarith
  have hD : (0 : ℝ) < 2 * (1 + k) * (1 + k') := by positivity
  have hx : 0 ≤ k' - k := by linarith
  have hy : 0 ≤ l - l' := by linarith
  have e1 : k' / (2 * (1 + k')) - k / (2 * (1 + k)) = (k' - k) / (2 * (1 + k) * (1 + k')) := by
    field_simp
    ring
  have e2 : l / (2 * (1 + k)) - l' / (2 * (1 + k'))
      = ((l - l') * (1 + k) + l * (k' - k)) / (2 * (1 + k) * (1 + k')) := by
    field_simp
    ring
  have p1 := mul_nonneg hx hk0
  have p2 := mul_nonneg hx hk'0
  have p3 := mul_nonneg (mul_nonneg hx hk0) hk'0
  have p4 := mul_nonneg (mul_nonneg hy hk1.le) hk'0
  have p5 := mul_nonneg hx (sub_nonneg.mpr hl1)
  have p6 := mul_nonneg hy hk1.le
  have p7 := mul_nonneg hl0 hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1]
    exact div_nonneg hx hD.le
  · rw [e1, div_le_iff₀ hD]
    nlinarith
  · rw [e2]
    exact div_nonneg (by linarith) hD.le
  · rw [e2, div_le_iff₀ hD]
    nlinarith

theorem step_props {n : ℕ} {P P' : ℝ × ℝ} (h : Step n P P') :
    Reach P ∧ Reach P' ∧ InR P ∧ InR P' ∧ P.1 ≤ P'.1 ∧ P'.2 ≤ P.2 ∧
      3 * (P'.1 - P.1) + 2 * (P.2 - P'.2) ≤ 5 / 2 * (5 / 6) ^ n := by
  induction h with
  | zero =>
    refine ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.single (Or.inr b_start.symm),
      ?_, ?_, ?_, ?_, ?_⟩
    · unfold InR
      norm_num
    · unfold InR
      norm_num
    · show (0 : ℝ) ≤ 1 / 2
      norm_num
    · show (1 / 2 : ℝ) ≤ 1
      norm_num
    · show 3 * ((1 / 2 : ℝ) - 0) + 2 * (1 - 1 / 2) ≤ 5 / 2 * (5 / 6) ^ 0
      norm_num
  | a hS ih =>
    obtain ⟨r1, r2, i1, i2, hk, hl, hs⟩ := ih
    have hb := key_bounds _ _ _ _ i1.1 hk i1.2.2.2 (by linarith [i1.2.2.1]) hl
    refine ⟨r1.tail (Or.inl rfl), r2.tail (Or.inl rfl), inR_a i1, inR_a i2, ?_, ?_, ?_⟩
    · rw [a_fst, a_fst]
      linarith [hb.1]
    · rw [a_snd, a_snd]
      linarith [hb.2.2.1]
    · rw [a_fst, a_fst, a_snd, a_snd, pow_succ]
      linarith [hb.2.1, hb.2.2.2]
  | ba hS ih =>
    obtain ⟨r1, r2, i1, i2, hk, hl, hs⟩ := ih
    have hb := key_bounds _ _ _ _ i1.1 hk i1.2.2.2 (by linarith [i1.2.2.1]) hl
    refine ⟨(r2.tail (Or.inl rfl)).tail (Or.inr rfl), (r1.tail (Or.inl rfl)).tail (Or.inr rfl),
      inR_b (inR_a i2), inR_b (inR_a i1), ?_, ?_, ?_⟩
    · rw [b_fst, b_fst, a_snd, a_snd]
      linarith [hb.2.2.1]
    · rw [b_snd, b_snd, a_fst, a_fst]
      linarith [hb.1]
    · rw [b_fst, b_fst, b_snd, b_snd, a_fst, a_fst, a_snd, a_snd, pow_succ]
      linarith [hb.2.1, hb.2.2.2]

end MO426102

open MO426102 in
theorem OMA.solution : type_of% @OMA.S_mo_426102.main := by
  intro r hr ε hε
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith
  have hδ : (0 : ℝ) < ε / (5 * r * (1 + r)) := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (5 / 6 : ℝ) < 1)
  have hQ : ¬ ((0 : ℝ) < ((0 : ℝ), (1 : ℝ)).2 - r * ((0 : ℝ), (1 : ℝ)).1 ↔
      (0 : ℝ) < ((1 / 2 : ℝ), (1 / 2 : ℝ)).2 - r * ((1 / 2 : ℝ), (1 / 2 : ℝ)).1) := by
    intro h
    have h1 : (0 : ℝ) < 1 / 2 - r * (1 / 2) := h.mp (by norm_num)
    linarith
  obtain ⟨P, P', hS, hne⟩ := ivt n (fun p : ℝ × ℝ => 0 < p.2 - r * p.1) hQ
  obtain ⟨r1, r2, i1, i2, hk, hl, hs⟩ := step_props hS
  have hne2 : ¬ (0 < P.2 - r * P.1 ↔ 0 < P'.2 - r * P'.1) := hne
  have hx : 0 ≤ P'.1 - P.1 := by linarith
  have hy : 0 ≤ P.2 - P'.2 := by linarith
  have hσ : 3 * (P'.1 - P.1) + 2 * (P.2 - P'.2) < 5 / 2 * (ε / (5 * r * (1 + r))) := by
    have h1 := mul_lt_mul_of_pos_left hn (by norm_num : (0 : ℝ) < 5 / 2)
    linarith
  have hrx := mul_nonneg hr0.le hx
  have hry := mul_nonneg hr0.le hy
  have hup : (P.2 - r * P.1) - (P'.2 - r * P'.1)
      ≤ (1 + r) * (3 * (P'.1 - P.1) + 2 * (P.2 - P'.2)) := by nlinarith
  have hdn : 0 ≤ (P.2 - r * P.1) - (P'.2 - r * P'.1) := by nlinarith
  have final : ∀ T : ℝ × ℝ, Reach T → InR T → T.2 - r * T.1 ≤ 0 →
      -((1 + r) * (3 * (P'.1 - P.1) + 2 * (P.2 - P'.2))) ≤ T.2 - r * T.1 →
      ∃ p : ℝ × ℝ,
        Relation.ReflTransGen
          (fun x y : ℝ × ℝ => y = OMA.S_mo_426102.aProcess x ∨ y = OMA.S_mo_426102.bProcess x)
          (0, 1) p ∧ p.1 ≠ 0 ∧ |p.2 / p.1 - (r : ℝ)| < ε := by
    intro T hT hR hg hlow
    have hk0 : 1 / (2 * (r : ℝ)) ≤ T.1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [hR.2.2.1]
    have hkpos : 0 < T.1 := lt_of_lt_of_le (by positivity) hk0
    refine ⟨T, hT, hkpos.ne', ?_⟩
    have e : T.2 / T.1 - r = (T.2 - r * T.1) / T.1 := by
      field_simp
    rw [e, abs_div, abs_of_pos hkpos, div_lt_iff₀ hkpos, abs_of_nonpos hg]
    have h3 : (1 + (r : ℝ)) * (5 / 2 * (ε / (5 * r * (1 + r)))) = ε / (2 * r) := by
      field_simp
    have h4 : ε / (2 * (r : ℝ)) ≤ ε * T.1 := by
      have h := mul_le_mul_of_nonneg_left hk0 hε.le
      calc ε / (2 * (r : ℝ)) = ε * (1 / (2 * (r : ℝ))) := by ring
        _ ≤ ε * T.1 := h
    have h5 : (1 + (r : ℝ)) * (3 * (P'.1 - P.1) + 2 * (P.2 - P'.2))
        < (1 + (r : ℝ)) * (5 / 2 * (ε / (5 * r * (1 + r)))) :=
      mul_lt_mul_of_pos_left hσ (by positivity)
    linarith
  by_cases hP : 0 < P.2 - r * P.1
  · have hP' : P'.2 - r * P'.1 ≤ 0 := by
      by_contra hc
      exact hne2 ⟨fun _ => not_le.mp hc, fun _ => hP⟩
    exact final P' r2 i2 hP' (by linarith)
  · have hP0 : P.2 - r * P.1 ≤ 0 := not_lt.mp hP
    have hP' : 0 < P'.2 - r * P'.1 := by
      by_contra hc
      exact hne2 ⟨fun h => absurd h hP, fun h => absurd h hc⟩
    exact final P r1 i1 hP0 (by linarith)
