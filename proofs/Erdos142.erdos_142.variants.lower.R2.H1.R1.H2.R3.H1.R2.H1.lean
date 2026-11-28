import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R2
open Finset

/-
Lifting lemma: a progression with nonzero step among the residues modulo p > 2N of a set
S inside [1, N] comes from a progression with positive step in S. Three consecutive
residues x, y, z satisfy x + z = 2y modulo p, hence in the integers because both sides
are below p; so the lifts form an integer progression with a nonzero step, and a negative
step gives the reversed progression. An elementary lemma, nothing new.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R2.H1 := by
  rintro k N p S hk hp hss ⟨a, d, hd0, had⟩
  have hSle : ∀ x ∈ S, x ≤ N := fun x hx => (mem_Icc.1 (hss hx)).2
  have h : ∀ i < k, ∃ x ∈ S, (x : ZMod p) = a + (i : ZMod p) * d := by
    intro i hi
    have := had i hi
    simpa using this
  choose! x hxS hx using h
  have hr : ∀ i, i + 2 < k → x i + x (i + 2) = 2 * x (i + 1) := by
    intro i hi
    have hz : ((x i + x (i + 2) : ℕ) : ZMod p) = ((2 * x (i + 1) : ℕ) : ZMod p) := by
      push_cast
      rw [hx i (by omega), hx (i + 2) hi, hx (i + 1) (by omega)]
      push_cast
      ring
    have := (ZMod.natCast_eq_natCast_iff' _ _ p).1 hz
    have h1 := hSle _ (hxS i (by omega))
    have h2 := hSle _ (hxS (i + 2) hi)
    have h3 := hSle _ (hxS (i + 1) (by omega))
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  set δ : ℤ := (x 1 : ℤ) - x 0 with hδ
  have hl : ∀ i, i + 1 < k →
      (x i : ℤ) = x 0 + i * δ ∧ (x (i + 1) : ℤ) = x 0 + (i + 1) * δ := by
    intro i
    induction i with
    | zero => intro _; simp [hδ]
    | succ n ih =>
      intro hn
      obtain ⟨_, h2⟩ := ih (by omega)
      have hr := hr n (by omega)
      have hr' : (x n : ℤ) + x (n + 2) = 2 * x (n + 1) := by exact_mod_cast hr
      refine ⟨by push_cast; linarith, ?_⟩
      have e1 := (ih (by omega)).1
      push_cast
      linarith
  have ha : ∀ i < k, (x i : ℤ) = x 0 + i * δ := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0; simp
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [(hl j (by omega)).2]
      push_cast
      ring
  have hdn : δ ≠ 0 := by
    intro h0
    have : x 1 = x 0 := by omega
    have e1 := hx 1 (by omega)
    have e0 := hx 0 (by omega)
    rw [this, e0] at e1
    simp at e1
    exact hd0 e1
  rcases lt_or_gt_of_ne hdn with hneg | hpos
  · refine ⟨x (k - 1), x 0 - x 1, by omega, ?_⟩
    intro i hi
    have ky : x (k - 1) + i * (x 0 - x 1) = x (k - 1 - i) := by
      zify [show x 1 ≤ x 0 by omega]
      rw [ha (k - 1) (by omega), ha (k - 1 - i) (by omega)]
      push_cast [show 1 ≤ k by omega, show i ≤ k - 1 by omega]
      rw [hδ]
      ring
    rw [ky]
    exact hxS _ (by omega)
  · refine ⟨x 0, x 1 - x 0, by omega, ?_⟩
    intro i hi
    have ky : x 0 + i * (x 1 - x 0) = x i := by
      zify [show x 0 ≤ x 1 by omega]
      rw [ha i hi, hδ]
    rw [ky]
    exact hxS i hi
