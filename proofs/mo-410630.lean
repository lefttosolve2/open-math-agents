import OMAStatements.S_mo_410630

/-!
# Disproof for MathOverflow 410630

Refutes all three disjuncts of `OMA.S_mo_410630.main`:
1. On `G = ℤ` with `g 0 = id`, `g 1 = id`, `g 2 = -id`, and `g r = 0` for `r ≥ 3`, `A6 ℤ g`
   holds while `Unique ℤ g` fails on `1 = 1 + 0` (`B 0 = 1`, `B 1 = 0`).
2. On `G = ℤ × ℤ` with `g 0 (a, b) = (a, 0)`, `g 1 (a, b) = (0, b)`, and `g r = 0` for `r ≥ 2`,
   both `A6 (ℤ × ℤ) g` and `Unique (ℤ × ℤ) g` hold, yet `(1, 1) ∉ Grade (ℤ × ℤ) g 0`,
   and `(0, 1) ∈ Grade (ℤ × ℤ) g 1` satisfies all A6.2 identities without being `0`, refuting `Q3`.
-/

namespace OMA.P_mo_410630

open OMA.S_mo_410630

private def g1 (r : ℕ) : ℤ →+ ℤ :=
  if r = 0 then AddMonoidHom.id ℤ
  else if r = 1 then AddMonoidHom.id ℤ
  else if r = 2 then -AddMonoidHom.id ℤ
  else 0

private lemma g1_A6 : A6 ℤ g1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro A
    exact ⟨3, fun r hr => by
      have h0 : r ≠ 0 := by omega
      have h1 : r ≠ 1 := by omega
      have h2 : r ≠ 2 := by omega
      simp [g1, h0, h1, h2]⟩
  · intro A N hN
    rcases Nat.lt_trichotomy N 2 with hlt | rfl | hgt
    · have hA : A = 0 := by
        have h2 := hN 2 (by omega)
        simp [g1] at h2
        exact h2
      subst hA
      simp [g1]
    · have h2 := hN 2 le_rfl
      simp [g1] at h2
      subst h2
      simp [g1]
    · have hsub : ∑ r ∈ Finset.range N, g1 r A = ∑ r ∈ Finset.range 3, g1 r A := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun r hrN hr3 => ?_
        rw [Finset.mem_range] at hrN hr3
        have hr_ge : r ≥ 3 := by omega
        have h0 : r ≠ 0 := by omega
        have h1 : r ≠ 1 := by omega
        have h2 : r ≠ 2 := by omega
        simp [g1, h0, h1, h2]
      rw [hsub, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero]
      simp [g1]
  · intro lam _ A r
    by_cases h0 : r = 0
    · subst h0; simp [g1, mul_comm]
    · by_cases h1 : r = 1
      · subst h1; simp [g1, h0, mul_comm]
      · by_cases h2 : r = 2
        · subst h2; simp [g1, h0, h1]; ring
        · simp [g1, h0, h1, h2]

private lemma g1_not_unique : ¬ Unique ℤ g1 := by
  intro hU
  let B : ℕ → ℤ := fun r => if r = 0 then 1 else 0
  have hB : ∀ r, B r ∈ Grade ℤ g1 r := by
    intro r
    by_cases h0 : r = 0
    · subst h0; exact ⟨1, by simp [B, g1]⟩
    · exact ⟨0, by simp [B, h0]⟩
  have hsum : (1 : ℤ) = ∑ r ∈ Finset.range 2, B r := by
    simp [B]
  have heq := hU 1 2 B hB hsum 1 (by decide)
  simp [B, g1] at heq

private def proj0 : ℤ × ℤ →+ ℤ × ℤ where
  toFun x := (x.1, 0)
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp

private def proj1 : ℤ × ℤ →+ ℤ × ℤ where
  toFun x := (0, x.2)
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp

private def g2 (r : ℕ) : ℤ × ℤ →+ ℤ × ℤ :=
  if r = 0 then proj0 else if r = 1 then proj1 else 0

private lemma g2_A6 : A6 (ℤ × ℤ) g2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro A
    exact ⟨2, fun r hr => by
      have h0 : r ≠ 0 := by omega
      have h1 : r ≠ 1 := by omega
      simp [g2, h0, h1]⟩
  · intro A N hN
    rcases N with _ | _ | N
    · have h0 := hN 0 le_rfl
      have h1 := hN 1 (by omega)
      simp [g2, proj0, proj1] at h0 h1
      ext <;> simp [h0, h1]
    · have h1 := hN 1 le_rfl
      simp [g2, proj1] at h1
      rw [Finset.sum_range_one]
      ext <;> simp [g2, proj0, h1]
    · have hsub : ∑ r ∈ Finset.range (N + 2), g2 r A = ∑ r ∈ Finset.range 2, g2 r A := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun r hrN hr2 => ?_
        rw [Finset.mem_range] at hrN hr2
        have h0 : r ≠ 0 := by omega
        have h1 : r ≠ 1 := by omega
        simp [g2, h0, h1]
      rw [hsub, Finset.sum_range_succ, Finset.sum_range_one]
      ext <;> simp [g2, proj0, proj1]
  · intro lam hlam A r
    have hlam2 : lam.2 = 0 := by
      have := congrArg Prod.snd hlam
      simpa [g2, proj0] using this.symm
    by_cases h0 : r = 0
    · subst h0
      constructor <;> ext <;> simp [g2, proj0, mul_comm]
    · by_cases h1 : r = 1
      · subst h1
        constructor <;> ext <;> simp [g2, proj1, h0, hlam2]
      · simp [g2, h0, h1]

private lemma g2_unique : Unique (ℤ × ℤ) g2 := by
  intro A N B hB hsum r hrN
  have hB1 : ∀ s, s ≠ 0 → (B s).1 = 0 := by
    intro s hs
    obtain ⟨x, hx⟩ := hB s
    rw [← hx]
    by_cases hs1 : s = 1 <;> simp [g2, proj1, hs, hs1]
  have hB2 : ∀ s, s ≠ 1 → (B s).2 = 0 := by
    intro s hs
    obtain ⟨x, hx⟩ := hB s
    rw [← hx]
    by_cases hs0 : s = 0 <;> simp [g2, proj0, hs, hs0]
  by_cases hr0 : r = 0
  · subst hr0
    have hfst : A.1 = (B 0).1 := by
      have h1 := congrArg (AddMonoidHom.fst ℤ ℤ) hsum
      rw [map_sum] at h1
      change A.1 = ∑ s ∈ Finset.range N, (B s).1 at h1
      have hsingle : ∑ s ∈ Finset.range N, (B s).1 = (B 0).1 := by
        rw [Finset.sum_eq_single 0]
        · intro s _ hs0; exact hB1 s hs0
        · intro hmem; exact absurd (Finset.mem_range.mpr hrN) hmem
      linarith
    ext
    · simp [g2, proj0, hfst]
    · simp [g2, proj0, hB2 0 (by decide)]
  · by_cases hr1 : r = 1
    · subst hr1
      have hsnd : A.2 = (B 1).2 := by
        have h2 := congrArg (AddMonoidHom.snd ℤ ℤ) hsum
        rw [map_sum] at h2
        change A.2 = ∑ s ∈ Finset.range N, (B s).2 at h2
        have hsingle : ∑ s ∈ Finset.range N, (B s).2 = (B 1).2 := by
          rw [Finset.sum_eq_single 1]
          · intro s _ hs1; exact hB2 s hs1
          · intro hmem; exact absurd (Finset.mem_range.mpr hrN) hmem
        linarith
      ext
      · simp [g2, proj1, hB1 1 (by decide)]
      · simp [g2, proj1, hsnd]
    · obtain ⟨x, hx⟩ := hB r
      rw [← hx]
      simp [g2, hr0, hr1]

theorem disproof_body : ¬ (type_of% @OMA.S_mo_410630.main) := by
  rintro (h1 | h2 | h3)
  · exact g1_not_unique (h1 ℤ g1 g1_A6)
  · obtain ⟨x, hx⟩ := h2 (ℤ × ℤ) g2 g2_A6 g2_unique
    have hsnd := congrArg Prod.snd hx
    simp [g2, proj0] at hsnd
  · have hq := h3 (ℤ × ℤ) g2 g2_A6 g2_unique
    let lam : ℤ × ℤ := (0, 1)
    have hlam_mem : lam ∈ Grade (ℤ × ℤ) g2 1 := ⟨(0, 1), by simp [g2, proj1, lam]⟩
    have hlam_id : ∀ (A : ℤ × ℤ) (s : ℕ),
        g2 s (lam * A) = lam * g2 s A ∧ lam * g2 s A = g2 s A * lam := by
      intro A s
      by_cases hs0 : s = 0
      · subst hs0; constructor <;> ext <;> simp [g2, proj0, lam]
      · by_cases hs1 : s = 1
        · subst hs1; constructor <;> ext <;> simp [g2, proj1, hs0, lam, mul_comm]
        · simp [g2, hs0, hs1]
    have h0 := hq 1 (by decide) lam hlam_mem hlam_id
    have hsnd := congrArg Prod.snd h0
    simp [lam] at hsnd

end OMA.P_mo_410630

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_410630.main) :=
  OMA.P_mo_410630.disproof_body
