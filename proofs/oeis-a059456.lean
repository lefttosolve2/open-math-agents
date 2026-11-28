import OMAStatements.S_oeis_a059456
import Mathlib

open OMA.S_oeis_a059456 in
theorem OMA.solution : type_of% @OMA.S_oeis_a059456.main := by
  have hK : ∀ q, Kept q ↔ (q.Prime ∧ ¬ ∃ p : Fin q, Kept p.val ∧ ∃ k : ℕ, 1 ≤ k ∧
      q = 2 ^ k * (p.val + 1) - 1 ∧ ∀ j ∈ Finset.Icc 1 k, (2 ^ j * (p.val + 1) - 1).Prime) := by
    intro q
    conv_lhs => rw [Kept]
  have chain : ∀ q, q.Prime → IsSafePrime q → ∃ p, p < q ∧ p.Prime ∧ ¬ IsSafePrime p ∧
      ∃ k, 1 ≤ k ∧ q = 2 ^ k * (p + 1) - 1 ∧
        ∀ j ∈ Finset.Icc 1 k, (2 ^ j * (p + 1) - 1).Prime := by
    intro q
    induction q using Nat.strong_induction_on with
    | _ q ih =>
      intro hq hs
      have hr := hs.2
      have hq2 : q ≠ 2 := by
        rintro rfl
        norm_num at hr
      have hodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
      by_cases hs' : IsSafePrime ((q - 1) / 2)
      · obtain ⟨p, hpl, hpp, hps, k, hk, he, hall⟩ := ih ((q - 1) / 2) (by omega) hr hs'
        have h1 : 1 ≤ 2 ^ k * (p + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
        have h2 : 2 ^ (k + 1) * (p + 1) = 2 * (2 ^ k * (p + 1)) := by ring
        have hqe : q = 2 ^ (k + 1) * (p + 1) - 1 := by omega
        refine ⟨p, by omega, hpp, hps, k + 1, by omega, hqe, ?_⟩
        intro j hj
        rw [Finset.mem_Icc] at hj
        rcases Nat.lt_or_ge j (k + 1) with h | h
        · exact hall j (Finset.mem_Icc.mpr ⟨hj.1, by omega⟩)
        · have hjk : j = k + 1 := by omega
          rw [hjk, ← hqe]
          exact hq
      · refine ⟨(q - 1) / 2, by omega, hr, hs', 1, le_rfl, by omega, ?_⟩
        intro j hj
        rw [Finset.mem_Icc] at hj
        have hj1 : j = 1 := by omega
        have hqe : 2 ^ 1 * ((q - 1) / 2 + 1) - 1 = q := by omega
        rw [hj1, hqe]
        exact hq
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rw [hK]
    constructor
    · rintro ⟨hq, hno⟩
      refine ⟨hq, fun hs => hno ?_⟩
      obtain ⟨p, hpl, hpp, hps, k, hk, he, hall⟩ := chain q hq hs
      exact ⟨⟨p, hpl⟩, (ih p hpl).mpr ⟨hpp, hps⟩, k, hk, he, hall⟩
    · rintro ⟨hq, hns⟩
      refine ⟨hq, ?_⟩
      rintro ⟨p, hkp, k, hk, he, hall⟩
      apply hns
      refine ⟨hq, ?_⟩
      have hpp : p.val.Prime := ((ih p.val p.isLt).mp hkp).1
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have h1 : 1 ≤ 2 ^ k' * (p.val + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have h2 : 2 ^ (k' + 1) * (p.val + 1) = 2 * (2 ^ k' * (p.val + 1)) := by ring
      have e2 : (q - 1) / 2 = 2 ^ k' * (p.val + 1) - 1 := by omega
      rw [e2]
      rcases Nat.eq_zero_or_pos k' with rfl | hk'
      · simpa using hpp
      · exact hall k' (Finset.mem_Icc.mpr ⟨hk', by omega⟩)
