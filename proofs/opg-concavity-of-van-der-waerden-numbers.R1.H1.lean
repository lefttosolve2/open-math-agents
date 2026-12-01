import OMAReductions.R_opg_concavity_of_van_der_waerden_numbers_R1
import Mathlib

/-!
# Proof of `opg-concavity-of-van-der-waerden-numbers.R1.H1`

Upper bound `w(k+1,2) ≤ 2k+2`: on `[1,2k+2]` either `1..k+1` or `k+2..2k+2` is all red, or each
block has a blue point and those two points are a blue 2-term progression.

Lower bound `w(k,3) ≥ 2k+2`: the set defining `w(k,3)` is nonempty by the Hales-Jewett theorem
(the sum map sends a monochromatic combinatorial line to a monochromatic progression), and for
`n ≤ 2k+1` the colouring that is blue exactly on `{k, k+1, 2k+1}` has no red `k`-term and no blue
3-term progression in `[1,n]`.
-/

namespace OMA.VdWConcavityR1H1

/-- Finite van der Waerden bound, from the Hales-Jewett theorem. -/
lemma exists_bound (K : ℕ) (hK : 0 < K) : ∃ N : ℕ, 0 < N ∧ ∀ color : ℕ → Bool,
    ∃ c : Bool, ∃ b s : ℕ, 0 < s ∧ ∀ x < K, b + 1 + x * s ≤ N ∧ color (b + 1 + x * s) = c := by
  classical
  obtain ⟨ι, _inst, hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin K) Bool
  refine ⟨Fintype.card ι * K + 1, by omega, fun color => ?_⟩
  obtain ⟨l, c, hl⟩ := hι (fun v => color (∑ i, (v i : ℕ) + 1))
  set S : Finset ι := Finset.univ.filter (fun i => l.idxFun i = none) with hS
  have hSpos : 0 < S.card :=
    Finset.card_pos.mpr ⟨l.proper.choose, by simp [hS, l.proper.choose_spec]⟩
  have key : ∀ x : Fin K, ∑ i, ((l x i : Fin K) : ℕ)
      = ∑ i ∈ Sᶜ, ((l ⟨0, hK⟩ i : Fin K) : ℕ) + (x : ℕ) * S.card := by
    intro x
    rw [← Finset.sum_add_sum_compl S, add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      simp only [hS, Finset.compl_filter, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hi
      rw [Combinatorics.Line.apply_some ha, Combinatorics.Line.apply_some ha]
    · rw [Finset.sum_congr rfl (g := fun _ => (x : ℕ)), Finset.sum_const, smul_eq_mul, mul_comm]
      intro i hi
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [Combinatorics.Line.apply_none _ _ _ hi]
  refine ⟨c, ∑ i ∈ Sᶜ, ((l ⟨0, hK⟩ i : Fin K) : ℕ), S.card, hSpos, fun x hx => ?_⟩
  have hk := key ⟨x, hx⟩
  have hc := hl ⟨x, hx⟩
  simp only at hc hk
  have hle : ∑ i, ((l ⟨x, hx⟩ i : Fin K) : ℕ) ≤ Fintype.card ι * K := by
    calc ∑ i, ((l ⟨x, hx⟩ i : Fin K) : ℕ) ≤ ∑ _i : ι, K :=
          Finset.sum_le_sum (fun i _ => (l ⟨x, hx⟩ i).isLt.le)
      _ = Fintype.card ι * K := by simp
  constructor
  · omega
  · rw [hk] at hc
    convert hc using 2
    ring

end OMA.VdWConcavityR1H1

open OMA.S_opg_concavity_of_van_der_waerden_numbers OMA.VdWConcavityR1H1 in
theorem OMA.solution : OMA.R_opg_concavity_of_van_der_waerden_numbers_R1.H1 := by
  intro k hk
  have hup : w (k + 1) 2 ≤ 2 * k + 2 := by
    apply Nat.sInf_le
    refine ⟨by omega, fun color => ?_⟩
    by_cases h1 : ∀ i < k + 1, color (1 + i) = true
    · left
      exact ⟨1, 1, one_pos, one_pos, fun i hi => ⟨by omega, by simpa using h1 i hi⟩⟩
    by_cases h2 : ∀ i < k + 1, color (k + 2 + i) = true
    · left
      exact ⟨k + 2, 1, by omega, one_pos, fun i hi => ⟨by omega, by simpa using h2 i hi⟩⟩
    push_neg at h1 h2
    obtain ⟨i, hi, hci⟩ := h1
    obtain ⟨j, hj, hcj⟩ := h2
    right
    refine ⟨1 + i, k + 1 + j - i, by omega, by omega, fun t ht => ?_⟩
    interval_cases t
    · exact ⟨by omega, by simpa using hci⟩
    · have e : 1 + i + 1 * (k + 1 + j - i) = k + 2 + j := by omega
      rw [e]
      exact ⟨by omega, by simpa using hcj⟩
  have hlow : 2 * k + 2 ≤ w k 3 := by
    obtain ⟨N, hN0, hN⟩ := exists_bound k (by omega)
    have hne : {n : ℕ | 0 < n ∧ ∀ color : ℕ → Bool,
        hasProgression color n k true ∨ hasProgression color n 3 false}.Nonempty := by
      refine ⟨N, hN0, fun color => ?_⟩
      obtain ⟨c, b, s, hs, hc⟩ := hN color
      cases c
      · right
        exact ⟨b + 1, s, by omega, hs, fun i hi => hc i (by omega)⟩
      · left
        exact ⟨b + 1, s, by omega, hs, fun i hi => hc i hi⟩
    unfold w
    apply le_csInf hne
    rintro n ⟨hn0, hn⟩
    by_contra hlt
    push_neg at hlt
    let col : ℕ → Bool := fun j => !(decide (j = k) || decide (j = k + 1) || decide (j = 2 * k + 1))
    rcases hn col with ⟨a, d, ha, hd, h⟩ | ⟨a, d, ha, hd, h⟩
    · have hB : ∀ i < k, a + i * d ≠ k ∧ a + i * d ≠ k + 1 ∧ a + i * d ≠ 2 * k + 1 := by
        intro i hi
        have := (h i hi).2
        simp only [col, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at this
        exact ⟨this.1.1, this.1.2, this.2⟩
      have hlast := (h (k - 1) (by omega)).1
      rcases (show d = 1 ∨ d = 2 ∨ 3 ≤ d by omega) with rfl | rfl | hd3
      · rcases (show a ≤ k ∨ a = k + 1 ∨ a = k + 2 by omega) with h1 | rfl | rfl
        · exact (hB (k - a) (by omega)).1 (by omega)
        · exact (hB 0 (by omega)).2.1 (by omega)
        · exact (hB (k - 1) (by omega)).2.2 (by omega)
      · by_cases hp : (k - a) % 2 = 0
        · exact (hB ((k - a) / 2) (by omega)).1 (by omega)
        · exact (hB ((k + 1 - a) / 2) (by omega)).2.1 (by omega)
      · have hm : 3 * (k - 1) ≤ (k - 1) * d := by nlinarith
        have hk3 : k = 3 := by omega
        subst hk3
        have h3 : a + 2 * d ≤ n := by simpa using hlast
        have had : a = 1 ∧ d = 3 := by omega
        obtain ⟨rfl, rfl⟩ := had
        exact (hB 1 (by norm_num)).2.1 (by norm_num)
    · have hB : ∀ i < 3, a + i * d = k ∨ a + i * d = k + 1 ∨ a + i * d = 2 * k + 1 := by
        intro i hi
        have := (h i hi).2
        simp [col] at this
        tauto
      have h0 := hB 0 (by norm_num)
      have h1 := hB 1 (by norm_num)
      have h2 := hB 2 (by norm_num)
      simp only [zero_mul, add_zero, one_mul] at h0 h1
      omega
  omega
