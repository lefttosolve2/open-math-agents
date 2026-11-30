import OMAStatements.S_mo_50831
import Mathlib

namespace OMA.P50831

open OMA.S_mo_50831

def C (m : ℕ) : Prop := 2 ∉ Nat.digits 3 m

theorem C_iff (m : ℕ) : C m ↔ m % 3 ≠ 2 ∧ C (m / 3) := by
  rcases Nat.eq_zero_or_pos m with h | hm
  · subst h
    simp [C]
  · unfold C
    rw [Nat.digits_def' (by norm_num) hm]
    simp only [List.mem_cons, not_or]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1 h.symm, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1 h.symm, h2⟩

theorem C_zero : C 0 := by
  simp [C]

theorem no_ap : ∀ z x y : ℕ, C x → C y → C z → x + y = 2 * z → x = y := by
  intro z
  induction z using Nat.strong_induction_on with
  | _ z ih =>
    intro x y hx hy hz hxy
    rcases Nat.eq_zero_or_pos z with h0 | hzpos
    · omega
    · rw [C_iff] at hx hy hz
      have h1 : x / 3 + y / 3 = 2 * (z / 3) := by omega
      have h2 : x % 3 = y % 3 := by omega
      have h3 := ih (z / 3) (by omega) (x / 3) (y / 3) hx.2 hy.2 hz.2 h1
      omega

theorem make_ap : ∀ m : ℕ, ∃ a b : ℕ, C a ∧ C b ∧ a + m = 2 * b ∧ a ≤ b ∧ b ≤ m ∧
    (¬ C m → a < b ∧ b < m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | hm
    · subst h0
      exact ⟨0, 0, C_zero, C_zero, rfl, le_refl 0, le_refl 0, fun h => absurd C_zero h⟩
    · obtain ⟨a0, b0, ha0, hb0, hab0, hle0, hle1, himp⟩ := ih (m / 3) (by omega)
      by_cases hr : m % 3 = 2
      · refine ⟨3 * a0, 3 * b0 + 1, ?_, ?_, by omega, by omega, by omega, fun _ => by omega⟩
        · rw [C_iff]
          refine ⟨by omega, ?_⟩
          have e : 3 * a0 / 3 = a0 := by omega
          rw [e]
          exact ha0
        · rw [C_iff]
          refine ⟨by omega, ?_⟩
          have e : (3 * b0 + 1) / 3 = b0 := by omega
          rw [e]
          exact hb0
      · refine ⟨3 * a0 + m % 3, 3 * b0 + m % 3, ?_, ?_, by omega, by omega, by omega, ?_⟩
        · rw [C_iff]
          refine ⟨by omega, ?_⟩
          have e : (3 * a0 + m % 3) / 3 = a0 := by omega
          rw [e]
          exact ha0
        · rw [C_iff]
          refine ⟨by omega, ?_⟩
          have e : (3 * b0 + m % 3) / 3 = b0 := by omega
          rw [e]
          exact hb0
        · intro hnc
          have hnc' : ¬ C (m / 3) := by
            intro h
            exact hnc ((C_iff m).mpr ⟨hr, h⟩)
          have := himp hnc'
          omega

theorem cantor_eq (k : ℕ) : cantor k = true ↔ C (k - 1) := by
  unfold cantor C
  simp

theorem key (n : ℕ) :
    (∃ a ∈ (List.range' 1 n).filter cantor, ∃ b ∈ (List.range' 1 n).filter cantor,
      a + (n + 1) = 2 * b) ↔ ¬ C n := by
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩ hc
    rw [List.mem_filter, List.mem_range'_1, cantor_eq] at ha hb
    obtain ⟨⟨ha1, ha2⟩, ha3⟩ := ha
    obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hb
    have := no_ap (b - 1) (a - 1) n ha3 hc hb3 (by omega)
    omega
  · intro hnc
    obtain ⟨a, b, ha, hb, hab, _, _, himp⟩ := make_ap n
    have hlt := himp hnc
    refine ⟨a + 1, ?_, b + 1, ?_, by omega⟩
    · rw [List.mem_filter, List.mem_range'_1, cantor_eq]
      refine ⟨by omega, ?_⟩
      simpa using ha
    · rw [List.mem_filter, List.mem_range'_1, cantor_eq]
      refine ⟨by omega, ?_⟩
      simpa using hb

theorem solution_aux : ∀ n : ℕ, greedyList n = (List.range' 1 n).filter cantor := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [greedyList, ih, List.range'_concat, List.filter_append, Nat.one_mul]
    by_cases hc : C n
    · have hno : ¬ (∃ a ∈ (List.range' 1 n).filter cantor, ∃ b ∈ (List.range' 1 n).filter cantor,
          a + (n + 1) = 2 * b) := by
        rw [key]
        exact fun h => h hc
      rw [if_neg hno]
      have hcn : cantor (1 + n) = true := by
        rw [cantor_eq]
        simpa [Nat.add_sub_cancel_left] using hc
      rw [List.filter_cons_of_pos hcn, List.filter_nil, Nat.add_comm 1 n]
    · have hyes : (∃ a ∈ (List.range' 1 n).filter cantor, ∃ b ∈ (List.range' 1 n).filter cantor,
          a + (n + 1) = 2 * b) := by
        rw [key]
        exact hc
      rw [if_pos hyes]
      have hcn : ¬ cantor (1 + n) = true := by
        rw [cantor_eq]
        simpa [Nat.add_sub_cancel_left] using hc
      rw [List.filter_cons_of_neg hcn, List.filter_nil, List.append_nil]

end OMA.P50831

theorem OMA.solution : type_of% @OMA.S_mo_50831.main := by
  exact OMA.P50831.solution_aux
