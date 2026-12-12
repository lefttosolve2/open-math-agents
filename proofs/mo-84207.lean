import OMAStatements.S_mo_84207
import Mathlib

/-!
# Proof of MO 84207: Erdős's pigeonhole divisibility bound

Writing each positive integer `x ∈ {1, ..., n}` uniquely as `2^k * (2 * q + 1)` gives `q < (n + 1) / 2`.
Any subset `S ⊆ {1, ..., n}` of cardinality `> (n + 1) / 2` contains two distinct elements with
the same odd part `2 * q + 1`, so one divides the other.
-/

private def oddHalf : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then oddHalf ((n + 1) / 2) else (n + 1) / 2
termination_by x => x

private lemma oddHalf_spec : ∀ x : ℕ, 0 < x →
    ∃ k : ℕ, x = 2 ^ k * (2 * oddHalf x + 1) := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    rcases x with _ | m
    · omega
    · by_cases hev : (m + 1) % 2 = 0
      · have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (by omega) (by norm_num)
        have hpos : 0 < (m + 1) / 2 := by omega
        obtain ⟨k, hk⟩ := ih ((m + 1) / 2) hlt hpos
        refine ⟨k + 1, ?_⟩
        rw [oddHalf, if_pos hev]
        calc
          m + 1 = 2 * ((m + 1) / 2) := by omega
          _ = 2 * (2 ^ k * (2 * oddHalf ((m + 1) / 2) + 1)) := congrArg (2 * ·) hk
          _ = 2 ^ (k + 1) * (2 * oddHalf ((m + 1) / 2) + 1) := by ring
      · refine ⟨0, ?_⟩
        rw [oddHalf, if_neg hev]
        omega

private lemma oddHalf_lt : ∀ {n x : ℕ}, 0 < x → x ≤ n → oddHalf x < (n + 1) / 2 := by
  intro n x hx hxn
  obtain ⟨k, hk⟩ := oddHalf_spec x hx
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2 : 2 * oddHalf x + 1 ≤ x := by
    calc
      2 * oddHalf x + 1 = 1 * (2 * oddHalf x + 1) := (Nat.one_mul _).symm
      _ ≤ 2 ^ k * (2 * oddHalf x + 1) := Nat.mul_le_mul_right _ h1
      _ = x := hk.symm
  omega

theorem OMA.solution : type_of% @OMA.S_mo_84207.main := by
  intro n S hS hcard
  have hmaps : ∀ x ∈ S, oddHalf x ∈ Finset.range ((n + 1) / 2) := by
    intro x hx
    have hmem := Finset.mem_Icc.mp (hS hx)
    exact Finset.mem_range.mpr (oddHalf_lt hmem.1 hmem.2)
  have hlt : (Finset.range ((n + 1) / 2)).card < S.card := by
    simpa [Finset.card_range] using hcard
  obtain ⟨a, ha, b, hb, hab, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  have ha_pos : 0 < a := (Finset.mem_Icc.mp (hS ha)).1
  have hb_pos : 0 < b := (Finset.mem_Icc.mp (hS hb)).1
  obtain ⟨ka, hka⟩ := oddHalf_spec a ha_pos
  obtain ⟨kb, hkb⟩ := oddHalf_spec b hb_pos
  rw [← heq] at hkb
  rcases le_total ka kb with hkab | hkba
  · refine ⟨a, ha, b, hb, hab, ?_⟩
    rw [hka, hkb]
    exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 hkab) _
  · refine ⟨b, hb, a, ha, hab.symm, ?_⟩
    rw [hka, hkb]
    exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 hkba) _
