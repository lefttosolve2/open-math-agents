import OMAStatements.S_mo_79322
import Mathlib

namespace OMA.Aux79322

theorem mem_paired (n : ℕ) (hn : 0 < n) (d : ℕ) :
    d ∈ OMA.S_mo_79322.pairedDivisors n ↔ d ∣ n := by
  unfold OMA.S_mo_79322.pairedDivisors
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro (⟨_, h⟩ | ⟨e, ⟨_, he⟩, rfl⟩)
    · exact h
    · exact Nat.div_dvd_of_dvd he
  · intro hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hn
    by_cases hds : d ≤ n.sqrt
    · exact Or.inl ⟨⟨hd0, hds⟩, hd⟩
    · right
      have hds' : n.sqrt < d := Nat.lt_of_not_le hds
      obtain ⟨e, rfl⟩ := hd
      have he0 : 0 < e := by
        rcases Nat.eq_zero_or_pos e with h | h
        · subst h
          simp at hn
        · exact h
      refine ⟨e, ⟨⟨he0, ?_⟩, Dvd.intro_left d rfl⟩, ?_⟩
      · by_contra hes
        have hes' : (d * e).sqrt < e := Nat.lt_of_not_le hes
        have h1 : (d * e).sqrt + 1 ≤ d := hds'
        have h2 : (d * e).sqrt + 1 ≤ e := hes'
        have h3 : d * e < ((d * e).sqrt + 1) * ((d * e).sqrt + 1) := Nat.lt_succ_sqrt (d * e)
        have h4 := Nat.mul_le_mul h1 h2
        exact absurd h4 (not_le.mpr h3)
      · exact Nat.mul_div_left d he0

end OMA.Aux79322

theorem OMA.solution : type_of% @OMA.S_mo_79322.main := by
  intro n m hn
  refine ⟨OMA.Aux79322.mem_paired n hn, ?_, ?_⟩
  · intro h
    constructor
    · have hmem := Finset.max'_mem _ h
      rw [Finset.mem_filter] at hmem
      exact ⟨(OMA.Aux79322.mem_paired n hn _).mp hmem.1, hmem.2⟩
    · intro d hd
      apply Finset.le_max'
      rw [Finset.mem_filter]
      exact ⟨(OMA.Aux79322.mem_paired n hn d).mpr hd.1, hd.2⟩
  · intro h
    constructor
    · have hmem := Finset.min'_mem _ h
      rw [Finset.mem_filter] at hmem
      exact ⟨(OMA.Aux79322.mem_paired n hn _).mp hmem.1, hmem.2⟩
    · intro d hd
      apply Finset.min'_le
      rw [Finset.mem_filter]
      exact ⟨(OMA.Aux79322.mem_paired n hn d).mpr hd.1, hd.2⟩
