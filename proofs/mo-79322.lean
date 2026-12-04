import OMAStatements.S_mo_79322
import Mathlib

open OMA.S_mo_79322

theorem OMA.mem79322 (n : ℕ) (hn : 0 < n) (d : ℕ) : d ∈ pairedDivisors n ↔ d ∣ n := by
  unfold OMA.S_mo_79322.pairedDivisors
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro (⟨-, h⟩ | ⟨e, ⟨-, he⟩, rfl⟩)
    · exact h
    · exact Nat.div_dvd_of_dvd he
  · intro hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hn
    by_cases hle : d ≤ n.sqrt
    · exact Or.inl ⟨⟨hd0, hle⟩, hd⟩
    · right
      obtain ⟨e, rfl⟩ := hd
      have he0 : 0 < e := Nat.pos_of_mul_pos_left hn |> fun h => by
        rcases Nat.eq_zero_or_pos e with h0 | h0
        · rw [h0, mul_zero] at hn
          exact absurd hn (lt_irrefl 0)
        · exact h0
      have hlt : (d * e).sqrt < d := not_le.1 hle
      have hele : e ≤ (d * e).sqrt := by
        rw [Nat.le_sqrt]
        have h1 : (d * e).sqrt * (d * e).sqrt ≤ d * e := Nat.sqrt_le _
        by_contra hcon
        have h2 : d * e < e * e := not_le.1 hcon
        have h3 : d < e := lt_of_mul_lt_mul_right h2 (Nat.zero_le e)
        have h4 : (d * e).sqrt < e := hlt.trans h3
        have h5 : d * e < ((d * e).sqrt + 1) * ((d * e).sqrt + 1) := Nat.lt_succ_sqrt _
        have h6 : ((d * e).sqrt + 1) * ((d * e).sqrt + 1) ≤ d * e :=
          Nat.mul_le_mul (Nat.succ_le_of_lt hlt) (Nat.succ_le_of_lt h4)
        omega
      exact ⟨e, ⟨⟨he0, hele⟩, Dvd.intro_left d rfl⟩, Nat.mul_div_cancel _ he0⟩

theorem OMA.solution : type_of% @OMA.S_mo_79322.main := by
  intro n m hn
  refine ⟨OMA.mem79322 n hn, fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩
  · have h1 := Finset.max'_mem _ h
    rw [Finset.mem_filter, OMA.mem79322 n hn] at h1
    exact h1
  · rintro d ⟨hd, hdm⟩
    exact Finset.le_max' _ d (Finset.mem_filter.2 ⟨(OMA.mem79322 n hn d).2 hd, hdm⟩)
  · have h1 := Finset.min'_mem _ h
    rw [Finset.mem_filter, OMA.mem79322 n hn] at h1
    exact h1
  · rintro d ⟨hd, hdm⟩
    exact Finset.min'_le _ d (Finset.mem_filter.2 ⟨(OMA.mem79322 n hn d).2 hd, hdm⟩)
