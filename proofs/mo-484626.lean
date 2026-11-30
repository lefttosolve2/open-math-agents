import OMAStatements.S_mo_484626
import Mathlib

namespace OMA.S_mo_484626

theorem sSup_le_den (x : ℝ) (q : ℚ) (hq : q ∈ Set.Ioo (0:ℚ) 1) : sSup {n | common x q n} ≤ q.den := by
  apply csSup_le'
  intro n hn
  obtain ⟨-, a, ha, b, hb, hno, -, hqab⟩ := hn
  by_contra h
  push Not at h
  exact hno q ⟨hq.1.le, hq.2.le, h.le⟩ hqab

theorem fd_ge (x : ℝ) (q : ℚ) (hq : q ∈ Set.Ioo (0:ℚ) 1) : 1 / ((q.den : ℝ) + 1) ≤ fareyDist x q := by
  unfold fareyDist
  apply one_div_le_one_div_of_le
  · positivity
  · have := sSup_le_den x q hq
    have : ((sSup {n | common x q n} : ℕ) : ℝ) ≤ q.den := by exact_mod_cast this
    linarith

theorem fin_set (N : ℕ) : {q : ℚ | q ∈ Set.Ioo 0 1 ∧ q.den ≤ N}.Finite := by
  have : {q : ℚ | q ∈ Set.Ioo 0 1 ∧ q.den ≤ N} ⊆ (fun p : ℕ × ℕ => (p.1 : ℚ) / p.2) '' ((Finset.range (N+1) ×ˢ Finset.range (N+1) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro q ⟨hq, hd⟩
    refine ⟨(q.num.toNat, q.den), ?_, ?_⟩
    · have hden : (0:ℚ) < q.den := by exact_mod_cast q.den_pos
      have h1 : (q.num : ℚ) / q.den < 1 := by rw [Rat.num_div_den]; exact hq.2
      rw [div_lt_one hden] at h1
      have h2 : q.num < q.den := by exact_mod_cast h1
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
      constructor <;> omega
    · simp only
      have : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.2 hq.1.le)
      have h3 : ((q.num.toNat : ℕ) : ℚ) = q.num := by exact_mod_cast this
      rw [h3, Rat.num_div_den]
  exact (Set.Finite.image _ (Finset.finite_toSet _)).subset this

theorem main_proof : ∀ x ∈ Set.Ioo (0:ℝ) 1, Liouville x → ∀ α : ℝ, 2 < α →
    ¬ ∃ C : ℝ, 0 < C ∧ {q : ℚ | q ∈ Set.Ioo 0 1 ∧
      fareyDist x q ≤ C/(q.den:ℝ)^α}.Infinite := by
  intro x _ _ α hα ⟨C, hC, hinf⟩
  apply hinf
  refine (fin_set (Nat.ceil (2*C))).subset ?_
  rintro q ⟨hq, hle⟩
  refine ⟨hq, ?_⟩
  by_contra hlt
  push Not at hlt
  have hd : (Nat.ceil (2*C) : ℝ) + 1 ≤ q.den := by exact_mod_cast hlt
  have hc := Nat.le_ceil (2*C)
  have hd1 : (1:ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  have hpos : (0:ℝ) < q.den := by linarith
  have h1 := fd_ge x q hq
  have h2 : (q.den:ℝ)^(2:ℝ) ≤ (q.den:ℝ)^α := Real.rpow_le_rpow_of_exponent_le hd1 hα.le
  rw [Real.rpow_two] at h2
  have h3 : 1 / ((q.den : ℝ) + 1) ≤ C / (q.den:ℝ)^α := h1.trans hle
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h3
  nlinarith
end OMA.S_mo_484626

theorem OMA.solution : type_of% @OMA.S_mo_484626.main :=
  OMA.S_mo_484626.main_proof
