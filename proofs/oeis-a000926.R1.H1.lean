import OMAReductions.R_oeis_a000926_R1

-- Step oeis-a000926.R1.H1: hypothesis H1 of reduction oeis-a000926.R1
-- Credit: @ehsanmok

namespace A926H1

/-- Bool checker: no pair `a < b` with forced `c = (n - a b) / (a + b) > b`. -/
def noRep (n : ℕ) : Bool :=
  (List.range (n + 1)).all fun a => (List.range (n / a + 1)).all fun b =>
    !(decide (0 < a) && decide (a < b) && decide (a * b < n) && ((n - a * b) % (a + b) == 0) &&
      decide (b < (n - a * b) / (a + b)))

theorem noRep_sound (n : ℕ) (h : noRep n = true) :
    ¬ ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ n = a * b + b * c + c * a := by
  rintro ⟨a, b, c, ha, hab, hbc, hn⟩
  have hab' : a * b < n := by nlinarith
  have hc : n - a * b = c * (a + b) := by
    rw [hn, show a * b + b * c + c * a = a * b + c * (a + b) by ring, Nat.add_sub_cancel_left]
  have hpos : 0 < a + b := by omega
  have haN : a < n + 1 := by nlinarith
  have hbN : b < n / a + 1 := by
    have : b ≤ n / a := (Nat.le_div_iff_mul_le ha).2 (by nlinarith)
    omega
  unfold noRep at h
  rw [List.all_eq_true] at h
  have h1 := h a (List.mem_range.2 haN)
  rw [List.all_eq_true] at h1
  have h2 := h1 b (List.mem_range.2 hbN)
  rw [hc, Nat.mul_div_cancel _ hpos, Nat.mul_mod_left] at h2
  simp [ha, hab, hab', hbc] at h2

theorem checks : ∀ n ∈ OMA.S_oeis_a000926.knownIdoneal, noRep n = true := by
  decide +kernel

end A926H1

theorem OMA.solution : OMA.R_oeis_a000926_R1.H1 := by
  intro n hn
  have h0 : (0 : ℕ) ∉ OMA.S_oeis_a000926.knownIdoneal := by decide +kernel
  refine ⟨Nat.pos_of_ne_zero fun h => h0 (h ▸ hn), A926H1.noRep_sound n (A926H1.checks n hn)⟩
