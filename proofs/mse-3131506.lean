import OMAStatements.S_mse_3131506

-- Credit: @Oceanswave
/-! Direct proof of `mse-3131506`: for a Goldbach pair `a + b = 2n`, `max a b` is a prime in
`[n, 2n - 2]` (strictly above `n` when `n` is composite); for a Legendre witness `r`, `q ≤ r`
yields `q * n² < p * (n + 2)²`. -/

theorem OMA.solution : type_of% @OMA.S_mse_3131506.main := by
  refine ⟨fun n a b ha hb hab => ?_, fun n p q r hn hp1 hp2 hr1 hr2 hr hgap => ?_⟩
  · have ha2 := ha.two_le; have hb2 := hb.two_le
    by_cases h : a ≤ b
    · refine ⟨b, hb, by omega, by omega, fun hnp => ?_⟩
      by_contra hle; exact hnp (by rwa [show n = b by omega])
    · refine ⟨a, ha, by omega, by omega, fun hnp => ?_⟩
      by_contra hle; exact hnp (by rwa [show n = a by omega])
  · have hqr : q ≤ r := by by_contra! h; exact hgap r (by omega) h hr
    calc q * n ^ 2 ≤ r * n ^ 2 := Nat.mul_le_mul_right _ hqr
      _ < (n + 2) ^ 2 * n ^ 2 := mul_lt_mul_of_pos_right hr2 (by positivity)
      _ ≤ (n + 2) ^ 2 * p := Nat.mul_le_mul_left _ hp1
      _ = p * (n + 2) ^ 2 := mul_comm _ _
