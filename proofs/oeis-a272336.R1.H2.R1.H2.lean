import OMAReductions.R_oeis_a272336_R1_H2_R1

/-! A root of -6 modulo n gives the binary form [n, 2r, (r²+6)/n].
Gauss reduction leaves x²+6y² and 2x²+3y². The latter misses 7 modulo 8.
The reduction algorithm is adapted from @MrSeizy's merged
`reductions/OeisA280831.conjecture.R1.H2.R1.lean`. -/

-- Credit: @deepqntm
namespace A272336Binary

private theorem reduce (n a b c x y : ℤ) (ha : 0 < a) (hdet : a * c = b ^ 2 + 6)
    (hrep : n = a * x ^ 2 + 2 * b * x * y + c * y ^ 2) :
    ∃ A B C X Y : ℤ, 0 < A ∧ -A ≤ 2 * B ∧ 2 * B ≤ A ∧ A ≤ C ∧
      A * C = B ^ 2 + 6 ∧ n = A * X ^ 2 + 2 * B * X * Y + C * Y ^ 2 := by
  let k := (b + a / 2) / a
  let B := b - a * k
  let C := c - 2 * b * k + a * k ^ 2
  have centered : B = (b + a / 2) % a - a / 2 := by
    dsimp [B, k]
    have := Int.mul_ediv_add_emod (b + a / 2) a
    omega
  have lo := Int.emod_nonneg (b + a / 2) ha.ne'
  have hi := Int.emod_lt_of_pos (b + a / 2) ha
  have det : a * C = B ^ 2 + 6 := by dsimp [B, C]; linear_combination hdet
  have rep : n = a * (x + k * y) ^ 2 + 2 * B * (x + k * y) * y + C * y ^ 2 := by
    dsimp [B, C]
    linear_combination hrep
  by_cases ordered : a ≤ C
  · exact ⟨a, B, C, x + k * y, y, ha, by omega, by omega, ordered, det, rep⟩
  have hC : 0 < C := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le h, sq_nonneg B]
  exact reduce n C B a y (x + k * y) hC (by rw [mul_comm]; exact det)
    (by linear_combination rep)
termination_by a.toNat
decreasing_by exact (Int.toNat_lt_toNat ha).mpr (lt_of_not_ge ordered)

private theorem classify {a b c : ℤ} (ha : 0 < a) (hl : -a ≤ 2 * b) (hu : 2 * b ≤ a)
    (hc : a ≤ c) (hd : a * c = b ^ 2 + 6) :
    (a = 1 ∧ b = 0 ∧ c = 6) ∨ (a = 2 ∧ b = 0 ∧ c = 3) := by
  have bound : 3 * a ^ 2 ≤ 24 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ a + 2 * b by omega),
      mul_nonneg ha.le (sub_nonneg.mpr hc)]
  have ha2 : a ≤ 2 := by
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ a - 3 by omega) (show 0 ≤ a + 3 by omega)]
  have hb₁ : -1 ≤ b := by omega
  have hb₂ : b ≤ 1 := by omega
  interval_cases a <;> interval_cases b <;> norm_num at hd ⊢ <;> omega

theorem principal_form (n : ℕ) (hn : n % 8 = 7) (hs : IsSquare (-6 : ZMod n)) :
    ∃ u v : ℕ, n = u ^ 2 + 6 * v ^ 2 := by
  obtain ⟨s, hs⟩ := hs
  obtain ⟨r, rfl⟩ := ZMod.intCast_surjective s
  have divides : (n : ℤ) ∣ r ^ 2 + 6 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    linear_combination -hs
  obtain ⟨c, hc⟩ := divides
  have hnpos : 0 < (n : ℤ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨a, b, d, x, y, ha, hl, hu, hd, det, rep⟩ :=
    reduce n n r c 1 0 hnpos hc.symm (by ring)
  rcases classify ha hl hu hd det with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine ⟨x.natAbs, y.natAbs, ?_⟩
    exact_mod_cast (show (n : ℤ) = (x.natAbs : ℤ) ^ 2 + 6 * (y.natAbs : ℤ) ^ 2 by
      simpa only [Int.natAbs_pow_two, one_mul, mul_zero, zero_mul, add_zero] using rep)
  · have impossible : ∀ i j : ZMod 8, 2 * i ^ 2 + 3 * j ^ 2 ≠ 7 := by decide
    have n8 : (n : ZMod 8) = 7 := by
      calc
        (n : ZMod 8) = ((n % 8 : ℕ) : ZMod 8) := by simp
        _ = 7 := by rw [hn]; rfl
    have eq8 := congrArg (fun t : ℤ => (t : ZMod 8)) rep
    push_cast at eq8
    exact (impossible (x : ZMod 8) (y : ZMod 8) (by simpa [n8] using eq8.symm)).elim

end A272336Binary

theorem OMA.solution : OMA.R_oeis_a272336_R1_H2_R1.H2 :=
  A272336Binary.principal_form
