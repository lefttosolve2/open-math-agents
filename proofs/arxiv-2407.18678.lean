import OMAStatements.S_arxiv_2407_18678

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_18678.main := by
  intro a r ha hthreshold
  let q : ℤ := 4 * a - 1
  let b : ℤ := 8 * a - 1
  have hq : 3 ≤ q := by dsimp [q]; omega
  have hb : 0 < b := by dsimp [b]; omega
  have hex : ∃ n : ℕ, 4 * r < q * (b + (n : ℤ) + 1)^2 := by
    refine ⟨(4 * r).natAbs, ?_⟩
    have hr : 4 * r ≤ ((4 * r).natAbs : ℤ) := Int.le_natAbs
    calc
      4 * r < b + ((4 * r).natAbs : ℤ) + 1 := by omega
      _ ≤ (b + ((4 * r).natAbs : ℤ) + 1)^2 := Int.le_self_sq _
      _ ≤ q * (b + ((4 * r).natAbs : ℤ) + 1)^2 :=
        le_mul_of_one_le_left (sq_nonneg _) (by omega)
  let n := Nat.find hex
  let s : ℤ := b + (n : ℤ)
  have hbs : b ≤ s := le_add_of_nonneg_right (Int.natCast_nonneg n)
  have hs : 0 < s := hb.trans_le hbs
  have hnext : 4 * r < q * (s + 1)^2 := Nat.find_spec hex
  have hlower : q * s^2 ≤ 4 * r := by
    change q * (b + (n : ℤ))^2 ≤ 4 * r
    cases hn : n with
    | zero => simpa [q, b] using hthreshold
    | succ m =>
      have hm : m < Nat.find hex := by
        change m < n
        rw [hn]
        exact Nat.lt_succ_self m
      simpa only [Nat.cast_succ, add_assoc] using le_of_not_gt (Nat.find_min hex hm)
  have hoverlap : q * (s + 1)^2 ≤ 4 * s^2 * a - 4 := by
    apply sub_nonneg.mp
    calc
      0 ≤ (s - b) * (s + 1) + (q - 3) :=
        add_nonneg (mul_nonneg (sub_nonneg.mpr hbs) (by omega)) (sub_nonneg.mpr hq)
      _ = 4 * s^2 * a - 4 - q * (s + 1)^2 := by dsimp [b, q]; ring
  have hcast : (s.toNat : ℤ) = s := Int.toNat_of_nonneg hs.le
  refine ⟨s.toNat, by omega, ?_, ?_⟩
  · rw [hcast]
    exact hnext.le.trans hoverlap
  · rw [hcast]
    calc
      4 * s^2 * a - s^2 = q * s^2 := by dsimp [q]; ring
      _ ≤ 4 * r := hlower
