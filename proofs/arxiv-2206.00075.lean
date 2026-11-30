import OMAStatements.S_arxiv_2206_00075

open OMA.S_arxiv_2206_00075

private lemma band_unique {b d x y : ℤ}
    (hx : x ∈ Set.Ico b (b + d)) (hy : y ∈ Set.Ico b (b + d))
    (h : d ∣ x - y) : x = y := by
  obtain ⟨hxb, hxd⟩ := hx
  obtain ⟨hyb, hyd⟩ := hy
  rcases le_total y x with hle | hle
  · have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) h
    omega
  · have h' : d ∣ y - x := by simpa only [neg_sub] using dvd_neg.mpr h
    have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) h'
    omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_00075.main := by
  intro M N b hM hN
  let k : ℤ := (M.gcd N : ℤ)
  let m := M / k
  let n := N / k
  let A := Int.gcdA M N
  let B := Int.gcdB M N
  have hk : 0 < k := by
    exact Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_left N (ne_of_gt hM))
  have hm : m * k = M := Int.ediv_mul_cancel (Int.gcd_dvd_left M N)
  have hn : n * k = N := Int.ediv_mul_cancel (Int.gcd_dvd_right M N)
  have hnp : 0 < n := by
    by_contra! h
    have : n * k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hk.le
    omega
  have hBez : k = M * A + N * B := Int.gcd_eq_gcd_ab M N
  constructor
  · rintro ⟨i, y, x⟩ ⟨j, z, w⟩ h
    change (i.val : ℤ) + M * y.val - N * x = (j.val : ℤ) + M * z.val - N * w at h
    have hij : (i.val : ℤ) = (j.val : ℤ) := by
      apply band_unique (b := 0) (d := k)
      · exact ⟨by simp, by
          change (i.val : ℤ) < 0 + (M.gcd N : ℤ)
          rw [zero_add]
          exact_mod_cast i.isLt⟩
      · exact ⟨by simp, by
          change (j.val : ℤ) < 0 + (M.gcd N : ℤ)
          rw [zero_add]
          exact_mod_cast j.isLt⟩
      · refine ⟨n * (x - w) - m * (y.val - z.val), ?_⟩
        linear_combination h - (x - w) * hn + (y.val - z.val) * hm
    have hxy : M * (y.val - z.val) = N * (x - w) := by
      linear_combination h - hij
    have hyz : y.val = z.val := by
      refine band_unique y.property z.property ⟨A * (x - w) + B * (y.val - z.val), ?_⟩
      apply mul_left_cancel₀ (ne_of_gt hk)
      linear_combination (y.val - z.val) * hBez + A * hxy -
        (A * (x - w) + B * (y.val - z.val)) * hn
    have hxw : x = w := by
      rw [hyz, sub_self, mul_zero, eq_comm, mul_eq_zero] at hxy
      exact sub_eq_zero.mp (hxy.resolve_left (ne_of_gt hN))
    have hs : i = j := Fin.ext (by exact_mod_cast hij)
    have hr : y = z := Subtype.ext hyz
    rw [hs, hr, hxw]
  · intro t
    let i := t % k
    let s := t / k
    let q := (s * A - b) / n
    let y := b + (s * A - b) % n
    have hi : 0 ≤ i := Int.emod_nonneg _ (ne_of_gt hk)
    have hil : i < k := Int.emod_lt_of_pos _ hk
    have hiy : (i.toNat : ℤ) = i := Int.toNat_of_nonneg hi
    have hyt : b ≤ y := le_add_of_nonneg_right (Int.emod_nonneg _ (ne_of_gt hnp))
    have hyb : y < b + n := add_lt_add_of_le_of_lt le_rfl (Int.emod_lt_of_pos _ hnp)
    refine ⟨⟨⟨i.toNat, by exact Int.ofNat_lt.mp (hiy.symm ▸ hil)⟩, ⟨y, hyt, hyb⟩,
      -s * B - m * q⟩, ?_⟩
    change (i.toNat : ℤ) + M * y - N * (-s * B - m * q) = t
    rw [hiy]
    have hty : y + n * q = s * A := by
      have hd := Int.emod_add_mul_ediv (s * A - b) n
      change (s * A - b) % n + n * q = s * A - b at hd
      change b + (s * A - b) % n + n * q = s * A
      omega
    have hts : i + k * s = t := Int.emod_add_mul_ediv t k
    have hmn : N * m = M * n := by linear_combination n * hm - m * hn
    linear_combination hts - s * hBez + M * hty + q * hmn
