import OMAStatements.S_oeis_a179651

open Filter Topology

namespace OMA.S_oeis_a179651.Pf

open OMA.S_oeis_a179651

/-- If `n` is practical and `1 ≤ m ≤ n + 1`, then `n * m` is practical: write `k = m q + r`
with `r < m`, represent `q` and `r` by divisors of `n`, and use `m e` for the divisors `e` of `q`. -/
lemma pr_mul {n m : ℕ} (hn : IsPractical n) (hm1 : 1 ≤ m) (hm : m ≤ n + 1) :
    IsPractical (n * m) := by
  have hnm0 : 0 < n * m := Nat.mul_pos hn.1 hm1
  refine ⟨hnm0, fun k hk => ?_⟩
  have hnm : n * m ≠ 0 := hnm0.ne'
  have hmod : k % m < m := Nat.mod_lt k hm1
  have hq : k / m ≤ n := Nat.div_le_of_le_mul (by rw [mul_comm]; exact hk)
  have hr : k % m ≤ n := by omega
  obtain ⟨E, hE, hEs⟩ := hn.2 (k / m) hq
  obtain ⟨R, hR, hRs⟩ := hn.2 (k % m) hr
  have hdisj : Disjoint R (E.image (fun e => m * e)) := by
    rw [Finset.disjoint_left]
    intro d hdR hdI
    obtain ⟨e, heE, rfl⟩ := Finset.mem_image.mp hdI
    have he : 0 < e := Nat.pos_of_mem_divisors (hE heE)
    have h1 : m * e ≤ k % m := by
      rw [← hRs]; exact Finset.single_le_sum (f := fun i => i) (fun i _ => Nat.zero_le i) hdR
    have h3 : m ≤ m * e := Nat.le_mul_of_pos_right m he
    omega
  refine ⟨R ∪ E.image (fun e => m * e), ?_, ?_⟩
  · intro d hd
    rcases Finset.mem_union.mp hd with h | h
    · have := Nat.dvd_of_mem_divisors (hR h)
      exact Nat.mem_divisors.2 ⟨Dvd.dvd.mul_right this m, hnm⟩
    · obtain ⟨e, heE, rfl⟩ := Finset.mem_image.mp h
      have := Nat.dvd_of_mem_divisors (hE heE)
      exact Nat.mem_divisors.2 ⟨by rw [mul_comm n m]; exact Nat.mul_dvd_mul_left m this, hnm⟩
  · rw [Finset.sum_union hdisj, Finset.sum_image
      (by intro x _ y _ h; exact Nat.eq_of_mul_eq_mul_left hm1 h)]
    rw [hRs, ← Finset.mul_sum, hEs]
    exact Nat.mod_add_div k m

/-- An odd number `n ≥ 3` is not practical: `2` is not a sum of distinct odd divisors. -/
lemma odd_not_pr {n : ℕ} (hn : 3 ≤ n) (ho : Odd n) : ¬ IsPractical n := by
  rintro ⟨_, h⟩
  obtain ⟨s, hs, hsum⟩ := h 2 (by omega)
  have hsub : s ⊆ {1} := by
    intro d hd
    have hle : d ≤ 2 := by
      rw [← hsum]; exact Finset.single_le_sum (f := fun i => i) (fun i _ => Nat.zero_le i) hd
    have hdvd : d ∣ n := Nat.dvd_of_mem_divisors (hs hd)
    have hd0 : 0 < d := Nat.pos_of_mem_divisors (hs hd)
    have h12 : d = 1 ∨ d = 2 := by omega
    rcases h12 with h1 | h2
    · simp [h1]
    · subst h2
      obtain ⟨k, hk⟩ := ho
      omega
  have hle : ∑ i ∈ s, i ≤ ∑ i ∈ ({1} : Finset ℕ), i := Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_singleton] at hle
  omega

lemma pr_even {n : ℕ} (hp : IsPractical n) (h2 : 2 ≤ n) : Even n := by
  by_contra h
  rw [Nat.not_even_iff_odd] at h
  have h3 : 3 ≤ n := by
    obtain ⟨k, hk⟩ := h
    omega
  exact odd_not_pr h3 h hp

lemma pr_23 (b : ℕ) : IsPractical (2 * 3 ^ b) := by
  induction b with
  | zero => simpa using two_pow_isPractical 1
  | succ b ih =>
    have h1 : 1 ≤ 3 ^ b := Nat.one_le_pow b 3 (by norm_num)
    have := pr_mul ih (m := 3) (by norm_num) (by omega)
    rw [pow_succ, ← mul_assoc]
    exact this

lemma lt3pow : ∀ n : ℕ, n < 3 ^ n
  | 0 => by norm_num
  | n + 1 => by
    have := lt3pow n
    rw [pow_succ]
    omega

/-- Arbitrarily large twin practical numbers `m`, `m + 2`, of the form
`m = 2^(c+1) u` and `m + 2 = 2 * 3^b * v` with `2^c u + 1 = 3^b v`. -/
lemma twins (M : ℕ) : ∃ m, M ≤ m ∧ IsPractical m ∧ IsPractical (m + 2) := by
  obtain ⟨N, hN⟩ : ∃ N, N = 3 ^ (M + 1) := ⟨_, rfl⟩
  have hMN : M + 1 < N := by rw [hN]; exact lt3pow (M + 1)
  have hN3 : 3 ≤ N := by
    rw [hN, pow_succ]
    have := Nat.one_le_pow M 3 (by norm_num)
    omega
  obtain ⟨c, hc⟩ : ∃ c, c = Nat.log 2 N := ⟨_, rfl⟩
  have hc1 : 2 ^ c ≤ N := by rw [hc]; exact Nat.pow_log_le_self 2 (by omega)
  have hc2 : N < 2 ^ (c + 1) := by rw [hc]; exact Nat.lt_pow_succ_log_self (by norm_num) N
  have : NeZero N := ⟨by omega⟩
  have hcop : Nat.Coprime (2 ^ c) N := by
    rw [hN]; exact Nat.Coprime.pow c (M + 1) (by norm_num)
  obtain ⟨u, hu, hdvd⟩ : ∃ u, u < N ∧ N ∣ 2 ^ c * u + 1 := by
    refine ⟨(-(((2 ^ c : ℕ) : ZMod N)⁻¹)).val, ZMod.val_lt _, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val,
      Nat.cast_one, mul_neg, ZMod.coe_mul_inv_eq_one _ hcop, neg_add_cancel]
  obtain ⟨v, hv⟩ := hdvd
  have hv1 : 1 ≤ v := by
    rcases v with _ | v
    · simp at hv
    · omega
  have hNv : N ≤ N * v := Nat.le_mul_of_pos_right N hv1
  have hu1 : 1 ≤ u := by
    rcases u with _ | u
    · rw [mul_zero, zero_add] at hv
      omega
    · omega
  have h2c : 0 < 2 ^ c := pow_pos (by norm_num) c
  have hvle : v ≤ 2 ^ c := by
    have h1 : N * v ≤ N * 2 ^ c := by
      calc N * v = 2 ^ c * u + 1 := hv.symm
        _ ≤ 2 ^ c * u + 2 ^ c := by omega
        _ = 2 ^ c * (u + 1) := by ring
        _ ≤ 2 ^ c * N := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hu)
        _ = N * 2 ^ c := mul_comm _ _
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have hpu : 2 ^ (c + 1) ≤ 2 ^ (c + 1) * u := Nat.le_mul_of_pos_right _ hu1
  have heq : 2 ^ (c + 1) * u + 2 = 2 * 3 ^ (M + 1) * v := by
    calc 2 ^ (c + 1) * u + 2 = 2 * (2 ^ c * u + 1) := by ring
      _ = 2 * (N * v) := by rw [hv]
      _ = 2 * 3 ^ (M + 1) * v := by rw [hN]; ring
  refine ⟨2 ^ (c + 1) * u, by omega, ?_, ?_⟩
  · exact pr_mul (two_pow_isPractical (c + 1)) hu1 (by omega)
  · rw [heq]
    refine pr_mul (pr_23 (M + 1)) hv1 ?_
    rw [← hN]
    omega

/-- No number `F + j` with `1 ≤ j ≤ B` is practical when `F` is divisible by every
`d ≤ B * B + 1`: the divisors of `F + j` up to `B * B + 1` are those of `j`, and their sum
`σ(j) < σ(j) + 1 ≤ B * B + 1` leaves `σ(j) + 1` unrepresented. -/
lemma no_pr_block (B F j : ℕ) (hF : ∀ d, 0 < d → d ≤ B * B + 1 → d ∣ F)
    (hFge : B * B + 1 ≤ F) (hj1 : 1 ≤ j) (hjB : j ≤ B) : ¬ IsPractical (F + j) := by
  rintro ⟨_, h⟩
  have hσ : ∑ d ∈ j.divisors, d ≤ j * j := by
    calc ∑ d ∈ j.divisors, d ≤ ∑ _d ∈ j.divisors, j :=
          Finset.sum_le_sum (fun d hd => Nat.divisor_le hd)
      _ = j.divisors.card * j := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ j * j := Nat.mul_le_mul_right _ (Nat.card_divisors_le_self j)
  have hjj : j * j ≤ B * B := Nat.mul_le_mul hjB hjB
  obtain ⟨s, hs, hsum⟩ := h (∑ d ∈ j.divisors, d + 1) (by omega)
  have hsub : s ⊆ j.divisors := by
    intro d hd
    have hdpos : 0 < d := Nat.pos_of_mem_divisors (hs hd)
    have hdle : d ≤ ∑ d ∈ j.divisors, d + 1 := by
      rw [← hsum]; exact Finset.single_le_sum (f := fun i => i) (fun i _ => Nat.zero_le i) hd
    have hdm : d ∣ F + j := Nat.dvd_of_mem_divisors (hs hd)
    have hdf : d ∣ F := hF d hdpos (by omega)
    have hdi : d ∣ j := (Nat.dvd_add_right hdf).mp hdm
    exact Nat.mem_divisors.2 ⟨hdi, by omega⟩
  have hle : ∑ i ∈ s, i ≤ ∑ i ∈ j.divisors, i := Finset.sum_le_sum_of_subset hsub
  omega

lemma big_gap (B : ℕ) : ∃ n, B < a n := by
  classical
  have hinf : (Set.ofPred IsPractical).Infinite := infinite_practicals
  obtain ⟨F, hFdef⟩ : ∃ F, F = (B * B + 1).factorial := ⟨_, rfl⟩
  have hF : ∀ d, 0 < d → d ≤ B * B + 1 → d ∣ F := fun d hd hdle => by
    rw [hFdef]; exact Nat.dvd_factorial hd hdle
  have hFge : B * B + 1 ≤ F := by rw [hFdef]; exact Nat.self_le_factorial _
  obtain ⟨c, hcdef⟩ : ∃ c, c = Nat.count IsPractical (F + 1) := ⟨_, rfl⟩
  have hp1 : IsPractical 1 := by simpa using two_pow_isPractical 0
  have hnp0 : ¬ IsPractical 0 := fun h => lt_irrefl 0 h.1
  have hc2 : Nat.count IsPractical 2 = 1 := by
    show Nat.count IsPractical (0 + 1 + 1) = 1
    rw [Nat.count_succ, Nat.count_succ, Nat.count_zero]
    simp [hp1, hnp0]
  have hc1 : 1 ≤ c := by
    have := Nat.count_monotone IsPractical (show 2 ≤ F + 1 by omega)
    omega
  have hlow : practical (c - 1) < F + 1 := Nat.nth_lt_of_lt_count (by omega)
  have hhigh : F + 1 ≤ practical c := by rw [hcdef]; exact Nat.le_nth_count hinf (F + 1)
  have hpc : IsPractical (practical c) := Nat.nth_mem_of_infinite hinf c
  have hbig : F + B + 1 ≤ practical c := by
    by_contra hlt
    push_neg at hlt
    apply no_pr_block B F (practical c - F) hF hFge (by omega) (by omega)
    have : F + (practical c - F) = practical c := by omega
    rw [this]
    exact hpc
  refine ⟨c - 1, ?_⟩
  show B < practical (c - 1 + 1) - practical (c - 1)
  have : c - 1 + 1 = c := by omega
  rw [this]
  omega

end OMA.S_oeis_a179651.Pf

open OMA.S_oeis_a179651 OMA.S_oeis_a179651.Pf

theorem OMA.solution : type_of% @OMA.S_oeis_a179651.main := by
  classical
  have hinf : (Set.ofPred IsPractical).Infinite := infinite_practicals
  have hmono : StrictMono practical := Nat.nth_strictMono hinf
  have hmem : ∀ n, IsPractical (practical n) := Nat.nth_mem_of_infinite hinf
  have hpos : ∀ n, 1 ≤ practical n := fun n => (hmem n).1
  have hge2 : ∀ n, 1 ≤ n → 2 ≤ practical n := fun n hn => by
    have := hmono (show 0 < n by omega)
    have := hpos 0
    omega
  have hgap : ∀ n, 1 ≤ n → 2 ≤ a n := by
    intro n hn
    have h1 : practical n < practical (n + 1) := hmono (show n < n + 1 by omega)
    obtain ⟨x, hx⟩ := pr_even (hmem n) (hge2 n hn)
    obtain ⟨y, hy⟩ := pr_even (hmem (n + 1)) (hge2 (n + 1) (by omega))
    show 2 ≤ practical (n + 1) - practical n
    omega
  have hfreq : ∃ᶠ n in atTop, (a n : ℝ) ≤ 2 := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨m, hm, hp1, hp2⟩ := twins (practical N + 1)
    have hc : practical (Nat.count IsPractical m) = m := Nat.nth_count hp1
    refine ⟨Nat.count IsPractical m, ?_, ?_⟩
    · by_contra h
      push_neg at h
      have := hmono h
      omega
    · have hme : Even m := pr_even hp1 (by have := hpos N; omega)
      have hodd : ¬ IsPractical (m + 1) := by
        apply odd_not_pr (by have := hpos N; omega)
        obtain ⟨k, hk⟩ := hme
        exact ⟨k, by omega⟩
      have hc2 : Nat.count IsPractical (m + 1 + 1) = Nat.count IsPractical m + 1 := by
        rw [Nat.count_succ, Nat.count_succ]
        simp [hp1, hodd]
      have hc3 : practical (Nat.count IsPractical m + 1) = m + 2 := by
        rw [← hc2]
        exact Nat.nth_count hp2
      show ((practical (Nat.count IsPractical m + 1) - practical (Nat.count IsPractical m) : ℕ)
        : ℝ) ≤ 2
      rw [hc3, hc]
      norm_num
  have hbdd : IsBoundedUnder (· ≥ ·) atTop (fun n => (a n : ℝ)) :=
    isBoundedUnder_of_eventually_ge (a := 0) (Eventually.of_forall (fun n => Nat.cast_nonneg _))
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun n => (a n : ℝ)) :=
    IsCoboundedUnder.of_frequently_le hfreq
  refine ⟨le_antisymm (Filter.liminf_le_of_frequently_le hfreq hbdd) ?_, ?_⟩
  · apply Filter.le_liminf_of_le hcobdd
    rw [Filter.eventually_atTop]
    exact ⟨1, fun n hn => by exact_mod_cast hgap n hn⟩
  · rintro ⟨B, hB⟩
    obtain ⟨n, hn⟩ := big_gap B
    have := hB ⟨n, rfl⟩
    omega
