import OMAStatements.S_oeis_a179651

/-!
Proof of the two recorded facts about the gaps between practical numbers.

* Every practical number other than `1` is even, so all gaps after the first are at least `2`.
* If `n` is practical and `1 ≤ m ≤ n + 1`, then `n * m` is practical (split `t = m * q + r`).
  Hence `2 * (2 ^ 2 ^ r - 1)` is practical for all `r` (multiply by `2 ^ 2 ^ r + 1` at each step),
  and together with the practical number `2 ^ (2 ^ r + 1)` it gives infinitely many gaps equal to `2`.
* If `d * m` has every prime factor of `m` larger than `σ(d) + 1` (and `m > 1`), it is not practical:
  `σ(d) + 1` would have to be a sum of distinct divisors of `d`. With `N = (Q!)^2` and `Q = B^2 + 1`,
  each of `N + 1, ..., N + B` has this shape (`N + i = i * (N / i + 1)`), which gives a gap larger than `B`.
Joint work of MELBKIMT and Claude.
-/

namespace OMA.P_oeis_a179651

open OMA.S_oeis_a179651 Filter

theorem le_sum_of_mem {s : Finset ℕ} {e : ℕ} (he : e ∈ s) : e ≤ ∑ i ∈ s, i :=
  Finset.single_le_sum (f := fun i => i) (fun i _ => Nat.zero_le i) he

theorem one_practical : IsPractical 1 := by
  refine ⟨Nat.one_pos, fun m hm => ?_⟩
  interval_cases m
  · exact ⟨∅, Finset.empty_subset _, by simp⟩
  · exact ⟨{1}, by simp, by simp⟩

theorem not_practical_of_odd {n : ℕ} (hn : 1 < n) (hodd : ¬ 2 ∣ n) : ¬ IsPractical n := by
  rintro ⟨_, h⟩
  obtain ⟨s, hs, hsum⟩ := h 2 (by omega)
  have hsub : s ⊆ {1} := by
    intro e he
    have hle : e ≤ 2 := (le_sum_of_mem he).trans_eq hsum
    have hd : e ∣ n := Nat.dvd_of_mem_divisors (hs he)
    have hpos : 0 < e := Nat.pos_of_mem_divisors (hs he)
    have h2 : e ≠ 2 := by
      rintro rfl
      exact hodd hd
    rw [Finset.mem_singleton]
    omega
  have h1 := Finset.sum_le_sum_of_subset (f := fun i => i) hsub
  simp only [Finset.sum_singleton] at h1
  omega

theorem practical_mul {n m : ℕ} (hn : IsPractical n) (hm1 : 1 ≤ m) (hm : m ≤ n + 1) :
    IsPractical (n * m) := by
  obtain ⟨hn0, hrep⟩ := hn
  have hmpos : 0 < m := hm1
  have hnm : 0 < n * m := Nat.mul_pos hn0 hmpos
  refine ⟨hnm, fun t ht => ?_⟩
  have hq : t / m ≤ n := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact ht)
  have hmod := Nat.mod_lt t hmpos
  have hr : t % m ≤ n := by omega
  obtain ⟨S, hS, hSsum⟩ := hrep (t % m) hr
  obtain ⟨T, hT, hTsum⟩ := hrep (t / m) hq
  have hinj : Set.InjOn (fun d => m * d) (T : Set ℕ) :=
    fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hmpos hxy
  have hdisj : Disjoint S (T.image (fun d => m * d)) := by
    rw [Finset.disjoint_left]
    intro e heS heT
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp heT
    have hdpos : 0 < d := Nat.pos_of_mem_divisors (hT hd)
    have hle : m * d ≤ t % m := (le_sum_of_mem heS).trans_eq hSsum
    have hmd : m ≤ m * d := Nat.le_mul_of_pos_right m hdpos
    omega
  refine ⟨S ∪ T.image (fun d => m * d), ?_, ?_⟩
  · intro e he
    rcases Finset.mem_union.mp he with he | he
    · exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors (hS he)).mul_right m, hnm.ne'⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
      refine Nat.mem_divisors.mpr ⟨?_, hnm.ne'⟩
      rw [Nat.mul_comm n m]
      exact Nat.mul_dvd_mul_left m (Nat.dvd_of_mem_divisors (hT hd))
  · rw [Finset.sum_union hdisj, Finset.sum_image hinj, hSsum, ← Finset.mul_sum, hTsum]
    exact Nat.mod_add_div t m

theorem two_le_pow_pow (r : ℕ) : 2 ≤ 2 ^ 2 ^ r := by
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ 2 ^ r := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow

theorem practical_Q (r : ℕ) : IsPractical (2 * (2 ^ 2 ^ r - 1)) := by
  induction r with
  | zero => simpa using two_pow_isPractical 1
  | succ r ih =>
    have hX := two_le_pow_pow r
    have key : 2 * (2 ^ 2 ^ (r + 1) - 1) = 2 * (2 ^ 2 ^ r - 1) * (2 ^ 2 ^ r + 1) := by
      rw [show 2 ^ (r + 1) = 2 ^ r * 2 from pow_succ 2 r, pow_mul]
      obtain ⟨Y, hY⟩ : ∃ Y, 2 ^ 2 ^ r = Y + 2 := ⟨2 ^ 2 ^ r - 2, by omega⟩
      rw [hY]
      have e1 : (Y + 2) ^ 2 - 1 = (Y + 1) * (Y + 3) :=
        Nat.sub_eq_of_eq_add (by ring)
      rw [e1, show Y + 2 - 1 = Y + 1 by omega]
      ring
    rw [key]
    exact practical_mul ih (by omega) (by omega)

theorem twin_Q (r : ℕ) : IsPractical (2 * (2 ^ 2 ^ r - 1) + 2) := by
  have hX := two_le_pow_pow r
  have e : 2 * (2 ^ 2 ^ r - 1) + 2 = 2 ^ (2 ^ r + 1) := by
    rw [pow_succ]
    omega
  rw [e]
  exact two_pow_isPractical _

theorem not_practical_Q_succ (r : ℕ) : ¬ IsPractical (2 * (2 ^ 2 ^ r - 1) + 1) := by
  have hX := two_le_pow_pow r
  exact not_practical_of_odd (by omega) (by omega)

open Classical in
theorem gap_two {P : ℕ} (hP : IsPractical P) (hP1 : ¬ IsPractical (P + 1))
    (hP2 : IsPractical (P + 2)) : a (Nat.count IsPractical P) = 2 := by
  have h1 : Nat.count IsPractical (P + 2) = Nat.count IsPractical P + 1 := by
    rw [show P + 2 = (P + 1) + 1 from rfl, Nat.count_succ, Nat.count_succ, if_pos hP, if_neg hP1]
  have e0 : practical (Nat.count IsPractical P) = P := Nat.nth_count hP
  have e1 : practical (Nat.count IsPractical P + 1) = P + 2 := by
    rw [← h1]
    exact Nat.nth_count hP2
  unfold a
  rw [e1, e0]
  omega

open Classical in
theorem freq : ∃ᶠ n in atTop, (a n : ℝ) ≤ 2 := by
  rw [Nat.frequently_atTop_iff_infinite]
  have Qinj : Function.Injective (fun r : ℕ => 2 * (2 ^ 2 ^ r - 1)) := by
    intro r s h
    simp only at h
    have h1 : 1 ≤ 2 ^ 2 ^ r := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ 2 ^ s := Nat.one_le_two_pow
    have h3 : 2 ^ 2 ^ r = 2 ^ 2 ^ s := by omega
    exact Nat.pow_right_injective le_rfl (Nat.pow_right_injective le_rfl h3)
  have hinj : Function.Injective
      (fun r : ℕ => Nat.count IsPractical (2 * (2 ^ 2 ^ r - 1))) := by
    intro r s hrs
    apply Qinj
    have e1 := Nat.nth_count (p := IsPractical) (practical_Q r)
    have e2 := Nat.nth_count (p := IsPractical) (practical_Q s)
    simp only at hrs
    simp only
    rw [← e1, ← e2, hrs]
  refine Set.infinite_of_injective_forall_mem hinj (fun r => ?_)
  show ((a (Nat.count IsPractical (2 * (2 ^ 2 ^ r - 1))) : ℕ) : ℝ) ≤ 2
  rw [gap_two (practical_Q r) (not_practical_Q_succ r) (twin_Q r)]
  norm_num

theorem ev : ∀ᶠ n in atTop, (2 : ℝ) ≤ a n := by
  rw [Filter.eventually_atTop]
  refine ⟨1, fun n hn => ?_⟩
  have hmono := Nat.nth_strictMono infinite_practicals
  have hmem := Nat.nth_mem_of_infinite infinite_practicals
  have h0 : 0 < practical 0 := (hmem 0).1
  have hlt1 : practical 0 < practical n := hmono (by omega)
  have hlt2 : practical n < practical (n + 1) := hmono (by omega)
  have he1 : 2 ∣ practical n := by
    by_contra h
    exact not_practical_of_odd (by omega) h (hmem n)
  have he2 : 2 ∣ practical (n + 1) := by
    by_contra h
    exact not_practical_of_odd (by omega) h (hmem (n + 1))
  have h2 : 2 ≤ a n := by
    unfold a
    omega
  exact_mod_cast h2

theorem not_practical_rough {d m : ℕ} (hd : 0 < d) (hm : 1 < m)
    (hrough : ∀ p, p.Prime → p ∣ m → (∑ i ∈ d.divisors, i) + 1 < p) :
    ¬ IsPractical (d * m) := by
  rintro ⟨-, h⟩
  have hmf := hrough m.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd m)
  have hmle : m.minFac ≤ m := Nat.minFac_le (by omega)
  have hdm : m ≤ d * m := Nat.le_mul_of_pos_left m hd
  obtain ⟨s, hs, hsum⟩ := h ((∑ i ∈ d.divisors, i) + 1) (by omega)
  have hsub : s ⊆ d.divisors := by
    intro e he
    have hle : e ≤ (∑ i ∈ d.divisors, i) + 1 := (le_sum_of_mem he).trans_eq hsum
    have hdiv : e ∣ d * m := Nat.dvd_of_mem_divisors (hs he)
    have hepos : 0 < e := Nat.pos_of_mem_divisors (hs he)
    have hcop : Nat.Coprime e m := by
      apply Nat.coprime_of_dvd
      intro k hk hke hkm
      have h1 := hrough k hk hkm
      have h2 : k ≤ e := Nat.le_of_dvd hepos hke
      omega
    exact Nat.mem_divisors.mpr ⟨hcop.dvd_of_dvd_mul_right hdiv, hd.ne'⟩
  have h1 := Finset.sum_le_sum_of_subset (f := fun i => i) hsub
  omega

theorem sigma_le (i : ℕ) : (∑ j ∈ i.divisors, j) ≤ i * i := by
  calc (∑ j ∈ i.divisors, j) ≤ i.divisors.card • i :=
        Finset.sum_le_card_nsmul _ _ _ (fun j hj => Nat.divisor_le hj)
    _ = i.divisors.card * i := smul_eq_mul _ _
    _ ≤ i * i := Nat.mul_le_mul_right i (Nat.card_divisors_le_self i)

theorem not_practical_block (B i : ℕ) (hi1 : 1 ≤ i) (hiB : i ≤ B) :
    ¬ IsPractical ((B * B + 1).factorial * (B * B + 1).factorial + i) := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = B * B + 1 := ⟨_, rfl⟩
  rw [← hQ]
  have hBB : B ≤ B * B := Nat.le_mul_self B
  have hiQ : i ∣ Q.factorial := Nat.dvd_factorial (by omega) (by omega)
  have hfpos := Nat.factorial_pos Q
  obtain ⟨K, hK⟩ : ∃ K, K = Q.factorial / i * Q.factorial := ⟨_, rfl⟩
  have hNi : Q.factorial * Q.factorial + i = i * (K + 1) := by
    rw [hK, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_div_cancel' hiQ]
  rw [hNi]
  have hKpos : 0 < K := by
    rw [hK]
    exact Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hfpos hiQ) (by omega)) hfpos
  refine not_practical_rough (by omega) (by omega) ?_
  intro p hp hpd
  have hσ := sigma_le i
  have hii : i * i ≤ B * B := Nat.mul_le_mul hiB hiB
  by_contra hcon
  have hpQ : p ≤ Q := by omega
  have hpf : p ∣ Q.factorial := (Nat.Prime.dvd_factorial hp).mpr hpQ
  have hpK : p ∣ K := by
    rw [hK]
    exact Dvd.dvd.mul_left hpf _
  have h1 : p ∣ 1 := (Nat.dvd_add_right hpK).mp hpd
  exact hp.one_lt.ne' (Nat.dvd_one.mp h1)

open Classical in
theorem unbounded : ¬ BddAbove (Set.range a) := by
  rintro ⟨B, hB⟩
  obtain ⟨N, hN⟩ : ∃ N, N = (B * B + 1).factorial * (B * B + 1).factorial := ⟨_, rfl⟩
  have hnp : ∀ i, 1 ≤ i → i ≤ B → ¬ IsPractical (N + i) := by
    intro i hi1 hiB
    rw [hN]
    exact not_practical_block B i hi1 hiB
  have hNpos : 0 < N := by
    rw [hN]
    exact Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hinf := infinite_practicals
  have hmem := Nat.nth_mem_of_infinite hinf
  obtain ⟨c, hc⟩ : ∃ c, c = Nat.count IsPractical (N + 1) := ⟨_, rfl⟩
  have hc1 : 1 ≤ c := by
    have := Nat.count_strict_mono (p := IsPractical) one_practical (show 1 < N + 1 by omega)
    omega
  have hlow : practical (c - 1) < N + 1 := Nat.nth_lt_of_lt_count (by omega)
  have hhigh : N + 1 ≤ practical c := by
    rw [hc]
    exact Nat.le_nth_count hinf (N + 1)
  have hbig : N + B + 1 ≤ practical c := by
    by_contra hcon
    have hp : IsPractical (practical c) := hmem c
    have hi := hnp (practical c - N) (by omega) (by omega)
    rw [show N + (practical c - N) = practical c by omega] at hi
    exact hi hp
  have hle : a (c - 1) ≤ B := hB ⟨c - 1, rfl⟩
  unfold a at hle
  rw [show c - 1 + 1 = c by omega] at hle
  omega

end OMA.P_oeis_a179651

open OMA.S_oeis_a179651 Filter in
theorem OMA.solution : type_of% @OMA.S_oeis_a179651.main := by
  refine ⟨?_, OMA.P_oeis_a179651.unbounded⟩
  rw [Filter.liminf_eq]
  apply IsGreatest.csSup_eq
  refine ⟨OMA.P_oeis_a179651.ev, fun x hx => ?_⟩
  have hx' : ∀ᶠ n in atTop, x ≤ (a n : ℝ) := hx
  obtain ⟨n, h1, h2⟩ := (hx'.and_frequently OMA.P_oeis_a179651.freq).exists
  linarith
