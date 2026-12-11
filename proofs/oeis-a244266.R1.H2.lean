import OMAReductions.R_oeis_a244266_R1

/-!
# Proof of oeis-a244266.R1.H2

Given `k > 0`, let `M' = (k^2 + k + 1)!`, `H = {4 * M' * 2^i | i < k}`,
`T = {2 * M' * (2^i + 2^j) | i < j < k}`, and `D = 4 * M' * 2^k`.
Then `H.card = k`, `H` and `T` are disjoint (since `2^i + 2^j` has an odd factor `≥ 3`),
every `h ∈ H` satisfies `h ≤ D` and `4 ∣ h`, and every distinct pair in `H` has its even
midpoint in `T`. Assign each `u ≤ D` with `u ∉ H` a distinct prime `q u = Nat.nth Nat.Prime (D + 1 + u) > D`
with `v (q u) = q u - u`. For other primes `p ≤ k^2 + k + 1`, `p ∣ M'` so `v p = 1` works;
for other primes `p > k^2 + k + 1`, `(H ∪ T).card < p` so pigeonhole yields a residue `r < p`
avoiding `-x mod p` for all `x ∈ H ∪ T`.
-/

open Finset

private lemma two_pow_ne_sum_two_pow {i a b : ℕ} (hab : a < b) :
    2 * 2 ^ i ≠ 2 ^ a + 2 ^ b := by
  intro heq
  have h1 : 2 ^ a + 2 ^ b = 2 ^ a * (1 + 2 ^ (b - a)) := by
    rw [mul_add, mul_one, ← pow_add, Nat.add_sub_of_le hab.le]
  have h2 : 2 * 2 ^ i = 2 ^ (i + 1) := by rw [pow_succ']
  rw [h1, h2] at heq
  have hdvd : 1 + 2 ^ (b - a) ∣ 2 ^ (i + 1) := ⟨2 ^ a, by rw [mul_comm]; exact heq⟩
  have hba : 1 ≤ b - a := by omega
  have hpow2 : 2 ∣ 2 ^ (b - a) := dvd_pow_self 2 (by omega)
  have hcop2 : Nat.Coprime (1 + 2 ^ (b - a)) 2 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro h
    have h1d : 2 ∣ 1 := (Nat.dvd_add_left hpow2).mp h
    omega
  have hcop : Nat.Coprime (1 + 2 ^ (b - a)) (2 ^ (i + 1)) := hcop2.pow_right (i + 1)
  have heq1 : 1 + 2 ^ (b - a) = 1 := Nat.eq_one_of_dvd_coprimes hcop dvd_rfl hdvd
  have hge2 : 2 ≤ 2 ^ (b - a) := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (b - a) := Nat.pow_le_pow_right (by decide) hba
  omega

private lemma exists_avoid_residue {p : ℕ} (hp : p.Prime) (S : Finset ℕ) (hS : S.card < p) :
    ∃ r < p, ∀ x ∈ S, ¬ p ∣ r + x := by
  classical
  let bad : Finset ℕ := S.image (fun x => (p - x % p) % p)
  have hbad_card : bad.card < (Finset.range p).card := by
    rw [Finset.card_range]
    exact Finset.card_image_le.trans_lt hS
  have hnot_sub : ¬ Finset.range p ⊆ bad := fun hsub =>
    (not_lt_of_ge (Finset.card_le_card hsub)) hbad_card
  rw [Finset.not_subset] at hnot_sub
  obtain ⟨r, hr_mem, hr_not⟩ := hnot_sub
  have hr_lt : r < p := Finset.mem_range.mp hr_mem
  refine ⟨r, hr_lt, fun x hx hdvd => hr_not ?_⟩
  refine Finset.mem_image.mpr ⟨x, hx, ?_⟩
  have hmod0 : (r + x) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hmod1 : (r + x % p) % p = 0 := by
    rw [Nat.add_mod_mod, hmod0]
  have hxlt : x % p < p := Nat.mod_lt x hp.pos
  by_cases hx0 : x % p = 0
  · rw [hx0, add_zero, Nat.mod_eq_of_lt hr_lt] at hmod1
    simp [hx0, hmod1]
  · have hsum_lt : r + x % p < 2 * p := by omega
    have hsum_pos : 0 < r + x % p := by omega
    have hsum_eq : r + x % p = p := by
      obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero hmod1
      rcases Nat.lt_trichotomy c 1 with hc0 | rfl | hc2
      · have : c = 0 := by omega
        subst this; omega
      · omega
      · nlinarith
    have hsub : p - x % p = r := by omega
    rw [hsub, Nat.mod_eq_of_lt hr_lt]

theorem OMA.solution : OMA.R_oeis_a244266_R1.H2 := by
  classical
  intro k hk
  let M' : ℕ := (k ^ 2 + k + 1).factorial
  have hM' : 0 < M' := Nat.factorial_pos _
  let H : Finset ℕ := (Finset.range k).image (fun i => 4 * M' * 2 ^ i)
  let T : Finset ℕ :=
    (((Finset.range k).product (Finset.range k)).filter (fun p => p.1 < p.2)).image
      (fun p => 2 * M' * (2 ^ p.1 + 2 ^ p.2))
  let D : ℕ := 4 * M' * 2 ^ k
  let q : ℕ → ℕ := fun u => Nat.nth Nat.Prime (D + 1 + u)
  let F : ℕ := q D
  have hq_prime : ∀ u, (q u).Prime := fun u =>
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (D + 1 + u)
  have hq_strict : StrictMono q :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).comp (fun a b hab => by omega)
  have hq_gt_D : ∀ u, D < q u := by
    intro u
    have hid : D + 1 + u ≤ q u := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le (D + 1 + u)
    omega
  have hD_ge4 : 4 ≤ D := by
    have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    dsimp [D]
    nlinarith
  have hH_card : H.card = k := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range k
    · intro i j heq
      have h2 : 2 ^ i = 2 ^ j := Nat.mul_left_cancel (by positivity : 0 < 4 * M') heq
      exact Nat.pow_right_injective (by decide : 1 < 2) h2
  have hT_card : T.card ≤ k ^ 2 := by
    calc T.card ≤ (((Finset.range k).product (Finset.range k)).filter (fun p => p.1 < p.2)).card :=
          Finset.card_image_le
      _ ≤ ((Finset.range k).product (Finset.range k)).card := Finset.card_filter_le _ _
      _ = k ^ 2 := by simp [sq]
  have hHT_card : (H ∪ T).card ≤ k ^ 2 + k := by
    calc (H ∪ T).card ≤ H.card + T.card := Finset.card_union_le H T
      _ ≤ k + k ^ 2 := by omega
      _ = k ^ 2 + k := by ring
  let v : ℕ → ℕ := fun p =>
    if h : ∃ u ≤ D, u ∉ H ∧ p = q u then
      p - Classical.choose h
    else if h2 : p ≤ k ^ 2 + k + 1 then
      1
    else if hp : p.Prime then
      Classical.choose (exists_avoid_residue hp (H ∪ T) (by omega))
    else
      0
  refine ⟨H, T, D, F, v, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · -- Disjoint H T
    rw [Finset.disjoint_left]
    intro x hxH hxT
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hxH
    obtain ⟨⟨a, b⟩, hab, heq⟩ := Finset.mem_image.mp hxT
    have hab_lt : a < b := (Finset.mem_filter.mp hab).2
    have h2 : 2 * 2 ^ i = 2 ^ a + 2 ^ b := by
      have hmul : 2 * M' * (2 * 2 ^ i) = 2 * M' * (2 ^ a + 2 ^ b) := by
        linarith
      exact Nat.mul_left_cancel (by positivity : 0 < 2 * M') hmul
    exact two_pow_ne_sum_two_pow hab_lt h2
  · -- Local non-divisibility for every prime p
    intro p hp
    by_cases h1 : ∃ u ≤ D, u ∉ H ∧ p = q u
    · have hv : v p = p - Classical.choose h1 := dif_pos h1
      set u := Classical.choose h1
      obtain ⟨huD, huH, hpq⟩ := Classical.choose_spec h1
      change u ≤ D at huD
      change u ∉ H at huH
      change p = q u at hpq
      have hDp : D < p := hpq ▸ hq_gt_D u
      have hp3 : 3 ≤ p := by omega
      constructor
      · intro h hh hdvd
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hh
        have hi_lt : i < k := Finset.mem_range.mp hi
        have hhD : 4 * M' * 2 ^ i ≤ D :=
          Nat.mul_le_mul_left (4 * M') (Nat.pow_le_pow_right (by decide) hi_lt.le)
        have hne : 4 * M' * 2 ^ i ≠ u := fun he => huH (he ▸ hh)
        rw [hv] at hdvd
        obtain ⟨c, hc⟩ := hdvd
        rcases Nat.lt_trichotomy c 1 with hc0 | rfl | hc2
        · have : c = 0 := by omega
          subst this; omega
        · omega
        · nlinarith [Nat.sub_le p u]
      · intro z hz hdvd
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hab_prod, hab_lt⟩ := Finset.mem_filter.mp hab
        have hb_lt : b < k := Finset.mem_range.mp (Finset.mem_product.mp hab_prod).2
        have ha_lt : a < k := by omega
        have hpow_le : 2 ^ a + 2 ^ b ≤ 2 * 2 ^ k := by
          have h1' : 2 ^ a ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) ha_lt.le
          have h2' : 2 ^ b ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hb_lt.le
          omega
        have hzD : 2 * M' * (2 ^ a + 2 ^ b) ≤ D := by
          calc 2 * M' * (2 ^ a + 2 ^ b) ≤ 2 * M' * (2 * 2 ^ k) :=
                Nat.mul_le_mul_left (2 * M') hpow_le
            _ = D := by dsimp [D]; ring
        rw [hv] at hdvd
        have hpos : 0 < p - u + 2 * M' * (2 ^ a + 2 ^ b) := by omega
        have hle : p ^ 2 ≤ p - u + 2 * M' * (2 ^ a + 2 ^ b) := Nat.le_of_dvd hpos hdvd
        have hsq : p ^ 2 = p * p := sq p
        nlinarith [Nat.sub_le p u]
    · by_cases h2 : p ≤ k ^ 2 + k + 1
      · have hv : v p = 1 := by simp [v, h1, h2]
        have hpM' : p ∣ M' := Nat.dvd_factorial hp.pos h2
        constructor
        · intro h hh hdvd
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hh
          rw [hv] at hdvd
          have hph : p ∣ 4 * M' * 2 ^ i := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpM' 4) _
          have hp1 : p ∣ 1 := (Nat.dvd_add_left hph).mp hdvd
          exact hp.not_dvd_one hp1
        · intro z hz hdvd
          obtain ⟨⟨a, b⟩, -, rfl⟩ := Finset.mem_image.mp hz
          rw [hv] at hdvd
          have hpz : p ∣ 2 * M' * (2 ^ a + 2 ^ b) :=
            dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpM' 2) _
          have hp1 : p ∣ 1 := (Nat.dvd_add_left hpz).mp ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hdvd)
          exact hp.not_dvd_one hp1
      · have hv : v p = Classical.choose (exists_avoid_residue hp (H ∪ T) (by omega)) := by
          simp [v, h1, h2, hp]
        have hspec := (Classical.choose_spec (exists_avoid_residue hp (H ∪ T) (by omega))).2
        constructor
        · intro h hh
          rw [hv]
          exact hspec h (Finset.mem_union_left T hh)
        · intro z hz hdvd
          rw [hv] at hdvd
          exact hspec z (Finset.mem_union_right H hz) ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hdvd)
  · -- ∀ h ∈ H, h ≤ D ∧ 4 ∣ h
    intro h hh
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hh
    have hi_lt : i < k := Finset.mem_range.mp hi
    refine ⟨Nat.mul_le_mul_left (4 * M') (Nat.pow_le_pow_right (by decide) hi_lt.le), ?_⟩
    exact ⟨M' * 2 ^ i, by ring⟩
  · -- ∀ u ≤ D, u ∉ H → ∃ q, q.Prime ∧ q ≤ F ∧ q ∣ v q + u
    intro u huD huH
    refine ⟨q u, hq_prime u, hq_strict.monotone huD, ?_⟩
    have hex : ∃ u' ≤ D, u' ∉ H ∧ q u = q u' := ⟨u, huD, huH, rfl⟩
    have hv : v (q u) = q u - Classical.choose hex := dif_pos hex
    have hch : Classical.choose hex = u :=
      hq_strict.injective (Classical.choose_spec hex).2.2.symm
    rw [hv, hch, Nat.sub_add_cancel (huD.trans (hq_gt_D u).le)]
  · -- ∀ a ∈ H, ∀ b ∈ H, a ≠ b → ∃ z ∈ T, a + b = 2 * z ∧ 2 ∣ z
    intro a ha b hb hab
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    have hij : i ≠ j := fun h => hab (by rw [h])
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine ⟨2 * M' * (2 ^ i + 2 ^ j), ?_, by ring, ⟨M' * (2 ^ i + 2 ^ j), by ring⟩⟩
      exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩, hlt⟩, rfl⟩
    · refine ⟨2 * M' * (2 ^ j + 2 ^ i), ?_, by ring, ⟨M' * (2 ^ j + 2 ^ i), by ring⟩⟩
      exact Finset.mem_image.mpr ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj, hi⟩, hgt⟩, rfl⟩
