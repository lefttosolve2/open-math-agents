import OMAStatements.S_mo_365392

private lemma nth_prime_zero : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two

private lemma nth_prime_one : Nat.nth Nat.Prime 1 = 3 := Nat.nth_prime_one_eq_three

private lemma nth_prime_ge_linear (m : ℕ) : 2 * m + 1 ≤ Nat.nth Nat.Prime m := by
  induction m with
  | zero =>
    rw [nth_prime_zero]; norm_num
  | succ m ih =>
    cases m with
    | zero =>
      rw [nth_prime_one]
    | succ k =>
      have hlt : Nat.nth Nat.Prime (k + 1) < Nat.nth Nat.Prime (k + 2) :=
        Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.lt_succ_self _)
      have hp1 : (Nat.nth Nat.Prime (k + 1)).Prime := Nat.prime_nth_prime (k + 1)
      have hp2 : (Nat.nth Nat.Prime (k + 2)).Prime := Nat.prime_nth_prime (k + 2)
      have hge3_1 : 3 ≤ Nat.nth Nat.Prime (k + 1) := by omega
      have hge3_2 : 3 ≤ Nat.nth Nat.Prime (k + 2) := by omega
      have hodd1 : Nat.nth Nat.Prime (k + 1) % 2 = 1 := by
        rcases hp1.eq_two_or_odd with h2 | hodd
        · omega
        · exact hodd
      have hodd2 : Nat.nth Nat.Prime (k + 2) % 2 = 1 := by
        rcases hp2.eq_two_or_odd with h2 | hodd
        · omega
        · exact hodd
      have ih' : 2 * (k + 1) + 1 ≤ Nat.nth Nat.Prime (k + 1) := ih
      change 2 * (k + 2) + 1 ≤ Nat.nth Nat.Prime (k + 2)
      omega

private lemma gapWeight_ge_add_one {k : ℕ} (hk : 1 ≤ k) : k + 1 ≤ OMA.S_mo_365392.gapWeight k := by
  unfold OMA.S_mo_365392.gapWeight
  cases k with
  | zero => omega
  | succ m =>
    cases m with
    | zero => rw [nth_prime_zero]
    | succ r =>
      have := nth_prime_ge_linear (r + 1)
      simp only [Nat.add_sub_cancel]
      omega

private lemma gapWeight_ge_two_mul_sub_one {k : ℕ} (hk : 1 ≤ k) :
    2 * k - 1 ≤ OMA.S_mo_365392.gapWeight k := by
  unfold OMA.S_mo_365392.gapWeight
  have := nth_prime_ge_linear (k - 1)
  have h1 : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
  omega

private lemma gapWeight_eq_two_iff {k : ℕ} (hk : 1 ≤ k) :
    OMA.S_mo_365392.gapWeight k = 2 ↔ k = 1 := by
  constructor
  · intro h
    unfold OMA.S_mo_365392.gapWeight at h
    rw [← nth_prime_zero] at h
    have hinj := (Nat.nth_strictMono Nat.infinite_setOf_prime).injective h
    omega
  · rintro rfl
    unfold OMA.S_mo_365392.gapWeight
    exact nth_prime_zero

private lemma length_le_sum : ∀ L : List ℕ, (∀ k ∈ L, 1 ≤ k) → L.length ≤ L.sum
  | [], _ => by simp
  | x :: xs, h => by
    have hx : 1 ≤ x := h x List.mem_cons_self
    have hxs := length_le_sum xs fun k hk => h k (List.mem_cons.mpr (Or.inr hk))
    simp only [List.length_cons, List.sum_cons]
    omega

private lemma prod_add_one_gt_two_sum : ∀ L : List ℕ, 3 ≤ L.length → (∀ k ∈ L, 1 ≤ k) →
    2 * L.sum < (L.map (fun k => k + 1)).prod := by
  intro L
  induction L with
  | nil => intro h; simp at h
  | cons d rest ih =>
    intro hlen hpos
    by_cases h3 : 3 ≤ rest.length
    · have hrest_pos : ∀ k ∈ rest, 1 ≤ k := fun k hk => hpos k (List.mem_cons_of_mem d hk)
      have hih := ih h3 hrest_pos
      have hd : 1 ≤ d := hpos d List.mem_cons_self
      have hsum_ge : 3 ≤ rest.sum := le_trans h3 (length_le_sum rest hrest_pos)
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      nlinarith
    · -- rest.length = 2
      match rest with
      | [a, b] =>
        have hd : 1 ≤ d := hpos d (by simp)
        have ha : 1 ≤ a := hpos a (by simp)
        have hb : 1 ≤ b := hpos b (by simp)
        change 2 * (d + (a + (b + 0))) < (d + 1) * ((a + 1) * ((b + 1) * 1))
        have hda : d ≤ d * a := Nat.le_mul_of_pos_right d ha
        have hab : a ≤ a * b := Nat.le_mul_of_pos_right a hb
        have hdb : b ≤ d * b := Nat.le_mul_of_pos_left b hd
        have hdab : 1 ≤ d * a * b := Nat.mul_pos (Nat.mul_pos hd ha) hb
        have hexp : (d + 1) * ((a + 1) * ((b + 1) * 1)) =
            d * a * b + d * a + d * b + a * b + d + a + b + 1 := by ring
        omega
      | [] => simp at hlen
      | [_] => simp at hlen
      | _ :: _ :: _ :: _ => simp at h3

private lemma prod_le_prod_gapWeight (L : List ℕ) (hpos : ∀ k ∈ L, 1 ≤ k) :
    (L.map (fun k => k + 1)).prod ≤ (L.map OMA.S_mo_365392.gapWeight).prod := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (gapWeight_ge_add_one (hpos a List.mem_cons_self))
      (ih fun k hk => hpos k (List.mem_cons_of_mem a hk))

private lemma gapChain_props {p s : ℕ} {ks : List ℕ} (h : OMA.S_mo_365392.GapChain p s ks) :
    s = p + 2 * ks.sum ∧ (∀ k ∈ ks, 1 ≤ k) ∧
    (1 ∈ ks → ∃ q : ℕ, p ≤ q ∧ q.Prime ∧ (q + 2).Prime) := by
  induction h with
  | single p hp ho =>
    refine ⟨by simp, by simp, by simp⟩
  | @step p q s k ks hp ho hk he hgap tail ih =>
    rcases ih with ⟨hsum, hpos, htwin⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.sum_cons]; omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · exact hpos x hx
    · intro h1
      rcases List.mem_cons.mp h1 with rfl | h1'
      · have hq_prime : q.Prime := by
          cases tail with
          | single _ hq' _ => exact hq'
          | step hq' _ _ _ _ _ => exact hq'
        refine ⟨p, le_refl p, hp, ?_⟩
        simpa [he] using hq_prime
      · obtain ⟨r, hr_ge, hrp, hrp2⟩ := htwin h1'
        exact ⟨r, by omega, hrp, hrp2⟩

theorem OMA.solution : type_of% @OMA.S_mo_365392.main := by
  constructor
  · -- Forward: arbitrarily large fixed points → arbitrarily large twin primes
    intro hfixed N
    obtain ⟨n, hnN, hn4, _, r, ks, hleast, hchain, hprod⟩ := hfixed (N + 3)
    rcases gapChain_props hchain with ⟨hsum, hpos, htwin⟩
    have hr_pos : 0 < r := hleast.1.1
    have hnr_le : r ≤ n := by
      -- Since (n - r).Prime, n - r ≥ 2 > 0, so r < n!
      have hp_nr : (n - r).Prime := hleast.1.2.1
      have : 2 ≤ n - r := hp_nr.two_le
      omega
    have hr_eq_sum : r = ks.sum := by omega
    -- Show ks.length ≤ 2
    have hlen_le : ks.length ≤ 2 := by
      by_contra hgt
      have hge3 : 3 ≤ ks.length := by omega
      have h1 := prod_add_one_gt_two_sum ks hge3 hpos
      have h2 := prod_le_prod_gapWeight ks hpos
      omega
    -- Analyze ks of length ≤ 2: prove 1 ∈ ks and r ≤ 3!
    have h1_and_r3 : 1 ∈ ks ∧ r ≤ 3 := by
      match ks with
      | [] =>
        simp at hprod
        omega
      | [a] =>
        have ha : 1 ≤ a := hpos a (by simp)
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hprod
        simp only [List.sum_cons, List.sum_nil, add_zero] at hr_eq_sum
        have hprime : (OMA.S_mo_365392.gapWeight a).Prime := Nat.prime_nth_prime (a - 1)
        have hdvd2 : 2 ∣ OMA.S_mo_365392.gapWeight a := ⟨r, by omega⟩
        have heq2 : OMA.S_mo_365392.gapWeight a = 2 :=
          (Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp hdvd2 |>.symm
        have ha1 : a = 1 := (gapWeight_eq_two_iff ha).mp heq2
        exact ⟨by simp [ha1], by omega⟩
      | [a, b] =>
        have ha : 1 ≤ a := hpos a (by simp)
        have hb : 1 ≤ b := hpos b (by simp)
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hprod
        simp only [List.sum_cons, List.sum_nil, add_zero] at hr_eq_sum
        have hpa : (OMA.S_mo_365392.gapWeight a).Prime := Nat.prime_nth_prime (a - 1)
        have hpb : (OMA.S_mo_365392.gapWeight b).Prime := Nat.prime_nth_prime (b - 1)
        have hdvd2 : 2 ∣ OMA.S_mo_365392.gapWeight a * OMA.S_mo_365392.gapWeight b :=
          ⟨r, by omega⟩
        rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp hdvd2 with h2a | h2b
        · have ha2 : OMA.S_mo_365392.gapWeight a = 2 :=
            (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpa).mp h2a |>.symm
          have ha1 : a = 1 := (gapWeight_eq_two_iff ha).mp ha2
          rw [ha2, hr_eq_sum, ha1] at hprod
          have hgb : OMA.S_mo_365392.gapWeight b = 1 + b := by omega
          have hlin := gapWeight_ge_two_mul_sub_one hb
          exact ⟨by simp [ha1], by omega⟩
        · have hb2 : OMA.S_mo_365392.gapWeight b = 2 :=
            (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpb).mp h2b |>.symm
          have hb1 : b = 1 := (gapWeight_eq_two_iff hb).mp hb2
          rw [hb2, hr_eq_sum, hb1] at hprod
          have hga : OMA.S_mo_365392.gapWeight a = a + 1 := by omega
          have hlin := gapWeight_ge_two_mul_sub_one ha
          exact ⟨by simp [hb1], by omega⟩
      | _ :: _ :: _ :: _ => simp at hlen_le
    obtain ⟨q, hq_ge, hqp, hqp2⟩ := htwin h1_and_r3.1
    exact ⟨q, by omega, hqp, hqp2⟩
  · -- Backward: arbitrarily large twin primes → arbitrarily large fixed points
    intro htwins N
    obtain ⟨p, hpN, hp, hp2⟩ := htwins (max N 3)
    have hp3 : 3 ≤ p := le_trans (le_max_right N 3) hpN
    have hpN' : N ≤ p := le_trans (le_max_left N 3) hpN
    have hp_odd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h2 | hodd
      · omega
      · exact hodd
    have hnot_prime : ¬ (p + 1).Prime := by
      intro hpr
      have hdvd : 2 ∣ p + 1 := by omega
      have heq2 : 2 = p + 1 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp hdvd
      omega
    refine ⟨p + 1, by omega, by omega, hnot_prime, 1, [1], ?_, ?_, ?_⟩
    · refine ⟨⟨zero_lt_one, by simpa using hp, by simpa [add_assoc] using hp2⟩, ?_⟩
      intro s hs
      exact hs.1
    · have hsub : p + 1 - 1 = p := by omega
      have hadd : p + 1 + 1 = p + 2 := by omega
      rw [hsub, hadd]
      refine OMA.S_mo_365392.GapChain.step hp hp3 zero_lt_one rfl ?_
        (OMA.S_mo_365392.GapChain.single (p + 2) hp2 (by omega))
      intro j hj1 hj2
      have : j = p + 1 := by omega
      subst this
      exact hnot_prime
    · simp [OMA.S_mo_365392.gapWeight, nth_prime_zero]
