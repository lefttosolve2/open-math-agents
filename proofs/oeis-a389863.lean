import OMAStatements.S_oeis_a389863

set_option maxHeartbeats 1000000 in
open OMA.S_oeis_a389863 in
theorem OMA.solution : type_of% @OMA.S_oeis_a389863.main := by
  have memR (k m1 m2 : ℕ) (h1 : 1 ≤ m1) (h2 : m1 ≤ k) (h3 : 1 ≤ m2) (h4 : m2 ≤ k) (hne : m1 ≠ m2)
      (heq : fracVal k m1 = fracVal k m2) : fracVal k m1 ∈ repeatedValues k := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨h1, h2⟩), ?_⟩
    calc 2 = ({m1, m2} : Finset ℕ).card := (Finset.card_pair hne).symm
      _ ≤ _ := Finset.card_le_card fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega), by first | rfl | exact heq.symm⟩
  have memR' (k : ℕ) (v : ℚ) (hv : v ∈ repeatedValues k) :
      ∃ m1 m2 : ℕ, 1 ≤ m1 ∧ m1 < m2 ∧ m2 ≤ k ∧ fracVal k m1 = v ∧ fracVal k m2 = v := by
    have h2 := (Finset.mem_filter.mp hv).2
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by decide) h2)
    rw [Finset.mem_filter, Finset.mem_Icc] at ha hb
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, ha.1.1, h, hb.1.2, ha.2, hb.2⟩
    · exact ⟨b, a, hb.1.1, h, ha.1.2, hb.2, ha.2⟩
  have G (k g w c : ℕ) (hk : 2 * k = g * w) (hg : 0 < g) :
      fracVal k (c * g) = ((w % c : ℕ) : ℚ) / c := by
    unfold fracVal; rw [hk, mul_comm c g, Nat.mul_mod_mul_left, Nat.cast_mul, Nat.cast_mul,
      mul_div_mul_left _ _ (by exact_mod_cast hg.ne' : (g : ℚ) ≠ 0)]
  have PV (k g1 w1 g2 w2 c : ℕ) (h1 : 2 * k = g1 * w1) (h2 : 2 * k = g2 * w2) (hg1 : 0 < g1) (hg2 : 0 < g2)
      (hne : g1 ≠ g2) (hc : 0 < c) (hb1 : c * g1 ≤ k) (hb2 : c * g2 ≤ k) (hw : w1 % c = w2 % c) :
      ((w1 % c : ℕ) : ℚ) / c ∈ repeatedValues k := by
    have e1 := G k g1 w1 c h1 hg1; have e2 := G k g2 w2 c h2 hg2
    rw [← e1]; exact memR k (c * g1) (c * g2) (Nat.mul_pos hc hg1) hb1 (Nat.mul_pos hc hg2) hb2
      (fun h => hne (Nat.eq_of_mul_eq_mul_left hc h)) (by rw [e1, e2, hw])
  have Mono (k d j : ℕ) (hk : k = d * j) (hj : 0 < j) : repeatedValues d ⊆ repeatedValues k := by
    intro v hv; obtain ⟨m1, m2, h1, h12, h2, e1, e2⟩ := memR' d v hv
    have sc (m : ℕ) : fracVal k (m * j) = fracVal d m := by
      unfold fracVal; rw [hk, show 2 * (d * j) = j * (2 * d) by ring, mul_comm m j, Nat.mul_mod_mul_left,
        Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ (by exact_mod_cast hj.ne' : (j : ℚ) ≠ 0)]
    have hm := memR k (m1 * j) (m2 * j) (Nat.mul_pos h1 hj) (hk ▸ Nat.mul_le_mul_right j (by omega))
      (Nat.mul_pos (by omega) hj) (hk ▸ Nat.mul_le_mul_right j h2)
      (fun h => by have := Nat.eq_of_mul_eq_mul_right hj h; omega) (by rw [sc, sc, e1, e2])
    rwa [sc, e1] at hm
  have card4 (S : Finset ℚ) (a b c d : ℚ) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
      (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : 4 ≤ S.card := by
    have hsub : ({a, b, c, d} : Finset ℚ) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hcard : ({a, b, c, d} : Finset ℚ).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
        Finset.card_insert_of_notMem (by simp [hbc, hbd]),
        Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]
    exact hcard ▸ Finset.card_le_card hsub
  have NE (a b c d : ℕ) (hb : 0 < b) (hd : 0 < d) (h : a * d ≠ c * b) : (a : ℚ) / b ≠ (c : ℚ) / d := by
    intro h'; rw [div_eq_div_iff (by exact_mod_cast hb.ne') (by exact_mod_cast hd.ne')] at h'
    exact h (by exact_mod_cast h')
  have D (a b c d : ℕ) (hb : 0 < b) (hd : 0 < d) (hab : Nat.Coprime a b) (hcd : Nat.Coprime c d) (hbd : b ≠ d) :
      (a : ℚ) / b ≠ (c : ℚ) / d := fun h' => by
    rw [div_eq_div_iff (by exact_mod_cast hb.ne') (by exact_mod_cast hd.ne')] at h'
    have h : a * d = c * b := by exact_mod_cast h'
    exact hbd (Nat.dvd_antisymm (hab.symm.dvd_of_dvd_mul_left ⟨c, by rw [h]; ring⟩)
      (hcd.symm.dvd_of_dvd_mul_left ⟨a, by rw [← h]; ring⟩))
  have CM (w c : ℕ) (h : Nat.Coprime w c) : Nat.Coprime (w % c) c := by
    show Nat.gcd (w % c) c = 1; rw [← Nat.gcd_rec]; exact h.symm
  have Z (k : ℕ) (hk : 2 ≤ k) : ((0 : ℕ) : ℚ) / (1 : ℕ) ∈ repeatedValues k := by
    have e1 : fracVal k 1 = ((0 : ℕ) : ℚ) / (1 : ℕ) := by unfold fracVal; rw [Nat.mod_one]
    have e2 : fracVal k 2 = ((0 : ℕ) : ℚ) / (1 : ℕ) := by unfold fracVal; rw [Nat.mul_mod_right]; simp
    rw [← e1]; exact memR k 1 2 le_rfl (by omega) (by omega) hk (by omega) (by rw [e1, e2])
  have pm (p a : ℕ) (hp : p.Prime) (ha : 2 ≤ a) (hap : a < p) : p % a ≠ 0 := fun h0 => by
    rcases hp.eq_one_or_self_of_dvd a (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have UB (p j k : ℕ) (v : ℚ) (hp : p.Prime) (hj : 1 ≤ j) (hj3 : j ≤ 3) (hk : k = j * p)
      (hv : v ∈ repeatedValues k) :
      v = fracVal k 1 ∨ ∃ m : ℕ, 1 ≤ m ∧ m < 2 * j ∧ 2 * k % m ≠ 0 ∧ v = fracVal k m := by
    obtain ⟨m1, m2, h1, h12, h2, e1, e2⟩ := memR' k v hv
    have hq1 : (m1 : ℚ) ≠ 0 := by exact_mod_cast (by omega : m1 ≠ 0)
    have hq2 : (m2 : ℚ) ≠ 0 := by exact_mod_cast (by omega : m2 ≠ 0)
    by_cases hr : 2 * k % m1 = 0
    · left; rw [← e1]; unfold fracVal; rw [hr, Nat.mod_one]; simp
    · right; refine ⟨m1, h1, ?_, hr, e1.symm⟩
      have hc : fracVal k m1 = fracVal k m2 := e1.trans e2.symm
      have hr2 : 2 * k % m2 ≠ 0 := fun h0 => hr (by
        unfold fracVal at hc; rw [h0, Nat.cast_zero, zero_div, div_eq_zero_iff] at hc
        exact_mod_cast hc.resolve_right hq1)
      have NZ (m : ℕ) (hm1 : 1 ≤ m) (hm : m ≤ j * p) (hpm : p ∣ m) : 2 * (j * p) % m = 0 := by
        obtain ⟨i, rfl⟩ := hpm; have hp0 := hp.pos
        have hi1 : 1 ≤ i := Nat.pos_of_ne_zero fun h => by subst h; omega
        have hij : i ≤ j := by by_contra h; have := Nat.mul_le_mul_left p (show j + 1 ≤ i by omega); nlinarith
        obtain ⟨c, hc⟩ : i ∣ 2 * j := by interval_cases j <;> interval_cases i <;> norm_num
        exact Nat.mod_eq_zero_of_dvd ⟨c, by rw [show 2 * (j * p) = p * (2 * j) by ring, hc]; ring⟩
      unfold fracVal at hc; rw [div_eq_div_iff hq1 hq2] at hc; subst hk
      have Z1 : (m1 : ℤ) * (2 * (j * p) / m1 : ℕ) + (2 * (j * p) % m1 : ℕ) = 2 * (j * p) := by exact_mod_cast Nat.div_add_mod (2 * (j * p)) m1
      have Z2 : (m2 : ℤ) * (2 * (j * p) / m2 : ℕ) + (2 * (j * p) % m2 : ℕ) = 2 * (j * p) := by exact_mod_cast Nat.div_add_mod (2 * (j * p)) m2
      have Z3 : ((2 * (j * p) % m1 : ℕ) : ℤ) * m2 = (2 * (j * p) % m2 : ℕ) * m1 := by exact_mod_cast hc
      have hZ : (m1 : ℤ) * m2 * ((2 * (j * p) / m1 : ℕ) - (2 * (j * p) / m2 : ℕ)) = p * (2 * j * ((m2 : ℤ) - m1)) := by
        linear_combination (m2 : ℤ) * Z1 - (m1 : ℤ) * Z2 - Z3
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hpa : ¬(p : ℤ) ∣ m1 := fun h => hr (NZ m1 h1 (by omega) (Int.natCast_dvd_natCast.mp h))
      have hpb : ¬(p : ℤ) ∣ m2 := fun h => hr2 (NZ m2 (by omega) h2 (Int.natCast_dvd_natCast.mp h))
      obtain ⟨t, ht⟩ : (p : ℤ) ∣ ((2 * (j * p) / m1 : ℕ) - (2 * (j * p) / m2 : ℕ)) :=
        (hpZ.dvd_or_dvd ⟨_, hZ⟩).resolve_left fun h => (hpZ.dvd_or_dvd h).elim hpa hpb
      have hkt : (m1 : ℤ) * m2 * t = 2 * j * ((m2 : ℤ) - m1) :=
        mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) (by rw [ht] at hZ; linear_combination hZ)
      by_contra hcon; have hm1 : (2 * j : ℤ) ≤ m1 := by exact_mod_cast (show 2 * j ≤ m1 by omega)
      have h1' : (1 : ℤ) ≤ m1 := by exact_mod_cast h1
      have h12' : (m1 : ℤ) < m2 := by exact_mod_cast h12
      have hj' : (1 : ℤ) ≤ j := by exact_mod_cast hj
      have hpos : (0 : ℤ) < (m1 : ℤ) * m2 := by nlinarith
      have ht1 : (1 : ℤ) ≤ t := by by_contra h; nlinarith
      nlinarith
  have seedL (s m1 m2 m3 m4 m5 m6 : ℕ)
      (hb : 2 ≤ s ∧ 1 ≤ m1 ∧ m1 < m2 ∧ m2 ≤ s ∧ 1 ≤ m3 ∧ m3 < m4 ∧ m4 ≤ s ∧ 1 ≤ m5 ∧ m5 < m6 ∧ m6 ≤ s)
      (he : fracVal s m1 = fracVal s m2 ∧ fracVal s m3 = fracVal s m4 ∧ fracVal s m5 = fracVal s m6)
      (hd : fracVal s m1 ≠ 0 ∧ fracVal s m3 ≠ 0 ∧ fracVal s m5 ≠ 0 ∧
        fracVal s m1 ≠ fracVal s m3 ∧ fracVal s m1 ≠ fracVal s m5 ∧ fracVal s m3 ≠ fracVal s m5) :
      4 ≤ (repeatedValues s).card := by
    have z := Z s hb.1; rw [show ((0 : ℕ) : ℚ) / (1 : ℕ) = 0 by simp] at z
    exact card4 _ 0 _ _ _ z
      (memR s m1 m2 hb.2.1 (by omega) (by omega) hb.2.2.2.1 (by omega) he.1)
      (memR s m3 m4 hb.2.2.2.2.1 (by omega) (by omega) hb.2.2.2.2.2.2.1 (by omega) he.2.1)
      (memR s m5 m6 hb.2.2.2.2.2.2.2.1 (by omega) (by omega) hb.2.2.2.2.2.2.2.2.2 (by omega) he.2.2)
      hd.1.symm hd.2.1.symm hd.2.2.1.symm hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2
  have seed3 (s m1 m2 m3 m4 : ℕ)
      (hb : 2 ≤ s ∧ 1 ≤ m1 ∧ m1 < m2 ∧ m2 ≤ s ∧ 1 ≤ m3 ∧ m3 < m4 ∧ m4 ≤ s)
      (he : fracVal s m1 = fracVal s m2 ∧ fracVal s m3 = fracVal s m4)
      (hd : fracVal s m1 ≠ 0 ∧ fracVal s m3 ≠ 0 ∧ fracVal s m1 ≠ fracVal s m3) :
      3 ≤ (repeatedValues s).card := by
    have z := Z s hb.1; rw [show ((0 : ℕ) : ℚ) / (1 : ℕ) = 0 by simp] at z
    have x1 := memR s m1 m2 hb.2.1 (by omega) (by omega) hb.2.2.2.1 (by omega) he.1
    have x2 := memR s m3 m4 hb.2.2.2.2.1 (by omega) (by omega) hb.2.2.2.2.2.2 (by omega) he.2
    have hc : ({0, fracVal s m1, fracVal s m3} : Finset ℚ).card = 3 :=
      Finset.card_eq_three.mpr ⟨_, _, _, hd.1.symm, hd.2.1.symm, hd.2.2, rfl⟩
    exact hc ▸ Finset.card_le_card (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
  have F4 (t : ℕ) (h3 : t % 3 ≠ 0) (h7 : t % 7 ≠ 0) (ht : 14 ≤ t) : 4 ≤ (repeatedValues (4 * t)).card := by
    have v1 := by refine PV (4 * t) 8 t 2 (4 * t) 3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
    have v2 := by refine PV (4 * t) 4 (2 * t) 1 (8 * t) 3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
    have v3 := by refine PV (4 * t) 8 t 1 (8 * t) 7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
    refine card4 _ _ _ _ _ (Z (4 * t) (by omega)) v1 v2 v3 ?_ ?_ ?_ ?_ ?_ ?_ <;> exact NE _ _ _ _ (by omega) (by omega) (by omega)
  have F6 (t : ℕ) (h2 : t % 2 = 1) (h3 : t % 3 ≠ 0) (h5 : t % 5 ≠ 0) (ht : 6 ≤ t) : 4 ≤ (repeatedValues (6 * t)).card := by
    have v1 := by refine PV (6 * t) 12 t 4 (3 * t) 2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
    have v2 := by refine PV (6 * t) 12 t 3 (4 * t) 3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
    have v3 := by refine PV (6 * t) 6 (2 * t) 1 (12 * t) 5 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
    refine card4 _ _ _ _ _ (Z (6 * t) (by omega)) v1 v2 v3 ?_ ?_ ?_ ?_ ?_ ?_ <;> exact NE _ _ _ _ (by omega) (by omega) (by omega)
  have F9 (t : ℕ) (h2 : t % 2 = 1) (h5 : t % 5 ≠ 0) (ht : 8 ≤ t) : 4 ≤ (repeatedValues (9 * t)).card := by
    have v1 := by refine PV (9 * t) 18 t 6 (3 * t) 2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
    have v2 := by refine PV (9 * t) 18 t 2 (9 * t) 4 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
    have v3 := by refine PV (9 * t) 6 (3 * t) 1 (18 * t) 5 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
    refine card4 _ _ _ _ _ (Z (9 * t) (by omega)) v1 v2 v3 ?_ ?_ ?_ ?_ ?_ ?_ <;> exact NE _ _ _ _ (by omega) (by omega) (by omega)
  have F5 (r : ℕ) (h2 : r % 2 = 1) (h3 : r % 3 ≠ 0) (hr : 8 ≤ r) : 4 ≤ (repeatedValues (5 * r)).card := by
    have v1 := by refine PV (5 * r) 10 r 2 (5 * r) 2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
    have v2 := by refine PV (5 * r) 10 r 2 (5 * r) 4 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
    have v3 := by refine PV (5 * r) 5 (2 * r) 2 (5 * r) 3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
    refine card4 _ _ _ _ _ (Z (5 * r) (by omega)) v1 v2 v3 ?_ ?_ ?_ ?_ ?_ ?_ <;> exact NE _ _ _ _ (by omega) (by omega) (by omega)
  have FQ (s c r : ℕ) (hs : 3 ≤ s) (hcs : c + 1 = 2 * s) (hr : r.Prime) (hcr : c + 2 ≤ r) :
      4 ≤ (repeatedValues ((c + 2) * r)).card := by
    have v1 := PV ((c + 2) * r) (2 * (c + 2)) r 2 ((c + 2) * r) 2 (by ring) (by ring) (by omega) (by norm_num)
      (by omega) (by norm_num) (by nlinarith) (by nlinarith) (by rw [show (c + 2) * r = r + 2 * (s * r) by nlinarith, Nat.add_mul_mod_self_left])
    have v2 := PV ((c + 2) * r) (2 * (c + 2)) r 2 ((c + 2) * r) s (by ring) (by ring) (by omega) (by norm_num)
      (by omega) (by omega) (by nlinarith) (by nlinarith) (by rw [show (c + 2) * r = r + s * (2 * r) by nlinarith, Nat.add_mul_mod_self_left])
    have v3 := PV ((c + 2) * r) (c + 2) (2 * r) 2 ((c + 2) * r) c (by ring) (by ring) (by omega) (by norm_num)
      (by omega) (by omega) (by nlinarith) (by nlinarith) (by rw [show (c + 2) * r = 2 * r + c * r by ring, Nat.add_mul_mod_self_left])
    have cop0 : Nat.Coprime 0 1 := Nat.coprime_one_right 0
    have cop2 := CM r 2 (Nat.coprime_of_lt_prime (by norm_num) (by omega) hr)
    have cops := CM r s (Nat.coprime_of_lt_prime (by omega) (by omega) hr)
    have copc := CM (2 * r) c (Nat.coprime_mul_iff_left.mpr
      ⟨by show Nat.gcd 2 c = 1; rw [Nat.gcd_rec, show c % 2 = 1 by omega, Nat.gcd_one_left],
       Nat.coprime_of_lt_prime (by omega) (by omega) hr⟩)
    refine card4 _ _ _ _ _ (Z ((c + 2) * r) (by nlinarith)) v1 v2 v3 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      exact D _ _ _ _ (by omega) (by omega) (by assumption) (by assumption) (by omega)
  have P1 (k : ℕ) (hkp : k.Prime) : (repeatedValues k).card ≤ 1 := by
    have hsub : repeatedValues k ⊆ {fracVal k 1} := fun x hx => by
      rcases UB k 1 k x hkp le_rfl (by norm_num) (by ring) hx with rfl | ⟨m, hm1, hm2, hm3, rfl⟩
      · simp
      · exact absurd (show 2 * k % m = 0 by rw [show m = 1 by omega, Nat.mod_one]) hm3
    exact Finset.card_singleton _ ▸ Finset.card_le_card hsub
  refine ⟨fun p hp hp5 => ?_, fun k hk hIn => ?_⟩
  · have hp3 := pm p 3 hp (by norm_num) (by omega)
    have hsub : repeatedValues (2 * p) ⊆ {fracVal (2 * p) 1, fracVal (2 * p) 3} := fun v hv => by
      rcases UB p 2 (2 * p) v hp (by norm_num) (by norm_num) rfl hv with rfl | ⟨m, hm1, hm2, hm3, rfl⟩
      · simp
      · have hm4 : m < 4 := by omega
        interval_cases m
        · exact absurd (Nat.mod_one _) hm3
        · exact absurd (Nat.mul_mod_right 2 (2 * p)) hm3
        · simp
    have m1 : fracVal (2 * p) 1 ∈ repeatedValues (2 * p) :=
      memR _ 1 2 le_rfl (by omega) (by norm_num) (by omega) (by omega) (by unfold fracVal; rw [Nat.mod_one, Nat.mul_mod_right]; simp)
    have m3 : fracVal (2 * p) 3 ∈ repeatedValues (2 * p) :=
      memR _ 3 12 (by norm_num) (by omega) (by norm_num) (by omega) (by omega)
        (by unfold fracVal; rw [show 2 * (2 * p) % 12 = 4 * (2 * (2 * p) % 3) by omega]; push_cast; ring)
    have heq : repeatedValues (2 * p) = {fracVal (2 * p) 1, fracVal (2 * p) 3} :=
      Finset.Subset.antisymm hsub (by intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv; rcases hv with rfl | rfl <;> assumption)
    unfold InSeq; rw [heq]; exact Finset.card_pair (NE _ 1 _ 3 (by omega) (by omega) (by omega))
  · by_contra hne; unfold InSeq at hIn
    have four (d : ℕ) (hd : d ∣ k) (h4 : 4 ≤ (repeatedValues d).card) : False := by
      obtain ⟨j, rfl⟩ := hd; have := Finset.card_le_card (Mono (d * j) d j rfl (Nat.pos_of_ne_zero fun h => by subst h; omega)); omega
    rcases Nat.lt_or_ge k 53 with hsmall | hlarge
    · interval_cases k
      · have := P1 37 (by norm_num); omega
      · exact hne ⟨19, by norm_num, by norm_num, by norm_num⟩
      · have := seed3 39 4 12 5 30 (by norm_num) (by norm_num [fracVal]) (by norm_num [fracVal]); omega
      · have := seed3 40 3 12 6 15 (by norm_num) (by norm_num [fracVal]) (by norm_num [fracVal]); omega
      · have := P1 41 (by norm_num); omega
      · have := seed3 42 5 30 8 24 (by norm_num) (by norm_num [fracVal]) (by norm_num [fracVal]); omega
      · have := P1 43 (by norm_num); omega
      · have := seed3 44 3 12 6 24 (by norm_num) (by norm_num [fracVal]) (by norm_num [fracVal]); omega
      · have := seed3 45 4 12 8 40 (by norm_num) (by norm_num [fracVal]) (by norm_num [fracVal]); omega
      · exact hne ⟨23, by norm_num, by norm_num, by norm_num⟩
      · have := P1 47 (by norm_num); omega
      · have := seed3 48 5 30 9 36 (by norm_num) (by norm_num [fracVal]) (by norm_num [fracVal]); omega
      · have := seed3 49 3 21 4 28 (by norm_num) (by norm_num [fracVal]) (by norm_num [fracVal]); omega
      · have := seed3 50 3 12 6 15 (by norm_num) (by norm_num [fracVal]) (by norm_num [fracVal]); omega
      · have := seed3 51 4 12 5 30 (by norm_num) (by norm_num [fracVal]) (by norm_num [fracVal]); omega
      · have := seed3 52 3 12 6 24 (by norm_num) (by norm_num [fracVal]) (by norm_num [fracVal]); omega
    obtain ⟨e, k1, h2k1, hk1⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : k ≠ 0) 2 (by norm_num)
    obtain ⟨f, v, h3v, hv⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := k1) (fun h => by subst h; rw [mul_zero] at hk1; omega) 3 (by norm_num)
    have h2v : ¬2 ∣ v := fun h => h2k1 (hv ▸ Dvd.dvd.mul_left h _)
    have hkf : k = 2 ^ e * (3 ^ f * v) := by rw [hk1, hv]
    have hv0 : v ≠ 0 := fun h => by subst h; simp at hkf; omega
    have hv2 : v % 2 = 1 := by omega
    have hv3 : v % 3 ≠ 0 := by omega
    have hdvd (a b w : ℕ) (ha : a ≤ e) (hb : b ≤ f) (hw : w ∣ v) : 2 ^ a * 3 ^ b * w ∣ k := by
      rw [hkf]; obtain ⟨q1, hq1⟩ := Nat.pow_dvd_pow 2 ha; obtain ⟨q2, hq2⟩ := Nat.pow_dvd_pow 3 hb; obtain ⟨q3, hq3⟩ := hw
      exact ⟨q1 * q2 * q3, by rw [hq1, hq2, hq3]; ring⟩
    rcases Nat.lt_or_ge v 2 with hv1 | hv1
    · have : v = 1 := by omega
      subst this; rw [mul_one] at hkf
      rcases Nat.lt_or_ge f 3 with hf | hf
      · interval_cases f
        · rcases Nat.lt_or_ge e 6 with he | he
          · have : 2 ^ e ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega); norm_num at hkf this; omega
          · exact four (4 * 16) (by simpa using hdvd 6 0 1 he (by omega) dvd_rfl) (F4 16 (by norm_num) (by norm_num) (by norm_num))
        · rcases Nat.lt_or_ge e 4 with he | he
          · have : 2 ^ e ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega); norm_num at hkf this; omega
          · exact four 48 (by simpa using hdvd 4 1 1 he (by omega) dvd_rfl) (by refine seedL 48 5 30 9 36 15 40 ?_ ?_ ?_ <;> norm_num [fracVal])
        · rcases Nat.lt_or_ge e 3 with he | he
          · have : 2 ^ e ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega); norm_num at hkf this; omega
          · exact four 72 (by simpa using hdvd 3 2 1 he (by omega) dvd_rfl) (by refine seedL 72 5 30 7 56 10 60 ?_ ?_ ?_ <;> norm_num [fracVal])
      · rcases Nat.lt_or_ge e 1 with he | he
        · have : e = 0 := by omega
          subst this; rcases Nat.lt_or_ge f 4 with hf4 | hf4
          · have : f = 3 := by omega
            subst this; norm_num at hkf; omega
          · exact four (9 * 9) (by simpa using hdvd 0 4 1 (by omega) hf4 dvd_rfl) (F9 9 (by norm_num) (by norm_num) (by norm_num))
        · exact four 54 (by simpa using hdvd 1 3 1 he hf dvd_rfl) (by refine seedL 54 5 30 8 24 20 45 ?_ ?_ ?_ <;> norm_num [fracVal])
    · by_cases hvp : v.Prime
      · have hv5 : 5 ≤ v := by have := hvp.two_le; omega
        rcases Nat.lt_or_ge e 2 with he | he
        · interval_cases e
          · rcases Nat.lt_or_ge f 2 with hf | hf
            · interval_cases f
              · have h1 := P1 v hvp; simp only [pow_zero, one_mul] at hkf; rw [← hkf] at h1; omega
              · have hp5 := pm v 5 hvp (by norm_num) (by omega)
                have h3 : 3 ≤ (repeatedValues (3 * v)).card := seed3 (3 * v) 4 12 5 30
                  ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  ⟨by unfold fracVal; rw [show 2 * (3 * v) % 4 = 2 by omega, show 2 * (3 * v) % 12 = 6 by omega]; norm_num,
                   by unfold fracVal; rw [show 2 * (3 * v) % 5 = v % 5 by omega, show 2 * (3 * v) % 30 = 6 * (v % 5) by omega]; push_cast; ring⟩
                  ⟨by unfold fracVal; rw [show 2 * (3 * v) % 4 = 2 by omega]; norm_num,
                   by unfold fracVal; rw [show 2 * (3 * v) % 5 = v % 5 by omega]; have hpos : (0 : ℚ) < (v % 5 : ℕ) := (by exact_mod_cast (by omega : 0 < v % 5)); exact div_ne_zero hpos.ne' (by norm_num),
                   by unfold fracVal; exact NE _ 4 _ 5 (by omega) (by omega) (by omega)⟩
                simp only [pow_zero, pow_one, one_mul] at hkf; rw [← hkf] at h3; omega
            · rcases Nat.lt_or_ge v 8 with hv8 | hv8
              · rcases (by omega : v = 5 ∨ v = 7) with rfl | rfl
                · rcases Nat.lt_or_ge f 3 with hf3 | hf3
                  · have : f = 2 := by omega
                    subst this; norm_num at hkf; omega
                  · exact four 135 (by simpa using hdvd 0 3 5 (by omega) hf3 dvd_rfl) (by refine seedL 135 4 36 8 72 14 63 ?_ ?_ ?_ <;> norm_num [fracVal])
                · exact four 63 (by simpa using hdvd 0 2 7 (by omega) hf dvd_rfl) (by refine seedL 63 4 12 5 30 10 35 ?_ ?_ ?_ <;> norm_num [fracVal])
              · exact four (9 * v) (by simpa using hdvd 0 2 v (by omega) hf dvd_rfl) (F9 v hv2 (pm v 5 hvp (by norm_num) (by omega)) hv8)
          · rcases Nat.lt_or_ge f 1 with hf | hf
            · have : f = 0 := by omega
              subst this; exact hne ⟨v, hvp, by omega, by simpa using hkf⟩
            · rcases Nat.lt_or_ge v 7 with hv7 | hv7
              · have : v = 5 := by omega
                subst this; rcases Nat.lt_or_ge f 2 with hf2 | hf2
                · have : f = 1 := by omega
                  subst this; norm_num at hkf; omega
                · exact four 90 (by simpa using hdvd 1 2 5 (by omega) hf2 dvd_rfl) (by refine seedL 90 8 24 14 63 16 80 ?_ ?_ ?_ <;> norm_num [fracVal])
              · exact four (6 * v) (by simpa using hdvd 1 1 v (by omega) hf dvd_rfl) (F6 v hv2 hv3 (pm v 5 hvp (by norm_num) (by omega)) (by omega))
        · by_cases hbig : 14 ≤ v ∧ v % 7 ≠ 0
          · exact four (4 * v) (by simpa using hdvd 2 0 v he (by omega) dvd_rfl) (F4 v hv3 hbig.2 hbig.1)
          · have hv4 : v = 5 ∨ v = 7 ∨ v = 11 ∨ v = 13 := by by_contra hc; exact hbig ⟨by omega, pm v 7 hvp (by norm_num) (by omega)⟩
            rcases Nat.lt_or_ge f 1 with hf | hf
            · have : f = 0 := by omega
              subst this; rcases hv4 with rfl | rfl | rfl | rfl
              · rcases Nat.lt_or_ge e 4 with he4 | he4
                · have : 2 ^ e ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega); norm_num at hkf this; omega
                · exact four (4 * 20) (by simpa using hdvd 4 0 5 he4 (by omega) dvd_rfl) (F4 20 (by norm_num) (by norm_num) (by norm_num))
              · rcases Nat.lt_or_ge e 3 with he3 | he3
                · have : e = 2 := by omega
                  subst this; norm_num at hkf; omega
                · exact four 56 (by simpa using hdvd 3 0 7 he3 (by omega) dvd_rfl) (by refine seedL 56 3 12 6 24 10 35 ?_ ?_ ?_ <;> norm_num [fracVal])
              · rcases Nat.lt_or_ge e 3 with he3 | he3
                · have : e = 2 := by omega
                  subst this; norm_num at hkf; omega
                · exact four (4 * 22) (by simpa using hdvd 3 0 11 he3 (by omega) dvd_rfl) (F4 22 (by norm_num) (by norm_num) (by norm_num))
              · rcases Nat.lt_or_ge e 3 with he3 | he3
                · have : e = 2 := by omega
                  subst this; norm_num at hkf; omega
                · exact four (4 * 26) (by simpa using hdvd 3 0 13 he3 (by omega) dvd_rfl) (F4 26 (by norm_num) (by norm_num) (by norm_num))
            · rcases hv4 with rfl | h7
              · exact four 60 (by simpa using hdvd 2 1 5 he hf dvd_rfl) (by refine seedL 60 7 56 9 36 16 48 ?_ ?_ ?_ <;> norm_num [fracVal])
              · exact four (6 * v) (by simpa using hdvd 1 1 v (by omega) hf dvd_rfl) (F6 v hv2 hv3 (by omega) (by omega))
      · set q := v.minFac
        have hq : q.Prime := Nat.minFac_prime (by omega)
        obtain ⟨v', hv'⟩ := Nat.minFac_dvd v
        have hq2 : ¬2 ∣ q := fun h => h2v (hv' ▸ Dvd.dvd.mul_right h _)
        have hq3 : ¬3 ∣ q := fun h => h3v (hv' ▸ Dvd.dvd.mul_right h _)
        have hv'2 : v' % 2 = 1 := by have : ¬2 ∣ v' := fun h => h2v (hv' ▸ Dvd.dvd.mul_left h _); omega
        have hv'3 : v' % 3 ≠ 0 := by have : ¬3 ∣ v' := fun h => h3v (hv' ▸ Dvd.dvd.mul_left h _); omega
        have hv'ne : v' ≠ 1 := fun h => hvp (by rw [hv', h, mul_one]; exact hq)
        have hq5 : 5 ≤ q := by have := hq.two_le; omega
        rcases Nat.lt_or_ge q 7 with hq7 | hq7
        · have hq5e : q = 5 := by omega
          change v = q * v' at hv'; rw [hq5e] at hv'
          rcases Nat.lt_or_ge v' 8 with hv8 | hv8
          · rcases (by omega : v' = 5 ∨ v' = 7) with rfl | rfl
            · rcases Nat.lt_or_ge e 1 with he | he
              · rcases Nat.lt_or_ge f 1 with hf | hf
                · have : e = 0 := by omega
                  have : f = 0 := by omega
                  subst_vars; norm_num at hkf; omega
                · exact four 75 (by simpa [hv'] using hdvd 0 1 25 (by omega) hf (by rw [hv'])) (by refine seedL 75 4 12 8 40 18 45 ?_ ?_ ?_ <;> norm_num [fracVal])
              · exact four 50 (by simpa [hv'] using hdvd 1 0 25 he (by omega) (by rw [hv'])) (by refine seedL 50 3 12 6 15 8 40 ?_ ?_ ?_ <;> norm_num [fracVal])
            · exact four 35 (by simpa [hv'] using hdvd 0 0 35 (by omega) (by omega) (by rw [hv'])) (by refine seedL 35 3 21 4 20 6 15 ?_ ?_ ?_ <;> norm_num [fracVal])
          · exact four (5 * v') (by simpa [hv'] using hdvd 0 0 (5 * v') (by omega) (by omega) (by rw [hv'])) (F5 v' hv'2 hv'3 hv8)
        · set r := v'.minFac
          have hr : r.Prime := Nat.minFac_prime hv'ne
          have hrv' : r ∣ v' := Nat.minFac_dvd v'
          have hqr : q ≤ r := Nat.minFac_le_of_dvd hr.two_le (hv' ▸ Dvd.dvd.mul_left hrv' q)
          have hqrv : (q - 2 + 2) * r ∣ v := by rw [show q - 2 + 2 = q by omega, hv']; exact Nat.mul_dvd_mul_left q hrv'
          exact four ((q - 2 + 2) * r) (by simpa using hdvd 0 0 ((q - 2 + 2) * r) (by omega) (by omega) hqrv)
            (FQ (q / 2) (q - 2) r (by omega) (by omega) hr (by omega))
