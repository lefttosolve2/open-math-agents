import OMAReductions.R_oeis_a395160_R1

-- Step H1 of reduction oeis-a395160.R1 (reductions/oeis-a395160.R1.lean)
-- Credit: @julianibarz

open OMA.S_oeis_a395160 Finset

namespace OMA.A395160Even

private theorem div_pos_of_mem {n d : ℕ} (hd : d ∈ n.divisors) : 0 < d := by
  have hdv := Nat.mem_divisors.mp hd
  exact Nat.pos_of_ne_zero (fun h => hdv.2 (by simpa [h] using hdv.1))

private theorem mem_cut {n : ℕ} {p : ℕ × ℕ} : p ∈ cuts n ↔
    p.1 ∈ n.divisors ∧ p.2 ∈ n.divisors ∧ 2 * p.1 < p.2 ∧
      ∀ d ∈ n.divisors, d ≤ p.1 ∨ p.2 ≤ d := by
  simp only [cuts, mem_filter, mem_product]
  tauto

private theorem blocks_eq_regions (n : ℕ) : blocks n = regionCount n := by
  unfold blocks regionCount
  congr 2
  ext ⟨a, b⟩
  rw [mem_cut, mem_filter, mem_product]
  change (a ∈ n.divisors ∧ b ∈ n.divisors ∧ 2*a < b ∧ _) ↔
    (a ∈ n.divisors ∧ b ∈ n.divisors) ∧ a < b ∧ 2*a ≤ b ∧ ¬2 ∣ b ∧ _
  constructor
  · rintro ⟨ha, hb, hab, hgap⟩
    refine ⟨⟨ha, hb⟩, by omega, hab.le, ?_, hgap⟩
    rintro ⟨c, rfl⟩
    have hc : c ∈ n.divisors := Nat.mem_divisors.mpr
      ⟨(dvd_mul_left c 2).trans (Nat.mem_divisors.mp hb).1, (Nat.mem_divisors.mp hb).2⟩
    rcases hgap c hc with h | h <;> omega
  · rintro ⟨⟨ha, hb⟩, -, hab, hbodd, hgap⟩
    refine ⟨ha, hb, lt_of_le_of_ne hab ?_, hgap⟩
    exact fun h => hbodd ⟨a, h.symm⟩

-- A gap greater than two cannot separate a divisor from its double.
private theorem rank_double {n d : ℕ} (hd : d ∈ n.divisors) :
    rank n (2*d) = rank n d := by
  unfold rank
  congr 2
  ext p
  simp only [mem_filter]
  constructor
  · rintro ⟨hp, hpd⟩
    refine ⟨hp, ?_⟩
    have h := mem_cut.mp hp
    rcases h.2.2.2 d hd with hda | hbd
    · omega
    · exact hbd
  · rintro ⟨hp, hpd⟩
    exact ⟨hp, by omega⟩

private theorem complement_mem {n d : ℕ} (hd : d ∈ n.divisors) :
    n/d ∈ n.divisors := by
  have h := Nat.mem_divisors.mp hd
  exact Nat.mem_divisors.mpr ⟨⟨d, (Nat.div_mul_cancel h.1).symm⟩, h.2⟩

private theorem complement_invol {n d : ℕ} (hd : d ∈ n.divisors) :
    n / (n / d) = d := by
  have he := Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1
  have hpos := div_pos_of_mem (complement_mem hd)
  exact Nat.div_eq_of_eq_mul_right hpos he.symm

private theorem complement_le {n a b : ℕ} (ha : a ∈ n.divisors) (hb : b ∈ n.divisors) :
    n/a ≤ n/b ↔ b ≤ a := by
  have ha' := Nat.div_mul_cancel (Nat.mem_divisors.mp ha).1
  have hb' := Nat.div_mul_cancel (Nat.mem_divisors.mp hb).1
  constructor
  · intro h
    by_contra! h'
    have hmul := Nat.mul_lt_mul_of_pos_left h' (div_pos_of_mem (complement_mem ha))
    have hle := Nat.mul_le_mul_right b h
    omega
  · intro h
    by_contra! h'
    have hmul := Nat.mul_lt_mul_of_pos_right h' (div_pos_of_mem hb)
    have hle := Nat.mul_le_mul_left (n/a) h
    omega

private theorem complement_gap {n a b : ℕ} (ha : a ∈ n.divisors) (hb : b ∈ n.divisors)
    (hgap : 2*a < b) : 2*(n/b) < n/a := by
  have ha' := Nat.div_mul_cancel (Nat.mem_divisors.mp ha).1
  have hb' := Nat.div_mul_cancel (Nat.mem_divisors.mp hb).1
  by_contra! h
  have hmul := Nat.mul_lt_mul_of_pos_left hgap (div_pos_of_mem (complement_mem hb))
  have hle := Nat.mul_le_mul_right a h
  rw [mul_assoc] at hle
  rw [← mul_assoc, mul_comm (n/b) 2, mul_assoc] at hmul
  omega

-- Taking complementary divisors reverses the gaps.
private def flipCut (n : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (n/p.2, n/p.1)

private theorem flipCut_mem {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ cuts n) :
    flipCut n p ∈ cuts n := by
  obtain ⟨ha, hb, hab, hgap⟩ := mem_cut.mp hp
  refine mem_cut.mpr ⟨complement_mem hb, complement_mem ha,
    complement_gap ha hb hab, ?_⟩
  intro d hd
  rcases hgap (n/d) (complement_mem hd) with h | h
  · exact Or.inr ((complement_le ha (complement_mem hd)).2 h |>.trans_eq (complement_invol hd))
  · exact Or.inl ((complement_invol hd).symm.trans_le ((complement_le (complement_mem hd) hb).2 h))

private theorem flipCut_invol {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ cuts n) :
    flipCut n (flipCut n p) = p := by
  obtain ⟨ha, hb, _, _⟩ := mem_cut.mp hp
  exact Prod.ext (complement_invol ha) (complement_invol hb)

private theorem rank_complement {n d : ℕ} (hd : d ∈ n.divisors) :
    rank n (n/d) = other n (rank n d) := by
  classical
  have hcard : ((cuts n).filter (fun p => p.2 ≤ n/d)).card =
      ((cuts n).filter (fun p => ¬ p.2 ≤ d)).card := by
    refine Finset.card_bij (fun p _ => flipCut n p) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hp, hpd⟩ := mem_filter.mp hp
      have hh := mem_cut.mp hp
      have hdb := (complement_le (complement_mem hd) hh.2.1).2 hpd
      rw [complement_invol hd] at hdb
      have hflip := (mem_cut.mp (flipCut_mem hp)).2.2.1
      change 2*(n/p.2) < n/p.1 at hflip
      exact mem_filter.mpr ⟨flipCut_mem hp, by change ¬ n/p.1 ≤ d; omega⟩
    · intro p hp q hq heq
      have hinv := congrArg (flipCut n) heq
      simpa only [flipCut_invol (mem_filter.mp hp).1,
        flipCut_invol (mem_filter.mp hq).1] using hinv
    · intro p hp
      obtain ⟨hp, hpd⟩ := mem_filter.mp hp
      obtain ⟨ha, hb, _, hgap⟩ := mem_cut.mp hp
      refine ⟨flipCut n p, mem_filter.mpr ⟨flipCut_mem hp, ?_⟩, flipCut_invol hp⟩
      exact (complement_le ha hd).mpr ((hgap d hd).resolve_right hpd)
  have hadd := Finset.card_filter_add_card_filter_not (s := cuts n) (fun p => p.2 ≤ d)
  unfold rank other blocks
  omega

private theorem oddPart_split (n : ℕ) : 2 ^ n.factorization 2 * oddPart n = n :=
  Nat.ordProj_mul_ordCompl_eq_self n 2

private theorem oddPart_mem {n : ℕ} (hn : n ≠ 0) : oddPart n ∈ oddDiv n := by
  refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hn⟩, Nat.not_dvd_ordCompl Nat.prime_two hn⟩
  exact ⟨2 ^ n.factorization 2, by rw [mul_comm, oddPart_split]⟩

private theorem oddDiv_eq {n : ℕ} (hn : n ≠ 0) : oddDiv n = (oddPart n).divisors := by
  have hm := mem_filter.mp (oddPart_mem hn)
  have hm' := (Nat.mem_divisors.mp hm.1).1
  have hm0 : oddPart n ≠ 0 := (Nat.ordCompl_pos 2 hn).ne'
  ext d
  rw [oddDiv, mem_filter, Nat.mem_divisors, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, _⟩, hodd⟩
    refine ⟨?_, hm0⟩
    rw [← oddPart_split n] at hd
    exact ((Nat.prime_two.coprime_iff_not_dvd.mpr hodd).symm.pow_right _).dvd_of_dvd_mul_left hd
  · rintro ⟨hd, _⟩
    exact ⟨⟨hd.trans hm', hn⟩, fun h => hm.2 (h.trans hd)⟩

private theorem tower_mem {n d i : ℕ} (hn : n ≠ 0) (hd : d ∈ oddDiv n)
    (hi : i ≤ n.factorization 2) : 2 ^ i * d ∈ n.divisors := by
  rw [oddDiv_eq hn] at hd
  have hp : 2 ^ i ∣ 2 ^ n.factorization 2 :=
    (Nat.dvd_prime_pow Nat.prime_two).2 ⟨i, hi, rfl⟩
  refine Nat.mem_divisors.mpr ⟨?_, hn⟩
  rw [← oddPart_split n]
  exact Nat.mul_dvd_mul hp (Nat.mem_divisors.mp hd).1

private theorem tower_factor {i d : ℕ} (hodd : ¬ 2 ∣ d) :
    (2 ^ i * d).factorization 2 = i := by
  have hd0 : d ≠ 0 := by
    intro h
    exact hodd (h ▸ dvd_zero 2)
  simp [Nat.factorization_mul (by positivity : (2 : ℕ) ^ i ≠ 0) hd0,
    Nat.prime_two.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hodd]

-- Index every divisor by its exponent of two and its odd part.
private theorem sum_divisor_towers {n : ℕ} (hn : n ≠ 0) (f : ℕ → ℕ) :
    ∑ b ∈ n.divisors, f b =
      ∑ i ∈ range (n.factorization 2 + 1), ∑ d ∈ oddDiv n, f (2 ^ i * d) := by
  classical
  rw [← Finset.sum_product (range (n.factorization 2 + 1)) (oddDiv n)
    (fun p : ℕ × ℕ => f (2 ^ p.1 * p.2))]
  symm
  refine Finset.sum_bij (fun p _ => 2 ^ p.1 * p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    obtain ⟨hi, hd⟩ := mem_product.mp hp
    exact tower_mem hn hd (Nat.le_of_lt_succ (mem_range.mp hi))
  · rintro ⟨i,a⟩ hp ⟨j,b⟩ hq h
    have ha := (mem_filter.mp (mem_product.mp hp).2).2
    have hb := (mem_filter.mp (mem_product.mp hq).2).2
    change 2^i*a = 2^j*b at h
    have hij : i = j := by
      simpa only [tower_factor ha, tower_factor hb] using
        congrArg (fun d : ℕ => d.factorization 2) h
    subst j
    exact Prod.ext rfl (Nat.mul_left_cancel (by positivity) h)
  · intro b hb
    have hb0 : b ≠ 0 := by
      intro hz
      have hb' := (Nat.mem_divisors.mp hb).1
      subst b
      exact hn (by simpa using hb')
    have hi : b.factorization 2 ≤ n.factorization 2 :=
      (Nat.factorization_le_iff_dvd hb0 hn).2 (Nat.mem_divisors.mp hb).1 2
    have hbo := mem_filter.mp (oddPart_mem hb0)
    have hd : oddPart b ∈ oddDiv n := mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hbo.1).1.trans (Nat.mem_divisors.mp hb).1, hn⟩,
        hbo.2⟩
    exact ⟨(b.factorization 2, oddPart b), mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hi), hd⟩,
      oddPart_split b⟩

private theorem scale_pow_sum (n : ℕ) :
    ∑ i ∈ range (n.factorization 2 + 1), (2 : ℕ)^i = scale n := by
  have h := geom_sum_mul_add (1 : ℕ) (n.factorization 2 + 1)
  norm_num at h
  unfold scale
  omega

private theorem weighted_sum {n : ℕ} (hn : n ≠ 0) (f : ℕ → ℕ)
    (h : ∀ d ∈ oddDiv n, ∀ i ≤ n.factorization 2, f (2^i*d) = 2^i * f d) :
    ∑ d ∈ n.divisors, f d = scale n * ∑ d ∈ oddDiv n, f d := by
  rw [sum_divisor_towers hn, ← scale_pow_sum, Finset.sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun d hd => h d hd i (Nat.le_of_lt_succ (mem_range.mp hi))

-- The two endpoints are odd, so twice the interval cardinality is their difference.
private theorem cell_card_pair {n d e : ℕ} (hd : ¬ 2 ∣ d) (he : ¬ 2 ∣ e)
    (hpair : d * e = oddPart n) (heq : oddPart n / d = e) :
    ((cells n d).card : ℚ) = (scale n : ℚ) * (((d : ℚ) + e) / 2) := by
  let q : ℤ := ((2 ^ n.factorization 2 : ℕ) : ℤ)
  have hq : 0 < q := by dsimp [q]; positivity
  have hdn : 0 < d := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    exact hd (dvd_zero 2)
  have hen : 0 < e := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    exact he (dvd_zero 2)
  have hsplit : n = 2 ^ n.factorization 2 * (d*e) := by
    rw [hpair]
    exact (Nat.ordProj_mul_ordCompl_eq_self n 2).symm
  have hnd : n/d = 2 ^ n.factorization 2 * e :=
    Nat.div_eq_of_eq_mul_right hdn (calc
      n = 2 ^ n.factorization 2 * (d*e) := hsplit
      _ = _ := by ring)
  have hne : n/e = 2 ^ n.factorization 2 * d :=
    Nat.div_eq_of_eq_mul_right hen (calc
      n = 2 ^ n.factorization 2 * (d*e) := hsplit
      _ = _ := by ring)
  have hl : leftEnd n d = (d:ℤ) - 2 * (q * (e:ℤ)) := by
    simp [leftEnd, hnd, q]
  have hr : rightEnd n d = 2 * (q * (d:ℤ)) - (e:ℤ) := by
    simp [rightEnd, leftEnd, heq, hne, q]
  have hdmod := Nat.dvd_iff_mod_eq_zero.not.mp hd
  have hemod := Nat.dvd_iff_mod_eq_zero.not.mp he
  have hd' : (d:ℤ) = 2 * ((d/2 : ℕ) : ℤ) + 1 := by omega
  have he' : (e:ℤ) = 2 * ((e/2 : ℕ) : ℤ) + 1 := by omega
  have hlength : 2 * ((rightEnd n d - 1)/2 + 1 - (leftEnd n d + 1)/2) =
      (2*q-1)*((d:ℤ)+(e:ℤ)) := by
    calc
      _ = 2*(q*(d:ℤ)) + 2*(q*(e:ℤ)) - ((d:ℤ)+(e:ℤ)) := by omega
      _ = _ := by ring
  have hnonneg : 0 ≤ (rightEnd n d - 1)/2 + 1 - (leftEnd n d + 1)/2 := by
    have hmul : 0 ≤ (2*q-1)*((d:ℤ)+(e:ℤ)) :=
      mul_nonneg (by omega) (by positivity)
    omega
  have hscale : (scale n : ℤ) = 2*q-1 := by
    have hp : 0 < (2 : ℕ) ^ (n.factorization 2 + 1) := by positivity
    unfold scale
    rw [Nat.cast_sub (by omega : 1 ≤ (2:ℕ) ^ (n.factorization 2 + 1)), pow_succ']
    simp [q]
  have hcard : 2 * ((cells n d).card : ℤ) = (scale n : ℤ)*((d:ℤ)+(e:ℤ)) := by
    rw [cells, Int.card_Icc, Int.toNat_of_nonneg hnonneg, hscale, hlength]
  have hcast : 2 * ((cells n d).card : ℚ) = (scale n : ℚ)*((d:ℚ)+(e:ℚ)) := by
    exact_mod_cast hcard
  linarith only [hcast]

private theorem rank_tower {n d i : ℕ} (hn : n ≠ 0) (hd : d ∈ oddDiv n)
    (hi : i ≤ n.factorization 2) : rank n (2 ^ i * d) = rank n d := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_assoc, rank_double (tower_mem hn hd (by omega)), ih (by omega)]

private def coOdd (n d : ℕ) : ℕ := oddPart n / d

private theorem coOdd_mem {n d : ℕ} (hn : n ≠ 0) (hd : d ∈ oddDiv n) :
    coOdd n d ∈ oddDiv n := by
  rw [oddDiv_eq hn] at hd ⊢
  exact complement_mem hd

private theorem coOdd_invol {n d : ℕ} (hn : n ≠ 0) (hd : d ∈ oddDiv n) :
    coOdd n (coOdd n d) = d := by
  rw [oddDiv_eq hn] at hd
  exact complement_invol hd

private theorem coOdd_mul {n d : ℕ} (hn : n ≠ 0) (hd : d ∈ oddDiv n) :
    d * coOdd n d = oddPart n := by
  rw [oddDiv_eq hn] at hd
  rw [mul_comm]
  exact Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1

private theorem coOdd_rank {n d : ℕ} (hn : n ≠ 0) (hd : d ∈ oddDiv n) :
    rank n (coOdd n d) = other n (rank n d) := by
  have hd' := (mem_filter.mp hd).1
  have hdiv : n / d = 2 ^ n.factorization 2 * coOdd n d :=
    Nat.div_eq_of_eq_mul_right (div_pos_of_mem hd') (calc
      n = 2 ^ n.factorization 2 * oddPart n := (oddPart_split n).symm
      _ = _ := by rw [← coOdd_mul hn hd]; ring)
  have hr := rank_complement hd'
  rw [hdiv, rank_tower hn (coOdd_mem hn hd) le_rfl] at hr
  exact hr

private def blockOdds (n k : ℕ) : Finset ℕ :=
  (oddDiv n).filter (fun d => rank n d = k)

private theorem paired_row {n k : ℕ} (hn : n ≠ 0) (hk : k ≤ blocks n) :
    row n k = ∑ d ∈ blockOdds n k, (((d : ℚ) + coOdd n d) / 2) := by
  have hwt (j : ℕ) : (oddWeight n j : ℚ) = ∑ d ∈ blockOdds n j, (d : ℚ) := by
    rw [blockOdds, Finset.sum_filter]
    simp only [oddWeight, Nat.cast_sum]
    refine sum_congr rfl fun d _ => ?_
    split_ifs <;> simp
  have hpair : ∑ d ∈ blockOdds n k, (coOdd n d : ℚ) =
      ∑ e ∈ blockOdds n (other n k), (e : ℚ) := by
    refine Finset.sum_bij (fun d _ => coOdd n d) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro d hd
      obtain ⟨hd, hr⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨coOdd_mem hn hd, by rw [coOdd_rank hn hd, hr]⟩
    · intro d hd e he h
      simpa only [coOdd_invol hn (mem_filter.mp hd).1, coOdd_invol hn (mem_filter.mp he).1]
        using congrArg (coOdd n) h
    · intro e he
      obtain ⟨he, hr⟩ := mem_filter.mp he
      have hh : other n (other n k) = k := by unfold other; omega
      refine ⟨coOdd n e, mem_filter.mpr ⟨coOdd_mem hn he, ?_⟩, coOdd_invol hn he⟩
      rw [coOdd_rank hn he, hr, hh]
  rw [row, hwt, hwt, ← hpair, ← Finset.sum_add_distrib, Finset.sum_div]

private theorem row_nat {n k : ℕ} (hn : n ≠ 0) (hk : k ≤ blocks n) :
    ∃ z : ℕ, row n k = (z : ℚ) := by
  refine ⟨∑ d ∈ blockOdds n k, (d + coOdd n d) / 2, ?_⟩
  rw [paired_row hn hk, Nat.cast_sum]
  refine sum_congr rfl fun d hd => ?_
  have hd' := (mem_filter.mp hd).1
  have hdmod := Nat.dvd_iff_mod_eq_zero.not.mp (mem_filter.mp hd').2
  have hemod := Nat.dvd_iff_mod_eq_zero.not.mp (mem_filter.mp (coOdd_mem hn hd')).2
  have hnat : 2 * ((d + coOdd n d) / 2) = d + coOdd n d := by omega
  have hrat : 2 * (((d + coOdd n d) / 2 : ℕ) : ℚ) = (d : ℚ) + coOdd n d := by
    exact_mod_cast hnat
  linarith only [hrat]

private theorem scaled_part {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    symmetricPart n k = (scale n : ℚ) * row n k := by
  have hall (j : ℕ) : allWeight n j = scale n * oddWeight n j :=
    weighted_sum hn (fun d => if rank n d = j then d else 0) (by
      intro d hd i hi
      rw [rank_tower hn hd hi]
      split_ifs <;> simp)
  unfold symmetricPart row
  rw [hall, hall]
  push_cast
  ring

private theorem scale_pos (n : ℕ) : 0 < scale n := by
  have hp : 0 < (2 : ℕ) ^ n.factorization 2 := by positivity
  unfold scale
  rw [pow_succ']
  omega

end OMA.A395160Even

open OMA.A395160Even in
theorem OMA.solution : OMA.R_oeis_a395160_R1.H1 := by
  intro n hn _
  refine ⟨blocks_eq_regions n, fun k _ hk => ⟨row_nat hn.ne' hk, ?_, ?_, ?_, ?_⟩⟩
  · rw [← blocks_eq_regions n]
    rfl
  · have hs : (scale n : ℚ) ≠ 0 := by exact_mod_cast (scale_pos n).ne'
    apply (eq_div_iff hs).2
    rw [scaled_part hn.ne']
    ring
  · have htotal : ∑ d ∈ n.divisors, (d : ℚ) =
        (scale n : ℚ) * ∑ d ∈ oddDiv n, (d : ℚ) := by
      simpa only [id, Nat.cast_sum, Nat.cast_mul] using
        congrArg (fun z : ℕ => (z : ℚ)) (weighted_sum hn.ne' id (fun _ _ _ _ => rfl))
    have hpos : 0 < ∑ d ∈ n.divisors, (d : ℚ) :=
      Finset.sum_pos (fun d hd => by exact_mod_cast div_pos_of_mem hd)
        ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, hn.ne'⟩⟩
    apply (eq_div_iff hpos.ne').2
    rw [htotal, scaled_part hn.ne']
    ring
  · rw [scaled_part hn.ne', paired_row hn.ne' hk, Finset.mul_sum]
    refine sum_congr rfl fun d hd => ?_
    have hd' := (mem_filter.mp hd).1
    exact (cell_card_pair (mem_filter.mp hd').2 (mem_filter.mp (coOdd_mem hn.ne' hd')).2
      (coOdd_mul hn.ne' hd') rfl).symm
