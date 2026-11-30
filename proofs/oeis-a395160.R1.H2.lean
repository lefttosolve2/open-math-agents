import OMAReductions.R_oeis_a395160_R1

-- Step H2 of reduction oeis-a395160.R1 (reductions/oeis-a395160.R1.lean)
-- Credit: @julianibarz

open Finset OMA.S_oeis_a395160

namespace A395160Odd

private theorem complement_dvd {n d : ℕ} (hd : d ∣ n) : n / d ∣ n :=
  ⟨d, (Nat.div_mul_cancel hd).symm⟩

private theorem complement_mem {n d : ℕ} (hd : d ∈ n.divisors) :
    n / d ∈ n.divisors := by
  obtain ⟨hd, hn⟩ := Nat.mem_divisors.mp hd
  exact Nat.mem_divisors.mpr ⟨complement_dvd hd, hn⟩

private theorem complement_complement {n d : ℕ} (hd : d ∈ n.divisors) :
    n / (n / d) = d := by
  obtain ⟨hd, hn⟩ := Nat.mem_divisors.mp hd
  exact Nat.div_div_self hd hn

private theorem complement_gap {n a b : ℕ} (ha : a ∈ n.divisors)
    (hb : b ∈ n.divisors) (hgap : 2 * a < b) : 2 * (n / b) < n / a := by
  have hapos : 0 < a := Nat.pos_of_mem_divisors ha
  have hbpos : 0 < n / b := Nat.pos_of_mem_divisors (complement_mem hb)
  have hmul := Nat.mul_lt_mul_of_pos_right hgap hbpos
  have han : n / a * a = n := Nat.div_mul_cancel (Nat.mem_divisors.mp ha).1
  have hbn : b * (n / b) = n := Nat.mul_div_cancel' (Nat.mem_divisors.mp hb).1
  have hc : (2 * (n / b)) * a < (n / a) * a := by
    rw [han]
    rw [hbn] at hmul
    simpa [mul_assoc, mul_comm a (n / b)] using hmul
  exact (mul_lt_mul_iff_left₀ hapos).mp hc

private theorem complement_le {n a b : ℕ} (ha : a ∈ n.divisors)
    (hb : b ∈ n.divisors) : n / b ≤ n / a ↔ a ≤ b := by
  constructor
  · intro h
    simpa only [complement_complement ha, complement_complement hb] using
      Nat.div_le_div_left (a := n) h (Nat.pos_of_mem_divisors (complement_mem hb))
  · intro h
    exact Nat.div_le_div_left h (Nat.pos_of_mem_divisors ha)

private def mirror (n : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (n / p.2, n / p.1)

private theorem mem_cuts {n : ℕ} {p : ℕ × ℕ} :
    p ∈ cuts n ↔ p.1 ∈ n.divisors ∧ p.2 ∈ n.divisors ∧
      2 * p.1 < p.2 ∧ ∀ e ∈ n.divisors, e ≤ p.1 ∨ p.2 ≤ e := by
  simp only [cuts, mem_filter, mem_product, and_assoc]

private theorem mirror_mem {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ cuts n) :
    mirror n p ∈ cuts n := by
  obtain ⟨ha, hb, hgap, hadj⟩ := mem_cuts.mp hp
  refine mem_cuts.mpr ⟨complement_mem hb, complement_mem ha, complement_gap ha hb hgap, ?_⟩
  intro e he
  rcases hadj (n / e) (complement_mem he) with h | h
  · right
    simpa [mirror, complement_complement he] using
      (complement_le (complement_mem he) ha).mpr h
  · left
    simpa [mirror, complement_complement he] using
      (complement_le hb (complement_mem he)).mpr h

private theorem mirror_mirror {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ cuts n) :
    mirror n (mirror n p) = p := by
  obtain ⟨ha, hb, _, _⟩ := mem_cuts.mp hp
  exact Prod.ext (complement_complement ha) (complement_complement hb)

private theorem mirror_le_iff {n d : ℕ} {p : ℕ × ℕ}
    (hd : d ∈ n.divisors) (hp : p ∈ cuts n) :
    (mirror n p).2 ≤ n / d ↔ ¬ p.2 ≤ d := by
  obtain ⟨ha, _, hgap, hadj⟩ := mem_cuts.mp hp
  change n / p.1 ≤ n / d ↔ ¬ p.2 ≤ d
  rw [complement_le hd ha]
  have h := hadj d hd
  omega

-- Mirroring exchanges the cuts counted by a divisor with the cuts past it.
private theorem rank_complement {n d : ℕ} (hd : d ∈ n.divisors) :
    rank n (n / d) = other n (rank n d) := by
  classical
  have hcard : ((cuts n).filter (fun p => ¬ p.2 ≤ d)).card =
      ((cuts n).filter (fun p => p.2 ≤ n / d)).card := by
    refine card_bij (fun p _ => mirror n p) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hp, h⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mirror_mem hp, (mirror_le_iff hd hp).mpr h⟩
    · intro p hp q hq h
      simpa only [mirror_mirror (mem_filter.mp hp).1, mirror_mirror (mem_filter.mp hq).1]
        using congrArg (mirror n) h
    · intro q hq
      obtain ⟨hq, h⟩ := mem_filter.mp hq
      have hmem := mirror_mem hq
      refine ⟨mirror n q, mem_filter.mpr ⟨hmem, (mirror_le_iff hd hmem).mp ?_⟩,
        mirror_mirror hq⟩
      simpa only [mirror_mirror hq] using h
  have hpartition := Finset.card_filter_add_card_filter_not (s := cuts n) (fun p => p.2 ≤ d)
  unfold rank other blocks
  omega

private theorem two_not_dvd_of_odd {n : ℕ} (hn : Odd n) : ¬ 2 ∣ n :=
  fun h => (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr h)

private theorem odd_divisor {n d : ℕ} (hn : Odd n) (hd : d ∈ n.divisors) : Odd d := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  exact fun he => two_not_dvd_of_odd hn (he.trans (Nat.mem_divisors.mp hd).1)

private theorem oddDiv_eq_divisors {n : ℕ} (hn : Odd n) : oddDiv n = n.divisors := by
  ext d
  simp only [oddDiv, mem_filter, and_iff_left_iff_imp]
  exact fun hd => two_not_dvd_of_odd (odd_divisor hn hd)

private theorem two_factorization {n : ℕ} (hn : Odd n) : n.factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (two_not_dvd_of_odd hn)

-- Odd endpoints give an interval cardinality equal to the mean of the paired divisors.
private theorem cell_card {n d : ℕ} (hn : Odd n) (hd : d ∈ n.divisors) :
    ((cells n d).card : ℚ) = ((d : ℚ) + (n / d : ℕ)) / 2 := by
  obtain ⟨hdiv, hn0⟩ := Nat.mem_divisors.mp hd
  obtain ⟨a, ha⟩ := odd_divisor hn hd
  obtain ⟨b, hb⟩ := odd_divisor hn (complement_mem hd)
  have ha' : (d : ℤ) = 2 * (a : ℤ) + 1 := by exact_mod_cast ha
  have hb' : ((n / d : ℕ) : ℤ) = 2 * (b : ℤ) + 1 := by exact_mod_cast hb
  have hop : oddPart n = n := by simp [oddPart, two_factorization hn]
  have hcard : (cells n d).card = a + b + 1 := by
    rw [cells, Int.card_Icc, rightEnd, hop, leftEnd, leftEnd, Nat.div_div_self hdiv hn0,
      ha', hb']
    omega
  rw [hcard]
  push_cast
  have haq : (d : ℚ) = 2 * (a : ℚ) + 1 := by exact_mod_cast ha
  have hbq : ((n / d : ℕ) : ℚ) = 2 * (b : ℚ) + 1 := by exact_mod_cast hb
  rw [haq, hbq]
  ring

private theorem regionCount_eq_blocks {n : ℕ} : regionCount n = blocks n := by
  unfold regionCount blocks
  congr 2
  ext p
  simp only [cuts, mem_filter, mem_product]
  constructor
  · rintro ⟨hp, ⟨_, hle, hodd, hadj⟩⟩
    refine ⟨hp, lt_of_le_of_ne hle ?_, hadj⟩
    intro heq
    exact hodd ⟨p.1, heq.symm⟩
  · rintro ⟨hp, hlt, hadj⟩
    refine ⟨hp, by omega, hlt.le, ?_, hadj⟩
    rintro ⟨e, he⟩
    obtain ⟨hdiv, hn⟩ := Nat.mem_divisors.mp hp.2
    have hep : e ∣ p.2 := ⟨2, by rw [he, Nat.mul_comm]⟩
    rcases hadj e (Nat.mem_divisors.mpr ⟨hep.trans hdiv, hn⟩) with h | h <;> omega

-- The complementary-divisor bijection sends this block to the opposite block.
private theorem symmetricPart_eq_cells {n k : ℕ} (hn : Odd n) (hk : k ≤ blocks n) :
    symmetricPart n k =
      ∑ d ∈ (oddDiv n).filter (fun d => rank n d = k), ((cells n d).card : ℚ) := by
  have hother : other n (other n k) = k := by
    unfold other
    omega
  have hweights (j : ℕ) : (allWeight n j : ℚ) =
      ∑ d ∈ n.divisors.filter (fun d => rank n d = j), (d : ℚ) := by
    rw [allWeight, ← Finset.sum_filter]
    push_cast
    rfl
  have hsum : (∑ d ∈ n.divisors.filter (fun d => rank n d = k), ((n / d : ℕ) : ℚ)) =
      ∑ d ∈ n.divisors.filter (fun d => rank n d = other n k), (d : ℚ) := by
    refine sum_bij (fun d _ => n / d) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro d hd
      obtain ⟨hd, hr⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨complement_mem hd, (rank_complement hd).trans (congrArg (other n) hr)⟩
    · intro d hd e he h
      simpa only [complement_complement (mem_filter.mp hd).1,
        complement_complement (mem_filter.mp he).1] using congrArg (fun x => n / x) h
    · intro e he
      obtain ⟨he, hr⟩ := mem_filter.mp he
      have h := (rank_complement he).trans ((congrArg (other n) hr).trans hother)
      exact ⟨n / e, mem_filter.mpr ⟨complement_mem he, h⟩, complement_complement he⟩
  rw [oddDiv_eq_divisors hn, symmetricPart, hweights, hweights, ← hsum,
    ← sum_add_distrib, Finset.sum_div]
  exact sum_congr rfl (fun d hd => (cell_card hn (mem_filter.mp hd).1).symm)

end A395160Odd

open A395160Odd

theorem OMA.solution : OMA.R_oeis_a395160_R1.H2 := by
  intro n hn0 hn
  have hodds := oddDiv_eq_divisors hn
  have hsum : (∑ d ∈ n.divisors, (d : ℚ)) ≠ 0 := by
    have hone : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, hn0.ne'⟩
    have hle : (1 : ℚ) ≤ ∑ d ∈ n.divisors, (d : ℚ) := by
      simpa using (Finset.single_le_sum (f := fun d : ℕ => (d : ℚ))
        (fun i _ => Nat.cast_nonneg i) hone)
    linarith
  refine ⟨regionCount_eq_blocks.symm, ?_⟩
  intro k _ hk
  have hrow : row n k = symmetricPart n k := by
    simp [row, symmetricPart, oddWeight, allWeight, hodds]
  have hcells := symmetricPart_eq_cells hn hk
  refine ⟨?_, ?_, ?_, ?_, hcells⟩
  · refine ⟨∑ d ∈ (oddDiv n).filter (fun d => rank n d = k), (cells n d).card, ?_⟩
    rw [hrow, hcells, Nat.cast_sum]
  · simp only [row, other, regionCount_eq_blocks]
  · simp [scale, two_factorization hn, hrow]
  · rw [hrow, hodds, mul_div_cancel_right₀ _ hsum]
