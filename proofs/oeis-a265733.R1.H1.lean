import OMAReductions.R_oeis_a265733_R1

-- Credit: @archittyagi06. The digit decomposition and cardinality argument
-- adapt @Air-crypto's parent reduction. The independent finite sieve uses
-- all primes below 300 and tests the raw candidates themselves.
namespace DecimalPrimeBound
open Finset OMA.S_oeis_a265733

private def rep : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + 10 * rep n

private lemma rep_formula (n : ℕ) : 9 * rep n + 1 = 10 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rep, pow_succ, ← ih]
    ring

private def raw (n i d : ℕ) : ℤ :=
  (rep n : ℤ) + ((d : ℤ) - 1) * (10 : ℤ)^i

private lemma ofDigits_all_ones (l : List ℕ) (hl : l.length ≤ l.count 1) :
    @Nat.ofDigits ℕ _ 10 l = rep l.length := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    by_cases hd : d = 1
    · subst d
      simp only [List.length_cons, List.count_cons_self] at hl
      simp only [Nat.ofDigits, List.length_cons, rep]
      rw [ih (by omega)]
      rfl
    · rw [List.length_cons, List.count_cons_of_ne hd] at hl
      have h := List.count_le_length (a := 1) (l := l)
      omega

private lemma ofDigits_almost_ones (l : List ℕ) (hl : l.length ≤ l.count 1 + 1)
    (hr : ∀ d ∈ l, d < 10) :
    (@Nat.ofDigits ℕ _ 10 l : ℤ) = rep l.length ∨
      ∃ i d : ℕ, i < l.length ∧ d < 10 ∧ d ≠ 1 ∧
        (@Nat.ofDigits ℕ _ 10 l : ℤ) = raw l.length i d := by
  induction l with
  | nil => exact Or.inl rfl
  | cons d l ih =>
    by_cases hd : d = 1
    · subst d
      simp only [List.length_cons, List.count_cons_self] at hl
      rcases ih (by omega) (fun x hx => hr x (List.mem_cons_of_mem _ hx)) with h | ⟨i,v,hi,hv,hv1,h⟩
      · left
        simp only [Nat.ofDigits, List.length_cons, rep, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_one, h]
      · right
        refine ⟨i+1,v,by simp; omega,hv,hv1,?_⟩
        simp only [Nat.ofDigits, List.length_cons, raw, rep, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_one, h, pow_succ]
        ring
    · right
      rw [List.length_cons, List.count_cons_of_ne hd] at hl
      refine ⟨0,d,by simp,hr d (List.mem_cons_self),hd,?_⟩
      simp only [Nat.ofDigits, List.length_cons, raw, rep, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one, pow_zero, mul_one]
      have ht := congrArg (fun x : ℕ => (x : ℤ)) (ofDigits_all_ones l (by omega))
      change (d : ℤ) + 10 * (@Nat.ofDigits ℕ _ 10 l : ℤ) = _
      rw [ht]
      ring


private def M : ℕ := 2043779758005154482257388030892804056228591188672553240869361360495290305558100337270153956915591354354320728837959427210

private lemma prime_coprime {p : ℕ} (hp : p.Prime) (h : 300 < p) :
    p.Coprime M := by
  have hq (q : ℕ) (lo : 0 < q) (hi : q < p) : p.Coprime q :=
    hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt lo hi)
  change p.Coprime (2*3*5*7*11*13*17*19*23*29*31*37*41*43*47*53*59*61*67*71*73*79*83*89*97*101*103*107*109*113*127*131*137*139*149*151*157*163*167*173*179*181*191*193*197*199*211*223*227*229*233*239*241*251*257*263*269*271*277*281*283*293)
  repeat' apply Nat.Coprime.mul_right
  all_goals apply hq <;> omega

private def digitSum (r t : ℕ) : ℕ :=
  ∑ d ∈ range 10, if d ≠ 1 ∧ Nat.gcd (r + d*t - t) M = 1 then 1 else 0

private def total (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => total r i + digitSum r (10^i)

private lemma total_eq (r n : ℕ) :
    total r n = ∑ i ∈ range n, digitSum r (10^i) := by
  induction n with
  | zero => simp [total]
  | succ i ih => rw [total, ih, sum_range_succ]

private def score (n : ℕ) := 1 + total ((10^n-1)/9) n

private theorem estimate (n : ℕ) (hn : 4 ≤ n) : a n ≤ score n := by
  let good := ((range n) ×ˢ range 10).filter (fun (i,d) =>
    d ≠ 1 ∧ Nat.gcd (rep n + d*10^i - 10^i) M = 1)
  let image := good.image (fun (i,d) => (raw n i d).toNat)
  have hcard : good.card = total (rep n) n := by
    rw [total_eq]
    unfold good digitSum
    rw [card_filter, sum_product]
  have hrep : rep n = (10^n-1)/9 := by
    have h := rep_formula n
    omega
  unfold a
  calc
    _ ≤ (insert (rep n) image).card := by
      apply card_le_card
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpm,hprime,hcount⟩
      obtain ⟨hlo,hhi⟩ := mem_Ico.mp hpm
      have hd : (Nat.digits 10 p).length = n := by
        have h1 := (Nat.digits_length_le_iff (by decide : 1 < 10) p).2 hhi
        have h2 := (Nat.lt_digits_length_iff (by decide : 1 < 10) p).2 hlo
        omega
      have hdl : (Nat.digits 10 p).length ≤ (Nat.digits 10 p).count 1 + 1 := by omega
      rcases ofDigits_almost_ones (Nat.digits 10 p) hdl
        (fun d hm => Nat.digits_lt_base (by decide : 1 < 10) hm) with h | ⟨i,d,hi,hd',hd1,he⟩
      · change (@Nat.ofDigits ℕ _ 10 (Nat.digits 10 p) : ℤ) = _ at h
        rw [Nat.ofDigits_digits, hd] at h
        exact mem_insert.mpr (Or.inl (by exact_mod_cast h))
      · change (@Nat.ofDigits ℕ _ 10 (Nat.digits 10 p) : ℤ) = _ at he
        rw [Nat.ofDigits_digits, hd] at he
        have hpbig : 300 < p := by
          have hpow : 10^3 ≤ 10^(n-1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hv : p + 10^i = rep n + d*10^i := by
          zify
          simp only [raw] at he
          linear_combination he
        have hc := (prime_coprime hprime hpbig).gcd_eq_one
        apply mem_insert_of_mem
        apply mem_image.mpr
        refine ⟨(i,d), ?_, ?_⟩
        · change (i,d) ∈ ((range n) ×ˢ range 10).filter _
          apply mem_filter.mpr
          exact ⟨mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr hd'⟩,
            hd1, by simpa only [← hv, Nat.add_sub_cancel] using hc⟩
        · simp [← he]
    _ ≤ image.card + 1 := card_insert_le _ _
    _ ≤ score n := by
      have h := card_image_le (s := good) (f := fun (i,d) => (raw n i d).toNat)
      change image.card ≤ good.card at h
      rw [hcard,hrep] at h
      unfold score
      omega

/-- Check a bounded interval using consecutive natural indices. -/
private def block (lo : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => block lo k && decide (score (lo+k) ≤ 4*(lo+k))

private theorem from_block {lo k : ℕ} (h : block lo k = true)
    {n : ℕ} (hn : lo ≤ n) (hk : n < lo+k) : score n ≤ 4*n := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hs := Bool.and_eq_true_iff.mp h
    by_cases he : n = lo+k
    · subst n
      exact of_decide_eq_true hs.2
    · exact ih hs.1 (by omega)


set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem verified_0 : block 4 26 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem verified_1 : block 30 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem verified_2 : block 60 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem verified_3 : block 90 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem verified_4 : block 120 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem verified_5 : block 150 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem verified_6 : block 180 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem verified_7 : block 210 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem verified_8 : block 240 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem verified_9 : block 270 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem verified_10 : block 300 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem verified_11 : block 330 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem verified_12 : block 360 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem verified_13 : block 390 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem verified_14 : block 420 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem verified_15 : block 450 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem verified_16 : block 480 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem verified_17 : block 510 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem verified_18 : block 540 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem verified_19 : block 570 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem verified_20 : block 600 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem verified_21 : block 630 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem verified_22 : block 660 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem verified_23 : block 690 30 = true := by decide +kernel

private theorem bound_all (n : ℕ) (hlo : 4 ≤ n) (hhi : n < 720) : score n ≤ 4*n := by
  by_cases h0 : n < 30
  · exact from_block verified_0 (by omega) (by omega)
  by_cases h1 : n < 60
  · exact from_block verified_1 (by omega) (by omega)
  by_cases h2 : n < 90
  · exact from_block verified_2 (by omega) (by omega)
  by_cases h3 : n < 120
  · exact from_block verified_3 (by omega) (by omega)
  by_cases h4 : n < 150
  · exact from_block verified_4 (by omega) (by omega)
  by_cases h5 : n < 180
  · exact from_block verified_5 (by omega) (by omega)
  by_cases h6 : n < 210
  · exact from_block verified_6 (by omega) (by omega)
  by_cases h7 : n < 240
  · exact from_block verified_7 (by omega) (by omega)
  by_cases h8 : n < 270
  · exact from_block verified_8 (by omega) (by omega)
  by_cases h9 : n < 300
  · exact from_block verified_9 (by omega) (by omega)
  by_cases h10 : n < 330
  · exact from_block verified_10 (by omega) (by omega)
  by_cases h11 : n < 360
  · exact from_block verified_11 (by omega) (by omega)
  by_cases h12 : n < 390
  · exact from_block verified_12 (by omega) (by omega)
  by_cases h13 : n < 420
  · exact from_block verified_13 (by omega) (by omega)
  by_cases h14 : n < 450
  · exact from_block verified_14 (by omega) (by omega)
  by_cases h15 : n < 480
  · exact from_block verified_15 (by omega) (by omega)
  by_cases h16 : n < 510
  · exact from_block verified_16 (by omega) (by omega)
  by_cases h17 : n < 540
  · exact from_block verified_17 (by omega) (by omega)
  by_cases h18 : n < 570
  · exact from_block verified_18 (by omega) (by omega)
  by_cases h19 : n < 600
  · exact from_block verified_19 (by omega) (by omega)
  by_cases h20 : n < 630
  · exact from_block verified_20 (by omega) (by omega)
  by_cases h21 : n < 660
  · exact from_block verified_21 (by omega) (by omega)
  by_cases h22 : n < 690
  · exact from_block verified_22 (by omega) (by omega)
  exact from_block verified_23 (by omega) (by omega)

end DecimalPrimeBound

theorem OMA.solution : OMA.R_oeis_a265733_R1.H1 := by
  intro n hn hmax _
  exact (DecimalPrimeBound.estimate n hn).trans (DecimalPrimeBound.bound_all n hn hmax)
