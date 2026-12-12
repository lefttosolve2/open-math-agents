import OMAReductions.R_oeis_a247838_R1_H2_R2

/-!
# A247838, even input and a Mersenne intermediate prime

Credit: @para1lel. The dyadic exponent calculation is from @Air-crypto's
parent (#175412). For prime-power components compare @anywheredoor #168858
and @magnusbjorklof #216352 (the odd-input sibling). The Pell argument
below is our specialization from #270506 of @laurilehtinen's proof of
Ljunggren's theorem, proofs/oeis-a208242.R1.H4.R1.H1.lean (LTS receipt
12875, Wiki 611578). For the reciprocity test compare @MBimrose #249145.

Write q=2^p-1. Each local repunit R_d(r)=q^b determines its base as
floor((q^b)^(1/(d-1))). For odd prime bases we exclude 3 by reciprocity,
then square repunits by Pell descent. The order of q modulo r has odd
cofactor strictly below d-1 in b, forcing exact equality of the order
with b at length three. In particular the cubic exponent is prime to 3.
If all local powers are first powers, at least three different lengths
represent q away from base 2. A finite length sieve forces p ≥ 61.

The three uniform exclusions below remain open.
-/

namespace OMA.R_oeis_a247838_R1_H2_R2_H2_R1

open Finset ArithmeticFunction

private lemma odd_pow_add_one_factor {q : ℕ} (hq : Odd q) (b : ℕ) :
    ∃ r : ℕ, Odd r ∧ q ^ (2 * b + 1) + 1 = (q + 1) * r := by
  induction b with
  | zero => exact ⟨1, odd_one, by simp⟩
  | succ b ih =>
    obtain ⟨r, hr, he⟩ := ih
    have hminus : Even (q - 1) := by
      obtain ⟨a, ha⟩ := hq
      refine ⟨a, ?_⟩
      omega
    refine ⟨q ^ (2 * b + 1) * (q - 1) + r, (hminus.mul_left _).add_odd hr, ?_⟩
    obtain ⟨a, ha⟩ : ∃ a, q = a + 1 := ⟨q-1, by have := hq.pos; omega⟩
    calc
      q ^ (2 * (b+1) + 1) + 1 =
          q ^ (2 * b + 1) * ((q + 1) * (q - 1)) + (q ^ (2 * b + 1) + 1) := by
        rw [show 2 * (b+1) + 1 = (2*b+1) + 2 by omega, pow_add]
        simp [ha]
        ring
      _ = _ := by rw [he]; ring

private lemma mersenne_power_exponent_one {q b d : ℕ} (hq : 1 < q) (ho : Odd q)
    (hd : 2 ≤ d) (h : q ^ b + 1 = 2 ^ d) : b = 1 := by
  rcases Nat.even_or_odd b with he | ho'
  · exfalso
    obtain ⟨u, hu⟩ := he
    have hmod : (q : ZMod 4)^2 = 1 := by
      obtain ⟨i, hi⟩ := ho
      have hqeq : (q : ZMod 4) = 2 * (i : ZMod 4) + 1 := by
        simpa using congrArg (fun z : ℕ => (z : ZMod 4)) hi
      rw [hqeq]
      calc
        ((2 : ZMod 4) * i + 1) ^ 2 = 1 + 4 * ((i : ZMod 4) ^ 2 + i) := by ring
        _ = 1 := by rw [show (4 : ZMod 4) = 0 by decide, zero_mul, add_zero]
    have hh := congrArg (fun n : ℕ => (n : ZMod 4)) h
    push_cast at hh
    have hright : (2 : ZMod 4)^d = 0 := by
      rw [show d = 2 + (d - 2) by omega, pow_add, show (2 : ZMod 4)^2 = 0 by decide, zero_mul]
    rw [hright, show b = 2*u by omega, pow_mul, hmod, one_pow] at hh
    exact (show (1 : ZMod 4) + 1 ≠ 0 by decide) hh
  · obtain ⟨u, hu⟩ := ho'
    obtain ⟨r, hr, hre⟩ := odd_pow_add_one_factor ho u
    rw [hu, hre] at h
    obtain ⟨v, hv, hrv⟩ :=
      (Nat.dvd_prime_pow Nat.prime_two).mp (h ▸ dvd_mul_left r (q+1))
    have : v = 0 := by
      by_contra hv0
      exact hr.not_two_dvd_nat (hrv ▸ dvd_pow_self 2 hv0)
    rw [this, pow_zero] at hrv
    have hqp : q ^ b = q := by
      rw [← hu, hrv, mul_one] at hre
      omega
    exact Nat.pow_right_injective hq (by simpa using hqp)


private lemma mersenne_residues {q p : ℕ} (hp : p.Prime) (hop : Odd p)
    (he : q+1 = 2^p) : q%8 = 7 ∧ q%3 = 1 := by
  have hp3 : 3 ≤ p := by have := hp.two_le; obtain ⟨a, ha⟩ := hop; omega
  have h8 : 8 ∣ q+1 := he.symm ▸ pow_dvd_pow 2 hp3
  obtain ⟨u,rfl⟩ := hop
  have ht : (q+1) ≡ 2 [MOD 3] := by
    rw [he, pow_succ, pow_mul]
    simpa using ((show 2^2 ≡ 1 [MOD 3] by decide).pow u).mul_right 2
  change (q+1)%3 = 2 at ht
  omega

private lemma no_three {q d : ℕ} (hq : q.Prime) (hq8 : q%8 = 7) (hq3 : q%3 = 1)
    (hd : Odd d) (ho : d = orderOf ((3 : ℕ) : ZMod q)) : False := by
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (3 : ℕ).Prime := ⟨Nat.prime_three⟩
  have hs : IsSquare ((3 : ℕ) : ZMod q) := by
    obtain ⟨i,hi⟩ := hd
    have h1 := pow_orderOf_eq_one ((3 : ℕ) : ZMod q)
    rw [← ho, hi] at h1
    refine ⟨(3 : ZMod q)^(i+1), ?_⟩
    rw [← pow_add, show i+1+(i+1)=2*i+1+1 by omega, pow_succ _ (2*i+1)]
    norm_num at h1 ⊢
    rw [h1, one_mul]
  rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (show q%4=3 by omega)
    (by decide) (by omega)] at hs
  apply hs
  rw [← ZMod.natCast_mod q 3, hq3, Nat.cast_one]
  exact ⟨1, by simp⟩

set_option maxHeartbeats 5000000 in
private theorem odd_length_impossible {p k y : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 0 < k)
    (he : (∑ i ∈ range (2*k+1), p^i) = y^2) : False := by
  let pellB (b : ℕ) : ℕ → ℕ × ℕ := Nat.rec (motive := fun _ => ℕ × ℕ) (1, 1)
    (fun _ w => ((2 * b - 1) * w.1 + 2 * (b - 1) * w.2,
                 2 * b * w.1 + (2 * b - 1) * w.2))
  let XB (b j : ℕ) : ℕ := (pellB b j).1
  let YB (b j : ℕ) : ℕ := (pellB b j).2
  -- Descend the generalized Pell equation to the initial pair.
  have pellB_classified {b : ℕ} (hb : 1 < b) :
      ∀ X Y : ℕ, b * X ^ 2 = (b - 1) * Y ^ 2 + 1 → ∃ j : ℕ, X = XB b j ∧ Y = YB b j := by
    intro X
    induction X using Nat.strong_induction_on with
    | _ X ih =>
      intro Y heq
      have hXpos : 0 < X := by
        by_contra! h0
        have hX0 : X = 0 := by omega
        rw [hX0] at heq
        omega
      by_cases hX1 : X = 1
      · subst hX1
        have hY1 : Y = 1 := by
          have : (b - 1) * Y ^ 2 = (b - 1) * 1 := by omega
          have hY2 : Y ^ 2 = 1 := Nat.eq_of_mul_eq_mul_left (by omega) this
          nlinarith
        exact ⟨0, rfl, hY1⟩
      · have hXgt : 1 < X := by omega
        have hXY : X < Y := by
          by_contra! hle
          have hsq : Y ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hle 2
          have hmul : (b - 1) * Y ^ 2 ≤ (b - 1) * X ^ 2 := Nat.mul_le_mul_left _ hsq
          zify [show 1 ≤ b by omega] at heq hmul hXgt ⊢
          nlinarith
        have hX'pos : 2 * (b - 1) * Y < (2 * b - 1) * X := by
          have hsq : (2 * (b - 1) * Y) ^ 2 < ((2 * b - 1) * X) ^ 2 := by
            zify [show 1 ≤ b by omega, show 1 ≤ 2 * b by omega] at heq ⊢
            nlinarith
          exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq
        have hY'pos : 2 * b * X < (2 * b - 1) * Y := by
          by_contra! hle
          have h1 : ((2 * b - 1) * Y) ^ 2 ≤ (2 * b * X) ^ 2 := Nat.pow_le_pow_left hle 2
          have hY2 : Y ^ 2 ≤ 4 * b := by
            zify [show 1 ≤ b by omega, show 1 ≤ 2 * b by omega] at heq h1 ⊢
            have h4b : (4 * (b : ℤ)) * ((b : ℤ) * (X : ℤ) ^ 2) =
                (4 * (b : ℤ)) * (((b : ℤ) - 1) * (Y : ℤ) ^ 2 + 1) := congrArg _ heq
            linarith
          have hdiff : Y ^ 2 - 1 = b * (Y ^ 2 - X ^ 2) := by
            have hYX2 : X ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left hXY.le 2
            have hY1 : 1 ≤ Y ^ 2 := by nlinarith
            zify [hYX2, hY1, show 1 ≤ b by omega] at heq ⊢
            linarith
          have hgap : X ^ 2 + 4 ≤ Y ^ 2 := by nlinarith
          have hmul : b * 4 ≤ b * (Y ^ 2 - X ^ 2) := Nat.mul_le_mul_left _ (by omega)
          omega
        let X' := (2 * b - 1) * X - 2 * (b - 1) * Y
        let Y' := (2 * b - 1) * Y - 2 * b * X
        have hX'lt : X' < X := by
          dsimp [X']
          zify [hX'pos.le, show 1 ≤ b by omega, show 1 ≤ 2 * b by omega]
          nlinarith
        have heq' : b * X' ^ 2 = (b - 1) * Y' ^ 2 + 1 := by
          dsimp [X', Y']
          zify [hX'pos.le, hY'pos.le, show 1 ≤ b by omega, show 1 ≤ 2 * b by omega] at heq ⊢
          linear_combination heq
        obtain ⟨j, hXj, hYj⟩ := ih X' hX'lt Y' heq'
        refine ⟨j + 1, ?_, ?_⟩
        · change X = (2 * b - 1) * XB b j + 2 * (b - 1) * YB b j
          rw [← hXj, ← hYj]
          dsimp [X', Y']
          zify [hX'pos.le, hY'pos.le, show 1 ≤ b by omega, show 1 ≤ 2 * b by omega]
          ring
        · change Y = 2 * b * XB b j + (2 * b - 1) * YB b j
          rw [← hXj, ← hYj]
          dsimp [X', Y']
          zify [hX'pos.le, hY'pos.le, show 1 ≤ b by omega, show 1 ≤ 2 * b by omega]
          ring

  have real_binom_split (r : ℕ) (u v : ℝ) :
      (∑ s ∈ range (r + 1), ((2 * r + 1).choose (2 * s + 1) : ℝ) * u ^ (2 * s + 1) * v ^ (2 * r - 2 * s)) =
        ((u + v) ^ (2 * r + 1) + (u - v) ^ (2 * r + 1)) / 2 := by
    have hsplit : ∀ m (f : ℕ → ℝ), ∑ k ∈ range (2 * m + 2), f k =
        (∑ s ∈ range (m + 1), f (2 * s)) + ∑ s ∈ range (m + 1), f (2 * s + 1) := by
      intro m f
      induction m with
      | zero => simp [Finset.sum_range_succ]
      | succ k ih =>
        rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, ih,
          Finset.sum_range_succ (f := fun s => f (2 * s)) (k + 1),
          Finset.sum_range_succ (f := fun s => f (2 * s + 1)) (k + 1),
          show 2 * (k + 1) = 2 * k + 2 by omega,
          show 2 * k + 2 + 1 = 2 * k + 3 by omega]
        ring
    have hadd := add_pow u v (2 * r + 1)
    have hsub : (u - v) ^ (2 * r + 1) =
        ∑ k ∈ range (2 * r + 2), u ^ k * (-v) ^ (2 * r + 1 - k) * ((2 * r + 1).choose k : ℝ) := by
      simpa [sub_eq_add_neg] using add_pow u (-v) (2 * r + 1)
    have h1 := hsplit r (fun k => u ^ k * v ^ (2 * r + 1 - k) * ((2 * r + 1).choose k : ℝ))
    have h2 := hsplit r (fun k => u ^ k * (-v) ^ (2 * r + 1 - k) * ((2 * r + 1).choose k : ℝ))
    have hev : ∀ s ∈ range (r + 1),
        u ^ (2 * s) * (-v) ^ (2 * r + 1 - 2 * s) * ((2 * r + 1).choose (2 * s) : ℝ) =
        -(u ^ (2 * s) * v ^ (2 * r + 1 - 2 * s) * ((2 * r + 1).choose (2 * s) : ℝ)) := by
      intro s hs
      have hsle : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      rw [neg_pow, show 2 * r + 1 - 2 * s = 2 * (r - s) + 1 by omega, Odd.neg_one_pow ⟨r - s, rfl⟩]
      ring
    have hodd : ∀ s ∈ range (r + 1),
        u ^ (2 * s + 1) * (-v) ^ (2 * r + 1 - (2 * s + 1)) * ((2 * r + 1).choose (2 * s + 1) : ℝ) =
        u ^ (2 * s + 1) * v ^ (2 * r + 1 - (2 * s + 1)) * ((2 * r + 1).choose (2 * s + 1) : ℝ) := by
      intro s hs
      have hsle : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      rw [neg_pow, show 2 * r + 1 - (2 * s + 1) = 2 * (r - s) by omega, Even.neg_one_pow ⟨r - s, by ring⟩]
      ring
    rw [Finset.sum_congr rfl hev, Finset.sum_neg_distrib, Finset.sum_congr rfl hodd] at h2
    have heq1 : ∑ s ∈ range (r + 1), ((2 * r + 1).choose (2 * s + 1) : ℝ) * u ^ (2 * s + 1) * v ^ (2 * r - 2 * s) =
        ∑ s ∈ range (r + 1), u ^ (2 * s + 1) * v ^ (2 * r + 1 - (2 * s + 1)) * ((2 * r + 1).choose (2 * s + 1) : ℝ) := by
      apply Finset.sum_congr rfl; intro s _; rw [show 2 * r + 1 - (2 * s + 1) = 2 * r - 2 * s by omega]; ring
    linarith only [hadd, hsub, h1, h2, heq1]
  have hp1 := hp.one_lt
  have hpell : p * (p ^ k) ^ 2 = (p - 1) * y ^ 2 + 1 := by
    have hid : (∑ i ∈ range (2 * k + 1), p ^ i) * (p - 1) + 1 = p ^ (2 * k + 1) := by
      simpa only [show p - 1 + 1 = p by omega] using geom_sum_mul_add (p - 1) (2 * k + 1)
    rw [he] at hid
    rw [← pow_mul, mul_comm k 2, ← pow_succ', ← hid, mul_comm (y ^ 2)]
  obtain ⟨j, hXj, _⟩ := pellB_classified hp1 (p ^ k) y hpell
  have hjpos : 0 < j := by
    by_contra! h0
    rw [show j = 0 by omega] at hXj
    change p ^ k = 1 at hXj
    exact (one_lt_pow₀ hp1 hk.ne').ne' hXj
  -- Express the first coordinate by the odd part of a binomial expansion.
  let u := Real.sqrt (p : ℝ)
  let v := Real.sqrt ((p - 1 : ℕ) : ℝ)
  have hu : u ^ 2 = (p : ℝ) := Real.sq_sqrt (by positivity)
  have hv : v ^ 2 = ((p - 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  have hclosed (z : ℝ) (hz : z ^ 2 = ((p - 1 : ℕ) : ℝ)) (r : ℕ) :
      (u + z) ^ (2 * r + 1) = (XB p r : ℝ) * u + (YB p r : ℝ) * z := by
    induction r with
    | zero =>
      change (u + z) ^ 1 = ((1 : ℕ) : ℝ) * u + ((1 : ℕ) : ℝ) * z
      simp
    | succ r ih =>
      have hsq : (u + z) ^ 2 = ((2 * p - 1 : ℕ) : ℝ) + 2 * u * z := by
        push_cast [show 1 ≤ p by omega, show 1 ≤ 2 * p by omega] at hz ⊢
        linarith only [hu, hz]
      rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega, pow_add, ih, hsq]
      change _ = (((2 * p - 1) * XB p r + 2 * (p - 1) * YB p r : ℕ) : ℝ) * u +
        ((2 * p * XB p r + (2 * p - 1) * YB p r : ℕ) : ℝ) * z
      push_cast
      linear_combination 2 * (XB p r : ℝ) * z * hu + 2 * (YB p r : ℝ) * u * hz
  have hXeq : XB p j = ∑ s ∈ range (j + 1),
      (2 * j + 1).choose (2 * s + 1) * p ^ s * (p - 1) ^ (j - s) := by
    have hupos : 0 < u := Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)
    apply Nat.cast_injective (R := ℝ)
    apply mul_right_cancel₀ hupos.ne'
    rw [Nat.cast_sum, Finset.sum_mul]
    refine Eq.trans ?_ (Eq.symm (Finset.sum_congr rfl ?_ : _ =
      ∑ s ∈ range (j + 1), ((2 * j + 1).choose (2 * s + 1) : ℝ) * u ^ (2 * s + 1) * v ^ (2 * j - 2 * s)))
    · rw [real_binom_split, sub_eq_add_neg, hclosed v hv, hclosed (-v) (by rw [neg_sq, hv])]
      ring
    · intro s hs
      have hsle : s ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      push_cast
      rw [pow_succ u, pow_mul u, hu, show 2 * j - 2 * s = 2 * (j - s) by omega, pow_mul v, hv]
      ring
  have hbound (s : ℕ) (hs : 0 < s) : 2 * s + 1 < p ^ s := by
    have h : 4 * s + 1 ≤ 5 ^ s := by
      clear hs
      induction s with
      | zero => decide
      | succ s ih => rw [pow_succ]; omega
    have hle := Nat.pow_le_pow_left hp5 s
    omega
  have hge (r : ℕ) : p ^ r ≤ XB p r := by
    induction r with
    | zero => exact le_refl 1
    | succ r ih =>
      change p ^ (r + 1) ≤ (2 * p - 1) * XB p r + 2 * (p - 1) * YB p r
      rw [pow_succ']
      exact le_trans (Nat.mul_le_mul (by omega) ih) (Nat.le_add_right _ _)
  -- All terms after the first have strictly larger p-adic valuation.
  have : Fact p.Prime := ⟨hp⟩
  let a := padicValNat p (2 * j + 1)
  have hak : a < k := by
    by_contra! hle
    have hd : p ^ k ∣ 2 * j + 1 := (padicValNat_dvd_iff_le (by omega)).mpr hle
    have := Nat.le_of_dvd (by omega) hd
    have := hge j
    have := hbound j hjpos
    omega
  have hdiv : p ^ (a + 1) ∣ XB p j := hXj ▸ Nat.pow_dvd_pow p hak
  rw [hXeq, Finset.sum_range_succ'] at hdiv
  have htail : p ^ (a + 1) ∣ ∑ t ∈ range j,
      (2 * j + 1).choose (2 * (t + 1) + 1) * p ^ (t + 1) * (p - 1) ^ (j - (t + 1)) := by
    apply Finset.dvd_sum
    intro t ht
    let s := t + 1
    have hs : 0 < s := Nat.succ_pos _
    have hsj : s ≤ j := Finset.mem_range.mp ht
    have hlt : padicValNat p (2 * s + 1) < s := by
      by_contra! hle
      have hd : p ^ s ∣ 2 * s + 1 := (padicValNat_dvd_iff_le (by omega)).mpr hle
      exact (hbound s hs).not_ge (Nat.le_of_dvd (by omega) hd)
    have hmul : (2 * s + 1) * (2 * j + 1).choose (2 * s + 1) =
        (2 * j + 1) * (2 * j).choose (2 * s) := by
      linarith only [Nat.add_one_mul_choose_eq (2 * j) (2 * s)]
    have hd : p ^ a ∣ (2 * s + 1) * (2 * j + 1).choose (2 * s + 1) := by
      rw [hmul]
      exact dvd_mul_of_dvd_left pow_padicValNat_dvd _
    have hpos : 0 < (2 * j + 1).choose (2 * s + 1) := Nat.choose_pos (by omega)
    have hle := (padicValNat_dvd_iff_le (by positivity)).mp hd
    rw [padicValNat.mul (by omega) hpos.ne'] at hle
    apply dvd_mul_of_dvd_left
    refine dvd_trans (Nat.pow_dvd_pow p (show a + 1 ≤
      padicValNat p ((2 * j + 1).choose (2 * s + 1)) + s by omega)) ?_
    rw [pow_add]
    exact mul_dvd_mul pow_padicValNat_dvd (dvd_refl _)
  have hhead := (Nat.dvd_add_right htail).mp hdiv
  simp only [mul_zero, zero_add, Nat.choose_one_right, pow_zero, mul_one, Nat.sub_zero] at hhead
  have hcop : Nat.Coprime (p ^ (a + 1)) ((p - 1) ^ j) :=
    ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).pow_right j).pow_left _
  have hbad := (padicValNat_dvd_iff_le (by omega : 2 * j + 1 ≠ 0)).mp
    (hcop.dvd_of_dvd_mul_right hhead)
  omega

private lemma odd_local {r d q b : ℕ} (ho : Odd r)
    (hod : Odd d) (hq8 : q % 8 = 7) (hq3 : q % 3 = 1) (hb : Odd b)
    (h : (∑ i ∈ range d, r ^ i) = q ^ b) :
    r % 4 = 1 ∧ d % 4 = 3 ∧ (r % 8 = 5 ↔ d % 8 = 3) ∧ (r % 3 = 1 → d % 3 = 1) ∧
      r * (r + 1) ∣ q ^ b - 1 := by
  have ones {x m n : ℕ} (hx : x ≡ 1 [MOD m]) : (∑ i ∈ range n, x ^ i) ≡ n [MOD m] := by
    calc
      _ ≡ ∑ i ∈ range n, 1 ^ i [MOD m] := Nat.ModEq.sum fun i _ => hx.pow i
      _ = n := by simp
  have h3 (hr3 : r % 3 = 1) : d % 3 = 1 := by
    have hs := ones (n := d) (show r ≡ 1 [MOD 3] from hr3)
    rw [h] at hs
    have hq := (show q ≡ 1 [MOD 3] from hq3).pow b
    rw [one_pow] at hq
    exact hs.symm.trans hq
  obtain ⟨k, rfl⟩ := hod
  have pair (n : ℕ) : (∑ i ∈ range (2 * n + 1), r ^ i) =
      1 + r * (r + 1) * ∑ i ∈ range n, (r ^ 2) ^ i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by omega, sum_range_succ,
        sum_range_succ, ih, sum_range_succ, ← pow_mul, pow_succ r (2 * n + 1), pow_succ r (2 * n)]
      ring
  rw [pair] at h
  have hdvd : r * (r + 1) ∣ q ^ b - 1 := by
    rw [← h, Nat.add_sub_cancel_left]
    exact dvd_mul_right _ _
  have hqpow : q ^ b ≡ 7 [MOD 8] := by
    obtain ⟨j, rfl⟩ := hb
    have hq2 : q ^ 2 ≡ 1 [MOD 8] := by
      change q ^ 2 % 8 = 1
      rw [Nat.pow_mod, hq8]
    rw [pow_add, pow_mul, pow_one]
    simpa only [one_pow, one_mul] using (hq2.pow j).mul (show q ≡ 7 [MOD 8] from hq8)
  have hor := Nat.odd_iff.mp ho
  have cases8 : r % 8 = 1 ∨ r % 8 = 3 ∨ r % 8 = 5 ∨ r % 8 = 7 := by omega
  have hr2 : r ^ 2 ≡ 1 [MOD 8] := by
    change r ^ 2 % 8 = 1
    rw [Nat.pow_mod]
    rcases cases8 with e | e | e | e <;> rw [e]
  have hp : r * (r + 1) ≡ 1 + r % 8 [MOD 8] := by
    rw [show r * (r + 1) = r ^ 2 + r by ring]
    exact hr2.add (show r ≡ r % 8 [MOD 8] from (Nat.mod_mod r 8).symm)
  have hs := (Nat.ModEq.refl 1).add (hp.mul (ones (n := k) hr2))
  rw [h] at hs
  have h8 : (1 + (1 + r % 8) * k) % 8 = 7 := hs.symm.trans hqpow
  suffices r % 4 = 1 ∧ (2 * k + 1) % 4 = 3 ∧ (r % 8 = 5 ↔ (2 * k + 1) % 8 = 3) from
    ⟨this.1, this.2.1, this.2.2, h3, hdvd⟩
  rcases cases8 with e | e | e | e <;> rw [e] at h8 <;> omega

private lemma cubic_one {r q p : ℕ} (hr : r.Prime) (ho : Odd r) (hp : p.Prime)
    (hop : Odd p) (hq : q + 1 = 2 ^ p) (h : (∑ i ∈ range 3, r ^ i) = q) :
    r = 5 ∧ q = 31 := by
  obtain ⟨u, rfl⟩ := hop
  have hu : 1 ≤ u := by have := hp.two_le; omega
  have hx : 2 ≤ 2 ^ u := Nat.pow_le_pow_right (show 0 < 2 by decide) hu
  simp [sum_range_succ] at h
  rw [pow_succ, mul_comm 2 u, pow_mul] at hq
  have he : r * (r + 1) = 2 * ((2 ^ u - 1) * (2 ^ u + 1)) := by
    have hs : 2 ^ u - 1 + 1 = 2 ^ u := by omega
    nlinarith [congrArg (fun t : ℕ => t * (2 ^ u + 1)) hs]
  have hd : r ∣ 2 * ((2 ^ u - 1) * (2 ^ u + 1)) := he ▸ dvd_mul_right r (r + 1)
  have hle : r ≤ 2 ^ u + 1 := by
    rcases hr.dvd_mul.mp hd with htwo | hfac
    · have := Nat.le_of_dvd (by decide) htwo
      omega
    rcases hr.dvd_mul.mp hfac with hm | hp'
    · have := Nat.le_of_dvd (by omega) hm
      omega
    · exact Nat.le_of_dvd (by omega) hp'
  have hu' : u ≤ 2 := by
    by_contra! hgt
    have h8 : 8 ≤ 2 ^ u := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 3 ≤ u by omega)
    nlinarith [Nat.mul_le_mul hle (Nat.succ_le_succ hle), Nat.mul_le_mul_right (2 ^ u) h8]
  have hr3 : 3 ≤ r := by
    obtain ⟨k, hk⟩ := ho
    have := hr.two_le
    omega
  interval_cases u
  · norm_num at hq
    exfalso
    nlinarith
  · norm_num at hq hle
    constructor
    · by_contra hne
      have hr4 : r ≤ 4 := by omega
      nlinarith
    · omega

private lemma base_interval {r d x : ℕ} (hr : 0 < r) (hd : 3 ≤ d)
    (he : (∑ i ∈ range d, r ^ i) = x) : r^(d-1) ≤ x ∧ x < (r+1)^(d-1) := by
  have hu (n : ℕ) : (∑ i ∈ range (n+1), r^i) ≤ (r+1)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [geom_sum_succ, pow_succ (r+1)]
      nlinarith [Nat.one_le_pow n (r+1) (by omega)]
  obtain ⟨n,rfl⟩ : ∃ n, d = n+1+1+1 := ⟨d-3, by omega⟩
  rw [← he]
  constructor
  · rw [sum_range_succ]
    simp
  · simp only [Nat.add_sub_cancel]
    rw [geom_sum_succ,pow_succ (r+1)]
    have ht : 1 < (r+1)^(n+1) := one_lt_pow₀ (by omega) (by omega)
    nlinarith [hu (n+1)]

-- Each odd base has an order t for q in the reverse direction. Its
-- complementary factor b/t is odd and strictly less than d-1.
private lemma reverse_order {r q d b : ℕ} (hr : r.Prime) (hq : q.Prime) (hd : 3 ≤ d)
    (hb : Odd b) (h : (∑ i ∈ range d, r^i) = q^b) :
    let t := orderOf (q : ZMod r)
    t ∣ r-1 ∧ ∃ c, Odd c ∧ b=t*c ∧ c<d-1 := by
  let : Fact r.Prime := ⟨hr⟩
  have h1 : (q : ZMod r)^b = 1 := by
    have he := congrArg (fun x : ℕ => (x : ZMod r)) h.symm
    rw [show d=d-1+1 by omega,geom_sum_succ] at he
    simpa using he
  have hq0 : (q : ZMod r) ≠ 0 := by
    intro h0
    rw [h0,zero_pow hb.pos.ne'] at h1
    exact zero_ne_one h1
  let t := orderOf (q : ZMod r)
  have hdiv : t ∣ r-1 := orderOf_dvd_iff_pow_eq_one.mpr
    (by simpa using FiniteField.pow_card_sub_one_eq_one (q : ZMod r) hq0)
  have ht : t ∣ b := orderOf_dvd_iff_pow_eq_one.mpr h1
  have ht0 := Nat.pos_of_dvd_of_pos ht hb.pos
  obtain ⟨c,hc⟩ := ht
  refine ⟨hdiv,c,?_,hc,?_⟩
  · rw [hc] at hb;exact (Nat.odd_mul.mp hb).2
  have hm : (q^t : ℕ) ≡ 1 [MOD r] := by
    rw [← ZMod.natCast_eq_natCast_iff];push_cast;exact pow_orderOf_eq_one _
  have hr2 : 1 < q^t := one_lt_pow₀ hq.one_lt ht0.ne'
  have hr1 : r < q^t := by
    by_contra! hle
    change q^t % r = 1 % r at hm
    rw [Nat.mod_eq_of_lt hr.one_lt] at hm
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq,Nat.mod_self] at hm; omega
    · rw [Nat.mod_eq_of_lt hlt] at hm;omega
  by_contra! hle
  have hs := (base_interval hr.pos hd h).2
  rw [hc, pow_mul] at hs
  exact (not_le.mpr hs) ((Nat.pow_le_pow_left hr1 (d-1)).trans
    (Nat.pow_le_pow_right (by omega) hle))

private lemma allocation {k q e : ℕ} (hk : 0 < k) (hq : q.Prime) (hq8 : q%8=7)
    (hq3 : q%3=1) (hs : sigma 1 k = q ^ e)
    (hf : ∀ r ∈ k.primeFactors, let d := k.factorization r + 1
          d.Prime ∧ d = orderOf (r : ZMod q) ∧ d ∣ q - 1 ∧ (r ≠ 2 → Odd d)) :
    ∃ b : ℕ → ℕ, (∑ r ∈ k.primeFactors, b r) = e ∧
    ∀ r ∈ k.primeFactors, (∑ i ∈ range (k.factorization r+1), r^i) = q^(b r) ∧
      (r = 2 → b r = 1) ∧ (r ≠ 2 → 5 ≤ r ∧ Odd (b r)) := by
  let R (r : ℕ) := ∑ i ∈ range (k.factorization r+1), r^i
  have hprod : (∏ r ∈ k.primeFactors, R r) = q^e := by
    rw [← hs, sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hk.ne']
    simp [R]
  have hex : ∀ r ∈ k.primeFactors, ∃ j : ℕ, R r = q^j := by
    intro r hr
    obtain ⟨j,-,hj⟩ := (Nat.dvd_prime_pow hq).mp (hprod ▸ dvd_prod_of_mem R hr : R r ∣ q^e)
    exact ⟨j,hj⟩
  choose! b hb using hex
  refine ⟨b, Nat.pow_right_injective hq.one_lt ?_, ?_⟩
  · change q^(∑ r ∈ k.primeFactors, b r) = q^e
    rw [← prod_pow_eq_pow_sum, ← hprod]
    exact prod_congr rfl (fun r hr => (hb r hr).symm)
  intro r hr
  obtain ⟨hd,he,-,hod⟩ := hf r hr
  refine ⟨hb r hr, ?_, ?_⟩
  · rintro rfl
    apply mersenne_power_exponent_one hq.one_lt (by exact Nat.odd_iff.mpr (by omega)) hd.two_le
    rw [← hb _ hr]
    simpa [R] using geom_sum_mul_add (1 : ℕ) (k.factorization 2+1)
  intro hne
  have hpr := Nat.prime_of_mem_primeFactors hr
  have ho := hpr.eq_two_or_odd'.resolve_left hne
  have hn3 : r ≠ 3 := by rintro rfl; exact no_three hq hq8 hq3 (hod hne) he
  have hr5 : 5 ≤ r := by have := hpr.two_le;obtain ⟨a,ha⟩ := ho;omega
  refine ⟨hr5, ?_⟩
  rcases Nat.even_or_odd (b r) with hbe | hbo
  · obtain ⟨u,hu⟩ := hbe
    obtain ⟨i,hi⟩ := hod hne
    have hi0 : 0 < i := by have := hd.two_le;omega
    have hx := hb r hr
    unfold R at hx
    rw [hi, hu, ← two_mul, mul_comm 2 u, pow_mul] at hx
    exact (odd_length_impossible hpr hr5 hi0 hx).elim
  exact hbo

private lemma length_lt {r d p q b : ℕ} (hr : 5 ≤ r) (hd : 3 ≤ d) (hm : q+1=2^p)
    (hb : Odd b) (he : (∑ i ∈ range d, r^i) = q^b) : 2*(d-1) < p*b := by
  have h1 := (base_interval (by omega) hd he).1
  have h2 : 2^(2*(d-1)) < 2^(p*b) := by
    rw [pow_mul, pow_mul, ← hm]
    exact lt_of_le_of_lt ((Nat.pow_le_pow_left (show 2^2 ≤ r by omega) _).trans h1)
      (Nat.pow_lt_pow_left (by omega) hb.pos.ne')
  exact Nat.lt_of_not_ge (fun h => h2.not_ge (Nat.pow_le_pow_right (by decide) h))

-- Of the small exponents, none supports three distinct lengths. Length
-- three is only an option at q=31 by the cubic calculation above.
set_option maxHeartbeats 1700000 in
private lemma triple_size {p : ℕ} (hp : p.Prime) (S : Finset ℕ) (hc : 3 ≤ S.card)
    (hs : ∀ d ∈ S, d.Prime ∧ d%4=3 ∧ 2*(d-1)<p ∧ d ∣ 2^p-2 ∧ (d=3 → 2^p=32)) :
    61 ≤ p := by
  let keep (n d : ℕ) := decide (d%4=3 ∧ 2*(d-1)<n ∧ (2^n-2)%d=0 ∧ (d=3 → 2^n=32) ∧ d.Prime)
  have small : ∀ i : Fin 61, i.val.Prime → ((List.range 32).filter (keep i.val)).length ≤ 2 := by
    unfold keep
    decide +kernel
  by_contra! h
  let l := (List.range 32).filter (keep p)
  have hsub : S ⊆ l.toFinset := by
    intro d hd
    obtain ⟨h1,h2,h3,h4,h5⟩ := hs d hd
    rw [List.mem_toFinset,List.mem_filter,List.mem_range]
    exact ⟨by omega,decide_eq_true ⟨h2,h3,Nat.mod_eq_zero_of_dvd h4,h5,h1⟩⟩
  exact (show ¬ (3:ℕ) ≤ 2 by decide) (hc.trans ((card_le_card hsub).trans
    (l.toFinset_card_le.trans (small ⟨p,h⟩ hp))))

/-- Cubic prime-power collision. The exponent is exactly the reverse order. -/
def H1 : Prop := ∀ p q b : ℕ, p.Prime → Odd p → q.Prime → q+1=2^p →
  Odd b → 5 ≤ b → ¬ 3 ∣ b →
  let r := Nat.nthRoot 2 (q^b)
  r.Prime → r%8=5 → r%3=2 → b ∣ r-1 → orderOf (q : ZMod r) = b →
    r^2+r+1 ≠ q^b

/-- A longer perfect power. At each p and b there are only finitely many
lengths to test and exactly one possible base per length. -/
def H2 : Prop := ∀ p q b d : ℕ, p.Prime → Odd p → q.Prime → q+1=2^p →
  Odd b → 3 ≤ b → d.Prime → 7 ≤ d → d%4=3 → d ∣ q-1 → 2*(d-1)<p*b →
  let r := Nat.nthRoot (d-1) (q^b)
  let t := orderOf (q : ZMod r)
  r.Prime → r%4=1 → (r%8=5 ↔ d%8=3) → (r%3=1 → d%3=1) →
  r*(r+1) ∣ q^b-1 → d = orderOf (r : ZMod q) → t ∣ r-1 →
  (∃ c, Odd c ∧ b=t*c ∧ c<d-1) → (∑ i ∈ range d, r^i) ≠ q^b

/-- A single-parameter finite count of ordinary repunit collisions.
The dyadic representation is not included in this count. -/
def H3 : Prop := ∀ p q : ℕ, p.Prime → Odd p → 61 ≤ p → q.Prime → q+1=2^p →
  ((range p).filter fun d => d.Prime ∧ 7 ≤ d ∧ d%4=3 ∧ d ∣ q-1 ∧ 2*(d-1)<p ∧
    let r := Nat.nthRoot (d-1) q
    r.Prime ∧ r%4=1 ∧ (r%8=5 ↔ d%8=3) ∧ r*(r+1) ∣ q-1 ∧
    (∑ i ∈ range d, r^i) = q).card ≤ 2

set_option maxHeartbeats 1100000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a247838_R1_H2_R2.H2 := by
  intro hc hl hs k q e hk hev hq _ he hx _ _ hf _ hm _
  obtain ⟨p,hp,ho,hpq⟩ := hm
  obtain ⟨h8,h3⟩ := mersenne_residues hp ho hpq
  obtain ⟨b,hsum,hb⟩ := allocation hk hq h8 h3 hx hf
  let D (r : ℕ) := k.factorization r+1
  have unit : ∀ r ∈ k.primeFactors, b r = 1 := by
    intro r hr
    obtain ⟨heq,h2,hrb⟩ := hb r hr
    by_cases hne : r=2
    · exact h2 hne
    obtain ⟨hr5,hbo⟩ := hrb hne
    have hpr := Nat.prime_of_mem_primeFactors hr
    obtain ⟨hd,hor,hdv,hod⟩ := hf r hr
    have hodd := hod hne
    have hd3 : 3 ≤ D r := by have := hd.two_le;obtain ⟨j,hj⟩ := hodd;unfold D;omega
    have hlen := length_lt hr5 hd3 hpq hbo heq
    have hi := base_interval hpr.pos hd3 heq
    have hroot := Nat.nthRoot_eq_of_le_of_lt hi.1 hi.2
    obtain ⟨hr4,hd4,h8d,hr3,hdiv⟩ := odd_local (hpr.eq_two_or_odd'.resolve_left hne)
      hodd h8 h3 hbo heq
    obtain ⟨ht,hc'⟩ := reverse_order hpr hq hd3 hbo heq
    by_contra hn
    have hb3 : 3 ≤ b r := by obtain ⟨u,hu⟩ := hbo;omega
    change D r % 4 = 3 at hd4
    by_cases hd' : D r = 3
    · obtain ⟨c,hco,hbc,hcb⟩ := hc'
      have hc1 : c = 1 := by obtain ⟨u,hu⟩ := hco;omega
      rw [hc1,mul_one] at hbc
      have hdbr : b r ∣ r-1 := hbc.symm ▸ ht
      have hrn3 : r%3 ≠ 0 := by
        intro hh
        have := hpr.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hh)
        omega
      change (r%3=1 → D r%3=1) at hr3
      have hr32 : r%3=2 := by omega
      have hbn : ¬3 ∣ b r := fun h => by have := h.trans hdbr;omega
      have hb5 : 5 ≤ b r := by have := Nat.odd_iff.mp hbo; omega
      have hz := hc p q (b r) hp ho hq hpq hbo hb5 hbn
      change Nat.nthRoot (D r-1) (q^b r) = r at hroot
      rw [hd'] at hroot
      change Nat.nthRoot 2 (q^b r) = r at hroot
      dsimp only at hz
      rw [hroot] at hz
      change (r%8=5 ↔ D r%8=3) at h8d
      apply hz hpr (h8d.mpr (by omega)) hr32 hdbr hbc.symm
      change (∑ i ∈ range (D r), r^i) = _ at heq
      rw [hd'] at heq
      simp [sum_range_succ] at heq
      omega
    · have hz := hl p q (b r) (D r) hp ho hq hpq hbo hb3 hd (by omega) hd4 hdv hlen
      dsimp only at hz
      rw [hroot] at hz
      exact hz hpr hr4 h8d hr3 hdiv hor ht hc' heq
  have hcard : k.primeFactors.card = e := by
    rw [← hsum, sum_congr rfl unit]
    simp
  let T := k.primeFactors.erase 2
  have htwo : 2 ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hev.two_dvd,hk.ne'⟩
  have hT : 3 ≤ T.card := by unfold T; rw [card_erase_of_mem htwo,hcard];omega
  have info : ∀ r ∈ T, let d := D r
      (∑ i ∈ range d, r^i) = q ∧ Nat.nthRoot (d-1) q = r ∧ d.Prime ∧ d%4=3 ∧
      2*(d-1)<p ∧ d ∣ q-1 ∧ (d=3 → 2^p=32) ∧ r.Prime ∧ r%4=1 ∧
      (r%8=5 ↔ d%8=3) ∧ r*(r+1) ∣ q-1 := by
    intro r hm
    obtain ⟨hne,hr⟩ := mem_erase.mp hm
    obtain ⟨heq,_,ht⟩ := hb r hr
    obtain ⟨hd,_,hdv,hod⟩ := hf r hr
    have hpr := Nat.prime_of_mem_primeFactors hr
    have hro := hpr.eq_two_or_odd'.resolve_left hne
    have hdo := hod hne
    have hd3 : 3 ≤ D r := by have := hd.two_le;obtain ⟨u,hu⟩ := hdo;unfold D;omega
    obtain ⟨hr4,hd4,hr8,_,hdiv⟩ := odd_local hro hdo h8 h3 (ht hne).2 heq
    have hlen := length_lt (ht hne).1 hd3 hpq (ht hne).2 heq
    rw [unit r hr, mul_one] at hlen
    rw [unit r hr,pow_one] at heq hdiv
    have hi := base_interval hpr.pos hd3 heq
    refine ⟨heq,Nat.nthRoot_eq_of_le_of_lt hi.1 hi.2,hd,hd4,hlen,hdv,?_,hpr,hr4,hr8,hdiv⟩
    intro hh
    change (∑ i ∈ range (D r), r^i) = q at heq
    rw [hh] at heq
    have := (cubic_one hpr hro hp ho hpq heq).2
    omega
  let S := T.image D
  have hSc : 3 ≤ S.card := by
    refine hT.trans (le_of_eq (card_image_of_injOn ?_).symm)
    intro r hr s hs heq
    have ht : Nat.nthRoot (D r-1) q = r := (info r hr).2.1
    rw [heq] at ht
    exact ht.symm.trans (info s hs).2.1
  have hp61 : 61 ≤ p := by
    apply triple_size hp S hSc
    intro d hd
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hd
    obtain ⟨_,_,hd,h4,hlt,hv,hq3,_⟩ := info r hr
    exact ⟨hd,h4,hlt,by rw [← hpq];exact hv,hq3⟩
  have hbig : 32 < 2^p := Nat.pow_lt_pow_right (show 1 < 2 by decide) (show 5 < p by omega)
  have ht := hs p q hp ho hp61 hq hpq
  apply (show ¬(3:ℕ) ≤ 2 by decide)
  refine hSc.trans ((card_le_card ?_).trans ht)
  intro d hd
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hd
  obtain ⟨heq,hrd,hd,h4,hlt,hv,hq3,hpr,hr4,hr8,hrd1⟩ := info r hr
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (by omega),hd,by omega,h4,hv,hlt,?_⟩
  dsimp only
  rw [hrd]
  exact ⟨hpr,hr4,hr8,hrd1,heq⟩

end OMA.R_oeis_a247838_R1_H2_R2_H2_R1

