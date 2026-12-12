import OMAReductions.R_oeis_a067992_R2_H2_R1_H1_R1

/-!
# Counting reduced residues on short intervals

A centered error term for a real cutoff costs at most half a unit for each
squarefree divisor. When the main terms dominate, this gives the comparison
directly. The remaining small totient ratios are classified by prime powers
and coprime products. A verified scan updates the three counts in parallel.
-/
namespace Counts12

def cnt (a n : ℕ) := ((Finset.range n).filter (Nat.Coprime a)).card

def err (a : ℕ) : ℕ := 2 ^ a.primeFactors.card

end Counts12

namespace Counts12

/- On odd prime powers the ratio of the totient to the error factor is
at least one. Its value on coprime products is the product of the values,
so both factors of an exceptional product must be exceptional. -/

private def exceptions : List ℕ := [3, 5, 7, 9, 11, 15, 21, 33]

private lemma exceptions_mul :
    ∀ a ∈ exceptions, ∀ b ∈ exceptions, Nat.Coprime a b →
      a.totient * b.totient < 6 * (err a * err b) → a * b ∈ exceptions := by
  decide +kernel

private lemma exceptions_prime_pow {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (h : p ^ k * (p - 1) < 6 * 2) : p ^ (k + 1) ∈ exceptions := by
  have hp13 : p < 13 := by
    have := Nat.le_mul_of_pos_left (p - 1) (pow_pos hp.pos k)
    omega
  have hk2 : k < 2 := by
    by_contra hneg
    have hx : 3 ^ 2 ≤ p ^ k :=
      (Nat.pow_le_pow_left hp3 2).trans (Nat.pow_le_pow_right hp.pos (by omega))
    have := Nat.mul_le_mul hx (show 2 ≤ p - 1 by omega)
    omega
  have tab : ∀ q : Fin 13, ∀ e : Fin 2, q.val.Prime → 3 ≤ q.val →
      q.val ^ e.val * (q.val - 1) < 6 * 2 → q.val ^ (e.val + 1) ∈ exceptions := by
    decide +kernel
  exact tab ⟨p, hp13⟩ ⟨k, hk2⟩ hp hp3 h

private lemma totient_estimate : ∀ u : ℕ, 1 < u → Nat.Coprime 2 u →
    err u ≤ u.totient ∧ (u.totient < 6 * err u → u ∈ exceptions) := by
  refine Nat.recOnPosPrimePosCoprime ?_ ?_ ?_ ?_
  · intro p n hp hn _ odd
    have hp3 : 3 ≤ p := by
      have hne : p ≠ 2 := by
        intro he
        subst p
        exact (Nat.prime_two.coprime_iff_not_dvd.mp odd) (dvd_pow (dvd_refl 2) hn.ne')
      have := hp.two_le
      omega
    have he : err (p ^ n) = 2 := by
      rw [err, Nat.primeFactors_prime_pow hn.ne' hp, Finset.card_singleton, pow_one]
    rw [he]
    cases n with
    | zero => omega
    | succ k =>
      rw [Nat.totient_prime_pow_succ hp]
      exact ⟨(show 2 ≤ p - 1 by omega).trans
        (Nat.le_mul_of_pos_left _ (pow_pos hp.pos k)), exceptions_prime_pow hp hp3⟩
  · intro h
    omega
  · intro h
    omega
  · intro a b ha hb hcop iha ihb _ odd
    obtain ⟨hoa, hob⟩ := Nat.coprime_mul_iff_right.mp odd
    obtain ⟨la, resa⟩ := iha ha hoa
    obtain ⟨lb, resb⟩ := ihb hb hob
    have he : err (a * b) = err a * err b := by
      unfold err
      rw [hcop.primeFactors_mul, Finset.card_union_of_disjoint hcop.disjoint_primeFactors, pow_add]
    rw [he, Nat.totient_mul hcop]
    refine ⟨Nat.mul_le_mul la lb, ?_⟩
    intro bad
    have ea : a ∈ exceptions := by
      apply resa
      by_contra h
      have hh := Nat.mul_le_mul (Nat.le_of_not_gt h) lb
      rw [Nat.mul_assoc] at hh
      exact bad.not_ge hh
    have eb : b ∈ exceptions := by
      apply resb
      by_contra h
      have hh := Nat.mul_le_mul la (Nat.le_of_not_gt h)
      rw [Nat.mul_left_comm (err a) 6] at hh
      exact bad.not_ge hh
    exact exceptions_mul a ea b eb hcop bad

lemma ratio {u : ℕ} (hu : 2 ≤ u) (odd : Nat.Coprime 2 u) (bad : u.totient < 6 * err u) :
    u ∈ ([3, 5, 7, 9, 11, 15, 21, 33] : List ℕ) :=
  (totient_estimate u hu odd).2 bad

end Counts12

namespace Counts12

open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a067992.R2.H2.R1.H1.R1.lean (via LTS Wiki)
-- The period and monotonicity arguments below are adapted from this reduction.
private lemma Lmono (a : ℕ) {v w : ℕ} (h : v ≤ w) : cnt a v ≤ cnt a w := by
  apply card_le_card
  intro i hi
  obtain ⟨hi, hc⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hi).trans_le h), hc⟩

private lemma Lperiod (a n : ℕ) : cnt a (n + a) = cnt a n + a.totient := by
  unfold cnt
  rw [range_eq_Ico, range_eq_Ico,
    ← Ico_union_Ico_eq_Ico (Nat.zero_le n) (Nat.le_add_right n a), filter_union,
    card_union_of_disjoint (disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)),
    Nat.filter_coprime_Ico_eq_totient]

private lemma Lcomplete (a k : ℕ) : cnt a (k * a) = k * a.totient := by
  induction k with
  | zero => simp [cnt]
  | succ k ih => rw [Nat.succ_mul, Lperiod, ih, Nat.succ_mul]

lemma phi4 {d u : ℕ} (hd : d ∈ ({8, 10, 12} : Finset ℕ)) (_hu : 2 ≤ u) :
    4 * u.totient ≤ (d * u).totient := by
  have ht : d.totient = 4 := by
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl | rfl <;> decide
  simpa only [ht] using Nat.totient_super_multiplicative d u

private lemma Lphi8 {d u : ℕ} (hd : d ∈ ({8, 10, 12} : Finset ℕ)) (h : 2 ∣ u) :
    8 * u.totient ≤ (d * u).totient := by
  have h2 := Nat.totient_mul_of_prime_of_dvd Nat.prime_two h
  have h4 : (4 * u).totient = 4 * u.totient := by
    rw [show 4 * u = 2 * (2 * u) by omega,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_right 2 u), h2]
    omega
  simp only [mem_insert, mem_singleton] at hd
  rcases hd with rfl | rfl | rfl
  · rw [show 8 * u = 2 * (4 * u) by omega,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two (show 2 ∣ 4 * u by omega), h4]
    omega
  · have ht := Nat.totient_super_multiplicative 5 (2 * u)
    rw [show (5 : ℕ).totient = 4 by decide, h2, show 5 * (2 * u) = 10 * u by omega] at ht
    omega
  · have ht := Nat.totient_super_multiplicative 3 (4 * u)
    rw [show (3 : ℕ).totient = 2 by decide, h4, show 3 * (4 * u) = 12 * u by omega] at ht
    omega

lemma large {d u v : ℕ} (hd : d ∈ ({8, 10, 12} : Finset ℕ)) (hu : 2 ≤ u)
    (hv : u < v) (h : 2 ∣ u) :
    2 * cnt u v + 2 * cnt (d * u) v ≤ cnt (d * u) (d * v) := by
  let k := v / u
  have hu' : 0 < u := by omega
  have hk : 1 ≤ k := (Nat.le_div_iff_mul_le hu').mpr (by simpa using hv.le)
  have hlo : k * u ≤ v := Nat.div_mul_le_self v u
  have hhi : v ≤ (k + 1) * u :=
    ((Nat.div_lt_iff_lt_mul hu').mp (Nat.lt_succ_self k)).le
  have hcop : cnt (d * u) v ≤ cnt u v := by
    apply card_le_card
    intro j hj
    obtain ⟨hj, hc⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hj, hc.coprime_dvd_left (dvd_mul_left u d)⟩
  have hupper := Lmono u hhi
  have hlower := Lmono (d * u) (show k * (d * u) ≤ d * v by
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left d hlo)
  rw [Lcomplete] at hupper hlower
  have hfactor := Nat.mul_le_mul_left k (Lphi8 hd h)
  rw [mul_left_comm k 8] at hfactor
  have hblocks := Nat.mul_le_mul_right u.totient (show k + 1 ≤ 2 * k by omega)
  rw [mul_assoc] at hblocks
  omega

end Counts12

namespace Counts12

/- At a real cutoff x, the excluded multiples of a new prime p are
exactly the previous survivors below x/p, multiplied by p. Centering
the initial rounding error at 1/2 saves a factor of two. This correction
cancels on subtracting the first pair of counts. -/

private lemma split_new_prime {p b : ℕ} (hp : p.Prime) (hpb : ¬ p ∣ b) (x : ℝ) :
    cnt b ⌈x / p⌉₊ + cnt (p*b) ⌈x⌉₊ = cnt b ⌈x⌉₊ := by
  let s := (Finset.range ⌈x⌉₊).filter (Nat.Coprime b)
  have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hcop := (hp.coprime_iff_not_dvd.mpr hpb).symm
  have hm (i : ℕ) :
      p*i ∈ s ↔ i ∈ (Finset.range ⌈x / p⌉₊).filter (Nat.Coprime b) := by
    simp only [s, Finset.mem_filter, Finset.mem_range, Nat.lt_ceil, Nat.cast_mul,
      Nat.coprime_mul_iff_right, lt_div_iff₀ hp0, mul_comm (p : ℝ)]
    exact ⟨fun ⟨hi, _, hc⟩ => ⟨hi, hc⟩, fun ⟨hi, hc⟩ => ⟨hi, hcop, hc⟩⟩
  have removed : cnt b ⌈x / p⌉₊ = (s.filter (fun t => p ∣ t)).card := by
    unfold cnt
    refine Finset.card_bij (fun i _ => p*i) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨(hm i).mpr hi, i, rfl⟩
    · intro i _ j _ he
      exact Nat.eq_of_mul_eq_mul_left hp.pos he
    · intro t ht
      obtain ⟨hs, i, rfl⟩ := Finset.mem_filter.mp ht
      exact ⟨i, (hm i).mp hs, rfl⟩
  have kept : cnt (p*b) ⌈x⌉₊ = (s.filter (fun t => ¬ p ∣ t)).card := by
    unfold cnt
    apply congrArg Finset.card
    ext t
    simp only [s, Finset.mem_filter, Nat.coprime_mul_iff_left, hp.coprime_iff_not_dvd]
    exact ⟨fun ⟨ht, hn, hc⟩ => ⟨⟨ht, hc⟩, hn⟩, fun ⟨⟨ht, hc⟩, hn⟩ => ⟨ht, hn, hc⟩⟩
  rw [removed, kept]
  exact Finset.card_filter_add_card_filter_not (s := s) (fun t => p ∣ t)

private lemma cnt_repeat_prime {p b : ℕ} (hd : p ∣ b) (n : ℕ) :
    cnt (p*b) n = cnt b n := by
  unfold cnt
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter, Nat.coprime_mul_iff_left]
  exact ⟨fun ⟨hi, _, hc⟩ => ⟨hi, hc⟩, fun ⟨hi, hc⟩ => ⟨hi, hc.coprime_dvd_left hd, hc⟩⟩

private noncomputable def centered (a : ℕ) (x : ℝ) : ℝ :=
  (cnt a ⌈x⌉₊ : ℝ) - x * a.totient / a - (if a = 1 then 1/2 else 0)

private lemma centered_bound (a : ℕ) :
    0 < a → ∀ x : ℝ, 0 ≤ x → |centered a x| ≤ (err a : ℝ) / 2 := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro ha x hx
    by_cases h : a = 1
    · subst a
      have hc : cnt 1 ⌈x⌉₊ = ⌈x⌉₊ := by simp [cnt]
      unfold centered
      rw [if_pos (rfl : (1 : ℕ) = 1)]
      simp only [hc, Nat.totient_one, Nat.cast_one, mul_one, div_one,
        err, Nat.primeFactors_one, Finset.card_empty, pow_zero, abs_le]
      constructor <;> linarith only [Nat.le_ceil x, Nat.ceil_lt_add_one hx]
    obtain ⟨p, hp, b, rfl⟩ := Nat.exists_prime_and_dvd h
    have hb : 0 < b := by
      by_contra! hz
      simp [show b = 0 by omega] at ha
    have hlt : b < p*b := by
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hb
    have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hb0 : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
    have hf : (p*b).primeFactors = insert p b.primeFactors := by
      rw [Nat.primeFactors_mul hp.ne_zero hb.ne', hp.primeFactors, Finset.singleton_union]
    have upper := ih b hlt hb x hx
    by_cases hd : p ∣ b
    · have hmem := hp.mem_primeFactors hd hb.ne'
      have hb1 : b ≠ 1 := by
        have := Nat.le_of_dvd hb hd
        have := hp.two_le
        omega
      have hmain : x * (p*b).totient / ((p*b : ℕ) : ℝ) = x * b.totient / b := by
        rw [Nat.totient_mul_of_prime_of_dvd hp hd, Nat.cast_mul, Nat.cast_mul]
        field_simp
      simpa only [centered, cnt_repeat_prime hd, hmain, if_neg h, if_neg hb1, err,
        hf, Finset.insert_eq_of_mem hmem] using upper
    · have hmem : p ∉ b.primeFactors := fun hm => hd (Nat.dvd_of_mem_primeFactors hm)
      have he : err (p*b) = 2 * err b := by
        unfold err
        rw [hf, Finset.card_insert_of_notMem hmem, pow_succ']
      have hmain : x * (p*b).totient / ((p*b : ℕ) : ℝ) =
          x * b.totient / b - (x / p) * b.totient / b := by
        rw [Nat.totient_mul_of_prime_of_not_dvd hp hd, Nat.cast_mul, Nat.cast_sub hp.one_le,
          Nat.cast_one, Nat.cast_mul]
        field_simp
      have hcnt : (cnt b ⌈x / p⌉₊ : ℝ) + cnt (p*b) ⌈x⌉₊ = cnt b ⌈x⌉₊ := by
        exact_mod_cast split_new_prime hp hd x
      have hcenter : centered (p*b) x = centered b x - centered b (x / p) := by
        unfold centered
        rw [if_neg h, hmain]
        linarith only [hcnt]
      have lower := ih b hlt hb (x / p) (div_nonneg hx hp0.le)
      rw [hcenter, he, Nat.cast_mul, Nat.cast_ofNat]
      refine (abs_sub _ _).trans ?_
      linarith only [upper, lower]

lemma discrepancy {a : ℕ} (ha : 1 < a) (n : ℕ) :
    |(cnt a n : ℝ) - (n : ℝ) * a.totient / a| ≤ (err a : ℝ) / 2 := by
  have h := centered_bound a (by omega) n (Nat.cast_nonneg n)
  simpa only [centered, Nat.ceil_natCast, if_neg ha.ne', sub_zero] using h

end Counts12

namespace Counts12

private lemma error_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    err (a*b) ≤ err a * err b := by
  unfold err
  rw [Nat.primeFactors_mul ha.ne' hb.ne', ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (Finset.card_union_le _ _)

-- Once v is long enough compared with the discrepancy, the main terms suffice.
private lemma estimates {d u v : ℕ} (hd : 1 < d) (hu : 2 ≤ u)
    (hp : 4 * u.totient ≤ (d * u).totient)
    (h : ∀ X Y E F : ℝ, 0 ≤ E → 4 * X ≤ Y →
      ((err d : ℝ) * E ≥ F) →
      (v : ℝ) * u.totient / u = X → (err u : ℝ) = E →
      2 * (X + E / 2) + 2 * (Y / d + F / 2) ≤ Y - F / 2) :
    2 * cnt u v + 2 * cnt (d*u) v ≤ cnt (d*u) (d*v) := by
  have du : 1 < d * u := by nlinarith
  have d0 : 0 < (d : ℝ) := by positivity
  have u0 : 0 < (u : ℝ) := by positivity
  have a := (abs_le.mp (discrepancy hu v)).2
  have b := (abs_le.mp (discrepancy du v)).2
  have c := (abs_le.mp (discrepancy du (d*v))).1
  let X := (v : ℝ) * u.totient / u
  let Y := (v : ℝ) * (d*u).totient / u
  have le : 4 * X ≤ Y := by
    have e : 4 * (u.totient : ℝ) ≤ (d*u).totient := by exact_mod_cast hp
    unfold X Y
    rw [← mul_div_assoc, mul_left_comm]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e (by positivity)) u0.le
  have f := h X Y (err u) (err (d*u)) (by positivity) le
    (by exact_mod_cast error_mul (show 0 < d by omega) (show 0 < u by omega)) rfl rfl
  rw [Nat.cast_mul, show (v : ℝ) * (d*u).totient / (d * (u : ℝ)) = Y / d by
      unfold Y; field_simp] at b
  rw [Nat.cast_mul, Nat.cast_mul,
    show (d : ℝ) * v * (d*u).totient / (d * (u : ℝ)) = Y by unfold Y; field_simp] at c
  have g : 2 * (cnt u v : ℝ) + 2 * cnt (d*u) v ≤ cnt (d*u) (d*v) := by
    change (cnt u v : ℝ) - X ≤ _ at a
    linarith only [a,b,c,f]
  exact_mod_cast g

private lemma long_enough {v u t : ℕ} (hu : 2 ≤ u)
    (ok : t * err u * u ≤ v * u.totient) :
    (t : ℝ) * err u ≤ (v : ℝ) * u.totient / u :=
  (le_div_iff₀ (by positivity : 0 < (u : ℝ))).mpr (by exact_mod_cast ok)

end Counts12

namespace Counts12

private lemma enough8 {d u v : ℕ} (hd : d ∈ ({8,10,12} : Finset ℕ))
    (hu : 2 ≤ u) (ok : 6 * err u * u ≤ v * u.totient) :
    2 * cnt u v + 2 * cnt (d*u) v ≤ cnt (d*u) (d*v) := by
  have hp := phi4 hd hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  refine estimates (by omega) hu hp ?_
  rintro X Y E F hE hY hF rfl rfl
  have e := long_enough hu ok
  norm_num only [Nat.cast_ofNat] at e
  rcases hd with rfl | rfl | rfl
  · rw [show err 8 = 2 by decide +kernel] at hF
    norm_num only [Nat.cast_ofNat] at hF ⊢
    linarith
  · rw [show err 10 = 4 by decide +kernel] at hF
    norm_num only [Nat.cast_ofNat] at hF ⊢
    linarith
  · rw [show err 12 = 4 by decide +kernel] at hF
    norm_num only [Nat.cast_ofNat] at hF ⊢
    linarith

end Counts12

namespace Counts12

/- Scan both sides incrementally. Each change of cutoff needs only the two
new coprimality indicators on the left and a block of d on the right. -/

private def hit (a i : ℕ) : ℕ := if Nat.Coprime a i then 1 else 0

private def hits (a i : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => hits a i k + hit a (i+k)

private lemma cnt_next (a n : ℕ) : cnt a (n+1) = cnt a n + hit a n := by
  have hnot : n ∉ (Finset.range n).filter (Nat.Coprime a) := by simp
  unfold cnt hit
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : Nat.Coprime a n
  · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem hnot]
  · rw [if_neg h, if_neg h, add_zero]

private lemma cnt_block (a n k : ℕ) : cnt a (n+k) = cnt a n + hits a n k := by
  induction k with
  | zero => simp [hits]
  | succ k ih => rw [← Nat.add_assoc, cnt_next, ih, hits, Nat.add_assoc]

private def scan (d u : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | r+1, k, l, t =>
    decide (k ≤ u ∨ l ≤ t) &&
      scan d u r (k+1) (l + 2 * (hit u k + hit (d*u) k)) (t + hits (d*u) (d*k) d)

private lemma scan_aux (d u r : ℕ) :
    ∀ k : ℕ, scan d u r k (2 * cnt u k + 2 * cnt (d*u) k) (cnt (d*u) (d*k)) = true →
      ∀ v : ℕ, u < v → k ≤ v → v < k+r →
        2 * cnt u v + 2 * cnt (d*u) v ≤ cnt (d*u) (d*v) := by
  induction r with
  | zero => intro k _ v _ h₁ h₂; omega
  | succ r ih =>
    intro k h v hv hkv hvr
    rw [scan, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases he : k = v
    · subst k
      exact h.1.resolve_left hv.not_ge
    · refine ih (k+1) ?_ v hv (by omega) (by omega)
      have hleft : 2 * cnt u (k+1) + 2 * cnt (d*u) (k+1) =
          2 * cnt u k + 2 * cnt (d*u) k + 2 * (hit u k + hit (d*u) k) := by
        rw [cnt_next, cnt_next]
        omega
      rw [hleft, Nat.mul_succ d k, cnt_block (d*u) (d*k) d]
      exact h.2

private lemma scan_sound {d u r v : ℕ} (ok : scan d u r 0 0 0 = true)
    (hv : u < v) (hr : v < r) :
    2 * cnt u v + 2 * cnt (d*u) v ≤ cnt (d*u) (d*v) := by
  refine scan_aux d u r 0 ?_ v hv (Nat.zero_le v) (by omega)
  simpa only [Nat.mul_zero, show ∀ a : ℕ, cnt a 0 = 0 by simp [cnt], Nat.add_zero] using ok

end Counts12


namespace Counts12

private def smallTable (d : ℕ) : Bool :=
  ([3,5,7,9,11,15,21,33] : List ℕ).all (fun u => scan d u (5*u) 0 0 0)

private lemma checkEight : smallTable 8 = true := by decide +kernel
private lemma checkTen : smallTable 10 = true := by decide +kernel
private lemma checkTwelve : smallTable 12 = true := by decide +kernel

lemma finite8 {d u v : ℕ} (hd : d ∈ ({8,10,12} : Finset ℕ))
    (hm : u ∈ ([3,5,7,9,11,15,21,33] : List ℕ)) (hv : u < v) (hw : v < 5*u)
    (_hc : Nat.Coprime u v) (_hb : v*u.totient < 6 * err u * u) :
    2 * cnt u v + 2 * cnt (d*u) v ≤ cnt (d*u) (d*v) := by
  have ok : smallTable d = true := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · exact checkEight
    · exact checkTen
    · exact checkTwelve
  unfold smallTable at ok
  exact scan_sound (List.all_eq_true.mp ok u hm) hv hw

end Counts12


open Counts12 in
theorem OMA.solution : OMA.R_oeis_a067992_R2_H2_R1_H1_R1.H2 := by
  intro d u v hd hu hv hw hc
  by_cases ev : 2 ∣ u
  · exact large hd hu hv ev
  by_cases ok : 6 * err u * u ≤ v * u.totient
  · exact enough8 hd hu ok
  have bad : u.totient < 6 * err u := by
    by_contra! h
    exact ok ((Nat.mul_le_mul_right u h).trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ hv.le))
  exact finite8 hd (ratio hu (Nat.prime_two.coprime_iff_not_dvd.mpr ev) bad) hv hw hc (lt_of_not_ge ok)
