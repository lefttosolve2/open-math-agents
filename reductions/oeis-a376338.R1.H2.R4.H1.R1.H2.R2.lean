import OMAReductions.R_oeis_a376338_R1_H2_R4_H1_R1

/-!
Adapted from @sunidhiashtekar PR #230312 (5db4418621801fc8be6e2263ffd3f2aca08a0a7b),
including the common prime, squarefree, mod-three and order lemmas.
Credit @samuelmichelich for the square-block argument and valuation constraints
(notes 1489077, 1489216, 1594202, 1599844, 1599990, 1599996, 1602606, 1602608),
@TheBeems for the odd-count observation (#1148680) and @PythonProgrammer77
for the earlier growth estimate (#1215270).

Here the ordered Euler product comparison of #267400 stops one step before
the actual ratio crosses the target. The last tangent gives the strict bound
a < 2^k. This leaves a finite Euler test on progressions for bounded bases.
-/
namespace OMA.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R2
open OMA.S_oeis_a376338 Finset

/-- Three factors force exponent four and one extra factor of two. -/
def H1 : Prop := ∀ (p : ℕ) (u : Finset ℕ), p.Prime → 10000000 < p → 6144 ∣ p+1 →
    u.card = 3 → (∀ q ∈ u, q.Prime ∧ p < q ∧ 8 ∣ q-1) →
    2 * (∏ q ∈ u, q) = p^4 + 1 → 2 * (∏ q ∈ u, (q-1)) + 2 ≠ (p-1)*p^3

/-- For each larger support, only a bounded list of exponents is needed.
Each power of two dividing an exponent restricts the base progression. -/
def H2 : Prop := ∀ (p a : ℕ) (u : Finset ℕ), p.Prime → 10000000 < p → 4 ≤ u.card →
    4 ∣ a → 3 ≤ a → a+4 ≤ 2^u.card → (∀ s : ℕ, 2^s ∣ a → 3*2^((s+1)*u.card+1) ∣ p+1) →
    (∀ q ∈ u, q.Prime ∧ p < q ∧ 8 ∣ q-1) → 2 * (∏ q ∈ u, q) = p^a + 1 →
    2 * (∏ q ∈ u, (q-1)) + 2 ≠ (p-1)*p^(a-1)

open Finset
theorem euler_tangent (p g : ℝ) (hp : 1 < p) (hg : 1 < g) :
    Real.log (p / g) ≤ (p - 1) * Real.log (((p - 1) / p) / ((g - 1) / g)) := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hg₀ : 0 < g := zero_lt_one.trans hg
  have hp₁ : 0 < p - 1 := sub_pos.mpr hp
  have hg₁ : 0 < g - 1 := sub_pos.mpr hg
  calc
    Real.log (p / g) ≤ p / g - 1 := Real.log_le_sub_one_of_pos (by positivity)
    _ = (p - 1) * (1 - (((p - 1) / p) / ((g - 1) / g))⁻¹) := by
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (by positivity)) hp₁.le

/-- A first crossing below the model Euler ratio is impossible. The tangent
inequality would also make the product smaller, contradicting the integer gap. -/
theorem extend_euler (a b x y p g : ℕ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (hy : 0 < y) (hp : 1 < p) (hg : 1 < g)
    (hi : Real.log ((a : ℝ) / x) ≤ (p - 1 : ℝ) * Real.log (((b : ℝ) / a) / (y / (x : ℝ))))
    (hd : a * p + 2 ≤ b * (p-1)) (he : x * g + 2 = y * (g-1)) :
    a * p * (y * (g-1)) ≤ b * (p-1) * (x * g) ∧
    ∀ z : ℕ, p ≤ z → Real.log (((a * p : ℕ) : ℝ) / (x * g : ℕ)) ≤
      (z - 1 : ℝ) * Real.log ((((b * (p-1) : ℕ) : ℝ) / (a * p : ℕ)) /
        (((y * (g-1) : ℕ) : ℝ) / (x * g : ℕ))) := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp
  have hg' : 1 < (g : ℝ) := by exact_mod_cast hg
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  have hg1 : 0 < (g : ℝ) - 1 := by linarith
  have hlog := add_le_add hi (euler_tangent p g hp' hg')
  rw [← mul_add, ← Real.log_mul (by positivity) (by positivity),
    ← Real.log_mul (by positivity) (by positivity)] at hlog
  rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm] at hlog
  generalize hA : a * p = A, hB : b * (p-1) = B, hX : x * g = X, hY : y * (g-1) = Y at *
  have hl : Real.log ((A : ℝ) / X) ≤ (p - 1 : ℝ) * Real.log (((B : ℝ) / A) / (Y / (X : ℝ))) := by
    rw [← hA, ← hB, ← hX, ← hY]
    push_cast [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 1 ≤ g)]
    exact hlog
  have hA0 : 0 < A := hA ▸ Nat.mul_pos ha (by omega)
  have hX0 : 0 < X := hX ▸ Nat.mul_pos hx (by omega)
  have hB0 : 0 < B := by omega
  have hY0 : 0 < Y := by omega
  have ratio : A * Y ≤ B * X := by
    by_contra! h
    have hs : X < A := by
      rw [← he] at h
      nlinarith [Nat.mul_le_mul_right X hd]
    have hn : ((B : ℝ) / A) / (Y / (X : ℝ)) < 1 := by
      rw [div_lt_one (by positivity), div_lt_div_iff₀ (by positivity) (by positivity), mul_comm (Y : ℝ)]
      exact_mod_cast h
    exact (not_lt_of_ge (Real.log_nonneg ((one_le_div (by positivity)).mpr
      (by exact_mod_cast hs.le)))) (hl.trans_lt (mul_neg_of_pos_of_neg hp1 (Real.log_neg (by positivity) hn)))
  refine ⟨ratio, fun z hz => hl.trans (mul_le_mul_of_nonneg_right
    (sub_le_sub (show (p : ℝ) ≤ z by exact_mod_cast hz) le_rfl) (Real.log_nonneg ?_))⟩
  · rw [one_le_div (by positivity), div_le_div_iff₀ (by positivity) (by positivity), mul_comm (Y : ℝ)]
    exact_mod_cast ratio

/-- Ordered Euler products with even numerator gaps. The model takes r+2
first, then one more than the successive squares starting at r(r+1)/2. -/
theorem greedy_prefix (r : ℕ) (hr : r % 8 = 7) (s : Finset ℕ)
    (hp : ∀ p ∈ s, 1 < p ∧ Odd p)
    (hd : (r-1) * (∏ p ∈ s, p) < r * (∏ p ∈ s, (p-1))) :
    let a := (r-1) * (∏ p ∈ s, p)
    let b := r * (∏ p ∈ s, (p-1))
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ (s = ∅ → x = r-1 ∧ y = r) ∧
      (s.Nonempty → x + 2 = y ∧ y = 2 * (r * ((r+1)/2))^(2^(s.card-1))) ∧
      a * y ≤ b * x ∧ ∀ z : ℕ, (∀ p ∈ s, p ≤ z) →
        Real.log ((a : ℝ) / x) ≤ (z - 1 : ℝ) * Real.log (((b : ℝ) / a) / (y / (x : ℝ))) := by
  have hr1 : 1 < r := by omega
  have hQ : 1 < r * ((r+1)/2) := by nlinarith [show 1 ≤ (r+1)/2 by omega]
  induction s using Finset.induction_on_max with
  | empty =>
    have hr0 : (r : ℝ) ≠ 0 := by positivity
    have hr2 : ((r-1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show r-1 ≠ 0 by omega)
    refine ⟨r-1, r, by omega, by omega, fun _ => ⟨rfl,rfl⟩, by simp, ?_, ?_⟩
    · simp [mul_comm]
    · simp [hr0, hr2, div_self]
  | insert p s hmax ih =>
    have hnot : p ∉ s := fun h => lt_irrefl p (hmax _ h)
    obtain ⟨hp1,hodd⟩ := hp p (mem_insert_self _ _)
    have hps : ∀ t ∈ s, 1 < t ∧ Odd t := fun t ht => hp t (mem_insert_of_mem ht)
    let a := (r-1) * (∏ t ∈ s, t)
    let b := r * (∏ t ∈ s, (t-1))
    rw [prod_insert hnot, prod_insert hnot, mul_comm p, mul_comm (p-1), ← mul_assoc, ← mul_assoc] at hd
    change a*p < b*(p-1) at hd
    have hab : a < b := Nat.lt_of_mul_lt_mul_right
      (hd.trans_le (Nat.mul_le_mul_left _ (Nat.sub_le p 1)))
    have ha : 0 < a := Nat.mul_pos (by omega) (prod_pos fun t ht => lt_trans Nat.one_pos (hps t ht).1)
    have hgap : a*p + 2 ≤ b*(p-1) := by
      have ea : Even (a*p) := ((show Even (r-1) from Nat.even_iff.mpr (by omega)).mul_right _).mul_right _
      have eb : Even (b*(p-1)) := (show Even (p-1) from Nat.even_iff.mpr (by
        have := Nat.odd_iff.mp hodd; omega)).mul_left _
      rw [Nat.even_iff] at ea eb
      omega
    obtain ⟨x,y,hx,hy,h0,h1,_,hi⟩ := ih hps hab
    obtain ⟨g,hg,he,hy'⟩ : ∃ g : ℕ, 1 < g ∧ x*g+2 = y*(g-1) ∧
        y*(g-1) = 2 * (r * ((r+1)/2))^(2^s.card) := by
      rcases s.eq_empty_or_nonempty with hs | hs
      · obtain ⟨hxr,hyr⟩ := h0 hs
        rw [hxr,hyr]
        refine ⟨r+2, by omega, ?_, ?_⟩
        · rw [show r+2-1 = r+1 by omega]
          nlinarith [show r-1+1 = r by omega]
        · rw [hs, card_empty, pow_zero, pow_one, show r+2-1 = r+1 by omega]
          have hh : r+1 = 2*((r+1)/2) := by omega
          linear_combination r * hh
      · obtain ⟨he,hy'⟩ := h1 hs
        let t := (r * ((r+1)/2))^(2^(s.card-1))
        have ht : 1 < t := Nat.one_lt_pow (by positivity) hQ
        have ht' : y = 2*t := hy'
        refine ⟨t+1, by omega, ?_, ?_⟩
        · rw [Nat.add_sub_cancel]; nlinarith
        · rw [Nat.add_sub_cancel, ht', mul_assoc, ← sq]
          have hk := Finset.card_pos.mpr hs
          have hk' : 2^s.card = 2^(s.card-1) * 2 := by
            rw [← pow_succ, Nat.sub_add_cancel hk]
          rw [hk',pow_mul]
    obtain ⟨hfinal,hall⟩ := extend_euler a b x y p g ha (ha.trans hab) hx hy hp1 hg
      (hi p fun t ht => (hmax _ ht).le) hgap he
    dsimp only
    rw [prod_insert hnot, prod_insert hnot, mul_comm p, mul_comm (p-1), ← mul_assoc, ← mul_assoc]
    refine ⟨x*g, y*(g-1), by positivity, Nat.mul_pos hy (by omega), by simp,
      fun _ => ⟨he, by rw [card_insert_of_notMem hnot, Nat.add_sub_cancel]; exact hy'⟩, hfinal, ?_⟩
    exact fun z hz => hall z (hz p (mem_insert_self _ _))

theorem last_euler (a b x y p g : ℕ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (hy : 0 < y) (hp : 1 < p) (hg : 1 < g)
    (hi : Real.log ((a : ℝ) / x) ≤ (p - 1 : ℝ) * Real.log (((b : ℝ) / a) / (y / (x : ℝ))))
    (hd : b*(p-1) < a*p) (he : x*g+2 = y*(g-1)) : a*p < x*g := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp
  have hg' : 1 < (g : ℝ) := by exact_mod_cast hg
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  have hg1 : 0 < (g : ℝ) - 1 := by linarith
  have hlog := add_le_add hi (euler_tangent p g hp' hg')
  rw [← mul_add, ← Real.log_mul (by positivity) (by positivity),
    ← Real.log_mul (by positivity) (by positivity)] at hlog
  rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm] at hlog
  generalize hA : a * p = A, hB : b * (p-1) = B, hX : x * g = X, hY : y * (g-1) = Y at *
  have hl : Real.log ((A : ℝ) / X) ≤ (p - 1 : ℝ) * Real.log (((B : ℝ) / A) / (Y / (X : ℝ))) := by
    rw [← hA, ← hB, ← hX, ← hY]
    push_cast [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 1 ≤ g)]
    exact hlog
  have hA0 : 0 < A := hA ▸ Nat.mul_pos ha (by omega)
  have hX0 : 0 < X := hX ▸ Nat.mul_pos hx (by omega)
  have hB0 : 0 < B := hB ▸ Nat.mul_pos hb (by omega)
  have hY0 : 0 < Y := by omega
  have hn : ((B : ℝ) / A) / (Y / (X : ℝ)) < 1 := by
    rw [div_lt_one (by positivity), div_lt_div_iff₀ (by positivity) (by positivity), mul_comm (Y : ℝ)]
    exact_mod_cast (Nat.mul_lt_mul_of_pos_right hd hX0).trans_le
      (Nat.mul_le_mul_left A (by omega : X ≤ Y))
  by_contra! hf
  exact (not_lt_of_ge (Real.log_nonneg ((one_le_div (by positivity)).mpr
    (by exact_mod_cast hf)))) (hl.trans_lt (mul_neg_of_pos_of_neg hp1 (Real.log_neg (by positivity) hn)))

/-- Delete the largest factor. The remaining product is below the target
ratio, while the full product crosses it by exactly (3p−1)/2. -/
theorem crossing_bound (p a : ℕ) (hp : p % 8 = 7) (u : Finset ℕ)
    (hu : ∀ q ∈ u, p < q ∧ Odd q) (hk : 3 ≤ u.card)
    (hm : 2 * (∏ q ∈ u, q) = p^a + 1)
    (ht : 2 * ((p-1) * ∏ q ∈ u, q) + 1 = 2 * (p * ∏ q ∈ u, (q-1)) + 3*p) :
    a < 2^u.card := by
  have hp7 : 7 ≤ p := by omega
  have hne : u.Nonempty := card_pos.mp (by omega)
  let q := u.max' hne
  have hq : q ∈ u := max'_mem _ _
  have hq' := (hu q hq).1
  let s := u.erase q
  have hc : s.card = u.card-1 := card_erase_of_mem hq
  have hs : s.Nonempty := card_pos.mp (by omega)
  have hs' (i : ℕ) (hi : i ∈ s) := hu i (mem_of_mem_erase hi)
  let A := (p-1) * ∏ i ∈ s, i
  let B := p * ∏ i ∈ s, (i-1)
  have hA : A*q = (p-1) * ∏ i ∈ u, i := by
    dsimp only [A,s]; rw [mul_assoc, prod_erase_mul _ (fun i => i) hq]
  have hB : B*(q-1) = p * ∏ i ∈ u, (i-1) := by
    dsimp only [B,s]; rw [mul_assoc, prod_erase_mul _ (fun i => i-1) hq]
  rw [← hA, ← hB] at ht
  have hbig : p*p ≤ B := by
    obtain ⟨w, hw⟩ := hs
    have hwp := (hs' w hw).1
    have hd : w-1 ∣ ∏ i ∈ s, (i-1) := dvd_prod_of_mem (fun i => i-1) hw
    have hpos : 0 < ∏ i ∈ s, (i-1) := prod_pos fun i hi => by have := (hs' i hi).1; omega
    exact Nat.mul_le_mul_left _ ((show p ≤ w-1 by omega).trans (Nat.le_of_dvd hpos hd))
  have hab : A < B := by
    by_contra! h
    have hmul := Nat.mul_le_mul_right q h
    have hb : B*q = B*(q-1)+B := by rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
    nlinarith only [hbig,hp7,ht,hmul,hb]
  obtain ⟨x,y,hx,hy,_,hyx,_,hi⟩ := greedy_prefix p hp s
    (fun i hi => ⟨by have := (hs' i hi).1; omega, (hs' i hi).2⟩) hab
  obtain ⟨hxy,hy'⟩ := hyx hs
  let t := (p * ((p+1)/2))^(2^(s.card-1))
  have ht1 : 1 < t := Nat.one_lt_pow (by positivity) (by nlinarith [show 1 ≤ (p+1)/2 by omega])
  have hyt : y = 2*t := hy'
  have ha : 0 < A := Nat.mul_pos (by omega) (prod_pos fun i hi => by have := (hs' i hi).1; omega)
  have hlast := last_euler A B x y q (t+1) ha (ha.trans hab) hx hy (by omega) (by omega)
    (hi q fun i hi => le_max' u i (mem_of_mem_erase hi)) (by omega)
    (by rw [Nat.add_sub_cancel]; nlinarith only [hxy,hyt])
  have hsmall : (p-1) * (p^a+1) < 4 * t^2 := by
    rw [← hm, mul_left_comm, ← hA]
    nlinarith only [hlast,hxy,hyt]
  have hpow : t^2 ≤ p^(2^u.card) := by
    have hk' : u.card = 1 + (s.card-1) + 1 := by omega
    dsimp only [t]
    rw [hk', pow_succ 2 (1+(s.card-1)), pow_add 2 1, pow_mul p, pow_mul p]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (by rw [pow_one,sq]; exact Nat.mul_le_mul_left p (by omega)) _) _
  by_contra! hn
  have hlow := Nat.pow_le_pow_right (by omega : 0 < p) hn
  exact (not_le_of_gt hsmall) (calc
    4 * t^2 ≤ 4 * (p^a + 1) := Nat.mul_le_mul_left 4 (by omega)
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega))
private theorem totient_mul_prime_le {q : ℕ} (hq : q.Prime) (r : ℕ) :
    (q * r).totient ≤ (q - 1) * r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    by_cases hdiv : q ∣ r
    · obtain ⟨b, rfl⟩ := hdiv
      have hb : 0 < b := Nat.pos_of_ne_zero (fun h => hr (by simp [h]))
      have hlt : b < q * b := by nlinarith only [hb, hq.two_le]
      rw [Nat.totient_mul_of_prime_of_dvd hq (dvd_mul_right q b)]
      exact (Nat.mul_le_mul_left q (ih b hlt)).trans_eq (by ring)
    · rw [Nat.totient_mul_of_prime_of_not_dvd hq hdiv]
      exact Nat.mul_le_mul_left _ (Nat.totient_le r)

theorem base_lt_prime_divisor {p P m q : ℕ} (hp : 7 ≤ p) (hP : p ^ 2 ≤ P)
    (hm : 2 * m = p * P + 1) (heq : P * (p - 1) = 2 * m.totient + 2)
    (hq : q.Prime) (hqd : q ∣ m) : p < q := by
  have ht : q * m.totient ≤ (q - 1) * m := by
    obtain ⟨r, rfl⟩ := hqd
    exact (Nat.mul_le_mul_left q (totient_mul_prime_le hq r)).trans_eq (by ring)
  have hp1 : p - 1 + 1 = p := by omega
  have hq1 : q - 1 + 1 = q := Nat.sub_add_cancel hq.one_le
  have hqt := Nat.mul_le_mul_left 2 ht
  have hdiff : p * P + 1 ≤ q * (P + 3) := by
    nlinarith only [hqt, congrArg (q * ·) heq, congrArg ((q - 1) * ·) hm,
      congrArg ((q * P) * ·) hp1, congrArg ((p * P + 1) * ·) hq1]
  have hne : q ≠ p := by
    intro hqp
    subst q
    have hd : p ∣ p * P + 1 := hm ▸ hqd.trans (dvd_mul_left m 2)
    have h1 : p ∣ 1 := (Nat.dvd_add_iff_right (dvd_mul_right p P)).2 hd
    have hone := Nat.dvd_one.mp h1
    omega
  by_contra h
  have hqle : q ≤ p - 1 := by omega
  have hb := Nat.mul_le_mul_right (P + 3) hqle
  have hprod := congrArg ((P + 3) * ·) hp1
  nlinarith only [hdiff, hb, hprod, hP, hp]

/-- If every prime divisor of `m` exceeds `p`, the totient identity makes `m` squarefree. -/
theorem squarefree_of_totient_relation {p P m : ℕ} (hp : p % 4 = 3)
    (hm : 2 * m = p * P + 1) (ht : P * (p - 1) = 2 * m.totient + 2)
    (hlarge : ∀ q : ℕ, q.Prime → q ∣ m → p < q) : Squarefree m := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hq hsq
  have hqm : q ∣ m := (dvd_mul_right q q).trans hsq
  have hqp := hlarge q hq hqm
  have hφ := Nat.totient_dvd_of_dvd hsq
  rw [Nat.totient_mul_of_prime_of_dvd hq (dvd_refl q)] at hφ
  have hqφ : q ∣ 2 * m.totient :=
    (dvd_mul_right q q.totient).trans (hφ.trans (dvd_mul_left _ 2))
  have hq2m := hqm.trans (dvd_mul_left m 2)
  have hpP : P * (p - 1) + P = p * P := by
    calc
      P * (p - 1) + P = P * ((p - 1) + 1) := by simp [Nat.mul_add]
      _ = p * P := by rw [Nat.sub_add_cancel (by omega : 1 ≤ p), Nat.mul_comm]
  have hsum : 2 * m = 2 * m.totient + (P + 3) := by omega
  have hqP : q ∣ P + 3 := (Nat.dvd_add_iff_right hqφ).2 (hsum ▸ hq2m)
  have hqsum : q ∣ (p * P + 1) + (3 * p - 1) := by
    have hd := dvd_mul_of_dvd_right hqP p
    rw [Nat.mul_add, Nat.mul_comm p 3] at hd
    exact (show p * P + 3 * p = (p * P + 1) + (3 * p - 1) by omega) ▸ hd
  have hq3p : q ∣ 3 * p - 1 := (Nat.dvd_add_iff_right (hm ▸ hq2m)).2 hqsum
  have hodd : Odd q := hq.odd_of_ne_two (by omega)
  have hc : (2 ^ 2).Coprime q := hodd.coprime_two_left.pow_left 2
  have hfour : 3 * p - 1 = 2 ^ 2 * ((3 * p - 1) / 4) := by omega
  have hqd : q ∣ (3 * p - 1) / 4 := hc.symm.dvd_of_dvd_mul_left (hfour ▸ hq3p)
  have hpos : 0 < (3 * p - 1) / 4 := by omega
  have hle := Nat.le_of_dvd hpos hqd
  omega

/-- With `P ≥ 2p²`, even two distinct prime factors cannot give the required totient. -/
theorem not_two_prime_factors {p P m q r : ℕ} (hp : 7 ≤ p) (hP : 2 * p ^ 2 ≤ P)
    (hm : 2 * m = p * P + 1) (ht : P * (p - 1) = 2 * m.totient + 2)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) (hpq : p < q) (hpr : p < r)
    (hmul : m = q * r) : False := by
  rw [hmul] at hm ht
  rw [Nat.totient_mul ((Nat.coprime_primes hq hr).2 hqr),
    Nat.totient_prime hq, Nat.totient_prime hr] at ht
  have hq1 := Nat.sub_add_cancel hq.one_le
  have hr1 := Nat.sub_add_cancel hr.one_le
  have hp1 : p - 1 + 1 = p := by omega
  have hprod : (q - 1) * (r - 1) + q + r = q * r + 1 := by
    nlinarith only [congrArg ((r - 1) * ·) hq1, congrArg (q * ·) hr1, hr1]
  have hsum : 2 * (q + r) = P + 5 := by
    nlinarith only [hm, ht, hprod, congrArg (P * ·) hp1]
  have hsub : r - (p + 1) + (p + 1) = r := Nat.sub_add_cancel (by omega)
  have hcross : (p + 1) * (q + r) ≤ q * r + (p + 1) ^ 2 := by
    have hle := Nat.mul_le_mul_right (r - (p + 1)) (show p + 1 ≤ q by omega)
    nlinarith only [hle, congrArg ((p + 1) * ·) hsub, congrArg (q * ·) hsub]
  nlinarith only [hP, hp, hm, hcross, congrArg ((p + 1) * ·) hsum]

/-- A solution has at least three distinct prime divisors in its odd half. -/
theorem three_le_primeFactors_card {p P m : ℕ} (hp : 7 ≤ p) (hp4 : p % 4 = 3)
    (hP : 2 * p ^ 2 ≤ P) (hm : 2 * m = p * P + 1)
    (ht : P * (p - 1) = 2 * m.totient + 2)
    (hlarge : ∀ q : ℕ, q.Prime → q ∣ m → p < q) : 3 ≤ m.primeFactors.card := by
  have hs := squarefree_of_totient_relation hp4 hm ht hlarge
  have hprod := Nat.prod_primeFactors_of_squarefree hs
  have hp_le : P * (p - 1) ≤ p * P := by
    simpa only [Nat.mul_comm P p] using Nat.mul_le_mul_left P (Nat.sub_le p 1)
  have hP_le : P ≤ p * P := by
    simpa using Nat.mul_le_mul_right P (show 1 ≤ p by omega)
  by_contra h
  have hcases : m.primeFactors.card = 0 ∨ m.primeFactors.card = 1 ∨ m.primeFactors.card = 2 :=
    by omega
  rcases hcases with hz | ho | ht₂
  · have hempty := Finset.card_eq_zero.mp hz
    have hm1 : m = 1 := by simpa [hempty] using hprod.symm
    nlinarith only [hm1, hm, hP_le, hP, hp]
  · obtain ⟨q, hqS⟩ := Finset.card_eq_one.mp ho
    have hqMem : q ∈ m.primeFactors := by simp [hqS]
    have hq := Nat.prime_of_mem_primeFactors hqMem
    have hqm : m = q := by simpa [hqS] using hprod.symm
    rw [hqm, Nat.totient_prime hq] at ht
    rw [hqm] at hm
    have := hq.two_le
    omega
  · obtain ⟨q, r, hqr, hqrS⟩ := Finset.card_eq_two.mp ht₂
    have hqMem : q ∈ m.primeFactors := by simp [hqrS]
    have hrMem : r ∈ m.primeFactors := by simp [hqrS]
    have hq := Nat.prime_of_mem_primeFactors hqMem
    have hr := Nat.prime_of_mem_primeFactors hrMem
    exact not_two_prime_factors hp hP hm ht hq hr hqr
      (hlarge q hq (Nat.dvd_of_mem_primeFactors hqMem))
      (hlarge r hr (Nat.dvd_of_mem_primeFactors hrMem))
      (by simpa [hqrS, hqr] using hprod.symm)

theorem two_pow_succ_dvd_sub_one_of_pow_add_one {p q k s : ℕ}
    (hq : q.Prime) (hq2 : 2 < q) (hd : q ∣ p ^ (2 ^ s * k) + 1) :
    2 ^ (s + 1) ∣ q - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (2 < q) := ⟨hq2⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let z : ZMod q := (p : ZMod q) ^ k
  have hcast := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hcast
  have hneg : z ^ (2 ^ s) = -1 := by
    change ((p : ZMod q) ^ k) ^ (2 ^ s) = -1
    rw [← pow_mul, Nat.mul_comm k]
    exact eq_neg_of_add_eq_zero_right (by simpa only [add_comm] using hcast)
  have hno : z ^ (2 ^ s) ≠ 1 := hneg ▸ ZMod.neg_one_ne_one
  have hy : z ^ (2 ^ (s + 1)) = 1 := by
    rw [pow_succ (2 : ℕ) s, pow_mul, hneg, neg_one_sq]
  have hz : z ≠ 0 := by
    intro h
    rw [h, zero_pow (pow_ne_zero _ two_ne_zero)] at hy
    exact zero_ne_one hy
  rw [← orderOf_eq_prime_pow hno hy]
  exact ZMod.orderOf_dvd_card_sub_one hz

theorem dvd_base_add_one_of_totient_relation {p a t e : ℕ} (hp : 1 ≤ p) (hpo : Odd p)
    (ha : 1 ≤ a) (hae : Even a) (ht : p ^ (a - 1) * (p - 1) = 2 * t + 2)
    (hd : 2 ^ (e + 1) ∣ 2 * t) : 2 ^ (e + 1) ∣ p + 1 := by
  have hao : Odd (a - 1) := by
    apply Nat.odd_iff.mpr
    have := Nat.even_iff.mp hae
    omega
  let P := p ^ (a - 1)
  obtain ⟨d, hD⟩ : p + 1 ∣ P + 1 := by
    simpa only [P, one_pow] using hao.nat_add_dvd_pow_add_pow p 1
  have hpred : p - 1 + 1 = p := by omega
  have hmul : (p + 1) * P = 2 * t + (p + 1) * (2 * d) := by
    change P * (p - 1) = 2 * t + 2 at ht
    nlinarith [congrArg (P * ·) hpred]
  have hle : 2 * d ≤ P := by
    have hh : (p + 1) * (2 * d) ≤ (p + 1) * P := by omega
    exact Nat.le_of_mul_le_mul_left hh (by omega)
  have heq : (p + 1) * (P - 2 * d) = 2 * t := by rw [Nat.mul_sub, hmul]; omega
  have ho : Odd (P - 2 * d) := by
    have hpodd : Odd P := hpo.pow
    exact Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hpodd; omega)
  exact (ho.coprime_two_left.pow_left _).dvd_of_dvd_mul_right (heq.symm ▸ hd)

/-- The odd half of `p² + 1` cannot divide a candidate odd half when `P + 1` is divisible by `p + 1`. -/
theorem no_square_block {p P m q : ℕ} (hp : 7 ≤ p) (hodd : Odd p)
    (hq : 2 * q = p ^ 2 + 1) (hqm : q ∣ m) (hP : p + 1 ∣ P + 1)
    (ht : P * (p - 1) = 2 * m.totient + 2)
    (hlarge : ∀ r : ℕ, r.Prime → r ∣ m → p < r) : False := by
  have hp_sq : 49 ≤ p ^ 2 := Nat.pow_le_pow_left hp 2
  have hq_pos : 0 < q := by omega
  have hq_prime : q.Prime := by
    by_contra hn
    have hr := Nat.minFac_prime (show q ≠ 1 by omega)
    have hrp := hlarge q.minFac hr ((Nat.minFac_dvd q).trans hqm)
    have hrq := Nat.minFac_sq_le_self hq_pos hn
    have hple : p ^ 2 ≤ q.minFac ^ 2 := Nat.pow_le_pow_left hrp.le 2
    omega
  obtain ⟨u, hu⟩ := hodd
  have hsub : q - 1 + 1 = q := by omega
  have hpd : p + 1 ∣ q - 1 := by
    refine ⟨u, ?_⟩
    nlinarith only [hq, hu, hsub, congrArg ((p + 1) * ·) hu]
  have hφ : q - 1 ∣ m.totient := by
    rw [← Nat.totient_prime hq_prime]
    exact Nat.totient_dvd_of_dvd hqm
  have hdouble : 2 * (p + 1) ∣ 2 * m.totient :=
    Nat.mul_dvd_mul (dvd_refl 2) (hpd.trans hφ)
  have htwo : 2 ∣ p - 1 := ⟨u, by omega⟩
  have hproduct : 2 * (p + 1) ∣ (P + 1) * (p - 1) := by
    rw [Nat.mul_comm (P + 1)]
    exact Nat.mul_dvd_mul htwo hP
  have heq : (P + 1) * (p - 1) = 2 * m.totient + (p + 1) := by
    rw [Nat.add_mul, Nat.one_mul, ht]
    omega
  have hbad : 2 * (p + 1) ∣ p + 1 := (Nat.dvd_add_iff_right hdouble).2 (heq ▸ hproduct)
  have := Nat.le_of_dvd (Nat.succ_pos p) hbad
  omega

/-- No exponent congruent to two modulo four occurs in the remaining prime-power branch. -/
theorem not_isTerm_of_exponent_mod_four_eq_two {p a : ℕ} (hp : p.Prime) (hp8 : p % 8 = 7)
    (ha : 3 ≤ a) (ha4 : a % 4 = 2) : ¬ IsTerm (p ^ a) := by
  intro ht
  let k := a / 2
  have hak : a = 2 * k := by dsimp [k]; omega
  have hk : Odd k := Nat.odd_iff.mpr (by dsimp [k]; omega)
  have hp4 : p % 4 = 3 := by omega
  have hp2 : p ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod, hp4]
  have hmod : p ^ a % 4 = 1 := by
    rw [hak, pow_mul, Nat.pow_mod, hp2, one_pow]
    decide
  let m := (p ^ a + 1) / 2
  let q := (p ^ 2 + 1) / 2
  let P := p ^ (a - 1)
  have hm : 2 * m = p ^ a + 1 := by dsimp [m]; omega
  have hq : 2 * q = p ^ 2 + 1 := by dsimp [q]; omega
  have hmOdd : Odd m := Nat.odd_iff.mpr (by omega)
  have hsplit : p ^ a = p * P := by
    change p ^ a = p * p ^ (a - 1)
    nth_rw 1 [show a = a - 1 + 1 by omega]
    rw [pow_succ']
  have htot : (p ^ a + 1).totient = m.totient := by
    rw [← hm, Nat.totient_two_mul_of_odd hmOdd]
  have heq : P * (p - 1) = 2 * m.totient + 2 := by
    have h := ht.2
    change (↑(p ^ a).totient : ℚ) / 2 - 1 = ↑(p ^ a + 1).totient at h
    rw [Nat.totient_prime_pow hp (by omega : 0 < a), htot] at h
    have h' : ((P * (p - 1) : ℕ) : ℚ) = 2 * (m.totient : ℚ) + 2 := by
      dsimp [P]
      linarith only [h]
    exact_mod_cast h'
  have hqdiv : q ∣ m := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
    rw [hq, hm, hak, pow_mul]
    simpa only [one_pow] using hk.nat_add_dvd_pow_add_pow (p ^ 2) 1
  have hPplus : p + 1 ∣ P + 1 := by
    have hoa : Odd (a - 1) := Nat.odd_iff.mpr (by omega)
    simpa only [P, one_pow] using hoa.nat_add_dvd_pow_add_pow p 1
  have hp7 : 7 ≤ p := by omega
  have hP₂ : p ^ 2 ≤ P := Nat.pow_le_pow_right hp.one_le (by omega)
  exact no_square_block hp7 (Nat.odd_iff.mpr (by omega)) hq hqdiv hPplus heq
    (fun r hr hrd => base_lt_prime_divisor hp7 hP₂ (hsplit ▸ hm) heq hr hrd)

private theorem product_residue {s : Finset ℕ}
    (h : ∀ q ∈ s, (q - 1) % 3 = 0 ∨ (q - 1) % 3 = 1) :
    (∏ q ∈ s, (q - 1)) % 3 = 0 ∨ (∏ q ∈ s, (q - 1)) % 3 = 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hq ih =>
    have hs := ih (fun r hr => h r (Finset.mem_insert_of_mem hr))
    have hq' := h q (Finset.mem_insert_self q s)
    rw [Finset.prod_insert hq, Nat.mul_mod]
    rcases hq' with hq' | hq' <;> rcases hs with hs | hs <;> simp [hq', hs]

theorem totient_mod_three {m : ℕ} (hm : Squarefree m) (h3 : ¬ 3 ∣ m) :
    m.totient % 3 = 0 ∨ m.totient % 3 = 1 := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hm,
    Nat.div_self (Nat.pos_of_ne_zero hm.ne_zero), one_mul]
  apply product_residue
  intro q hq
  have hqd := Nat.dvd_of_mem_primeFactors hq
  have hq3 : q % 3 ≠ 0 := fun h => h3 ((Nat.dvd_of_mod_eq_zero h).trans hqd)
  omega

private theorem base_and_factor_mod_three {p a : ℕ} (hp : p.Prime) (hp8 : p % 8 = 7)
    (ha : 3 ≤ a) (he : Even a) (ht : IsTerm (p ^ a)) :
    p % 3 = 2 ∧ ∃ q : ℕ, q.Prime ∧ p < q ∧ q ∣ (p ^ a + 1) / 2 ∧ q % 3 = 1 := by
  let m := (p ^ a + 1) / 2
  let P := p ^ (a - 1)
  have hp7 : 7 ≤ p := by omega
  have hp4 : p % 4 = 3 := by omega
  have hp3 : p % 3 ≠ 0 := by
    intro h
    have h' := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  obtain ⟨j, hj⟩ := he
  have hp2 : p ^ 2 % 4 = 1 := by rw [Nat.pow_mod, hp4]
  have hpmod : p ^ a % 4 = 1 := by
    rw [show a = 2 * j by omega, pow_mul, Nat.pow_mod, hp2, one_pow]
    decide
  have hm : 2 * m = p ^ a + 1 := by dsimp [m]; omega
  have hmOdd : Odd m := Nat.odd_iff.mpr (by omega)
  have hsplit : p ^ a = p * P := by
    dsimp [P]
    nth_rw 1 [show a = a - 1 + 1 by omega]
    rw [pow_succ']
  have htot : (p ^ a + 1).totient = m.totient := by
    rw [← hm, Nat.totient_two_mul_of_odd hmOdd]
  have heq : P * (p - 1) = 2 * m.totient + 2 := by
    have h := ht.2
    change (↑(p ^ a).totient : ℚ) / 2 - 1 = ↑(p ^ a + 1).totient at h
    rw [Nat.totient_prime_pow hp (by omega : 0 < a), htot] at h
    have h' : ((P * (p - 1) : ℕ) : ℚ) = 2 * (m.totient : ℚ) + 2 := by
      dsimp [P]; linarith only [h]
    exact_mod_cast h'
  have hlarge (q : ℕ) (hq : q.Prime) (hd : q ∣ m) : p < q := base_lt_prime_divisor hp7
    (show p ^ 2 ≤ P from Nat.pow_le_pow_right hp.one_le (by omega))
    (hsplit ▸ hm) heq hq hd
  have hs := squarefree_of_totient_relation hp4 (hsplit ▸ hm) heq hlarge
  have h3m : ¬ 3 ∣ m := fun hd => by have := hlarge 3 Nat.prime_three hd; omega
  have hres := totient_mod_three hs h3m
  have hpRes : p % 3 = 2 := by
    by_contra hn
    have hd : 3 ∣ p - 1 := by omega
    have hd' : 3 ∣ 2 * m.totient + 2 := heq ▸ dvd_mul_of_dvd_right hd P
    omega
  refine ⟨hpRes, ?_⟩
  have hPmod : P % 3 = 2 := by
    obtain ⟨i,hi⟩ : Odd (a - 1) := Nat.odd_iff.mpr (by omega)
    have hf := (show Odd (a - 1) from ⟨i,hi⟩).nat_add_dvd_pow_add_pow p 1
    have hd : 3 ∣ p + 1 := by omega
    have h : 3 ∣ P + 1 := by simpa [P] using hd.trans hf
    omega
  have hφ : m.totient % 3 = 0 := by
    have heq' := congrArg (· % 3) heq
    rw [Nat.mul_mod, hPmod, show (p-1)%3=1 by omega] at heq'
    omega
  have hprod : (∏ q ∈ m.primeFactors, (q-1)) % 3 = 0 := by
    rwa [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
      Nat.div_self (Nat.pos_of_ne_zero hs.ne_zero), one_mul] at hφ
  have hd : 3 ∣ ∏ q ∈ m.primeFactors, (q-1) := Nat.dvd_of_mod_eq_zero hprod
  obtain ⟨q,hq,hqd⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff (fun q : ℕ => q - 1)).mp hd
  have hprime := Nat.prime_of_mem_primeFactors hq
  have hdiv := Nat.dvd_of_mem_primeFactors hq
  have hbig := hlarge q hprime hdiv
  exact ⟨q,hprime,hbig,hdiv,by omega⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a376338_R1_H2_R4_H1_R1.H2 := by
  let test := fun p a : ℕ =>
    let m := (p ^ a + 1) / 2
    let e := (p - 1) * p ^ (a - 1) - 2
    let run := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun _ f k => let r := f (k / 2); r * r * 2 ^ (k % 2) % m) (e.log2 + 1)
    run e % m == 1 % m
  have euler_test : ∀ p a m : ℕ, Odd m → 2 * m = p ^ a + 1 →
      p ^ (a - 1) * (p - 1) = 2 * m.totient + 2 → test p a = true := by
    intro p a m hm he ht
    let run := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun _ f k => let r := f (k / 2); r * r * 2 ^ (k % 2) % m)
    have hr : ∀ d k : ℕ, k < 2 ^ d → run d k ≡ 2 ^ k [MOD m] := by
      intro d
      induction d with
      | zero =>
        intro k hk
        have : k = 0 := by simpa using hk
        subst k
        exact (pow_zero (2 : ℕ)).symm ▸ Nat.ModEq.refl 1
      | succ d ih =>
        intro k hk
        rw [pow_succ] at hk
        have h := ih (k / 2) (by omega)
        change _ % m ≡ 2 ^ k [MOD m]
        apply (Nat.mod_modEq _ _).trans
        refine ((h.mul h).mul (Nat.ModEq.refl (2 ^ (k % 2)))).trans ?_
        rw [← pow_add, ← pow_add, show k / 2 + k / 2 + k % 2 = k by omega]
    have hpow : 2 ^ ((p - 1) * p ^ (a - 1) - 2) ≡ 1 [MOD m] := by
      rw [Nat.mul_comm (p - 1), ht, Nat.add_sub_cancel, two_mul, pow_add]
      have h := Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr hm)
      simpa only [one_mul] using h.mul h
    dsimp only [test]
    rw [show (p ^ a + 1) / 2 = m by omega, beq_iff_eq]
    exact (hr _ _ Nat.lt_log2_self).trans hpow
  have screen : ∀ p a k : ℕ, 3 ≤ k → 4 ∣ a → 3 ≤ a → a < 2 ^ k →
      3 * 2 ^ (3 * k + 1) ∣ p + 1 → test p a = true → 10000000 < p := by
    intro p a k hk h4 ha hu hd ht
    by_contra! hp
    have step (j : ℕ) (hj : 2 ^ j ≤ a) : j + 1 ≤ k :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (hj.trans_lt hu)
    have divStep (j : ℕ) (hj : j ≤ k) : 3 * 2 ^ (3 * j + 1) ∣ p + 1 :=
      dvd_trans (Nat.mul_dvd_mul_left 3 (Nat.pow_dvd_pow 2 (by omega))) hd
    have deny (d n b c : ℕ) (hdv : d ∣ p + 1) (hdp : 0 < d)
        (hn : 10000001 < d * (n + 1)) (hb : 4 ∣ b) (hl : b ≤ a) (hm : a < b + 4 * c)
        (hs : (List.range' (d - 1) n d).all (fun q =>
          (List.range' b c 4).all (fun e => !(test q e))) = true) : False := by
      obtain ⟨_ | i, hi⟩ := hdv
      · simp at hi
      have hin : i + 1 < n + 1 := Nat.lt_of_mul_lt_mul_left (a := d) (by omega)
      have hq : p ∈ List.range' (d - 1) n d :=
        List.mem_range'.mpr ⟨i, by omega, by rw [Nat.mul_succ] at hi; omega⟩
      have he : a ∈ List.range' b c 4 := List.mem_range'.mpr ⟨(a - b) / 4, by omega, by omega⟩
      have h := List.all_eq_true.mp (List.all_eq_true.mp hs p hq) a he
      simp [ht] at h
    by_cases h8 : a < 8
    · apply deny 3072 3255 4 1 (divStep 3 hk) (by decide) (by decide) (by decide) (by omega) h8
      decide +kernel
    by_cases h16 : a < 16
    · apply deny 24576 406 8 2 (divStep 4 (step 3 (by omega))) (by decide) (by decide)
        (by decide) (by omega) h16
      decide +kernel
    by_cases h32 : a < 32
    · apply deny 196608 50 16 4 (divStep 5 (step 4 (by omega))) (by decide) (by decide)
        (by decide) (by omega) h32
      decide +kernel
    have h64 : a < 64 := by
      by_contra! h
      have hdiv : 12582912 ∣ p + 1 := divStep 7 (step 6 h)
      have := Nat.le_of_dvd (Nat.succ_pos p) hdiv
      omega
    apply deny 1572864 6 32 8 (divStep 6 (step 5 (by omega))) (by decide) (by decide)
      (by decide) (by omega) h64
    decide +kernel
  intro h1 h2 p a hp hp8 ha he ht
  have h3 := (base_and_factor_mod_three hp hp8 ha he ht).1
  have hfour : 4 ∣ a := by
    by_contra hn
    have := Nat.even_iff.mp he
    exact not_isTerm_of_exponent_mod_four_eq_two hp hp8 ha (by omega) ht
  obtain ⟨k, hk⟩ := he
  have hlarge : 7 ≤ p := by omega
  have hsq : p ^ 2 % 16 = 1 := by
    have hr : p % 16 = 7 ∨ p % 16 = 15 := by omega
    rw [Nat.pow_mod]
    rcases hr with hr | hr <;> norm_num [hr]
  have hpow16 (j : ℕ) : (p ^ 2) ^ j % 16 = 1 := by
    rw [Nat.pow_mod, hsq, one_pow]
    decide
  have hmod : p ^ a % 16 = 1 := by
    rw [show a = 2 * k by omega, pow_mul]
    exact hpow16 k
  let m := (p ^ a + 1) / 2
  have hm : 2 * m = p ^ a + 1 := by dsimp [m]; omega
  have hmOdd : Odd m := Nat.odd_iff.mpr (by omega)
  let P := p ^ (a - 1)
  have ha4 : 4 ≤ a := by omega
  have hP₃ : p ^ 3 ≤ P := Nat.pow_le_pow_right hp.one_le (by omega)
  have hP : 2 * p ^ 2 ≤ P := by
    calc
      2 * p ^ 2 ≤ p * p ^ 2 := Nat.mul_le_mul_right _ hp.two_le
      _ = p ^ 3 := (pow_succ' p 2).symm
      _ ≤ P := hP₃
  have hsplit : p ^ a = p * P := by
    dsimp [P]
    nth_rw 1 [show a = a - 1 + 1 by omega]
    rw [pow_succ']
  have htot : (p ^ a + 1).totient = m.totient := by
    rw [← hm, Nat.totient_two_mul_of_odd hmOdd]
  have heq : P * (p - 1) = 2 * m.totient + 2 := by
    have h := ht.2
    rw [Nat.totient_prime_pow hp (by omega : 0 < a), htot] at h
    have h' : ((P * (p - 1) : ℕ) : ℚ) = 2 * (m.totient : ℚ) + 2 := by
      dsimp [P]
      linarith
    exact_mod_cast h'
  have hm' : 2 * m = p * P + 1 := hsplit ▸ hm
  have hq_large (q : ℕ) (hq : q.Prime) (hqd : q ∣ m) : p < q := by
    have hP₂ : p ^ 2 ≤ P := (by omega : p ^ 2 ≤ 2 * p ^ 2).trans hP
    exact base_lt_prime_divisor hlarge hP₂ hm' heq hq hqd
  have hfree := squarefree_of_totient_relation (by omega : p%4 = 3) hm' heq hq_large
  have hcard := three_le_primeFactors_card hlarge (by omega) hP hm' heq hq_large
  have hprod := Nat.prod_primeFactors_of_squarefree hfree
  have htprod := Nat.totient_mul_prod_primeFactors m
  rw [hprod, Nat.mul_comm m] at htprod
  have hφ := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hfree.ne_zero) htprod
  have hall (q : ℕ) (hq : q ∈ m.primeFactors) : q.Prime ∧ p < q := by
    have hpr := Nat.prime_of_mem_primeFactors hq
    exact ⟨hpr, hq_large q hpr (Nat.dvd_of_mem_primeFactors hq)⟩
  have hpred : p - 1 + 1 = p := by omega
  have hbound := crossing_bound p a hp8 m.primeFactors (fun q hq => by
    obtain ⟨hpr,hlt⟩ := hall q hq
    exact ⟨hlt, hpr.odd_of_ne_two (by omega)⟩) hcard (by rw [hprod,hm]) (by
      rw [hprod, ← hφ]
      nlinarith only [congrArg (fun i => i * (p-1)) hm', congrArg (p * ·) heq, hpred])
  have hallDiv (s : ℕ) (hsa : 2^s ∣ a) (q : ℕ) (hq : q ∈ m.primeFactors) : 2^(s+1) ∣ q-1 := by
    obtain ⟨hj,hle⟩ := hall q hq
    obtain ⟨j,hj'⟩ := hsa
    apply two_pow_succ_dvd_sub_one_of_pow_add_one (k := j) (p := p) hj (by omega)
    rw [← hj', ← hm]
    exact (Nat.dvd_of_mem_primeFactors hq).trans (dvd_mul_left m 2)
  have htransfer (s : ℕ) (hsa : 2^s ∣ a) : 3 * 2^((s+1)*m.primeFactors.card+1) ∣ p+1 := by
    have hd : (2^(s+1)) ^ m.primeFactors.card ∣ m.totient := by
      rw [hφ, ← prod_const]
      exact prod_dvd_prod_of_dvd _ _ (hallDiv s hsa)
    rw [← pow_mul] at hd
    have h₂ := dvd_base_add_one_of_totient_relation hp.one_le (Nat.odd_iff.mpr (by omega))
      (by omega : 1 ≤ a) ⟨k,hk⟩ heq (by rw [pow_succ']; exact Nat.mul_dvd_mul (dvd_refl 2) hd :
        2^((s+1)*m.primeFactors.card+1) ∣ 2*m.totient)
    exact ((by decide : Nat.Coprime 3 2).pow_right _).mul_dvd_of_dvd_of_dvd (by omega) h₂
  have hd := htransfer 2 hfour
  have htest := euler_test p a m hmOdd hm heq
  have hcut := screen p a m.primeFactors.card hcard hfour ha hbound hd htest
  have hrad (q : ℕ) (hq : q ∈ m.primeFactors) : q.Prime ∧ p < q ∧ 8 ∣ q-1 :=
    ⟨(hall q hq).1, (hall q hq).2, hallDiv 2 hfour q hq⟩
  have hfact : 2 * (∏ q ∈ m.primeFactors, (q-1)) + 2 = (p-1)*p^(a-1) := by
    rw [← hφ, ← heq, mul_comm]
  rw [← hprod] at hm
  by_cases hc : m.primeFactors.card = 3
  · rw [hc] at hbound hd
    norm_num at hbound hd
    have h4 : a = 4 := by omega
    rw [h4] at hm hfact
    -- Odd-cardinality observation of @TheBeems (desk note 1148680).
    have hex : ∃ q ∈ m.primeFactors, 16 ∣ q-1 := by
      by_contra! hn
      have hs (q : ℕ) (hq : q ∈ m.primeFactors) : q ≡ 9 [MOD 16] := by
        have := (hrad q hq).2
        have := hn q hq
        change q % 16 = 9 % 16
        omega
      have hh := Nat.ModEq.prod (s := m.primeFactors) (f := fun i => i) (g := fun _ => 9) hs
      rw [prod_const,hc] at hh
      change (∏ q ∈ m.primeFactors, q) % 16 = 9^3 % 16 at hh
      have hr : p % 32 = 31 := by omega
      have hv : p ^ 4 % 32 = 1 := by rw [Nat.pow_mod, hr]
      omega
    obtain ⟨q,hq,h16⟩ := hex
    have h10 : 2^10 ∣ m.totient := by
      rw [hφ, ← prod_erase_mul _ _ hq]
      have hr : 8^(m.primeFactors.erase q).card ∣ ∏ i ∈ m.primeFactors.erase q, (i-1) := by
        rw [← prod_const]
        exact prod_dvd_prod_of_dvd _ _ fun i hi => (hrad i (mem_of_mem_erase hi)).2.2
      rw [card_erase_of_mem hq,hc] at hr
      have h := Nat.mul_dvd_mul hr h16
      exact h
    have h11 := dvd_base_add_one_of_totient_relation hp.one_le (Nat.odd_iff.mpr (by omega))
      (by omega : 1 ≤ a) ⟨k,hk⟩ heq (by rw [pow_succ']; exact Nat.mul_dvd_mul (dvd_refl 2) h10 :
        2^(10+1) ∣ 2*m.totient)
    norm_num at h11
    exact h1 p m.primeFactors hp hcut (by omega) hc hrad hm hfact
  · have hc4 : 4 ≤ m.primeFactors.card := by omega
    have hfour' : 4 ∣ 2^m.primeFactors.card := pow_dvd_pow 2 (by omega : 2 ≤ m.primeFactors.card)
    exact h2 p a m.primeFactors hp hcut hc4 hfour ha (by omega) htransfer hrad hm hfact
end OMA.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R2
