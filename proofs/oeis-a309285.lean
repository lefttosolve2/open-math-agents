import OMAStatements.S_oeis_a309285
import Mathlib

/-! Proof. Write `k - 1 = 2^s m` with `m` odd and `e = (k - 1)/2 = 2^(s-1) m`.

* No `x` has `x^(k-1) = -1` in `ZMod k` for odd `k > 1`. Otherwise `y = x^m` has order exactly
  `2^(s+1)` modulo every prime `r ∣ k`, so every such `r` is `≡ 1 (mod 2^(s+1))`, hence so is `k`,
  contradicting `v₂(k - 1) = s`. Since `q^e = -1` for the primes `q < p`, none of them is a square.
* `p` is a square. Glue by CRT over the prime powers `r^a ∥ k`. In the cyclic group
  `(ZMod r^a)ˣ` of order `N`, `2^e = -1` forces `2^s ∣ ord(2) ∣ N`. Then `p^e = 1` gives
  `p^gcd(e, N) = 1` with `gcd(e, N) ∣ N/2`, and an element with `u^(N/2) = 1` in a cyclic group
  of even order is a square.
* Part (2) is a finite check (`decide`). -/

namespace OMA.P_a309285
open OMA.S_oeis_a309285

/-! ### Products of numbers `≡ 1` -/

lemma prod_mod_one (M : ℕ) : ∀ l : List ℕ, (∀ x ∈ l, x ≡ 1 [MOD M]) → l.prod ≡ 1 [MOD M]
  | [], _ => by simp only [List.prod_nil]; rfl
  | x :: l, h => by
    rw [List.prod_cons]
    have := (h x (List.mem_cons_self ..)).mul
      (prod_mod_one M l (fun y hy => h y (List.mem_cons_of_mem _ hy)))
    simpa using this

lemma mod_of_primes (k M : ℕ) (hk : k ≠ 0) (h : ∀ r, r.Prime → r ∣ k → r ≡ 1 [MOD M]) :
    k ≡ 1 [MOD M] := by
  rw [← Nat.prod_primeFactorsList hk]
  exact prod_mod_one M _ fun r hr =>
    h r (Nat.prime_of_mem_primeFactorsList hr) (Nat.dvd_of_mem_primeFactorsList hr)

/-! ### No `x` with `x^(k-1) = -1` -/

lemma not_neg_one (k s m : ℕ) (hk : 1 < k) (hodd : Odd k) (hkm : k - 1 = 2 ^ s * m) (hm : Odd m)
    (x : ZMod k) (hx : x ^ (k - 1) = -1) : False := by
  have key : ∀ r, r.Prime → r ∣ k → r ≡ 1 [MOD 2 ^ (s + 1)] := by
    intro r hr hrk
    have := Fact.mk hr
    have hr2 : r ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hrk)
    set y : ZMod r := (ZMod.castHom hrk (ZMod r) x) ^ m with hydef
    have hy : y ^ (2 ^ s) = -1 := by
      rw [hydef, ← pow_mul, mul_comm, ← hkm, ← map_pow, hx, map_neg, map_one]
    have hne : (-1 : ZMod r) ≠ 1 := by
      have : Fact (2 < r) := ⟨lt_of_le_of_ne hr.two_le (Ne.symm hr2)⟩
      exact ZMod.neg_one_ne_one
    have hord : orderOf y = 2 ^ (s + 1) := by
      apply orderOf_eq_prime_pow
      · rw [hy]; exact hne
      · rw [pow_succ, pow_mul, hy]; norm_num
    have hy0 : y ≠ 0 := by
      intro h0
      rw [h0, zero_pow (pow_ne_zero _ two_ne_zero)] at hy
      exact one_ne_zero (neg_eq_zero.mp hy.symm)
    have := ZMod.orderOf_dvd_card_sub_one hy0
    rw [hord] at this
    exact ((Nat.modEq_iff_dvd' hr.one_le).mpr this).symm
  have hmod := mod_of_primes k (2 ^ (s + 1)) (by omega) key
  have hd : 2 ^ (s + 1) ∣ k - 1 := (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
  rw [hkm, pow_succ] at hd
  have : 2 ∣ m := (Nat.mul_dvd_mul_iff_left (by positivity)).mp hd
  exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr this)

/-! ### Squares in cyclic groups -/

lemma sq_cyclic {G : Type*} [Group G] [Fintype G] [IsCyclic G] (u : G)
    (h2 : 2 ∣ Fintype.card G) (hu : u ^ (Fintype.card G / 2) = 1) : IsSquare u := by
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := G)
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hγ u)
  have hord : orderOf γ = Fintype.card G :=
    (orderOf_eq_card_of_forall_mem_zpowers hγ).trans Nat.card_eq_fintype_card
  rw [← zpow_natCast, ← zpow_mul] at hu
  have hdvd := orderOf_dvd_iff_zpow_eq_one.mpr hu
  rw [hord] at hdvd
  obtain ⟨c, hc⟩ := h2
  have hc0 : 0 < c := by
    have := Fintype.card_pos (α := G)
    omega
  have h2i : (2 : ℤ) ∣ i := by
    rw [hc, show 2 * c / 2 = c by omega] at hdvd
    push_cast at hdvd
    obtain ⟨t, ht⟩ := hdvd
    have hc' : (c : ℤ) ≠ 0 := by exact_mod_cast hc0.ne'
    exact ⟨t, mul_right_cancel₀ hc' (by linarith)⟩
  obtain ⟨t, rfl⟩ := h2i
  exact ⟨γ ^ t, by rw [← zpow_add, two_mul]⟩

lemma two_pow_dvd (d s m : ℕ) (hs : 1 ≤ s) (hm : Odd m) (h1 : d ∣ 2 ^ s * m)
    (h2 : ¬ d ∣ 2 ^ (s - 1) * m) : 2 ^ s ∣ d := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [zero_dvd_iff] at h1
    have := hm.pos
    simp at h1
    omega
  obtain ⟨α, β, hβ, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hd0
  have hβm : β ∣ m := by
    have : β ∣ 2 ^ s * m := dvd_trans (dvd_mul_left _ _) h1
    exact (Nat.Coprime.pow_right s (Nat.coprime_two_right.mpr hβ)).dvd_of_dvd_mul_left this
  have hαs : α ≤ s := by
    have : 2 ^ α ∣ 2 ^ s * m := dvd_trans (dvd_mul_right _ _) h1
    have h' : 2 ^ α ∣ 2 ^ s :=
      (Nat.Coprime.pow_left α (Nat.coprime_two_left.mpr hm)).dvd_of_dvd_mul_right this
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h'
  rcases Nat.lt_or_ge α s with hlt | hge
  · exact absurd (mul_dvd_mul (pow_dvd_pow 2 (by omega : α ≤ s - 1)) hβm) h2
  · rw [show α = s by omega]
    exact dvd_mul_right _ _

lemma gcd_dvd_half (N s m : ℕ) (hs : 1 ≤ s) (hm : Odd m) (hN : 2 ^ s ∣ N) :
    Nat.gcd (2 ^ (s - 1) * m) N ∣ N / 2 := by
  obtain ⟨t, rfl⟩ := hN
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [show 2 ^ (s' + 1) * t = 2 ^ s' * (2 * t) by ring, Nat.gcd_mul_left,
    show 2 ^ s' * (2 * t) / 2 = 2 ^ s' * t by
      rw [show 2 ^ s' * (2 * t) = 2 * (2 ^ s' * t) by ring, Nat.mul_div_cancel_left _ (by norm_num)]]
  refine mul_dvd_mul_left _ ?_
  have hg : Nat.Coprime (Nat.gcd m (2 * t)) 2 :=
    Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left _ _) (Nat.coprime_two_right.mpr hm)
  exact hg.dvd_of_dvd_mul_left (Nat.gcd_dvd_right _ _)

/-! ### The local statement at a prime power -/

lemma local_sq (r a s m p : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (ha : 1 ≤ a) (hs : 1 ≤ s)
    (hm : Odd m) (hp : (p : ZMod (r ^ a)) ^ (2 ^ (s - 1) * m) = 1)
    (h2 : (2 : ZMod (r ^ a)) ^ (2 ^ (s - 1) * m) = -1) : IsSquare (p : ZMod (r ^ a)) := by
  have : NeZero (r ^ a) := ⟨pow_ne_zero _ hr.ne_zero⟩
  have : IsCyclic (ZMod (r ^ a))ˣ := ZMod.isCyclic_units_of_prime_pow r hr hr2 a
  have h3 : 2 < r ^ a := by
    have : r ≤ r ^ a := Nat.le_self_pow (by omega) r
    have := hr.two_le
    omega
  have hne : (-1 : ZMod (r ^ a)) ≠ 1 := by
    have : Fact (2 < r ^ a) := ⟨h3⟩
    exact ZMod.neg_one_ne_one
  have hE : 2 ^ (s - 1) * m ≠ 0 := by have := hm.pos; positivity
  have h2sq : (2 : ZMod (r ^ a)) ^ (2 ^ s * m) = 1 := by
    rw [show 2 ^ s * m = 2 ^ (s - 1) * m * 2 by
      rw [mul_comm (2 ^ (s - 1) * m), ← mul_assoc, ← pow_succ']; congr 2; omega]
    rw [pow_mul, h2]; norm_num
  have hu : IsUnit (p : ZMod (r ^ a)) := IsUnit.of_pow_eq_one hp hE
  have hv : IsUnit (2 : ZMod (r ^ a)) := IsUnit.of_pow_eq_one h2sq (by have := hm.pos; positivity)
  set U := hu.unit
  set V := hv.unit
  set N := Fintype.card (ZMod (r ^ a))ˣ
  have hV1 : V ^ (2 ^ s * m) = 1 := by
    ext; simp only [Units.val_pow_eq_pow_val, V, IsUnit.unit_spec, Units.val_one]; exact h2sq
  have hV2 : ¬ V ^ (2 ^ (s - 1) * m) = 1 := by
    intro h
    apply hne
    have := congrArg Units.val h
    simp only [Units.val_pow_eq_pow_val, V, IsUnit.unit_spec, Units.val_one] at this
    rw [← h2, this]
  have h2s : 2 ^ s ∣ N := by
    have hdv := two_pow_dvd (orderOf V) s m hs hm (orderOf_dvd_of_pow_eq_one hV1)
      (fun h => hV2 (orderOf_dvd_iff_pow_eq_one.mp h))
    exact dvd_trans hdv (orderOf_dvd_card)
  have hU1 : U ^ (2 ^ (s - 1) * m) = 1 := by
    ext; simp only [Units.val_pow_eq_pow_val, U, IsUnit.unit_spec, Units.val_one]; exact hp
  have hUN : U ^ N = 1 := pow_card_eq_one
  have hUg : U ^ Nat.gcd (2 ^ (s - 1) * m) N = 1 := pow_gcd_eq_one.mpr ⟨hU1, hUN⟩
  have hUhalf : U ^ (N / 2) = 1 := by
    obtain ⟨c, hc⟩ := gcd_dvd_half N s m hs hm h2s
    rw [hc, pow_mul, hUg, one_pow]
  have h2N : 2 ∣ N := dvd_trans (dvd_pow_self 2 (by omega)) h2s
  obtain ⟨w, hw⟩ := sq_cyclic U h2N hUhalf
  refine ⟨(w : ZMod (r ^ a)), ?_⟩
  have := congrArg Units.val hw
  simpa [U] using this

/-! ### Gluing by CRT -/

lemma sq_crt (a b p : ℕ) (hab : Nat.Coprime a b) (ha : IsSquare (p : ZMod a))
    (hb : IsSquare (p : ZMod b)) : IsSquare (p : ZMod (a * b)) := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  refine ⟨(ZMod.chineseRemainder hab).symm (x, y), ?_⟩
  apply (ZMod.chineseRemainder hab).injective
  rw [map_mul, RingEquiv.apply_symm_apply, map_natCast]
  ext
  · simp [hx]
  · simp [hy]

lemma sq_p (k s m p : ℕ) (hk : 1 < k) (hodd : Odd k) (hs : 1 ≤ s) (hm : Odd m)
    (hp : (p : ZMod k) ^ (2 ^ (s - 1) * m) = 1) (h2 : (2 : ZMod k) ^ (2 ^ (s - 1) * m) = -1) :
    IsSquare (p : ZMod k) := by
  have key : ∀ d, d ∣ k → IsSquare (p : ZMod d) := by
    intro d
    induction d using Nat.recOnPrimeCoprime with
    | zero => intro h; exact absurd (Nat.eq_zero_of_zero_dvd h) (by omega)
    | prime_pow r a hr =>
      intro hd
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · have : Subsingleton (ZMod (r ^ 0)) := ZMod.subsingleton_iff.mpr (pow_zero r)
        exact ⟨0, Subsingleton.elim _ _⟩
      · have hr2 : r ≠ 2 := by
          rintro rfl
          exact (Nat.not_even_iff_odd.mpr hodd)
            (even_iff_two_dvd.mpr (dvd_trans (dvd_pow_self 2 (by omega)) hd))
        apply local_sq r a s m p hr hr2 ha hs hm
        · have := congrArg (ZMod.castHom hd (ZMod (r ^ a))) hp
          rwa [map_pow, map_natCast, map_one] at this
        · have := congrArg (ZMod.castHom hd (ZMod (r ^ a))) h2
          rwa [map_pow, map_ofNat, map_neg, map_one] at this
    | coprime a b _ _ hab iha ihb =>
      intro hd
      exact sq_crt a b p hab (iha (dvd_of_mul_right_dvd hd)) (ihb (dvd_of_mul_left_dvd hd))
  exact key k dvd_rfl

/-! ### Part (2) -/

lemma cand1 (k : ℕ) : IsCandidate 1 k ↔
    (1 < k ∧ Odd k ∧ ¬ k.Prime ∧ ((2 : ℕ) : ZMod k) ^ ((k - 1) / 2) = 1) := by
  simp only [IsCandidate, Nat.sub_self, Nat.nth_prime_zero_eq_two]
  constructor
  · rintro ⟨h1, h2, h3, h4, _⟩; exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, h4, fun q hq hq2 => absurd hq.two_le (by omega)⟩

lemma not_prime_341 : ¬ Nat.Prime 341 := by norm_num

lemma pow341 : ((2 : ℕ) : ZMod 341) ^ ((341 - 1) / 2) = 1 := by decide +kernel

lemma none_below : ∀ k < 341, ¬ (1 < k ∧ Odd k ∧ ¬ k.Prime ∧ ((2 : ℕ) : ZMod k) ^ ((k - 1) / 2) = 1) := by
  decide +kernel

lemma not_sq_341 : ¬ IsSquare (2 : ZMod 341) := by
  unfold IsSquare
  decide +kernel

/-! ### The theorem -/

theorem result : type_of% @OMA.S_oeis_a309285.main := by
  refine ⟨?_, ?_⟩
  · intro n k hn hcand
    simp only [IsCandidate] at hcand
    dsimp only
    obtain ⟨hk1, hkodd, _, hpk, hq⟩ := hcand
    have hp3 : 2 < Nat.nth Nat.Prime (n - 1) := by
      have := Nat.nth_strictMono Nat.infinite_setOfPred_prime (show 0 < n - 1 by omega)
      rwa [Nat.nth_prime_zero_eq_two] at this
    obtain ⟨s, m, hm, hkm⟩ := Nat.exists_eq_two_pow_mul_odd (show k - 1 ≠ 0 by omega)
    have hs : 1 ≤ s := by
      by_contra h0
      have : s = 0 := by omega
      subst this
      obtain ⟨j, hj⟩ := hkodd
      obtain ⟨i, hi⟩ := hm
      simp at hkm
      omega
    have he : (k - 1) / 2 = 2 ^ (s - 1) * m := by
      rw [hkm]
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      rw [show 2 ^ (s' + 1) * m = 2 * (2 ^ s' * m) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
      simp
    rw [he] at hpk hq
    have h2 : (2 : ZMod k) ^ (2 ^ (s - 1) * m) = -1 := by
      have := hq 2 Nat.prime_two hp3
      exact_mod_cast this
    refine ⟨sq_p k s m _ hk1 hkodd hs hm hpk h2, fun q hqp hqlt hsq => ?_⟩
    obtain ⟨x, hx⟩ := hsq
    apply not_neg_one k s m hk1 hkodd hkm hm x
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    rw [hkm, show 2 ^ (s' + 1) * m = 2 * (2 ^ (s' + 1 - 1) * m) by
      rw [Nat.add_sub_cancel]; ring, pow_mul, sq, ← hx]
    exact hq q hqp hqlt
  · refine ⟨(cand1 341).mpr ⟨by norm_num, by decide, not_prime_341, pow341⟩, fun k hk => ?_,
      not_sq_341⟩
    rw [cand1]
    exact none_below k hk

end OMA.P_a309285

theorem OMA.solution : type_of% @OMA.S_oeis_a309285.main := OMA.P_a309285.result
