import OMAStatements.S_oeis_a252594

open Finset Filter Topology OMA.S_oeis_a252594

private theorem rootBound {n : ℕ} (hn : 1 < n) : countRoots n ≤ n / 2 := by
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ n := Nat.minFac_dvd n
  have hr (x : ℕ) (hx : x ^ n % n = 1) : x % p = 1 := by
    letI : Fact p.Prime := ⟨hp⟩
    have hx' : x ^ n ≡ 1 [MOD n] := by
      unfold Nat.ModEq
      simpa [Nat.mod_eq_of_lt hn] using hx
    have hmod : x ^ n ≡ 1 [MOD p] := hx'.of_dvd hd
    have hpower : (x : ZMod p) ^ n = 1 := by
      exact_mod_cast (ZMod.natCast_eq_natCast_iff (x ^ n) 1 p).mpr hmod
    have hnonzero : (x : ZMod p) ≠ 0 := by
      intro hz
      simp [hz, show n ≠ 0 by omega] at hpower
    have hcop : Nat.Coprime n (p - 1) :=
      Nat.coprime_of_lt_minFac (by have := hp.two_le; omega) (by have := hp.pos; omega)
    have horder : orderOf (x : ZMod p) ∣ n.gcd (p - 1) :=
      Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr hpower) (ZMod.orderOf_dvd_card_sub_one hnonzero)
    have hval : (x : ZMod p) = 1 :=
      orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ horder))
    have hmod' := (ZMod.natCast_eq_natCast_iff x 1 p).mp (by simpa using hval)
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] using hmod'
  calc
    countRoots n ≤ (range (n / p)).card := by
      unfold countRoots
      apply Finset.card_le_card_of_injOn (fun x => x / p)
      · intro x hx
        simp only [coe_filter, coe_range, Set.mem_setOf_eq, Set.mem_Iio] at hx ⊢
        apply (Nat.div_lt_iff_lt_mul hp.pos).2
        simpa [Nat.div_mul_cancel hd] using hx.1
      · intro x hx y hy he
        have hx' := (mem_filter.mp hx).2.2
        have hy' := (mem_filter.mp hy).2.2
        have hxdiv := Nat.mod_add_div x p
        have hydiv := Nat.mod_add_div y p
        change x / p = y / p at he
        rw [hr x hx', he] at hxdiv
        rw [hr y hy'] at hydiv
        exact hxdiv.symm.trans hydiv
    _ ≤ n / 2 := by simpa using Nat.div_le_div_left hp.two_le

private theorem countPower (k : ℕ) : countRoots (2 ^ (k + 1)) = 2 ^ k := by
  have hk : 0 < (2 : ℕ) ^ k := by positivity
  have hn : 1 < (2 : ℕ) ^ (k + 1) := by rw [pow_succ]; omega
  apply le_antisymm
  · simpa [pow_succ] using rootBound hn
  · rw [← card_range (2 ^ k)]
    unfold countRoots
    apply card_le_card_of_injOn (fun x => 2*x + 1)
    · intro x hx
      have hx' := mem_range.mp hx
      change 2*x + 1 ∈ _
      refine mem_filter.2 ⟨mem_range.2 (by rw [pow_succ]; omega), by omega, ?_⟩
      have todd : Odd (2*x + 1) := ⟨x, by omega⟩
      have hc : (2*x + 1).Coprime (2 ^ (k + 1)) := todd.coprime_two_right.pow_right _
      have he := Nat.ModEq.pow_totient hc
      rw [Nat.totient_prime_pow Nat.prime_two (by omega : 0 < k + 1)] at he
      simp only [Nat.add_sub_cancel, Nat.reduceSub, mul_one] at he
      have h := he.pow 2
      simpa [← pow_mul, ← pow_succ, Nat.ModEq, Nat.mod_eq_of_lt hn] using h
    · intro x hx y hy hxy
      change 2*x + 1 = 2*y + 1 at hxy
      omega

private theorem powerRecord (k : ℕ) (hk : 0 < k) : IsRecord (2 ^ (k + 1)) := by
  refine ⟨by positivity, ?_⟩
  intro m hm hlt
  rw [countPower]
  by_cases hm' : m = 1
  · subst m
    have h : 1 < (2 : ℕ)^k := one_lt_pow₀ (by decide) (by omega)
    exact (show countRoots 1 ≤ 1 by decide).trans_lt h
  · have h := rootBound (show 1 < m by omega)
    have hd : m / 2 < 2 ^ k := (Nat.div_lt_iff_lt_mul (by decide)).2 (by
      simpa [pow_succ] using hlt)
    exact h.trans_lt hd

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a252594.main) := by
  intro h
  have hpow : Tendsto (fun k : ℕ => 2 ^ (k + 1) : ℕ → ℕ) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono fun k hk =>
      hk.trans ((Nat.lt_two_pow_self (n := k + 1)).le.trans' (by omega))
  have hsub : Tendsto (fun k : ℕ => 2 ^ (k + 1) : ℕ → ℕ) atTop
      (atTop ⊓ 𝓟 {n | IsRecord n}) :=
    tendsto_inf.2 ⟨hpow, tendsto_principal.2
      ((eventually_ge_atTop 1).mono fun k hk => powerRecord k (by omega))⟩
  have hlim := h.comp hsub
  have heq (k : ℕ) : (countRoots (2 ^ (k + 1)) : ℝ) / (↑(2 ^ (k + 1)) : ℝ) = 1/2 := by
    rw [countPower]
    push_cast
    rw [pow_succ]
    have hpos : (2 : ℝ)^k ≠ 0 := by positivity
    field_simp
  have hconst : Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) atTop (𝓝 (5 / 12 : ℝ)) := by
    convert hlim using 1
    funext k
    simpa [Function.comp_def] using (heq k).symm
  have hbad := tendsto_nhds_unique hconst tendsto_const_nhds
  norm_num at hbad
