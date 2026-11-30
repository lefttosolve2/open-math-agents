import A24Private

/-! The distinct large divisors certified by the modular tests. -/
namespace Erdos1052.Fifth73.PrivateFactor

private theorem order_at {p q j : ℕ} (prime : q.Prime) (q2 : 2 < q)
    (hd : q ∣ p^(2^j)+1) : 2^(j+1) ∣ q-1 := by
  letI : Fact q.Prime := ⟨prime⟩
  have zero : (((p^(2^j)+1 : ℕ) : ZMod q)) = 0 := (CharP.cast_eq_zero_iff (ZMod q) q _).mpr hd
  push_cast at zero
  have neg : (p : ZMod q)^(2^j) = -1 := eq_neg_of_add_eq_zero_left zero
  have two : (2 : ZMod q) ≠ 0 := by
    change ((2 : ℕ) : ZMod q) ≠ 0
    intro h
    exact Nat.not_dvd_of_pos_of_lt (by decide) q2 ((CharP.cast_eq_zero_iff (ZMod q) q 2).mp h)
  have notOne : (p : ZMod q)^(2^j) ≠ 1 := by
    intro eq
    rw [eq] at neg
    apply two
    linear_combination neg
  have square : (p : ZMod q)^(2^(j+1)) = 1 := by rw [pow_succ,pow_mul,neg]; ring
  have nz : (p : ZMod q) ≠ 0 := by
    intro eq
    simp [eq] at square
  rw [← orderOf_eq_prime_pow (p:=2) notOne square]
  exact ZMod.orderOf_dvd_card_sub_one nz

private theorem odd_part_dvd (i : Fin 5) (j : ℕ) : dyadicPart i j ∣ seed i^(2^j)+1 := by
  have oddseed : Odd (seed i) := (by decide : ∀ i, Odd (seed i)) i
  have h := (oddseed.pow (n:=2^j)).add_one
  exact Nat.div_dvd_of_dvd (even_iff_two_dvd.mp h)

theorem private_witness (i : Fin 5) (j : ℕ) (low : 5 ≤ j) (high : j ≤ 16)
    (test : squareIter (dyadicPart i j) (forbidden i) 20 ≠ 0) :
    ∃ q : ℕ, q.Prime ∧ q ∣ seed i^(2^j)+1 ∧ 1000000 < q ∧ q ∉ labels ∧
      ∀ t : Fin 5, t ≠ i → ¬q ∣ seed t^131072-1 := by
  have bounds := (by decide : ∀ i, 2 ≤ seed i ∧ seed i ≤ 1024) i
  have pos : 0 < seed i^(2^j) := Nat.pow_pos (by omega)
  have epos : 0 < 2^j := pow_pos (by decide) _
  have mpos : dyadicPart i j ≠ 0 := by unfold dyadicPart; omega
  have sz : dyadicPart i j < 2^(2^20) := by
    have le := (Nat.pow_le_pow_left bounds.2 (2^j)).trans
      (Nat.pow_le_pow_right (by decide : 0<1024) (Nat.pow_le_pow_right (by decide : 0<2) high))
    have cap : (1024 : ℕ)^(2^16) < 2^(2^20) := by
      rw [show (1024:ℕ) = 2^10 by decide,← pow_mul]
      exact Nat.pow_lt_pow_right (by decide) (by decide)
    unfold dyadicPart; omega
  have bw : wheel ≠ 0 := by
    simp [wheel,List.prod_ne_zero]
  have bl : labels.prod ≠ 0 := by decide +kernel
  have restpos (t : Fin 5) : seed t^131072-1 ≠ 0 := by
    have h := (by decide : ∀ i, 1 < seed i) t
    have := Nat.one_lt_pow (by decide : 131072 ≠ 0) h
    omega
  have nonzero : forbidden i ≠ 0 := by
    simp [forbidden,bw,bl,List.prod_ne_zero,restpos]
  obtain ⟨q,mem,fresh⟩ := fresh_prime mpos nonzero sz test
  have prime := Nat.prime_of_mem_primeFactors mem
  have hd := (Nat.dvd_of_mem_primeFactors mem).trans (odd_part_dvd i j)
  have notLabel : q ∉ labels := fun hm => fresh ((List.dvd_prod hm).trans
    ((dvd_mul_left labels.prod wheel).trans (dvd_mul_right ..)))
  have q2 : 2 < q := by
    have qge := prime.two_le
    have ne : q ≠ 2 := fun eq => notLabel (eq ▸ (by decide : 2 ∈ labels))
    omega
  have ord := order_at prime q2 hd
  have d64 : 64 ∣ q-1 := (show 2^6 ∣ 2^(j+1) from pow_dvd_pow 2 (by omega)).trans ord
  have big : 1000000 < q := by
    by_contra! small
    have dvd := wheel_dvd (by omega : 1 < q) small (by omega)
    exact fresh ((dvd.trans (dvd_mul_right ..)).trans (dvd_mul_right ..))
  refine ⟨q,prime,hd,big,notLabel,?_⟩
  intro t ht contra
  apply fresh
  apply contra.trans
  apply dvd_trans _ (dvd_mul_left ..)
  apply List.dvd_prod
  exact List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨by simp,by simpa using ht⟩,rfl⟩

end Erdos1052.Fifth73.PrivateFactor
