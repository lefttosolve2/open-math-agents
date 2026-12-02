import OMAStatements.S_mo_387071
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_387071.main := by
  intro G _ _ a b h
  let g := b⁻¹*a*b
  let m := orderOf a
  have hm : 0 < m := orderOf_pos _
  have hg : g ^ m = 1 := by
    have hs : SemiconjBy b⁻¹ a g := by dsimp [g, SemiconjBy]; group
    rw [show m = orderOf g from hs.orderOf_eq _, pow_orderOf_eq_one]
  have hs : g*a*g⁻¹ = a^2 := h
  have he (k : ℕ) : g^k*a*(g^k)⁻¹ = a^(2^k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hc : MulAut.conj g (a^(2^k)) = (a^2)^(2^k) := by
        rw [map_pow, MulAut.conj_apply, hs]
      rw [pow_succ', mul_inv_rev, show (2 : ℕ)^(k+1) = 2 * 2^k from pow_succ' 2 k, pow_mul]
      simpa only [MulAut.conj_apply, ← ih, mul_assoc] using hc
  have he' : a^(2^m) = a := by simpa [hg] using (he m).symm
  have hodd : a^(2^m - 1) = 1 := by
    apply mul_right_cancel (b := a)
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide)), he', one_mul]
  have hdiv : m ∣ 2^m - 1 := orderOf_dvd_iff_pow_eq_one.mpr hodd
  have ha : a = 1 := by
    by_contra hn
    have hm1 : m ≠ 1 := fun e => hn (orderOf_eq_one_iff.mp e)
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime hm1
    have hpm : p ∣ m := Nat.minFac_dvd _
    have hd : p ∣ 2^m - 1 := hpm.trans hdiv
    letI : Fact p.Prime := ⟨hp⟩
    letI : NeZero p := ⟨hp.ne_zero⟩
    have h2m : (2 : ZMod p)^m = 1 := by
      have hzero := (ZMod.natCast_eq_zero_iff (2^m - 1) p).mpr hd
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide)), Nat.cast_pow, Nat.cast_one, sub_eq_zero] at hzero
      exact hzero
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro hh
      rw [hh, zero_pow hm.ne'] at h2m
      exact zero_ne_one h2m
    let u : (ZMod p)ˣ := Units.mk0 2 h2
    have hU : u^m = 1 := Units.ext (by simpa [u] using h2m)
    have hV : u^(p-1) = 1 := ZMod.units_pow_card_sub_one_eq_one p u
    have hcop : Nat.Coprime m (p-1) :=
      Nat.coprime_of_lt_minFac (by have := hp.two_le; omega) (by have := hp.two_le; dsimp [p] at *; omega)
    have hO := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hU) (orderOf_dvd_of_pow_eq_one hV)
    rw [hcop.gcd_eq_one, Nat.dvd_one] at hO
    have hu : u = 1 := orderOf_eq_one_iff.mp hO
    have hh : (2 : ZMod p) = 1 := congrArg Units.val hu
    exact one_ne_zero (by linear_combination hh : (1 : ZMod p) = 0)
  refine ⟨ha,?_⟩
  intro htop
  apply isCyclic_iff_exists_zpowers_eq_top.mpr
  refine ⟨b, ?_⟩
  apply top_unique
  rw [← htop]
  apply (Subgroup.closure_le _).mpr
  rw [ha, Set.pair_subset_iff]
  exact ⟨(Subgroup.zpowers b).one_mem, Subgroup.mem_zpowers b⟩
