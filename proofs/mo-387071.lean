import OMAStatements.S_mo_387071
import Mathlib

theorem OMA.dvd_two_pow_sub_one_aux (n : ℕ) (hn : 0 < n) (h : n ∣ 2 ^ n - 1) : n = 1 := by
  by_contra hne
  have h1 : n ≠ 1 := hne
  set p := n.minFac with hp
  have hpp : p.Prime := Nat.minFac_prime h1
  have hpn : p ∣ n := Nat.minFac_dvd n
  have := Fact.mk hpp
  have hpd : p ∣ 2 ^ n - 1 := hpn.trans h
  have h2n : (2 : ZMod p) ^ n = 1 := by
    have h1le : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have : ((2 ^ n - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpd
    rw [Nat.cast_sub h1le] at this
    push_cast at this
    exact sub_eq_zero.mp this
  have h20 : (2 : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hn.ne'] at h2n
    exact zero_ne_one h2n
  set d := orderOf (2 : ZMod p) with hd
  have hdn : d ∣ n := orderOf_dvd_of_pow_eq_one h2n
  have hdp : d ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h20
  have hd1 : d ≠ 1 := by
    intro hd1
    rw [hd, orderOf_eq_one_iff] at hd1
    have : ((2 : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by exact_mod_cast hd1
    rw [ZMod.natCast_eq_natCast_iff'] at this
    have hp2 : 2 ≤ p := hpp.two_le
    rcases Nat.lt_or_ge p 3 with hlt | hge
    · have : p = 2 := by omega
      -- p = 2 divides 2^n - 1, impossible
      have hodd : ¬ 2 ∣ 2 ^ n - 1 := by
        rw [Nat.dvd_iff_mod_eq_zero]
        have : (2 ^ n - 1) % 2 = 1 := by
          have h2 : 2 ∣ 2 ^ n := dvd_pow_self 2 hn.ne'
          have h3 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
          omega
        omega
      rw [this] at hpd
      exact hodd hpd
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
  have hdpos : 0 < d := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, h2n⟩)
  have hp1 : 0 < p - 1 := by have := hpp.two_le; omega
  have hdle : d ≤ p - 1 := Nat.le_of_dvd hp1 hdp
  set q := d.minFac
  have hqd : q ∣ d := Nat.minFac_dvd d
  have hqn : q ∣ n := hqd.trans hdn
  have hpq : p ≤ q := Nat.minFac_le_of_dvd (Nat.minFac_prime hd1).two_le hqn
  have hqle : q ≤ d := Nat.minFac_le hdpos
  omega

theorem OMA.solution : type_of% @OMA.S_mo_387071.main := by
  intro G _ _ a b h
  set c := b⁻¹ * a * b with hc
  have hconj : ∀ k : ℕ, c ^ k * a * (c ^ k)⁻¹ = a ^ (2 ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_inv_rev, pow_succ, pow_mul]
      calc c * c ^ k * a * ((c ^ k)⁻¹ * c⁻¹) = c * (c ^ k * a * (c ^ k)⁻¹) * c⁻¹ := by group
        _ = c * a ^ (2 ^ k) * c⁻¹ := by rw [ih]
        _ = (c * a * c⁻¹) ^ (2 ^ k) := by rw [conj_pow]
        _ = (a ^ 2) ^ (2 ^ k) := by rw [h]
        _ = (a ^ (2 ^ k)) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
  set n := orderOf a with hn
  have hnpos : 0 < n := orderOf_pos a
  have hcn : c ^ n = 1 := by
    have : c ^ n = b⁻¹ * a ^ n * b := by
      have := conj_pow (a := b⁻¹) (b := a) (i := n)
      simpa [hc] using this
    rw [this, hn, pow_orderOf_eq_one]
    group
  have key := hconj n
  rw [hcn] at key
  simp only [one_mul, inv_one, mul_one] at key
  have hdiv : n ∣ 2 ^ n - 1 := by
    rw [hn]
    apply orderOf_dvd_of_pow_eq_one
    have h1le : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have : a ^ (2 ^ n) = a ^ (2 ^ n - 1) * a := by
      rw [← pow_succ, Nat.sub_add_cancel h1le]
    rw [this] at key
    have := congrArg (fun x => x * a⁻¹) key
    simpa using this.symm
  have hn1 : n = 1 := OMA.dvd_two_pow_sub_one_aux n hnpos hdiv
  have ha : a = 1 := orderOf_eq_one_iff.mp (hn ▸ hn1)
  refine ⟨ha, ?_⟩
  intro htop
  rw [ha, Subgroup.closure_insert_one, ← Subgroup.zpowers_eq_closure] at htop
  exact ⟨b, fun x => Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top x)⟩
