import OMAReductions.R_Erdos479_erdos_479_R1

/-! Shorter proof of the four families. The seed recurrence follows the prior
proof on main (PR 6618). LTE replaces the cubic expansion at 3. -/
-- Credit: @tibbar213
namespace E479

lemma seeds (a : ℕ) :
    ∃ n : ℕ, a < n ∧ n % 4 = 2 ∧ n ∣ 2^n + 2 ∧ n-1 ∣ 2^n + 1 := by
  induction a with
  | zero => exact ⟨2, by decide⟩
  | succ a ih =>
    obtain ⟨n, hn, h4, ⟨t, ht⟩, ⟨s, hs⟩⟩ := ih
    have h : n < 2^n := Nat.lt_two_pow_self
    have hp : 4 ∣ 2^n := pow_dvd_pow 2 (by omega : 2 ≤ n)
    have ho : Odd t := by
      have e := Nat.mul_mod n t 4
      rw [← ht, h4] at e
      rw [Nat.odd_iff]
      omega
    have os : Odd s := (Nat.odd_mul.mp (show Odd ((n-1)*s) by
      rw [← hs, Nat.odd_iff]; omega)).2
    refine ⟨2^n+2, by omega, by omega, ?_, ?_⟩
    · have key : 2^(n-1)+1 ∣ 2^(2^n+1)+1 := by
        rw [hs, pow_mul]
        simpa using os.nat_add_dvd_pow_add_pow (2^(n-1)) 1
      have e : 2^n = 2^(n-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      convert mul_dvd_mul_right key 2 using 1 <;> first | rfl | omega | (rw [pow_succ]; omega)
    · rw [show 2^n+2-1 = 2^n+1 by omega, ht, pow_mul]
      simpa using ho.nat_add_dvd_pow_add_pow (2^n) 1

end E479

theorem OMA.solution : OMA.R_Erdos479_erdos_479_R1.H1 := by
  intro k hk
  apply Set.infinite_of_forall_exists_gt
  intro a
  simp only [Set.mem_ofPred_eq, Int.modEq_iff_dvd]
  rcases hk with rfl | rfl | rfl | ⟨i, hi, rfl⟩
  · refine ⟨2^a, ?_, Nat.lt_two_pow_self⟩
    rw [dvd_sub_comm, sub_zero, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_dvd_pow 2 Nat.lt_two_pow_self.le
  · refine ⟨3^a, ?_, (Nat.lt_two_pow_self (n := a)).trans_le (Nat.pow_le_pow_left (by decide) a)⟩
    rw [dvd_sub_comm, sub_neg_eq_add, Nat.cast_pow, Nat.cast_ofNat,
      pow_dvd_iff_le_emultiplicity]
    have e := Int.emultiplicity_pow_add_pow Nat.prime_three (by decide)
      (x := 2) (y := 1) (by norm_num) (by norm_num) (Odd.pow (by decide : Odd (3 : ℕ)) (n := a))
    norm_num only [one_pow, Nat.cast_ofNat] at e
    rw [e]
    exact le_add_left (pow_dvd_iff_le_emultiplicity.mp (dvd_refl ((3 : ℕ)^a)))
  · obtain ⟨n, hn, _, hd, _⟩ := E479.seeds a
    refine ⟨n, ?_, hn⟩
    rw [dvd_sub_comm, sub_neg_eq_add]
    exact_mod_cast hd
  · obtain ⟨e, b, hb, h⟩ := Nat.exists_eq_two_pow_mul_odd (show i ≠ 0 by omega)
    obtain ⟨p, hp, hpa, hm⟩ := Nat.exists_prime_gt_modEq_one (a+i)
      (Nat.totient_pos.mpr hb.pos).ne'
    have hpi : i.Coprime p := (hp.coprime_iff_not_dvd.mpr
      (fun d => by have := Nat.le_of_dvd hi d; omega)).symm
    refine ⟨i*p, ?_, lt_of_lt_of_le (by omega : a < p) (Nat.le_mul_of_pos_left p hi)⟩
    rw [Nat.cast_mul, dvd_sub_comm]
    apply (Nat.isCoprime_iff_coprime.mpr hpi).mul_dvd
    · obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hp.one_lt.le).mp hm.symm
      have ep : p = 1 + b.totient*q := by omega
      have ei : 2^e ≤ i := h.symm ▸ Nat.le_mul_of_pos_right _ hb.pos
      have hd := (Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr hb)).pow (i*q)
      rw [ep, mul_add, mul_one, pow_add, ← mul_sub_one, show (i : ℤ) = 2^e * b by exact_mod_cast h]
      apply mul_dvd_mul (pow_dvd_pow (2 : ℤ) (le_trans Nat.lt_two_pow_self.le ei))
      have hh := Nat.modEq_iff_dvd.mp hd.symm
      push_cast at hh
      rw [← pow_mul, one_pow] at hh
      rw [show i*(b.totient*q) = b.totient*(i*q) by ring]
      exact hh
    · rw [pow_mul]
      exact Int.prime_dvd_pow_self_sub hp _
