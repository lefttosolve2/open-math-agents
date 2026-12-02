import OMAStatements.S_mse_3371305
import Mathlib

open OMA.S_mse_3371305 Real Set

private lemma digits_div (m j : ℕ) : Nat.digits 10 (m / 10 ^ j) = (Nat.digits 10 m).drop j := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul, ih]
    rcases eq_or_ne m 0 with rfl | h
    · simp
    · rw [Nat.digits_eq_cons_digits_div (by decide) h]; rfl

theorem OMA.solution : type_of% @OMA.S_mse_3371305.main := by
  intro n
  rcases eq_or_ne n 0 with rfl | hn0
  · exact ⟨10, by decide⟩
  set c := logb 10 2
  have hc : 0 < c := logb_pos (by norm_num) (by norm_num)
  have hirr : Irrational c := by
    rintro ⟨q, hq⟩
    have hd : (0 : ℝ) < q.den := Nat.cast_pos.mpr q.pos
    have he : (q.num : ℝ) = c * q.den := (div_eq_iff hd.ne').mp (by simpa [hq] using congrArg (Rat.cast (K := ℝ)) (Rat.num_div_den q))
    have ha : 0 < q.num := by exact_mod_cast (he ▸ mul_pos hc hd)
    have hp : (10 : ℝ) ^ q.num.toNat = (2 : ℝ) ^ q.den := by
      rw [← rpow_natCast, show (q.num.toNat : ℝ) = q.num by exact_mod_cast Int.toNat_of_nonneg ha.le,
        he, rpow_mul_natCast (by norm_num), rpow_logb (by norm_num) (by norm_num) (by norm_num)]
    have hp' : (10 : ℕ) ^ q.num.toNat = 2 ^ q.den := by exact_mod_cast hp
    have h5 : 5 ∣ (2 : ℕ) ^ q.den := hp' ▸ dvd_pow (by decide) (by omega)
    exact (by decide : ¬ 5 ∣ (2 : ℕ)) ((by decide : Nat.Prime 5).dvd_of_dvd_pow h5)
  have hdN : DenseRange (fun k : ℕ => ((k * c : ℝ) : AddCircle (1 : ℝ))) := by
    simpa [← nsmul_eq_mul, AddCircle.coe_nsmul] using
      denseRange_zsmul_iff_nsmul.mp (AddCircle.denseRange_zsmul_coe_iff (p := (1 : ℝ)).mpr (by simpa using hirr))
  have hnh : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have hab : logb 10 n < logb 10 (n + 1 : ℕ) :=
    logb_lt_logb (by norm_num) hnh (by exact_mod_cast Nat.lt_succ_self n)
  obtain ⟨m, hm⟩ := exists_nat_gt (logb 10 (n + 1 : ℕ) / c)
  have hb : logb 10 (n + 1 : ℕ) < m * c := (div_lt_iff₀ hc).mp hm
  obtain ⟨_, ⟨x, hx, hqx⟩, ⟨k, hqk⟩⟩ := hdN.inter_open_nonempty _
    (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo)
    ((nonempty_Ioo.mpr (sub_lt_sub_right hab (m * c))).image _)
  obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (by
    rw [AddCircle.coe_sub]; dsimp only at hqk; rw [hqk, hqx, sub_self] :
      (((k : ℝ) * c - x : ℝ) : AddCircle (1 : ℝ)) = 0)
  have hzR : (z : ℝ) = k * c - x := by simpa using hz
  have hz0 : 0 ≤ z := by exact_mod_cast (show (0 : ℝ) ≤ z by linarith [hx.2, mul_nonneg (Nat.cast_nonneg k) hc.le])
  set j := z.toNat
  have hj : (j : ℝ) = z := by exact_mod_cast Int.toNat_of_nonneg hz0
  have h1 : logb 10 ((n : ℝ) * (10 : ℝ) ^ j) < logb 10 ((2 : ℝ) ^ (m + k)) := by
    rw [logb_mul hnh.ne' (by positivity), logb_pow, logb_pow, logb_self_eq_one (by norm_num)]
    push_cast; linarith [hx.1]
  have h2 : logb 10 ((2 : ℝ) ^ (m + k)) < logb 10 (((n + 1 : ℕ) : ℝ) * (10 : ℝ) ^ j) := by
    rw [logb_mul (by positivity) (by positivity), logb_pow, logb_pow, logb_self_eq_one (by norm_num)]
    rw [Nat.cast_add]; linarith [hx.2]
  have hdiv : 2 ^ (m + k) / 10 ^ j = n := Nat.div_eq_of_lt_le
    (by exact_mod_cast ((logb_lt_logb_iff (by norm_num) (by positivity) (by positivity)).mp h1).le)
    (by exact_mod_cast (logb_lt_logb_iff (by norm_num) (by positivity) (by positivity)).mp h2)
  refine ⟨m + k, ?_⟩
  have hdrop := digits_div (2 ^ (m + k)) j
  rw [hdiv] at hdrop
  simpa [digs, hn0, pow_ne_zero (m + k) (by decide : (2 : ℕ) ≠ 0), hdrop] using
    (List.drop_suffix j (Nat.digits 10 (2 ^ (m + k)))).isInfix
