-- Credit: @Qwer2077
import OMAReductions.R_oeis_a006093_R2_H1_R1

open OMA.S_oeis_a006093 Finset

private lemma not_dvd_prod_of_forall {r : ℕ} (hr : r.Prime) {s : Finset ℕ} {f : ℕ → ℕ}
    (hf : ∀ x ∈ s, ¬ r ∣ f x) : ¬ r ∣ ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact fun h => hr.ne_one (Nat.dvd_one.mp h)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    intro hd
    rcases hr.dvd_mul.mp hd with h1 | h2
    · exact hf a (Finset.mem_insert_self a s) h1
    · exact ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)) h2

private lemma dvd_sum_of_forall {r : ℕ} {s : Finset ℕ} {f : ℕ → ℕ}
    (hf : ∀ x ∈ s, r ∣ f x) : r ∣ ∑ x ∈ s, f x :=
  Finset.dvd_sum hf

theorem OMA.solution : OMA.R_oeis_a006093_R2_H1_R1.H1 := by
  classical
  intro m i j s t hm _hi _hij hjs _hst a h ex
  rcases h with ⟨r, k, hr, hkU, hmax⟩
  have : Fact r.Prime := ⟨hr⟩
  have ha_prime : ∀ l, (Nat.nth Nat.Prime (l - 1)).Prime := fun l =>
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (l - 1)
  have ha_pos : ∀ l, 0 < a l := fun l => by
    have := (ha_prime l).two_le
    show 0 < Nat.nth Nat.Prime (l - 1) - 1
    omega
  have ha_cast : ∀ l, ((Nat.nth Nat.Prime (l - 1) : ℚ) + ((-1 : ℤ) : ℚ)) = (a l : ℚ) := fun l => by
    have h1 : 1 ≤ Nat.nth Nat.Prime (l - 1) := (ha_prime l).one_le
    simp only [a, Int.cast_neg, Int.cast_one, Nat.cast_sub h1, Nat.cast_one]
    ring
  let I := Icc i j
  let J := Icc s t
  let U := I ∪ J
  have hdisj : Disjoint I J := Finset.disjoint_left.mpr fun x h1 h2 => by
    simp only [I, J, Finset.mem_Icc] at h1 h2
    omega
  let v := padicValNat r (a k)
  let b : ℕ → ℕ := fun l => a l / r ^ padicValNat r (a l)
  have hab : ∀ l, a l = r ^ padicValNat r (a l) * b l := fun l =>
    (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
  have hb_ndvd : ∀ l, ¬ r ∣ b l := fun l hrb => by
    have hpow : r ^ (padicValNat r (a l) + 1) ∣ a l := by
      rw [pow_succ]
      conv_rhs => rw [hab l]
      exact Nat.mul_dvd_mul_left _ hrb
    exact pow_succ_padicValNat_not_dvd (ha_pos l).ne' hpow
  let B := ∏ l ∈ U, (b l) ^ m
  let M := r ^ (m * v) * B
  let c : ℕ → ℕ := fun l => M / (a l) ^ m
  have ham_dvd : ∀ l ∈ U, (a l) ^ m ∣ M := by
    intro l hl
    have hle : padicValNat r (a l) ≤ v := by
      by_cases hlk : l = k
      · subst hlk; exact le_rfl
      · exact (hmax l hl hlk).le
    have h1 : (a l) ^ m = r ^ (m * padicValNat r (a l)) * (b l) ^ m := by
      conv_lhs => rw [hab l]
      rw [mul_pow, ← pow_mul, mul_comm (padicValNat r (a l)) m]
    rw [h1]
    exact Nat.mul_dvd_mul
      (Nat.pow_dvd_pow r (Nat.mul_le_mul_left m hle))
      (Finset.dvd_prod_of_mem (fun x => (b x) ^ m) hl)
  have hterm : ∀ l ∈ U, (M : ℚ) * (1 / ((Nat.nth Nat.Prime (l - 1) : ℚ) + ((-1 : ℤ) : ℚ)) ^ m) =
      (c l : ℚ) := by
    intro l hl
    rw [ha_cast l]
    have hd := ham_dvd l hl
    have hne : ((a l : ℚ) ^ m) ≠ 0 := by have := ha_pos l; positivity
    have hmul : (c l) * (a l) ^ m = M := Nat.div_mul_cancel hd
    have hmulQ : (c l : ℚ) * (a l : ℚ) ^ m = (M : ℚ) := by exact_mod_cast hmul
    rw [mul_one_div, div_eq_iff hne]
    exact hmulQ.symm
  have hqeq : (∑ l ∈ I, (c l : ℚ)) = ∑ l ∈ J, (c l : ℚ) := by
    have hmul := congrArg (fun q : ℚ => (M : ℚ) * q) ex
    unfold intervalSum at hmul
    rw [Finset.mul_sum, Finset.mul_sum] at hmul
    rw [← Finset.sum_congr rfl (fun l hl => hterm l (Finset.mem_union_left J hl)),
        ← Finset.sum_congr rfl (fun l hl => hterm l (Finset.mem_union_right I hl))]
    exact hmul
  have hNeq : ∑ l ∈ I, c l = ∑ l ∈ J, c l := by exact_mod_cast hqeq
  have hr_dvd_ne : ∀ l ∈ U, l ≠ k → r ∣ c l := by
    intro l hl hlk
    have hlt : padicValNat r (a l) < v := hmax l hl hlk
    have hdiff : 1 ≤ m * v - m * padicValNat r (a l) := by
      have : m * padicValNat r (a l) + m ≤ m * v := by
        calc m * padicValNat r (a l) + m = m * (padicValNat r (a l) + 1) := by ring
          _ ≤ m * v := Nat.mul_le_mul_left m hlt
      omega
    have hdiv_r : r * (a l) ^ m ∣ M := by
      have h1 : r * (a l) ^ m = r ^ (m * padicValNat r (a l) + 1) * (b l) ^ m := by
        conv_lhs => rw [hab l]
        rw [mul_pow, ← pow_mul, mul_comm (padicValNat r (a l)) m, pow_succ']
        ring
      rw [h1]
      exact Nat.mul_dvd_mul
        (Nat.pow_dvd_pow r (by omega))
        (Finset.dvd_prod_of_mem (fun x => (b x) ^ m) hl)
    rcases hdiv_r with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have hpos : 0 < (a l) ^ m := Nat.pow_pos (ha_pos l)
    have : M = (r * q) * (a l) ^ m := by rw [hq]; ring
    exact Nat.div_eq_of_eq_mul_left hpos this
  have hck_eq : c k = ∏ l ∈ U.erase k, (b l) ^ m := by
    have hB : B = (b k) ^ m * ∏ l ∈ U.erase k, (b l) ^ m :=
      (Finset.mul_prod_erase U (fun l => (b l) ^ m) hkU).symm
    have h1 : (a k) ^ m = r ^ (m * v) * (b k) ^ m := by
      conv_lhs => rw [hab k]
      rw [mul_pow, ← pow_mul, mul_comm v m]
    have hM : M = (∏ l ∈ U.erase k, (b l) ^ m) * (a k) ^ m := by
      show r ^ (m * v) * B = _
      rw [hB, h1]; ring
    exact Nat.div_eq_of_eq_mul_left (Nat.pow_pos (ha_pos k)) hM
  have hck_ndvd : ¬ r ∣ c k := by
    rw [hck_eq]
    apply not_dvd_prod_of_forall hr
    intro l _ hpow
    exact hb_ndvd l (hr.dvd_of_dvd_pow hpow)
  rcases Finset.mem_union.mp hkU with hkI | hkJ
  · have hJ_dvd : r ∣ ∑ l ∈ J, c l :=
      dvd_sum_of_forall fun l hl =>
        hr_dvd_ne l (Finset.mem_union_right I hl) fun hlk =>
          (Finset.disjoint_left.mp hdisj hkI) (hlk ▸ hl)
    have hI_dvd : r ∣ ∑ l ∈ I.erase k, c l :=
      dvd_sum_of_forall fun l hl =>
        hr_dvd_ne l (Finset.mem_union_left J (Finset.mem_of_mem_erase hl)) (Finset.ne_of_mem_erase hl)
    have hsum : c k + ∑ l ∈ I.erase k, c l = ∑ l ∈ J, c l := by
      rw [Finset.add_sum_erase I c hkI, hNeq]
    exact hck_ndvd ((Nat.dvd_add_left hI_dvd).mp (hsum ▸ hJ_dvd))
  · have hI_dvd : r ∣ ∑ l ∈ I, c l :=
      dvd_sum_of_forall fun l hl =>
        hr_dvd_ne l (Finset.mem_union_left J hl) fun hlk =>
          (Finset.disjoint_right.mp hdisj hkJ) (hlk ▸ hl)
    have hJ_dvd : r ∣ ∑ l ∈ J.erase k, c l :=
      dvd_sum_of_forall fun l hl =>
        hr_dvd_ne l (Finset.mem_union_right I (Finset.mem_of_mem_erase hl)) (Finset.ne_of_mem_erase hl)
    have hsum : c k + ∑ l ∈ J.erase k, c l = ∑ l ∈ I, c l := by
      rw [Finset.add_sum_erase J c hkJ, ← hNeq]
    exact hck_ndvd ((Nat.dvd_add_left hJ_dvd).mp (hsum ▸ hI_dvd))
