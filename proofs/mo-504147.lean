import OMAStatements.S_mo_504147

namespace Mo504147Aux

def rep (d : ℕ) : ℕ := ∑ i ∈ Finset.range d, 10 ^ i
def R (d k : ℕ) : ℕ := ∑ i ∈ Finset.range k, 10 ^ (d * i)

lemma rep_succ (d : ℕ) : rep (d + 1) = 1 + 10 * rep d := by
  unfold rep
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp [pow_succ, mul_comm, add_comm]

lemma rep_add (a b : ℕ) : rep (a + b) = rep a + 10 ^ a * rep b := by
  unfold rep
  rw [Finset.sum_range_add, Finset.mul_sum]
  simp [pow_add]

lemma rep_mul_R (d k : ℕ) : rep d * R d k = rep (d * k) := by
  induction k with
  | zero => simp [R, rep]
  | succ k ih =>
    rw [R, Finset.sum_range_succ, ← R, mul_add, ih, Nat.mul_succ, rep_add]
    ring

lemma digits_T (d : ℕ) : Nat.digits 10 (2 * rep d) = List.replicate d 2 := by
  induction d with
  | zero => simp [rep]
  | succ d ih =>
    rw [rep_succ, mul_add, mul_one, show 2 * (10 * rep d) = 10 * (2 * rep d) by ring,
      Nat.digits_add 10 (by norm_num) 2 _ (by norm_num) (Or.inl (by norm_num)), ih,
      List.replicate_succ]

def P (y : ℕ) : Prop := ∀ x ∈ Nat.digits 10 y, x ≤ 1

lemma P_pow (j y : ℕ) (hy : P y) : P (10 ^ j * y) := by
  induction j with
  | zero => simpa using hy
  | succ j ih =>
    by_cases h0 : 10 ^ j * y = 0
    · rw [pow_succ, mul_comm (10 ^ j) 10, mul_assoc, h0]; intro x hx; simp at hx
    · rw [pow_succ, mul_comm (10 ^ j) 10, mul_assoc]
      have := Nat.digits_add 10 (by norm_num) 0 (10 ^ j * y) (by norm_num) (Or.inr h0)
      rw [zero_add] at this
      intro x hx
      rw [this] at hx
      rcases List.mem_cons.mp hx with h | h
      · omega
      · exact ih x h

lemma P_R (d k : ℕ) (hd : 1 ≤ d) : P (R d k) := by
  induction k with
  | zero => intro x hx; simp [R] at hx
  | succ k ih =>
    have e : R d (k + 1) = 1 + 10 * (10 ^ (d - 1) * R d k) := by
      unfold R
      rw [Finset.sum_range_succ', Finset.mul_sum, Finset.mul_sum]
      simp only [mul_zero, pow_zero]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_assoc, ← pow_succ', ← pow_add]
      congr 1
      rw [Nat.mul_succ]; omega
    rw [e]
    intro x hx
    rw [Nat.digits_add 10 (by norm_num) 1 _ (by norm_num) (Or.inl (by norm_num))] at hx
    rcases List.mem_cons.mp hx with h | h
    · omega
    · exact P_pow _ _ ih x h

lemma T_ne_R (d d' k : ℕ) (hd : 1 ≤ d) (hd' : 1 ≤ d') : 2 * rep d ≠ R d' k := by
  intro h
  have h2 : 2 ∈ Nat.digits 10 (2 * rep d) := by
    rw [digits_T]; exact List.mem_replicate.mpr ⟨by omega, rfl⟩
  rw [h] at h2
  have := P_R d' k hd' 2 h2
  omega

lemma R_ge (d k : ℕ) (hk : 2 ≤ k) : 2 ≤ R d k := by
  have : R d 2 ≤ R d k := Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hk)
  have h2 : R d 2 = 1 + 10 ^ d := by simp [R, Finset.sum_range_succ]
  have : 1 ≤ 10 ^ d := Nat.one_le_pow _ _ (by norm_num)
  omega

lemma T_ge (d : ℕ) (hd : 1 ≤ d) : 2 ≤ 2 * rep d := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  rw [rep_succ]; omega

end Mo504147Aux

open Mo504147Aux in
theorem OMA.solution : type_of% @OMA.S_mo_504147.main := by
  intro N
  set n := 2 * N.factorial with hn
  refine ⟨2 * rep n, ?_⟩
  have hdvd : ∀ d ∈ Finset.Icc 1 N, d * (n / d) = n := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    exact Nat.mul_div_cancel' (dvd_mul_of_dvd_right (Nat.dvd_factorial hd.1 hd.2) 2)
  have hk : ∀ d ∈ Finset.Icc 1 N, 2 ≤ n / d := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    have h1 : d ∣ N.factorial := Nat.dvd_factorial hd.1 hd.2
    have h2 : d ≤ N.factorial := Nat.le_of_dvd (Nat.factorial_pos N) h1
    rw [hn, Nat.mul_div_assoc _ h1]
    have : 1 ≤ N.factorial / d := (Nat.one_le_div_iff hd.1).mpr h2
    omega
  have hdisj : ∀ d ∈ Finset.Icc 1 N,
      Disjoint (Nat.digits 10 (2 * rep d)).toFinset (Nat.digits 10 (R d (n / d))).toFinset := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [List.mem_toFinset, digits_T] at hx
    rw [List.mem_toFinset] at hx'
    have := P_R d _ hd.1 x hx'
    rw [(List.mem_replicate.mp hx).2] at this
    omega
  let f : ℕ → ℕ × ℕ := fun d =>
    if 2 * rep d ≤ R d (n / d) then (2 * rep d, R d (n / d)) else (R d (n / d), 2 * rep d)
  have hprod : ∀ d ∈ Finset.Icc 1 N, 2 * rep d * R d (n / d) = 2 * rep n := by
    intro d hd
    rw [mul_assoc, rep_mul_R, hdvd d hd]
  have hm0 : 2 * rep n ≠ 0 := by
    have : 1 ≤ N.factorial := Nat.factorial_pos N
    have := T_ge n (by omega); omega
  calc N = (Finset.Icc 1 N).card := by simp
    _ ≤ _ := by
      apply Finset.card_le_card_of_injOn f
      · intro d hd
        have hT := T_ge d (Finset.mem_Icc.mp hd).1
        have hR := R_ge d _ (hk d hd)
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, Nat.mem_divisorsAntidiagonal, f]
        split_ifs with h
        · exact ⟨⟨hprod d hd, hm0⟩, by omega, h, hdisj d hd⟩
        · exact ⟨⟨by rw [mul_comm]; exact hprod d hd, hm0⟩, by omega, by omega,
            (hdisj d hd).symm⟩
      · intro d hd d' hd' h
        have hd1 := (Finset.mem_Icc.mp hd).1
        have hd1' := (Finset.mem_Icc.mp hd').1
        have hTT : 2 * rep d = 2 * rep d' := by
          simp only [f] at h
          split_ifs at h with h1 h2 h2 <;> simp only [Prod.mk.injEq] at h
          · exact h.1
          · exact absurd h.1 (T_ne_R d d' _ hd1 hd1')
          · exact absurd h.2 (T_ne_R d d' _ hd1 hd1')
          · exact h.2
        have := congrArg List.length (congrArg (Nat.digits 10) hTT)
        rwa [digits_T, digits_T, List.length_replicate, List.length_replicate] at this

