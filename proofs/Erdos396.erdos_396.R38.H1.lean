import OMAReductions.R_Erdos396_erdos_396_R38

-- Step Erdos396.erdos_396.R38.H1: hypothesis H1 of reduction Erdos396.erdos_396.R38
-- Credit: @ryanchard

namespace OMA.TickE396R38

lemma ds_step (p n : ℕ) (hp : 1 < p) :
    (p.digits n).sum = n % p + (p.digits (n / p)).sum := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; simp
  · rw [Nat.digits_def' hp hn, List.sum_cons]

lemma ds_split (p : ℕ) (hp : 1 < p) (q : ℕ) :
    ∀ r t : ℕ, t < p ^ r →
      (p.digits (p ^ r * q + t)).sum = (p.digits q).sum + (p.digits t).sum := by
  intro r
  induction r with
  | zero =>
    intro t ht
    have : t = 0 := by simpa using ht
    subst this; simp
  | succ r ih =>
    intro t ht
    have hp0 : 0 < p := by omega
    have e : p ^ (r + 1) * q + t = (p ^ r * q + t / p) * p + t % p := by
      have := Nat.div_add_mod t p
      rw [pow_succ]
      nlinarith
    have hm : (p ^ (r + 1) * q + t) % p = t % p := by
      rw [e, Nat.mul_comm, Nat.mul_add_mod]
      exact Nat.mod_mod_of_dvd t (dvd_refl p)
    have hd : (p ^ (r + 1) * q + t) / p = p ^ r * q + t / p := by
      rw [e, Nat.add_comm, Nat.add_mul_div_right _ _ hp0, Nat.div_eq_of_lt (Nat.mod_lt _ hp0)]
      simp
    have htp : t / p < p ^ r := by
      rw [Nat.div_lt_iff_lt_mul hp0, ← pow_succ]; exact ht
    rw [ds_step p _ hp, hm, hd, ih _ htp, ds_step p t hp]
    ring

lemma cb_val (p N : ℕ) (hp : p.Prime) :
    (p - 1) * (N.centralBinom).factorization p + (p.digits (2 * N)).sum
      = 2 * (p.digits N).sum := by
  have hF : Fact p.Prime := ⟨hp⟩
  have hfac := Nat.choose_mul_factorial_mul_factorial (show N ≤ 2 * N by omega)
  have e2 : 2 * N - N = N := by omega
  rw [e2, ← Nat.centralBinom_eq_two_mul_choose] at hfac
  have hC : N.centralBinom ≠ 0 := (Nat.centralBinom_pos N).ne'
  have hFn : N.factorial ≠ 0 := Nat.factorial_ne_zero N
  have hv : (N.centralBinom * N.factorial * N.factorial).factorization p =
      ((2 * N).factorial).factorization p := by rw [hfac]
  rw [Nat.factorization_mul (mul_ne_zero hC hFn) hFn, Nat.factorization_mul hC hFn] at hv
  simp only [Finsupp.coe_add, Pi.add_apply] at hv
  rw [Nat.factorization_def N.factorial hp, Nat.factorization_def (2 * N).factorial hp] at hv
  have a1 := sub_one_mul_padicValNat_factorial (p := p) N
  have a2 := sub_one_mul_padicValNat_factorial (p := p) (2 * N)
  have b1 := Nat.digit_sum_le p N
  have b2 := Nat.digit_sum_le p (2 * N)
  have hv' : (p - 1) * (N.centralBinom).factorization p + 2 * ((p - 1) * padicValNat p N.factorial)
      = (p - 1) * padicValNat p (2 * N).factorial := by
    rw [← hv]; ring
  rw [a1, a2] at hv'
  omega

lemma part1 (p r q t : ℕ) (hp : p.Prime) (ht : 2 * t < p ^ r) :
    ((p ^ r * q + t).centralBinom).factorization p =
      (q.centralBinom).factorization p + (t.centralBinom).factorization p := by
  have h1 : 1 < p := hp.one_lt
  have hN := cb_val p (p ^ r * q + t) hp
  have hq := cb_val p q hp
  have ht' := cb_val p t hp
  have e : 2 * (p ^ r * q + t) = p ^ r * (2 * q) + 2 * t := by ring
  rw [e, ds_split p h1 _ r _ ht, ds_split p h1 q r t (by omega)] at hN
  have : (p - 1) * ((p ^ r * q + t).centralBinom).factorization p =
      (p - 1) * ((q.centralBinom).factorization p + (t.centralBinom).factorization p) := by
    rw [mul_add]; omega
  exact Nat.eq_of_mul_eq_mul_left (by omega) this

end OMA.TickE396R38

open OMA.TickE396R38 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R38.H1 := by
  refine ⟨part1, ?_, ?_⟩
  · intro p r q hp
    have := part1 p r q 0 hp (by simpa using pow_pos hp.pos r)
    simpa using this
  · intro k n hkn h
    have hD : n.descFactorial (k + 1) ≠ 0 := by
      rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
    have hC : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
    rw [← Nat.factorization_le_iff_dvd hD hC, Finsupp.le_def]
    intro p
    by_cases hp : p.Prime
    swap
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _
    by_cases hdv : p ∣ n.descFactorial (k + 1)
    swap
    · rw [Nat.factorization_eq_zero_of_not_dvd hdv]; exact Nat.zero_le _
    rcases h p hp hdv with ⟨r, hr, hle⟩ | hle
    · have hsplit := part1 p r (n / p ^ r) (n % p ^ r) hp hr
      rw [Nat.div_add_mod] at hsplit
      omega
    · exact hle
