import FormalConjectures.OEIS.«159829»

-- Reduction OeisA159829.conjecture2.R2
-- Credit: @Zihanbubu
-- Möbius decomposition on a locally sifted prime diagonal.
namespace OMA.R_OeisA159829_conjecture2_R2

open ArithmeticFunction

/-- Small moduli. On arbitrarily large dyadic blocks the truncated
negative logarithmic Moebius weight has positive mean on the prime scale. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ ε : ℝ, 0 < ε ∧ ∀ B : ℕ, ∃ X : ℕ, B < X ∧
    let C := 2 * 3 ^ k
    let F := fun t : ℕ => C * t ^ k + 1
    let S := (Finset.Ioc X (2 * X)).filter fun t => t.Prime ∧ C + 1 < (F t).minFac
    Real.log X * (∑ t ∈ S, ∑ d ∈ (F t).divisors.filter (fun d => d ^ 4 ≤ X),
      (moebius d : ℝ) * Real.log d) < -(ε * X)

/-- Large moduli. Only an upper bound on the signed complementary sum is needed. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ X : ℕ, B < X →
    let C := 2 * 3 ^ k
    let F := fun t : ℕ => C * t ^ k + 1
    let S := (Finset.Ioc X (2 * X)).filter fun t => t.Prime ∧ C + 1 < (F t).minFac
    Real.log X * (∑ t ∈ S, ∑ d ∈ (F t).divisors.filter (fun d => ¬ d ^ 4 ≤ X),
      (moebius d : ℝ) * Real.log d) ≤ ε * X

lemma quotient_data (p j t : ℕ) (hp : 2 ≤ p) :
    ∃ s : ℕ, p ^ j = (p - 1) * s + 1 ∧
      (p ≡ 1 [MOD t] → s ≡ j [MOD t]) ∧ (2 ≤ j → p ≤ s) ∧ (1 ≤ j → 1 ≤ s) := by
  induction j with
  | zero => exact ⟨0, by simp, fun _ => Nat.ModEq.refl _, by omega, by omega⟩
  | succ j ih =>
    obtain ⟨s, hs, hm, _, hpos⟩ := ih
    refine ⟨p * s + 1, ?_, ?_, ?_, by omega⟩
    · rw [pow_succ, hs]
      have hp' : p - 1 + 1 = p := by omega
      nlinarith
    · intro h
      simpa using (h.mul (hm h)).add_right 1
    · intro h
      have := hpos (by omega)
      nlinarith

lemma absorbs {a t C k : ℕ} (ht : t.Prime) (ha : C < a) (hc : 0 < C)
    (hd : a ∣ C * t ^ k) : t ∣ a := by
  by_contra hn
  have hco := (ht.coprime_iff_not_dvd.mpr hn).symm.pow_right k
  exact (not_le.mpr ha) (Nat.le_of_dvd hc (hco.dvd_of_dvd_mul_right hd))

lemma no_higher {k t p j C : ℕ} (ht : t.Prime) (hp : p.Prime) (hc : 0 < C)
    (hct : C + 1 < t) (hkt : k < t) (hcp : C + 1 < p)
    (he : p ^ j = C * t ^ k + 1) (hj : 0 < j) : j = 1 := by
  obtain ⟨s, hs, hm, hl, _⟩ := quotient_data p j t hp.two_le
  have heq : C * t ^ k = (p - 1) * s := by omega
  have hdiv : t ∣ p - 1 := absorbs ht (by omega) hc (by rw [heq]; exact dvd_mul_right _ _)
  have hpt := Nat.le_of_dvd (show 0 < p - 1 by omega) hdiv
  have hjk : j ≤ k := by
    by_contra! h
    have hu := calc
      (C + 1) * t ^ k ≤ t * t ^ k := Nat.mul_le_mul_right _ hct.le
      _ = t ^ (k+1) := (pow_succ' _ _).symm
      _ < p ^ (k+1) := Nat.pow_lt_pow_left (by omega) (by omega)
      _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos h
    rw [add_mul, one_mul, he] at hu
    have : 0 < t ^ k := pow_pos ht.pos _
    omega
  by_contra h
  have hs' := hl (by omega)
  have hds : t ∣ s := absorbs ht (by omega) hc (by rw [heq]; exact dvd_mul_left _ _)
  have he1 : p ≡ 1 [MOD t] := (Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mpr hdiv |>.symm
  have hdj : t ∣ j := Nat.modEq_zero_iff_dvd.mp ((hm he1).symm.trans
    (Nat.modEq_zero_iff_dvd.mpr hds))
  have := Nat.le_of_dvd hj hdj
  omega

theorem main : H1 → H2 → type_of% @OeisA159829.conjecture2 := by
  intro h₁ h₂ k hk
  let C := 2 * 3 ^ k
  let F := fun t : ℕ => C * t ^ k + 1
  obtain ⟨ε, hε, hlow⟩ := h₁ k hk
  obtain ⟨B, hupp⟩ := h₂ k hk ε hε
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨X, hx, hl⟩ := hlow (B + C + k + b + 2)
  have hu := hupp X (by omega)
  let S := (Finset.Ioc X (2 * X)).filter fun t => t.Prime ∧ C + 1 < (F t).minFac
  have hneg : Real.log X * (∑ t ∈ S, ∑ d ∈ (F t).divisors, (moebius d : ℝ) * Real.log d) < 0 := by
    have split (t : ℕ) := Finset.sum_filter_add_sum_filter_not (F t).divisors
      (fun d => d ^ 4 ≤ X) (fun d => (moebius d : ℝ) * Real.log d)
    simp_rw [← split, Finset.sum_add_distrib, mul_add]
    exact (add_lt_add_of_lt_of_le hl hu).trans_eq (neg_add_cancel _)
  have hw : ∃ t ∈ S, IsPrimePow (F t) := by
    by_contra! h
    have hz : (∑ t ∈ S, ∑ d ∈ (F t).divisors, (moebius d : ℝ) * Real.log d) = 0 := by
      apply Finset.sum_eq_zero
      intro t ht
      change (∑ d ∈ (F t).divisors, (moebius d : ℝ) * ArithmeticFunction.log d) = 0
      rw [sum_moebius_mul_log_eq, vonMangoldt_eq_zero_iff.mpr (h t ht), neg_zero]
    rw [hz, mul_zero] at hneg
    exact lt_irrefl _ hneg
  obtain ⟨t, ht, hw⟩ := hw
  obtain ⟨htx, htp, hcut⟩ := Finset.mem_filter.mp ht
  have hxt := (Finset.mem_Ioc.mp htx).1
  obtain ⟨p,j,hp,hj,he⟩ := (isPrimePow_nat_iff _).mp hw
  have hd : p ∣ F t := he ▸ dvd_pow_self p hj.ne'
  have hcp := lt_of_lt_of_le hcut (Nat.minFac_le_of_dvd hp.two_le hd)
  have hc : 0 < C := by unfold C; positivity
  have hone := no_higher htp hp hc (by omega) (by omega) hcp he hj
  rw [hone, pow_one] at he
  refine ⟨p, ⟨3*t, 3*t, by omega, by omega, hp, ?_⟩, ?_⟩
  · rw [he, mul_pow]; unfold F C; ring
  · have hz := calc
      t = t ^ 1 := (pow_one _).symm
      _ ≤ t ^ k := Nat.pow_le_pow_right htp.pos (by omega)
      _ ≤ C * t ^ k := Nat.le_mul_of_pos_left _ hc
    unfold F at he
    omega

end OMA.R_OeisA159829_conjecture2_R2
