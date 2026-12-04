import OMAReductions.R_oeis_a303821_R1

namespace SunRepresentations

private def trialProduct : ℕ := 1898143759076170969428526414110767793728175011895349373797246196996101911759765533248506853474785138972002542682916216702019230820297304827075914771733278062452780211579860725280286887880928321116599494314557440000000000000000000000000000000000

private theorem trialProduct_eq : trialProduct = Nat.factorial 141 := by decide +kernel

private def primeCheck (p : ℕ) : Bool :=
  decide (2 ≤ p) && (if p ≤ 141 then
    (List.range 10).all (fun i => p % (i + 2) != 0 || decide (p < (i + 2) ^ 2))
    else decide (p.gcd trialProduct = 1))

private theorem prime_of_check {p : ℕ} (hp : p ≤ 20000) (h : primeCheck p = true) :
    p.Prime := by
  obtain ⟨hlo, htrial⟩ := Bool.and_eq_true_iff.mp h
  refine Nat.prime_def_le_sqrt.mpr ⟨of_decide_eq_true hlo, ?_⟩
  intro d hd hdp hdvd
  have hsq := Nat.le_sqrt.mp hdp
  by_cases hs : p ≤ 141
  · rw [if_pos hs] at htrial
    have hlt : d < 12 := by
      by_contra! hbig
      have hp' := Nat.mul_le_mul hbig hbig
      omega
    have hi : d - 2 ∈ List.range 10 := List.mem_range.mpr (by omega)
    have ht := List.all_eq_true.mp htrial (d - 2) hi
    have he : d - 2 + 2 = d := by omega
    rw [he, Nat.mod_eq_zero_of_dvd hdvd] at ht
    have hk : p < d ^ 2 := by simpa using ht
    rw [pow_two] at hk
    omega
  · rw [if_neg hs] at htrial
    have hlt : d ≤ 141 := by
      by_contra! hbig
      have hp' := Nat.mul_le_mul (show 142 ≤ d by omega) (show 142 ≤ d by omega)
      omega
    have hfac : d ∣ trialProduct := by
      rw [trialProduct_eq]
      exact Nat.dvd_factorial (by omega) hlt
    have hone : p.gcd trialProduct = 1 := of_decide_eq_true htrial
    have he := Nat.dvd_one.mp (hone ▸ Nat.dvd_gcd hdvd hfac)
    omega

private def represented (n : ℕ) : Bool :=
  (List.range 4).any fun y =>
    (List.range 15).any fun x =>
      primeCheck (2 * n - (2 ^ x + 5 ^ y))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked : ((List.range 9999).all fun i => represented (i + 2)) = true := by
  decide +kernel

private theorem positive_of_representation {n p x y : ℕ} (hp : p.Prime)
    (h : p + 2 ^ x + 5 ^ y = 2 * n) : 0 < OMA.S_oeis_a303821.a n := by
  let S : Set (ℕ × ℕ × ℕ) :=
    {t | t.1.Prime ∧ t.1 + 2 ^ t.2.1 + 5 ^ t.2.2 = 2 * n}
  have hfin : S.Finite := by
    refine ((Set.finite_Iic (2 * n)).prod
      ((Set.finite_Iic (2 * n)).prod (Set.finite_Iic (2 * n)))).subset ?_
    rintro ⟨q, u, v⟩ ⟨_, hsum⟩
    change q + 2 ^ u + 5 ^ v = 2 * n at hsum
    change q ≤ 2 * n ∧ u ≤ 2 * n ∧ v ≤ 2 * n
    have hu : u < 2 ^ u := Nat.lt_pow_self (by decide)
    have hv : v < 5 ^ v := Nat.lt_pow_self (by decide)
    omega
  exact (Set.ncard_pos hfin).mpr ⟨(p, x, y), hp, h⟩

private theorem solution : OMA.R_oeis_a303821_R1.H1 := by
  intro n hlo hhi
  have hi : n - 2 ∈ List.range 9999 := List.mem_range.mpr (by omega)
  have hr := List.all_eq_true.mp checked (n - 2) hi
  rw [Nat.sub_add_cancel (by omega : 2 ≤ n)] at hr
  obtain ⟨y, _, hy⟩ := List.any_eq_true.mp hr
  obtain ⟨x, _, hx⟩ := List.any_eq_true.mp hy
  let p := 2 * n - (2 ^ x + 5 ^ y)
  have hp : p.Prime := prime_of_check
    ((Nat.sub_le _ _).trans (by omega : 2 * n ≤ 20000)) hx
  apply positive_of_representation (x := x) (y := y) hp
  have hpos : 2 ≤ p := hp.two_le
  change 2 * n - (2 ^ x + 5 ^ y) + 2 ^ x + 5 ^ y = 2 * n
  change 2 ≤ 2 * n - (2 ^ x + 5 ^ y) at hpos
  omega

end SunRepresentations

theorem OMA.solution : OMA.R_oeis_a303821_R1.H1 :=
  SunRepresentations.solution
