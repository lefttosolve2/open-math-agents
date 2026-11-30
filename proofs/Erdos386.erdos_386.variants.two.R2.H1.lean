import OMAReductions.R_Erdos386_erdos_386_variants_two_R2

/-!
# Proof of `OMA.R_Erdos386_erdos_386_variants_two_R2.H1`

Identifies `n.choose 2 = n * (n - 1) / 2` (which exceeds `1` for `n ≥ 4`),
and shows that any squarefree integer `M > 1` whose prime divisors are precisely
the primes in `[a, b]` equals `∏ i ∈ Finset.Ico p q, Nat.nth Nat.Prime i`.
-/

private lemma prod_primeFactors_eq_of_squarefree_386b {M : ℕ} (hM : Squarefree M) :
    ∏ r ∈ M.primeFactors, r = M := by
  have hM0 : M ≠ 0 := hM.ne_zero
  have hfac := Nat.prod_factorization_pow_eq_self hM0
  rw [Finsupp.prod, Nat.support_factorization] at hfac
  calc
    ∏ r ∈ M.primeFactors, r = ∏ r ∈ M.primeFactors, r ^ M.factorization r := by
      refine Finset.prod_congr rfl fun r hr => ?_
      have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hrd : r ∣ M := Nat.dvd_of_mem_primeFactors hr
      have hpos : 0 < M.factorization r := Nat.Prime.factorization_pos_of_dvd hrp hM0 hrd
      have hle1 : M.factorization r ≤ 1 := by
        by_contra hgt
        have h2 : 2 ≤ M.factorization r := by omega
        have hdvd2 : r ^ 2 ∣ M :=
          (Nat.pow_dvd_pow r h2).trans (Nat.ordProj_dvd M r)
        have hsq : r * r ∣ M := by simpa [sq] using hdvd2
        exact hrp.ne_one (Nat.isUnit_iff.mp (hM r hsq))
      have heq1 : M.factorization r = 1 := by omega
      rw [heq1, pow_one]
    _ = M := hfac

theorem OMA.solution : OMA.R_Erdos386_erdos_386_variants_two_R2.H1 := by
  intro hH2
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨n, hn, hsq, a, b, hab⟩ := hH2 N
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
  refine ⟨n, hnN, by omega, ?_⟩
  rw [Nat.choose_two_right]
  set M := n * (n - 1) / 2
  have hM_gt1 : 1 < M := by
    have hmul : 12 ≤ n * (n - 1) := by
      have : 3 ≤ n - 1 := by omega
      exact Nat.mul_le_mul hn4 this
    have : 6 ≤ n * (n - 1) / 2 := (Nat.le_div_iff_mul_le (by norm_num)).mpr hmul
    omega
  have hne : M.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hM_gt1
  set rmin := M.primeFactors.min' hne
  set rmax := M.primeFactors.max' hne
  have hrmin_mem : rmin ∈ M.primeFactors := Finset.min'_mem _ hne
  have hrmax_mem : rmax ∈ M.primeFactors := Finset.max'_mem _ hne
  have hrmin_p : rmin.Prime := Nat.prime_of_mem_primeFactors hrmin_mem
  have hrmax_p : rmax.Prime := Nat.prime_of_mem_primeFactors hrmax_mem
  have hrmin_ab := (hab rmin hrmin_p).mp (Nat.dvd_of_mem_primeFactors hrmin_mem)
  have hrmax_ab := (hab rmax hrmax_p).mp (Nat.dvd_of_mem_primeFactors hrmax_mem)
  set p := Nat.count Nat.Prime rmin
  set q := Nat.count Nat.Prime rmax + 1
  have hmono : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hnth_p : Nat.nth Nat.Prime p = rmin := Nat.nth_count hrmin_p
  have hnth_q1 : Nat.nth Nat.Prime (Nat.count Nat.Prime rmax) = rmax := Nat.nth_count hrmax_p
  refine ⟨p, q, ?_⟩
  have himg : (Finset.Ico p q).image (Nat.nth Nat.Prime) = M.primeFactors := by
    ext r
    simp only [Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨i, ⟨hpi, hiq⟩, rfl⟩
      have hip : (Nat.nth Nat.Prime i).Prime :=
        Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
      have hlo : rmin ≤ Nat.nth Nat.Prime i := hnth_p ▸ hmono.monotone hpi
      have hhi : Nat.nth Nat.Prime i ≤ rmax :=
        hnth_q1 ▸ hmono.monotone (show i ≤ Nat.count Nat.Prime rmax by omega)
      have hdvd : Nat.nth Nat.Prime i ∣ M :=
        (hab _ hip).mpr ⟨le_trans hrmin_ab.1 hlo, le_trans hhi hrmax_ab.2⟩
      exact Nat.mem_primeFactors.mpr ⟨hip, hdvd, hsq.ne_zero⟩
    · intro hr
      have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
      refine ⟨Nat.count Nat.Prime r, ⟨?_, ?_⟩, Nat.nth_count hrp⟩
      · have hle : rmin ≤ r := Finset.min'_le _ _ hr
        by_contra hlt
        have hlt' : Nat.count Nat.Prime r < p := Nat.lt_of_not_ge hlt
        have := hmono hlt'
        rw [Nat.nth_count hrp, hnth_p] at this
        omega
      · have hle : r ≤ rmax := Finset.le_max' _ _ hr
        by_contra hge
        have hgt : Nat.count Nat.Prime rmax < Nat.count Nat.Prime r := by omega
        have := hmono hgt
        rw [Nat.nth_count hrp, hnth_q1] at this
        omega
  calc
    M = ∏ r ∈ M.primeFactors, r := (prod_primeFactors_eq_of_squarefree_386b hsq).symm
    _ = ∏ r ∈ (Finset.Ico p q).image (Nat.nth Nat.Prime), r := by rw [himg]
    _ = ∏ i ∈ Finset.Ico p q, Nat.nth Nat.Prime i :=
      Finset.prod_image (fun i _ j _ hij => hmono.injective hij)
