import OMAStatements.S_mo_306841

namespace OMAProof_mo_306841

open ArithmeticFunction Finset

private lemma palindrome_symm {L : ℕ}
    (hpal : ∀ i < L, moebius (1 + i) = moebius (L - i)) :
    ∀ x : ℕ, 1 ≤ x → x < L + 1 → moebius x = moebius (L + 1 - x) := by
  intro x hx1 hx2
  have h := hpal (x - 1) (by omega)
  have h1 : 1 + (x - 1) = x := by omega
  have h2 : L - (x - 1) = L + 1 - x := by omega
  rw [h1, h2] at h
  exact h

private lemma elim_one_prime {N : ℕ}
    (hN : ∀ x, 1 ≤ x → x < N → moebius x = moebius (N - x))
    (h3 : 3 ≤ N) (hp : (N - 1).Prime) : False := by
  have h1 := hN 1 (by omega) (by omega)
  rw [moebius_apply_one, moebius_apply_prime hp] at h1
  omega

private lemma elim_sq {N x q : ℕ}
    (hN : ∀ x, 1 ≤ x → x < N → moebius x = moebius (N - x))
    (hx1 : 1 ≤ x) (hx2 : x < N) (hsf : Squarefree x)
    (hq : q.Prime) (hdvd : q * q ∣ N - x) : False := by
  have h1 := hN x hx1 hx2
  have hnz : moebius x ≠ 0 := moebius_ne_zero_iff_squarefree.mpr hsf
  have hnsf : ¬ Squarefree (N - x) := fun h => hq.ne_one (Nat.isUnit_iff.mp (h q hdvd))
  rw [moebius_eq_zero_of_not_squarefree hnsf] at h1
  exact hnz h1

private lemma elim_prime_mul {N p q : ℕ}
    (hN : ∀ x, 1 ≤ x → x < N → moebius x = moebius (N - x))
    (hp : p.Prime) (hpN : p < N) (hq : q.Prime) (hne : p ≠ q)
    (heq : N - p = p * q) : False := by
  have h1 := hN p hp.one_le hpN
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  rw [heq, moebius_apply_prime hp, isMultiplicative_moebius.map_mul_of_coprime hcop,
    moebius_apply_prime hp, moebius_apply_prime hq] at h1
  norm_num at h1

private lemma exists_prime_sq_dvd_of_not_squarefree {m : ℕ} (hm : 0 < m)
    (hnsf : ¬ Squarefree m) : ∃ q : ℕ, q.Prime ∧ q * q ∣ m := by
  unfold Squarefree at hnsf
  push Not at hnsf
  rcases hnsf with ⟨d, hdvd, hnu⟩
  have hd0 : d ≠ 0 := by
    intro h0
    subst h0
    simp at hdvd
    omega
  have hd1 : d ≠ 1 := by
    intro h1
    subst h1
    exact hnu isUnit_one
  rcases Nat.exists_prime_and_dvd hd1 with ⟨q, hq, hqd⟩
  exact ⟨q, hq, dvd_trans (mul_dvd_mul hqd hqd) hdvd⟩

private lemma card_filter_dvd_le {N p K q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q ≠ p)
    (hKN : p * p * K < N) :
    ((Finset.Icc 1 K).filter (fun k => q * q ∣ N - p * p * k)).card ≤ K / (q * q) + 1 := by
  set B := (Finset.Icc 1 K).filter (fun k => q * q ∣ N - p * p * k)
  let f : ℕ → ℕ := fun k => (k - 1) / (q * q)
  have hmaps : Set.MapsTo f (B : Set ℕ) (Finset.range (K / (q * q) + 1) : Set ℕ) := by
    intro k hk
    simp only [Finset.mem_coe, Finset.mem_range, B, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    have hle : k - 1 ≤ K := by omega
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hle)
  have hinj : Set.InjOn f (B : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ hfeq
    simp only [Finset.mem_coe, B, Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
    have hstep : ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ K →
        q * q ∣ N - p * p * a → q * q ∣ N - p * p * b →
        (a - 1) / (q * q) = (b - 1) / (q * q) → a = b := by
      intro a b ha1 hab hbK haD hbD hdiv
      have hpa : p * p * a ≤ N := by
        have : p * p * a ≤ p * p * K := Nat.mul_le_mul_left _ (le_trans hab hbK)
        omega
      have hpb : p * p * b ≤ N := by
        have : p * p * b ≤ p * p * K := Nat.mul_le_mul_left _ hbK
        omega
      have hmul : p * p * b = p * p * a + p * p * (b - a) := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hab]
      have hsub : (N - p * p * a) - (N - p * p * b) = p * p * (b - a) := by omega
      have hdvd_sub : q * q ∣ p * p * (b - a) := by
        rw [← hsub]
        exact Nat.dvd_sub haD hbD
      have hcop : Nat.Coprime (q * q) (p * p) :=
        ((Nat.coprime_primes hq hp).mpr hqp).mul_left
          ((Nat.coprime_primes hq hp).mpr hqp) |>.mul_right
          (((Nat.coprime_primes hq hp).mpr hqp).mul_left ((Nat.coprime_primes hq hp).mpr hqp))
      have hdvd_ba : q * q ∣ b - a := hcop.dvd_of_dvd_mul_left hdvd_sub
      have hqq_pos : 0 < q * q := Nat.mul_pos hq.pos hq.pos
      have hlt : b - a < q * q := by
        have hda := Nat.div_add_mod (a - 1) (q * q)
        have hdb := Nat.div_add_mod (b - 1) (q * q)
        have hmb := Nat.mod_lt (b - 1) hqq_pos
        rw [hdiv] at hda
        omega
      have hzero : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_ba hlt
      omega
    rcases le_total k₁ k₂ with hle | hle
    · exact hstep k₁ k₂ hk₁.1.1 hle hk₂.1.2 hk₁.2 hk₂.2 hfeq
    · exact (hstep k₂ k₁ hk₂.1.1 hle hk₁.1.2 hk₂.2 hk₁.2 hfeq.symm).symm
  calc
    B.card ≤ (Finset.range (K / (q * q) + 1)).card :=
      Finset.card_le_card_of_injOn f hmaps hinj
    _ = K / (q * q) + 1 := Finset.card_range _

private lemma card_primes_ge5_le (M : ℕ) :
    ((Finset.Icc 5 M).filter Nat.Prime).card ≤ M / 3 := by
  set S := (Finset.Icc 5 M).filter Nat.Prime
  let f : ℕ → ℕ := fun q => q / 3
  have hmaps : Set.MapsTo f (S : Set ℕ) (Finset.Icc 1 (M / 3) : Set ℕ) := by
    intro q hq
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Icc] at hq ⊢
    dsimp only [f]
    exact ⟨by omega, Nat.div_le_div_right hq.1.2⟩
  have hmod6 : ∀ q ∈ S, q % 6 = 1 ∨ q % 6 = 5 := by
    intro q hq
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hq
    have h2 : ¬ 2 ∣ q := by
      intro h
      rcases (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq.2).mp h with rfl
      omega
    have h3 : ¬ 3 ∣ q := by
      intro h
      rcases (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq.2).mp h with rfl
      omega
    omega
  have hinj : Set.InjOn f (S : Set ℕ) := by
    intro q₁ hq₁ q₂ hq₂ hfeq
    have hm1 := hmod6 q₁ hq₁
    have hm2 := hmod6 q₂ hq₂
    change q₁ / 3 = q₂ / 3 at hfeq
    omega
  calc
    S.card ≤ (Finset.Icc 1 (M / 3)).card := Finset.card_le_card_of_injOn f hmaps hinj
    _ = M / 3 := by simp

private lemma sum_inv_sq_odd_le (n : ℕ) :
    ∑ j ∈ Finset.range n, (1 : ℚ) / ((2 * (j + 2 : ℚ) + 1) ^ 2) ≤
      (1 : ℚ) / 6 - 1 / (2 * (2 * (n + 1 : ℚ) + 1)) := by
  induction n with
  | zero =>
    simp
    norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hstep : (1 : ℚ) / ((2 * ((k : ℚ) + 2) + 1) ^ 2) ≤
        1 / (2 * (2 * ((k : ℚ) + 1) + 1)) - 1 / (2 * (2 * ((k : ℚ) + 2) + 1)) := by
      have ha : (0 : ℚ) < 2 * ((k : ℚ) + 1) + 1 := by positivity
      have hb : (0 : ℚ) < 2 * ((k : ℚ) + 2) + 1 := by positivity
      rw [div_sub_div _ _ (by positivity) (by positivity)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hcast : ((k + 1 : ℕ) : ℚ) + 1 = (k : ℚ) + 2 := by push_cast; ring
    rw [hcast]
    linarith

private lemma sum_inv_sq_primes_ge5_le (M : ℕ) :
    ∑ q ∈ (Finset.Icc 5 M).filter Nat.Prime, (1 : ℚ) / ((q : ℚ) * q) ≤ 1 / 6 := by
  set S := (Finset.Icc 5 M).filter Nat.Prime
  have hodd : ∀ q ∈ S, q % 2 = 1 := by
    intro q hq
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hq
    have h2 : ¬ 2 ∣ q := by
      intro h
      rcases (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq.2).mp h with rfl
      omega
    omega
  let g : ℕ → ℕ := fun q => q / 2 - 2
  have hinj : ∀ q₁ ∈ S, ∀ q₂ ∈ S, g q₁ = g q₂ → q₁ = q₂ := by
    intro q₁ hq₁ q₂ hq₂ hgeq
    have h1 := hodd q₁ hq₁
    have h2 := hodd q₂ hq₂
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hq₁ hq₂
    dsimp only [g] at hgeq
    omega
  have hmaps : ∀ q ∈ S, g q ∈ Finset.range (M / 2 + 1) := by
    intro q hq
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hq
    simp only [Finset.mem_range, g]
    omega
  have hterm : ∀ q ∈ S, (1 : ℚ) / ((q : ℚ) * q) = 1 / ((2 * ((g q : ℚ) + 2) + 1) ^ 2) := by
    intro q hq
    have ho := hodd q hq
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hq
    have hqeq : q = 2 * (g q + 2) + 1 := by
      dsimp only [g]
      omega
    have hqrat : (q : ℚ) = 2 * ((g q : ℚ) + 2) + 1 := by
      exact_mod_cast hqeq
    rw [hqrat, sq]
  calc
    ∑ q ∈ S, (1 : ℚ) / ((q : ℚ) * q)
        = ∑ q ∈ S, (1 : ℚ) / ((2 * ((g q : ℚ) + 2) + 1) ^ 2) :=
      Finset.sum_congr rfl hterm
    _ = ∑ j ∈ S.image g, (1 : ℚ) / ((2 * ((j : ℚ) + 2) + 1) ^ 2) := by
      rw [Finset.sum_image (fun a ha b hb h => hinj a ha b hb h)]
    _ ≤ ∑ j ∈ Finset.range (M / 2 + 1), (1 : ℚ) / ((2 * ((j : ℚ) + 2) + 1) ^ 2) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        rcases Finset.mem_image.mp hj with ⟨q, hq, rfl⟩
        exact hmaps q hq
      · intro j _ _
        positivity
    _ ≤ 1 / 6 - 1 / (2 * (2 * (((M / 2 + 1 : ℕ) : ℚ) + 1) + 1)) :=
      sum_inv_sq_odd_le (M / 2 + 1)
    _ ≤ 1 / 6 := by
      have : (0 : ℚ) ≤ 1 / (2 * (2 * (((M / 2 + 1 : ℕ) : ℚ) + 1) + 1)) := by positivity
      linarith

private lemma covering_ineq {N p : ℕ}
    (hN : ∀ x, 1 ≤ x → x < N → moebius x = moebius (N - x))
    (hp : p.Prime) (hp2N : p * p < N) (hndvd : ¬ (p * p ∣ N)) :
    let K := (N - 1) / (p * p)
    let M := Nat.sqrt N
    let Q := (Finset.Icc 2 M).filter (fun q => q.Prime ∧ q ≠ p)
    (K : ℚ) ≤ (K : ℚ) * (∑ q ∈ Q, (1 : ℚ) / ((q : ℚ) * q)) + (Q.card : ℚ) := by
  intro K M Q
  have hKN : p * p * K < N := by
    have h1 : p * p * K ≤ N - 1 := Nat.mul_div_le (N - 1) (p * p)
    omega
  have hcover : Finset.Icc 1 K ⊆ Q.biUnion (fun q => (Finset.Icc 1 K).filter (fun k => q * q ∣ N - p * p * k)) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have hpk_pos : 1 ≤ p * p * k := by
      have hp1 : 1 ≤ p * p := Nat.mul_pos hp.pos hp.pos
      nlinarith
    have hpk_lt : p * p * k < N := by
      have : p * p * k ≤ p * p * K := Nat.mul_le_mul_left _ hk.2
      omega
    set m := N - p * p * k
    have hm1 : 1 ≤ m := by omega
    have hmN : m < N := by omega
    have hNsub : N - m = p * p * k := by omega
    have hμm : moebius m = 0 := by
      rw [hN m hm1 hmN, hNsub]
      apply moebius_eq_zero_of_not_squarefree
      intro hsf
      exact hp.ne_one (Nat.isUnit_iff.mp (hsf p ⟨k, rfl⟩))
    have hnsf : ¬ Squarefree m := by
      intro hsf
      exact moebius_ne_zero_iff_squarefree.mpr hsf hμm
    rcases exists_prime_sq_dvd_of_not_squarefree (by omega) hnsf with ⟨q, hq, hqqm⟩
    have hqp : q ≠ p := by
      intro heq
      rw [heq] at hqqm
      have hsum : m + p * p * k = N := by omega
      have hdvdN : p * p ∣ N := by
        rw [← hsum]
        exact dvd_add hqqm ⟨k, rfl⟩
      exact hndvd hdvdN
    have hqleM : q ≤ M := by
      have hqqle : q * q ≤ m := Nat.le_of_dvd (by omega) hqqm
      exact Nat.le_sqrt.mpr (by omega)
    rw [Finset.mem_biUnion]
    refine ⟨q, ?_, ?_⟩
    · simp only [Q, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hq.two_le, hqleM⟩, hq, hqp⟩
    · simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨hk, hqqm⟩
  have hcard_nat : K ≤ ∑ q ∈ Q, (K / (q * q) + 1) := by
    calc
      K = (Finset.Icc 1 K).card := by simp
      _ ≤ (Q.biUnion (fun q => (Finset.Icc 1 K).filter (fun k => q * q ∣ N - p * p * k))).card :=
        Finset.card_le_card hcover
      _ ≤ ∑ q ∈ Q, ((Finset.Icc 1 K).filter (fun k => q * q ∣ N - p * p * k)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ q ∈ Q, (K / (q * q) + 1) := by
        apply Finset.sum_le_sum
        intro q hq
        simp only [Q, Finset.mem_filter] at hq
        exact card_filter_dvd_le hp hq.2.1 hq.2.2 hKN
  have hcard_rat : (K : ℚ) ≤ ∑ q ∈ Q, ((K / (q * q) : ℕ) : ℚ) + (Q.card : ℚ) := by
    have h1 : (K : ℚ) ≤ ((∑ q ∈ Q, (K / (q * q) + 1) : ℕ) : ℚ) := by exact_mod_cast hcard_nat
    simpa [Finset.sum_add_distrib] using h1
  have hdiv_le : ∑ q ∈ Q, ((K / (q * q) : ℕ) : ℚ) ≤ (K : ℚ) * ∑ q ∈ Q, (1 : ℚ) / ((q : ℚ) * q) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    simp only [Q, Finset.mem_filter] at hq
    have hqq_pos : (0 : ℚ) < (q : ℚ) * q := by
      have : (0 : ℚ) < q := by exact_mod_cast hq.2.1.pos
      positivity
    rw [mul_one_div, le_div_iff₀ hqq_pos]
    have hnat : (K / (q * q)) * (q * q) ≤ K := Nat.div_mul_le_self K (q * q)
    exact_mod_cast hnat
  linarith

private lemma bound_p2 {N : ℕ}
    (hN : ∀ x, 1 ≤ x → x < N → moebius x = moebius (N - x))
    (h4N : 4 < N) (hndvd : ¬ (4 ∣ N)) :
    13 * ((N - 1) / 4) ≤ 6 * Nat.sqrt N + 18 := by
  set M := Nat.sqrt N
  set K := (N - 1) / 4
  set Q := (Finset.Icc 2 M).filter (fun q => q.Prime ∧ q ≠ 2)
  set Q5 := (Finset.Icc 5 M).filter Nat.Prime
  have hcov := covering_ineq hN Nat.prime_two h4N hndvd
  have hQsub : Q ⊆ insert 3 Q5 := by
    intro q hq
    simp only [Q, Q5, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc] at hq ⊢
    by_cases hq3 : q = 3
    · left; exact hq3
    · right
      have hq4 : q ≠ 4 := by intro h; subst h; exact (by decide : ¬ Nat.Prime 4) hq.2.1
      exact ⟨⟨by omega, hq.1.2⟩, hq.2.1⟩
  have hQcard : Q.card ≤ M / 3 + 1 := by
    calc
      Q.card ≤ (insert 3 Q5).card := Finset.card_le_card hQsub
      _ ≤ Q5.card + 1 := Finset.card_insert_le _ _
      _ ≤ M / 3 + 1 := Nat.add_le_add_right (card_primes_ge5_le M) 1
  have hQsum : ∑ q ∈ Q, (1 : ℚ) / ((q : ℚ) * q) ≤ 5 / 18 := by
    have h3not : 3 ∉ Q5 := by simp [Q5]
    calc
      ∑ q ∈ Q, (1 : ℚ) / ((q : ℚ) * q)
          ≤ ∑ q ∈ insert 3 Q5, (1 : ℚ) / ((q : ℚ) * q) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hQsub
        intro q _ _; positivity
      _ = (1 : ℚ) / (3 * 3) + ∑ q ∈ Q5, (1 : ℚ) / ((q : ℚ) * q) := by
        rw [Finset.sum_insert h3not]; norm_num
      _ ≤ 1 / 9 + 1 / 6 := by
        have := sum_inv_sq_primes_ge5_le M
        linarith
      _ = 5 / 18 := by norm_num
  have hK0 : (0 : ℚ) ≤ K := by positivity
  have h1 : (K : ℚ) ≤ (K : ℚ) * (5 / 18) + ((M / 3 + 1 : ℕ) : ℚ) := by
    have hmul : (K : ℚ) * ∑ q ∈ Q, (1 : ℚ) / ((q : ℚ) * q) ≤ (K : ℚ) * (5 / 18) :=
      mul_le_mul_of_nonneg_left hQsum hK0
    have hc : (Q.card : ℚ) ≤ ((M / 3 + 1 : ℕ) : ℚ) := by exact_mod_cast hQcard
    dsimp only [K, M, Q] at hcov ⊢
    linarith
  have hM3 : ((M / 3 : ℕ) : ℚ) ≤ (M : ℚ) / 3 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 3)]
    have : M / 3 * 3 ≤ M := Nat.div_mul_le_self M 3
    exact_mod_cast this
  have h2 : (13 : ℚ) * K ≤ 6 * M + 18 := by
    push_cast at h1
    linarith
  exact_mod_cast h2

private lemma bound_p3 {N : ℕ}
    (hN : ∀ x, 1 ≤ x → x < N → moebius x = moebius (N - x))
    (h9N : 9 < N) (hndvd : ¬ (9 ∣ N)) :
    7 * ((N - 1) / 9) ≤ 4 * Nat.sqrt N + 12 := by
  set M := Nat.sqrt N
  set K := (N - 1) / 9
  set Q := (Finset.Icc 2 M).filter (fun q => q.Prime ∧ q ≠ 3)
  set Q5 := (Finset.Icc 5 M).filter Nat.Prime
  have hcov := covering_ineq hN Nat.prime_three h9N hndvd
  have hQsub : Q ⊆ insert 2 Q5 := by
    intro q hq
    simp only [Q, Q5, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc] at hq ⊢
    by_cases hq2 : q = 2
    · left; exact hq2
    · right
      have hq4 : q ≠ 4 := by intro h; subst h; exact (by decide : ¬ Nat.Prime 4) hq.2.1
      exact ⟨⟨by omega, hq.1.2⟩, hq.2.1⟩
  have hQcard : Q.card ≤ M / 3 + 1 := by
    calc
      Q.card ≤ (insert 2 Q5).card := Finset.card_le_card hQsub
      _ ≤ Q5.card + 1 := Finset.card_insert_le _ _
      _ ≤ M / 3 + 1 := Nat.add_le_add_right (card_primes_ge5_le M) 1
  have hQsum : ∑ q ∈ Q, (1 : ℚ) / ((q : ℚ) * q) ≤ 5 / 12 := by
    have h2not : 2 ∉ Q5 := by simp [Q5]
    calc
      ∑ q ∈ Q, (1 : ℚ) / ((q : ℚ) * q)
          ≤ ∑ q ∈ insert 2 Q5, (1 : ℚ) / ((q : ℚ) * q) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hQsub
        intro q _ _; positivity
      _ = (1 : ℚ) / (2 * 2) + ∑ q ∈ Q5, (1 : ℚ) / ((q : ℚ) * q) := by
        rw [Finset.sum_insert h2not]; norm_num
      _ ≤ 1 / 4 + 1 / 6 := by
        have := sum_inv_sq_primes_ge5_le M
        linarith
      _ = 5 / 12 := by norm_num
  have hK0 : (0 : ℚ) ≤ K := by positivity
  have h1 : (K : ℚ) ≤ (K : ℚ) * (5 / 12) + ((M / 3 + 1 : ℕ) : ℚ) := by
    have hmul : (K : ℚ) * ∑ q ∈ Q, (1 : ℚ) / ((q : ℚ) * q) ≤ (K : ℚ) * (5 / 12) :=
      mul_le_mul_of_nonneg_left hQsum hK0
    have hc : (Q.card : ℚ) ≤ ((M / 3 + 1 : ℕ) : ℚ) := by exact_mod_cast hQcard
    dsimp only [K, M, Q] at hcov ⊢
    linarith
  have hM3 : ((M / 3 : ℕ) : ℚ) ≤ (M : ℚ) / 3 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 3)]
    have : M / 3 * 3 ≤ M := Nat.div_mul_le_self M 3
    exact_mod_cast this
  have h2 : (7 : ℚ) * K ≤ 4 * M + 12 := by
    push_cast at h1
    linarith
  exact_mod_cast h2

private lemma bound_gen {N p : ℕ}
    (hN : ∀ x, 1 ≤ x → x < N → moebius x = moebius (N - x))
    (hp : p.Prime) (hp2N : p * p < N) (hndvd : ¬ (p * p ∣ N)) :
    17 * ((N - 1) / (p * p)) ≤ 12 * Nat.sqrt N + 72 := by
  set M := Nat.sqrt N
  set K := (N - 1) / (p * p)
  set Q := (Finset.Icc 2 M).filter (fun q => q.Prime ∧ q ≠ p)
  set Q5 := (Finset.Icc 5 M).filter Nat.Prime
  have hcov := covering_ineq hN hp hp2N hndvd
  have hQsub : Q ⊆ insert 2 (insert 3 Q5) := by
    intro q hq
    simp only [Q, Q5, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc] at hq ⊢
    by_cases hq2 : q = 2
    · left; exact hq2
    · by_cases hq3 : q = 3
      · right; left; exact hq3
      · right; right
        have hq4 : q ≠ 4 := by intro h; subst h; exact (by decide : ¬ Nat.Prime 4) hq.2.1
        exact ⟨⟨by omega, hq.1.2⟩, hq.2.1⟩
  have hQcard : Q.card ≤ M / 3 + 2 := by
    calc
      Q.card ≤ (insert 2 (insert 3 Q5)).card := Finset.card_le_card hQsub
      _ ≤ (insert 3 Q5).card + 1 := Finset.card_insert_le _ _
      _ ≤ (Q5.card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ = Q5.card + 2 := by ring
      _ ≤ M / 3 + 2 := Nat.add_le_add_right (card_primes_ge5_le M) 2
  have hQsum : ∑ q ∈ Q, (1 : ℚ) / ((q : ℚ) * q) ≤ 19 / 36 := by
    have h2not : 2 ∉ insert 3 Q5 := by simp [Q5]
    have h3not : 3 ∉ Q5 := by simp [Q5]
    calc
      ∑ q ∈ Q, (1 : ℚ) / ((q : ℚ) * q)
          ≤ ∑ q ∈ insert 2 (insert 3 Q5), (1 : ℚ) / ((q : ℚ) * q) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hQsub
        intro q _ _; positivity
      _ = (1 : ℚ) / (2 * 2) + ((1 : ℚ) / (3 * 3) + ∑ q ∈ Q5, (1 : ℚ) / ((q : ℚ) * q)) := by
        rw [Finset.sum_insert h2not, Finset.sum_insert h3not]; norm_num
      _ ≤ 1 / 4 + (1 / 9 + 1 / 6) := by
        have := sum_inv_sq_primes_ge5_le M
        linarith
      _ = 19 / 36 := by norm_num
  have hK0 : (0 : ℚ) ≤ K := by positivity
  have h1 : (K : ℚ) ≤ (K : ℚ) * (19 / 36) + ((M / 3 + 2 : ℕ) : ℚ) := by
    have hmul : (K : ℚ) * ∑ q ∈ Q, (1 : ℚ) / ((q : ℚ) * q) ≤ (K : ℚ) * (19 / 36) :=
      mul_le_mul_of_nonneg_left hQsum hK0
    have hc : (Q.card : ℚ) ≤ ((M / 3 + 2 : ℕ) : ℚ) := by exact_mod_cast hQcard
    dsimp only [K, M, Q] at hcov ⊢
    linarith
  have hM3 : ((M / 3 : ℕ) : ℚ) ≤ (M : ℚ) / 3 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 3)]
    have : M / 3 * 3 ≤ M := Nat.div_mul_le_self M 3
    exact_mod_cast this
  have h2 : (17 : ℚ) * K ≤ 12 * M + 72 := by
    push_cast at h1
    linarith
  exact_mod_cast h2

private def primorialLt (p : ℕ) : ℕ :=
  ∏ q ∈ (Finset.range p).filter Nat.Prime, q

private lemma primorialLt_11 : primorialLt 11 = 210 := by
  decide

private lemma primorialLt_ge_210 {p : ℕ} (hp : 11 ≤ p) : 210 ≤ primorialLt p := by
  rw [← primorialLt_11]
  unfold primorialLt
  apply Finset.prod_le_prod_of_subset_of_one_le'
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_range] at hq ⊢
    exact ⟨by omega, hq.2⟩
  · intro q hq _
    simp only [Finset.mem_filter] at hq
    exact hq.2.one_le

private lemma sq_lt_primorialLt : ∀ p : ℕ, 11 ≤ p → p.Prime → p * p < primorialLt p := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp11 hp
    by_cases h11 : p = 11
    · subst h11; rw [primorialLt_11]; norm_num
    · have hp_gt : 11 < p := by omega
      set S := (Finset.range p).filter Nat.Prime
      have h11mem : 11 ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_range]
        exact ⟨hp_gt, by decide⟩
      have hSne : S.Nonempty := ⟨11, h11mem⟩
      set r := S.max' hSne
      have hr_mem : r ∈ S := Finset.max'_mem S hSne
      have hr_le_p : r < p := (Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1)
      have hr_prime : r.Prime := (Finset.mem_filter.mp hr_mem).2
      have hr11 : 11 ≤ r := Finset.le_max' S 11 h11mem
      have hih : r * r < primorialLt r := ih r hr_le_p hr11 hr_prime
      rcases Nat.exists_prime_lt_and_le_two_mul r hr_prime.ne_zero with ⟨q', hq'p, hrq', hq'2r⟩
      have hp_le_q' : p ≤ q' := by
        by_contra hlt
        push Not at hlt
        have hq'mem : q' ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_range]
          exact ⟨hlt, hq'p⟩
        have : q' ≤ r := Finset.le_max' S q' hq'mem
        omega
      have hp_le_2r : p ≤ 2 * r := le_trans hp_le_q' hq'2r
      have hprod_ge : r * primorialLt r ≤ primorialLt p := by
        unfold primorialLt
        have hsub : (Finset.range r).filter Nat.Prime ⊆ S.erase r := by
          intro q hq
          simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_range] at hq ⊢
          exact ⟨by omega, by omega, hq.2⟩
        have hmul : r * ∏ q ∈ S.erase r, q = ∏ q ∈ (Finset.range p).filter Nat.Prime, q :=
          Finset.mul_prod_erase ((Finset.range p).filter Nat.Prime) (fun q => q) hr_mem
        rw [← hmul]
        apply Nat.mul_le_mul_left r
        apply Finset.prod_le_prod_of_subset_of_one_le' hsub
        intro q hq _
        simp only [S, Finset.mem_erase, Finset.mem_filter] at hq
        exact hq.2.2.one_le
      nlinarith

private lemma prod_prime_sq_dvd {N : ℕ} (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime ∧ q * q ∣ N) :
    (∏ q ∈ S, (q * q)) ∣ N := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha' := hS a (Finset.mem_insert_self a s)
    have hs' : ∀ q ∈ s, q.Prime ∧ q * q ∣ N :=
      fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime (a * a) (∏ q ∈ s, (q * q)) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hne : a ≠ q := fun h => ha (h ▸ hq)
      have hc : Nat.Coprime a q := (Nat.coprime_primes ha'.1 (hs' q hq).1).mpr hne
      exact (hc.mul_left hc).mul_right (hc.mul_left hc)
    exact hcop.mul_dvd_of_dvd_of_dvd ha'.2 (ih hs')

private lemma primorialLt_sq_dvd {N p : ℕ}
    (hall : ∀ q : ℕ, q.Prime → q < p → q * q ∣ N) :
    primorialLt p * primorialLt p ∣ N := by
  unfold primorialLt
  rw [← Finset.prod_mul_distrib]
  apply prod_prime_sq_dvd
  intro q hq
  simp only [Finset.mem_filter, Finset.mem_range] at hq
  exact ⟨hq.2, hall q hq.2 hq.1⟩

private lemma no_small_le16 {N : ℕ}
    (hN : ∀ x, 1 ≤ x → x < N → moebius x = moebius (N - x)) (h3 : 3 ≤ N) (h16 : N ≤ 16) : False := by
  interval_cases N
  · exact elim_one_prime hN (by omega) (by norm_num)
  · exact elim_one_prime hN (by omega) (by norm_num)
  · exact elim_sq hN (by omega) (by omega) squarefree_one Nat.prime_two (by norm_num)
  · exact elim_one_prime hN (by omega) (by norm_num)
  · exact elim_sq hN (by omega) (by omega) Nat.prime_three.squarefree Nat.prime_two (by norm_num)
  · exact elim_one_prime hN (by omega) (by norm_num)
  · exact elim_sq hN (by omega) (by omega) squarefree_one Nat.prime_two (by norm_num)
  · exact elim_sq hN (by omega) (by omega) squarefree_one Nat.prime_three (by norm_num)
  · exact elim_sq hN (by omega) (by omega) Nat.prime_two.squarefree Nat.prime_three (by norm_num)
  · exact elim_one_prime hN (by omega) (by norm_num)
  · exact elim_sq hN (by omega) (by omega) squarefree_one Nat.prime_two (by norm_num)
  · exact elim_one_prime hN (by omega) (by norm_num)
  · exact elim_sq hN (by omega) (by omega) Nat.prime_three.squarefree Nat.prime_two (by norm_num)
  · exact elim_prime_mul (p := 2) (q := 7) hN Nat.prime_two (by omega) (by norm_num) (by omega) (by norm_num)

private lemma no_small_mul4 {N : ℕ}
    (hN : ∀ x, 1 ≤ x → x < N → moebius x = moebius (N - x))
    (h17 : 17 ≤ N) (h54 : N ≤ 54) (hd4 : 4 ∣ N) : False := by
  rcases hd4 with ⟨k, rfl⟩
  have hk1 : 5 ≤ k := by omega
  have hk2 : k ≤ 13 := by omega
  interval_cases k
  · exact elim_one_prime hN (by omega) (by norm_num)
  · exact elim_one_prime hN (by omega) (by norm_num)
  · exact elim_sq hN (by omega) (by omega) squarefree_one Nat.prime_three (by norm_num)
  · exact elim_one_prime hN (by omega) (by norm_num)
  · exact elim_prime_mul (p := 2) (q := 17) hN Nat.prime_two (by omega) (by norm_num) (by omega) (by norm_num)
  · exact elim_prime_mul (p := 2) (q := 19) hN Nat.prime_two (by omega) (by norm_num) (by omega) (by norm_num)
  · exact elim_one_prime hN (by omega) (by norm_num)
  · exact elim_one_prime hN (by omega) (by norm_num)
  · exact elim_sq hN (by omega) (by omega) Nat.prime_two.squarefree (by norm_num : Nat.Prime 5) (by norm_num)

private lemma no_small_mul36 {N : ℕ}
    (hN : ∀ x, 1 ≤ x → x < N → moebius x = moebius (N - x))
    (h55 : 55 ≤ N) (h500 : N ≤ 500) (hd36 : 36 ∣ N) : False := by
  rcases hd36 with ⟨k, rfl⟩
  have hk1 : 2 ≤ k := by omega
  have hk2 : k ≤ 13 := by omega
  interval_cases k
  · exact elim_one_prime hN (by omega) (by norm_num)
  · exact elim_one_prime hN (by omega) (by norm_num)
  · exact elim_prime_mul (p := 2) (q := 71) hN Nat.prime_two (by omega) (by norm_num) (by omega) (by norm_num)
  · exact elim_one_prime hN (by omega) (by norm_num)
  · exact elim_prime_mul (p := 2) (q := 107) hN Nat.prime_two (by omega) (by norm_num) (by omega) (by norm_num)
  · exact elim_one_prime hN (by omega) (by norm_num)
  · exact elim_sq hN (x := 13) (q := 5) (by omega) (by omega) (by norm_num : Nat.Prime 13).squarefree (by norm_num) (by norm_num)
  · exact elim_prime_mul (p := 3) (q := 107) hN Nat.prime_three (by omega) (by norm_num) (by omega) (by norm_num)
  · exact elim_one_prime hN (by omega) (by norm_num)
  · exact elim_prime_mul (p := 2) (q := 197) hN Nat.prime_two (by omega) (by norm_num) (by omega) (by norm_num)
  · exact elim_one_prime hN (by omega) (by norm_num)
  · exact elim_one_prime hN (by omega) (by norm_num)

private lemma absurd_p2 {N : ℕ}
    (hN : ∀ x, 1 ≤ x → x < N → moebius x = moebius (N - x))
    (h17 : 17 ≤ N) (hndvd : ¬ (4 ∣ N)) : False := by
  have hb := bound_p2 hN (by omega) hndvd
  obtain ⟨M, hMeq⟩ : ∃ M, M = Nat.sqrt N := ⟨_, rfl⟩
  have hMle : M * M ≤ N := hMeq ▸ Nat.sqrt_le N
  have hNlt : N < (M + 1) * (M + 1) := hMeq ▸ Nat.lt_succ_sqrt N
  have hM4 : 4 ≤ M := hMeq ▸ Nat.le_sqrt.mpr (by omega)
  rw [← hMeq] at hb
  by_cases hM5 : M = 4
  · rw [hM5] at hNlt hb
    omega
  · have hMge5 : 5 ≤ M := by omega
    have hdiv : 4 * ((N - 1) / 4) + 4 ≥ N := by omega
    nlinarith only [hb, hdiv, hMle, hMge5]

private lemma absurd_p3 {N : ℕ}
    (hN : ∀ x, 1 ≤ x → x < N → moebius x = moebius (N - x))
    (h55 : 55 ≤ N) (hndvd : ¬ (9 ∣ N)) : False := by
  have hb := bound_p3 hN (by omega) hndvd
  obtain ⟨M, hMeq⟩ : ∃ M, M = Nat.sqrt N := ⟨_, rfl⟩
  have hMle : M * M ≤ N := hMeq ▸ Nat.sqrt_le N
  have hNlt : N < (M + 1) * (M + 1) := hMeq ▸ Nat.lt_succ_sqrt N
  have hM7 : 7 ≤ M := hMeq ▸ Nat.le_sqrt.mpr (by omega)
  rw [← hMeq] at hb
  by_cases hM78 : M ≤ 8
  · interval_cases M <;> omega
  · have hMge9 : 9 ≤ M := by omega
    have hdiv : 9 * ((N - 1) / 9) + 9 ≥ N := by omega
    nlinarith only [hb, hdiv, hMle, hMge9]

private lemma absurd_p5 {N : ℕ}
    (hN : ∀ x, 1 ≤ x → x < N → moebius x = moebius (N - x))
    (h501 : 501 ≤ N) (hndvd : ¬ (5 * 5 ∣ N)) : False := by
  have hb : 17 * ((N - 1) / 25) ≤ 12 * Nat.sqrt N + 72 :=
    bound_gen hN (by norm_num : Nat.Prime 5) (by omega) hndvd
  obtain ⟨M, hMeq⟩ : ∃ M, M = Nat.sqrt N := ⟨_, rfl⟩
  have hMle : M * M ≤ N := hMeq ▸ Nat.sqrt_le N
  have hNlt : N < (M + 1) * (M + 1) := hMeq ▸ Nat.lt_succ_sqrt N
  have hM22 : 22 ≤ M := hMeq ▸ Nat.le_sqrt.mpr (by omega)
  rw [← hMeq] at hb
  by_cases hM23 : M ≤ 23
  · interval_cases M <;> omega
  · have hMge24 : 24 ≤ M := by omega
    have hdiv : 25 * ((N - 1) / 25) + 25 ≥ N := by omega
    nlinarith only [hb, hdiv, hMle, hMge24]

private lemma absurd_p7 {N : ℕ}
    (hN : ∀ x, 1 ≤ x → x < N → moebius x = moebius (N - x))
    (h1618 : 1618 ≤ N) (hndvd : ¬ (7 * 7 ∣ N)) : False := by
  have hb : 17 * ((N - 1) / 49) ≤ 12 * Nat.sqrt N + 72 :=
    bound_gen hN (by norm_num : Nat.Prime 7) (by omega) hndvd
  obtain ⟨M, hMeq⟩ : ∃ M, M = Nat.sqrt N := ⟨_, rfl⟩
  have hMle : M * M ≤ N := hMeq ▸ Nat.sqrt_le N
  have hNlt : N < (M + 1) * (M + 1) := hMeq ▸ Nat.lt_succ_sqrt N
  have hM40 : 40 ≤ M := hMeq ▸ Nat.le_sqrt.mpr (by omega)
  rw [← hMeq] at hb
  by_cases hM41 : M ≤ 41
  · interval_cases M <;> omega
  · have hMge42 : 42 ≤ M := by omega
    have hdiv : 49 * ((N - 1) / 49) + 49 ≥ N := by omega
    nlinarith only [hb, hdiv, hMle, hMge42]

private lemma absurd_p_ge11 {N p : ℕ} (h3 : 3 ≤ N)
    (hN : ∀ x, 1 ≤ x → x < N → moebius x = moebius (N - x))
    (hp : p.Prime) (hp11 : 11 ≤ p) (hndvd : ¬ (p * p ∣ N))
    (hmin : ∀ q : ℕ, q.Prime → q < p → q * q ∣ N) : False := by
  have hd_prim : primorialLt p * primorialLt p ∣ N := primorialLt_sq_dvd hmin
  have hprim_le_N : primorialLt p * primorialLt p ≤ N := Nat.le_of_dvd (by omega) hd_prim
  obtain ⟨M, hMeq⟩ : ∃ M, M = Nat.sqrt N := ⟨_, rfl⟩
  have hprim_le_M : primorialLt p ≤ M := hMeq ▸ Nat.le_sqrt.mpr hprim_le_N
  have hM210 : 210 ≤ M := le_trans (primorialLt_ge_210 hp11) hprim_le_M
  have hp2_lt_M : p * p < M := lt_of_lt_of_le (sq_lt_primorialLt p hp11 hp) hprim_le_M
  have hMle : M * M ≤ N := hMeq ▸ Nat.sqrt_le N
  have hp2N : p * p < N := by nlinarith only [hp2_lt_M, hM210, hMle]
  have hb := bound_gen hN hp hp2N hndvd
  rw [← hMeq] at hb
  have hdiv : (p * p) * ((N - 1) / (p * p)) + p * p ≥ N := by
    have hmod := Nat.mod_lt (N - 1) (Nat.mul_pos hp.pos hp.pos)
    have hdm := Nat.div_add_mod (N - 1) (p * p)
    omega
  nlinarith only [hb, hdiv, hMle, hp2_lt_M, hM210]

private lemma no_palindrome {N : ℕ} (h3 : 3 ≤ N)
    (hN : ∀ x, 1 ≤ x → x < N → moebius x = moebius (N - x)) : False := by
  have hex : ∃ p : ℕ, p.Prime ∧ ¬ (p * p ∣ N) := by
    rcases Nat.exists_infinite_primes (N + 1) with ⟨p, hple, hp⟩
    refine ⟨p, hp, ?_⟩
    intro hdvd
    have hle : p * p ≤ N := Nat.le_of_dvd (by omega) hdvd
    nlinarith only [hple, hle]
  classical
  obtain ⟨p, hp_eq⟩ : ∃ p, p = Nat.find hex := ⟨_, rfl⟩
  have hp : p.Prime := hp_eq ▸ (Nat.find_spec hex).1
  have hndvd : ¬ (p * p ∣ N) := hp_eq ▸ (Nat.find_spec hex).2
  have hmin : ∀ q : ℕ, q.Prime → q < p → q * q ∣ N := by
    intro q hq hqp
    by_contra hqndvd
    rw [hp_eq] at hqp
    exact Nat.find_min hex hqp ⟨hq, hqndvd⟩
  by_cases h16 : N ≤ 16
  · exact no_small_le16 hN h3 h16
  have h17 : 17 ≤ N := by omega
  have hpne2 : p ≠ 2 := fun h2 => absurd_p2 hN h17 (by rw [h2] at hndvd; exact hndvd)
  have hd4 : 4 ∣ N := hmin 2 Nat.prime_two (by have := hp.two_le; omega)
  by_cases h54 : N ≤ 54
  · exact no_small_mul4 hN h17 h54 hd4
  have h55 : 55 ≤ N := by omega
  have hpne3 : p ≠ 3 := fun h3p => absurd_p3 hN h55 (by rw [h3p] at hndvd; exact hndvd)
  have hd9 : 9 ∣ N := hmin 3 Nat.prime_three (by have := hp.two_le; omega)
  have hd36 : 36 ∣ N := (by norm_num : Nat.Coprime 4 9).mul_dvd_of_dvd_of_dvd hd4 hd9
  by_cases h500 : N ≤ 500
  · exact no_small_mul36 hN h55 h500 hd36
  have h501 : 501 ≤ N := by omega
  have hpne5 : p ≠ 5 := fun h5p => absurd_p5 hN h501 (h5p ▸ hndvd)
  have hd25 : 25 ∣ N := hmin 5 (by norm_num) (by
    have := hp.two_le
    have h4 : p ≠ 4 := fun h => (by norm_num : ¬ Nat.Prime 4) (h ▸ hp)
    omega)
  have hd900 : 900 ∣ N := (by norm_num : Nat.Coprime 36 25).mul_dvd_of_dvd_of_dvd hd36 hd25
  by_cases h1617 : N ≤ 1617
  · rcases hd900 with ⟨k, rfl⟩
    have hk : k = 1 := by omega
    subst hk
    exact elim_prime_mul (p := 2) (q := 449) hN Nat.prime_two (by omega) (by norm_num) (by omega) (by norm_num)
  have h1618 : 1618 ≤ N := by omega
  have hpne7 : p ≠ 7 := fun h7p => absurd_p7 hN h1618 (h7p ▸ hndvd)
  have hp11 : 11 ≤ p := by
    have h2 := hp.two_le
    have h4 : p ≠ 4 := fun h => (by norm_num : ¬ Nat.Prime 4) (h ▸ hp)
    have h6 : p ≠ 6 := fun h => (by norm_num : ¬ Nat.Prime 6) (h ▸ hp)
    have h8 : p ≠ 8 := fun h => (by norm_num : ¬ Nat.Prime 8) (h ▸ hp)
    have h9 : p ≠ 9 := fun h => (by norm_num : ¬ Nat.Prime 9) (h ▸ hp)
    have h10 : p ≠ 10 := fun h => (by norm_num : ¬ Nat.Prime 10) (h ▸ hp)
    omega
  exact absurd_p_ge11 h3 hN hp hp11 hndvd hmin

end OMAProof_mo_306841

theorem OMA.solution : type_of% @OMA.S_mo_306841.main := by
  intro L hL hpal
  exact OMAProof_mo_306841.no_palindrome (by omega) (OMAProof_mo_306841.palindrome_symm hpal)
