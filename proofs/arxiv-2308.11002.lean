import OMAStatements.S_arxiv_2308_11002

/-!
# arXiv 2308.11002: A note on some polynomial-factorial diophantine equations

Proof of Theorem 1.1 of arXiv 2308.11002: for nonzero `b : ℤ`, positive integers
`A_1, ..., A_r` (`r > 0`), and `d > 0`, the equation

  `b * ∏ i, (n_i! * A_i ^ n_i) = x ^ d`

has only finitely many integer solutions when `r < d`, no solutions when `d ≤ r`, `b < 0`, and
`d` is even, and infinitely many integer solutions in all remaining cases.
-/

namespace OMA.S_arxiv_2308_11002

private lemma padicValNat_factorial_eq_div {p m : ℕ} [Fact p.Prime] (hm : m < 2 * p) :
    padicValNat p m.factorial = m / p := by
  by_cases hm0 : m = 0
  · subst hm0
    simp
  · have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hlt : m < p ^ 2 := by nlinarith
    have hlog : Nat.log p m < 2 := Nat.log_lt_of_lt_pow hm0 hlt
    rw [padicValNat_factorial hlog]
    simp

private lemma padicValNat_finset_prod {ι : Type*} [DecidableEq ι] {p : ℕ} [Fact p.Prime]
    (s : Finset ι) {f : ι → ℕ} (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValNat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat p (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      padicValNat.mul (hf a (Finset.mem_insert_self a t))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma bound_of_mem {r : ℕ} (hr : 0 < r) {b : ℤ} (hb : b ≠ 0) {A : Fin r → ℕ}
    (hA : ∀ i, 0 < A i) {d : ℕ} (hrd : r < d) {s : (Fin r → ℕ) × ℤ}
    (hs : s ∈ solutions r b A d) :
    ∀ i : Fin r, s.1 i < 2 * (max b.natAbs (Finset.univ.sup A) + 2) := by
  set M : ℕ := max b.natAbs (Finset.univ.sup A) + 2
  by_contra hnot
  push Not at hnot
  obtain ⟨i₁, hi₁⟩ := hnot
  set N : ℕ := Finset.univ.sup s.1
  have hMN : 2 * M ≤ N := le_trans hi₁ (Finset.le_sup (f := s.1) (Finset.mem_univ i₁))
  have hne_univ : (Finset.univ : Finset (Fin r)).Nonempty :=
    ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne_univ s.1
  have hhalf_ne : N / 2 ≠ 0 := by omega
  obtain ⟨p, hp, hlt_p, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul (N / 2) hhalf_ne
  have : Fact p.Prime := ⟨hp⟩
  have hp_le_N : p ≤ N := le_trans hp_le (by omega)
  have hN_lt_2p : N < 2 * p := by omega
  have hb_lt_p : b.natAbs < p := by
    have : b.natAbs < M := by omega
    omega
  have hA_lt_p : ∀ i, A i < p := by
    intro i
    have h1 : A i ≤ Finset.univ.sup A := Finset.le_sup (f := A) (Finset.mem_univ i)
    have h2 : Finset.univ.sup A < M := by omega
    omega
  have hnat : b.natAbs * ∏ i, ((s.1 i).factorial * A i ^ s.1 i) = s.2.natAbs ^ d := by
    have h1 := congrArg Int.natAbs hs
    simpa only [← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_prod, Int.natAbs_mul,
      Int.natAbs_natCast, Int.natAbs_pow] using h1
  have hb0 : b.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb
  have hterm0 : ∀ i ∈ (Finset.univ : Finset (Fin r)), (s.1 i).factorial * A i ^ s.1 i ≠ 0 :=
    fun i _ => mul_ne_zero (Nat.factorial_ne_zero _) (pow_ne_zero _ (Nat.ne_of_gt (hA i)))
  have hprod0 : ∏ i, ((s.1 i).factorial * A i ^ s.1 i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hterm0
  have hval := congrArg (padicValNat p) hnat
  rw [padicValNat.mul hb0 hprod0, padicValNat.pow s.2.natAbs d,
    padicValNat_finset_prod Finset.univ hterm0] at hval
  have hval_b : padicValNat p b.natAbs = 0 :=
    padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hb0) hb_lt_p)
  have hval_term : ∀ i : Fin r,
      padicValNat p ((s.1 i).factorial * A i ^ s.1 i) = s.1 i / p := by
    intro i
    rw [padicValNat.mul (Nat.factorial_ne_zero _) (pow_ne_zero _ (Nat.ne_of_gt (hA i))),
      padicValNat.pow (A i) (s.1 i)]
    have hval_A : padicValNat p (A i) = 0 :=
      padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (hA i) (hA_lt_p i))
    have hsi_lt : s.1 i < 2 * p :=
      lt_of_le_of_lt (Finset.le_sup (f := s.1) (Finset.mem_univ i)) hN_lt_2p
    rw [hval_A, mul_zero, add_zero, padicValNat_factorial_eq_div hsi_lt]
  simp_rw [hval_b, zero_add, hval_term] at hval
  have hsum_pos : 1 ≤ ∑ i : Fin r, s.1 i / p := by
    have h1 : 1 ≤ s.1 i₀ / p := by
      rw [← hi₀]
      exact (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa using hp_le_N)
    exact le_trans h1 (Finset.single_le_sum (f := fun i => s.1 i / p)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀))
  have hsum_le : ∑ i : Fin r, s.1 i / p ≤ r := by
    calc ∑ i : Fin r, s.1 i / p
        ≤ ∑ _i : Fin r, 1 := Finset.sum_le_sum (fun i _ => by
          have hsi_lt : s.1 i < 2 * p :=
            lt_of_le_of_lt (Finset.le_sup (f := s.1) (Finset.mem_univ i)) hN_lt_2p
          have hlt2 : s.1 i / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by linarith)
          omega)
      _ = r := by simp
  have hv_pos : 1 ≤ padicValNat p s.2.natAbs := by
    by_contra hv0
    have : padicValNat p s.2.natAbs = 0 := by omega
    rw [this, mul_zero] at hval
    omega
  have hd_le : d ≤ d * padicValNat p s.2.natAbs := Nat.le_mul_of_pos_right d hv_pos
  omega

private lemma finite_of_lt {r : ℕ} (hr : 0 < r) {b : ℤ} (hb : b ≠ 0) {A : Fin r → ℕ}
    (hA : ∀ i, 0 < A i) {d : ℕ} (hd : 0 < d) (hrd : r < d) :
    (solutions r b A d).Finite := by
  set M : ℕ := max b.natAbs (Finset.univ.sup A) + 2
  set B : ℕ := b.natAbs * ∏ i : Fin r, ((2 * M).factorial * A i ^ (2 * M))
  let S1 : Set (Fin r → ℕ) := Set.pi Set.univ (fun _ => Set.Iio (2 * M))
  let S2 : Set ℤ := Set.Icc (-(B : ℤ)) (B : ℤ)
  have hfin1 : S1.Finite := Set.Finite.pi (fun _ => Set.finite_lt_nat (2 * M))
  have hfin2 : S2.Finite := Set.finite_Icc (-(B : ℤ)) (B : ℤ)
  apply (hfin1.prod hfin2).subset
  intro s hs
  have hbound := bound_of_mem hr hb hA hrd hs
  refine ⟨fun i _ => hbound i, ?_⟩
  have hnat : b.natAbs * ∏ i, ((s.1 i).factorial * A i ^ s.1 i) = s.2.natAbs ^ d := by
    have h1 := congrArg Int.natAbs hs
    simpa only [← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_prod, Int.natAbs_mul,
      Int.natAbs_natCast, Int.natAbs_pow] using h1
  have hle_B : s.2.natAbs ≤ B := by
    calc s.2.natAbs
        ≤ s.2.natAbs ^ d := Nat.le_self_pow (Nat.ne_of_gt hd) _
      _ = b.natAbs * ∏ i, ((s.1 i).factorial * A i ^ s.1 i) := hnat.symm
      _ ≤ B := Nat.mul_le_mul_left _ (Finset.prod_le_prod' fun i _ =>
          Nat.mul_le_mul (Nat.factorial_le (le_of_lt (hbound i)))
            (Nat.pow_le_pow_right (hA i) (le_of_lt (hbound i))))
  have hle_int : (s.2.natAbs : ℤ) ≤ (B : ℤ) := Int.ofNat_le.mpr hle_B
  exact ⟨by omega, by omega⟩

private lemma empty_of_neg_even {r : ℕ} {b : ℤ} (hb : b < 0) {A : Fin r → ℕ}
    (hA : ∀ i, 0 < A i) {d : ℕ} (hd_even : Even d) :
    solutions r b A d = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro s hs
  have hprod_pos : (0 : ℤ) < ∏ i, ((s.1 i).factorial * A i ^ s.1 i : ℤ) :=
    Finset.prod_pos fun i _ =>
      mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
        (pow_pos (Nat.cast_pos.mpr (hA i)) _)
  have hlhs_neg : b * ∏ i, ((s.1 i).factorial * A i ^ s.1 i : ℤ) < 0 :=
    mul_neg_of_neg_of_pos hb hprod_pos
  have hrhs_nonneg : 0 ≤ s.2 ^ d := hd_even.pow_nonneg s.2
  linarith [hs.symm]

private lemma infinite_of_d_eq_one {r : ℕ} (hr : 0 < r) {b : ℤ} {A : Fin r → ℕ} :
    (solutions r b A 1).Infinite := by
  let f : ℕ → (Fin r → ℕ) × ℤ :=
    fun k => (fun _ => k, b * ∏ i, ((k.factorial * A i ^ k : ℤ)))
  apply Set.infinite_of_injective_forall_mem (f := f)
  · intro k₁ k₂ h
    have h1 := congrFun (congrArg Prod.fst h) ⟨0, hr⟩
    simpa [f] using h1
  · intro k
    simp [solutions, f]

private lemma card_filter_lt {r d : ℕ} (hdr : d ≤ r) :
    (Finset.univ.filter (fun i : Fin r => i.val < d - 1)).card = d - 1 := by
  have hbi : (Finset.univ.filter (fun i : Fin r => i.val < d - 1)).card =
      (Finset.univ : Finset (Fin (d - 1))).card := by
    refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h
      simpa [Fin.ext_iff] using h
    · intro j _
      exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
  simpa using hbi

private lemma infinite_of_two_le {r : ℕ} {b : ℤ} (hb : b ≠ 0) {A : Fin r → ℕ}
    (hA : ∀ i, 0 < A i) {d : ℕ} (hd2 : 2 ≤ d) (hdr : d ≤ r) (hnot : ¬ (b < 0 ∧ Even d)) :
    (solutions r b A d).Infinite := by
  let S : Finset (Fin r) := Finset.univ.filter (fun i : Fin r => i.val < d - 1)
  let T : Finset (Fin r) := Finset.univ.filter (fun i : Fin r => i.val < d)
  let i_last : Fin r := ⟨d - 1, by omega⟩
  have hScard : S.card = d - 1 := card_filter_lt hdr
  have hi_not_S : i_last ∉ S := by
    simp [S, i_last]
  have hT_eq : T = insert i_last S := by
    ext i
    simp only [T, S, i_last, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]
    omega
  set P : ℕ := ∏ i ∈ S, A i
  have hP_pos : 0 < P := Finset.prod_pos (fun i _ => hA i)
  have hb_pos : 0 < b.natAbs := Int.natAbs_pos.mpr hb
  let Q : ℕ → ℕ := fun k => d ^ (d - 1) * (k + 1) ^ d * b.natAbs ^ (d - 1) * P
  let N : ℕ → ℕ := fun k => d * Q k
  have hN_eq : ∀ k, N k = (d * (k + 1)) ^ d * b.natAbs ^ (d - 1) * P := by
    intro k
    have hd_pow : d * d ^ (d - 1) = d ^ d := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    dsimp only [N, Q]
    rw [mul_pow]
    calc d * (d ^ (d - 1) * (k + 1) ^ d * b.natAbs ^ (d - 1) * P)
        = (d * d ^ (d - 1)) * (k + 1) ^ d * b.natAbs ^ (d - 1) * P := by ring
      _ = d ^ d * (k + 1) ^ d * b.natAbs ^ (d - 1) * P := by rw [hd_pow]
  have hN_pos : ∀ k, 1 ≤ N k := by
    intro k
    rw [hN_eq]
    have h1 : 0 < (d * (k + 1)) ^ d := pow_pos (by positivity) _
    have h2 : 0 < b.natAbs ^ (d - 1) := pow_pos hb_pos _
    exact Nat.mul_pos (Nat.mul_pos h1 h2) hP_pos
  let n_seq : ℕ → Fin r → ℕ := fun k i =>
    if i.val < d - 1 then N k - 1 else if i.val = d - 1 then N k else 0
  let M_seq : ℕ → ℕ := fun k =>
    (N k - 1).factorial * b.natAbs * (d * (k + 1)) * P ^ (Q k) * (A i_last) ^ (Q k)
  let sgn : ℤ := if b < 0 then -1 else 1
  let f : ℕ → (Fin r → ℕ) × ℤ := fun k => (n_seq k, sgn * (M_seq k : ℤ))
  apply Set.infinite_of_injective_forall_mem (f := f)
  · intro k₁ k₂ h
    have hn := congrFun (congrArg Prod.fst h) i_last
    have hN12 : N k₁ = N k₂ := by
      simpa [f, n_seq, i_last] using hn
    rw [hN_eq k₁, hN_eq k₂] at hN12
    have hpos : 0 < b.natAbs ^ (d - 1) * P := Nat.mul_pos (pow_pos hb_pos _) hP_pos
    have hmul : (d * (k₁ + 1)) ^ d * (b.natAbs ^ (d - 1) * P) =
        (d * (k₂ + 1)) ^ d * (b.natAbs ^ (d - 1) * P) := by
      linarith
    have hpow : (d * (k₁ + 1)) ^ d = (d * (k₂ + 1)) ^ d := Nat.eq_of_mul_eq_mul_right hpos hmul
    have hdk : d * (k₁ + 1) = d * (k₂ + 1) := Nat.pow_left_injective (by omega) hpow
    have hk : k₁ + 1 = k₂ + 1 := Nat.eq_of_mul_eq_mul_left (by omega) hdk
    omega
  · intro k
    have hnat : b.natAbs * ∏ i : Fin r, ((n_seq k i).factorial * A i ^ (n_seq k i)) =
        (M_seq k) ^ d := by
      have hprod_T : ∏ i : Fin r, ((n_seq k i).factorial * A i ^ (n_seq k i)) =
          ∏ i ∈ T, ((n_seq k i).factorial * A i ^ (n_seq k i)) := by
        symm
        apply Finset.prod_subset (Finset.subset_univ T)
        intro i _ hiT
        have hge : ¬ i.val < d := by simpa [T] using hiT
        have h1 : ¬ i.val < d - 1 := by omega
        have h2 : i.val ≠ d - 1 := by omega
        simp [n_seq, h1, h2]
      rw [hprod_T, hT_eq, Finset.prod_insert hi_not_S]
      have hlast : n_seq k i_last = N k := by simp [n_seq, i_last]
      have hprod_S : ∏ i ∈ S, ((n_seq k i).factorial * A i ^ (n_seq k i)) =
          (N k - 1).factorial ^ (d - 1) * P ^ (N k - 1) := by
        have hrew : ∏ i ∈ S, ((n_seq k i).factorial * A i ^ (n_seq k i)) =
            ∏ i ∈ S, ((N k - 1).factorial * A i ^ (N k - 1)) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hilt : i.val < d - 1 := (Finset.mem_filter.mp hi).2
          simp [n_seq, hilt]
        rw [hrew, Finset.prod_mul_distrib, Finset.prod_const, hScard, ← Finset.prod_pow]
      rw [hlast, hprod_S]
      have hfac : (N k).factorial = N k * (N k - 1).factorial :=
        (Nat.mul_factorial_pred (Nat.ne_of_gt (hN_pos k))).symm
      have hfac_pow : (N k - 1).factorial * (N k - 1).factorial ^ (d - 1) =
          (N k - 1).factorial ^ d := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hb_pow : b.natAbs * b.natAbs ^ (d - 1) = b.natAbs ^ d := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hP_pow : P * P ^ (N k - 1) = (P ^ Q k) ^ d := by
        have h1 : P * P ^ (N k - 1) = P ^ (N k) := by
          rw [← pow_succ', Nat.sub_add_cancel (hN_pos k)]
        rw [h1, ← pow_mul, mul_comm (Q k) d]
      have hA_pow : (A i_last) ^ (N k) = ((A i_last) ^ Q k) ^ d := by
        rw [← pow_mul, mul_comm (Q k) d]
      have hmid : b.natAbs * N k * P ^ (N k - 1) =
          b.natAbs ^ d * (d * (k + 1)) ^ d * (P ^ Q k) ^ d := by
        calc b.natAbs * N k * P ^ (N k - 1)
            = b.natAbs * ((d * (k + 1)) ^ d * b.natAbs ^ (d - 1) * P) * P ^ (N k - 1) := by
                rw [hN_eq k]
          _ = (b.natAbs * b.natAbs ^ (d - 1)) * (d * (k + 1)) ^ d * (P * P ^ (N k - 1)) := by ring
          _ = b.natAbs ^ d * (d * (k + 1)) ^ d * (P ^ Q k) ^ d := by rw [hb_pow, hP_pow]
      rw [hfac]
      calc b.natAbs * (N k * (N k - 1).factorial * A i_last ^ N k *
              ((N k - 1).factorial ^ (d - 1) * P ^ (N k - 1)))
          = ((N k - 1).factorial * (N k - 1).factorial ^ (d - 1)) *
              (b.natAbs * N k * P ^ (N k - 1)) * A i_last ^ N k := by ring
        _ = (N k - 1).factorial ^ d *
              (b.natAbs ^ d * (d * (k + 1)) ^ d * (P ^ Q k) ^ d) *
              ((A i_last) ^ Q k) ^ d := by rw [hfac_pow, hmid, hA_pow]
        _ = (M_seq k) ^ d := by
              dsimp only [M_seq]
              simp only [mul_pow]
              ring
    have hint : (b.natAbs : ℤ) * ∏ i : Fin r, ((n_seq k i).factorial * A i ^ (n_seq k i) : ℤ) =
        (M_seq k : ℤ) ^ d := by
      have h1 := congrArg (Nat.cast (R := ℤ)) hnat
      simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_pow] using h1
    change b * ∏ i : Fin r, ((n_seq k i).factorial * A i ^ (n_seq k i) : ℤ) =
      (sgn * (M_seq k : ℤ)) ^ d
    rw [mul_pow]
    by_cases hneg : b < 0
    · have hodd : Odd d := Nat.not_even_iff_odd.mp fun he => hnot ⟨hneg, he⟩
      have hsgn : sgn = -1 := if_pos hneg
      have hpow_neg : (-1 : ℤ) ^ d = -1 := hodd.neg_one_pow
      have habs : (b.natAbs : ℤ) = -b := Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)
      rw [hsgn, hpow_neg]
      rw [habs] at hint
      linarith
    · have hsgn : sgn = 1 := if_neg hneg
      have habs : (b.natAbs : ℤ) = b := Int.natAbs_of_nonneg (not_lt.mp hneg)
      rw [hsgn, one_pow, one_mul]
      rw [habs] at hint
      exact hint

end OMA.S_arxiv_2308_11002

open OMA.S_arxiv_2308_11002 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2308_11002.main := by
  intro r hr b hb A hA d hd
  refine ⟨fun hrd => finite_of_lt hr hb hA hd hrd,
    fun _ hb_neg hd_even => empty_of_neg_even hb_neg hA hd_even,
    fun hdr hnot => ?_⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd) with rfl | hd2
  · exact infinite_of_d_eq_one hr
  · exact infinite_of_two_le hb hA hd2 hdr hnot
