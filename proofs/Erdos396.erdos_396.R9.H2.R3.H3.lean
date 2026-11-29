import OMAReductions.R_Erdos396_erdos_396_R9_H2_R3
import Mathlib

open Finset

private lemma trailing_ones_popcount :
    ∀ L n : ℕ, 0 < n → 2 ^ L ∣ n + 1 → L ≤ (Nat.digits 2 n).sum := by
  intro L
  induction L with
  | zero => intro _ _ _; exact Nat.zero_le _
  | succ L ih =>
    intro n hn hdiv
    have h2 : 2 ∣ n + 1 := (Nat.pow_dvd_pow 2 (Nat.succ_pos L)).trans hdiv
    have hmod : n % 2 = 1 := by omega
    have hdig : (Nat.digits 2 n).sum = 1 + (Nat.digits 2 (n / 2)).sum := by
      rw [Nat.digits_def' (by omega) hn, List.sum_cons, hmod]
    rw [hdig]
    have hn1 : n + 1 = 2 * (n / 2 + 1) := by omega
    have hdiv' : 2 ^ L ∣ n / 2 + 1 := by
      rw [pow_succ', hn1] at hdiv
      exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).mp hdiv
    by_cases hq : n / 2 = 0
    · rw [hq] at hdiv'
      have hle1 : 2 ^ L ≤ 1 := Nat.le_of_dvd (by omega) hdiv'
      have hL0 : L = 0 := by
        by_contra hne
        have : 2 ≤ 2 ^ L := by
          calc 2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      omega
    · have hih := ih (n / 2) (by omega) hdiv'
      omega

private lemma padicValNat_factorial_eq_sum (p : ℕ) [Fact p.Prime] :
    ∀ m : ℕ, ∑ i ∈ Finset.range m, padicValNat p (i + 1) = padicValNat p m.factorial := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (by positivity) (Nat.factorial_ne_zero m), add_comm]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R9_H2_R3.H3 := by
  intro k B hB2 hkB
  let P := ∏ q ∈ (Finset.range (B + 1)).filter Nat.Prime, q
  let M := (k + 1).factorial * P
  have h2mem : 2 ∈ (Finset.range (B + 1)).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
  have hPpos : 0 < P := Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).2.pos
  have hP2 : 2 ≤ P := Nat.le_of_dvd hPpos (Finset.dvd_prod_of_mem _ h2mem)
  have hMlt : k + 1 < M := by
    have h1 := Nat.mul_le_mul (Nat.self_le_factorial (k + 1)) hP2
    dsimp [M]
    omega
  refine ⟨hMlt, ?_, ?_⟩
  · intro p hp hpdvd
    rcases hp.dvd_mul.mp hpdvd with hfac | hprim
    · exact (hp.dvd_factorial.mp hfac).trans (by omega)
    · obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hprim
      have hq_info := Finset.mem_filter.mp hq
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_info.2).mp hpq
      have hq_le : q ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq_info.1)
      omega
  · intro t
    let n := M * (t + 1) - 1
    have hMpos : 0 < M * (t + 1) := Nat.mul_pos (by omega) (Nat.succ_pos t)
    have hn1 : n + 1 = M * (t + 1) := by dsimp [n]; omega
    have hkn : k < n := by
      have h1 : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
      dsimp [n]
      omega
    have hMdiv : M ∣ n + 1 := by rw [hn1]; exact dvd_mul_right M (t + 1)
    constructor
    · haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have h2pow : 2 ^ (padicValNat 2 (k + 1).factorial + 1) ∣ n + 1 := by
        rw [pow_succ]
        exact (Nat.mul_dvd_mul pow_padicValNat_dvd (Finset.dvd_prod_of_mem _ h2mem)).trans hMdiv
      have hsum : ∑ i ∈ Finset.range (k + 1), padicValNat 2 (n - i) =
          padicValNat 2 (k + 1).factorial := by
        rw [← padicValNat_factorial_eq_sum 2 (k + 1)]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hi_ne : i + 1 ≠ 0 := by omega
        have hni_ne : n - i ≠ 0 := by omega
        set v := padicValNat 2 (i + 1)
        have hv_le : v ≤ padicValNat 2 (k + 1).factorial :=
          (padicValNat_dvd_iff_le (Nat.factorial_ne_zero (k + 1))).mp
            (pow_padicValNat_dvd.trans (Nat.dvd_factorial (by omega) (by omega)))
        have hps : 2 ^ (v + 1) ∣ n + 1 :=
          (Nat.pow_dvd_pow 2 (by omega : v + 1 ≤ padicValNat 2 (k + 1).factorial + 1)).trans h2pow
        have hpi : 2 ^ v ∣ i + 1 := pow_padicValNat_dvd
        have hpi_not : ¬ 2 ^ (v + 1) ∣ i + 1 := by
          rw [padicValNat_dvd_iff_le hi_ne]; omega
        have hsplit : (n - i) + (i + 1) = n + 1 := by omega
        have hpni : 2 ^ v ∣ n - i := by
          have hsum' : 2 ^ v ∣ (n - i) + (i + 1) := by
            rw [hsplit]; exact (Nat.pow_dvd_pow 2 (Nat.le_succ v)).trans hps
          exact (Nat.dvd_add_iff_left hpi).2 hsum'
        have hpni_not : ¬ 2 ^ (v + 1) ∣ n - i := by
          intro h
          apply hpi_not
          rw [← hsplit] at hps
          exact (Nat.dvd_add_iff_right h).2 hps
        have hlow := (padicValNat_dvd_iff_le hni_ne).mp hpni
        have hup : ¬ v + 1 ≤ padicValNat 2 (n - i) := fun h =>
          hpni_not ((padicValNat_dvd_iff_le hni_ne).mpr h)
        omega
      change ∑ i ∈ Finset.range (k + 1), padicValNat 2 (n - i) ≤ (Nat.digits 2 n).sum
      rw [hsum]
      have hpop := trailing_ones_popcount (padicValNat 2 (k + 1).factorial + 1) n (by omega) h2pow
      omega
    · intro p hp _ hpB
      set F := (k + 1).factorial.factorization p
      have hpowFact : p ^ F ∣ (k + 1).factorial :=
        (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).2 le_rfl
      have hp_prim : p ∣ P :=
        Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)
      have hstable : p ^ (F + 1) ∣ n + 1 := by
        rw [pow_succ]
        exact (Nat.mul_dvd_mul hpowFact hp_prim).trans hMdiv
      have hwin : (Nat.descFactorial n (k + 1)).factorization p = F := by
        rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply (fun i hi => by
            have := Finset.mem_range.mp hi; omega)]
        have hfac_prod : (k + 1).factorial = ∏ i ∈ Finset.range (k + 1), (i + 1) :=
          Nat.factorial_eq_prod_range_add_one (k + 1)
        change ∑ i ∈ Finset.range (k + 1), (n - i).factorization p = (k + 1).factorial.factorization p
        rw [hfac_prod, Nat.factorization_prod_apply (fun i _ => by omega)]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hni_ne : n - i ≠ 0 := by omega
        have hi_ne : i + 1 ≠ 0 := by omega
        set v := (i + 1).factorization p
        have hv_le : v ≤ F :=
          Nat.factorization_le_factorization_of_dvd_right (Nat.dvd_factorial (by omega) (by omega))
            hi_ne (Nat.factorial_ne_zero _)
        have hps : p ^ (v + 1) ∣ n + 1 := (Nat.pow_dvd_pow p (by omega)).trans hstable
        have hpi : p ^ v ∣ i + 1 := (hp.pow_dvd_iff_le_factorization hi_ne).2 le_rfl
        have hpi_not : ¬ p ^ (v + 1) ∣ i + 1 := by
          rw [hp.pow_dvd_iff_le_factorization hi_ne]; omega
        have hsplit : (n - i) + (i + 1) = n + 1 := by omega
        have hpni : p ^ v ∣ n - i := by
          have hsum' : p ^ v ∣ (n - i) + (i + 1) := by
            rw [hsplit]; exact (Nat.pow_dvd_pow p (Nat.le_succ v)).trans hps
          exact (Nat.dvd_add_iff_left hpi).2 hsum'
        have hpni_not : ¬ p ^ (v + 1) ∣ n - i := by
          intro h
          apply hpi_not
          rw [← hsplit] at hps
          exact (Nat.dvd_add_iff_right h).2 hps
        have hlow := (hp.pow_dvd_iff_le_factorization hni_ne).1 hpni
        have hup : ¬ v + 1 ≤ (n - i).factorization p := fun h =>
          hpni_not ((hp.pow_dvd_iff_le_factorization hni_ne).2 h)
        omega
      change (Nat.descFactorial n (k + 1)).factorization p ≤ (Nat.centralBinom n).factorization p
      rw [hwin]
      have hsup : p ^ F ∣ Nat.centralBinom n :=
        ((Nat.pow_dvd_pow p (Nat.le_succ F)).trans hstable).trans (Nat.succ_dvd_centralBinom n)
      exact (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_pos n).ne').1 hsup
