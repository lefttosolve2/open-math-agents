import OMAStatements.S_mo_510477
open OMA.S_mo_510477
namespace DebtProof
private abbrev P (n : ℕ) := 2 ≤ n ∧ Even n.primeFactorsList.sum
private lemma sum_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : (a*b).primeFactorsList.sum = a.primeFactorsList.sum + b.primeFactorsList.sum := by
  simpa using (Nat.perm_primeFactorsList_mul ha hb).sum_eq
private lemma squareP (n : ℕ) (h : 2 ≤ n) : P (n*n) := by
  refine ⟨by nlinarith, ?_⟩
  rw [sum_mul (by omega) (by omega)]
  exact Even.add_self _
private lemma infP : (Set.ofPred P).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  exact ⟨(a+2)*(a+2), squareP _ (by omega), by nlinarith⟩
private def f (k : ℕ) := if Even (3*k+4).primeFactorsList.sum then 3*k+4 else 3*(3*k+4)
private lemma fP (k : ℕ) : P (f k) := by
  unfold f
  split_ifs with h
  · exact ⟨by omega,h⟩
  · refine ⟨by omega, ?_⟩
    rw [sum_mul (by decide) (by omega), Nat.primeFactorsList_prime (by decide : Nat.Prime 3)]
    simp only [List.sum_cons,List.sum_nil,add_zero]
    rw [Nat.even_iff] at *
    omega
private lemma linear (i : ℕ) : evenSopfr i < 9*i+13 := by
  apply Nat.nth_lt_of_lt_count (p := P)
  rw [Nat.count_eq_card_filter_range]
  have h := Finset.card_le_card_of_injOn (s := Finset.range (i+1)) (t := (Finset.range (9*i+13)).filter P) f (by
    intro a ha
    simp only [Finset.mem_coe, Finset.mem_range] at ha
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr ?_, fP a⟩
    unfold f
    split <;> omega) (by
    intro a _ b _ hab
    unfold f at hab
    split at hab <;> split at hab <;> omega)
  simpa using h
private lemma gapBound (i : ℕ) : gap i ≤ 2*(evenSopfr i).sqrt+1 := by
  let x := evenSopfr i
  let n := x.sqrt+1
  have hx : 2 ≤ x := (Nat.nth_mem_of_infinite infP i).1
  have hn : 2 ≤ n := by
    have : 1 ≤ x.sqrt := Nat.le_sqrt.mpr (by omega)
    dsimp [n]; omega
  have hs := Nat.nth_count (p := P) (squareP n hn)
  have hmono := Nat.nth_strictMono infP
  have hlt : i < Nat.count P (n*n) := hmono.lt_iff_lt.mp (by rw [hs]; exact Nat.lt_succ_sqrt x)
  have hle := hmono.monotone (Nat.succ_le_of_lt hlt)
  rw [hs] at hle
  change evenSopfr (i+1) ≤ n*n at hle
  change evenSopfr (i+1) - x ≤ _
  have hs' := Nat.sqrt_le x
  change evenSopfr (i+1) - x ≤ 2*x.sqrt+1
  dsimp [n] at hle
  have : evenSopfr (i+1) ≤ x + (2*x.sqrt+1) := by nlinarith
  omega
end DebtProof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_510477.main) := by
  rintro ⟨C,h⟩
  have bound (p : ℕ) : p.Prime → firstGap p ≤ C*p := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hp
      have pp := hp.two_le
      have hsup : ((Finset.range p).filter Nat.Prime).sup firstGap ≤ C*(p-1) := by
        apply Finset.sup_le
        intro q hq
        obtain ⟨hq,hprime⟩ := Finset.mem_filter.mp hq
        have lt := Finset.mem_range.mp hq
        exact (ih q lt hprime).trans (Nat.mul_le_mul_left _ (by omega))
      have hd := (h p hp).2
      unfold debt at hd
      have he : C*p = C*(p-1)+C := by conv_lhs => rw [show p = (p-1)+1 by omega, Nat.mul_add, Nat.mul_one]
      omega
  obtain ⟨p,hl,hp⟩ := Nat.exists_infinite_primes (100*(C+1))
  let i := firstGap p
  have hi : i ≤ C*p := bound p hp
  have hg : gap i = p := Nat.sInf_mem (s := {j | gap j = p}) (h p hp).1
  have h1 := DebtProof.gapBound i
  rw [hg] at h1
  have h2 := Nat.sqrt_le (evenSopfr i)
  have h3 := DebtProof.linear i
  have hh : p*p ≤ (2*(evenSopfr i).sqrt+1)*(2*(evenSopfr i).sqrt+1) := Nat.mul_self_le_mul_self h1
  nlinarith [Nat.mul_le_mul_right p hl, Nat.lt_succ_sqrt (evenSopfr i), Nat.le_mul_self (evenSopfr i).sqrt]
