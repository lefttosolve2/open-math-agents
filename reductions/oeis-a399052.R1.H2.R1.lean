import OMAReductions.R_oeis_a399052_R1

/-!
# Two prime-factor estimates for odd primorials
Credit: @ksepehr

Take all positive even offsets c below p² coprime to the odd primorial M.
The product S of the integers M+c splits as A B R, where
* A counts prime factors up to the square root with their multiplicities,
* B counts proper prime factors above it (at most one per integer),
* R is the product of the primes among the integers M+c.

The hypotheses on A and B concern complementary factor ranges. The factor
p raised to the number of offsets provides enough saving for a quantitative
conclusion: at least one in every 2n offsets, on average, gives a prime.
No distribution statement about primes in short intervals is assumed in
the product identity. The two estimates themselves remain open.
-/

namespace OMA.R_oeis_a399052_R1_H2_R1
open Finset OMA.S_oeis_a399052

/-- The next sixty indices, amenable to deterministic primality certificates. -/
def H1 : Prop := ∀ n : ℕ, 41 ≤ n → n ≤ 100 →
    ∃ c, Admissible n c ∧ c < prime n ^ 2

/-- Upper bound on the geometric mean of the small-prime parts. -/
def H2 : Prop := ∀ n : ℕ, 100 < n →
    let p := prime n
    let M := oddPrimorial n
    let C := (Ico 2 (p^2)).filter fun c => Even c ∧ Nat.Coprime c M
    (∏ c ∈ C, ((M+c).primeFactorsList.filter
      (fun r => decide (r^2 ≤ M+c))).prod)^4*p^C.card ≤ (∏ c ∈ C, (M+c))^2

/-- Upper bound on the large prime factors with a nontrivial cofactor. -/
def H3 : Prop := ∀ n : ℕ, 100 < n →
    let p := prime n
    let M := oddPrimorial n
    let C := (Ico 2 (p^2)).filter fun c => Even c ∧ Nat.Coprime c M
    (∏ c ∈ C, ((M+c).primeFactorsList.filter
      (fun r => decide (M+c < r^2 ∧ r < M+c))).prod)^4*p^C.card ≤ (∏ c ∈ C, (M+c))^2

section Estimates

private lemma size {n : ℕ} (hn : 3 ≤ n) :
    2 < prime n ∧ Nat.Coprime 2 (oddPrimorial n) ∧
      ∀ c : ℕ, c < prime n ^ 2 → oddPrimorial n + c ≤ prime n ^ n := by
  let p := prime n
  have hp : p.Prime := Nat.prime_nth_prime _
  have hp' : 2 < p := by
    have h : n - 1 + 2 ≤ p := Nat.add_two_le_nth_prime _
    omega
  have hd : 2 ∣ primorial p := Nat.prime_two.dvd_primorial_iff.mpr hp'.le
  have he : primorial p = 2*oddPrimorial n := (Nat.mul_div_cancel' hd).symm
  refine ⟨hp',Nat.coprime_two_left.mpr ?_,?_⟩
  · rw [Nat.odd_iff]
    by_contra h
    have hs : 2*2 ∣ primorial p := by omega
    have hu : IsUnit (2:ℕ) := squarefree_primorial p _ hs
    simp at hu
  · intro c hc
    have hcount : (Nat.primesLE p).card = n := by
      rw [Nat.primesLE_card_eq_primeCounting,Nat.primeCounting,Nat.primeCounting',
        Nat.count_succ,if_pos hp]
      have h' : Nat.count Nat.Prime p = n-1 := Nat.primeCounting'_nth_eq _
      omega
    have hbd : primorial p ≤ p ^ n := by
      rw [primorial_eq_prod_primesLE]
      calc
        _ ≤ ∏ _ ∈ Nat.primesLE p, p :=
          Finset.prod_le_prod' fun _ h => Nat.le_of_mem_primesLE h
        _ = _ := by rw [prod_const,hcount]
    have hsq : 2*p^2 ≤ p^n := by
      calc
        _ ≤ p*p^2 := Nat.mul_le_mul_right _ hp'.le
        _ = p^3 := by ring
        _ ≤ _ := Nat.pow_le_pow_right hp.pos hn
    change c < p^2 at hc
    change oddPrimorial n + c ≤ p^n
    omega

/-- Split a composite into its small-prime part and its remaining prime,
    or account for the whole number if it is prime. -/
private lemma split (t : ℕ) (ht : 1 < t) :
    ((t.primeFactorsList.filter (fun r => decide (r^2 ≤ t))).prod *
      (t.primeFactorsList.filter (fun r => decide (t < r^2 ∧ r < t))).prod) *
      (if t.Prime then t else 1) = t := by
  by_cases hp : t.Prime
  · rw [if_pos hp,Nat.primeFactorsList_prime hp]
    have h : ¬ t^2 ≤ t := by nlinarith
    simp [h]
  rw [if_neg hp,mul_one]
  have hall (r : ℕ) (hr : r ∈ t.primeFactorsList) : r < t := by
    have hle := Nat.le_of_dvd (by omega : 0 < t) (Nat.dvd_of_mem_primeFactorsList hr)
    exact lt_of_le_of_ne hle fun e => hp (e ▸ Nat.prime_of_mem_primeFactorsList hr)
  have hid (l : List ℕ) (h : ∀ r ∈ l, r < t) :
      (l.filter (fun r => decide (r^2 ≤ t))).prod *
        (l.filter (fun r => decide (t < r^2 ∧ r < t))).prod = l.prod := by
    induction l with
    | nil => simp
    | cons r l ih =>
      have hr := h r (by simp)
      have hh := ih (fun i hi => h i (by simp [hi]))
      by_cases he : r^2 ≤ t
      · simp only [List.filter_cons, he,not_lt.mpr he,decide_true,
          if_true, false_and, decide_false, Bool.false_eq_true, if_false,
          List.prod_cons]
        rw [mul_assoc,hh]
      · have hx : t < r^2 := by omega
        simp only [List.filter_cons,he,hx,hr, and_self,decide_true,decide_false,
          Bool.false_eq_true, if_false, if_true, List.prod_cons]
        rw [mul_left_comm,hh]
  exact (hid _ hall).trans (Nat.prod_primeFactorsList (by omega))

private lemma combine {A B R S p m : ℕ} (hpos : 0 < S) (hid : A * B * R = S)
    (hA : A^4*p^m ≤ S^2) (hB : B^4*p^m ≤ S^2) :
    p^(2*m) ≤ R^4 := by
  have hb : 0 < A*B := by rw [← hid] at hpos; exact Nat.pos_of_mul_pos_right hpos
  apply le_of_mul_le_mul_left _ (pow_pos hb 4)
  calc
    _ = A^4*p^m*(B^4*p^m) := by rw [mul_comm 2 m,pow_mul,mul_pow]; ring
    _ ≤ S^2*S^2 := Nat.mul_le_mul hA hB
    _ = _ := by rw [←hid]; ring

/-- The two factor estimates together guarantee at least one prime
    per 2n pre-sieved offsets. -/
private lemma many {n M p : ℕ} {C : Finset ℕ}
    (hp : 1 < p) (hs : ∀ c ∈ C, 1 < M+c ∧ M+c ≤ p^n)
    (hA : (∏ c ∈ C, ((M+c).primeFactorsList.filter
      (fun r => decide (r^2 ≤ M+c))).prod)^4*p^C.card ≤ (∏ c ∈ C, (M+c))^2)
    (hB : (∏ c ∈ C, ((M+c).primeFactorsList.filter
      (fun r => decide (M+c < r^2 ∧ r < M+c))).prod)^4*p^C.card ≤ (∏ c ∈ C, (M+c))^2) :
    C.card ≤ 2*n*(C.filter fun c => (M+c).Prime).card := by
  let P := C.filter fun c => (M+c).Prime
  have hpos : 0 < ∏ c ∈ C, (M+c) := prod_pos fun i hi => lt_trans Nat.zero_lt_one (hs i hi).1
  have hm : p^(2*C.card) ≤ (∏ c ∈ P, (M+c))^4 := by
    refine combine hpos ?_ hA hB
    unfold P
    rw [prod_filter,← prod_mul_distrib,← prod_mul_distrib]
    exact prod_congr rfl fun i hi => split (M+i) (hs i hi).1
  have hle : (∏ c ∈ P, (M+c)) ≤ p ^ (n*P.card) := by
    rw [pow_mul,← prod_const]
    exact prod_le_prod' fun i hi => (hs i (mem_filter.mp hi).1).2
  have ht : p^(2*C.card) ≤ p^(2*(2*n*P.card)) := by
    apply le_trans hm
    calc
      _ ≤ (p ^ (n*P.card))^4 := Nat.pow_le_pow_left hle 4
      _ = _ := by rw [← pow_mul]; ring_nf
  exact Nat.le_of_mul_le_mul_left ((Nat.pow_le_pow_iff_right hp).mp ht) (by decide)

end Estimates

theorem main : H1 → H2 → H3 → OMA.R_oeis_a399052_R1.H2 := by
  intro hf ha hb n hn
  by_cases hu : n ≤ 100
  · exact hf n hn hu
  let p := prime n
  let M := oddPrimorial n
  let C := (Ico 2 (p^2)).filter fun c => Even c ∧ Nat.Coprime c M
  obtain ⟨hp,hodd,hsize⟩ := size (by omega : 3 ≤ n)
  have hp' : 2 < p := hp
  have hmem : 2 ∈ C := mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,by nlinarith⟩,even_two,hodd⟩
  have hs (c : ℕ) (hc : c ∈ C) : 1 < M+c ∧ M+c ≤ p^n := by
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp (mem_filter.mp hc).1
    exact ⟨by omega,hsize c hhi⟩
  have hcount := many (by omega : 1 < p) hs (ha n (by omega)) (hb n (by omega))
  have hpos := lt_of_lt_of_le (card_pos.mpr ⟨2,hmem⟩) hcount
  obtain ⟨c,hc⟩ := card_pos.mp (Nat.pos_of_mul_pos_left hpos)
  obtain ⟨hC,hpr⟩ := mem_filter.mp hc
  obtain ⟨hi,he,_⟩ := mem_filter.mp hC
  obtain ⟨hlo,hhi⟩ := mem_Ico.mp hi
  exact ⟨c,⟨by omega,he,hpr⟩,hhi⟩

end OMA.R_oeis_a399052_R1_H2_R1
