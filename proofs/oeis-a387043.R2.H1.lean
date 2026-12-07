import OMAReductions.R_oeis_a387043_R2

namespace A387043UnboundedIndex

open OMA.S_oeis_a387043

private noncomputable def triple (k : ℕ) : ℕ := prime k + prime (k+1) + prime (k+2)

private theorem triple_bound (k : ℕ) : 6 ≤ triple k := by
  have hp (j : ℕ) : 2 ≤ prime j := (Nat.prime_nth_prime (j-1)).two_le
  have h1 := hp k
  have h2 := hp (k+1)
  have h3 := hp (k+2)
  unfold triple
  omega

private theorem triple_two : triple 2 = 15 := by
  norm_num [triple, prime, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five,
    Nat.nth_prime_three_eq_seven]

private theorem exclusion (K : ℕ) : ∃ M : ℕ, 0 < M ∧
    ∀ n : ℕ, 2*M < n → M ∣ n → ∀ p k : ℕ, p.Prime → 1 ≤ k → k ≤ K →
      (2*n ≠ p + prime k + prime (k+1) + prime (k+2)) ∧
      (2*n+1 ≠ 2*p + prime k + prime (k+1) + prime (k+2)) := by
  let d (k : ℕ) := (triple k-1)/2
  let S := Finset.Icc 1 K
  let A := ∏ k ∈ S, triple k
  let B := ∏ k ∈ S, d k
  let M := A*B
  have d2 (k : ℕ) : 2 ≤ d k := by
    dsimp [d]
    have := triple_bound k
    omega
  have ha : 0 < A := Finset.prod_pos fun k _ => by have := triple_bound k; omega
  have hb : 0 < B := Finset.prod_pos fun k _ => by have := d2 k; omega
  have hM : 0 < M := Nat.mul_pos ha hb
  refine ⟨M,hM,?_⟩
  intro n hn hd p k hp hk hkK
  have hS : k ∈ S := Finset.mem_Icc.mpr ⟨hk,hkK⟩
  have hcM : triple k ∣ M := (Finset.dvd_prod_of_mem triple hS).trans (dvd_mul_right A B)
  have hdM : d k ∣ M := (Finset.dvd_prod_of_mem d hS).trans (dvd_mul_left B A)
  have hc := triple_bound k
  constructor
  · intro h
    have he : 2*n = p+triple k := by unfold triple; omega
    have hcn : triple k ∣ n := hcM.trans hd
    have hcp : triple k ∣ p := by
      have h := Nat.dvd_sub (dvd_mul_of_dvd_right hcn 2) (dvd_refl (triple k))
      rwa [show 2*n-triple k = p by omega] at h
    have hpEq : triple k = p := ((Nat.dvd_prime hp).mp hcp).resolve_left (by omega)
    have hle := Nat.le_of_dvd hM hcM
    omega
  · intro h
    have he : 2*n+1 = 2*p+triple k := by unfold triple; omega
    have he' : n = p+d k := by
      dsimp [d]
      omega
    have hdp : d k ∣ p := by
      have h := Nat.dvd_sub (hdM.trans hd) (dvd_refl (d k))
      rwa [show n-d k = p by omega] at h
    have hpEq : d k = p := ((Nat.dvd_prime hp).mp hdp).resolve_left (by have := d2 k; omega)
    have hle := Nat.le_of_dvd hM hdM
    omega

theorem solution : OMA.R_oeis_a387043_R2.H1 := by
  refine ⟨?_,?_,exclusion⟩
  · intro n hn _
    have h : 2*n = (2*n-15)+triple 2 := by rw [triple_two]; omega
    simpa [triple, Nat.add_assoc] using h
  · intro n hn _
    have h : 2*n+1 = 2*(n-7)+triple 2 := by rw [triple_two]; omega
    simpa [triple, Nat.add_assoc] using h

end A387043UnboundedIndex

theorem OMA.solution : OMA.R_oeis_a387043_R2.H1 :=
  A387043UnboundedIndex.solution
