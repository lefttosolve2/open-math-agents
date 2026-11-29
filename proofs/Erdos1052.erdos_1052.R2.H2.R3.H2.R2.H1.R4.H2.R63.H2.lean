import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R4_H2_R63

open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R4_H2_R63.H2 := by
  intro D u S spec bal p hp r hr ne t prime left right
  have he := Finset.mem_erase.mpr ⟨ne, hr⟩
  have pair : (1+p)*(1+r) ∣ ∏ s ∈ S, (1+s) := by
    rw [← Finset.mul_prod_erase S (fun s => 1+s) hp,
      ← Finset.mul_prod_erase (S.erase p) (fun s => 1+s) he, ← Nat.mul_assoc]
    exact dvd_mul_right _ _
  have sq : t^2 ∣ D * ∏ s ∈ S, s := by
    rw [← bal, pow_two]
    exact dvd_mul_of_dvd_right ((Nat.mul_dvd_mul left right).trans pair) _
  by_contra nd
  have cop := prime.coprime_iff_not_dvd.mpr nd
  have free : Squarefree (∏ s ∈ S, s) :=
    Finset.squarefree_prod_of_pairwise_isCoprime
      (fun q hq z hz neq => Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (spec q hq) (spec z hz)).mpr neq))
      (fun q hq => (spec q hq).squarefree)
  exact (Nat.squarefree_iff_prime_squarefree.mp free t prime) (by simpa only [pow_two] using (cop.pow_left 2).dvd_of_dvd_mul_left sq)
