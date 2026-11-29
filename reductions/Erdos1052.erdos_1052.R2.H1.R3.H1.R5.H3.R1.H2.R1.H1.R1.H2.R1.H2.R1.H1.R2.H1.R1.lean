import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R1

open Finset

def H1 : Prop :=
  ∀ x q : ℕ, 2 < x → q.Prime → 2 < q →
    ∃ s : ℕ, s.Prime ∧ s % q = 1 ∧ s ∣ x ^ q + 1 ∧ ¬ s ∣ x + 1

def H2 : Prop :=
  ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p ∈ n.primeFactors →
    ∀ s ∈ (p ^ n.factorization p + 1).primeFactors, s ≠ 2 → s ∈ n.primeFactors

lemma layers (newPrime : H1) {q : ℕ} (prime : q.Prime) (big : 2 < q)
    (x : ℕ) (hx : 2 < x) (k : ℕ) :
    k ≤ ((x ^ (q ^ k) + 1).primeFactors.filter (fun s => s % q = 1)).card := by
  classical
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    let y := x ^ (q ^ k)
    have ypos : 2 < y := hx.trans_le (Nat.le_self_pow (by positivity) x)
    obtain ⟨s, hs, rems, divs, fresh⟩ := newPrime y q ypos prime big
    rw [pow_succ q, pow_mul]
    change k + 1 ≤ ((y ^ q + 1).primeFactors.filter _).card
    let A := (y + 1).primeFactors.filter (fun t => t % q = 1)
    have old : s ∉ A := fun h => fresh (Nat.dvd_of_mem_primeFactors (mem_filter.mp h).1)
    have divides : y + 1 ∣ y ^ q + 1 := by
      simpa using (prime.odd_of_ne_two (by omega)).nat_add_dvd_pow_add_pow y 1
    have sub : insert s A ⊆ (y ^ q + 1).primeFactors.filter (fun t => t % q = 1) := by
      intro t ht
      rcases mem_insert.mp ht with rfl | h
      · exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hs, divs, by positivity⟩, rems⟩
      · obtain ⟨hmem, remt⟩ := mem_filter.mp h
        obtain ⟨htp, htd, _⟩ := Nat.mem_primeFactors.mp hmem
        exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨htp, htd.trans divides, by positivity⟩, remt⟩
    have count := card_le_card sub
    rw [card_insert_of_notMem old] at count
    exact (Nat.succ_le_succ ih).trans count

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2.H1 := by
  classical
  intro newPrime transfer n p q hn hp oddp big
  by_cases prime : q.Prime
  · let e := n.factorization p
    have ep : 0 < e := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
      hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    obtain ⟨m, hm⟩ := Nat.ordProj_dvd e q
    change e = q ^ e.factorization q * m at hm
    have mp : 0 < m := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hm; omega
    have px : 2 < p := by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
    have count := layers newPrime prime big (p ^ m) (px.trans_le (Nat.le_self_pow mp.ne' p)) (e.factorization q)
    rw [← pow_mul, Nat.mul_comm m, ← hm] at count
    apply count.trans (card_le_card _)
    intro s hs
    obtain ⟨hmem, rems⟩ := mem_filter.mp hs
    have sne : s ≠ 2 := by rintro rfl; rw [Nat.mod_eq_of_lt big] at rems; omega
    exact mem_filter.mpr ⟨transfer n p hn hp s hmem sne, rems⟩
  · simp [Nat.factorization_eq_zero_of_not_prime _ prime]

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R1
