import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1

/-! Split the seed at exponents congruent to two modulo four and count the prime divisors of each factor. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1

open scoped Classical

def H1 : Prop :=
  ∀ p a : ℕ, p.Prime → p % 8 = 5 → p ∣ 2 ^ a + 1 → ∃ t, a = 4*t+2

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ t : ℕ, ∀ S : Finset ℕ,
      let a := 4*t+2
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun p =>
        (p ∣ 2 ^ (2*t+1) + 1 - 2 ^ (t+1) ∧ 1 + p = 2 * ordCompl[2] (1 + p)) ∧
        let q := ordCompl[2] (1 + p)
        q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1)).card ≤ K

def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ t : ℕ, ∀ S : Finset ℕ,
      let a := 4*t+2
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun p =>
        (p ∣ 2 ^ (2*t+1) + 1 + 2 ^ (t+1) ∧ 1 + p = 2 * ordCompl[2] (1 + p)) ∧
        let q := ordCompl[2] (1 + p)
        q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1)).card ≤ K

lemma split_seed (t : ℕ) :
    2 ^ (4*t+2) + 1 =
      (2 ^ (2*t+1) + 1 - 2 ^ (t+1)) * (2 ^ (2*t+1) + 1 + 2 ^ (t+1)) := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show t+1 ≤ 2*t+1 by omega)
  have hd := Nat.sub_add_cancel (show 2 ^ (t+1) ≤ 2 ^ (2*t+1) + 1 by omega)
  rw [show 4*t+2 = (2*t+1)*2 by omega, pow_mul]
  have hs : (2 ^ (t+1) : ℕ)^2 = 2 * 2^(2*t+1) := by
    rw [← pow_mul, show (t+1)*2 = (2*t+1)+1 by omega, pow_succ, mul_comm]
  nlinarith [congrArg (fun n : ℕ => n * (2 ^ (2*t+1) + 1 + 2 ^ (t+1))) hd]

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1.H1 := by
  classical
  intro residue left right c hc hpow
  obtain ⟨A, hA⟩ := left c hc hpow
  obtain ⟨B, hB⟩ := right c hc hpow
  refine ⟨A+B, ?_⟩
  intro a S b u ha hcard hsub hp heq
  let P := fun p : ℕ =>
    let q := ordCompl[2] (1+p)
    q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1+q) = 1
  let T := fun n : ℕ => S.filter (fun p => (p ∣ n ∧ 1+p = 2*ordCompl[2] (1+p)) ∧ P p)
  change (T (2^a+1)).card ≤ A+B
  by_cases hn : (T (2^a+1)).Nonempty
  · obtain ⟨p, hmem⟩ := hn
    obtain ⟨hpS, ⟨hd, hf⟩, hP⟩ := Finset.mem_filter.mp hmem
    have hm := hP.2.2.1
    obtain ⟨t, rfl⟩ := residue p a (hp p hpS).1 (by omega) hd
    let L := 2 ^ (2*t+1) + 1 - 2 ^ (t+1)
    let R := 2 ^ (2*t+1) + 1 + 2 ^ (t+1)
    have cover : T (2^(4*t+2)+1) ⊆ T L ∪ T R := by
      intro r hr
      obtain ⟨hrS, ⟨hdv, hf⟩, hP⟩ := Finset.mem_filter.mp hr
      rw [split_seed] at hdv
      rcases (hp r hrS).1.dvd_mul.mp hdv with hl | hr
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hrS, ⟨hl,hf⟩, hP⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hrS, ⟨hr,hf⟩, hP⟩)
    exact (Finset.card_le_card cover).trans ((Finset.card_union_le ..).trans
      (Nat.add_le_add (hA t S ha hcard hsub hp heq) (hB t S ha hcard hsub hp heq)))
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1
