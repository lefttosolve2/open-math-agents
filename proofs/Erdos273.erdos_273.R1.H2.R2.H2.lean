import OMAReductions.R_Erdos273_erdos_273_R1_H2_R2

namespace OMA.R_Erdos273_erdos_273_R1_H2_R2

def offA (p : ℕ) : ℕ :=
  if p = 7 then 0 else if p = 13 then 1 else if p = 17 then 2 else if p = 19 then 2 else if p = 37 then 8 else if p = 73 then 5 else if p = 97 then 20 else if p = 193 then 32 else if p = 577 then 104 else 0

def offB (p : ℕ) : ℕ :=
  if p = 7 then 0 else if p = 17 then 3 else if p = 11 then 0 else if p = 29 then 1 else if p = 19 then 1 else if p = 37 then 7 else if p = 41 then 4 else if p = 31 then 2 else if p = 61 then 8 else if p = 73 then 4 else if p = 43 then 20 else if p = 109 then 22 else if p = 113 then 21 else if p = 71 then 16 else if p = 181 then 41 else if p = 241 then 29 else if p = 127 then 17 else if p = 281 then 56 else if p = 337 then 13 else if p = 211 then 26 else if p = 421 then 11 else if p = 433 then 85 else if p = 271 then 13 else if p = 541 then 94 else if p = 379 then 38 else if p = 757 then 101 else if p = 1009 then 157 else if p = 631 then 101 else if p = 2161 then 337 else if p = 2521 then 481 else if p = 7561 then 1201 else if p = 15121 then 3756 else 0

end OMA.R_Erdos273_erdos_273_R1_H2_R2

open OMA.R_Erdos273_erdos_273_R1_H2_R2 in
theorem OMA.solution : OMA.R_Erdos273_erdos_273_R1_H2_R2.H2 := by
  intro Q hQ
  rcases hQ with rfl | rfl
  ·
    refine ⟨?_, offA, ?_⟩
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    · have hd : ∀ p ∈ ({7,13,17,19,37,73,97,193,577} : Finset ℕ), (p-1)/Nat.gcd 4 (p-1) ∣ 144 := by decide +kernel
      have key : ∀ t < 144, ∃ p ∈ ({7,13,17,19,37,73,97,193,577} : Finset ℕ), t ≡ offA p [MOD ((p-1)/Nat.gcd 4 (p-1))] := by
        decide +kernel
      intro t
      obtain ⟨p, hp, h⟩ := key (t % 144) (Nat.mod_lt _ (by norm_num))
      exact ⟨p, hp, (Nat.mod_mod_of_dvd t (hd p hp)).symm.trans h⟩
  ·
    refine ⟨?_, offB, ?_⟩
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    · have hd : ∀ p ∈ ({7,11,17,19,29,31,37,41,43,61,71,73,109,113,127,181,211,241,271,281,337,379,421,433,541,631,757,1009,2161,2521,7561,15121} : Finset ℕ), (p-1)/Nat.gcd 4 (p-1) ∣ 3780 := by decide +kernel
      have key0 : ∀ a < 21, ∀ c < 180, ∃ p ∈ ({7,11,17,19,29,31,37,41,43,61,71,73,109,113,127,181,211,241,271,281,337,379,421,433,541,631,757,1009,2161,2521,7561,15121} : Finset ℕ), 180 * a + c ≡ offB p [MOD ((p-1)/Nat.gcd 4 (p-1))] := by
        decide +kernel
      have key : ∀ t < 3780, ∃ p ∈ ({7,11,17,19,29,31,37,41,43,61,71,73,109,113,127,181,211,241,271,281,337,379,421,433,541,631,757,1009,2161,2521,7561,15121} : Finset ℕ), t ≡ offB p [MOD ((p-1)/Nat.gcd 4 (p-1))] := by
        intro t ht
        have := key0 (t / 180) (by omega) (t % 180) (Nat.mod_lt _ (by norm_num))
        rwa [Nat.div_add_mod] at this
      intro t
      obtain ⟨p, hp, h⟩ := key (t % 3780) (Nat.mod_lt _ (by norm_num))
      exact ⟨p, hp, (Nat.mod_mod_of_dvd t (hd p hp)).symm.trans h⟩
