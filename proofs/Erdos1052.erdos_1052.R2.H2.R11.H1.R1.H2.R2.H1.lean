import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1_H2_R2
import Mathlib

-- n is coprime to m, so n divides the product of the distinct primes in P.
-- Induction on P: each prime a either divides n (keep it) or is coprime to n (drop it into T).

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1_H2_R2.H1 := by
  intro n m P hnm hP hdvd
  have hd : n ∣ ∏ p ∈ P, p := hnm.dvd_of_dvd_mul_left hdvd
  clear hdvd hnm
  induction P using Finset.induction_on generalizing n with
  | empty =>
    exact ⟨∅, Finset.Subset.refl _, by simpa using hd⟩
  | insert a P ha ih =>
    have hap : a.Prime := hP a (Finset.mem_insert_self a P)
    have hP' : ∀ p ∈ P, p.Prime := fun p hp => hP p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha] at hd
    by_cases han : a ∣ n
    · obtain ⟨n', rfl⟩ := han
      obtain ⟨T, hT, hn'⟩ := ih n' hP' (Nat.dvd_of_mul_dvd_mul_left hap.pos hd)
      refine ⟨T, hT.trans (Finset.subset_insert a P), ?_⟩
      rw [Finset.insert_sdiff_of_notMem _ (fun h => ha (hT h)),
        Finset.prod_insert (fun h => ha (Finset.sdiff_subset h)), ← hn']
    · have hc : n.Coprime a := ((Nat.Prime.coprime_iff_not_dvd hap).mpr han).symm
      obtain ⟨T, hT, hn'⟩ := ih n hP' (hc.dvd_of_dvd_mul_left hd)
      refine ⟨insert a T, Finset.insert_subset_insert a hT, ?_⟩
      have hs : insert a P \ insert a T = P \ T := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · exact absurd (Or.inl h1) h2
          · exact ⟨h1, fun h => h2 (Or.inr h)⟩
        · rintro ⟨h1, h2⟩
          exact ⟨Or.inr h1, fun h => h.elim (fun e => ha (e ▸ h1)) h2⟩
      rw [hs]; exact hn'
