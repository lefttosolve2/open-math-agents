import OMAReductions.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_conjecture_R2_H2_R1

/-!
Bridge: an empty level of `Finset.Ico (p^k) (p^(k+1))` for primes with `p % 6 ∈ {1, 5}` gives an
empty level of `J_p` for every prime `p > 547` or `p ∈ {83, 127, 397}`. Every such prime is
greater than 3, hence coprime to 6, so the mod-6 filter holds; the level statement then unfolds
directly from the definition of `harmonicNumDivisibleSet`.
-/

namespace ELBridgeR2H2R1H1

open EswarathasanLevineConjecture

lemma mod6 {p : ℕ} (hp : p.Prime) (h3 : 3 < p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ 2 ∣ p := fun h => by
    rcases hp.eq_one_or_self_of_dvd 2 h with h | h <;> omega
  have h3' : ¬ 3 ∣ p := fun h => by
    rcases hp.eq_one_or_self_of_dvd 3 h with h | h <;> omega
  omega

end ELBridgeR2H2R1H1

theorem OMA.solution : OMA.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_conjecture_R2_H2_R1.H1 := by
  intro h p hp hb
  have h3 : 3 < p := by omega
  obtain ⟨k, -, hk⟩ := h p hp (ELBridgeR2H2R1H1.mod6 hp h3) hb
  refine ⟨k, fun n hn hlev => ?_⟩
  exact hk n (Finset.mem_Ico.mpr hlev) hn.2
