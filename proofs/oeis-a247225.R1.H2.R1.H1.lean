import OMAReductions.R_oeis_a247225_R1_H2_R1

namespace OMA.R_oeis_a247225_R1_H2_R1

open OMA.S_oeis_a247225

lemma member_le_sum {x : ℕ} {l : List ℕ} (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    rcases List.mem_cons.mp hx with h | h
    · simp [h]
    · exact (ih h).trans (by simp)

lemma candidate_exists {l : List ℕ}
    (h₀ : 1 < l.getD 0 0) (h₁ : 1 < l.getD 1 0) (h₂ : 1 < l.getD 2 0)
    (hc₀ : Nat.Coprime (l.getD 2 0) (l.getD 0 0))
    (hc₁ : Nat.Coprime (l.getD 2 0) (l.getD 1 0))
    (hlen : 3 ≤ l.length) :
    ∃ m : ℕ, 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.getD 2 0) ∧
      Nat.Coprime m (l.getD 0 0 * l.getD 1 0) := by
  obtain ⟨p, hp, pp⟩ := Nat.exists_infinite_primes (l.sum+1)
  have bound (i : ℕ) (hi : i < l.length) : l.getD i 0 < p := by
    have hm : l.getD i 0 ∈ l := by
      rw [List.getD_eq_getElem _ 0 hi]
      exact List.getElem_mem _
    exact lt_of_le_of_lt (member_le_sum hm) (by omega)
  have cp₀ : Nat.Coprime p (l.getD 0 0) := by
    apply pp.coprime_iff_not_dvd.mpr
    intro hd
    exact (not_le_of_gt (bound 0 (by omega))) (Nat.le_of_dvd (by omega) hd)
  have cp₁ : Nat.Coprime p (l.getD 1 0) := by
    apply pp.coprime_iff_not_dvd.mpr
    intro hd
    exact (not_le_of_gt (bound 1 (by omega))) (Nat.le_of_dvd (by omega) hd)
  refine ⟨p*l.getD 2 0, Nat.mul_pos pp.pos (by omega), ?_, ?_, ?_⟩
  · intro hm
    have hm' := member_le_sum hm
    have hl : p ≤ p*l.getD 2 0 := by
      simpa using Nat.mul_le_mul_left p (show 1 ≤ l.getD 2 0 by omega)
    omega
  · rw [Nat.gcd_eq_right (dvd_mul_left _ _)]
    exact h₂
  · exact (cp₀.mul_right cp₁).mul_left (hc₀.mul_right hc₁)

lemma terms_invariants (k : ℕ) :
    1 < (terms k).getD 0 0 ∧ 1 < (terms k).getD 1 0 ∧
    1 < (terms k).getD 2 0 ∧
    Nat.Coprime ((terms k).getD 0 0) ((terms k).getD 1 0) ∧
    Nat.Coprime ((terms k).getD 0 0) ((terms k).getD 2 0) ∧
    Nat.Coprime ((terms k).getD 1 0) ((terms k).getD 2 0) := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨h₀, h₁, h₂, hc₀₁, hc₀₂, hc₁₂⟩ := ih
    have hex := candidate_exists h₀ h₁ h₂ hc₀₂.symm hc₁₂.symm
      (by rw [terms_length]; omega)
    have hs : 0 < next (terms k) ∧ next (terms k) ∉ terms k ∧
        1 < Nat.gcd (next (terms k)) ((terms k).getD 2 0) ∧
        Nat.Coprime (next (terms k))
          ((terms k).getD 0 0 * (terms k).getD 1 0) := Nat.sInf_mem hex
    obtain ⟨hp, _, hg, hc⟩ := hs
    have hgt : 1 < next (terms k) := hg.trans_le (Nat.gcd_le_left _ hp)
    simpa only [terms, List.getD_cons_zero, List.getD_cons_succ] using
      And.intro hgt (And.intro h₀ (And.intro h₁
        (And.intro (Nat.coprime_mul_iff_right.mp hc).1
          (And.intro (Nat.coprime_mul_iff_right.mp hc).2 hc₀₁))))

end OMA.R_oeis_a247225_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a247225_R1_H2_R1.H1 := by
  intro k
  obtain ⟨h₀, h₁, h₂, _, hc₀₂, hc₁₂⟩ :=
    OMA.R_oeis_a247225_R1_H2_R1.terms_invariants k
  refine ⟨hc₀₂.symm.mul_right hc₁₂.symm, ?_⟩
  exact Nat.sInf_mem
    (OMA.R_oeis_a247225_R1_H2_R1.candidate_exists h₀ h₁ h₂ hc₀₂.symm hc₁₂.symm
      (by rw [OMA.R_oeis_a247225_R1_H2_R1.terms_length]; omega))
