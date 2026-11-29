import OMAStatements.S_oeis_a002383

/-!
Prove the quadratic inclusion and rule out intersections with equal exponent
at least four. For b≥2, the repunit of length r≥4 is at most
b*(b+1)^(r−2). If c>b, this is below (c^r+1)/(c+1).
If c≤b, the quotient is at most c^(r−1), below the repunit.
Only intersecting representations of different lengths remain.
-/

namespace OMA.R_oeis_a002383_R1

open Finset

private theorem repunit_succ (b n : ℕ) :
    (∑ i ∈ range (n+1), b^i) = 1 + b*(∑ i ∈ range n, b^i) := by
  rw [sum_range_succ', mul_sum]
  simp [pow_succ', add_comm]

private theorem repunit_bound (b n : ℕ) (hb : 2 ≤ b) :
    (∑ i ∈ range (n+4), b^i) ≤ b*(b+1)^(n+2) := by
  induction n with
  | zero =>
    norm_num [Finset.sum_range_succ]
    nlinarith [show 4 ≤ b*b from Nat.mul_le_mul hb hb]
  | succ n ih =>
    rw [show n+1+4=n+4+1 by omega, repunit_succ, show n+1+2=n+2+1 by omega, pow_succ]
    have hle := Nat.mul_le_mul_left b ih
    have hpos : 0 < b*(b+1)^(n+2) := by positivity
    nlinarith

private theorem different_lengths (b c r : ℕ) (hb : 2 ≤ b) (hc : 2 ≤ c) (hr : 4 ≤ r) :
    (∑ i ∈ range r, b^i)*(c+1) ≠ c^r+1 := by
  intro he
  by_cases hcb : c ≤ b
  · obtain ⟨j,hj⟩ : ∃ j, r=j+1 := ⟨r-1,by omega⟩
    rw [hj, sum_range_succ, pow_succ c] at he
    have hsum : 0 < (∑ i ∈ range j, b^i) := by
      apply Finset.sum_pos'
      · intro i hi
        exact Nat.zero_le _
      · exact ⟨0,mem_range.mpr (by omega),by simp⟩
    have hpow := Nat.pow_le_pow_left hcb j
    have hlt : c^j < (∑ i ∈ range j, b^i)+b^j := by omega
    have hmult := Nat.mul_lt_mul_of_pos_right hlt (show 0 < c+1 by omega)
    have hpos : 0 < c^j := by positivity
    nlinarith
  · obtain ⟨j,hj⟩ : ∃ j, r=j+4 := ⟨r-4,by omega⟩
    rw [hj] at he
    have hfirst := repunit_bound b j hb
    have hnext : b*(b+1)^(j+2) ≤ (c-1)*c^(j+2) :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    have hmul := Nat.mul_le_mul_right (c+1) (hfirst.trans hnext)
    have heq : (c-1)*(c+1) = c^2-1 := by
      have hc' : c = (c-1)+1 := by omega
      conv_lhs => arg 2; arg 1; rw [hc']
      conv_rhs => arg 1; arg 1; rw [hc']
      have hl : ((c-1)+1)^2 = (c-1)*((c-1)+2)+1 := by ring
      rw [hl]
      simp
    have hle : ((c-1)*c^(j+2))*(c+1) ≤ c^(j+4) := by
      rw [mul_right_comm, heq]
      calc
        _ ≤ c^2 * c^(j+2) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        _ = c^(j+4) := by rw [← pow_add]; congr 1; omega
    have hh := hmul.trans hle
    rw [he] at hh
    omega

private theorem repunit_ge_seven (b r : ℕ) (hb : 2 ≤ b) (hr : 3 ≤ r) :
    7 ≤ (∑ i ∈ range r, b^i) := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg (range_mono hr)
      (fun (i : ℕ) _ _ => Nat.zero_le (b^i))
  norm_num [Finset.sum_range_succ] at h
  have hb2 := Nat.pow_le_pow_left hb 2
  omega

def H1 : Prop :=
  ∀ p b c r s : ℕ, p.Prime → 2 ≤ b → 2 ≤ c → 4 ≤ r → r < s →
    p = (∑ i ∈ range r,b^i) → p*(c+1)=c^s+1 → ∃ k : ℕ, p=k^2+k+1

def H2 : Prop :=
  ∀ p b c r s : ℕ, p.Prime → 2 ≤ b → 2 ≤ c → 4 ≤ s → s < r →
    p = (∑ i ∈ range r,b^i) → p*(c+1)=c^s+1 → ∃ k : ℕ, p=k^2+k+1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a002383.main := by
  intro h1 h2 p
  constructor
  · rintro ⟨hp,hp3,k,rfl⟩
    have hk : 1 < k := by
      by_contra! hl
      rcases (show k=0 ∨ k=1 by omega) with h | h
      · subst k
        exact (by decide : ¬ (0^2+0+1:ℕ).Prime) hp
      · subst k
        exact hp3 (by decide)
    refine ⟨⟨hp,k,2,hk,by decide,?_⟩,⟨hp,k+1,3,by omega,by decide,?_⟩⟩
    · simp [Finset.sum_range_succ]
      ring
    · ring
  · rintro ⟨⟨hp,b,r,hb,hr,hrep⟩,⟨_,c,s,hc,hs,hquot⟩⟩
    have hp7 : 7 ≤ p := hrep ▸ repunit_ge_seven b (r+1) (by omega) (by omega)
    have hc2 : 2 ≤ c := by
      by_contra! h
      have : c=1 := by omega
      simp [this] at hquot
      omega
    have hs3 : 3 ≤ s := by
      by_contra! h
      have hc12 : s=1 ∨ s=2 := by omega
      rcases hc12 with rfl | rfl
      · simp at hquot
        have hle := Nat.mul_le_mul_right (c+1) hp7
        omega
      · have hmul : (c+1)*(c-1) = c^2-1 := by
          have hc' : c = (c-1)+1 := by omega
          conv_lhs => arg 1; arg 1; rw [hc']
          conv_rhs => arg 1; arg 1; rw [hc']
          have hl : ((c-1)+1)^2 = ((c-1)+2)*(c-1)+1 := by ring
          rw [hl]
          simp
        have hdiv : c+1 ∣ 2 := by
          have hL : c+1 ∣ c^2+1 := ⟨p,hquot.symm.trans (mul_comm _ _)⟩
          have hR : c+1 ∣ c^2-1 := ⟨c-1,hmul.symm⟩
          have hp' := Nat.dvd_sub hL hR
          have hcP : 0 < c^2 := by positivity
          rwa [show c^2+1-(c^2-1)=2 by omega] at hp'
        have := Nat.le_of_dvd (by decide : 0 < 2) hdiv
        omega
    refine ⟨hp,by omega,?_⟩
    by_cases hr2 : r=2
    · refine ⟨b,?_⟩
      rw [hr2] at hrep
      simp [Finset.sum_range_succ] at hrep
      omega
    by_cases hs4 : s=3
    · refine ⟨c-1,?_⟩
      have hc' : c = (c-1)+1 := by omega
      have he : c^3+1 = ((c-1)^2+(c-1)+1)*(c+1) := by
        conv_lhs => arg 1; arg 1; rw [hc']
        conv_rhs => arg 2; arg 1; rw [hc']
        ring
      rw [hs4,he] at hquot
      exact Nat.eq_of_mul_eq_mul_right (by omega) hquot
    rcases lt_trichotomy (r+1) s with h | h | h
    · exact h1 p b c (r+1) s hp (by omega) hc2 (by omega) h hrep hquot
    · rw [h] at hrep
      exact False.elim (different_lengths b c s (by omega) hc2 (by omega)
        (by rw [← hrep]; exact hquot))
    · exact h2 p b c (r+1) s hp (by omega) hc2 (by omega) h hrep hquot

end OMA.R_oeis_a002383_R1
