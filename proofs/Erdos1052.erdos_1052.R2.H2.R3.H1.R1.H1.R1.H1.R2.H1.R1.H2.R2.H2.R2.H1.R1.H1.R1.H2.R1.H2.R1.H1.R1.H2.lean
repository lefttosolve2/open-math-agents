import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H1.R2.H1.R1.H2.R2.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H1.R2.H1.R1.H2.R2.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1
-- Credit: @TexanJimBo

-- The wiki suggested the related three-factor cardinality proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H1.R2.H1.R1.H2.R2.H2.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean (via LTS Wiki)
-- Four factors require a product obstruction. The helpers below are shared
-- with our fixed-length companion proof at LTS Wiki declaration 2356227.

private lemma mersenne13 (p j : ℕ) (hp : p.Prime) (h7 : 7 < p)
    (h5 : p % 5 = 2) (he : 1 + p = 2^j) : p % 13 = 6 ∨ p % 13 = 10 := by
  have hn7 : ¬ 7 ∣ p := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 7 h with t | t <;> omega
  have hper : 2^j ≡ 2^(j%12) [MOD 455] := by
    calc
      _ = 2^(j%12 + 12*(j/12)) := by rw [Nat.mod_add_div]
      _ = 2^(j%12) * (2^12)^(j/12) := by rw [pow_add, pow_mul]
      _ ≡ 2^(j%12) * 1^(j/12) [MOD 455] :=
        ((show 2^12 ≡ 1 [MOD 455] by decide).pow (j/12)).mul_left _
      _ = 2^(j%12) := by rw [one_pow, mul_one]
  rw [← he] at hper
  have h5' : 2^(j%12)%5 = 3 := by
    have h : (1+p)%5 = 2^(j%12)%5 := hper.of_dvd (by decide : 5 ∣ 455)
    omega
  have h7' : 2^(j%12)%7 ≠ 1 := by
    have h : (1+p)%7 = 2^(j%12)%7 := hper.of_dvd (by decide : 7 ∣ 455)
    omega
  have h13' : (1+p)%13 = 2^(j%12)%13 := hper.of_dvd (by decide : 13 ∣ 455)
  have hcases : ∀ i : Fin 12, (2 : ℕ)^i.val%5=3 → 2^i.val%7≠1 →
      2^i.val%13=7 ∨ 2^i.val%13=11 := by decide
  have h : 2^(j%12)%13=7 ∨ 2^(j%12)%13=11 :=
    hcases ⟨j%12,Nat.mod_lt _ (by decide)⟩ h5' h7'
  omega

private lemma four_exclusion13 (m : ℕ) (h13 : 13 ∣ m) (hsq : Squarefree (m+1))
    (hlarge : ∀ p ∈ (m+1).primeFactors, 7 < p)
    (hM : ∀ p ∈ (m+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j)
    (hc : (m+1).primeFactors.card = 4)
    (hf : 4 ≤ ((m+1).primeFactors.filter (fun p => p % 5 = 2)).card) : False := by
  have hall : ∀ p ∈ (m+1).primeFactors, p % 5 = 2 := by
    have hfilter : ((m+1).primeFactors.filter (fun p => p % 5 = 2)) = (m+1).primeFactors :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (hc.le.trans hf)
    exact Finset.filter_eq_self.mp hfilter
  have hres (p : ℕ) (h : p ∈ (m+1).primeFactors) : p % 13 = 6 ∨ p % 13 = 10 := by
    obtain ⟨j,hj⟩ := hM p h
    exact mersenne13 p j (Nat.prime_of_mem_primeFactors h) (hlarge p h) (hall p h) hj
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,heq⟩ := Finset.card_eq_four.mp hc
  rw [heq] at hprod hres
  simp [hab,hac,had,hbc,hbd,hcd] at hprod
  have ha := hres a (by simp)
  have hb := hres b (by simp)
  have hc' := hres c (by simp)
  have hd := hres d (by simp)
  have h : (a*(b*(c*d)))%13 = 1 := by rw [hprod]; omega
  rw [Nat.mul_mod a _ 13, Nat.mul_mod b _ 13, Nat.mul_mod c _ 13] at h
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    rcases hc' with hc' | hc' <;> rcases hd with hd | hd <;>
    rw [ha,hb,hc',hd] at h <;> norm_num at h

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  intro c _ _
  refine ⟨7, 0, ?_⟩
  intro a S
  dsimp only
  intro _ _ _ _ _ _
  apply le_of_eq
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro q _ ⟨_, s, o, k, _, _, _, _, six, _, _, _, _, sf, fork, hall,
    _, _, _, p, _, _, _, _, _, hc, hf, _⟩
  have ho : 13 ∣ o := six 13 (by decide)
  exact four_exclusion13 (2^k * o) (dvd_mul_of_dvd_right ho (2^k)) sf
    (fun p hp => lt_of_le_of_lt (le_max_right c 7) (fork p hp).1) hall hc hf
