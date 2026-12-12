import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H1.R2.H1.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H1.R2.H1.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1
-- Credit: @TexanJimBo

-- The wiki suggests a fixed-valuation branch. Here the valuation can vary.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H1.R2.H1.R1.H2.R1.H2.R2.H1.R1.H1.R1.H1.R1.H1.lean (via LTS Wiki)
-- Related filter argument suggested for our companion case 2367536.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H1.R2.H1.R1.H2.R2.H2.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean (via LTS Wiki)
-- We share the following two lemmas between the two four-factor cases.

private lemma mersenne7 (p j : ℕ) (h13 : p % 13 = 5) (he : 1 + p = 2^j) :
    p % 7 = 3 := by
  have hper : 2^j ≡ 2^(j%12) [MOD 91] := by
    calc
      _ = 2^(j%12 + 12*(j/12)) := by rw [Nat.mod_add_div]
      _ = 2^(j%12) * (2^12)^(j/12) := by rw [pow_add, pow_mul]
      _ ≡ 2^(j%12) * 1^(j/12) [MOD 91] :=
        ((show 2^12 ≡ 1 [MOD 91] by decide).pow (j/12)).mul_left _
      _ = 2^(j%12) := by rw [one_pow, mul_one]
  rw [← he] at hper
  have h : (1+p)%13 = 2^(j%12)%13 := hper.of_dvd (by decide : 13 ∣ 91)
  have h' : (1+p)%7 = 2^(j%12)%7 := hper.of_dvd (by decide : 7 ∣ 91)
  have hcases : ∀ i : Fin 12, (2 : ℕ)^i.val%13=6 → 2^i.val%7=4 := by decide
  have h6 : 2^(j%12)%13=6 := by omega
  have hz : 2^(j%12)%7=4 := hcases ⟨j%12,Nat.mod_lt _ (by decide)⟩ h6
  omega

private lemma four_exclusion7 (m : ℕ) (h13 : 13 ∣ m) (hsq : Squarefree (m+1))
    (hp : (2*m+1).Prime)
    (hM : ∀ p ∈ (m+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j)
    (hc : (m+1).primeFactors.card = 4)
    (hf : 4 ≤ ((m+1).primeFactors.filter (fun p => p % 13 = 5)).card) : False := by
  have hall : ∀ p ∈ (m+1).primeFactors, p % 13 = 5 := by
    have hfilter : ((m+1).primeFactors.filter (fun p => p % 13 = 5)) = (m+1).primeFactors :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (hc.le.trans hf)
    exact Finset.filter_eq_self.mp hfilter
  have hres (p : ℕ) (h : p ∈ (m+1).primeFactors) : p % 7 = 3 := by
    obtain ⟨j,hj⟩ := hM p h
    exact mersenne7 p j (hall p h) hj
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,heq⟩ := Finset.card_eq_four.mp hc
  rw [heq] at hprod hres
  simp [hab,hac,had,hbc,hbd,hcd] at hprod
  have ha := hres a (by simp)
  have hb := hres b (by simp)
  have hc' := hres c (by simp)
  have hd := hres d (by simp)
  have hmod : (m+1)%7 = 4 := by
    rw [← hprod, Nat.mul_mod a _ 7, Nat.mul_mod b _ 7, Nat.mul_mod c _ 7,
      ha,hb,hc',hd] <;> norm_num
  have hn : 7 ∣ (2*m+1) := by omega
  rcases hp.eq_one_or_self_of_dvd 7 hn with h | h <;> omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  classical
  intro c _ _
  refine ⟨0, 0, ?_⟩
  intro a S
  dsimp only
  intro _ _ _ _ hS _
  apply le_of_eq
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro q _ ⟨_,m,_,_,_,chain,six,_,sf,_,hall,_,p,_,j,_,_,_,Y,_,_,_,_,_,hc,_,hf,_⟩
  have hp : (2*m+1).Prime := by
    simpa using (hS _ (chain 0 (by decide))).1
  exact four_exclusion7 m (six 13 (by decide)) sf hp hall hc hf
