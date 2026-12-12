import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H1.R2.H1.R1.H2.R2.H2.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H1.R2.H1.R1.H2.R2.H2.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1
-- Credit: @TexanJimBo

-- The wiki match used only the three-element cardinality, with a different filter.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H1.R2.H1.R1.H2.R2.H2.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean (via LTS Wiki)
-- Here the residues determine the product modulo 61. Its 43rd doubling
-- forces the chain to stop, bounding the index of the Fermat divisor set.

private def pair61 (p : ℕ) : Prop :=
  (p % 11 = 7 ∧ p % 61 = 17) ∨ (p % 11 = 6 ∧ p % 61 = 54) ∨
  (p % 11 = 5 ∧ p % 61 = 6)

set_option maxHeartbeats 700000 in
set_option maxRecDepth 4096 in
private lemma factor61 (p j : ℕ) (hp : p.Prime) (hlarge : 31 < p)
    (he : 1 + p = 2^j) (h5 : p%5 ≠ 2) (h13 : p%13 ≠ 5) (h11 : p%11 ≠ 1) :
    pair61 p := by
  have hn (l : ℕ) (h : 1 < l) (hl : l ≤ 31) : ¬ l ∣ p := by
    intro hd
    rcases hp.eq_one_or_self_of_dvd l hd with hl' | hl' <;> omega
  have hu : 2^j ≡ 2^(j%60) [MOD 28393365] := by
    calc
      _ = 2^(j%60 + 60*(j/60)) := by rw [Nat.mod_add_div]
      _ = 2^(j%60) * (2^60)^(j/60) := by rw [pow_add, pow_mul]
      _ ≡ 2^(j%60) * 1^(j/60) [MOD 28393365] :=
        ((show 2^60 ≡ 1 [MOD 28393365] by decide).pow (j/60)).mul_left _
      _ = 2^(j%60) := by rw [one_pow, mul_one]
  rw [← he] at hu
  have hh : p ≡ 2^(j%60)-1 [MOD 28393365] := by
    apply Nat.ModEq.add_left_cancel' 1
    have hpos : 0 < (2:ℕ)^(j%60) := by positivity
    rw [add_comm 1 (2^(j%60)-1), Nat.sub_add_cancel (show 1 ≤ 2^(j%60) from hpos)]
    exact hu
  have hr (l : ℕ) (hl : l ∣ 28393365) : p%l = (2^(j%60)-1)%l := hh.of_dvd hl
  have h3 := hn 3 (by decide) (by decide)
  have h7 := hn 7 (by decide) (by decide)
  have h31 := hn 31 (by decide) (by decide)
  rw [Nat.dvd_iff_mod_eq_zero, hr 3 (by decide)] at h3
  rw [Nat.dvd_iff_mod_eq_zero, hr 7 (by decide)] at h7
  rw [Nat.dvd_iff_mod_eq_zero, hr 31 (by decide)] at h31
  rw [hr 5 (by decide)] at h5
  rw [hr 13 (by decide)] at h13
  rw [hr 11 (by decide)] at h11
  unfold pair61
  rw [hr 11 (by decide), hr 61 (by decide)]
  have hcases : ∀ i : Fin 60, let x := (2 : ℕ)^i.val - 1;
      x%3 ≠ 0 → x%7 ≠ 0 → x%31 ≠ 0 → x%5 ≠ 2 → x%13 ≠ 5 → x%11 ≠ 1 →
      (x%11 = 7 ∧ x%61 = 17) ∨ (x%11 = 6 ∧ x%61 = 54) ∨
      (x%11 = 5 ∧ x%61 = 6) := by decide
  exact hcases ⟨j%60, Nat.mod_lt _ (by decide)⟩ h3 h7 h31 h5 h13 h11

private lemma three61 (m : ℕ) (hs : Squarefree (m+1))
    (hc : (m+1).primeFactors.card = 3) (h : 11 ∣ m)
    (hr : ∀ p ∈ (m+1).primeFactors, pair61 p) : m%61 = 17 := by
  have hprod := Nat.prod_primeFactors_of_squarefree hs
  obtain ⟨a,b,c,hab,hac,hbc,heq⟩ := Finset.card_eq_three.mp hc
  rw [heq] at hprod hr
  simp [hab,hac,hbc] at hprod
  have ha := hr a (by simp)
  have hb := hr b (by simp)
  have hc' := hr c (by simp)
  have h11 : a*(b*c)%11 = 1 := by rw [hprod]; omega
  have h61 : a*(b*c)%61 = 18 := by
    rw [Nat.mul_mod a _ 11, Nat.mul_mod b _ 11] at h11
    rw [Nat.mul_mod a _ 61, Nat.mul_mod b _ 61]
    rcases ha with ⟨u,v⟩ | ⟨u,v⟩ | ⟨u,v⟩ <;>
      rcases hb with ⟨w,x⟩ | ⟨w,x⟩ | ⟨w,x⟩ <;>
      rcases hc' with ⟨y,z⟩ | ⟨y,z⟩ | ⟨y,z⟩ <;>
      rw [u,w,y] at h11 <;> rw [v,x,z] <;> revert h11 <;> decide
  rw [hprod] at h61
  omega


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  intro c _ _
  let T := (Finset.range 42).biUnion (fun v : ℕ => Nat.divisors (2^(2^v : ℕ) + 1))
  refine ⟨31, T.card, ?_⟩
  intro a S
  dsimp only
  intro _ _ _ _ hS _
  apply Finset.card_le_card
  intro q hq
  obtain ⟨_,qf,s,o,k,_,_,hs,_,six,_,ks,above,_,sf,fork,hall,_,hk,_,hc,h5,h13,h11⟩ :=
    Finset.mem_filter.mp hq
  subst k
  have hr (p : ℕ) (hp : p ∈ (2^1*o+1).primeFactors) : pair61 p := by
    obtain ⟨j,hj⟩ := hall p hp
    apply factor61 p j (Nat.prime_of_mem_primeFactors hp)
      (lt_of_le_of_lt (le_max_right _ _) (fork p hp).1) hj
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h5
      exact h5 hp
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h13
      exact h13 hp
    · exact h11 p hp
  have hm := three61 (2^1*o) sf hc (dvd_mul_of_dvd_right (six 11 (by simp)) _) hr
  have hsmall : s < 15 := by
    by_contra! hs'
    have hprime := (hS _ (above 44 (by decide) (by omega))).1
    have hd : 61 ∣ 2^44*o+1 := by
      rw [show 44 = 43+1 by rfl, pow_add, mul_assoc, Nat.dvd_iff_mod_eq_zero,
        Nat.add_mod, Nat.mul_mod (2^43) _ 61, hm]
      decide
    have ho : 0 < o := by
      by_contra! hz
      have hzero : o = 0 := by omega
      rw [hzero, mul_zero] at hm
      norm_num at hm
    have hbig : 61 < 2^44*o+1 := by
      have h := Nat.mul_le_mul_left (2^44) (show 1 ≤ o from ho)
      norm_num at h ⊢
      omega
    rcases hprime.eq_one_or_self_of_dvd 61 hd with h | h <;> omega
  exact Finset.mem_biUnion.mpr ⟨a.factorization 2, Finset.mem_range.mpr (by omega),
    Nat.mem_divisors.mpr ⟨qf, Nat.succ_ne_zero _⟩⟩
