import OMAReductions.R_ABC_abc_R2

-- Step ABC.abc.R2.H1: hypothesis H1 of reduction ABC.abc.R2
-- Credit: @ehsanmok

namespace OMA.AbcR2H1

lemma rad_pos (n : ℕ) : 0 < ABC.radical n := by
  unfold ABC.radical
  exact Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)

lemma rad_le (n : ℕ) (hn : 0 < n) : ABC.radical n ≤ n :=
  Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

lemma rad_mul_le (x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) :
    ABC.radical (x * y) ≤ ABC.radical x * ABC.radical y := by
  unfold ABC.radical
  rw [Nat.primeFactors_mul hx hy, ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _ (Finset.prod_pos
    (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_inter_left hp)).pos))

lemma sixteen (x y : ZMod 16) :
    x ^ 4 * (y * (x + y + x) * ((x + y) ^ 2 + x ^ 2)) * (x + y) ^ 4 = 0 := by
  revert x y
  decide

end OMA.AbcR2H1

open OMA.AbcR2H1 in
theorem OMA.solution : OMA.R_ABC_abc_R2.H1 := by
  intro a b c ha hb hc hcop hab
  subst hab
  have hac : Nat.Coprime a (a + b) :=
    hcop (by simp) (by simp) (by omega)
  have hE : 0 < a + b + a := by omega
  have hF : 0 < (a + b) ^ 2 + a ^ 2 := by positivity
  have hsum : a ^ 4 + b * (a + b + a) * ((a + b) ^ 2 + a ^ 2) = (a + b) ^ 4 := by ring
  have hAC : Nat.Coprime (a ^ 4) ((a + b) ^ 4) := Nat.Coprime.pow 4 4 hac
  have hAB : Nat.Coprime (a ^ 4) (b * (a + b + a) * ((a + b) ^ 2 + a ^ 2)) := by
    have h := hAC
    rw [← hsum] at h
    exact Nat.coprime_self_add_right.1 h
  have hBC : Nat.Coprime (b * (a + b + a) * ((a + b) ^ 2 + a ^ 2)) ((a + b) ^ 4) := by
    have h := Nat.coprime_add_self_right.2 hAB.symm
    rwa [hsum] at h
  refine ⟨a ^ 4, b * (a + b + a) * ((a + b) ^ 2 + a ^ 2), (a + b) ^ 4, by positivity,
    by positivity, by positivity, ?_, hsum, rfl, rfl, ?_, ?_⟩
  · intro x hx y hy hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hne
        | exact hAC
        | exact hAC.symm
        | exact hAB
        | exact hAB.symm
        | exact hBC
        | exact hBC.symm
  · rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    exact sixteen _ _
  · have hpf : (a ^ 4 * (b * (a + b + a) * ((a + b) ^ 2 + a ^ 2)) * (a + b) ^ 4).primeFactors
        = (a * b * (a + b) * ((a + b + a) * ((a + b) ^ 2 + a ^ 2))).primeFactors := by
      have h1 : a ≠ 0 := by omega
      have h2 : b ≠ 0 := by omega
      have h3 : a + b ≠ 0 := by omega
      have h4 : a + b + a ≠ 0 := by omega
      have h5 : (a + b) ^ 2 + a ^ 2 ≠ 0 := by positivity
      ext p
      simp only [Nat.mem_primeFactors, ne_eq, mul_eq_zero, not_or]
      constructor
      · rintro ⟨hp, hd, -⟩
        refine ⟨hp, ?_, by simp [h1, h2, h3, h4, h5]⟩
        simp only [hp.dvd_mul] at hd ⊢
        rcases hd with (hd | (hd | hd) | hd) | hd
        · exact Or.inl (Or.inl (Or.inl (hp.dvd_of_dvd_pow hd)))
        · exact Or.inl (Or.inl (Or.inr hd))
        · exact Or.inr (Or.inl hd)
        · exact Or.inr (Or.inr hd)
        · exact Or.inl (Or.inr (hp.dvd_of_dvd_pow hd))
      · rintro ⟨hp, hd, -⟩
        refine ⟨hp, ?_, by simp [h1, h2, h3, h4, h5]⟩
        simp only [hp.dvd_mul] at hd ⊢
        rcases hd with ((hd | hd) | hd) | hd | hd
        · exact Or.inl (Or.inl (dvd_pow hd (by norm_num)))
        · exact Or.inl (Or.inr (Or.inl (Or.inl hd)))
        · exact Or.inr (dvd_pow hd (by norm_num))
        · exact Or.inl (Or.inr (Or.inl (Or.inr hd)))
        · exact Or.inl (Or.inr (Or.inr hd))
    have hrad : ABC.radical (a ^ 4 * (b * (a + b + a) * ((a + b) ^ 2 + a ^ 2)) * (a + b) ^ 4)
        = ABC.radical (a * b * (a + b) * ((a + b + a) * ((a + b) ^ 2 + a ^ 2))) := by
      unfold ABC.radical
      rw [hpf]
    have hD : (a + b + a) * ((a + b) ^ 2 + a ^ 2) ≤ 4 * (a + b) ^ 3 := by
      have e1 : a + b + a ≤ 2 * (a + b) := by omega
      have e2 : (a + b) ^ 2 + a ^ 2 ≤ 2 * (a + b) ^ 2 := by
        have : a ^ 2 ≤ (a + b) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      calc (a + b + a) * ((a + b) ^ 2 + a ^ 2) ≤ 2 * (a + b) * (2 * (a + b) ^ 2) :=
            Nat.mul_le_mul e1 e2
        _ = 4 * (a + b) ^ 3 := by ring
    rw [hrad]
    calc ABC.radical (a * b * (a + b) * ((a + b + a) * ((a + b) ^ 2 + a ^ 2)))
        ≤ ABC.radical (a * b * (a + b)) * ABC.radical ((a + b + a) * ((a + b) ^ 2 + a ^ 2)) :=
          rad_mul_le _ _ (by positivity) (by positivity)
      _ ≤ ABC.radical (a * b * (a + b)) * ((a + b + a) * ((a + b) ^ 2 + a ^ 2)) :=
          Nat.mul_le_mul_left _ (rad_le _ (by positivity))
      _ ≤ ABC.radical (a * b * (a + b)) * (4 * (a + b) ^ 3) := Nat.mul_le_mul_left _ hD
      _ = 4 * (a + b) ^ 3 * ABC.radical (a * b * (a + b)) := by ring
