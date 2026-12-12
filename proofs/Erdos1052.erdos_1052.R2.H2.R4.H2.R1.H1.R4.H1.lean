import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R4

/-! A marked prime valuation detects square divisors above the cutoff. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R4.H1 := by
  intro c x hc hx htest q hq hcq htwo hd
  let g : ℕ →* ℕ := {
    toFun := fun n => if n = 0 then 0 else 2 ^ n.factorization q
    map_one' := by simp
    map_mul' := by
      intro a b
      by_cases ha : a = 0
      · simp [ha]
      by_cases hb : b = 0
      · simp [hb]
      simp [ha, hb, Nat.factorization_mul ha hb, pow_add] }
  have gpos (n : ℕ) (hn : 0 < n) : 0 < g n := by
    change 0 < if n = 0 then 0 else 2 ^ n.factorization q
    rw [if_neg hn.ne']
    positivity
  have small (n : ℕ) (hn : 0 < n) (hlt : n < q) : g n = 1 := by
    have hnd : ¬ q ∣ n := fun h => (Nat.not_le_of_gt hlt) (Nat.le_of_dvd hn h)
    simp [g, hn.ne', Nat.factorization_eq_zero_of_not_dvd hnd]
  have gq : g q = 2 := by simp [g, hq.ne_zero, hq.factorization_self]
  have hb := htest q g (small 2 (by decide) htwo) gpos (by
    intro p hp _
    have h := gpos (1 + p) (by omega)
    by_cases he : p = q
    · subst p
      simp [gq]
      omega
    · have gp : g p = 1 := by
        simp [g, hp.ne_zero, hp.factorization, Ne.symm he]
      simpa [he, gp] using (show 1 ≤ g (1 + p) by omega))
  rw [small c hc hcq] at hb
  obtain ⟨k, rfl⟩ := hd
  have hk : k ≠ 0 := by rintro rfl; simp at hx
  have hpos := gpos k (Nat.pos_of_ne_zero hk)
  rw [map_mul, map_pow, gq] at hb
  omega
