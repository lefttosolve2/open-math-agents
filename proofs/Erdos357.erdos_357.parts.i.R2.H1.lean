import OMAReductions.R_Erdos357_erdos_357_parts_i_R2

/-! Equal sums on two different nonempty intervals contradict distinctness of consecutive sums. -/

open Filter Finset

theorem OMA.solution : OMA.R_Erdos357_erdos_357_parts_i_R2.H1 := by
  intro collision
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  have hMpos : 0 < M := by
    exact_mod_cast (div_pos one_pos hε).trans hM
  have hscale := (div_lt_iff₀ hε).mp hM
  obtain ⟨N, hN⟩ := collision M hMpos
  filter_upwards [eventually_ge_atTop N] with n hn
  simp only [Real.norm_natCast]
  have bound : Erdos357.f n ≤ ⌊ε * n⌋₊ := by
    unfold Erdos357.f
    apply csSup_le'
    rintro k ⟨a, hrange, ha, hdist⟩
    have hr (i : Fin k) : 1 ≤ a i ∧ a i ≤ n := hrange ⟨i, rfl⟩
    let b := fun i => (a i).toNat
    have hb (i : Fin k) : (b i : ℤ) = a i := Int.toNat_of_nonneg (by have := hr i; omega)
    have hk : M * k ≤ n := by
      by_contra! hdense
      have hmono : StrictMono b := by
        intro i j hij
        have h := ha hij
        have := hb i
        have := hb j
        omega
      have hbounds (i : Fin k) : 1 ≤ b i ∧ b i ≤ n := by
        have := hb i
        have := hr i
        omega
      obtain ⟨u, v, s, t, huv, hst, hne, hsum⟩ := hN n hn k hdense b hmono hbounds
      have hint := congrArg (fun m : ℕ => (m : ℤ)) hsum
      simp only [Nat.cast_sum, hb] at hint
      have inter (i j : Fin k) : ((Icc i j : Finset (Fin k)) : Set (Fin k)).OrdConnected := by
        simpa only [coe_Icc] using (Set.ordConnected_Icc (a := i) (b := j))
      have same := hdist (inter u v) (inter s t) hint
      have eqs := (Set.Icc_eq_Icc_iff huv).mp (by
        simpa only [coe_Icc] using congrArg (fun J : Finset (Fin k) => (J : Set (Fin k))) same)
      exact hne.elim (fun h => h eqs.1) (fun h => h eqs.2)
    apply Nat.le_floor
    have hcast : (M : ℝ) * k ≤ n := by exact_mod_cast hk
    nlinarith [mul_le_mul_of_nonneg_right hscale.le (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_left hcast hε.le]
  exact (Nat.cast_le.mpr bound).trans (Nat.floor_le (by positivity))
