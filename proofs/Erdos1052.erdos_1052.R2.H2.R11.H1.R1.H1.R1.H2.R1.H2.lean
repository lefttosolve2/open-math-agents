import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1_H1_R1_H2_R1

/-! Finiteness of bounded-length products by Dickson’s lemma. -/
private def factor (n : ℕ) : ℚ := ((n : ℚ) + 1) / n

private lemma factor_pos {n : ℕ} (hn : 0 < n) : 0 < factor n := by
  unfold factor
  positivity

private lemma factor_lt {n m : ℕ} (hn : 0 < n) (h : n < m) : factor m < factor n := by
  have hm : 0 < m := lt_trans hn h
  unfold factor
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  have hh : (n : ℚ) < m := by exact_mod_cast h
  linarith

private def hits (d : ℕ) : Set ℕ := {a | ∃ v : Fin d → ℕ,
  (∀ i, 0 < v i) ∧ factor (2 ^ a) * (∏ i, factor (v i)) = 19683 / 16384}

private lemma hits_finite (d : ℕ) : (hits d).Finite := by
  classical
  by_contra hinf
  let e := Set.Infinite.natEmbedding (hits d) hinf
  have hv (n : ℕ) := (e n).property
  change ∀ n, ∃ v : Fin d → ℕ, _ at hv
  choose v hpos heq using hv
  obtain ⟨i, j, hij, hle⟩ := wellQuasiOrdered_le (fun n => ((e n).val, v n))
  have hne : (e i).val ≠ (e j).val := fun h => hij.ne (e.injective (Subtype.ext h))
  have ha := lt_of_le_of_ne hle.1 hne
  have hp : factor (2 ^ (e j).val) < factor (2 ^ (e i).val) :=
    factor_lt (by positivity) (Nat.pow_lt_pow_right (by decide) ha)
  have hprod : (∏ t, factor (v j t)) ≤ ∏ t, factor (v i t) := by
    apply Finset.prod_le_prod
    · intro t _
      exact (factor_pos (hpos j t)).le
    · intro t _
      rcases (hle.2 t).lt_or_eq with h | h
      · exact (factor_lt (hpos i t) h).le
      · exact (congrArg factor h).symm.le
  have hlt := mul_lt_mul_of_pos_right hp (Finset.prod_pos (s := Finset.univ) fun t _ => factor_pos (hpos j t))
  have hle' := mul_le_mul_of_nonneg_left hprod (factor_pos (n := 2 ^ (e i).val) (by positivity)).le
  exact (lt_of_lt_of_le hlt hle').ne ((heq j).trans (heq i).symm)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1_H1_R1_H2_R1.H2 := by
  classical
  intro k
  apply ((Finset.range (k + 1)).finite_toSet.biUnion (fun d _ => hits_finite d)).subset
  rintro a ⟨P, hcard, hprime, heq⟩
  apply Set.mem_iUnion₂.mpr
  refine ⟨P.card, Finset.mem_range.mpr (by omega), ?_⟩
  let e : Fin P.card ≃ P := (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨fun i => (e i).val, fun i => (hprime _ (e i).property).1.pos, ?_⟩
  rw [Fintype.prod_equiv e _ (fun p : P => factor p.val) (fun _ => rfl),
    Finset.prod_coe_sort]
  unfold factor
  rw [Finset.prod_div_distrib]
  have hden : (∏ p ∈ P, (p : ℚ)) ≠ 0 :=
    (Finset.prod_pos (s := P) fun p hp => (by exact_mod_cast (hprime p hp).1.pos : (0 : ℚ) < (p : ℚ))).ne'
  have he : (((2 : ℚ) ^ a + 1) * 2 ^ 15 * ∏ p ∈ P, ((p : ℚ) + 1)) =
      2 ^ (a + 1) * 19683 * ∏ p ∈ P, (p : ℚ) := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_prod, Nat.cast_one, Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : ℚ)) heq
  push_cast
  field_simp
  rw [pow_succ (2 : ℚ) a] at he
  linarith

