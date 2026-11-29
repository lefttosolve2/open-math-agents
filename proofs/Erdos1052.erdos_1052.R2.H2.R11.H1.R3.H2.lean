import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R3

/-! Finiteness of bounded-length products by Dickson’s lemma. -/
private def factor (p : ℕ) : ℚ := (p + 1 : ℚ) / p

private lemma factor_le {p q : ℕ} (hp : 0 < p) (h : p ≤ q) :
    factor q ≤ factor p := by
  have hq : 0 < q := lt_of_lt_of_le hp h
  unfold factor
  apply (div_le_div_iff₀ (by exact_mod_cast hq) (by exact_mod_cast hp)).2
  have h' : (p : ℚ) ≤ q := by exact_mod_cast h
  nlinarith

private lemma fixedSize (k : ℕ) (r : ℚ) :
    {a : ℕ | ∃ v : Fin k → ℕ, (∀ i, 0 < v i) ∧
      factor (2^a) * (∏ i, factor (v i)) = r}.Finite := by
  classical
  by_contra hinf
  let e := Set.Infinite.natEmbedding _ hinf
  choose v hv he using fun n => (e n).property
  obtain ⟨i, j, hij, h⟩ := wellQuasiOrdered_le
    (fun n => ((e n).val, v n) : ℕ → ℕ × (Fin k → ℕ))
  have hne : (e i).val ≠ (e j).val := fun eq =>
    hij.ne (e.injective (Subtype.ext eq))
  have hab := lt_of_le_of_ne h.1 hne
  have hp : (2:ℕ)^(e i).val < 2^(e j).val := Nat.pow_lt_pow_right (by decide) hab
  have hf : factor (2^(e j).val) < factor (2^(e i).val) := by
    unfold factor
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    rw [add_mul, add_mul, one_mul, one_mul, mul_comm]
    apply add_lt_add_right
    exact_mod_cast hp
  have hprod : (∏ t, factor (v j t)) ≤ ∏ t, factor (v i t) := by
    apply Finset.prod_le_prod
    · intro t _
      unfold factor
      positivity
    · exact fun t _ => factor_le (hv i t) (h.2 t)
  have hpos : 0 < ∏ t, factor (v j t) := by
    apply Finset.prod_pos
    intro t _
    have := hv j t
    unfold factor
    positivity
  have hc := mul_lt_mul_of_pos_right hf hpos
  have hd := mul_le_mul_of_nonneg_left hprod (show 0 ≤ factor (2^(e i).val) by
    unfold factor
    positivity)
  exact (lt_of_lt_of_le hc hd).ne ((he j).trans (he i).symm)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R3.H2 := by
  classical
  intro C D K hC hD
  apply (Set.finite_iUnion (fun k : Fin (K+1) => fixedSize k.val (2*D/C))).subset
  rintro a ⟨P, hk, hp, eqn⟩
  apply Set.mem_iUnion.mpr
  refine ⟨⟨P.card, by omega⟩, ?_⟩
  let e := (Fintype.equivFinOfCardEq (show Fintype.card P = P.card by simp)).symm
  refine ⟨fun i => (e i).val, fun i => hp _ (e i).property, ?_⟩
  rw [e.prod_comp (fun t : P => factor t.val), Finset.prod_coe_sort]
  unfold factor
  rw [Finset.prod_div_distrib]
  have hn : (∏ p ∈ P, (p : ℚ)) ≠ 0 :=
    ne_of_gt (Finset.prod_pos fun p h => by exact_mod_cast hp p h)
  have hc : (C : ℚ) ≠ 0 := by exact_mod_cast hC.ne'
  push_cast
  field_simp
  rw [pow_succ] at eqn
  have he : ((2:ℚ)^a+1)*C*(∏ p ∈ P, ((p:ℚ)+1)) =
      2^a*2*D*(∏ p ∈ P, (p:ℚ)) := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_prod] using congrArg (fun n : ℕ => (n : ℚ)) eqn
  linarith only [he]
