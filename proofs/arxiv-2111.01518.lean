import OMAStatements.S_arxiv_2111_01518

open Polynomial

private lemma rat_of_not_irrational {x : ℝ} (h : ¬ Irrational x) : ∃ q : ℚ, (q : ℝ) = x := by
  simpa [Irrational, Set.mem_range] using h

private lemma comp_coeff_eq_sum (Q R : ℝ[X]) (i : ℕ) :
    (Q.comp R).coeff i = ∑ k ∈ Finset.range (Q.natDegree + 1), Q.coeff k * (R ^ k).coeff i := by
  conv_lhs => rw [Q.as_sum_range]
  simp only [Polynomial.sum_comp, Polynomial.monomial_comp,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_01518.main := by
  intro P Q p hP hp hLI
  by_contra h
  push Not at h
  set pr : ℝ[X] := p.map (Int.castRingHom ℝ)
  have hpr_deg : pr.natDegree = p.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective p
  have hpr_lc_ne : (p.leadingCoeff : ℝ) ≠ 0 := by
    have hp0 : p ≠ 0 := by
      intro hp0
      rw [hp0, Polynomial.natDegree_zero] at hp
      omega
    exact Int.cast_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp0)
  let D := P.natDegree
  let d := p.natDegree
  let K := D / d
  have hQ_high : ∀ m, ∀ k, K < k → Q.natDegree - k < m → ∃ q : ℚ, (q : ℝ) = Q.coeff k := by
    intro m
    induction m with
    | zero => intro k _ hm; omega
    | succ m ih =>
      intro k hk hlt
      by_cases hgt : Q.natDegree < k
      · exact ⟨0, by simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]⟩
      · have hkd : D < k * d := by
          have hdm := Nat.div_add_mod D d
          have hmod := Nat.mod_lt D (by omega : 0 < d)
          have hk1 : D / d + 1 ≤ k := hk
          nlinarith
        have hidx_pos : 1 ≤ k * d := by omega
        obtain ⟨q_tot, hq_tot⟩ := rat_of_not_irrational (h (k * d) hidx_pos)
        have hP_zero : P.coeff (k * d) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hkd
        have hcomp : (Q.comp pr).coeff (k * d) = (q_tot : ℝ) := by
          rw [hq_tot, Polynomial.coeff_add, hP_zero, zero_add]
        rw [comp_coeff_eq_sum] at hcomp
        have hkd_lt : ∀ j < k, ((pr ^ j).coeff (k * d)) = 0 := by
          intro j hj
          apply Polynomial.coeff_eq_zero_of_natDegree_lt
          calc (pr ^ j).natDegree ≤ j * pr.natDegree := Polynomial.natDegree_pow_le
            _ = j * d := by rw [hpr_deg]
            _ < k * d := Nat.mul_lt_mul_of_pos_right hj (by omega)
        have hself : (pr ^ k).coeff (k * d) = (p.leadingCoeff : ℝ) ^ k := by
          have h1 : pr ^ k = (p ^ k).map (Int.castRingHom ℝ) := (Polynomial.map_pow _ _).symm
          rw [h1, Polynomial.coeff_map]
          have hdeg_pk : (p ^ k).natDegree = k * d := by rw [Polynomial.natDegree_pow]
          rw [← hdeg_pk, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_pow]
          simp
        have hk_mem : k ∈ Finset.range (Q.natDegree + 1) := Finset.mem_range.mpr (by omega)
        rw [← Finset.add_sum_erase _ _ hk_mem] at hcomp
        have hrest_rat : ∃ q_rest : ℚ,
            (q_rest : ℝ) = ∑ j ∈ (Finset.range (Q.natDegree + 1)).erase k,
              Q.coeff j * (pr ^ j).coeff (k * d) := by
          have hterm : ∀ j ∈ (Finset.range (Q.natDegree + 1)).erase k,
              ∃ qj : ℚ, (qj : ℝ) = Q.coeff j * (pr ^ j).coeff (k * d) := by
            intro j hj
            have hne : j ≠ k := (Finset.mem_erase.mp hj).1
            have hjle : j ≤ Q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hj).2)
            by_cases hjk : j < k
            · exact ⟨0, by simp [hkd_lt j hjk]⟩
            · have hkj : k < j := by omega
              obtain ⟨qj, hqj⟩ := ih j (by omega) (by omega)
              have hpow : (pr ^ j).coeff (k * d) = (((p ^ j).coeff (k * d) : ℤ) : ℝ) := by
                rw [← Polynomial.map_pow, Polynomial.coeff_map]; rfl
              refine ⟨qj * ((p ^ j).coeff (k * d) : ℚ), ?_⟩
              rw [hpow, ← hqj]
              push_cast
              ring
          choose f hf using hterm
          refine ⟨∑ j ∈ ((Finset.range (Q.natDegree + 1)).erase k).attach, f j.1 j.2, ?_⟩
          rw [Rat.cast_sum]
          conv_rhs => rw [← Finset.sum_attach]
          exact Finset.sum_congr rfl fun j _ => hf j.1 j.2
        obtain ⟨q_rest, hq_rest⟩ := hrest_rat
        rw [hself, ← hq_rest] at hcomp
        refine ⟨(q_tot - q_rest) / (p.leadingCoeff : ℚ) ^ k, ?_⟩
        push_cast
        have hmul : Q.coeff k * (p.leadingCoeff : ℝ) ^ k = (q_tot : ℝ) - (q_rest : ℝ) := by linarith
        have hne : (p.leadingCoeff : ℝ) ^ k ≠ 0 := pow_ne_zero k hpr_lc_ne
        exact ((eq_div_iff hne).mpr hmul).symm
  let g : Fin (K + 1) → ℝ := fun j => if (j : ℕ) = 0 then 1 else Q.coeff j
  let W : Submodule ℚ ℝ := Submodule.span ℚ (Set.range g)
  let f : Fin (D + 1) → ℝ := fun i => if (i : ℕ) = 0 then (1 : ℝ) else P.coeff i
  have hfW : ∀ i : Fin (D + 1), f i ∈ W := by
    intro i
    by_cases hi0 : (i : ℕ) = 0
    · simp only [f, hi0, ↓reduceIte]
      apply Submodule.subset_span
      exact ⟨⟨0, Nat.succ_pos K⟩, by simp [g]⟩
    · simp only [f, hi0, ↓reduceIte]
      have hi1 : 1 ≤ (i : ℕ) := Nat.pos_of_ne_zero hi0
      obtain ⟨q_tot, hq_tot⟩ := rat_of_not_irrational (h i hi1)
      have htot_mem : ((P + Q.comp pr).coeff i) ∈ W := by
        rw [← hq_tot]
        have h1W : (1 : ℝ) ∈ W := Submodule.subset_span ⟨⟨0, Nat.succ_pos K⟩, by simp [g]⟩
        simpa [Rat.smul_def] using Submodule.smul_mem W q_tot h1W
      have hcomp_mem : (Q.comp pr).coeff i ∈ W := by
        rw [comp_coeff_eq_sum]
        refine Submodule.sum_mem W fun k _ => ?_
        by_cases hk0 : k = 0
        · subst hk0
          have h0 : (pr ^ 0).coeff i = 0 := by
            rw [pow_zero, Polynomial.coeff_one]
            simp [hi0]
          rw [h0, mul_zero]
          exact W.zero_mem
        · have hpow : (pr ^ k).coeff i = (((p ^ k).coeff i : ℤ) : ℝ) := by
            rw [← Polynomial.map_pow, Polynomial.coeff_map]; rfl
          rw [hpow, mul_comm]
          have hsmul : (((p ^ k).coeff i : ℤ) : ℝ) * Q.coeff k =
              (((p ^ k).coeff i : ℤ) : ℚ) • Q.coeff k := by
            rw [Rat.smul_def]; simp
          rw [hsmul]
          refine Submodule.smul_mem W _ ?_
          by_cases hkK : k ≤ K
          · apply Submodule.subset_span
            exact ⟨⟨k, by omega⟩, by simp [g, hk0]⟩
          · obtain ⟨qk, hqk⟩ := hQ_high (Q.natDegree + 1) k (by omega) (by omega)
            rw [← hqk]
            have h1W : (1 : ℝ) ∈ W := Submodule.subset_span ⟨⟨0, Nat.succ_pos K⟩, by simp [g]⟩
            simpa [Rat.smul_def] using Submodule.smul_mem W qk h1W
      have hsub := Submodule.sub_mem W htot_mem hcomp_mem
      simpa [Polynomial.coeff_add] using hsub
  haveI : Module.Finite ℚ W := Module.Finite.span_of_finite ℚ (Set.finite_range g)
  have hcard : D + 1 ≤ K + 1 := by
    let fW : Fin (D + 1) → W := fun i => ⟨f i, hfW i⟩
    have hLIW : LinearIndependent ℚ fW := LinearIndependent.of_comp W.subtype hLI
    have hle1 : D + 1 ≤ Module.finrank ℚ W := by
      have := hLIW.fintype_card_le_finrank
      simpa using this
    have hle2 : Module.finrank ℚ W ≤ K + 1 := by
      have hW : W = Submodule.span ℚ (↑(Finset.univ.image g) : Set ℝ) := by
        simp [W, Finset.coe_image]
      have h1 : Module.finrank ℚ W ≤ (Finset.univ.image g).card := by
        rw [hW]
        simpa using finrank_span_le_card (R := ℚ) (↑(Finset.univ.image g) : Set ℝ)
      calc Module.finrank ℚ W ≤ (Finset.univ.image g).card := h1
        _ ≤ (Finset.univ : Finset (Fin (K + 1))).card := Finset.card_image_le
        _ = K + 1 := by simp
    exact le_trans hle1 hle2
  have hKlt : K < D := Nat.div_lt_self hP (by omega)
  omega
