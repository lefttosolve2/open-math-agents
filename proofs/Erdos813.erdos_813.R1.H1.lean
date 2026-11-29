import OMAReductions.R_Erdos813_erdos_813_R1

-- Credit: @Oceanswave
/-! Pure-`ℕ` dual-power clique-number bounds, `EverySevenHasTriangle` unpacking, and `=O[atTop]`
bridge (`Erdos813.erdos_813.R1.H1`). -/

open Filter Asymptotics SimpleGraph
open scoped Classical

private lemma everySeven_iff {n : ℕ} (G : SimpleGraph (Fin n)) :
    Erdos813.EverySevenHasTriangle G ↔
    ∀ S : Finset (Fin n), S.card = 7 → ∃ u ∈ S, ∃ v ∈ S, ∃ w ∈ S,
      G.Adj u v ∧ G.Adj v w ∧ G.Adj u w := by
  constructor
  · intro h S hS
    obtain ⟨t, htS, htclq, ht3⟩ := h S hS
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp ht3
    refine ⟨u, htS (by simp), v, htS (by simp), w, htS (by simp),
      htclq (by simp) (by simp) huv, htclq (by simp) (by simp) hvw, htclq (by simp) (by simp) huw⟩
  · intro h S hS
    obtain ⟨u, hu, v, hv, w, hw, huv, hvw, huw⟩ := h S hS
    have huv_ne : u ≠ v := G.ne_of_adj huv
    have hvw_ne : v ≠ w := G.ne_of_adj hvw
    have huw_ne : u ≠ w := G.ne_of_adj huw
    refine ⟨{u, v, w}, ?_, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      all_goals try exact (hxy rfl).elim
      · exact huv
      · exact huw
      · exact huv.symm
      · exact hvw
      · exact huw.symm
      · exact hvw.symm
    · rw [Finset.card_insert_of_notMem (by simp [huv_ne, huw_ne]),
        Finset.card_insert_of_notMem (by simp [hvw_ne]), Finset.card_singleton]

theorem OMA.solution : OMA.R_Erdos813_erdos_813_R1.H1 := by
  rintro ⟨⟨a, K₁, N₁, ha1, hK₁, hlow⟩, ⟨b, K₂, N₂, hb3, hK₂, hup⟩⟩
  refine ⟨1 / (a : ℝ), by positivity, 1 / (b : ℝ), by positivity, ?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨(K₁ : ℝ), ?_⟩
    rw [eventually_atTop]
    refine ⟨max N₁ 1, fun n hn => ?_⟩
    have hnN : N₁ ≤ n := (le_max_left _ _).trans hn
    have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hne : {k : ℕ | ∃ G : SimpleGraph (Fin n), Erdos813.EverySevenHasTriangle G ∧ G.cliqueNum = k}.Nonempty :=
      ⟨(⊤ : SimpleGraph (Fin n)).cliqueNum, ⊤, Erdos813.everySevenHasTriangle_top n, rfl⟩
    obtain ⟨G, hG7, hGclq⟩ := Nat.sInf_mem hne
    obtain ⟨C, hCclq, hCpow⟩ := hlow n hnN G ((everySeven_iff G).mp hG7)
    have hC_isClique : G.IsClique (C : Set (Fin n)) := fun u hu v hv hne =>
      hCclq u (Finset.mem_coe.mp hu) v (Finset.mem_coe.mp hv) hne
    have hC_le : C.card ≤ Erdos813.h n := by
      unfold Erdos813.h
      rw [← hGclq]
      exact hC_isClique.card_le_cliqueNum
    have hpow_h : n ^ (a + 3) ≤ (K₁ * Erdos813.h n) ^ (3 * a) :=
      hCpow.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left K₁ hC_le) _)
    have hpow_r : (n : ℝ) ^ (a + 3) ≤ ((K₁ : ℝ) * (Erdos813.h n : ℝ)) ^ (3 * a) := by
      exact_mod_cast hpow_h
    have ha_r : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have hpow_eq : ((n : ℝ) ^ (1 / 3 + 1 / (a : ℝ))) ^ (3 * a) = (n : ℝ) ^ (a + 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      have hexp : (1 / 3 + 1 / (a : ℝ)) * ((3 * a : ℕ) : ℝ) = ((a + 3 : ℕ) : ℝ) := by
        push_cast; field_simp
      rw [hexp, Real.rpow_natCast]
    have hle_base : (n : ℝ) ^ (1 / 3 + 1 / (a : ℝ)) ≤ (K₁ : ℝ) * (Erdos813.h n : ℝ) := by
      by_contra hgt
      push Not at hgt
      have hlt_pow := pow_lt_pow_left₀ hgt (by positivity : (0 : ℝ) ≤ (K₁ : ℝ) * (Erdos813.h n : ℝ))
        (by omega : 3 * a ≠ 0)
      rw [hpow_eq] at hlt_pow
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hn_pos.le _),
      Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact hle_base
  · rw [Asymptotics.isBigO_iff]
    refine ⟨(K₂ : ℝ), ?_⟩
    rw [eventually_atTop]
    refine ⟨max N₂ 1, fun n hn => ?_⟩
    have hnN : N₂ ≤ n := (le_max_left _ _).trans hn
    have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    obtain ⟨G, hG7, hGclq_le⟩ := hup n hnN
    have hh_le : Erdos813.h n ≤ G.cliqueNum :=
      Nat.sInf_le ⟨G, (everySeven_iff G).mpr hG7, rfl⟩
    obtain ⟨C, hC_isN⟩ := G.exists_isNClique_cliqueNum
    have hC_pow : G.cliqueNum ^ (2 * b) ≤ K₂ ^ (2 * b) * n ^ (b - 2) := by
      rw [← hC_isN.card_eq]
      exact hGclq_le C fun u hu v hv hne => hC_isN.isClique (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) hne
    have hh_pow : (Erdos813.h n) ^ (2 * b) ≤ K₂ ^ (2 * b) * n ^ (b - 2) :=
      (Nat.pow_le_pow_left hh_le _).trans hC_pow
    have hh_pow_r : (Erdos813.h n : ℝ) ^ (2 * b) ≤ ((K₂ : ℝ) * (n : ℝ) ^ (1 / 2 - 1 / (b : ℝ))) ^ (2 * b) := by
      have hb_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
      have hrhs_eq : ((K₂ : ℝ) * (n : ℝ) ^ (1 / 2 - 1 / (b : ℝ))) ^ (2 * b) =
          (K₂ : ℝ) ^ (2 * b) * (n : ℝ) ^ (b - 2) := by
        rw [mul_pow]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
        have hexp : (1 / 2 - 1 / (b : ℝ)) * ((2 * b : ℕ) : ℝ) = ((b - 2 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 2 ≤ b)]
          push_cast; field_simp
        rw [hexp, Real.rpow_natCast]
      rw [hrhs_eq]
      exact_mod_cast hh_pow
    have hle_base : (Erdos813.h n : ℝ) ≤ (K₂ : ℝ) * (n : ℝ) ^ (1 / 2 - 1 / (b : ℝ)) := by
      by_contra hgt
      push Not at hgt
      have hlt_pow := pow_lt_pow_left₀ hgt (by positivity : (0 : ℝ) ≤ (K₂ : ℝ) * (n : ℝ) ^ (1 / 2 - 1 / (b : ℝ)))
        (by omega : 2 * b ≠ 0)
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
    exact hle_base
