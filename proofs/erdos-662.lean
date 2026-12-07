import OMAStatements.S_erdos_662

namespace OMA.S_erdos_662

/-- `|m + n ω|² = m² + m n + n²`. -/
lemma normSq_lattice (m n : ℤ) :
    ‖(m : ℂ) + (n : ℂ) * omega‖ ^ 2 = (m : ℝ) ^ 2 + m * n + (n : ℝ) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [omega, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]
  ring

/-- Only the six nearest neighbours lie at distance in `(0, 1]`. -/
lemma f_one_le : f 1 ≤ 6 := by
  let T : Set ℂ := {1, -1, omega, -omega, omega - 1, 1 - omega}
  have hsub : {z : ℂ | z ∈ triangularLattice ∧ 0 < dist z (0 : ℂ) ∧ dist z (0 : ℂ) ≤ 1} ⊆ T := by
    rintro z ⟨⟨m, n, rfl⟩, hpos, hle⟩
    rw [dist_zero_right] at hpos hle
    have hsq := normSq_lattice m n
    have h1 : (m : ℝ) ^ 2 + m * n + (n : ℝ) ^ 2 ≤ 1 := by nlinarith [norm_nonneg ((m : ℂ) + n * omega)]
    have h0 : 0 < (m : ℝ) ^ 2 + m * n + (n : ℝ) ^ 2 := by nlinarith
    have h1' : m ^ 2 + m * n + n ^ 2 ≤ 1 := by exact_mod_cast h1
    have h0' : 0 < m ^ 2 + m * n + n ^ 2 := by exact_mod_cast h0
    have hm : -1 ≤ m ∧ m ≤ 1 := by constructor <;> nlinarith [sq_nonneg (m + 2 * n), sq_nonneg n]
    have hn : -1 ≤ n ∧ n ≤ 1 := by constructor <;> nlinarith [sq_nonneg (2 * m + n), sq_nonneg m]
    obtain ⟨hm1, hm2⟩ := hm
    obtain ⟨hn1, hn2⟩ := hn
    simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff]
    interval_cases m <;> interval_cases n <;>
      first | (norm_num at h0'; done) | (norm_num at h1'; done) | (norm_num; done) |
        (norm_num [sub_eq_add_neg, add_comm])
  calc f 1 ≤ T.ncard := Set.ncard_le_ncard hsub (Set.toFinite T)
    _ ≤ 6 := by
      simp only [T]
      refine (Set.ncard_insert_le _ _).trans ?_
      refine Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans ?_)
      refine Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans ?_)
      refine Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans ?_)
      refine Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans ?_)
      rw [Set.ncard_singleton]

lemma dist_nat (a b : ℕ) : dist (a : ℂ) (b : ℂ) = |(a : ℝ) - b| := by
  rw [Complex.dist_eq, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]

end OMA.S_erdos_662

open OMA.S_erdos_662 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_erdos_662.main) := by
  intro h
  obtain ⟨N, hN⟩ := h 1
  have hcount := hN (N + 8) (by omega) (fun i => ((i : ℕ) : ℂ)) (by
    intro i j hij
    rw [dist_nat]
    have hij' : (i : ℕ) ≠ j := fun e => hij (Fin.ext e)
    rcases Nat.lt_or_gt_of_ne hij' with hlt | hlt
    · have : ((i : ℕ) : ℝ) + 1 ≤ j := by exact_mod_cast hlt
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    · have : ((j : ℕ) : ℝ) + 1 ≤ i := by exact_mod_cast hlt
      rw [abs_of_nonneg (by linarith)]
      linarith)
  let g : Fin 7 → Fin (N + 8) × Fin (N + 8) := fun k => (⟨k, by omega⟩, ⟨k + 1, by omega⟩)
  have hg : Function.Injective g := by
    intro a b hab
    simp only [g, Prod.mk.injEq, Fin.mk.injEq] at hab
    exact Fin.ext hab.1
  have hsub : Finset.univ.image g ⊆ (Finset.univ : Finset (Fin (N + 8) × Fin (N + 8))).filter
      (fun p => p.1 < p.2 ∧ dist ((p.1 : ℕ) : ℂ) ((p.2 : ℕ) : ℂ) ≤ 1) := by
    intro p hp
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
    refine ⟨Fin.mk_lt_mk.2 (by omega), ?_⟩
    rw [dist_nat]
    push_cast
    rw [show ((k : ℕ) : ℝ) - ((k : ℕ) + 1) = -1 by ring]
    norm_num
  have h7 : 7 ≤ ((Finset.univ : Finset (Fin (N + 8) × Fin (N + 8))).filter
      (fun p => p.1 < p.2 ∧ dist ((p.1 : ℕ) : ℂ) ((p.2 : ℕ) : ℂ) ≤ 1)).card := by
    calc 7 = (Finset.univ.image g).card := by
          rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := Finset.card_le_card hsub
  have := f_one_le
  omega
