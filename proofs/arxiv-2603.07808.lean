import OMAStatements.S_arxiv_2603_07808

private def P7 : Fin 48 → Fin 6 → ℤ := ![
  ![0, 5, 3, 4, 0, 0],
  ![3, 0, 0, -5, -4, 0],
  ![4, 5, -3, 0, 0, 0],
  ![-4, 5, -3, 0, 0, 0],
  ![-5, 0, 0, -3, -4, 0],
  ![0, 0, 4, 0, 3, -5],
  ![0, 0, 4, 0, -5, -3],
  ![-5, 0, 0, -3, 4, 0],
  ![0, 4, 0, 0, -3, -5],
  ![0, -5, -3, 4, 0, 0],
  ![0, -4, 0, 0, 5, -3],
  ![0, -4, 0, 0, -5, 3],
  ![-5, 0, 0, 3, 0, 4],
  ![-5, 0, 0, 3, 0, -4],
  ![0, 0, 4, 0, -3, 5],
  ![3, 0, 0, 5, 0, 4],
  ![0, 3, -5, 4, 0, 0],
  ![3, 0, 0, -5, 4, 0],
  ![4, -3, -5, 0, 0, 0],
  ![0, 4, 0, 0, 3, 5],
  ![0, 0, 4, 0, 5, 3],
  ![4, 3, 5, 0, 0, 0],
  ![3, 0, 0, 5, 0, -4],
  ![0, 3, -5, -4, 0, 0],
  ![0, -5, -3, -4, 0, 0],
  ![-3, 0, 0, 5, 4, 0],
  ![-4, -5, 3, 0, 0, 0],
  ![4, -5, 3, 0, 0, 0],
  ![5, 0, 0, 3, 4, 0],
  ![0, 0, -4, 0, -3, 5],
  ![0, 0, -4, 0, 5, 3],
  ![5, 0, 0, 3, -4, 0],
  ![0, -4, 0, 0, 3, 5],
  ![0, 5, 3, -4, 0, 0],
  ![0, 4, 0, 0, -5, 3],
  ![0, 4, 0, 0, 5, -3],
  ![5, 0, 0, -3, 0, -4],
  ![5, 0, 0, -3, 0, 4],
  ![0, 0, -4, 0, 3, -5],
  ![-3, 0, 0, -5, 0, -4],
  ![0, -3, 5, -4, 0, 0],
  ![-3, 0, 0, 5, -4, 0],
  ![-4, 3, 5, 0, 0, 0],
  ![0, -4, 0, 0, -3, -5],
  ![0, 0, -4, 0, -5, -3],
  ![-4, -3, -5, 0, 0, 0],
  ![-3, 0, 0, -5, 0, 4],
  ![0, -3, 5, 4, 0, 0]]

private def b7 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![-1, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0; 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, -1; 0, 0, 0, 0, 1, 0]

private def c7 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, -1; 0, -1, 0, 0, 0, 0; 0, 0, 0, -1, 0, 0; -1, 0, 0, 0, 0, 0]

private def bImg : Fin 48 → Fin 48 := ![0, 39, 3, 2, 36, 20, 5, 37, 35, 9, 32, 43, 31, 28, 6, 41, 16, 46, 45, 34, 14, 42, 25, 23, 24, 15, 27, 26, 12, 44, 29, 13, 11, 33, 8, 19, 7, 4, 30, 17, 40, 22, 21, 10, 38, 18, 1, 47]
private def cImg : Fin 48 → Fin 48 := ![1, 10, 39, 46, 32, 21, 27, 19, 40, 41, 0, 9, 29, 14, 18, 44, 4, 35, 13, 23, 2, 36, 6, 7, 25, 34, 15, 22, 8, 45, 3, 43, 16, 17, 24, 33, 5, 38, 42, 20, 28, 11, 37, 47, 26, 12, 30, 31]

private lemma P_eq_P7 : ∀ (i : Fin 48) (k : Fin 6), OMA.S_arxiv_2603_07808.P i k = (P7 i k : ℚ) / 7 := by
  decide +kernel

private lemma b_eq_b7 : ∀ (r k : Fin 6), OMA.S_arxiv_2603_07808.b r k = (b7 r k : ℚ) := by
  intro r k
  fin_cases r <;> fin_cases k <;> norm_num [OMA.S_arxiv_2603_07808.b, b7]

private lemma c_eq_c7 : ∀ (r k : Fin 6), OMA.S_arxiv_2603_07808.c r k = (c7 r k : ℚ) := by
  intro r k
  fin_cases r <;> fin_cases k <;> norm_num [OMA.S_arxiv_2603_07808.c, c7]

private lemma dot_eq (i j : Fin 48) :
    OMA.S_arxiv_2603_07808.P i ⬝ᵥ OMA.S_arxiv_2603_07808.P j = ((P7 i ⬝ᵥ P7 j : ℤ) : ℚ) / 49 := by
  unfold dotProduct
  simp only [P_eq_P7, Int.cast_sum, Int.cast_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma adj_iff_int (t : ℤ) (i j : Fin 48) :
    (OMA.S_arxiv_2603_07808.G ((t : ℚ) / 49)).Adj i j ↔ i ≠ j ∧ t < P7 i ⬝ᵥ P7 j := by
  show (i ≠ j ∧ (t : ℚ) / 49 < OMA.S_arxiv_2603_07808.P i ⬝ᵥ OMA.S_arxiv_2603_07808.P j) ↔ _
  rw [dot_eq]
  constructor <;> rintro ⟨hne, hlt⟩ <;> refine ⟨hne, ?_⟩
  · have hq : (t : ℚ) < ((P7 i ⬝ᵥ P7 j : ℤ) : ℚ) := by linarith
    exact_mod_cast hq
  · have hq : (t : ℚ) < ((P7 i ⬝ᵥ P7 j : ℤ) : ℚ) := by exact_mod_cast hlt
    linarith

private lemma deg_eq_int (t : ℤ) (i : Fin 48) :
    (OMA.S_arxiv_2603_07808.G ((t : ℚ) / 49)).degree i =
      (Finset.univ.filter fun j : Fin 48 => i ≠ j ∧ t < P7 i ⬝ᵥ P7 j).card := by
  rw [SimpleGraph.degree]
  congr 1
  ext j
  simp [SimpleGraph.mem_neighborFinset, adj_iff_int]

private lemma reg_and_edges (t : ℤ) (d : ℕ)
    (hdeg : ∀ i : Fin 48, (Finset.univ.filter fun j : Fin 48 => i ≠ j ∧ t < P7 i ⬝ᵥ P7 j).card = d) :
    (OMA.S_arxiv_2603_07808.G ((t : ℚ) / 49)).IsRegularOfDegree d ∧
    (OMA.S_arxiv_2603_07808.G ((t : ℚ) / 49)).edgeFinset.card = 24 * d := by
  have hreg : (OMA.S_arxiv_2603_07808.G ((t : ℚ) / 49)).IsRegularOfDegree d := by
    intro i; rw [deg_eq_int]; exact hdeg i
  refine ⟨hreg, ?_⟩
  have hhs := (OMA.S_arxiv_2603_07808.G ((t : ℚ) / 49)).sum_degrees_eq_twice_card_edges
  have hsum : ∑ i : Fin 48, (OMA.S_arxiv_2603_07808.G ((t : ℚ) / 49)).degree i = 48 * d := by
    simp [hreg.degree_eq]
  omega

private lemma check_norm : ∀ i : Fin 48, P7 i ⬝ᵥ P7 i = 50 := by decide +kernel
private lemma check_anti : ∀ (i : Fin 48) (k : Fin 6), P7 (i + 24) k = -P7 i k := by decide +kernel
private lemma check_supp : ∀ i j : Fin 48, ∃ k : Fin 6, P7 i k ≠ 0 ∧ P7 j k ≠ 0 := by decide +kernel
private lemma check_nz : ∀ i j : Fin 48, i ≠ j → P7 i ⬝ᵥ P7 j ≠ 0 := by decide +kernel
private lemma check_deg0 : ∀ i : Fin 48, (Finset.univ.filter fun j : Fin 48 => i ≠ j ∧ (0 : ℤ) < P7 i ⬝ᵥ P7 j).card = 23 := by decide +kernel
private lemma check_disj0 : ∀ i j : Fin 48, ¬ ((i ≠ j ∧ (0 : ℤ) < P7 i ⬝ᵥ P7 j) ∧ (i + 24 ≠ j ∧ (0 : ℤ) < P7 (i + 24) ⬝ᵥ P7 j)) := by decide +kernel
private lemma check_deg19 : ∀ i : Fin 48, (Finset.univ.filter fun j : Fin 48 => i ≠ j ∧ (19 : ℤ) < P7 i ⬝ᵥ P7 j).card = 10 := by decide +kernel
private lemma check_deg17 : ∀ i : Fin 48, (Finset.univ.filter fun j : Fin 48 => i ≠ j ∧ (17 : ℤ) < P7 i ⬝ᵥ P7 j).card = 11 := by decide +kernel
private lemma check_deg15 : ∀ i : Fin 48, (Finset.univ.filter fun j : Fin 48 => i ≠ j ∧ (15 : ℤ) < P7 i ⬝ᵥ P7 j).card = 15 := by decide +kernel
private lemma check_deg11 : ∀ i : Fin 48, (Finset.univ.filter fun j : Fin 48 => i ≠ j ∧ (11 : ℤ) < P7 i ⬝ᵥ P7 j).card = 23 := by decide +kernel
private lemma check_b : ∀ (i : Fin 48) (r : Fin 6), Matrix.mulVec b7 (P7 i) r = P7 (bImg i) r := by decide +kernel
private lemma check_c : ∀ (i : Fin 48) (r : Fin 6), Matrix.mulVec c7 (P7 i) r = P7 (cImg i) r := by decide +kernel

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_07808.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; rw [dot_eq, check_norm]; norm_num
  · intro i; ext k; simp [P_eq_P7, check_anti, neg_div]
  · intro i j; rcases check_supp i j with ⟨k, h1, h2⟩
    exact ⟨k, by rw [P_eq_P7]; exact div_ne_zero (Int.cast_ne_zero.mpr h1) (by norm_num), by rw [P_eq_P7]; exact div_ne_zero (Int.cast_ne_zero.mpr h2) (by norm_num)⟩
  · intro i j hij; rw [dot_eq]; exact div_ne_zero (Int.cast_ne_zero.mpr (check_nz i j hij)) (by norm_num)
  · have h0 : (0 : ℚ) = ((0 : ℤ) : ℚ) / 49 := by norm_num
    rw [h0]
    refine ⟨(reg_and_edges 0 23 check_deg0).1, ?_⟩
    intro i j h; rw [adj_iff_int, adj_iff_int] at h; exact check_disj0 i j h
  · simpa using reg_and_edges 19 10 check_deg19
  · simpa using reg_and_edges 17 11 check_deg17
  · simpa using reg_and_edges 15 15 check_deg15
  · simpa using reg_and_edges 11 23 check_deg11
  · intro i; refine ⟨bImg i, ?_⟩; ext r
    simp only [Matrix.mulVec, dotProduct, b_eq_b7, P_eq_P7]
    have hsum : ∑ k : Fin 6, (b7 r k : ℚ) * ((P7 i k : ℚ) / 7) = ((Matrix.mulVec b7 (P7 i) r : ℤ) : ℚ) / 7 := by
      simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum, check_b]
  · intro i; refine ⟨cImg i, ?_⟩; ext r
    simp only [Matrix.mulVec, dotProduct, c_eq_c7, P_eq_P7]
    have hsum : ∑ k : Fin 6, (c7 r k : ℚ) * ((P7 i k : ℚ) / 7) = ((Matrix.mulVec c7 (P7 i) r : ℤ) : ℚ) / 7 := by
      simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum, check_c]
