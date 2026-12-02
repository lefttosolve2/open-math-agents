import OMAStatements.S_arxiv_1805_02126
import Mathlib

namespace OMA.S_arxiv_1805_02126

private lemma det_ne_zero_of_col_diag_dom {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (hdom : ∀ j : Fin m, ∑ i ∈ Finset.univ.erase j, |A i j| < |A j j|) :
    A.det ≠ 0 := by
  intro hdet
  have hdetT : A.transpose.det = 0 := by rw [Matrix.det_transpose, hdet]
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdetT
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hv_ne
    ext j
    exact absurd (Finset.mem_univ j) (by simp [hempty])
  obtain ⟨j, _, hj_max⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|) hne
  have hvj_pos : 0 < |v j| := by
    by_contra hle
    push Not at hle
    have hv0 : v = 0 := by
      ext i
      have hi : |v i| ≤ 0 := le_trans (hj_max i (Finset.mem_univ i)) hle
      exact abs_eq_zero.1 (le_antisymm hi (abs_nonneg _))
    exact hv_ne hv0
  have hrow := congrFun hv_mul j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hrow
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hrow
  have heq : A j j * v j = -(∑ i ∈ Finset.univ.erase j, A i j * v i) := by linarith
  have habs_eq : |A j j| * |v j| = |∑ i ∈ Finset.univ.erase j, A i j * v i| := by
    rw [← abs_mul, heq, abs_neg]
  have hbound : |∑ i ∈ Finset.univ.erase j, A i j * v i| ≤
      (∑ i ∈ Finset.univ.erase j, |A i j|) * |v j| := by
    calc |∑ i ∈ Finset.univ.erase j, A i j * v i|
        ≤ ∑ i ∈ Finset.univ.erase j, |A i j * v i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Finset.univ.erase j, |A i j| * |v i| :=
          Finset.sum_congr rfl fun i _ => abs_mul _ _
      _ ≤ ∑ i ∈ Finset.univ.erase j, |A i j| * |v j| :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hj_max i (Finset.mem_univ i)) (abs_nonneg _)
      _ = (∑ i ∈ Finset.univ.erase j, |A i j|) * |v j| := (Finset.sum_mul _ _ _).symm
  have hlt : (∑ i ∈ Finset.univ.erase j, |A i j|) * |v j| < |A j j| * |v j| :=
    mul_lt_mul_of_pos_right (hdom j) hvj_pos
  linarith

private lemma col_diag_dom (N : ℕ) (hEven : Even N) (hN : 6 ≤ N)
    (j : Fin (N / 2 - 2)) :
    ∑ i ∈ Finset.univ.erase j, |M N i j| < |M N j j| := by
  set n := 2 * (j.val + 1)
  have hn_pos : 2 ≤ n := by omega
  have hdiag : M N j j = 2 - (2 : ℝ) ^ (n + 1) - (n.choose (N - 2 - n) : ℝ) := by
    simp only [M, Matrix.of_apply, n, Nat.choose_self, Nat.cast_one, ↓reduceIte]
    ring
  have hdiag_neg : M N j j ≤ 0 := by
    rw [hdiag]
    have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
      have hnat : 2 ^ 2 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have : ((2 ^ 2 : ℕ) : ℝ) ≤ ((2 ^ (n + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      norm_num at this
      exact this
    have hch : (0 : ℝ) ≤ (n.choose (N - 2 - n) : ℝ) := Nat.cast_nonneg _
    linarith
  have hdiag_abs : |M N j j| = (2 : ℝ) ^ (n + 1) - 2 + (n.choose (N - 2 - n) : ℝ) := by
    rw [abs_of_nonpos hdiag_neg, hdiag]; ring
  have hoff : ∀ i ∈ Finset.univ.erase j,
      |M N i j| ≤ (n.choose (2 * (i.val + 1)) : ℝ) + (n.choose (N - 2 - 2 * (i.val + 1)) : ℝ) := by
    intro i hi
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    have hne : 2 * (i.val + 1) ≠ 2 * (j.val + 1) := fun h => hij (Fin.ext (by omega))
    simp only [M, Matrix.of_apply, n, if_neg hne, add_zero]
    calc |(n.choose (2 * (i.val + 1)) : ℝ) - (n.choose (N - 2 - 2 * (i.val + 1)) : ℝ)|
        ≤ |(n.choose (2 * (i.val + 1)) : ℝ)| + |(n.choose (N - 2 - 2 * (i.val + 1)) : ℝ)| :=
          abs_sub _ _
      _ = (n.choose (2 * (i.val + 1)) : ℝ) + (n.choose (N - 2 - 2 * (i.val + 1)) : ℝ) := by
          rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
  have hsum_le : ∑ i ∈ Finset.univ.erase j, |M N i j| ≤
      (∑ i ∈ Finset.univ.erase j, (n.choose (2 * (i.val + 1)) : ℝ)) +
        (∑ i ∈ Finset.univ.erase j, (n.choose (N - 2 - 2 * (i.val + 1)) : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hoff
  have hsum_all : ∑ r ∈ Finset.range (n + 1), n.choose r = 2 ^ n := Nat.sum_range_choose n
  have h1_nat : ∑ i ∈ Finset.univ.erase j, n.choose (2 * (i.val + 1)) ≤ 2 ^ n - 2 := by
    let f : Fin (N / 2 - 2) → ℕ := fun i => 2 * (i.val + 1)
    have hinj : Set.InjOn f (Finset.univ.erase j) := fun a _ b _ hab => Fin.ext (by dsimp [f] at hab; omega)
    let S := ((Finset.univ.erase j).image f).filter (fun r => r ≤ n)
    have hrew : ∑ i ∈ Finset.univ.erase j, n.choose (f i) = ∑ r ∈ S, n.choose r := by
      rw [← Finset.sum_image hinj]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr hnot => ?_
      have hgt : n < r := by
        simp only [S, Finset.mem_filter, hr, true_and] at hnot
        omega
      exact Nat.choose_eq_zero_of_lt hgt
    have hS_sub : S ⊆ ((Finset.range (n + 1)).erase 0).erase n := by
      intro r hr
      simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
        and_true] at hr
      rcases hr with ⟨⟨i, hij, rfl⟩, hle⟩
      simp only [Finset.mem_erase, Finset.mem_range]
      refine ⟨?_, ?_, by omega⟩
      · intro heq; apply hij; exact Fin.ext (by dsimp [f] at heq; omega)
      · dsimp [f]; omega
    have hS_le : ∑ r ∈ S, n.choose r ≤ ∑ r ∈ ((Finset.range (n + 1)).erase 0).erase n, n.choose r :=
      Finset.sum_le_sum_of_subset hS_sub
    have h0mem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.2 (by omega)
    have hnmem : n ∈ (Finset.range (n + 1)).erase 0 :=
      Finset.mem_erase.2 ⟨by omega, Finset.mem_range.2 (by omega)⟩
    have hsplit1 := Finset.add_sum_erase (Finset.range (n + 1)) (fun r => n.choose r) h0mem
    have hsplit2 := Finset.add_sum_erase ((Finset.range (n + 1)).erase 0) (fun r => n.choose r) hnmem
    rw [Nat.choose_zero_right] at hsplit1
    rw [Nat.choose_self] at hsplit2
    change ∑ i ∈ Finset.univ.erase j, n.choose (f i) ≤ 2 ^ n - 2
    rw [hrew]
    omega
  have h2_nat : ∑ i ∈ Finset.univ.erase j, n.choose (N - 2 - 2 * (i.val + 1)) ≤ 2 ^ n - 1 := by
    let g : Fin (N / 2 - 2) → ℕ := fun i => N - 2 - 2 * (i.val + 1)
    have hinj : Set.InjOn g (Finset.univ.erase j) := by
      intro a _ b _ hab
      dsimp [g] at hab
      rcases hEven with ⟨k, rfl⟩
      have ha : a.val < k - 2 := by omega
      have hb : b.val < k - 2 := by omega
      exact Fin.ext (by omega)
    let S := ((Finset.univ.erase j).image g).filter (fun r => r ≤ n)
    have hrew : ∑ i ∈ Finset.univ.erase j, n.choose (g i) = ∑ r ∈ S, n.choose r := by
      rw [← Finset.sum_image hinj]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr hnot => ?_
      have hgt : n < r := by
        simp only [S, Finset.mem_filter, hr, true_and] at hnot
        omega
      exact Nat.choose_eq_zero_of_lt hgt
    have hS_sub : S ⊆ (Finset.range (n + 1)).erase 0 := by
      intro r hr
      simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
        and_true] at hr
      rcases hr with ⟨⟨i, _, rfl⟩, hle⟩
      simp only [Finset.mem_erase, Finset.mem_range]
      rcases hEven with ⟨k, rfl⟩
      have hi : i.val < k - 2 := by omega
      exact ⟨by dsimp [g]; omega, by omega⟩
    have hS_le : ∑ r ∈ S, n.choose r ≤ ∑ r ∈ (Finset.range (n + 1)).erase 0, n.choose r :=
      Finset.sum_le_sum_of_subset hS_sub
    have h0mem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.2 (by omega)
    have hsplit1 := Finset.add_sum_erase (Finset.range (n + 1)) (fun r => n.choose r) h0mem
    rw [Nat.choose_zero_right] at hsplit1
    change ∑ i ∈ Finset.univ.erase j, n.choose (g i) ≤ 2 ^ n - 1
    rw [hrew]
    omega
  have h2pow_ge : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  have h1_real : ∑ i ∈ Finset.univ.erase j, (n.choose (2 * (i.val + 1)) : ℝ) ≤ (2 : ℝ) ^ n - 2 := by
    have hcast : ((∑ i ∈ Finset.univ.erase j, n.choose (2 * (i.val + 1)) : ℕ) : ℝ) ≤
        ((2 ^ n - 2 : ℕ) : ℝ) := by exact_mod_cast h1_nat
    rw [Nat.cast_sum, Nat.cast_sub h2pow_ge] at hcast
    simpa using hcast
  have h2_real : ∑ i ∈ Finset.univ.erase j, (n.choose (N - 2 - 2 * (i.val + 1)) : ℝ) ≤ (2 : ℝ) ^ n - 1 := by
    have hcast : ((∑ i ∈ Finset.univ.erase j, n.choose (N - 2 - 2 * (i.val + 1)) : ℕ) : ℝ) ≤
        ((2 ^ n - 1 : ℕ) : ℝ) := by exact_mod_cast h2_nat
    rw [Nat.cast_sum, Nat.cast_sub (by omega : 1 ≤ 2 ^ n)] at hcast
    simpa using hcast
  have hpow_succ : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ]; ring
  have hch_nonneg : (0 : ℝ) ≤ (n.choose (N - 2 - n) : ℝ) := Nat.cast_nonneg _
  linarith

end OMA.S_arxiv_1805_02126

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_02126.main := fun N hEven hN =>
  ⟨OMA.S_arxiv_1805_02126.col_diag_dom N hEven hN,
   OMA.S_arxiv_1805_02126.det_ne_zero_of_col_diag_dom (OMA.S_arxiv_1805_02126.M N)
     (OMA.S_arxiv_1805_02126.col_diag_dom N hEven hN)⟩
