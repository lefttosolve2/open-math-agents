import OMAStatements.S_arxiv_2101_08090
import Mathlib

namespace OMA.S_arxiv_2101_08090

open Matrix

private lemma even_diag_sub {n : ℕ} (N : Matrix (Fin n) (Fin n) ℤ) (hsym : N.transpose = N)
    (u : Fin n → ℤ) :
    Even (u ⬝ᵥ (N *ᵥ u) - u ⬝ᵥ (fun i => -N i i - 2)) := by
  have h1 : u ⬝ᵥ (N *ᵥ u) - u ⬝ᵥ (fun i => -N i i - 2) =
      (∑ i : Fin n, (u i * u i + u i) * N i i) +
      (2 * ∑ i : Fin n, u i) +
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ i), u i * (N i j * u j)) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    have hsplit : ∀ i : Fin n, ∑ j : Fin n, u i * (N i j * u j) =
        u i * (N i i * u i) + ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ i), u i * (N i j * u j) := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext j; simp [Finset.mem_erase]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, add_sub_right_comm, ← Finset.sum_sub_distrib]
    have hdiag : (∑ i : Fin n, (u i * (N i i * u i) - u i * (-N i i - 2))) =
        (∑ i : Fin n, (u i * u i + u i) * N i i) + (∑ i : Fin n, 2 * u i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  rw [h1]
  refine Even.add (Even.add ?_ ?_) ?_
  · refine Finset.even_sum _ fun i _ => ?_
    have hev : Even (u i * u i + u i) := by
      rcases Int.even_or_odd (u i) with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨2 * m * m + m, by rw [hm]; ring⟩
      · exact ⟨2 * m * m + 3 * m + 1, by rw [hm]; ring⟩
    exact hev.mul_right _
  · exact even_two_mul _
  · have hpair : ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ i), u i * (N i j * u j) =
        2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), u i * (N i j * u j) := by
      have hpart : ∀ i : Fin n,
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ i), u i * (N i j * u j) =
          (∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), u i * (N i j * u j)) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), u i * (N i j * u j)) := by
        intro i
        rw [← Finset.sum_union]
        · refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext j
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
          exact ne_iff_gt_or_lt
        · rw [Finset.disjoint_left]
          intro j h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact lt_asymm h1 h2
      simp_rw [hpart]
      rw [Finset.sum_add_distrib, two_mul]
      congr 1
      have hswap : ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), u i * (N i j * u j) =
          ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.2 < p.1),
            u p.1 * (N p.1 p.2 * u p.2) := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_filter]
      have hswap2 : ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), u i * (N i j * u j) =
          ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.1 < p.2),
            u p.1 * (N p.1 p.2 * u p.2) := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_filter]
      rw [hswap, hswap2]
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢; exact hp
      · intro p1 _ p2 _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq
        exact ⟨(q.2, q.1), by simp [hq], rfl⟩
      · intro p _
        have hN : N p.2 p.1 = N p.1 p.2 := by
          have := congrFun (congrFun hsym p.1) p.2
          simpa [Matrix.transpose_apply] using this
        rw [hN]; ring
    rw [hpair]
    exact even_two_mul _

private theorem main_proof : ∀ (n : ℕ) (N : Matrix (Fin n) (Fin n) ℤ),
    N.transpose = N →
    (∀ x : Fin n → ℚ, x ≠ 0 → x ⬝ᵥ ((N.map (Int.cast : ℤ → ℚ)) *ᵥ x) < 0) →
    (∀ i, N i i < 0) →
    (∀ i j, i ≠ j → 0 ≤ N i j) →
    (∀ v : Fin n → ℤ, ∃ w : Fin n → ℤ, N *ᵥ w = 2 • v) →
    ∀ K : Fin n → ℚ, (N.map (Int.cast : ℤ → ℚ)) *ᵥ K = (fun i => ((-N i i - 2 : ℤ) : ℚ)) →
    ∀ i, ∃ z : ℤ, K i = z := by
  intro n N hsym hneg _ _ h2 K hK i
  let H0 : Fin n → ℤ := fun j => -N j j - 2
  obtain ⟨w, hw⟩ := h2 H0
  have h2K : ∀ j, 2 * K j = (w j : ℚ) := by
    have hdiff : (N.map (Int.cast : ℤ → ℚ)) *ᵥ (2 • K - fun j => (w j : ℚ)) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hK]
      have hwQ : (N.map (Int.cast : ℤ → ℚ)) *ᵥ (fun j => (w j : ℚ)) =
          2 • (fun j => (H0 j : ℚ)) := by
        ext j
        have hwj := congrFun hw j
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply] at hwj ⊢
        have := congrArg (Int.cast : ℤ → ℚ) hwj
        simpa [H0] using this
      rw [hwQ, sub_self]
    have hzero : 2 • K - (fun j => (w j : ℚ)) = 0 := by
      by_contra hne
      have hlt := hneg _ hne
      rw [hdiff, dotProduct_zero] at hlt
      exact lt_irrefl 0 hlt
    intro j
    have := congrFun (sub_eq_zero.1 hzero) j
    simpa [Pi.smul_apply, smul_eq_mul] using this
  let v : Fin n → ℤ := Pi.single i 1
  obtain ⟨u, hu⟩ := h2 v
  have hwi : w i = u ⬝ᵥ H0 := by
    have h2eq : 2 * (v ⬝ᵥ w) = 2 * (u ⬝ᵥ H0) := by
      calc 2 * (v ⬝ᵥ w)
          = (2 • v) ⬝ᵥ w := by rw [smul_dotProduct, nsmul_eq_mul]; norm_num
        _ = (N *ᵥ u) ⬝ᵥ w := by rw [hu]
        _ = u ⬝ᵥ (Nᵀ *ᵥ w) := by rw [dotProduct_mulVec, vecMul_transpose]
        _ = u ⬝ᵥ (N *ᵥ w) := by rw [hsym]
        _ = u ⬝ᵥ (2 • H0) := by rw [hw]
        _ = 2 * (u ⬝ᵥ H0) := by rw [dotProduct_smul, nsmul_eq_mul]; norm_num
    have hvw : v ⬝ᵥ w = w i := by
      simp [v, dotProduct, Pi.single_apply]
    omega
  have hev_uNu : Even (u ⬝ᵥ (N *ᵥ u)) := by
    rw [hu, dotProduct_smul]
    exact even_two_mul _
  have hev_diff : Even (u ⬝ᵥ (N *ᵥ u) - u ⬝ᵥ H0) := even_diag_sub N hsym u
  have hev_uH0 : Even (u ⬝ᵥ H0) := by
    have hsub := hev_uNu.sub hev_diff
    simpa [sub_sub_cancel] using hsub
  rw [← hwi] at hev_uH0
  rcases hev_uH0 with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  have h2Ki := h2K i
  rw [hz] at h2Ki
  push_cast at h2Ki
  linarith

end OMA.S_arxiv_2101_08090

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_08090.main := OMA.S_arxiv_2101_08090.main_proof
