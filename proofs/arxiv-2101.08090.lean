import OMAStatements.S_arxiv_2101_08090
import Mathlib

/-!
Write `c j = -N j j - 2`. Take integer vectors `w`, `m` with `N w = 2 c` and `N m = 2 e_i`. Definiteness gives
`K = w / 2`. By symmetry `2 (m · c) = m · N w = N m · w = 2 w_i`, so `w_i = m · c`. Modulo `2`,
`m · c ≡ ∑ m_j N_jj ≡ m · N m = 2 m_i ≡ 0`: the middle congruence holds for every symmetric integer matrix
(off-diagonal terms pair up and `m_j² ≡ m_j`). Hence `w_i` is even and `K_i` is an integer.
-/

open Matrix in
private lemma OMA.parity {n : ℕ} (N : Matrix (Fin n) (Fin n) ℤ) (hN : ∀ j k, N j k = N k j)
    (m : Fin n → ℤ) (s : Finset (Fin n)) :
    (2 : ℤ) ∣ (∑ j ∈ s, ∑ k ∈ s, m j * N j k * m k) - ∑ j ∈ s, m j * N j j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hB : ∑ j ∈ s, m j * N j a * m a = ∑ k ∈ s, m a * N a k * m k :=
      Finset.sum_congr rfl fun j _ => by rw [hN j a]; ring
    have e1 : ∑ j ∈ insert a s, ∑ k ∈ insert a s, m j * N j k * m k =
        m a * N a a * m a + ∑ k ∈ s, m a * N a k * m k +
          (∑ j ∈ s, m j * N j a * m a + ∑ j ∈ s, ∑ k ∈ s, m j * N j k * m k) := by
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun j _ => Finset.sum_insert ha
    rw [e1, Finset.sum_insert ha, hB]
    obtain ⟨t, ht⟩ := ih
    obtain ⟨u, hu⟩ := (Int.even_mul_pred_self (m a)).two_dvd
    exact ⟨t + u * N a a + ∑ k ∈ s, m a * N a k * m k, by linear_combination ht + N a a * hu⟩

open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2101_08090.main := by
  intro n N hsym hneg _ _ hsur K hK i
  have hN : ∀ j k, N j k = N k j := fun j k => by
    have h := congrFun (congrFun hsym k) j
    rwa [Matrix.transpose_apply] at h
  obtain ⟨m, hm⟩ := hsur (Pi.single i 1)
  obtain ⟨w, hw⟩ := hsur (fun j => -N j j - 2)
  -- coordinates of the two equations
  have hmj : ∀ j, ∑ k, N j k * m k = if j = i then 2 else 0 := fun j => by
    have h := congrFun hm j
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Pi.single_apply] at h
    rw [h]
    split_ifs <;> simp
  have hwj : ∀ j, ∑ k, N j k * w k = 2 * (-N j j - 2) := fun j => by
    have h := congrFun hw j
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply] at h
    rw [h]
    ring
  -- `K = w / 2`
  have hx : (N.map (Int.cast : ℤ → ℚ)) *ᵥ (K - fun j => (w j : ℚ) / 2) = 0 := by
    rw [Matrix.mulVec_sub, hK]
    funext j
    have e' : (∑ k, (N j k : ℚ) * (w k : ℚ)) = 2 * ((-N j j - 2 : ℤ) : ℚ) := by
      exact_mod_cast hwj j
    have e2 : ∑ k, (N j k : ℚ) * ((w k : ℚ) / 2) = (∑ k, (N j k : ℚ) * (w k : ℚ)) / 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [Pi.sub_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [e2, e']
    ring
  have hKw : K - (fun j => (w j : ℚ) / 2) = 0 := by
    by_contra hne
    have h := hneg _ hne
    rw [hx, dotProduct_zero] at h
    exact lt_irrefl _ h
  have hKi : K i = (w i : ℚ) / 2 := by
    have h := congrFun hKw i
    simp only [Pi.sub_apply, Pi.zero_apply] at h
    linarith
  -- `2 w_i = 2 ∑ m_j c_j`
  have hsymm : ∑ j, m j * ∑ k, N j k * w k = ∑ k, (∑ j, N k j * m j) * w k := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by rw [hN k j]; ring
  have h5 : ∑ j, m j * (-N j j - 2) = w i := by
    have h6 : ∑ j, m j * (2 * (-N j j - 2)) = ∑ k, (if k = i then 2 else 0) * w k := by
      calc ∑ j, m j * (2 * (-N j j - 2)) = ∑ j, m j * ∑ k, N j k * w k :=
            Finset.sum_congr rfl fun j _ => by rw [hwj j]
        _ = ∑ k, (∑ j, N k j * m j) * w k := hsymm
        _ = ∑ k, (if k = i then 2 else 0) * w k := Finset.sum_congr rfl fun k _ => by rw [hmj k]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h6
    have h7 : ∑ j, m j * (2 * (-N j j - 2)) = 2 * ∑ j, m j * (-N j j - 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    linarith
  -- parity
  have hq : ∑ j, ∑ k, m j * N j k * m k = 2 * m i := by
    have h8 : ∑ j, ∑ k, m j * N j k * m k = ∑ j, m j * ∑ k, N j k * m k := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h8, Finset.sum_congr rfl fun j _ => by rw [hmj j]]
    simp
    ring
  obtain ⟨t, ht⟩ := OMA.parity N hN m Finset.univ
  have h9 : ∑ j, m j * (-N j j - 2) = -(∑ j, m j * N j j) - 2 * ∑ j, m j := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  refine ⟨t - m i - ∑ j, m j, ?_⟩
  rw [hKi]
  have hwi : w i = 2 * (t - m i - ∑ j, m j) := by
    rw [← h5, h9]
    linarith
  rw [hwi]
  push_cast
  ring
