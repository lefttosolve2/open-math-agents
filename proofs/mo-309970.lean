import OMAStatements.S_mo_309970

open OMA.S_mo_309970
open scoped Matrix

private theorem dot_self {n : ℕ} (v : Vec n) : v ⬝ᵥ v = sqNorm v := by
  simp [sqNorm, dotProduct, pow_two]

private theorem base_quad {n : ℕ} (v : Vec n) :
    quad (base n) v = 2 * sqNorm v + δ n * (∑ i, v i)^2 := by
  have hJ : Matrix.of (fun _ _ => δ n) *ᵥ v = fun _ : Fin n => δ n * ∑ i, v i := by
    funext i
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [quad, base, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul, dot_self, hJ, dotProduct,
    ← Finset.sum_mul]
  ring

private theorem spike_quad {n : ℕ} (i j : Fin n) (v : Vec n) :
    quad (spike i j) v = quad (base n) v + 2 * v i * v j := by
  simp [quad, spike, Matrix.add_mulVec, dotProduct_add, Matrix.single_mulVec_eq, dotProduct_single]
  ring

private theorem sqNorm_pos {n : ℕ} {v : Vec n} (hv : v ≠ 0) : 0 < sqNorm v := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by simpa [funext_iff] using hv
  exact Finset.sum_pos' (fun j _ => sq_nonneg (v j))
    ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

private theorem pair_sq_le {n : ℕ} {i j : Fin n} (hij : i ≠ j) (v : Vec n) :
    v i ^ 2 + v j ^ 2 ≤ sqNorm v := by
  simpa [hij, sqNorm] using
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i,j} : Finset (Fin n)))
      (fun k _ _ => sq_nonneg (v k)))

private theorem base_posDef {n : ℕ} : (base n).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · rw [Matrix.IsHermitian]
    ext i j
    simp [base, Matrix.one_apply, eq_comm]
  · intro v hv
    change 0 < quad (base n) v
    rw [base_quad]
    have h := sqNorm_pos hv
    have hh : 0 ≤ δ n * (∑ i, v i)^2 := mul_nonneg (by unfold δ; positivity) (sq_nonneg _)
    linarith

private theorem spike_posDef {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (spike i j).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · rw [Matrix.IsHermitian]
    have hb : (base n).conjTranspose = base n := base_posDef.1
    simp only [spike, Matrix.conjTranspose_add, Matrix.conjTranspose_single, star_one, hb]
    abel
  · intro v hv
    change 0 < quad (spike i j) v
    rw [spike_quad, base_quad]
    have h := sqNorm_pos hv
    have hh : 0 ≤ δ n * (∑ i, v i)^2 := mul_nonneg (by unfold δ; positivity) (sq_nonneg _)
    have hp := pair_sq_le hij v
    nlinarith [sq_nonneg (v i + v j)]

private theorem base_entry_pos {n : ℕ} (hn : 0 < n) (i j : Fin n) :
    0 < base n i j := by
  have hp : 0 < δ n := by unfold δ; positivity
  simp only [base, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.one_apply]
  split_ifs <;> linarith

private theorem spike_entry_pos {n : ℕ} (hn : 0 < n) (i j a b : Fin n) :
    0 < spike i j a b := by
  have hp := base_entry_pos hn a b
  simp only [spike, Matrix.add_apply, Matrix.single_apply]
  split_ifs <;> linarith

private theorem base_quad_upper {n : ℕ} (hn : 0 < n) {v : Vec n} (hv : sqNorm v = 1) :
    quad (base n) v ≤ 33/16 := by
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) v
  have hsum : (∑ i, v i)^2 ≤ (n : ℝ) * sqNorm v := by simpa [sqNorm] using hs
  rw [hv, mul_one] at hsum
  have ha : δ n * (n : ℝ) = 1/16 := by
    unfold δ
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have hδ : 0 ≤ δ n := by unfold δ; positivity
  rw [base_quad, hv]
  linarith [mul_le_mul_of_nonneg_left hsum hδ]

private theorem spike_quad_upper {n : ℕ} (hn : 0 < n) {i j : Fin n} (hij : i ≠ j)
    {v : Vec n} (hv : sqNorm v = 1) : quad (spike i j) v ≤ 4 := by
  have hp := pair_sq_le hij v
  rw [hv] at hp
  rw [spike_quad]
  nlinarith [sq_nonneg (v i - v j), base_quad_upper hn hv]

private theorem quad_abs_eq {n : ℕ} {A : Mat n} (hA : A.PosDef) (v : Vec n) :
    |quad A v| = quad A v := by
  by_cases hv : v = 0
  · simp [hv, quad]
  · exact abs_of_nonneg (hA.dotProduct_mulVec_pos hv).le

private theorem promised_of_bounds {n : ℕ} {A : Mat n}
    (hA : A.PosDef) (he : ∀ i j, 0 < A i j)
    (hv : ∃ v : Vec n, sqNorm v = 1 ∧ 2 ≤ quad A v)
    (hu : ∀ v, sqNorm v = 1 → quad A v ≤ 4) : Promised A := by
  obtain ⟨v, hv, hl⟩ := hv
  have hB : BddAbove (values A) := ⟨4, fun _ ⟨w, hw, e⟩ => e ▸ (quad_abs_eq hA w).symm ▸ hu w hw⟩
  have hm : |quad A v| ∈ values A := ⟨v, hv, rfl⟩
  have hle : |quad A v| ≤ radius A := le_csSup hB hm
  rw [quad_abs_eq hA] at hle
  exact ⟨hA, he, hl.trans hle, csSup_le ⟨_, hm⟩ fun _ ⟨w, hw, e⟩ => by rw [e, quad_abs_eq hA]; exact hu w hw⟩

private theorem base_promised {n : ℕ} (hn : 0 < n) : Promised (base n) := by
  refine promised_of_bounds base_posDef (base_entry_pos hn) ?_ ?_
  · let i : Fin n := ⟨0, hn⟩
    let v : Vec n := Pi.single i 1
    have hv : sqNorm v = 1 := by
      simp [sqNorm, v, Pi.single_apply]
    refine ⟨v, hv, ?_⟩
    rw [base_quad, hv]
    have hh : 0 ≤ δ n * (∑ i, v i)^2 := mul_nonneg (by unfold δ; positivity) (sq_nonneg _)
    linarith
  · exact fun _ h => (base_quad_upper hn h).trans (by norm_num)

private theorem base_radius_upper {n : ℕ} (hn : 0 < n) : radius (base n) ≤ 33/16 := by
  let i : Fin n := ⟨0, hn⟩
  apply csSup_le
  · refine ⟨_, Pi.single i 1, ?_, rfl⟩
    simp [sqNorm, Pi.single_apply]
  · rintro _ ⟨v, hv, rfl⟩
    rw [quad_abs_eq base_posDef]
    exact base_quad_upper hn hv

private theorem spike_large_witness {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ∃ v : Vec n, sqNorm v = 1 ∧ 3 ≤ quad (spike i j) v := by
  let c := Real.sqrt (1/2)
  have hc : c^2 = 1/2 := Real.sq_sqrt (by norm_num)
  let v : Vec n := Pi.single i c + Pi.single j c
  have hvi : v i = c := by simp [v, Pi.single_eq_of_ne hij]
  have hvj : v j = c := by simp [v, Pi.single_eq_of_ne hij.symm]
  have hsq (k : Fin n) : v k ^ 2 = (Pi.single i (1/2) + Pi.single j (1/2) : Vec n) k := by
    by_cases hi : k = i
    · subst k
      simp [hvi, hc, Pi.single_eq_of_ne hij]
    · by_cases hj : k = j
      · subst k
        simp [hvj, hc, Pi.single_eq_of_ne hij.symm]
      · simp [v, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hj]
  have hv : sqNorm v = 1 := by
    simp only [sqNorm, hsq, Pi.add_apply, Finset.sum_add_distrib]
    norm_num
  refine ⟨v, hv, ?_⟩
  rw [spike_quad, base_quad, hv, hvi, hvj]
  have hh : 0 ≤ δ n * (∑ k, v k)^2 := mul_nonneg (by unfold δ; positivity) (sq_nonneg _)
  nlinarith

private theorem spike_promised {n : ℕ} (hn : 0 < n) {i j : Fin n} (hij : i ≠ j) :
    Promised (spike i j) := by
  refine promised_of_bounds (spike_posDef hij) (spike_entry_pos hn i j) ?_ ?_
  · obtain ⟨v, hv, h⟩ := spike_large_witness hij
    exact ⟨v, hv, (by norm_num : (2 : ℝ) ≤ 3).trans h⟩
  · exact fun _ h => spike_quad_upper hn hij h

private theorem spike_radius_lower {n : ℕ} (hn : 0 < n) {i j : Fin n} (hij : i ≠ j) :
    3 ≤ radius (spike i j) := by
  obtain ⟨v, hv, h⟩ := spike_large_witness hij
  have hB : BddAbove (values (spike i j)) := by
    refine ⟨4, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    rw [quad_abs_eq (spike_posDef hij)]
    exact spike_quad_upper hn hij hw
  have hle := le_csSup hB (show |quad (spike i j) v| ∈ values (spike i j) from ⟨v,hv,rfl⟩)
  rw [quad_abs_eq (spike_posDef hij)] at hle
  exact h.trans hle

private theorem run_agrees {n : ℕ} (t : Query n) (A B : Mat n)
    (h : ∀ ij ∈ t.reads A, A ij.1 ij.2 = B ij.1 ij.2) : t.run A = t.run B := by
  induction t with
  | answer q => rfl
  | read ij next ih =>
    have he := h ij (by simp [Query.reads])
    simp only [Query.run, ← he]
    exact ih _ (fun kl hk => h kl (by simp [Query.reads, hk]))

private theorem query_lower (n : ℕ) (hn : 2 ≤ n) (t : Query n)
    (ht : ∀ A : Mat n, Promised A → |t.run A - radius A| ≤ 1/4) :
    (((Finset.univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2))).card ≤
      (t.reads (base n)).card := by
  have hn' : 0 < n := by omega
  have hbase := ht (base n) (base_promised hn')
  have queried (i j : Fin n) (hij : i < j) :
      (i,j) ∈ t.reads (base n) ∨ (j,i) ∈ t.reads (base n) := by
    by_contra! h
    have hagree : t.run (base n) = t.run (spike i j) := run_agrees t _ _ (by
      rintro ⟨a,b⟩ hab
      have h1 : ¬ (i = a ∧ j = b) := by
        rintro ⟨rfl,rfl⟩
        exact h.1 hab
      have h2 : ¬ (j = a ∧ i = b) := by
        rintro ⟨rfl,rfl⟩
        exact h.2 hab
      simp [spike, h1, h2])
    have hspike := ht (spike i j) (spike_promised hn' hij.ne)
    rw [← hagree] at hspike
    linarith [(abs_le.mp hbase).2, (abs_le.mp hspike).1,
      base_radius_upper hn', spike_radius_lower hn' hij.ne]
  let sortPair (ij : Fin n × Fin n) := if ij.1 ≤ ij.2 then ij else ij.swap
  calc
    _ ≤ ((t.reads (base n)).image sortPair).card := by
      apply Finset.card_le_card
      rintro ⟨i,j⟩ h
      have hlt : i < j := (Finset.mem_filter.mp h).2
      rcases queried i j hlt with h | h
      · exact Finset.mem_image.mpr ⟨(i,j), h, by simp [sortPair, hlt.le]⟩
      · exact Finset.mem_image.mpr ⟨(j,i), h, by simp [sortPair, not_le.mpr hlt]⟩
    _ ≤ _ := Finset.card_image_le

private theorem trace_even {n : ℕ} (A : Mat (n + 1)) (h : A.IsHermitian) (k : ℕ) :
    (A ^ (2*k)).trace = ∑ i, |h.eigenvalues i| ^ (2*k) := by
  conv_lhs => rw [h.spectral_theorem]
  rw [← map_pow, Matrix.diagonal_pow, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
  simp [pow_abs_two_mul]

private theorem moment_bound (n : ℕ) (A : Mat (n + 1)) (h : A.IsHermitian) (k : ℕ) :
    eigenRadius A h ^ (2*k) ≤ (A ^ (2*k)).trace ∧
    (A ^ (2*k)).trace ≤ (n + 1 : ℝ) * eigenRadius A h ^ (2*k) := by
  have hle (i : Fin (n + 1)) : |h.eigenvalues i| ≤ eigenRadius A h :=
    Finset.le_sup' (fun j => |h.eigenvalues j|) (Finset.mem_univ i)
  rw [trace_even A h]
  constructor
  · obtain ⟨i, hi, hval⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i => |h.eigenvalues i|)
    rw [show eigenRadius A h = |h.eigenvalues i| from hval]
    exact Finset.single_le_sum (f := fun j => |h.eigenvalues j| ^ (2*k))
      (fun j _ => by positivity) hi
  · calc
      _ ≤ ∑ _ : Fin (n+1), eigenRadius A h ^ (2*k) :=
        Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hle i) _)
      _ = _ := by simp [nsmul_eq_mul]

private theorem radius_eq_eigen (n : ℕ) (A : Mat (n + 1)) (h : A.IsHermitian) :
    radius A = eigenRadius A h := by
  let U : Mat (n + 1) := h.eigenvectorUnitary
  have hstar : star U = Uᵀ := by
    ext i j
    rfl
  have hleft : Uᵀ * U = 1 := hstar ▸ Unitary.coe_star_mul_self h.eigenvectorUnitary
  have hright : U * Uᵀ = 1 := hstar ▸ Unitary.coe_mul_star_self h.eigenvectorUnitary
  have hnorm (v : Vec (n + 1)) : sqNorm (Uᵀ *ᵥ v) = sqNorm v := by
    rw [← dot_self, ← dot_self, Matrix.dotProduct_transpose_mulVec,
      Matrix.mulVec_mulVec, hright, Matrix.one_mulVec]
  have hquad (v : Vec (n + 1)) :
      quad A v = ∑ i, h.eigenvalues i * (Uᵀ *ᵥ v) i ^ 2 := by
    have hspec : A = U * Matrix.diagonal h.eigenvalues * Uᵀ := by
      refine h.spectral_theorem.trans ?_
      rw [Unitary.conjStarAlgAut_apply]
      change U * Matrix.diagonal (RCLike.ofReal ∘ h.eigenvalues) * star U = _
      rw [hstar]
      rfl
    unfold quad
    conv_lhs => rw [hspec]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hdot : v ᵥ* U = Uᵀ *ᵥ v := by
      simpa only [Matrix.transpose_transpose] using Matrix.vecMul_transpose Uᵀ v
    rw [Matrix.dotProduct_mulVec, hdot]
    simp only [Matrix.mulVec_diagonal, dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have eig_bound (i : Fin (n + 1)) : |h.eigenvalues i| ≤ eigenRadius A h :=
    Finset.le_sup' (fun j => |h.eigenvalues j|) (Finset.mem_univ i)
  have hU (r : ℝ) (hr : r ∈ values A) : r ≤ eigenRadius A h := by
    obtain ⟨v, hv, rfl⟩ := hr
    rw [hquad]
    let y : Vec (n + 1) := Uᵀ *ᵥ v
    calc
      |∑ i, h.eigenvalues i * y i ^ 2| ≤ ∑ i, |h.eigenvalues i * y i ^ 2| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |h.eigenvalues i| * y i ^ 2 := by simp [abs_mul, abs_of_nonneg, sq_nonneg]
      _ ≤ ∑ i, eigenRadius A h * y i ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (eig_bound i) (sq_nonneg _)
      _ = eigenRadius A h := by
        rw [← Finset.mul_sum]
        change eigenRadius A h * sqNorm (Uᵀ *ᵥ v) = _
        rw [hnorm, hv, mul_one]
  have hm : eigenRadius A h ∈ values A := by
    obtain ⟨i, _, he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i => |h.eigenvalues i|)
    let v : Vec (n + 1) := U *ᵥ Pi.single i 1
    have hv : Uᵀ *ᵥ v = Pi.single i 1 := by
      rw [show v = U *ᵥ Pi.single i 1 from rfl, Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec]
    refine ⟨v, ?_, ?_⟩
    · rw [← hnorm, hv]
      simp [sqNorm, Pi.single_apply]
    · rw [hquad, hv]
      simp [Pi.single_apply, eigenRadius, he]
  exact le_antisymm (csSup_le ⟨_, hm⟩ hU) (le_csSup ⟨_,hU⟩ hm)

theorem OMA.solution : type_of% @OMA.S_mo_309970.main := by
  exact ⟨query_lower, fun n A h k => ⟨radius_eq_eigen n A h, moment_bound n A h k⟩⟩
