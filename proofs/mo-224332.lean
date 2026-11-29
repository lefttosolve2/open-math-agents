import OMAStatements.S_mo_224332

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_224332.main := by
  intro n k G _ hreg hconn hne lam hanti hroots h1
  let A : Matrix (Fin n) (Fin n) ℝ := G.adjMatrix ℝ
  have hAh : A.IsHermitian := G.isHermitian_adjMatrix ℝ
  have heigs_sum : ∑ i : Fin n, lam i = 0 := by
    have h1m : (Multiset.map lam Finset.univ.val).sum = A.trace := by
      rw [← hroots, hAh.roots_charpoly_eq_eigenvalues]
      simpa [RCLike.ofReal_real_eq_id, Finset.sum_eq_multiset_sum] using
        hAh.trace_eq_sum_eigenvalues.symm
    have htr : A.trace = 0 := by
      simp [A, Matrix.trace]
    simpa [Finset.sum_eq_multiset_sum] using h1m.trans htr
  have hsq_sum : ∑ i : Fin n, lam i ^ 2 = (n : ℝ) * (k : ℝ) := by
    have hmap : Multiset.map (fun x : ℝ => x ^ 2) (Multiset.map lam Finset.univ.val) =
        Multiset.map (fun x : ℝ => x ^ 2)
          (Multiset.map hAh.eigenvalues Finset.univ.val) := by
      rw [← hroots, hAh.roots_charpoly_eq_eigenvalues]
      simp
    have hsum_eq : ∑ i : Fin n, lam i ^ 2 = ∑ i : Fin n, hAh.eigenvalues i ^ 2 := by
      have h := congrArg Multiset.sum hmap
      simpa [Multiset.map_map, Function.comp_def, Finset.sum_eq_multiset_sum] using h
    have hspec : A ^ 2 = Unitary.conjStarAlgAut ℝ _ hAh.eigenvectorUnitary
        (diagonal (fun i => hAh.eigenvalues i ^ 2)) := by
      calc A ^ 2 = (Unitary.conjStarAlgAut ℝ _ hAh.eigenvectorUnitary
            (diagonal hAh.eigenvalues)) ^ 2 := by
            conv_lhs => rw [hAh.spectral_theorem]
            simp
        _ = Unitary.conjStarAlgAut ℝ _ hAh.eigenvectorUnitary
            ((diagonal hAh.eigenvalues) ^ 2) := by
            rw [← map_pow]
        _ = _ := by
            simp [pow_two, diagonal_mul_diagonal]
    have htr2 : (A ^ 2).trace = ∑ i : Fin n, hAh.eigenvalues i ^ 2 := by
      rw [hspec, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← mul_assoc,
        Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
    have hA2_tr : (A ^ 2).trace = (n : ℝ) * (k : ℝ) := by
      have hdiag : ∀ i : Fin n, (A ^ 2) i i = (k : ℝ) := by
        intro i
        rw [pow_two, Matrix.mul_apply]
        have hcongr : (∑ j : Fin n, A i j * A j i) =
            ∑ j : Fin n, if j ∈ G.neighborFinset i then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [A, SimpleGraph.adjMatrix_apply]
          by_cases hadj : G.Adj i j
          · simp [hadj, hadj.symm]
          · simp [hadj, mt (fun h : G.Adj j i => h.symm) hadj]
        rw [hcongr, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
          G.card_neighborFinset_eq_degree, hreg i]
      simp [Matrix.trace, hdiag]
    exact hsum_eq.trans (htr2.symm.trans hA2_tr)
  have hk_mem : ∃ i : Fin n, lam i = (k : ℝ) := by
    have hv : (A - (k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (fun _ => (1 : ℝ)) = 0 := by
      ext i
      have hmul : (A *ᵥ (fun _ => (1 : ℝ))) i = (k : ℝ) := by
        simpa [A] using SimpleGraph.adjMatrix_mulVec_const_apply_of_regular hreg (v := i) (a := (1 : ℝ))
      simp [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hmul]
    have hdet : (A - (k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).det = 0 := by
      rw [← Matrix.exists_mulVec_eq_zero_iff]
      refine ⟨fun _ => 1, ?_, hv⟩
      intro h0
      have := congrFun h0 ⟨0, by omega⟩
      norm_num at this
    have hroot : A.charpoly.IsRoot (k : ℝ) := by
      rw [Polynomial.IsRoot.def, Matrix.eval_charpoly]
      have hsc : Matrix.scalar (Fin n) (k : ℝ) = (k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        ext i j
        rw [Matrix.scalar_apply]
        by_cases h : i = j <;> simp [h]
      have hdet' : ((k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - A).det = 0 := by
        rw [← neg_sub A ((k : ℝ) • 1), Matrix.det_neg, hdet, mul_zero]
      rwa [hsc]
    have hmem_roots : (k : ℝ) ∈ A.charpoly.roots :=
      (Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero).mpr hroot
    rw [hroots, Multiset.mem_map] at hmem_roots
    obtain ⟨i, _, hi⟩ := hmem_roots
    exact ⟨i, hi⟩
  have hle_k : ∀ i : Fin n, lam i ≤ (k : ℝ) := by
    intro i
    have hmem_roots : lam i ∈ A.charpoly.roots := by
      rw [hroots, Multiset.mem_map]
      exact ⟨i, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
    have hroot : A.charpoly.IsRoot (lam i) :=
      (Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero).mp hmem_roots
    rw [Polynomial.IsRoot.def, Matrix.eval_charpoly] at hroot
    have hsc : Matrix.scalar (Fin n) (lam i) = lam i • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext r c
      rw [Matrix.scalar_apply]
      by_cases h : r = c <;> simp [h]
    rw [hsc] at hroot
    have hdet : (A - lam i • (1 : Matrix (Fin n) (Fin n) ℝ)).det = 0 := by
      rw [← neg_sub A (lam i • 1), Matrix.det_neg] at hroot
      rcases mul_eq_zero.mp hroot with hpow | h0
      · exfalso
        have hp : ((-1 : ℝ) ^ Fintype.card (Fin n)) ≠ 0 := pow_ne_zero _ (by norm_num)
        exact hp hpow
      · exact h0
    obtain ⟨v, hvne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hAv : A *ᵥ v = lam i • v := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv0
      exact hv0
    obtain ⟨j, -, hjmax⟩ := Finset.univ.exists_max_image (fun r => |v r|)
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hvj_pos : 0 < |v j| := by
      by_contra! hle
      apply hvne
      ext r
      have hr : |v r| ≤ 0 := le_trans (hjmax r (Finset.mem_univ _)) hle
      exact abs_nonpos_iff.mp hr
    have heq : |lam i| * |v j| = |(A *ᵥ v) j| := by
      have := congrFun hAv j
      simp only [Pi.smul_apply, smul_eq_mul] at this
      rw [this, abs_mul]
    have hbd : |(A *ᵥ v) j| ≤ (k : ℝ) * |v j| := by
      simp only [Matrix.mulVec, dotProduct, A, SimpleGraph.adjMatrix_apply]
      calc |∑ r : Fin n, (if G.Adj j r then (1 : ℝ) else 0) * v r|
          ≤ ∑ r : Fin n, |(if G.Adj j r then (1 : ℝ) else 0) * v r| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r : Fin n, (if r ∈ G.neighborFinset j then |v j| else 0) := by
            refine Finset.sum_le_sum fun r _ => ?_
            by_cases hadj : G.Adj j r
            · simp only [hadj, ite_true, one_mul, SimpleGraph.mem_neighborFinset]
              exact hjmax r (Finset.mem_univ _)
            · simp [hadj]
        _ = (k : ℝ) * |v j| := by
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
              G.card_neighborFinset_eq_degree, hreg j, nsmul_eq_mul]
    have hlam_abs : |lam i| ≤ (k : ℝ) := by nlinarith [heq, hbd, hvj_pos]
    exact le_trans (le_abs_self _) hlam_abs
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, h1⟩
  let ilast : Fin n := ⟨n - 1, by omega⟩
  have hlam0 : lam i0 = (k : ℝ) := by
    obtain ⟨im, him⟩ := hk_mem
    have h1le : lam im ≤ lam i0 := hanti (Fin.le_def.mpr (Nat.zero_le im.val))
    have h2le : lam i0 ≤ (k : ℝ) := hle_k i0
    linarith
  let rest : Finset (Fin n) := Finset.univ.erase i0
  have hrest_card : rest.card = n - 1 := by
    simp [rest, Finset.card_erase_of_mem (Finset.mem_univ _)]
  have hrest_sum : ∑ i ∈ rest, lam i = -(k : ℝ) := by
    have hsplit := Finset.add_sum_erase Finset.univ lam (Finset.mem_univ i0)
    rw [heigs_sum, hlam0] at hsplit
    linarith
  have hrest_sq : ∑ i ∈ rest, lam i ^ 2 = (n : ℝ) * (k : ℝ) - (k : ℝ) ^ 2 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun i => lam i ^ 2) (Finset.mem_univ i0)
    rw [hsq_sum, hlam0] at hsplit
    linarith
  have hk_pos : 1 ≤ k := by
    by_contra! hk0
    have hkzero : k = 0 := by omega
    have hwalk := hconn.preconnected i0 i1
    rcases hwalk with ⟨w⟩
    have hadj_ex : ∀ {b : Fin n} (p : G.Walk i0 b), i0 ≠ b → ∃ c, G.Adj i0 c := by
      intro b p hne_b
      cases p with
      | nil => exact absurd rfl hne_b
      | cons hadj _ => exact ⟨_, hadj⟩
    obtain ⟨c, hc⟩ := hadj_ex w (by intro h; have := congrArg Fin.val h; simp [i0, i1] at this)
    have hmem : c ∈ G.neighborFinset i0 := (G.mem_neighborFinset i0 c).mpr hc
    have hcard := G.card_neighborFinset_eq_degree i0
    rw [hreg i0, hkzero] at hcard
    have hne0 := Finset.card_pos.mpr ⟨c, hmem⟩
    omega
  have hdenom_pos : 0 < lam ilast - (n : ℝ) * lam ilast - (k : ℝ) := by
    have hsum_le : (rest.card : ℝ) * lam ilast ≤ ∑ i ∈ rest, lam i := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun i _ => hanti (Fin.le_def.mpr ?_)
      change i.val ≤ n - 1
      omega
    rw [hrest_card, hrest_sum, Nat.cast_sub (by omega), Nat.cast_one] at hsum_le
    have hne_eq : ((n : ℝ) - 1) * lam ilast ≠ -(k : ℝ) := by
      intro heq
      have hdiff_zero : ∑ i ∈ rest, (lam i - lam ilast) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hrest_card,
          Nat.cast_sub (by omega), Nat.cast_one, hrest_sum, heq]
        ring
      have hall_eq : ∀ i ∈ rest, lam i = lam ilast := by
        intro i hi
        have hnonneg : ∀ j ∈ rest, 0 ≤ lam j - lam ilast := fun j _ => by
          have : lam ilast ≤ lam j := hanti (Fin.le_def.mpr (by change j.val ≤ n - 1; omega))
          linarith
        have h0 := Finset.sum_eq_zero_iff_of_nonneg hnonneg |>.mp hdiff_zero i hi
        linarith
      have hsq_eq : ∑ i ∈ rest, lam i ^ 2 = ((n : ℝ) - 1) * lam ilast ^ 2 := by
        have hcongr : ∑ i ∈ rest, lam i ^ 2 = ∑ _i ∈ rest, lam ilast ^ 2 :=
          Finset.sum_congr rfl fun i hi => by rw [hall_eq i hi]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul, hrest_card, Nat.cast_sub (by omega),
          Nat.cast_one]
      have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
        have : (1 : ℝ) < n := by exact_mod_cast h1
        linarith
      have hsq_val : ((n : ℝ) - 1) * ((n : ℝ) * (k : ℝ) - (k : ℝ) ^ 2) = (k : ℝ) ^ 2 := by
        calc ((n : ℝ) - 1) * ((n : ℝ) * (k : ℝ) - (k : ℝ) ^ 2)
            = ((n : ℝ) - 1) * (((n : ℝ) - 1) * lam ilast ^ 2) := by rw [← hrest_sq, hsq_eq]
          _ = (((n : ℝ) - 1) * lam ilast) ^ 2 := by ring
          _ = (-(k : ℝ)) ^ 2 := by rw [heq]
          _ = (k : ℝ) ^ 2 := by ring
      have hkn : (k : ℝ) = (n : ℝ) - 1 := by
        have hfac : (n : ℝ) * (k : ℝ) * ((n : ℝ) - 1 - (k : ℝ)) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with hnk0 | hdiff
        · exfalso
          have : (0 : ℝ) < (n : ℝ) * (k : ℝ) := by positivity
          linarith
        · linarith
      have hk_nat : k = n - 1 := by
        have : (k : ℝ) = ((n - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
          exact hkn
        exact_mod_cast this
      apply hne
      ext u v
      simp only [SimpleGraph.top_adj]
      constructor
      · exact fun huv => huv.ne
      · intro huv
        by_contra hnot
        have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := by
          intro w hw
          rw [SimpleGraph.mem_neighborFinset] at hw
          rw [Finset.mem_erase]
          exact ⟨hw.ne.symm, Finset.mem_univ _⟩
        have hcard_lt : (G.neighborFinset u).card < (Finset.univ.erase u).card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩)
          intro heqset
          have hvmem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩
          rw [← heqset, SimpleGraph.mem_neighborFinset] at hvmem
          exact hnot hvmem
        rw [G.card_neighborFinset_eq_degree, hreg u, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, hk_nat] at hcard_lt
        omega
    have hlt : ((n : ℝ) - 1) * lam ilast < -(k : ℝ) := lt_of_le_of_ne hsum_le hne_eq
    linarith
  have hquad : 0 ≤ ∑ i ∈ rest, (lam i1 - lam i) * (lam i - lam ilast) := by
    refine Finset.sum_nonneg fun i hi => mul_nonneg ?_ ?_
    · have hi0 : i ≠ i0 := (Finset.mem_erase.mp hi).1
      have hne0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
      refine sub_nonneg.mpr (hanti (Fin.le_def.mpr ?_))
      change (1 : ℕ) ≤ i.val
      omega
    · refine sub_nonneg.mpr (hanti (Fin.le_def.mpr ?_))
      change i.val ≤ n - 1
      omega
  have hexpand : ∑ i ∈ rest, (lam i1 - lam i) * (lam i - lam ilast) =
      (lam i1 + lam ilast) * (∑ i ∈ rest, lam i) - (∑ i ∈ rest, lam i ^ 2) -
        (rest.card : ℝ) * lam i1 * lam ilast := by
    have hterm : ∀ i : Fin n, (lam i1 - lam i) * (lam i - lam ilast) =
        (lam i1 + lam ilast) * lam i - lam i ^ 2 - lam i1 * lam ilast := fun i => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hexpand, hrest_sum, hrest_sq, hrest_card, Nat.cast_sub (by omega), Nat.cast_one] at hquad
  rw [div_le_iff₀ hdenom_pos]
  linarith
