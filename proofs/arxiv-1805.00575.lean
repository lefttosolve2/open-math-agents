import OMAStatements.S_arxiv_1805_00575

/-!
The coefficients are the signs of the derangements. Antisymmetrizing all
permutations gives a determinant with repeated rows. Terms with fixed
points vanish individually because the corresponding edge matrix is traceless.
-/

open scoped BigOperators

noncomputable section

namespace LocalTraceRelation

open OMA.S_arxiv_1805_00575

private theorem trace_edge {n : ℕ} (hn : 0 < n) (a b : Fin n) :
    ∑ u : Fin n, edgeMatrix n a b u u = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  by_cases hab : a = b
  · subst b
    simp [edgeMatrix, Finset.sum_sub_distrib, eq_comm, hn']
  · have h (u : Fin n) : ¬ (u = a ∧ u = b) :=
      fun h => hab (h.1.symm.trans h.2)
    simp [edgeMatrix, hab, h]

private theorem fixedpoint_zero {d n : ℕ} (σ : Equiv.Perm (Fin d))
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ)
    (htr : ∀ i, ∑ u, B i u u = 0) (i : Fin d) (hi : σ i = i) :
    vertexTensor σ B = 0 := by
  classical
  unfold vertexTensor
  rw [← (Equiv.funSplitAt i (Fin n)).symm.sum_comp]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro y _
  let g := fun j : Fin d => if h : j ≠ i then
    B j (y ⟨j, h⟩) (y ⟨σ j, fun he => h (σ.injective (he.trans hi.symm))⟩) else 1
  have hprod (u : Fin n) :
      (∏ j, B j (((Equiv.funSplitAt i (Fin n)).symm (u, y)) j)
        (((Equiv.funSplitAt i (Fin n)).symm (u, y)) (σ j))) =
      B i u u * ∏ j ∈ (Finset.univ.erase i), g j := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp [hi]
    · apply Finset.prod_congr rfl
      intro j hj
      have hj' : j ≠ i := Finset.ne_of_mem_erase hj
      have hsj : σ j ≠ i := fun h => hj' (σ.injective (h.trans hi.symm))
      simp [Equiv.funSplitAt, Equiv.piSplitAt, g, hj', hsj]
  simp_rw [hprod, ← Finset.sum_mul, htr, zero_mul]

private def coeff {d : ℕ} (σ : Equiv.Perm (Fin d)) : ℝ :=
  ((Equiv.Perm.sign σ : ℤˣ) : ℤ)

private theorem signed_sum (n : ℕ) (B : Fin (n + 1) → Matrix (Fin n) (Fin n) ℝ) :
    ∑ σ : Equiv.Perm (Fin (n + 1)), coeff σ * vertexTensor σ B = 0 := by
  classical
  simp only [vertexTensor, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro x _
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun i j => B j (x j) (x i)
  have hn : ¬ Function.Injective x := by
    intro h
    have hh := Fintype.card_le_of_injective x h
    simp at hh
  obtain ⟨i, j, h, hij⟩ := Function.not_injective_iff.mp hn
  have hM : M.det = 0 := Matrix.det_zero_of_row_eq hij (funext fun k => by
    change B k (x k) (x i) = B k (x k) (x j)
    rw [h])
  rw [Matrix.det_apply'] at hM
  exact hM

private theorem derangement_sum (n : ℕ) (B : Fin (n + 1) → Matrix (Fin n) (Fin n) ℝ)
    (htr : ∀ i, ∑ u, B i u u = 0) :
    ∑ σ : Tangle (n + 1), coeff σ.val * vertexTensor σ.val B = 0 := by
  classical
  let P := fun σ : Equiv.Perm (Fin (n + 1)) => ∀ i, σ i ≠ i
  have hfilter :
      ∑ σ : Equiv.Perm (Fin (n + 1)) with P σ, coeff σ * vertexTensor σ B = 0 := by
    calc
      _ = ∑ σ : Equiv.Perm (Fin (n + 1)), coeff σ * vertexTensor σ B := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro σ _ hs
        have hp : ¬ P σ := fun hp => hs (by simp [hp])
        change ¬ ∀ i, σ i ≠ i at hp
        push Not at hp
        obtain ⟨i, hi⟩ := hp
        rw [fixedpoint_zero σ B htr i hi, mul_zero]
      _ = 0 := signed_sum n B
  let f : Equiv.Perm (Fin (n + 1)) → ℝ := fun σ => coeff σ * vertexTensor σ B
  change ∑ σ : {σ // P σ}, f σ.val = 0
  calc
    _ = ∑ σ ∈ Finset.univ.filter P, f σ :=
      (Finset.sum_subtype (Finset.univ.filter P) (by simp) f).symm
    _ = 0 := hfilter

private theorem relation (n : ℕ) (hn : 0 < n) :
    ∃ c : Tangle (n + 1) → ℝ, c ≠ 0 ∧
      ∀ τ : Tangle (n + 1), ∑ σ, c σ * tensorPairing n σ τ = 0 := by
  classical
  have hrot (i : Fin (n + 1)) : finRotate (n + 1) i ≠ i := by
    intro hi
    have hv := congrArg Fin.val hi
    rw [coe_finRotate] at hv
    split at hv
    · rename_i hx
      rw [hx] at hv
      simp at hv
      omega
    · omega
  let ρ : Tangle (n + 1) := ⟨finRotate _, hrot⟩
  refine ⟨fun σ => coeff σ.val, ?_, ?_⟩
  · intro he
    have hz : coeff ρ.val = 0 := congrFun he ρ
    have hnz : ((Equiv.Perm.sign ρ.val : ℤˣ) : ℤ) ≠ 0 := Units.ne_zero _
    unfold coeff at hz
    exact hnz (by exact_mod_cast hz)
  · intro τ
    simp only [tensorPairing, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro b _
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    rw [derangement_sum n _ (fun i => trace_edge hn (a i) (b i)), zero_mul]

end LocalTraceRelation

open OMA.S_arxiv_1805_00575

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_00575.main := by
  classical
  intro n hn
  obtain ⟨c, hne, hc⟩ := LocalTraceRelation.relation n hn
  have hs (σ : Tangle (n + 1)) :
      vertexScale n σ ≠ 0 := by
    unfold vertexScale
    positivity
  refine ⟨fun σ => c σ / vertexScale n σ, ?_, ?_⟩
  · intro h
    apply hne
    funext σ
    exact (div_eq_zero_iff.mp (congrFun h σ)).resolve_right (hs σ)
  · intro τ
    calc
      _ = ((n : ℝ) ^ (n + 1) * vertexScale n τ) *
          ∑ σ, c σ * tensorPairing n σ τ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro σ _
        unfold pairing
        field_simp [hs σ]
      _ = 0 := by rw [hc, mul_zero]
