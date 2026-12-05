import OMAReductions.R_Green69_green_69_R3

-- Step Green69.green_69.R3.H3: hypothesis H3 of reduction Green69.green_69.R3
-- Credit: @markgoho

namespace OMA.G69H3

open MvPolynomial

/-- The horizontal shear as a linear equivalence. -/
noncomputable def sh (s : ℝ) : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (p.1 + s * p.2, p.2)
  invFun p := (p.1 - s * p.2, p.2)
  map_add' := by intro a b; ext <;> simp; ring
  map_smul' := by intro c a; ext <;> simp; ring
  left_inv := by intro p; ext <;> simp
  right_inv := by intro p; ext <;> simp

lemma mem_line (e : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) {z p q : ℝ × ℝ} (h : z ∈ line[ℝ, p, q]) :
    e z ∈ line[ℝ, e p, e q] := by
  have h1 : e.toLinearMap.toAffineMap z ∈
      (affineSpan ℝ ({p, q} : Set (ℝ × ℝ))).map e.toLinearMap.toAffineMap :=
    ⟨z, h, rfl⟩
  rw [AffineSubspace.map_span, Set.image_pair] at h1
  exact h1

lemma col_map (e : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) {s : Set (ℝ × ℝ)} (h : Collinear ℝ s) :
    Collinear ℝ (e '' s) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at h ⊢
  obtain ⟨p₀, v, h⟩ := h
  refine ⟨e p₀, e v, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨r, rfl⟩ := h p hp
  exact ⟨r, by simp⟩

lemma deg_bind (g : Fin 2 → MvPolynomial (Fin 2) ℝ) (hg : ∀ i, (g i).totalDegree ≤ 1)
    (F : MvPolynomial (Fin 2) ℝ) : (bind₁ g F).totalDegree ≤ F.totalDegree := by
  have h : bind₁ g F = ∑ d ∈ F.support, C (F.coeff d) * ∏ i ∈ d.support, g i ^ d i := by
    change aeval g F = _
    rw [aeval_def, eval₂_eq]
    rfl
  rw [h]
  refine (totalDegree_finsetSum_le fun d hd => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (le_totalDegree hd)
  exact (totalDegree_pow _ _).trans (by
    have := hg i
    calc d i * (g i).totalDegree ≤ d i * 1 := Nat.mul_le_mul_left _ this
      _ = d i := Nat.mul_one _)

lemma degX0 (s : ℝ) : (X 0 + C s * X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · simp
  · refine (totalDegree_mul _ _).trans ?_
    simp

lemma deg_sub (s : ℝ) (i : Fin 2) :
    ((![X 0 + C s * X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) ℝ) i).totalDegree ≤ 1 := by
  fin_cases i
  · exact degX0 s
  · simp

lemma eval_bind (s : ℝ) (a : ℝ × ℝ) (F : MvPolynomial (Fin 2) ℝ) :
    eval ![a.1, a.2] (bind₁ ![X 0 + C s * X 1, X 1] F)
      = eval ![(sh s a).1, (sh s a).2] F := by
  induction F using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    fin_cases i <;> simp [sh]

lemma cubic (s : ℝ) {T S : Finset (ℝ × ℝ)} (hS : ∀ a ∈ S, sh s a ∈ T)
    (hT : Green69.OnCubic T) : Green69.OnCubic S := by
  obtain ⟨F, hF, hdeg, hz⟩ := hT
  refine ⟨bind₁ ![X 0 + C s * X 1, X 1] F, ?_, (deg_bind _ (deg_sub s) F).trans hdeg, ?_⟩
  · intro h0
    apply hF
    have h1 : bind₁ ![X 0 + C (-s) * X 1, X 1] (bind₁ ![X 0 + C s * X 1, X 1] F) = F := by
      rw [bind₁_bind₁]
      have : (fun i => bind₁ ![X 0 + C (-s) * X 1, X 1]
          ((![X 0 + C s * X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) ℝ) i)) = X := by
        funext i
        fin_cases i
        · simp
        · simp
      rw [this, bind₁_X_left]
      rfl
    rw [h0] at h1
    simpa using h1.symm
  · intro a ha
    rw [eval_bind]
    exact hz _ (hS a ha)

end OMA.G69H3

open OMA.G69H3 in
theorem OMA.solution : OMA.R_Green69_green_69_R3.H3 := by
  classical
  intro B
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset
    ((B ×ˢ B).image fun pq : (ℝ × ℝ) × (ℝ × ℝ) => (pq.2.1 - pq.1.1) / (pq.1.2 - pq.2.2))
  refine ⟨s, ?_⟩
  intro f
  have hf : ∀ p : ℝ × ℝ, f p = sh s p := fun _ => rfl
  have hfi : Function.Injective f := by
    intro a b h
    apply (sh s).injective
    rw [← hf, ← hf, h]
  have hline : ∀ {z p q : ℝ × ℝ}, z ∈ line[ℝ, p, q] → f z ∈ line[ℝ, f p, f q] := by
    intro z p q h
    simp only [hf]
    exact mem_line _ h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp q hq h
    have h' : p.1 + s * p.2 = q.1 + s * q.2 := h
    by_cases h2 : p.2 = q.2
    · refine Prod.ext ?_ h2
      rw [h2] at h'
      linarith
    · exfalso
      apply hs
      rw [Finset.mem_image]
      refine ⟨(p, q), Finset.mem_product.2 ⟨hp, hq⟩, ?_⟩
      have h3 : p.2 - q.2 ≠ 0 := sub_ne_zero.2 h2
      show (q.1 - p.1) / (p.2 - q.2) = s
      rw [div_eq_iff h3]
      linarith
  · intro k hk S hS hcol
    have hsub : S.image (sh s).symm ⊆ B := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨b, hb, hb2⟩ := Finset.mem_image.1 (hS hy)
      rw [← hb2, hf]
      simpa using hb
    have hc : Collinear ℝ ((S.image (sh s).symm : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
      rw [Finset.coe_image]
      exact col_map (sh s).symm hcol
    have := hk _ hsub hc
    rwa [Finset.card_image_of_injective _ (sh s).symm.injective] at this
  · unfold Green69.numPairsWithThird
    apply Finset.card_le_card_of_injOn (Prod.map f f)
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hx ⊢
      obtain ⟨⟨h1, h2⟩, hne, z, hz, hz1, hz2, hzl⟩ := hx
      exact ⟨⟨Finset.mem_image_of_mem f h1, Finset.mem_image_of_mem f h2⟩, hfi.ne hne,
        f z, Finset.mem_image_of_mem f hz, hfi.ne hz1, hfi.ne hz2, hline hzl⟩
    · exact (Prod.map_injective.2 ⟨hfi, hfi⟩).injOn
  · intro p hp
    apply Finset.card_le_card_of_injOn f
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_filter] at hq ⊢
      obtain ⟨h1, hne, z, hz, hz1, hz2, hzl⟩ := hq
      exact ⟨Finset.mem_image_of_mem f h1, hfi.ne hne,
        f z, Finset.mem_image_of_mem f hz, hfi.ne hz1, hfi.ne hz2, hline hzl⟩
    · exact hfi.injOn
  · intro T hT hc
    refine ⟨B.filter (fun p => f p ∈ T), Finset.filter_subset _ _, ?_,
      cubic s (fun a ha => by rw [← hf]; exact (Finset.mem_filter.1 ha).2) hc⟩
    calc T.card ≤ ((B.filter (fun p => f p ∈ T)).image f).card := by
          apply Finset.card_le_card
          intro t ht
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (hT ht)
          exact Finset.mem_image_of_mem f (Finset.mem_filter.2 ⟨hb, ht⟩)
      _ ≤ _ := Finset.card_image_le
