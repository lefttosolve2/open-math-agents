import OMAReductions.R_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio_R2

open OMA.S_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio

namespace OMA_McMullen_R2_H3

private lemma exists_nonzero_orth_vec {d n : ℕ} (hd : 1 ≤ d) (x : Fin n → (Fin d → ℝ))
    (t : Finset (Fin n)) (ht : t.card = d) (i₀ : Fin n) (hi₀ : i₀ ∈ t) :
    ∃ a : Fin d → ℝ, (∃ k₀ : Fin d, a k₀ ≠ 0) ∧
      ∀ j ∈ t, ∑ k : Fin d, a k * (x j k - x i₀ k) = 0 := by
  let L : (Fin d → ℝ) →ₗ[ℝ] ({j : Fin n // j ∈ t.erase i₀} → ℝ) :=
    { toFun := fun a j => ∑ k : Fin d, a k * (x j.1 k - x i₀ k)
      map_add' := fun a b => by ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a => by ext j; simp [mul_assoc, Finset.mul_sum] }
  have hnotinj : ¬ Function.Injective L := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      Finset.card_erase_of_mem hi₀, ht] at hle
    omega
  rw [Function.Injective] at hnotinj
  push_neg at hnotinj
  obtain ⟨a₁, a₂, heq, hne⟩ := hnotinj
  let a : Fin d → ℝ := a₁ - a₂
  have ha_ne : a ≠ 0 := sub_ne_zero.mpr hne
  have hk₀ : ∃ k₀ : Fin d, a k₀ ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact ha_ne (funext hall)
  refine ⟨a, hk₀, fun j hj => ?_⟩
  by_cases hji : j = i₀
  · subst hji; simp
  · have hj' : j ∈ t.erase i₀ := Finset.mem_erase.mpr ⟨hji, hj⟩
    have hL : L a = 0 := by simp only [a, map_sub, heq, sub_self]
    have := congrFun hL ⟨j, hj'⟩
    simpa [L] using this

private noncomputable def momentPt (d : ℕ) (u : ℝ) : Fin d → ℝ :=
  fun k => u ^ (k.1 + 1)

private noncomputable def hypPoly {d : ℕ} (a b : Fin d → ℝ) : Polynomial ℝ :=
  (∑ k : Fin d, Polynomial.C (a k) * Polynomial.X ^ (k.1 + 1)) -
    Polynomial.C (∑ k : Fin d, a k * b k)

private lemma hypPoly_eval {d : ℕ} (a b : Fin d → ℝ) (u : ℝ) :
    (hypPoly a b).eval u = ∑ k : Fin d, a k * (momentPt d u k - b k) := by
  unfold hypPoly momentPt
  simp only [Polynomial.eval_sub, Polynomial.eval_finset_sum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma hypPoly_ne_zero {d : ℕ} {a : Fin d → ℝ} (b : Fin d → ℝ)
    (hk₀ : ∃ k₀ : Fin d, a k₀ ≠ 0) : hypPoly a b ≠ 0 := by
  obtain ⟨k₀, hak₀⟩ := hk₀
  intro h0
  have hc := congrArg (fun p : Polynomial ℝ => p.coeff (k₀.1 + 1)) h0
  simp only [hypPoly, Polynomial.coeff_sub, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_C, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    ↓reduceIte, sub_zero, Polynomial.coeff_zero] at hc
  have hsum : ∑ k : Fin d, a k * (if k₀.1 + 1 = k.1 + 1 then (1 : ℝ) else 0) = a k₀ := by
    rw [Finset.sum_eq_single k₀]
    · simp
    · intro k _ hk
      have hne : k₀.1 ≠ k.1 := fun h => hk (Fin.ext h).symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  rw [hsum] at hc
  exact hak₀ hc

end OMA_McMullen_R2_H3

theorem OMA.solution :
    OMA.R_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio_R2.H3 := by
  classical
  open OMA_McMullen_R2_H3 in
  intro d n hn x hx
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨fun _ => Fin.elim0, ?_, fun i => funext fun j => Fin.elim0 j⟩
    intro s hs
    haveI : Subsingleton s := Fintype.card_le_one_iff_subsingleton.mp (by rw [Fintype.card_coe, hs])
    exact affineIndependent_of_subsingleton ℝ _
  · have hd : 1 ≤ d := by omega
    let Dsets : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard d
    have hD_exists : ∀ t ∈ Dsets,
        ∃ i₀ : Fin n, i₀ ∈ t ∧ ∃ a : Fin d → ℝ, (∃ k₀ : Fin d, a k₀ ≠ 0) ∧
          ∀ j ∈ t, ∑ k : Fin d, a k * (x j k - x i₀ k) = 0 := by
      intro t ht
      have htcard : t.card = d := (Finset.mem_powersetCard.mp ht).2
      have htne : t.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i₀, hi₀⟩ := htne
      obtain ⟨a, ha_ne, ha_orth⟩ := exists_nonzero_orth_vec hd x t htcard i₀ hi₀
      exact ⟨i₀, hi₀, a, ha_ne, ha_orth⟩
    choose base hbase_mem avec havec_ne havec_orth using hD_exists
    let bad : Finset ℝ :=
      Dsets.attach.biUnion fun t => (hypPoly (avec t.1 t.2) (x (base t.1 t.2))).roots.toFinset
    obtain ⟨u, hu_not⟩ := Infinite.exists_notMem_finset bad
    let p : Fin d → ℝ := momentPt d u
    let x' : Fin (n + 1) → (Fin d → ℝ) := Fin.snoc x p
    refine ⟨x', ?_, fun i => by simp [x', Fin.snoc_castSucc]⟩
    intro s hs
    by_cases hlast : Fin.last n ∈ s
    · let s_rest : Finset (Fin (n + 1)) := s.erase (Fin.last n)
      let t : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.castSucc ∈ s_rest)
      have hcast_inj : Function.Injective (Fin.castSucc : Fin n → Fin (n + 1)) :=
        Fin.castSucc_injective n
      have hs_rest_eq : t.image Fin.castSucc = s_rest := by
        ext z
        simp only [t, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hz
          have hne : z ≠ Fin.last n := (Finset.mem_erase.mp hz).1
          refine ⟨z.castPred hne, ?_, Fin.castSucc_castPred z hne⟩
          rwa [Fin.castSucc_castPred z hne]
      have ht_card : t.card = d := by
        have h1 : s_rest.card = t.card := hs_rest_eq ▸ Finset.card_image_of_injective t hcast_inj
        have h2 : s_rest.card = s.card - 1 := Finset.card_erase_of_mem hlast
        omega
      have htD : t ∈ Dsets := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ t, ht_card⟩
      let i₀ : Fin n := base t htD
      have hi₀_t : i₀ ∈ t := hbase_mem t htD
      have hi₀_s : i₀.castSucc ∈ s := by
        have h1 : i₀.castSucc ∈ s_rest := by
          rw [← hs_rest_eq]; exact Finset.mem_image_of_mem _ hi₀_t
        exact Finset.mem_of_mem_erase h1
      have hnot_sub : ∃ j₀ : Fin n, j₀ ∉ t := by
        by_contra hall
        push_neg at hall
        have huniv : t = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
        have := congrArg Finset.card huniv
        rw [ht_card, Finset.card_univ, Fintype.card_fin] at this
        omega
      obtain ⟨j₀, hj₀_not⟩ := hnot_sub
      have hjt_card : (insert j₀ t).card = d + 1 := by
        rw [Finset.card_insert_of_notMem hj₀_not, ht_card]
      have haff_jt : AffineIndependent ℝ (fun i : ↥(insert j₀ t) => x i.1) := hx (insert j₀ t) hjt_card
      have hli_jt := (affineIndependent_iff_linearIndependent_vsub ℝ
        (fun i : ↥(insert j₀ t) => x i.1) ⟨i₀, Finset.mem_insert_of_mem hi₀_t⟩).mp haff_jt
      rw [affineIndependent_iff_linearIndependent_vsub ℝ (fun i : s => x' i.1) ⟨i₀.castSucc, hi₀_s⟩]
      rw [Fintype.linearIndependent_iff]
      intro c hc
      let a : Fin d → ℝ := avec t htD
      have hpoly_ne : hypPoly a (x i₀) ≠ 0 := hypPoly_ne_zero (x i₀) (havec_ne t htD)
      have heval_ne : (hypPoly a (x i₀)).eval u ≠ 0 := by
        intro h0
        apply hu_not
        refine Finset.mem_biUnion.mpr ⟨⟨t, htD⟩, Finset.mem_attach _ _, ?_⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne]
        exact h0
      have hp_ne : ∑ k : Fin d, a k * (p k - x i₀ k) ≠ 0 := by
        rwa [← hypPoly_eval]
      let f : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun v => ∑ k : Fin d, a k * v k
          map_add' := fun v w => by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun r v => by simp [mul_left_comm, Finset.mul_sum] }
      have hf_zero : f (∑ z : {y : s // y ≠ ⟨i₀.castSucc, hi₀_s⟩},
          c z • (x' z.1.1 -ᵥ x' i₀.castSucc)) = 0 := by
        rw [hc, map_zero]
      rw [map_sum] at hf_zero
      let zlast : {y : s // y ≠ ⟨i₀.castSucc, hi₀_s⟩} :=
        ⟨⟨Fin.last n, hlast⟩, fun h => (Fin.castSucc_lt_last i₀).ne' (congrArg Subtype.val h)⟩
      have hsum_single : ∑ z : {y : s // y ≠ ⟨i₀.castSucc, hi₀_s⟩},
          f (c z • (x' z.1.1 -ᵥ x' i₀.castSucc)) = c zlast * f (p - x i₀) := by
        rw [Finset.sum_eq_single zlast]
        · rw [map_smul, smul_eq_mul]
          simp only [zlast, x', vsub_eq_sub, Fin.snoc_last, Fin.snoc_castSucc]
        · intro z _ hz
          rw [map_smul, smul_eq_mul]
          have hz_ne_last : z.1.1 ≠ Fin.last n := fun h => hz (Subtype.ext (Subtype.ext h))
          have hz_rest : z.1.1 ∈ s_rest := Finset.mem_erase.mpr ⟨hz_ne_last, z.1.2⟩
          rw [← hs_rest_eq, Finset.mem_image] at hz_rest
          obtain ⟨j, hj, hjeq⟩ := hz_rest
          have hfv : f (x' z.1.1 -ᵥ x' i₀.castSucc) = 0 := by
            rw [← hjeq]
            simp only [x', vsub_eq_sub, Fin.snoc_castSucc, f, LinearMap.coe_mk, AddHom.coe_mk]
            exact havec_orth t htD j hj
          rw [hfv, mul_zero]
        · intro h; exact absurd (Finset.mem_univ zlast) h
      rw [hsum_single] at hf_zero
      have hclast : c zlast = 0 := by
        rcases mul_eq_zero.mp hf_zero with h1 | h2
        · exact h1
        · exact absurd h2 hp_ne
      -- Now reduce to linear independence on insert j₀ t
      rw [Fintype.linearIndependent_iff] at hli_jt
      let c_jt : {y : ↥(insert j₀ t) // y ≠ ⟨i₀, Finset.mem_insert_of_mem hi₀_t⟩} → ℝ := fun y =>
        if hy : y.1.1 ∈ t then
          let hy_s : y.1.1.castSucc ∈ s := Finset.mem_of_mem_erase
            (hs_rest_eq ▸ Finset.mem_image_of_mem _ hy)
          c ⟨⟨y.1.1.castSucc, hy_s⟩, fun h =>
            y.2 (Subtype.ext (hcast_inj (congrArg Subtype.val h)))⟩
        else 0
      have hc_jt_sum : ∑ y : {y : ↥(insert j₀ t) // y ≠ ⟨i₀, Finset.mem_insert_of_mem hi₀_t⟩},
          c_jt y • (x y.1.1 -ᵥ x i₀) = 0 := by
        rw [← hc]
        -- Map between non-last elements of s \ {i₀} and elements of t \ {i₀}
        have hdrop_last : ∑ z : {y : s // y ≠ ⟨i₀.castSucc, hi₀_s⟩},
            c z • (x' z.1.1 -ᵥ x' i₀.castSucc) =
            ∑ z ∈ Finset.univ.erase zlast, c z • (x' z.1.1 -ᵥ x' i₀.castSucc) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ zlast), hclast, zero_smul, zero_add]
        rw [hdrop_last]
        have hdrop_j0 : ∑ y : {y : ↥(insert j₀ t) // y ≠ ⟨i₀, Finset.mem_insert_of_mem hi₀_t⟩},
            c_jt y • (x y.1.1 -ᵥ x i₀) =
            ∑ y ∈ Finset.univ.filter (fun y : {y : ↥(insert j₀ t) // y ≠ ⟨i₀, Finset.mem_insert_of_mem hi₀_t⟩} => y.1.1 ∈ t),
              c_jt y • (x y.1.1 -ᵥ x i₀) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun y _ hy => ?_
          have hnot : y.1.1 ∉ t := by simpa using hy
          simp [c_jt, hnot]
        rw [hdrop_j0]
        refine Finset.sum_nbij
          (fun y =>
            if hy : y.1.1 ∈ t then
              ⟨⟨y.1.1.castSucc, Finset.mem_of_mem_erase (hs_rest_eq ▸ Finset.mem_image_of_mem _ hy)⟩,
                fun h => y.2 (Subtype.ext (hcast_inj (congrArg Subtype.val h)))⟩
            else zlast) ?_ ?_ ?_ ?_
        · intro y hy
          have hyt : y.1.1 ∈ t := (Finset.mem_filter.mp hy).2
          simp only [dif_pos hyt, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
          intro heq
          exact (Fin.castSucc_lt_last y.1.1).ne (congrArg (fun q => q.1.1) heq)
        · intro y1 hy1 y2 hy2 heq
          have h1 : y1.1.1 ∈ t := (Finset.mem_filter.mp hy1).2
          have h2 : y2.1.1 ∈ t := (Finset.mem_filter.mp hy2).2
          simp only [dif_pos h1, dif_pos h2] at heq
          exact Subtype.ext (Subtype.ext (hcast_inj (congrArg (fun q => q.1.1) heq)))
        · intro z hz
          have hzne : z ≠ zlast := (Finset.mem_erase.mp hz).1
          have hz_ne_last : z.1.1 ≠ Fin.last n := fun h => hzne (Subtype.ext (Subtype.ext h))
          have hz_rest : z.1.1 ∈ s_rest := Finset.mem_erase.mpr ⟨hz_ne_last, z.1.2⟩
          rw [← hs_rest_eq, Finset.mem_image] at hz_rest
          obtain ⟨j, hjt, hjeq⟩ := hz_rest
          have hjne : j ≠ i₀ := fun h => z.2 (Subtype.ext (by rw [← hjeq, h]))
          refine ⟨⟨⟨j, Finset.mem_insert_of_mem hjt⟩, fun h => hjne (congrArg Subtype.val h)⟩, ?_, ?_⟩
          · simp [hjt]
          · simp only [dif_pos hjt]
            exact Subtype.ext (Subtype.ext hjeq)
        · intro y hy
          have hyt : y.1.1 ∈ t := (Finset.mem_filter.mp hy).2
          simp only [c_jt, dif_pos hyt, x', Fin.snoc_castSucc]
      have hall0 := hli_jt c_jt hc_jt_sum
      intro z
      by_cases hz : z = zlast
      · rw [hz]; exact hclast
      · have hz_ne_last : z.1.1 ≠ Fin.last n := fun h => hz (Subtype.ext (Subtype.ext h))
        have hz_rest : z.1.1 ∈ s_rest := Finset.mem_erase.mpr ⟨hz_ne_last, z.1.2⟩
        rw [← hs_rest_eq, Finset.mem_image] at hz_rest
        obtain ⟨j, hjt, hjeq⟩ := hz_rest
        have hjne : j ≠ i₀ := fun h => z.2 (Subtype.ext (by rw [← hjeq, h]))
        have h0 := hall0 ⟨⟨j, Finset.mem_insert_of_mem hjt⟩, fun h => hjne (congrArg Subtype.val h)⟩
        simp only [c_jt, dif_pos hjt] at h0
        have hzeq : (⟨⟨j.castSucc, Finset.mem_of_mem_erase (hs_rest_eq ▸ Finset.mem_image_of_mem _ hjt)⟩,
            fun h => hjne (hcast_inj (congrArg Subtype.val h))⟩ : {y : s // y ≠ ⟨i₀.castSucc, hi₀_s⟩}) = z :=
          Subtype.ext (Subtype.ext hjeq)
        rwa [hzeq] at h0
    · let s₀ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.castSucc ∈ s)
      have hcast_inj : Function.Injective (Fin.castSucc : Fin n → Fin (n + 1)) :=
        Fin.castSucc_injective n
      have himg : s₀.image Fin.castSucc = s := by
        ext z
        simp only [s₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hz
          have hne : z ≠ Fin.last n := fun h => hlast (h ▸ hz)
          refine ⟨z.castPred hne, ?_, Fin.castSucc_castPred z hne⟩
          rwa [Fin.castSucc_castPred z hne]
      have hs₀_card : s₀.card = d + 1 := by
        have h1 : (s₀.image Fin.castSucc).card = s₀.card := Finset.card_image_of_injective s₀ hcast_inj
        rw [himg, hs] at h1; exact h1.symm
      have haff := hx s₀ hs₀_card
      let e : s ↪ s₀ :=
        { toFun := fun z =>
            let hne : z.1 ≠ Fin.last n := fun h => hlast (h ▸ z.2)
            ⟨z.1.castPred hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by rw [Fin.castSucc_castPred]; exact z.2⟩⟩
          inj' := fun z1 z2 h => by
            have h1 : z1.1 ≠ Fin.last n := fun h' => hlast (h' ▸ z1.2)
            have h2 : z2.1 ≠ Fin.last n := fun h' => hlast (h' ▸ z2.2)
            have hval : z1.1.castPred h1 = z2.1.castPred h2 := congrArg Subtype.val h
            have := congrArg Fin.castSucc hval
            rw [Fin.castSucc_castPred, Fin.castSucc_castPred] at this
            exact Subtype.ext this }
      have hfeq : (fun i : s => x' i.1) = (fun i : s₀ => x i.1) ∘ e := by
        funext z
        have hne : z.1 ≠ Fin.last n := fun h => hlast (h ▸ z.2)
        change x' z.1 = x (z.1.castPred hne)
        have hz : z.1 = (z.1.castPred hne).castSucc := (Fin.castSucc_castPred z.1 hne).symm
        exact (congrArg x' hz).trans (by dsimp only [x']; rw [Fin.snoc_castSucc])
      rw [hfeq]
      exact haff.comp_embedding e
