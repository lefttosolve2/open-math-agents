import OMAStatements.S_mo_437773

open Finset OMA.S_mo_437773

theorem OMA.solution : type_of% @OMA.S_mo_437773.main := by
  classical
  intro d k ε hε s hsk hsd
  by_cases hs : s = 0
  · subst s
    refine ⟨{0}, ?_, ?_, ?_⟩ <;> simp [volume, filter_singleton]
  have hspos : (0 : ℝ) < s := by exact_mod_cast Nat.pos_of_ne_zero hs
  let U := (univ : Finset (Fin d)).powersetCard s
  let sep (z t : Finset (Fin d)) := ε ^ 2 * s < 2 * ((z \ t).card : ℝ)
  let families := U.powerset.filter (fun C : Finset (Finset (Fin d)) => (C : Set _).Pairwise sep)
  have hnil : ∅ ∈ families := by simp [families]
  obtain ⟨C, hC, hmax⟩ := families.exists_max_image Finset.card ⟨_, hnil⟩
  obtain ⟨hCU, hpair⟩ := mem_filter.mp hC
  have hsub : C ⊆ U := mem_powerset.mp hCU
  have size {z} (hz : z ∈ U) : z.card = s := (mem_powersetCard.mp hz).2
  have cover {t} (ht : t ∈ U) : ∃ z ∈ C, ¬sep z t := by
    by_contra! h
    have hnot : t ∉ C := by
      intro htC
      have bad := h t htC
      simp [sep] at bad
      exact (not_lt_of_ge (mul_nonneg (sq_nonneg ε) hspos.le)) bad
    have hin : insert t C ∈ families := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ht hsub), ?_⟩
      intro a ha b hb hab
      simp only [coe_insert, Set.mem_insert_iff] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact (hab rfl).elim
      · have he := card_sdiff_comm ((size ht).trans (size (hsub hb)).symm)
        simpa only [sep, he] using h b hb
      · exact h a ha
      · exact hpair ha hb hab
    have := hmax _ hin
    rw [card_insert_of_notMem hnot] at this
    omega
  let rad := (range (s + 1)).filter (fun i : ℕ => 2 * (i : ℝ) ≤ ε ^ 2 * s)
  let shell (z : Finset (Fin d)) (i : ℕ) :=
    ((z.powersetCard i) ×ˢ ((univ \ z).powersetCard i)).image
      (fun p => (z \ p.1) ∪ p.2)
  have incl : U ⊆ C.biUnion (fun z => rad.biUnion (shell z)) := by
    intro t ht
    obtain ⟨z, hz, hnear⟩ := cover ht
    have hzsize := size (hsub hz)
    have hdist := card_sdiff_comm (hzsize.trans (size ht).symm)
    let i := (z \ t).card
    have hi : i ∈ rad := by
      refine mem_filter.mpr ⟨mem_range.mpr ?_, le_of_not_gt hnear⟩
      have hh : (z \ t).card ≤ z.card := card_le_card sdiff_subset
      omega
    refine mem_biUnion.mpr ⟨z, hz, mem_biUnion.mpr ⟨i, hi, ?_⟩⟩
    apply mem_image.mpr
    refine ⟨(z \ t, t \ z), mem_product.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset, rfl⟩,
      mem_powersetCard.mpr ⟨?_, hdist.symm⟩⟩, ?_⟩
    · intro j hj
      exact mem_sdiff.mpr ⟨mem_univ j, (mem_sdiff.mp hj).2⟩
    · ext j
      simp only [mem_union, mem_sdiff]
      tauto
  have upper (z : Finset (Fin d)) (hz : z ∈ C) : (rad.biUnion (shell z)).card ≤ volume d s ε := by
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro i _
    exact card_image_le.trans_eq (by simp [card_powersetCard, card_sdiff_of_subset (subset_univ z), size (hsub hz)])
  have count : d.choose s ≤ C.card * volume d s ε := calc
    _ = U.card := by simp [U, card_powersetCard]
    _ ≤ _ := card_le_card incl
    _ ≤ ∑ z ∈ C, (rad.biUnion (shell z)).card := card_biUnion_le
    _ ≤ ∑ _z ∈ C, volume d s ε := sum_le_sum upper
    _ = _ := by simp
  let h : ℝ := (Real.sqrt s)⁻¹
  have hh : h ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hspos).ne'
  have unit : h ^ 2 * (s : ℝ) = 1 := by
    dsimp [h]
    rw [inv_pow, Real.sq_sqrt hspos.le, inv_mul_cancel₀ hspos.ne']
  let vec (z : Finset (Fin d)) (j : Fin d) := if j ∈ z then h else 0
  have vinj : Function.Injective vec := by
    intro z t he
    ext j
    have hj := congrFun he j
    by_cases hz : j ∈ z <;> by_cases ht : j ∈ t <;> simp_all [vec]
  refine ⟨C.image vec, ?_, ?_, by simpa [card_image_of_injective _ vinj] using count⟩
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    have support : univ.filter (fun i => vec z i ≠ 0) = z := by ext; simp [vec, hh]
    refine ⟨by rw [support, size (hsub hz)]; exact hsk, ?_⟩
    have hsum : ∑ j, vec z j ^ 2 = z.card * h ^ 2 := by
      simp [vec, Finset.sum_ite, apply_ite (fun x : ℝ => x ^ 2)]
    rw [hsum, size (hsub hz), mul_comm, unit]
  · rintro x hx y hy hxy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hy
    have hc := hpair hz ht (fun eq => hxy (congrArg vec eq))
    have he := card_sdiff_comm ((size (hsub hz)).trans (size (hsub ht)).symm)
    have eq (j : Fin d) : (vec z j - vec t j) ^ 2 =
        (if j ∈ z \ t then h ^ 2 else 0) + (if j ∈ t \ z then h ^ 2 else 0) := by
      by_cases hzj : j ∈ z <;> by_cases htj : j ∈ t <;> simp [vec, hzj, htj]
    simp_rw [eq, Finset.sum_add_distrib]
    simp only [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, ← he]
    change ε ^ 2 * s < 2 * ((z \ t).card : ℝ) at hc
    apply (mul_lt_mul_iff_left₀ hspos).mp
    nlinarith only [hc, congrArg (fun a : ℝ => ((z \ t).card : ℝ) * a) unit]
