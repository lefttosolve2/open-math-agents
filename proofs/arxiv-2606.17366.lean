import OMAStatements.S_arxiv_2606_17366

open OMA.S_arxiv_2606_17366

private def unknot : Polygon :=
  { toFun := fun i => (![0, 1, 4, 3, 6, 2, 5] : Vertex → Vertex) i
    invFun := fun i => (![0, 1, 5, 3, 2, 6, 4] : Vertex → Vertex) i
    left_inv := by decide +kernel
    right_inv := by decide +kernel }

private def trefoil : Polygon :=
  { toFun := fun i => (![0, 1, 4, 2, 5, 3, 6] : Vertex → Vertex) i
    invFun := fun i => (![0, 1, 3, 5, 2, 4, 6] : Vertex → Vertex) i
    left_inv := by decide +kernel
    right_inv := by decide +kernel }

private theorem validCloud :
    ∀ u v : Vertex, u ≠ 0 → v ≠ 0 → u ≠ v →
      squaredDistance 0 u ≤ squaredDistance u v ∧
        squaredDistance 0 v ≤ squaredDistance u v := by decide +kernel

private theorem injectiveCloud : Function.Injective cloud := by
  intro u v h
  have h' := congrFun h 0
  exact (show ∀ i j : Vertex, cloud i 0 = cloud j 0 → i = j from by decide +kernel) u v h'

private theorem trefoilDiagram :
    diagram trefoil = [⟨0, 4, 132, 31, 58, 192⟩,
      ⟨2, 4, 290, 109, 215, -1098⟩, ⟨2, 6, 95, 65, 45, 525⟩] := by
  decide +kernel

private theorem trefoilVisits :
    visits trefoil = [⟨0, 31, 132, 0, true⟩, ⟨2, 109, 290, 1, false⟩,
      ⟨2, 65, 95, 2, true⟩, ⟨4, 58, 132, 0, false⟩,
      ⟨4, 215, 290, 1, true⟩, ⟨6, 45, 95, 2, false⟩] := by
  unfold visits
  rw [trefoilDiagram]
  cbv

private theorem crossingSeparation :
    ∀ c : Crossing, c ∈ diagram trefoil → c.heightGap ≠ 0 := by
  intro c h
  rw [trefoilDiagram] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> decide

private theorem fillCycle (s : ℝ) (c : Cycle s) :
    ∃ f : ConeChain s, ∀ u v, f.boundary u v = c.coeff u v := by
  let coeff : Vertex → Vertex → ZMod 2 := fun u v =>
    if u = 0 ∨ v = 0 then 0 else c.coeff u v
  let f : ConeChain s :=
    { coeff := coeff
      symm := fun u v => by simp [coeff, or_comm, c.symm u v]
      diagonal := fun u => by simp [coeff, c.diagonal]
      apex := fun u => by simp [coeff]
      supported := by
        intro u v hn
        have hu : u ≠ 0 := fun he => hn (by simp [coeff, he])
        have hv : v ≠ 0 := fun he => hn (by simp [coeff, he])
        have huv : u ≠ v := fun he => hn (by simp [coeff, he, c.diagonal])
        have h : (squaredDistance u v : ℝ) ≤ s := le_of_not_gt fun hg =>
          hn (by simp [coeff, hu, hv, c.supported u v hg])
        obtain ⟨hu', hv'⟩ := validCloud u v hu hv huv
        exact ⟨h, (Int.cast_le.mpr hu').trans h, (Int.cast_le.mpr hv').trans h⟩ }
  have sumCoeff (u : Vertex) (hu : u ≠ 0) : (∑ k, coeff u k) = c.coeff u 0 := by
    have hterm (k : Vertex) :
        coeff u k + (if k = 0 then c.coeff u 0 else 0) = c.coeff u k := by
      by_cases hk : k = 0
      · simp [coeff, hk]
      · simp [coeff, hu, hk]
    have hs := Finset.sum_congr rfl (fun k _ => hterm k : ∀ k ∈ (Finset.univ : Finset Vertex), _)
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _), c.closed] at hs
    exact (eq_neg_of_add_eq_zero_left hs).trans (ZMod.neg_eq_self_mod_two _)
  refine ⟨f, fun u v => ?_⟩
  by_cases huv : u = v
  · simp [ConeChain.boundary, huv, c.diagonal]
  by_cases hu : u = 0
  · subst u
    have hv : v ≠ 0 := Ne.symm huv
    simpa [ConeChain.boundary, huv, f, c.symm 0 v] using sumCoeff v hv
  by_cases hv : v = 0
  · subst v
    simpa [ConeChain.boundary, hu, f] using sumCoeff u hu
  simp [ConeChain.boundary, coeff, f, huv, hu, hv]

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_17366.main := by
  refine ⟨injectiveCloud, ?_, ?_, fillCycle⟩
  · unfold projectedGeneralPosition
    decide +kernel
  · refine ⟨unknot, trefoil, ?_, ?_, ?_, ?_⟩
    · ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨trefoil.symm (unknot i), by simp⟩
      · rintro ⟨i, rfl⟩
        exact ⟨unknot.symm (trefoil i), by simp⟩
    · decide +kernel
    · refine ⟨crossingSeparation, ?_⟩
      rw [trefoilVisits]
      decide +kernel
    · unfold gaussWord
      rw [trefoilVisits]
      rfl

