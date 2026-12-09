import OMAStatements.S_mo_430441

open scoped BigOperators

private theorem real_multiple_mem {M : AddSubmonoid ℝ} {x : ℝ} (hx : x ∈ M) (n : ℕ) :
    (n : ℝ) * x ∈ M := by
  simpa only [nsmul_eq_mul] using nsmul_mem hx n

private theorem semigroup_generates_of_monoid {S : Set ℝ}
    (hS : AddSubmonoid.closure S = ⊤) : AddSubsemigroup.closure S = ⊤ := by
  let M := AddSubsemigroup.closure S
  have all (x : ℝ) : x = 0 ∨ x ∈ M := by
    have hx : x ∈ AddSubmonoid.closure S := by rw [hS]; exact AddSubmonoid.mem_top x
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx => exact Or.inr (AddSubsemigroup.subset_closure hx)
    | zero => exact Or.inl rfl
    | add x y _ _ hx hy =>
        rcases hx with rfl | hx
        · simpa only [zero_add] using hy
        rcases hy with rfl | hy
        · exact Or.inr (by rwa [add_zero])
        exact Or.inr (add_mem hx hy)
  have h0 : (0 : ℝ) ∈ M := by
    have h1 : (1 : ℝ) ∈ M := (all 1).resolve_left one_ne_zero
    have hn : (-1 : ℝ) ∈ M := (all (-1)).resolve_left (by norm_num)
    simpa using add_mem h1 hn
  apply top_unique
  intro x _
  rcases all x with rfl | h
  · exact h0
  · exact h

private theorem finite_sum_representation {S : Set ℝ} {x : ℝ}
    (hx : x ∈ AddSubmonoid.closure S) :
    ∃ (m : ℝ → ℕ) (F : Finset ℝ), (F : Set ℝ) ⊆ S ∧
      Function.support m ⊆ (F : Set ℝ) ∧ ∑ u ∈ F, (m u : ℝ) * u = x := by
  simpa only [nsmul_eq_mul] using AddSubmonoid.mem_closure_iff_exists_finset_subset.mp hx

private theorem positive_relation {S : Set ℝ} (hS : AddSubmonoid.closure S = ⊤) :
    ∃ (T : Finset ℝ) (a : ℝ → ℕ),
      T.Nonempty ∧ (T : Set ℝ) ⊆ S ∧ (∀ u ∈ T, 0 < a u) ∧
      ∑ u ∈ T, (a u : ℝ) * u = 0 := by
  classical
  obtain ⟨s, hs⟩ : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, AddSubmonoid.closure_empty] at hS
    have h1 : (1 : ℝ) ∈ (⊥ : AddSubmonoid ℝ) := hS.symm ▸ AddSubmonoid.mem_top 1
    simp at h1
  have hneg : -s ∈ AddSubmonoid.closure S := by rw [hS]; exact AddSubmonoid.mem_top _
  obtain ⟨f, F, hFS, hf, hfsum⟩ := finite_sum_representation hneg
  let a (u : ℝ) : ℕ := f u + if u = s then 1 else 0
  let T := (insert s F).filter (fun u => 0 < a u)
  have hsT : s ∈ T := by simp [T, a]
  have hFsum : ∑ u ∈ insert s F, (f u : ℝ) * u = -s := by
    rw [← hfsum]
    symm
    refine Finset.sum_subset (Finset.subset_insert s F) (fun u _ hu => ?_)
    have hfu : f u = 0 := by
      by_contra hn
      exact hu (hf hn)
    simp [hfu]
  have hsum : ∑ u ∈ insert s F, (a u : ℝ) * u = 0 := by
    simp only [a, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    rw [hFsum]
    simp [apply_ite, ite_mul]
  refine ⟨T, a, ⟨s, hsT⟩, ?_, ?_, ?_⟩
  · intro u hu
    rcases Finset.mem_insert.mp (Finset.mem_filter.mp hu).1 with rfl | huF
    · exact hs
    · exact hFS huF
  · intro u hu
    exact (Finset.mem_filter.mp hu).2
  · rw [← hsum]
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun u hu huT => ?_)
    have hzero : a u = 0 := by
      by_contra hn
      exact huT (Finset.mem_filter.mpr ⟨hu, Nat.pos_of_ne_zero hn⟩)
    simp [hzero]

private theorem redundant_generator {S : Set ℝ} (hS : AddSubmonoid.closure S = ⊤) :
    ∃ t ∈ S, AddSubmonoid.closure (S \ {t}) = ⊤ := by
  classical
  obtain ⟨T, a, hT, hTS, ha, hrel⟩ := positive_relation hS
  let enumerate := Fintype.equivFin (↥T)
  let idx (u : ℝ) : ℕ := if hu : u ∈ T then (enumerate ⟨u, hu⟩).val else 0
  let D := Fintype.card (↥T) + 1
  let L := ∏ u ∈ T, a u
  let K := D * L
  have hK : (K : ℝ) ≠ 0 := by
    have hL : 0 < L := Finset.prod_pos ha
    have hpos : 0 < K := Nat.mul_pos (by simp [D]) hL
    exact_mod_cast hpos.ne'
  have hdiv (u : ℝ) (hu : u ∈ T) : (a u : ℝ) * ((L / a u : ℕ) : ℝ) = (L : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' (Finset.dvd_prod_of_mem a hu)
  let x := (∑ u ∈ T, (a u : ℝ) * (idx u : ℝ) * u) / (K : ℝ)
  have hxK : (K : ℝ) * x = ∑ u ∈ T, (a u : ℝ) * (idx u : ℝ) * u := by
    simp [x, mul_div_cancel₀, mul_comm, hK]
  have hx : x ∈ AddSubmonoid.closure S := by rw [hS]; exact AddSubmonoid.mem_top _
  obtain ⟨m, F, hFS, hm, hsum⟩ := finite_sum_representation hx
  let U := (F ∪ T) \ T
  let y := ∑ u ∈ U, (m u : ℝ) * u
  have hparts : y + ∑ u ∈ T, (m u : ℝ) * u = x := by
    rw [← hsum]
    calc
      _ = ∑ u ∈ F ∪ T, (m u : ℝ) * u :=
        Finset.sum_sdiff (Finset.subset_union_right : T ⊆ F ∪ T)
      _ = _ := by
        symm
        refine Finset.sum_subset Finset.subset_union_left (fun u _ hu => ?_)
        have hmu : m u = 0 := by
          by_contra hn
          exact hu (hm hn)
        simp [hmu]
  let c (u : ℝ) : ℤ := (idx u : ℤ) - (D : ℤ) * (L / a u : ℕ) * (m u : ℤ)
  have hmod (u : ℝ) (hu : u ∈ T) : c u % (D : ℤ) = (idx u : ℤ) := by
    have hi : idx u < D := by
      rw [show idx u = (enumerate ⟨u, hu⟩).val by simp [idx, hu]]
      exact (enumerate ⟨u, hu⟩).isLt.trans (Nat.lt_succ_self _)
    have hi' : (idx u : ℤ) < (D : ℤ) := by exact_mod_cast hi
    rw [show c u = (idx u : ℤ) + (D : ℤ) * (-((L / a u : ℕ) : ℤ) * (m u : ℤ)) by
      dsimp [c]; ring]
    rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) hi']
  have hdistinct (u v : ℝ) (hu : u ∈ T) (hv : v ∈ T) (he : c u = c v) : u = v := by
    have hi : idx u = idx v := by
      have h := congrArg (fun k : ℤ => k % (D : ℤ)) he
      rw [hmod u hu, hmod v hv] at h
      exact_mod_cast h
    simp only [idx, dif_pos hu, dif_pos hv] at hi
    exact congrArg Subtype.val (enumerate.injective (Fin.ext hi))
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image T c hT
  let r (u : ℝ) : ℤ := c t - 1 - c u
  have hr (u : ℝ) (hu : u ∈ T.erase t) : 0 ≤ r u := by
    obtain ⟨hne, huT⟩ := Finset.mem_erase.mp hu
    have hle := hmax u huT
    have hne' : c u ≠ c t := fun he => hne (hdistinct u t huT ht he)
    dsimp [r]
    omega
  have hscaled : (K : ℝ) * y = ∑ u ∈ T, (a u : ℝ) * (c u : ℝ) * u := by
    calc
      _ = (K : ℝ) * x - (K : ℝ) * (∑ u ∈ T, (m u : ℝ) * u) := by
        rw [← hparts, mul_add, add_sub_cancel_right]
      _ = _ := by
        rw [hxK, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun u hu => ?_)
        simp only [c, Int.cast_sub, Int.cast_mul, Int.cast_natCast, K, Nat.cast_mul]
        rw [← hdiv u hu]
        ring
  have hshift : ∑ u ∈ T, (a u : ℝ) * (r u : ℝ) * u = -((K : ℝ) * y) := by
    calc
      _ = ((c t : ℝ) - 1) * (∑ u ∈ T, (a u : ℝ) * u) -
          ∑ u ∈ T, (a u : ℝ) * (c u : ℝ) * u := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        simp only [r, Int.cast_sub, Int.cast_one]
        ring
      _ = _ := by rw [hrel, ← hscaled, mul_zero, zero_sub]
  have hrearrange : (a t : ℝ) * t =
      (K : ℝ) * y + ∑ u ∈ T.erase t, (a u : ℝ) * (r u : ℝ) * u := by
    rw [← Finset.sum_erase_add T _ ht] at hshift
    have hrt : r t = -1 := by dsimp [r]; omega
    rw [hrt] at hshift
    push_cast at hshift
    linarith only [hshift]
  let M := AddSubmonoid.closure (S \ {t})
  have hy : y ∈ M := by
    apply sum_mem
    intro u hu
    obtain ⟨huFT, huT⟩ := Finset.mem_sdiff.mp hu
    have huF := (Finset.mem_union.mp huFT).resolve_right huT
    have hne : u ≠ t := fun he => huT (he.symm ▸ ht)
    exact real_multiple_mem (AddSubmonoid.subset_closure (s := S \ {t}) ⟨hFS huF, hne⟩) (m u)
  have hsummem : (∑ u ∈ T.erase t, (a u : ℝ) * (r u : ℝ) * u) ∈ M := by
    apply sum_mem
    intro u hu
    obtain ⟨hne, huT⟩ := Finset.mem_erase.mp hu
    have huM : u ∈ M := AddSubmonoid.subset_closure ⟨hTS huT, hne⟩
    have he : ((r u).toNat : ℝ) = (r u : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (hr u hu)
    rw [← he, mul_assoc]
    exact real_multiple_mem (real_multiple_mem huM (r u).toNat) (a u)
  have hmul : (a t : ℝ) * t ∈ M := by
    rw [hrearrange]
    exact add_mem (real_multiple_mem hy K) hsummem
  have hscale {z : ℝ} (hz : z ∈ AddSubmonoid.closure S) : (a t : ℝ) * z ∈ M := by
    induction hz using AddSubmonoid.closure_induction with
    | mem z hz =>
      by_cases he : z = t
      · simpa [he] using hmul
      · exact real_multiple_mem (AddSubmonoid.subset_closure (s := S \ {t}) ⟨hz, he⟩) (a t)
    | zero => rw [mul_zero]; exact zero_mem M
    | add z w _ _ hz hw =>
      rw [mul_add]
      exact add_mem hz hw
  have hdivmem : t / (a t : ℝ) ∈ AddSubmonoid.closure S := by
    rw [hS]
    exact AddSubmonoid.mem_top _
  have hat : (a t : ℝ) ≠ 0 := by exact_mod_cast (ha t ht).ne'
  have htM : t ∈ M := by
    simpa [mul_div_cancel₀, mul_comm, hat] using hscale hdivmem
  refine ⟨t, hTS ht, top_unique ?_⟩
  rw [← hS]
  apply AddSubmonoid.closure_le.mpr
  intro z hz
  by_cases he : z = t
  · simpa [he] using htM
  · exact AddSubmonoid.subset_closure ⟨hz, he⟩

theorem OMA.solution : type_of% @OMA.S_mo_430441.main := by
  rintro ⟨S, hS, minimal⟩
  have hle : AddSubsemigroup.closure S ≤ (AddSubmonoid.closure S).toAddSubsemigroup :=
    AddSubsemigroup.closure_le.mpr (fun _ hx => AddSubmonoid.subset_closure hx)
  rw [hS] at hle
  have hmonoid : AddSubmonoid.closure S = ⊤ :=
    top_unique (fun z hz => hle (AddSubsemigroup.mem_top z))
  obtain ⟨t, ht, hgen⟩ := redundant_generator hmonoid
  have hproper : S \ {t} ⊂ S := by
    refine (ssubset_iff_subset_ne).mpr ⟨Set.sdiff_subset, ?_⟩
    intro he
    have ht' : t ∈ S \ {t} := he.symm ▸ ht
    exact ht'.2 rfl
  exact minimal _ hproper (semigroup_generates_of_monoid hgen)
