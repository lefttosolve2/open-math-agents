import OMAStatements.S_mo_132743

open OMA.S_mo_132743

private theorem card_samples (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (N m : ℕ) : (samples K N m).card = N.choose m * (Fintype.card K - 1)^m := by
  classical
  let F := (Finset.univ : Finset (Fin N)).powersetCard m
  let value (S : F) (u : S.1 → Kˣ) (j : Fin N) : K :=
    if h : j ∈ S.1 then (u ⟨j, h⟩ : K) else 0
  have support_value (S : F) (u : S.1 → Kˣ) :
      Finset.univ.filter (fun j => value S u j ≠ 0) = S.1 := by
    ext j
    by_cases hj : j ∈ S.1 <;> simp [value, hj]
  let encode (a : Σ S : F, S.1 → Kˣ) : samples K N m :=
    ⟨value a.1 a.2, by
      simpa [samples, weight, support_value] using
        (Finset.mem_powersetCard.mp a.1.property).2⟩
  let e : (Σ S : F, S.1 → Kˣ) ≃ samples K N m := Equiv.ofBijective encode ⟨by
    rintro ⟨S, u⟩ ⟨T, w⟩ he
    have h : value S u = value T w := congrArg Subtype.val he
    have hST : S = T := Subtype.ext <| by rw [← support_value S u, ← support_value T w, h]
    subst T
    have hu : u = w := by
      funext j
      apply Units.ext
      simpa [value, j.property] using congrFun h j
    subst w
    rfl, by
    intro x
    let S : F := ⟨Finset.univ.filter (fun j => x.1 j ≠ 0),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp x.property).2⟩⟩
    let u (j : S.1) : Kˣ := Units.mk0 (x.1 j) (Finset.mem_filter.mp j.property).2
    refine ⟨⟨S, u⟩, ?_⟩
    apply Subtype.ext
    funext j
    change value S u j = x.1 j
    by_cases hj : x.1 j = 0 <;> simp [value, S, u, hj]⟩
  rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_sigma]
  have hS (S : F) : Fintype.card (S.1 → Kˣ) = (Fintype.card K - 1)^m := by
    rw [Fintype.card_fun, Fintype.card_units, Fintype.card_coe,
      (Finset.mem_powersetCard.mp S.property).2]
  simp [hS, F, Finset.card_powersetCard]

theorem OMA.solution : type_of% @OMA.S_mo_132743.main := by
  classical
  intro K _ _ _ N i m _ hm v hv _
  dsimp
  let A := samples K N m
  let C := Submodule.span K (Set.range v)
  let L := Fintype.linearCombination K v
  have hLapp (c : Fin i → K) : L c = fun j => ∑ k, c k * v k j := by
    funext j
    simp [L, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply]
  have hL : Function.Injective L :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp hv
  have hC (x : Fin N → K) : x ∈ C ↔ ∃ c, L c = x :=
    Submodule.mem_span_range_iff_exists_fun K
  let B := A.filter fun x => x ∈ C
  let T := Finset.univ.filter fun c => weight (L c) = m
  have hcard : T.card = B.card := by
    apply Finset.card_nbij L
    · intro c hc
      have hw := (Finset.mem_filter.mp hc).2
      refine Finset.mem_filter.mpr ⟨?_, (hC (L c)).mpr ⟨c, rfl⟩⟩
      simp [A, samples, hw]
    · exact hL.injOn
    · intro x hx
      have hxA := (Finset.mem_filter.mp hx).1
      have hxC := (Finset.mem_filter.mp hx).2
      obtain ⟨c, rfl⟩ := (hC x).mp hxC
      exact ⟨c, by simpa [T, A, samples] using hxA, rfl⟩
  have hpartition : (A.filter fun x => x ∉ C).card + B.card = A.card := by
    simpa [B, add_comm] using Finset.card_filter_add_card_filter_not (s := A) (p := fun x => x ∈ C)
  have hA : A.card = N.choose m * (Fintype.card K - 1)^m := card_samples K N m
  have hpos : 0 < A.card := by
    rw [hA]
    have hk : 0 < Fintype.card K - 1 := by
      rw [← Fintype.card_units]
      exact Fintype.card_pos
    exact Nat.mul_pos (Nat.choose_pos hm) (pow_pos hk _)
  simp only [← hLapp]
  change ((A.filter fun x => x ∉ C).card : ℚ) / A.card =
    1 - (T.card : ℚ) / ((N.choose m) * (Fintype.card K - 1)^m : ℕ)
  rw [← hA, hcard, eq_sub_iff_add_eq, ← add_div, ← Nat.cast_add, hpartition]
  exact div_self (by exact_mod_cast hpos.ne')
