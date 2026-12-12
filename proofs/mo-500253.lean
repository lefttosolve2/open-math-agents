import OMAStatements.S_mo_500253

open Set Cardinal Order
open OMA.S_mo_500253

namespace OMA.P_mo_500253

universe u

lemma exists_isLeast_of_nonempty {α : Type u} [LinearOrder α] [WellFoundedLT α]
    {s : Set α} (hs : s.Nonempty) : ∃ m, IsLeast s m := by
  refine ⟨wellFounded_lt.min s hs, wellFounded_lt.min_mem s hs, fun b hb => ?_⟩
  exact not_lt.mp (wellFounded_lt.not_lt_min s hb)

lemma cof_idx_succ {L : Cardinal.{u}} (hL : ℵ₀ ≤ L) :
    Order.cof (Idx (succ L)) = succ L := by
  rw [Ordinal.cof_toType]
  exact (Cardinal.isRegular_succ hL).cof_ord

lemma cof_idx_succ_ne_aleph0 {L : Cardinal.{u}} (hL : ℵ₀ ≤ L) :
    Order.cof (Idx (succ L)) ≠ ℵ₀ := by
  rw [cof_idx_succ hL]
  exact (hL.trans_lt (Order.lt_succ L)).ne'

lemma isStationary_omegaPoints_Ioi {L : Cardinal.{u}} (hL : ℵ₀ ≤ L) (a : Idx (succ L)) :
    IsStationary {x : Idx (succ L) | x ∈ omegaPoints L ∧ a < x} := by
  intro C hC
  haveI : NoMaxOrder (Idx (succ L)) := Cardinal.noMaxOrder (hL.trans (Order.le_succ L))
  have hnext : ∀ y : Idx (succ L), ∃ z ∈ C, y < z := fun y => by
    obtain ⟨w, hwy⟩ := exists_gt y
    obtain ⟨z, hzC, hwz⟩ := hC.isCofinal w
    exact ⟨z, hzC, hwy.trans_le hwz⟩
  choose f hfC hflt using hnext
  let g : ℕ → Idx (succ L) := Nat.rec (f a) (fun _ ih => f ih)
  have hgC : ∀ n, g n ∈ C := by
    intro n
    cases n with
    | zero => exact hfC a
    | succ n => exact hfC (g n)
  have hg_lt : ∀ n, g n < g (n + 1) := fun n => hflt (g n)
  have hg_strict : StrictMono g := strictMono_nat_of_lt_succ hg_lt
  have hg_bdd : BddAbove (range g) := by
    refine BddAbove.of_not_isCofinal fun hco => ?_
    have h1 : Order.cof (Idx (succ L)) ≤ #(range g) := Order.cof_le hco
    have h2 : #(range g) ≤ ℵ₀ := by
      have hle := Cardinal.mk_range_le_lift (f := g)
      simpa using hle
    have h3 : succ L ≤ ℵ₀ := by
      rw [← cof_idx_succ hL]
      exact h1.trans h2
    exact (hL.trans_lt (Order.lt_succ L)).not_ge h3
  obtain ⟨x, hx_lub⟩ := exists_isLeast_of_nonempty hg_bdd
  have hxC : x ∈ C := by
    refine hC.isLUB_mem ?_ (range_nonempty g) hx_lub
    rintro _ ⟨n, rfl⟩
    exact hgC n
  have hax : a < x := (hflt a).trans_le (hx_lub.1 ⟨0, rfl⟩)
  have hgx : ∀ n, g n < x := fun n =>
    (hg_lt n).trans_le (hx_lub.1 ⟨n + 1, rfl⟩)
  have hx_cof : Order.cof (Iio x) = ℵ₀ := by
    let g' : ℕ → Iio x := fun n => ⟨g n, hgx n⟩
    have hg'_strict : StrictMono g' := fun m n hmn => hg_strict hmn
    have hg'_cof : IsCofinal (range g') := by
      rintro ⟨y, hy⟩
      have hex : ∃ n, y < g n := by
        by_contra! hle
        have hub : y ∈ upperBounds (range g) := by
          rintro _ ⟨n, rfl⟩
          exact hle n
        exact (hx_lub.2 hub).not_gt hy
      obtain ⟨n, hyn⟩ := hex
      exact ⟨g' n, ⟨n, rfl⟩, hyn.le⟩
    have h1 : Order.cof (range g') = Order.cof (Iio x) := Order.cof_eq_of_isCofinal hg'_cof
    have h2 : Cardinal.lift.{u, 0} (Order.cof ℕ) = Cardinal.lift.{0, u} (Order.cof (range g')) :=
      (hg'_strict.orderIso g').lift_cof_congr
    have hnat : Order.cof ℕ = ℵ₀ := Order.cof_nat
    rw [hnat, Cardinal.lift_aleph0, Cardinal.lift_uzero, h1] at h2
    exact h2.symm
  exact ⟨x, ⟨hx_cof, hax⟩, hxC⟩

lemma nonempty_matrix {L : Cardinal.{u}} : Nonempty (Matrix L) := by
  have h : ∀ x : Idx (succ L), Nonempty (Iio x ↪ Idx L) := fun x => by
    have hlt : #(Iio x) < succ L := by
      simpa using Cardinal.mk_Iio_lt x
    have hle : #(Iio x) ≤ L := Order.le_of_lt_succ hlt
    exact (Cardinal.le_def _ _).mp (hle.trans_eq (Cardinal.mk_ord_toType L).symm)
  exact ⟨fun x => Classical.choice (h x)⟩

lemma exists_cofinal_good {L : Cardinal.{u}} (hL : ℵ₀ ≤ L) (e : Matrix L) :
    ∃ r : Idx L, IsCofinal (good e r) := by
  have hcov : (⋃ r : Idx L, good e r) = Set.univ := by
    ext a
    simp only [mem_iUnion, mem_univ, iff_true]
    have hstat : IsStationary (⋃ r : Idx L, cell e r a) := by
      have heq : (⋃ r : Idx L, cell e r a) = {x | x ∈ omegaPoints L ∧ a < x} := by
        ext x
        simp only [mem_iUnion, cell, mem_setOf_eq]
        constructor
        · rintro ⟨r, hx, hax, _⟩
          exact ⟨hx, hax⟩
        · rintro ⟨hx, hax⟩
          exact ⟨e x ⟨a, hax⟩, hx, hax, rfl⟩
      rw [heq]
      exact isStationary_omegaPoints_Ioi hL a
    have hlt : Cardinal.lift.{u} #(Idx L) < Cardinal.lift.{u} (Order.cof (Idx (succ L))) := by
      simp only [Cardinal.lift_id, Cardinal.mk_ord_toType, cof_idx_succ hL]
      exact Order.lt_succ L
    exact (isStationary_iUnion_iff (cof_idx_succ_ne_aleph0 hL) hlt).mp hstat
  have hlt : #(Idx L) < Order.cof (Idx (succ L)) := by
    rw [Cardinal.mk_ord_toType, cof_idx_succ hL]
    exact Order.lt_succ L
  apply isCofinal_of_isCofinal_iUnion _ hlt
  rw [hcov]
  exact IsCofinal.univ

lemma exists_next_good {K L : Cardinal.{u}} (hL : ℵ₀ ≤ L) (hKL : K ≤ L)
    {e : Matrix L} {r : Idx L} (hr : IsCofinal (good e r))
    (i : Idx K) (prev : ∀ j < i, Idx (succ L)) :
    ∃ b, b ∈ good e r ∧ ∀ j (hji : j < i), prev j hji < b := by
  let S : Set (Idx (succ L)) := range (fun j : Iio i => prev j.1 j.2)
  have hS_not_cof : ¬ IsCofinal S := fun hco => by
    have h1 : Order.cof (Idx (succ L)) ≤ #S := Order.cof_le hco
    have h2 : #S ≤ #(Iio i) := Cardinal.mk_range_le
    have h3 : #(Iio i) < K := by
      simpa using Cardinal.mk_Iio_lt i
    have h4 : Order.cof (Idx (succ L)) < succ L :=
      (h1.trans h2).trans_lt (h3.trans_le (hKL.trans (Order.le_succ L)))
    rw [cof_idx_succ hL] at h4
    exact lt_irrefl _ h4
  obtain ⟨u, hu⟩ := not_isCofinal_iff.mp hS_not_cof
  obtain ⟨b, hb_good, hub⟩ := hr u
  refine ⟨b, hb_good, fun j hji => ?_⟩
  exact (hu (prev j hji) ⟨⟨j, hji⟩, rfl⟩).trans_le hub

end OMA.P_mo_500253

theorem OMA.solution : type_of% @OMA.S_mo_500253.main := by
  intro K L hK hKL
  have hL : ℵ₀ ≤ L := hK.trans hKL
  refine ⟨OMA.P_mo_500253.nonempty_matrix, fun e => ?_⟩
  obtain ⟨r, hr_least⟩ :=
    OMA.P_mo_500253.exists_isLeast_of_nonempty (OMA.P_mo_500253.exists_cofinal_good hL e)
  have hr_cof : IsCofinal (good e r) := hr_least.1
  let cand : ∀ i : Idx K, (∀ j < i, Idx (succ L)) → Set (Idx (succ L)) := fun i prev =>
    {b | b ∈ good e r ∧ ∀ j (hji : j < i), prev j hji < b}
  let step : ∀ i : Idx K, (∀ j < i, Idx (succ L)) → Idx (succ L) := fun i prev =>
    wellFounded_lt.min (cand i prev) (OMA.P_mo_500253.exists_next_good hL hKL hr_cof i prev)
  let a : Idx K → Idx (succ L) := wellFounded_lt.fix step
  have ha_least : ∀ i, IsLeast {b | b ∈ good e r ∧ ∀ j < i, a j < b} (a i) := by
    intro i
    have hdef : a i = step i (fun j _ => a j) := wellFounded_lt.fix_eq step i
    have hne : (cand i (fun j _ => a j)).Nonempty :=
      OMA.P_mo_500253.exists_next_good hL hKL hr_cof i (fun j _ => a j)
    refine ⟨?_, fun b hb => ?_⟩
    · rw [hdef]
      exact wellFounded_lt.min_mem (cand i (fun j _ => a j)) hne
    · rw [hdef]
      exact not_lt.mp (wellFounded_lt.not_lt_min (cand i (fun j _ => a j)) hb)
  have ha_strict : StrictMono a := fun i j hij => (ha_least j).1.2 i hij
  have hK_ne : Nonempty (Idx K) := by
    rw [← Cardinal.mk_ne_zero_iff, Cardinal.mk_ord_toType]
    exact (Cardinal.aleph0_pos.trans_le hK).ne'
  obtain ⟨z, hz_least⟩ := OMA.P_mo_500253.exists_isLeast_of_nonempty (s := (Set.univ : Set (Idx K)))
    (Set.univ_nonempty)
  refine ⟨r, a, z, hr_least, ha_least, hz_least, ?_, ?_, ?_⟩
  · intro i
    exact (ha_least i).1.1.mono Set.subset_union_left
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases hxi with hxi | ⟨rfl, _, hno⟩
    · rcases hxj with hxj | ⟨_, _, hno⟩
      · rcases hxi with ⟨_, hai, hei⟩
        rcases hxj with ⟨_, haj, hej⟩
        have hsub : (⟨a i, hai⟩ : Iio x) = ⟨a j, haj⟩ := (e x).injective (hei.trans hej.symm)
        have haeq : a i = a j := congrArg Subtype.val hsub
        exact hij (ha_strict.injective haeq)
      · exact hno i hxi
    · rcases hxj with hxj | ⟨rfl, _, _⟩
      · exact hno j hxj
      · exact hij rfl
  · ext x
    simp only [mem_iUnion, part, mem_union, mem_setOf_eq]
    constructor
    · rintro ⟨i, ⟨hx, _⟩ | ⟨_, hx, _⟩⟩ <;> exact hx
    · intro hx
      by_cases h : ∃ j, x ∈ cell e r (a j)
      · obtain ⟨j, hj⟩ := h
        exact ⟨j, Or.inl hj⟩
      · push_neg at h
        exact ⟨z, Or.inr ⟨rfl, hx, h⟩⟩
