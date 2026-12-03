import OMAStatements.S_mo_515072

namespace OMA.P_mo_515072

open Filter Set OMA.S_mo_515072

private theorem principal_zero {U : Ultrafilter ℕ} (h : ({0} : Set ℕ) ∈ U) :
    U = pure 0 := by
  obtain ⟨x, hx, he⟩ := U.eq_pure_of_finite_mem (Set.finite_singleton 0) h
  simpa only [Set.mem_singleton_iff.mp hx] using he

private theorem principal_add (k : ℕ) (U : Ultrafilter ℕ) :
    usum (pure k) U = U.map (fun n => k + n) := by
  apply Ultrafilter.coe_injective
  apply Filter.ext
  intro s
  change (∀ᶠ n in (usum (pure k) U : Filter ℕ), n ∈ s) ↔
    ∀ᶠ n in U, k + n ∈ s
  refine (Ultrafilter.eventually_add (pure k) U (fun n => n ∈ s)).trans ?_
  rw [Ultrafilter.coe_pure, Filter.eventually_pure]

private theorem principal_zero_add (U : Ultrafilter ℕ) : usum (pure 0) U = U := by
  rw [principal_add]
  simp

private theorem add_one_ne_zero (U : Ultrafilter ℕ) : usum (pure 1) U ≠ pure 0 := by
  intro he
  have hm : ({0} : Set ℕ) ∈ usum (pure 1) U := by rw [he]; simp
  rw [principal_add, Ultrafilter.mem_map] at hm
  have hempty : (fun n : ℕ => 1 + n) ⁻¹' ({0} : Set ℕ) = ∅ := by
    ext n
    simp [Nat.add_eq_zero_iff]
  exact U.empty_notMem (hempty ▸ hm)

private theorem usum_eq_principal_one {U V : Ultrafilter ℕ} (h : usum U V = pure 1) :
    U = pure 0 ∨ V = pure 0 := by
  by_cases hv : V = pure 0
  · exact Or.inr hv
  left
  apply principal_zero
  have ht : ∀ᶠ n in (usum U V : Filter ℕ), n = 1 := by
    rw [h, Ultrafilter.coe_pure, Filter.eventually_pure]
  have hsum : ∀ᶠ n in U, ∀ᶠ m in V, n + m = 1 :=
    (Ultrafilter.eventually_add U V (fun n => n = 1)).mp ht
  change ∀ᶠ n in U, n = 0
  filter_upwards [hsum] with n hn
  by_contra hn0
  apply hv
  apply principal_zero
  change ∀ᶠ m in V, m = 0
  filter_upwards [hn] with m hm
  omega

private theorem exists_shift {U : Ultrafilter ℕ} (h : U ≠ pure 0) :
    ∃ V, usum (pure 1) V = U := by
  let f : ℕ → ℕ := fun n => 1 + n
  have hr : Set.range f = ({0} : Set ℕ)ᶜ := by
    ext n
    simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
    change (∃ k : ℕ, 1 + k = n) ↔ n ≠ 0
    constructor
    · rintro ⟨k, hk⟩
      omega
    · intro hn
      exact ⟨n - 1, by omega⟩
  have hlarge : Set.range f ∈ U := by
    rw [hr]
    exact Ultrafilter.compl_mem_iff_notMem.mpr (fun hm => h (principal_zero hm))
  have hinj : Function.Injective f := by
    intro a b hab
    exact Nat.add_left_cancel hab
  refine ⟨U.comap hinj hlarge, ?_⟩
  rw [principal_add]
  apply Ultrafilter.coe_injective
  change Filter.map f (Filter.comap f (U : Filter ℕ)) = (U : Filter ℕ)
  exact Filter.map_comap_of_mem hlarge

end OMA.P_mo_515072

open OMA.P_mo_515072 OMA.S_mo_515072 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_515072.main) := by
  rintro ⟨M, N, _, _, e, hM, hN, hm⟩
  have he : e (pure 0) = 1 := by
    obtain ⟨U, hU⟩ := e.surjective 1
    have hh := hm (pure 0) U
    simpa only [principal_zero_add, hU, mul_one] using hh.symm
  let a := e (pure 1)
  have hu : usum (e.symm (a.1, 1)) (e.symm (1, a.2)) = pure 1 := by
    apply e.injective
    simp only [hm, Equiv.apply_symm_apply]
    change (a.1 * 1, 1 * a.2) = a
    simp
  rcases usum_eq_principal_one hu with h | h
  · have ha : a.1 = 1 := by
      have hh := congrArg e h
      rw [Equiv.apply_symm_apply, he] at hh
      exact congrArg Prod.fst hh
    obtain ⟨b, hb⟩ := (nontrivial_iff_exists_ne (1 : M)).mp hM
    have hne : e.symm (b, 1) ≠ pure 0 := by
      intro hh
      have ht := congrArg e hh
      rw [Equiv.apply_symm_apply, he] at ht
      exact hb (congrArg Prod.fst ht)
    obtain ⟨V, hV⟩ := exists_shift hne
    have hmV := hm (pure 1) V
    rw [hV, Equiv.apply_symm_apply] at hmV
    have ht : a.2 * (e V).2 = 1 := (congrArg Prod.snd hmV).symm
    apply add_one_ne_zero (e.symm (1, (e V).2))
    apply e.injective
    rw [hm, Equiv.apply_symm_apply, he]
    change (a.1 * 1, a.2 * (e V).2) = (1, 1)
    simp [ha, ht]
  · have ha : a.2 = 1 := by
      have hh := congrArg e h
      rw [Equiv.apply_symm_apply, he] at hh
      exact congrArg Prod.snd hh
    obtain ⟨b, hb⟩ := (nontrivial_iff_exists_ne (1 : N)).mp hN
    have hne : e.symm (1, b) ≠ pure 0 := by
      intro hh
      have ht := congrArg e hh
      rw [Equiv.apply_symm_apply, he] at ht
      exact hb (congrArg Prod.snd ht)
    obtain ⟨V, hV⟩ := exists_shift hne
    have hmV := hm (pure 1) V
    rw [hV, Equiv.apply_symm_apply] at hmV
    have ht : a.1 * (e V).1 = 1 := (congrArg Prod.fst hmV).symm
    apply add_one_ne_zero (e.symm ((e V).1, 1))
    apply e.injective
    rw [hm, Equiv.apply_symm_apply, he]
    change (a.1 * (e V).1, a.2 * 1) = (1, 1)
    simp [ha, ht]
