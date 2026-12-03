import OMAStatements.S_mo_239285

open Set Filter Topology OMA.S_mo_239285

namespace OMA.MO239285

local instance : TopologicalSpace (Equiv.Perm ℕ) := permutationTopology

private def pairPreserving : Subgroup (Equiv.Perm ℕ) where
  carrier := {g | ∀ n, g n < 2 ↔ n < 2}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun hf hg n => (hf _).trans (hg n)
  inv_mem' := by
    intro g hg n
    have h := hg (g.symm n)
    rw [g.apply_symm_apply] at h
    exact h.symm

private theorem closed_pairPreserving : IsClosed (pairPreserving : Set (Equiv.Perm ℕ)) := by
  change IsClosed {g : Equiv.Perm ℕ | ∀ n, g n < 2 ↔ n < 2}
  rw [show {g : Equiv.Perm ℕ | ∀ n, g n < 2 ↔ n < 2} =
      ⋂ n : ℕ, (fun g : Equiv.Perm ℕ => g n) ⁻¹' {m : ℕ | m < 2 ↔ n < 2} by
        ext g
        simp]
  exact isClosed_iInter fun n => (isClosed_discrete _).preimage
    ((continuous_apply n).comp continuous_induced_dom)

private theorem swap_mem (a b : ℕ) (hab : a < 2 ↔ b < 2) :
    Equiv.swap a b ∈ pairPreserving := by
  intro n
  by_cases ha : n = a
  · simpa [ha] using hab.symm
  by_cases hb : n = b
  · simpa [hb] using hab
  rw [Equiv.swap_apply_of_ne_of_ne ha hb]

private def flip : pairPreserving :=
  ⟨Equiv.swap 0 1, swap_mem 0 1 (by decide)⟩

private theorem flip_ne_one : flip ≠ 1 := by
  intro h
  have h₀ := congrArg (fun g : pairPreserving => g.val 0) h
  simp [flip] at h₀

private theorem flip_commutes (g : pairPreserving) : flip * g = g * flip := by
  apply Subtype.ext
  ext n
  have hg := g.property n
  change g.val n < 2 ↔ n < 2 at hg
  change Equiv.swap 0 1 (g.val n) = g.val (Equiv.swap 0 1 n)
  by_cases hn : n < 2
  · have hgn := hg.mpr hn
    have hn' : n = 0 ∨ n = 1 := by omega
    have hg0 : g.val 0 < 2 := g.property 0 |>.mpr (by decide)
    have hg1 : g.val 1 < 2 := g.property 1 |>.mpr (by decide)
    have hne : g.val 0 ≠ g.val 1 := fun he => Nat.zero_ne_one (g.val.injective he)
    have hh : (g.val 0 = 0 ∧ g.val 1 = 1) ∨ (g.val 0 = 1 ∧ g.val 1 = 0) := by omega
    rcases hn' with rfl | rfl <;> rcases hh with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1]
  · have hgn : ¬ g.val n < 2 := fun ht => hn (hg.mp ht)
    rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

private theorem algebraic (X : Type*) [MulAction pairPreserving X]
    [FaithfulSMul pairPreserving X] : HasAlgebraicity pairPreserving X := by
  classical
  have h : ∃ x : X, flip • x ≠ x := by
    by_contra! h
    apply flip_ne_one
    apply FaithfulSMul.eq_of_smul_eq_smul (α := X)
    intro x
    rw [one_smul, h x]
  obtain ⟨x, hx⟩ := h
  refine ⟨x, flip • x, Ne.symm hx, ?_⟩
  apply (Set.finite_singleton (flip • x)).subset
  rintro _ ⟨⟨g, hg⟩, rfl⟩
  change g • (flip • x) ∈ {flip • x}
  rw [Set.mem_singleton_iff, ← mul_smul, ← flip_commutes, mul_smul, hg]

private theorem not_locally_compact : ¬ LocallyCompactSpace pairPreserving := by
  classical
  intro h
  let := h
  obtain ⟨K, hKc, hK⟩ := exists_compact_mem_nhds (1 : pairPreserving)
  have heval (n : ℕ) : Continuous (fun g : pairPreserving => g.val n) :=
    (continuous_apply n).comp (continuous_induced_dom.comp continuous_subtype_val)
  have hK' : K ∈ Filter.comap (fun g : pairPreserving => (g.val : ℕ → ℕ))
      (𝓝 (fun n : ℕ => n)) := by
    have h₀ : K ∈ Filter.comap (Subtype.val : pairPreserving → Equiv.Perm ℕ)
        (𝓝 (1 : Equiv.Perm ℕ)) := by
      rwa [nhds_subtype] at hK
    change K ∈ Filter.comap (Subtype.val : pairPreserving → Equiv.Perm ℕ)
      (@nhds _ permutationTopology (1 : Equiv.Perm ℕ)) at h₀
    unfold permutationTopology at h₀
    rw [nhds_induced, Filter.comap_comap] at h₀
    exact h₀
  obtain ⟨U, hU, hUK⟩ := Filter.mem_comap.mp hK'
  rw [nhds_pi] at hU
  obtain ⟨F, V, hV, hVU⟩ := Filter.mem_pi'.mp hU
  let S := F ∪ {0, 1}
  obtain ⟨a, -, ha⟩ := Set.infinite_univ.exists_notMem_finset S
  have haF : a ∉ F := fun haF => ha (Finset.mem_union_left _ haF)
  have ha2 : ¬ a < 2 := by
    intro hn
    have : a = 0 ∨ a = 1 := by omega
    exact ha (Finset.mem_union_right _ (by simpa using this))
  have hfin : ((fun g : pairPreserving => g.val a) '' K).Finite :=
    isCompact_iff_finite.mp (hKc.image (heval a))
  obtain ⟨b, -, hb⟩ := Set.infinite_univ.exists_notMem_finset
    (S ∪ hfin.toFinset)
  have hbF : b ∉ F := fun hbF => hb (Finset.mem_union_left _ (Finset.mem_union_left _ hbF))
  have hb2 : ¬ b < 2 := by
    intro hn
    have : b = 0 ∨ b = 1 := by omega
    exact hb (Finset.mem_union_left _ (Finset.mem_union_right _ (by simpa using this)))
  let t : pairPreserving := ⟨Equiv.swap a b, swap_mem a b (iff_of_false ha2 hb2)⟩
  have htU : (t.val : ℕ → ℕ) ∈ U := by
    apply hVU
    intro n hn
    change t.val n ∈ V n
    have hvn := mem_of_mem_nhds (hV n)
    change n ∈ V n at hvn
    rw [show t.val n = n from Equiv.swap_apply_of_ne_of_ne
      (by rintro rfl; exact haF hn) (by rintro rfl; exact hbF hn)]
    exact hvn
  have htK : t ∈ K := hUK htU
  exact hb (Finset.mem_union_right _ (hfin.mem_toFinset.mpr
    ⟨t, htK, Equiv.swap_apply_left a b⟩))

end OMA.MO239285

open OMA.MO239285 in
theorem OMA.solution : type_of% @OMA.S_mo_239285.main :=
  ⟨pairPreserving, closed_pairPreserving, not_locally_compact, algebraic⟩
