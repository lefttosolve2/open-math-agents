import OMAStatements.S_mo_320472
import Mathlib

/-- In the cofinite topology on Cantor space every Borel set is countable or cocountable. -/
theorem OMA.mo320472_borel (s : Set (ℕ → Bool))
    (hs : @MeasurableSet (ℕ → Bool) (@borel (ℕ → Bool) TopologicalSpace.cofinite) s) :
    s.Countable ∨ sᶜ.Countable := by
  let M : MeasurableSpace (ℕ → Bool) :=
    { MeasurableSet' := fun s => s.Countable ∨ sᶜ.Countable
      measurableSet_empty := Or.inl Set.countable_empty
      measurableSet_compl := fun s h => by
        rcases h with h | h
        · right; rw [compl_compl]; exact h
        · left; exact h
      measurableSet_iUnion := fun f hf => by
        by_cases h : ∀ i, (f i).Countable
        · left; exact Set.countable_iUnion h
        · right
          push Not at h
          obtain ⟨i, hi⟩ := h
          have hc := (hf i).resolve_left hi
          refine hc.mono ?_
          exact Set.compl_subset_compl.2 (Set.subset_iUnion f i) }
  have hle : @borel (ℕ → Bool) TopologicalSpace.cofinite ≤ M := by
    apply MeasurableSpace.generateFrom_le
    intro t ht
    show t.Countable ∨ tᶜ.Countable
    by_cases hne : t.Nonempty
    · right; exact (ht hne).countable
    · left; rw [Set.not_nonempty_iff_eq_empty] at hne; rw [hne]; exact Set.countable_empty
  exact hle s hs

theorem OMA.mo320472_uncountable : ¬ (Set.univ : Set (ℕ → Bool)).Countable := by
  intro h
  have : Countable (ℕ → Bool) := Set.countable_univ_iff.mp h
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hf (fun k => !(f k k))
  have h2 := congrFun hn n
  cases hfn : f n n <;> simp [hfn] at h2

theorem OMA.solution : type_of% @OMA.S_mo_320472.main := by
  refine ⟨ℕ → Bool, TopologicalSpace.cofinite, ?_, ?_⟩
  · -- the cylinder sets form a countable network
    refine ⟨Set.range (fun p : (Σ n : ℕ, Fin n → Bool) => {z : ℕ → Bool | ∀ i : Fin p.1, z i = p.2 i}),
      Set.countable_range _, ?_⟩
    intro U hU x hxU
    have hfin : Uᶜ.Finite := hU ⟨x, hxU⟩
    have hi : ∀ y ∈ Uᶜ, ∃ i, y i ≠ x i := by
      intro y hy
      have hyx : y ≠ x := fun e => hy (e ▸ hxU)
      exact Function.ne_iff.mp hyx
    choose! g hg using hi
    set n := hfin.toFinset.sup g + 1 with hn
    have hlt : ∀ y ∈ Uᶜ, g y < n := fun y hy =>
      Nat.lt_succ_of_le (Finset.le_sup (f := g) (hfin.mem_toFinset.2 hy))
    refine ⟨{z : ℕ → Bool | ∀ i : Fin n, z i = x i}, ⟨⟨n, fun i => x i⟩, rfl⟩, fun i => rfl, ?_⟩
    intro z hz
    by_contra hzU
    exact hg z hzU (hz ⟨g z, hlt z hzU⟩)
  · rintro ⟨𝒩, hc, hnet, hbor⟩
    set A : Set (ℕ → Bool) := ⋃₀ {N | N ∈ 𝒩 ∧ N.Countable} with hA
    set E : Set (ℕ → Bool) := ⋃ N ∈ {N | N ∈ 𝒩 ∧ Nᶜ.Countable}, Nᶜ with hE
    have hAc : A.Countable :=
      Set.Countable.sUnion (hc.mono (fun N hN => hN.1)) (fun N hN => hN.2)
    have hEc : E.Countable :=
      Set.Countable.biUnion (hc.mono (fun N hN => hN.1)) (fun N hN => hN.2)
    obtain ⟨x, hxA⟩ : ∃ x, x ∉ A := by
      by_contra h
      push Not at h
      exact OMA.mo320472_uncountable (hAc.mono (fun z _ => h z))
    obtain ⟨y, hyE⟩ : ∃ y, y ∉ E ∪ {x} := by
      by_contra h
      push Not at h
      exact OMA.mo320472_uncountable ((hEc.union (Set.countable_singleton x)).mono (fun z _ => h z))
    have hyx : y ≠ x := fun e => hyE (Or.inr e)
    have hyE' : y ∉ E := fun h => hyE (Or.inl h)
    have hUopen : @IsOpen (ℕ → Bool) TopologicalSpace.cofinite ({y}ᶜ : Set (ℕ → Bool)) := by
      intro _
      rw [compl_compl]
      exact Set.finite_singleton y
    obtain ⟨N, hN, hxN, hNU⟩ := hnet {y}ᶜ hUopen x (fun h => hyx h.symm)
    rcases OMA.mo320472_borel N (hbor N hN) with h | h
    · exact hxA (Set.mem_sUnion.2 ⟨N, ⟨hN, h⟩, hxN⟩)
    · apply hyE'
      refine Set.mem_biUnion (x := N) ⟨hN, h⟩ ?_
      intro hyN
      exact hNU hyN rfl
