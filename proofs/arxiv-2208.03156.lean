import OMAStatements.S_arxiv_2208_03156
namespace OMA.X_arxiv_2208_03156
open FirstOrder FirstOrder.Language OMA.S_arxiv_2208_03156 Filter

noncomputable abbrev U : Ultrafilter ℕ := hyperfilter ℕ
abbrev N : Type := (U : Filter ℕ).Product (fun _ : ℕ => ℕ)

noncomputable def emb : ℕ ↪ₑ[arithmetic] N where
  toFun n := ((fun _ : ℕ => n : ℕ → ℕ) : N)
  map_formula' := by
    intro k φ x
    have := Ultraproduct.realize_formula_cast (u := U) (M := fun _ : ℕ => ℕ) φ
      (fun i => fun _ : ℕ => x i)
    refine this.trans ?_
    exact Filter.eventually_const

theorem emb_apply (n : ℕ) : emb n = ((fun _ : ℕ => n : ℕ → ℕ) : N) := rfl

theorem mk_eq_iff (f g : ℕ → ℕ) : ((f : ℕ → ℕ) : N) = ((g : ℕ → ℕ) : N) ↔ ∀ᶠ a in (U : Filter ℕ), f a = g a :=
  Quotient.eq''

theorem relMap_lt (f g : ℕ → ℕ) :
    Structure.RelMap (L := arithmetic) ArithmeticRelation.lt ![((f : ℕ → ℕ) : N), ((g : ℕ → ℕ) : N)] ↔
      ∀ᶠ a in (U : Filter ℕ), f a < g a := by
  have h : ![((f : ℕ → ℕ) : N), ((g : ℕ → ℕ) : N)] =
      fun i => (⟦(![f, g] : Fin 2 → ℕ → ℕ) i⟧ : Quotient ((U : Filter ℕ).productSetoid (fun _ : ℕ => ℕ))) := by
    funext i; fin_cases i <;> rfl
  rw [h]
  exact relMap_quotient_mk' (L := arithmetic) (s := (U : Filter ℕ).productSetoid (fun _ : ℕ => ℕ))
    ArithmeticRelation.lt (![f, g] : Fin 2 → ℕ → ℕ)

end OMA.X_arxiv_2208_03156

open FirstOrder FirstOrder.Language OMA.S_arxiv_2208_03156 OMA.X_arxiv_2208_03156 Filter in
theorem OMA.solution : type_of% @OMA.S_arxiv_2208_03156.main := by
  refine ⟨N, inferInstance, emb, ?_, ?_⟩
  · intro hs
    obtain ⟨n, hn⟩ := hs ((id : ℕ → ℕ) : N)
    rw [emb_apply] at hn
    replace hn := (mk_eq_iff _ _).mp hn
    have hfin : ({n} : Set ℕ)ᶜ ∈ (U : Filter ℕ) :=
      Filter.compl_mem_hyperfilter_of_finite (Set.finite_singleton n)
    have := Filter.Eventually.and hn hfin
    obtain ⟨a, ha1, ha2⟩ := this.exists
    exact ha2 (by simp [ha1])
  · intro z hz n
    induction z using Quotient.inductionOn with
    | h f =>
    have hne : ∀ k : ℕ, ∀ᶠ a in (U : Filter ℕ), f a ≠ k := by
      intro k
      refine Ultrafilter.eventually_not.mpr ?_
      intro hk
      apply hz
      refine ⟨k, ?_⟩
      rw [emb_apply]
      exact (mk_eq_iff _ _).mpr (hk.mono fun a ha => ha.symm)
    have hgt : ∀ m : ℕ, ∀ᶠ a in (U : Filter ℕ), m < f a := by
      intro m
      induction m with
      | zero => exact (hne 0).mono fun a ha => Nat.pos_of_ne_zero ha
      | succ m ih =>
        exact (ih.and (hne (m + 1))).mono fun a ha => lt_of_le_of_ne ha.1 (Ne.symm ha.2)
    rw [emb_apply]
    exact (relMap_lt _ f).mpr (hgt n)
