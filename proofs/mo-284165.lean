import OMAStatements.S_mo_284165
open OMA.S_mo_284165

abbrev mo284165Action : MulAction (Multiplicative (ℤ × ℤ)) (ℤ ×ₗ ℤ) where
  smul g t := toLex (g.toAdd + ofLex t)
  one_smul t := by
    change toLex (0 + ofLex t) = t
    simp
  mul_smul g h t := by
    change toLex ((g.toAdd + h.toAdd) + ofLex t) =
      toLex (g.toAdd + (h.toAdd + ofLex t))
    rw [add_assoc]

lemma mo284165Swap :
    Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠
      Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 := by
  decide

lemma mo284165Generators {ι : Type}
    (e : Multiplicative (ℤ × ℤ) ≃* FreeGroup ι) (i j : ι) : i = j := by
  classical
  by_contra hij
  let f : ι → Equiv.Perm (Fin 3) := fun k =>
    if k = i then Equiv.swap 0 1 else Equiv.swap 1 2
  have hc : FreeGroup.of i * FreeGroup.of j = FreeGroup.of j * FreeGroup.of i := by
    apply e.symm.injective
    simp only [map_mul]
    exact mul_comm _ _
  apply mo284165Swap
  simpa [f, Ne.symm hij] using congrArg (FreeGroup.lift f) hc

lemma mo284165Powers {ι : Type} (h : ∀ i j : ι, i = j) :
    ∃ a : FreeGroup ι, ∀ w : FreeGroup ι, ∃ n : ℤ, a ^ n = w := by
  classical
  obtain ⟨a, ha⟩ : ∃ a : FreeGroup ι, ∀ i, FreeGroup.of i = a := by
    by_cases hn : Nonempty ι
    · obtain ⟨i⟩ := hn
      exact ⟨FreeGroup.of i, fun j => congrArg FreeGroup.of (h j i)⟩
    · exact ⟨1, fun i => (hn ⟨i⟩).elim⟩
  refine ⟨a, fun w => ?_⟩
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨0, zpow_zero a⟩
  | of i => exact ⟨1, by simp [ha i]⟩
  | inv_of i ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨-n, by rw [zpow_neg, hn]⟩
  | mul u v ihu ihv =>
    obtain ⟨m, hm⟩ := ihu
    obtain ⟨n, hn⟩ := ihv
    exact ⟨m + n, by rw [zpow_add, hm, hn]⟩

lemma mo284165NotFree : ¬ IsFreeGroup (Multiplicative (ℤ × ℤ)) := by
  intro h
  obtain ⟨ι, ⟨b⟩⟩ := h.nonempty_basis
  let e := b.repr
  obtain ⟨a, ha⟩ := mo284165Powers (mo284165Generators e)
  let g := e.symm a
  have hg (u : Multiplicative (ℤ × ℤ)) : ∃ n : ℤ, g ^ n = u := by
    obtain ⟨n, hn⟩ := ha (e u)
    exact ⟨n, by simpa [g] using congrArg e.symm hn⟩
  obtain ⟨m, hm⟩ := hg (Multiplicative.ofAdd (1, 0))
  obtain ⟨n, hn⟩ := hg (Multiplicative.ofAdd (0, 1))
  have hm₁ : m * g.toAdd.1 = 1 := by
    simpa using congrArg (fun x : Multiplicative (ℤ × ℤ) => x.toAdd.1) hm
  have hm₂ : m * g.toAdd.2 = 0 := by
    simpa using congrArg (fun x : Multiplicative (ℤ × ℤ) => x.toAdd.2) hm
  have hn₂ : n * g.toAdd.2 = 1 := by
    simpa using congrArg (fun x : Multiplicative (ℤ × ℤ) => x.toAdd.2) hn
  rcases mul_eq_zero.mp hm₂ with hm₀ | hg₀
  · simp [hm₀] at hm₁
  · simp [hg₀] at hn₂

theorem OMA.solution : type_of% @OMA.S_mo_284165.main := by
  refine ⟨Multiplicative (ℤ × ℤ), ℤ ×ₗ ℤ, inferInstance, inferInstance,
    mo284165Action, ⟨toLex (0, 0)⟩, ⟨?_, ?_⟩, ?_, ?_, mo284165NotFree⟩
  · intro t u v _ _
    exact le_total u v
  · intro u v
    exact ⟨min u v, min_le_left _ _, min_le_right _ _⟩
  · intro g u v
    change toLex (ofLex u) ≤ toLex (ofLex v) ↔
      toLex (g.toAdd + ofLex u) ≤ toLex (g.toAdd + ofLex v)
    simp only [Prod.Lex.toLex_le_toLex, Prod.fst_add, Prod.snd_add]
    omega
  · intro g t h
    change toLex (g.toAdd + ofLex t) = t at h
    have ht : g.toAdd + ofLex t = 0 + ofLex t := by
      simpa using congrArg ofLex h
    change g.toAdd = (0 : ℤ × ℤ)
    exact add_right_cancel ht
