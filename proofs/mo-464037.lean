import OMAStatements.S_mo_464037

open OMA.S_mo_464037

private theorem can_separate {D : Type} (a b x y : D) :
    (∃ f : D → D, f a = x ∧ f b = y) ↔ a ≠ b ∨ x = y := by
  classical
  constructor
  · rintro ⟨f, hx, hy⟩
    by_cases h : a = b
    · right
      exact hx.symm.trans (h ▸ hy)
    · exact Or.inl h
  · rintro (h | rfl)
    · exact ⟨Function.update (fun _ => y) a x, by simp [h.symm]⟩
    · exact ⟨fun _ => x, rfl, rfl⟩

private theorem premise_iff {D : Type} (c : ℕ → D) (i j : ℕ) (h : i < j) :
    (premise (i, j)).Holds c ↔ c i ≠ c j ∨ c 0 = c 1 := by
  simpa [premise, h, separates, Formula.Holds, Formula.eval, Term.eval] using
    can_separate (c i) (c j) (c 0) (c 1)

private theorem conclusion_iff {D : Type} (c : ℕ → D) (h : c 0 ≠ c 1) :
    conclusion.Holds c ↔ ∃ f : D → D, Function.Injective f ∧ ¬ Function.Surjective f := by
  classical
  simp only [conclusion, separates, Formula.Holds, Formula.eval, Term.eval, h, false_or]
  simp only [Function.update_apply, Nat.one_ne_zero, Nat.zero_ne_one, if_true, if_false, eq_self,
    can_separate, h, or_false]
  simp only [Function.Injective, Function.Surjective, not_forall, not_exists]
  constructor
  · rintro ⟨f, hf, y, hy⟩
    exact ⟨f, fun x z he => (hf x z).resolve_right (by simp [he]), y, hy⟩
  · rintro ⟨f, hf, y, hy⟩
    exact ⟨f, fun x z => or_iff_not_imp_right.mpr (fun hn => hf (not_ne_iff.mp hn)), y, hy⟩

theorem OMA.solution : type_of% @OMA.S_mo_464037.main := by
  classical
  constructor
  · intro D c hc
    by_cases h : c 0 = c 1
    · exact Or.inl h
    have hinj : Function.Injective c := by
      intro i j hij
      rcases lt_trichotomy i j with hlt | he | hgt
      · exact False.elim (((premise_iff c i j hlt).mp (hc (i, j))).resolve_right h hij)
      · exact he
      · exact False.elim (((premise_iff c j i hgt).mp (hc (j, i))).resolve_right h hij.symm)
    let : Infinite D := Infinite.of_injective c hinj
    let f := Infinite.natEmbedding D
    let shift : D → D := fun x => if hx : x ∈ Set.range f then f (Classical.choose hx + 1) else x
    have hshift (n : ℕ) : shift (f n) = f (n + 1) := by
      have hn : f n ∈ Set.range f := ⟨n, rfl⟩
      have he := f.injective (Classical.choose_spec hn)
      simpa only [shift, dif_pos hn, he]
    have hi : Function.Injective shift := by
      intro x y hxy
      by_cases hx : x ∈ Set.range f <;> by_cases hy : y ∈ Set.range f
      · obtain ⟨m, rfl⟩ := hx
        obtain ⟨n, rfl⟩ := hy
        rw [hshift, hshift] at hxy
        exact congrArg f (Nat.succ.inj (f.injective hxy))
      · exact False.elim (hy ⟨Classical.choose hx + 1, by simpa only [shift, dif_pos hx, dif_neg hy] using hxy⟩)
      · exact False.elim (hx ⟨Classical.choose hy + 1, by simpa only [shift, dif_neg hx, dif_pos hy] using hxy.symm⟩)
      · simpa only [shift, dif_neg hx, dif_neg hy] using hxy
    refine (conclusion_iff c h).mpr ⟨shift, hi, ?_⟩
    intro hsurj
    obtain ⟨x, hx⟩ := hsurj (f 0)
    by_cases hm : x ∈ Set.range f
    · obtain ⟨n, rfl⟩ := hm
      exact Nat.succ_ne_zero n (f.injective ((hshift n).symm.trans hx))
    · exact hm ⟨0, by simpa only [shift, dif_neg hm] using hx.symm⟩
  · intro S
    let N := S.sup (fun ij => max ij.1 ij.2) + 2
    let c : ℕ → Fin N := fun i => ⟨i % N, Nat.mod_lt _ (by dsimp [N]; omega)⟩
    have hv (i : ℕ) (hi : i < N) : (c i).val = i := Nat.mod_eq_of_lt hi
    have h01 : c 0 ≠ c 1 := by
      intro h
      have e := congrArg Fin.val h
      rw [hv 0 (by dsimp [N]; omega), hv 1 (by dsimp [N]; omega)] at e
      omega
    refine ⟨Fin N, c, ?_, ?_⟩
    · rintro ⟨i, j⟩ hij
      by_cases h : i < j
      · apply (premise_iff c i j h).mpr
        left
        have leN : max i j ≤ S.sup (fun ij => max ij.1 ij.2) := Finset.le_sup (f := fun ij => max ij.1 ij.2) hij
        intro e
        have eq := congrArg Fin.val e
        rw [hv i (by dsimp [N]; omega), hv j (by dsimp [N]; omega)] at eq
        omega
      · simp [premise, h, Formula.Holds, Formula.eval, Term.eval]
    · rw [conclusion_iff c h01]
      rintro ⟨f, hi, hs⟩
      exact hs (Finite.surjective_of_injective hi)
