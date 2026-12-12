import OMAStatements.S_mo_385740

namespace ZetaAux
open OMA.S_mo_385740

lemma ne_of_val {n : ℕ} (a b : Fin n) (h : a.val ≠ b.val) : a ≠ b :=
  fun e => h (congrArg Fin.val e)

lemma deck_fun {n : ℕ} (G H : SimpleGraph (Fin n)) (σ : Fin n ≃ Fin n)
    (hσ : ∀ v : Fin n, v.val < n - 2 → σ v = v) (v : Fin n)
    (e : deleted G v ≃g deleted H (σ v))
    (he : ∀ x : {x : Fin n // x ≠ v}, x.val.val < n - 2 → (e x).val = x.val) :
    ∃ f : Fin n → Fin n,
      (∀ x, x ≠ v → x.val < n - 2 → f x = x) ∧
      (∀ x y, x ≠ v → y ≠ v → (G.Adj x y ↔ H.Adj (f x) (f y))) ∧
      (∀ x, x ≠ v → n - 2 ≤ x.val → n - 2 ≤ (f x).val ∧ f x ≠ σ v) ∧
      (∀ x y, x ≠ v → y ≠ v → f x = f y → x = y) := by
  classical
  refine ⟨fun x => if h : x = v then x else (e ⟨x, h⟩).val, ?_, ?_, ?_, ?_⟩
  · intro x hx hl
    simp only [dif_neg hx]
    exact he ⟨x, hx⟩ hl
  · intro x y hx hy
    simp only [dif_neg hx, dif_neg hy]
    exact (e.map_rel_iff (a := ⟨x, hx⟩) (b := ⟨y, hy⟩)).symm
  · intro x hx hl
    simp only [dif_neg hx]
    have hne : (e ⟨x, hx⟩).val ≠ σ v := (e ⟨x, hx⟩).property
    refine ⟨?_, hne⟩
    by_contra hlt
    rw [not_le] at hlt
    have hyv : (e ⟨x, hx⟩).val ≠ v := by
      intro hyv
      have hv := congrArg Fin.val hyv
      by_cases hvl : v.val < n - 2
      · exact hne (hyv.trans (hσ v hvl).symm)
      · omega
    have h1 : (e ⟨(e ⟨x, hx⟩).val, hyv⟩).val = (e ⟨x, hx⟩).val :=
      he ⟨(e ⟨x, hx⟩).val, hyv⟩ hlt
    have h2 : e ⟨(e ⟨x, hx⟩).val, hyv⟩ = e ⟨x, hx⟩ := Subtype.ext h1
    have h3 := e.injective h2
    have h4 : (e ⟨x, hx⟩).val.val = x.val := congrArg Fin.val (congrArg Subtype.val h3)
    omega
  · intro x y hx hy hxy
    simp only [dif_neg hx, dif_neg hy] at hxy
    have := e.injective (Subtype.ext hxy)
    exact congrArg Subtype.val this

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_385740.main := by
  intro n hn G H hdeck
  obtain ⟨σ, hσ, hcards⟩ := hdeck
  have hσl : ∀ x : Fin n, (σ x).val < n - 2 → x.val < n - 2 := by
    intro x hx
    have h1 := hσ (σ x) hx
    have h2 : σ x = x := σ.injective h1
    rw [h2] at hx
    exact hx
  have hσu : ∀ x : Fin n, n - 2 ≤ x.val → n - 2 ≤ (σ x).val := by
    intro x hx
    by_contra hc
    rw [not_le] at hc
    have := hσl x hc
    omega
  have hfun : ∀ v : Fin n, ∃ f : Fin n → Fin n,
      (∀ x, x ≠ v → x.val < n - 2 → f x = x) ∧
      (∀ x y, x ≠ v → y ≠ v → (G.Adj x y ↔ H.Adj (f x) (f y))) ∧
      (∀ x, x ≠ v → n - 2 ≤ x.val → n - 2 ≤ (f x).val ∧ f x ≠ σ v) ∧
      (∀ x y, x ≠ v → y ≠ v → f x = f y → x = y) := by
    intro v
    obtain ⟨e, he⟩ := hcards v
    exact ZetaAux.deck_fun G H σ hσ v e he
  have LU : ∀ x y : Fin n, x.val < n - 2 → n - 2 ≤ y.val →
      (G.Adj x y ↔ H.Adj (σ x) (σ y)) := by
    intro x y hx hy
    obtain ⟨v, hv1, hv2⟩ : ∃ v : Fin n, n - 2 ≤ v.val ∧ v ≠ y := by
      by_cases hyv : y.val = n - 2
      · exact ⟨⟨n - 1, by omega⟩, by dsimp only; omega,
          ZetaAux.ne_of_val _ _ (by dsimp only; omega)⟩
      · exact ⟨⟨n - 2, by omega⟩, by dsimp only; omega,
          ZetaAux.ne_of_val _ _ (by dsimp only; omega)⟩
    obtain ⟨f, f1, f2, f3, f4⟩ := hfun v
    have hxv : x ≠ v := ZetaAux.ne_of_val _ _ (by omega)
    obtain ⟨f5, f6⟩ := f3 y hv2.symm hy
    have fy : f y = σ y := by
      have s1 := hσu y hy
      have s2 : σ y ≠ σ v := fun h => hv2 (σ.injective h).symm
      have s3 := hσu v hv1
      have f6' : (f y).val ≠ (σ v).val := fun h => f6 (Fin.ext h)
      have s2' : (σ y).val ≠ (σ v).val := fun h => s2 (Fin.ext h)
      have l1 := (f y).isLt
      have l2 := (σ y).isLt
      have l3 := (σ v).isLt
      exact Fin.ext (by omega)
    rw [f2 x y hxv hv2.symm, f1 x hxv hx, fy, hσ x hx]
  have key : ∀ x y : Fin n, G.Adj x y ↔ H.Adj (σ x) (σ y) := by
    intro x y
    by_cases hx : x.val < n - 2
    · by_cases hy : y.val < n - 2
      · obtain ⟨f, f1, f2, -, -⟩ := hfun ⟨n - 2, by omega⟩
        have hxv : x ≠ ⟨n - 2, by omega⟩ := ZetaAux.ne_of_val _ _ (by dsimp only; omega)
        have hyv : y ≠ ⟨n - 2, by omega⟩ := ZetaAux.ne_of_val _ _ (by dsimp only; omega)
        rw [f2 x y hxv hyv, f1 x hxv hx, f1 y hyv hy, hσ x hx, hσ y hy]
      · exact LU x y hx (by omega)
    · by_cases hy : y.val < n - 2
      · rw [G.adj_comm, H.adj_comm]
        exact LU y x hy (by omega)
      · by_cases hxy : x = y
        · subst hxy
          constructor
          · intro h; exact (G.irrefl h).elim
          · intro h; exact (H.irrefl h).elim
        · obtain ⟨f, f1, f2, f3, f4⟩ := hfun ⟨0, by omega⟩
          have hxl : x ≠ ⟨0, by omega⟩ := ZetaAux.ne_of_val _ _ (by dsimp only; omega)
          have hyl : y ≠ ⟨0, by omega⟩ := ZetaAux.ne_of_val _ _ (by dsimp only; omega)
          obtain ⟨a1, a2⟩ := f3 x hxl (by omega)
          obtain ⟨b1, b2⟩ := f3 y hyl (by omega)
          have fxy : f x ≠ f y := fun h => hxy (f4 x y hxl hyl h)
          have sx := hσu x (by omega)
          have sy := hσu y (by omega)
          have sxy : σ x ≠ σ y := fun h => hxy (σ.injective h)
          have hcase : (f x = σ x ∧ f y = σ y) ∨ (f x = σ y ∧ f y = σ x) := by
            have d : (f x).val ≠ (f y).val := fun h => fxy (Fin.ext h)
            have d' : (σ x).val ≠ (σ y).val := fun h => sxy (Fin.ext h)
            have l1 := (f x).isLt
            have l2 := (f y).isLt
            have l3 := (σ x).isLt
            have l4 := (σ y).isLt
            by_cases h1 : (f x).val = (σ x).val
            · left
              exact ⟨Fin.ext h1, Fin.ext (by omega)⟩
            · right
              exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
          rw [f2 x y hxl hyl]
          rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]
          · rw [h1, h2]
            exact H.adj_comm _ _
  exact ⟨⟨σ, fun {x y} => (key x y).symm⟩, fun v hv => hσ v hv⟩
