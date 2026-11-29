import OMAStatements.S_mo_408532

open Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_408532.main) := by
  intro h
  let S := WithTop ℕ
  let m : SemigroupWithZero S :=
    { mul := max
      zero := ⊤
      mul_assoc := max_assoc
      zero_mul := top_sup_eq
      mul_zero := sup_top_eq }
  have hc : ∀ a : S, Continuous (fun b : S => max a b) ∧
      Continuous (fun b : S => max b a) :=
    fun a => ⟨(continuous_const (y := a)).max continuous_id,
      continuous_id.max (continuous_const (y := a))⟩
  have hi : ∀ I : Set S, image2 max I I = {⊤} → I.encard ≤ 2 := by
    intro I hI
    have hsub : I ⊆ {⊤} := by
      intro x hx
      have he : max x x ∈ image2 max I I := ⟨x, hx, x, hx, rfl⟩
      rw [hI, max_self] at he
      exact he
    have hcard : I.encard ≤ 1 := by simpa using encard_mono hsub
    exact hcard.trans (by norm_num)
  obtain ⟨e, hne, _, he⟩ :=
    @h S m _ _ _ hc (fun I _ => hi I)
  change e ≠ ⊤ at hne
  rcases WithTop.ne_top_iff_exists.mp hne with ⟨n, rfl⟩
  let f : S := ↑(n + 1)
  have hlt : (n : S) < f := WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n)
  have hf : f ≠ (⊤ : S) := WithTop.coe_ne_top
  have hh : f = (n : S) :=
    he f hf (max_self _) (max_eq_right hlt.le) (max_eq_left hlt.le)
  exact hlt.ne hh.symm
