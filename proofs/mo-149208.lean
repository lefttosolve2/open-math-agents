import OMAStatements.S_mo_149208

open Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_149208.main := by
  set A : Finset (Fin 2 → ZMod 2) := {![0, 0], ![1, 0], ![0, 1]} with hAdef
  have hA0 : (0 : Fin 2 → ZMod 2) ∈ A := by rw [hAdef]; decide
  have hne : A.Nonempty := ⟨0, hA0⟩
  have h2 : 2 • A = Finset.univ := by
    rw [two_nsmul, hAdef]; decide
  have hbig : ∀ m : ℕ, 2 ≤ m → m • A = Finset.univ := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact h2
    | succ m hm ih =>
      rw [succ_nsmul, ih]
      apply Finset.eq_univ_of_forall
      intro x
      simpa using Finset.add_mem_add (Finset.mem_univ x) hA0
  refine ⟨2, A, hne, ?_, ?_⟩
  · rintro ⟨H, g, hH⟩
    have mem : ∀ x, x ∈ A → ∃ h ∈ H, g + h = x := by
      intro x hx
      have : x ∈ (A : Set (Fin 2 → ZMod 2)) := hx
      rw [hH] at this
      obtain ⟨h, hh, rfl⟩ := this
      exact ⟨h, hh, rfl⟩
    obtain ⟨h0, hh0, e0⟩ := mem ![0, 0] (by rw [hAdef]; decide)
    obtain ⟨h1, hh1, e1⟩ := mem ![1, 0] (by rw [hAdef]; decide)
    obtain ⟨h2, hh2, e2⟩ := mem ![0, 1] (by rw [hAdef]; decide)
    have hin : g + (h1 - h0 + h2) ∈ (A : Set (Fin 2 → ZMod 2)) := by
      rw [hH]
      exact ⟨h1 - h0 + h2, H.add_mem (H.sub_mem hh1 hh0) hh2, rfl⟩
    have heq : g + (h1 - h0 + h2) = ![1, 0] - ![0, 0] + ![0, 1] := by
      rw [← e0, ← e1, ← e2]; abel
    rw [heq] at hin
    have hnot : (![1, 0] - ![0, 0] + ![0, 1] : Fin 2 → ZMod 2) ∉ A := by
      rw [hAdef]; decide
    exact hnot hin
  · intro k hk
    have hk1 : 2 ^ (k + 1) • A = Finset.univ :=
      hbig _ (by calc 2 = 2 ^ 1 := by norm_num
                    _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega))
    have hk2 : 2 ^ k • A = Finset.univ :=
      hbig _ (by calc 2 = 2 ^ 1 := by norm_num
                    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk)
    rw [hk1, hk2]
    have hc : (Finset.univ : Finset (Fin 2 → ZMod 2)).card = 4 := by decide
    have hpos : 0 < (2 ^ (k - 1) • A).card := (hne.nsmul).card_pos
    have hle : (2 ^ (k - 1) • A).card ≤ 4 := hc ▸ Finset.card_le_univ _
    rw [hc, div_self (by norm_num)]
    rw [le_div_iff₀ (by exact_mod_cast hpos)]
    exact_mod_cast (by omega : (1 : ℕ) * (2 ^ (k - 1) • A).card ≤ 4)

