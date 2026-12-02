import OMAStatements.S_mo_312612

theorem OMA.solution : type_of% @OMA.S_mo_312612.main := by
  classical
  let B (n : ℕ) : ℕ := 3 ^ (n / 2) * (if n % 2 = 0 then 1 else 2)
  have pair (u v : ZMod 3) :
      ∃ s : ZMod 3, (u - s = 0 ∨ u - s = 1) ∧ (v - s = 0 ∨ v - s = 1) := by
    fin_cases u <;> fin_cases v <;>
      first
      | exact ⟨0, by decide, by decide⟩
      | exact ⟨1, by decide, by decide⟩
      | exact ⟨2, by decide, by decide⟩
  have cover (n : ℕ) :
      ∃ T : Finset (Fin n → ZMod 3), OMA.S_mo_312612.Covers n T ∧ T.card ≤ B n := by
    induction n using Nat.twoStepInduction with
    | zero =>
      refine ⟨{0}, ?_, by simp [B]⟩
      intro x
      exact ⟨0, Finset.mem_singleton_self _, fun i => Fin.elim0 i⟩
    | one =>
      have hs (z : ZMod 3) : (z = 0 ∨ z = 1) ∨ (z - 1 = 0 ∨ z - 1 = 1) := by
        fin_cases z
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr (Or.inr rfl)
      refine ⟨{0, 1}, ?_, ?_⟩
      · intro x
        refine (hs (x 0)).elim ?_ ?_
        · intro h
          exact ⟨0, Finset.mem_insert_self _ _, fun i => by
            rw [show i = 0 from Subsingleton.elim _ _]
            simpa using h⟩
        · intro h
          exact ⟨1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), fun i => by
            rw [show i = 0 from Subsingleton.elim _ _]
            exact h⟩
      · have hc := Finset.card_insert_le (0 : Fin 1 → ZMod 3) ({1} : Finset (Fin 1 → ZMod 3))
        simp only [Finset.card_singleton] at hc
        exact hc
    | more n ih _ =>
      obtain ⟨T, hT, hc⟩ := ih
      let ext : (Fin n → ZMod 3) × ZMod 3 → (Fin (n + 2) → ZMod 3) :=
        fun ts => Fin.addCases ts.1 (fun _ : Fin 2 => ts.2)
      refine ⟨(T ×ˢ Finset.univ).image ext, ?_, ?_⟩
      · intro x
        obtain ⟨t, ht, hclose⟩ := hT (fun i => x (i.castAdd 2))
        obtain ⟨s, hs₀, hs₁⟩ := pair (x ((0 : Fin 2).natAdd n)) (x ((1 : Fin 2).natAdd n))
        refine ⟨ext (t, s), Finset.mem_image.mpr
          ⟨(t, s), Finset.mem_product.mpr ⟨ht, Finset.mem_univ _⟩, rfl⟩, ?_⟩
        intro i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simpa [ext] using hclose j
        · fin_cases j
          · simpa [ext] using hs₀
          · simpa [ext] using hs₁
      · have hb : B (n + 2) = B n * 3 := by
          simp only [B, show (n + 2) / 2 = n / 2 + 1 by omega,
            show (n + 2) % 2 = n % 2 by omega, pow_succ]
          ac_rfl
        have hcard : (T ×ˢ (Finset.univ : Finset (ZMod 3))).card = T.card * 3 := by simp
        rw [hb]
        exact Finset.card_image_le.trans (hcard.le.trans (Nat.mul_le_mul_right 3 hc))
  intro n hn
  obtain ⟨T, hT, hcard⟩ := cover n
  refine ⟨T, hT, (Nat.cast_le.mpr hcard).trans ?_⟩
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
  interval_cases n <;> norm_num [B]
