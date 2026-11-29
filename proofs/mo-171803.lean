import OMAStatements.S_mo_171803

-- Credit: @Oceanswave
/-! Direct proof of `mo-171803`: disjointness and density `π / 4` of the periodic six-cone cube packing. -/

theorem OMA.solution : type_of% @OMA.S_mo_171803.main := by
  refine ⟨?_, by rw [intervalIntegral.integral_const_mul, integral_pow]; push_cast; ring⟩
  have hsq : ∀ (i : Fin 3) (b : Bool) (y : OMA.S_mo_171803.Point),
      OMA.S_mo_171803.height i b y ^ 2 = y i ^ 2 := fun i b y => by cases b <;> simp [OMA.S_mo_171803.height]
  have hlt1 : ∀ (i : Fin 3) (b : Bool) (y : OMA.S_mo_171803.Point),
      OMA.S_mo_171803.cone i b y → ∀ j, -1 < y j ∧ y j < 1 := fun i b y ⟨hpos, hlt, hsum⟩ j => by
    have hhi : y i ^ 2 < 1 := by rw [← hsq i b y]; nlinarith
    have hj2 : y j ^ 2 < 1 := by
      by_cases hij : j = i
      · subst hij; exact hhi
      · have hle := Finset.single_le_sum (f := fun k => y k ^ 2) (fun k _ => sq_nonneg (y k))
          (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩)
        rw [hsq] at hsum; linarith
    constructor <;> nlinarith
  rintro ⟨a, i, b⟩ ⟨a', i', b'⟩ hne x ⟨hc, hd⟩
  apply hne
  have ha : a = a' := funext fun j => by
    have h1 := hlt1 _ _ _ hc j; have h2 := hlt1 _ _ _ hd j
    have hlt1' : a j < a' j + 1 := by exact_mod_cast (by linarith : (a j : ℝ) < a' j + 1)
    have hlt2' : a' j < a j + 1 := by exact_mod_cast (by linarith : (a' j : ℝ) < a j + 1)
    omega
  subst ha
  dsimp only [OMA.S_mo_171803.translated, OMA.S_mo_171803.cone] at hc hd
  have hi : i = i' := by
    by_contra hij
    have h1 := Finset.single_le_sum (f := fun k => (x k - 2 * (a k : ℝ)) ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ i'⟩)
    have h2 := Finset.single_le_sum (f := fun k => (x k - 2 * (a k : ℝ)) ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
    have hc2 := hc.2.2; have hd2 := hd.2.2; rw [hsq] at hc2 hd2; linarith
  subst hi
  have hb : b = b' := by
    cases b <;> cases b'
    · rfl
    · have h1 := hc.1; have h2 := hd.1; simp [OMA.S_mo_171803.height] at h1 h2; linarith
    · have h1 := hc.1; have h2 := hd.1; simp [OMA.S_mo_171803.height] at h1 h2; linarith
    · rfl
  subst hb; rfl
