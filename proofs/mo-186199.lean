import OMAStatements.S_mo_186199

/-!
Each translation class of good coordinates has exactly one member with minimum `0`: subtract the
minimum. That member is bounded by `bound d` (`t i ≤ t m + d i m = d i m` at a minimizing index
`m`), so the classes correspond bijectively to the admissible boards.
-/

namespace OMA.P186199

open OMA.S_mo_186199

variable {n : ℕ}

noncomputable def mn (t : I n → ℕ) : ℕ := Finset.univ.inf' Finset.univ_nonempty t

theorem mn_le (t : I n → ℕ) (i : I n) : mn t ≤ t i := Finset.inf'_le _ (Finset.mem_univ i)

theorem mn_attained (t : I n → ℕ) : ∃ j, mn t = t j := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := I n)) t
  exact ⟨j, hj⟩

theorem le_bound (d : I n → I n → ℕ) (i j : I n) : d i j ≤ bound d :=
  Finset.le_sup (f := fun p : I n × I n => d p.1 p.2) (Finset.mem_univ (i, j))

noncomputable def norm (d : I n → I n → ℕ) (t : GoodCoord d) : {v : Board d // Admissible d v} := by
  refine ⟨fun i => ⟨t.1 i - mn t.1, ?_⟩, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := mn_attained t.1
    have h1 := (t.2 i j).1
    have h2 := le_bound d i j
    omega
  · intro i j
    have h1 := t.2 i j
    have hi := mn_le t.1 i
    have hj := mn_le t.1 j
    simp only
    omega
  · obtain ⟨j, hj⟩ := mn_attained t.1
    exact ⟨j, by simp only; omega⟩

theorem norm_resp (d : I n → I n → ℕ) (t u : GoodCoord d) (h : shiftSetoid d t u) :
    norm d t = norm d u := by
  obtain ⟨c, hc⟩ := h
  apply Subtype.ext
  funext i
  apply Fin.ext
  simp only [norm]
  obtain ⟨jt, hjt⟩ := mn_attained t.1
  obtain ⟨ju, hju⟩ := mn_attained u.1
  have a1 := mn_le t.1 ju
  have a2 := mn_le u.1 jt
  have a3 := mn_le t.1 i
  have a4 := mn_le u.1 i
  have e1 := hc i
  have e2 := hc jt
  have e3 := hc ju
  omega

noncomputable def toBoard (d : I n → I n → ℕ) : Quotient (shiftSetoid d) → {v : Board d // Admissible d v} :=
  Quotient.lift (norm d) (fun t u h => norm_resp d t u h)

noncomputable def ofBoard (d : I n → I n → ℕ) (v : {v : Board d // Admissible d v}) :
    Quotient (shiftSetoid d) :=
  Quotient.mk _ ⟨fun i => (v.1 i).val, v.2.1⟩

noncomputable def equiv (d : I n → I n → ℕ) :
    Quotient (shiftSetoid d) ≃ {v : Board d // Admissible d v} where
  toFun := toBoard d
  invFun := ofBoard d
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h t =>
      apply Quotient.sound
      refine ⟨-(mn t.1 : ℤ), fun i => ?_⟩
      have := mn_le t.1 i
      change ((t.1 i - mn t.1 : ℕ) : ℤ) = (t.1 i : ℤ) + -(mn t.1 : ℤ)
      omega
  right_inv v := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    simp only [toBoard, ofBoard, Quotient.lift_mk, norm]
    obtain ⟨j, hj⟩ := v.2.2
    have h0 : mn (fun i => (v.1 i).val) = 0 := by
      have := mn_le (fun i => (v.1 i).val) j
      omega
    rw [h0, Nat.sub_zero]

end OMA.P186199

open OMA.S_mo_186199 OMA.P186199 in
theorem OMA.solution : type_of% @OMA.S_mo_186199.main := by
  classical
  intro n d _ _ _
  rw [Nat.card_congr (equiv d), answer, Nat.card_eq_fintype_card, Fintype.card_subtype]
