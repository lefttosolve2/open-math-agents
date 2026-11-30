import OMAStatements.S_arxiv_2206_10115

open OMA.S_arxiv_2206_10115

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_10115.main := by
  classical
  intro R _ _ F _ hexhaust hzero hmul
  let degree (a : R) := Nat.find (hexhaust a)
  have spec (a : R) (ha : a ≠ 0) : HasDegree F a (degree a) :=
    ⟨ha, Nat.find_spec (hexhaust a), fun _ h => Nat.find_min (hexhaust a) h⟩
  have prod_spec {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
      HasDegree F (a * b) (degree a + degree b) :=
    hmul _ _ _ _ (spec a ha) (spec b hb)
  have degree_mul {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
      degree (a * b) = degree a + degree b := by
    have h := prod_spec ha hb
    apply le_antisymm (Nat.find_min' (hexhaust (a * b)) h.2.1)
    by_contra! hlt
    exact h.2.2 _ hlt (spec (a * b) h.1).2.1
  have degree_pos {a : R} (ha : a ≠ 0) (hu : ¬ IsUnit a) : 0 < degree a := by
    by_contra! hz
    have hmem := (spec a ha).2.1
    rw [Nat.eq_zero_of_le_zero hz] at hmem
    exact hu (hzero a ha hmem)
  have atomic (d : ℕ) (a : R) (ha : a ≠ 0) (hu : ¬ IsUnit a) (hd : degree a = d) :
      ∃ xs : List R, (∀ x ∈ xs, Irreducible x) ∧ xs.prod = a := by
    induction d using Nat.strong_induction_on generalizing a with
    | h d ih =>
      by_cases hi : Irreducible a
      · exact ⟨[a], by simp [hi], by simp⟩
      · have hf : ∃ b c : R, a = b * c ∧ ¬ IsUnit b ∧ ¬ IsUnit c := by
          by_contra! h
          exact hi ⟨hu, fun a b eq => or_iff_not_imp_left.mpr (h a b eq)⟩
        obtain ⟨b, c, rfl, hb, hc⟩ := hf
        have hb₀ : b ≠ 0 := by rintro rfl; exact ha (zero_mul _)
        have hc₀ : c ≠ 0 := by rintro rfl; exact ha (mul_zero _)
        have hd' := degree_mul hb₀ hc₀
        have hb' := degree_pos hb₀ hb
        have hc' := degree_pos hc₀ hc
        obtain ⟨xs, hx, hxprod⟩ := ih (degree b) (by omega) b hb₀ hb rfl
        obtain ⟨ys, hy, hyprod⟩ := ih (degree c) (by omega) c hc₀ hc rfl
        refine ⟨xs ++ ys, ?_, by rw [List.prod_append, hxprod, hyprod]⟩
        intro x hx'
        exact (List.mem_append.mp hx').elim (hx x) (hy x)
  have bound (xs : List R) (hxs : ∀ x ∈ xs, Irreducible x) (hnz : xs.prod ≠ 0) :
      xs.length ≤ degree xs.prod := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.prod_cons] at hnz ⊢
      have hx : x ≠ 0 := by rintro rfl; exact hnz (zero_mul _)
      have htail : xs.prod ≠ 0 := by intro h; exact hnz (h ▸ mul_zero x)
      rw [List.length_cons, degree_mul hx htail]
      have hp := degree_pos hx (hxs x (List.mem_cons_self ..)).not_isUnit
      have hs := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) htail
      omega
  constructor
  · intro a b hab
    by_contra! h
    exact (prod_spec h.1 h.2).1 hab
  · intro a ha
    refine ⟨fun hu => atomic (degree a) a ha hu rfl, degree a, ?_⟩
    intro xs hxs hxprod
    simpa [hxprod] using bound xs hxs (hxprod.symm ▸ ha)
