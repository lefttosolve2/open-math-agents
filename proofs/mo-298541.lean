import OMAStatements.S_mo_298541

open OMA.S_mo_298541

theorem OMA.solution : type_of% @OMA.S_mo_298541.main := by
  intro n r
  classical
  let w := twist n r
  have hw : ∀ i, w (w i) = i := by intro i; cases r <;> simp [w, twist, Fin.revPerm]
  let toGraph (y : Twisted n r) : Matching n := by
    let f := y.val * w
    have hf : Function.Involutive f := by
      intro i
      have h := y.property
      change y.val⁻¹ = w * y.val * w at h
      have hh : f * f = 1 := by
        change y.val * w * (y.val * w) = 1
        rw [mul_assoc y.val w, ← mul_assoc w y.val w, ← h, mul_inv_cancel]
      exact Equiv.congr_fun hh i
    exact ⟨{
      Adj := fun i j => i ≠ j ∧ f i = j
      symm := ⟨by rintro i j ⟨hn, rfl⟩; exact ⟨Ne.symm hn, hf i⟩⟩
      loopless := ⟨fun i h => h.1 rfl⟩ }, by
        intro i j k h₁ h₂
        exact h₁.2.symm.trans h₂.2⟩
  have hj (G : Matching n) : ∃ y, toGraph y = G := by
    let f (i : Fin n) : Fin n := if h : ∃ j, G.val.Adj i j then h.choose else i
    have hf (i j : Fin n) (h : G.val.Adj i j) : f i = j := by
      have hi : ∃ j, G.val.Adj i j := ⟨j,h⟩
      change (if h : ∃ j, G.val.Adj i j then h.choose else i) = j
      rw [dif_pos hi]
      exact G.property hi.choose_spec h
    have he : Function.Involutive f := by
      intro j
      by_cases h : ∃ k, G.val.Adj j k
      · rw [hf j _ h.choose_spec]
        exact hf _ _ (G.val.adj_symm h.choose_spec)
      · simp [f, h]
    let g := he.toPerm f
    have hh : w⁻¹ = w := by
      apply Equiv.ext
      intro i
      apply w.injective
      exact (w.apply_symm_apply i).trans (hw i).symm
    have hg : g⁻¹ = g := rfl
    let y : Twisted n r := ⟨g * w, by
      change (g*w)⁻¹ = w*(g*w)*w
      rw [mul_inv_rev, hh, hg]
      have hww : w*w = 1 := Equiv.ext hw
      simp only [mul_assoc, hww, mul_one]⟩
    refine ⟨y, Subtype.ext ?_⟩
    ext i j
    change (i ≠ j ∧ (y.val * w) i = j) ↔ G.val.Adj i j
    have hy : (y.val * w) i = f i := congrArg f (hw i)
    rw [hy]
    refine ⟨?_, fun h => ⟨G.val.ne_of_adj h, hf i j h⟩⟩
    rintro ⟨hn, h⟩
    by_cases hi : ∃ j, G.val.Adj i j
    · have hf' : f i = hi.choose := by simp [f, hi]
      rw [← h, hf']
      exact hi.choose_spec
    · exact (hn (by simpa [f, hi] using h)).elim
  have hji : Function.Injective toGraph := by
    intro y z h
    apply Subtype.ext
    apply mul_right_cancel (b := w)
    apply Equiv.ext
    intro i
    by_contra hn
    have hh (u v : Twisted n r) (h : toGraph u = toGraph v)
        (hu : i ≠ (u.val * w) i) : (u.val * w) i = (v.val * w) i := by
      have hadj : (toGraph u).val.Adj i ((u.val * w) i) := ⟨hu,rfl⟩
      rw [h] at hadj
      exact hadj.2.symm
    by_cases heq : i = (y.val * w) i
    · exact hn (hh z y h.symm (heq.trans_ne hn)).symm
    · exact hn (hh y z h heq)
  exact ⟨Equiv.ofBijective toGraph ⟨hji,hj⟩, fun y i j => Iff.rfl⟩
