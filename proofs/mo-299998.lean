import OMAStatements.S_mo_299998
import Mathlib

/-!
Cell decomposition of projective space by the last nonzero coordinate: a point with last nonzero
coordinate i is represented uniquely by a vector equal to 1 at i, 0 above i and arbitrary below i.
This gives the bijection of part 1; counting gives part 2; part 3 is a direct computation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_299998.main := by
  have h1 : ∀ (K : Type) [Field K] (n : ℕ),
      Nonempty ((Σ i : Fin n, (Fin i.val → K)) ≃ Projectivization K (Fin n → K)) := by
    intro K _ n
    classical
    let vec : (i : Fin n) → (Fin i.val → K) → Fin n → K := fun i w j =>
      if h : j.val < i.val then w ⟨j.val, h⟩ else if j = i then 1 else 0
    have hvi : ∀ i w, vec i w i = 1 := by
      intro i w
      simp [vec]
    have hvgt : ∀ i w (j : Fin n), i.val < j.val → vec i w j = 0 := by
      intro i w j hj
      simp only [vec]
      rw [dif_neg (by omega), if_neg (fun h => by subst h; omega)]
    have hvlt : ∀ i w (k : Fin i.val), vec i w ⟨k.val, lt_trans k.2 i.2⟩ = w k := by
      intro i w k
      simp only [vec]
      rw [dif_pos k.2]
    have hne : ∀ i w, vec i w ≠ 0 := fun i w h => by
      have := congrFun h i
      rw [hvi] at this
      exact one_ne_zero this
    let Φ : (Σ i : Fin n, (Fin i.val → K)) → Projectivization K (Fin n → K) :=
      fun p => Projectivization.mk K (vec p.1 p.2) (hne p.1 p.2)
    refine ⟨Equiv.ofBijective Φ ⟨?_, ?_⟩⟩
    · rintro ⟨i, w⟩ ⟨i', w'⟩ h
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' K _ _ (hne i w) (hne i' w')).1 h
      have hi : i = i' := by
        rcases lt_trichotomy i.val i'.val with hl | he | hl
        · have := congrFun ha i'
          rw [Pi.smul_apply, hvi, hvgt i w i' hl, smul_eq_mul, mul_one] at this
          rw [this, zero_smul] at ha
          exact absurd ha.symm (hne i w)
        · exact Fin.ext he
        · have := congrFun ha i
          rw [Pi.smul_apply, hvi, hvgt i' w' i hl, smul_zero] at this
          exact absurd this.symm one_ne_zero
      subst hi
      have ha1 : a = 1 := by
        have := congrFun ha i
        rw [Pi.smul_apply, hvi, hvi, smul_eq_mul, mul_one] at this
        exact this
      subst ha1
      rw [one_smul] at ha
      have hw : w = w' := by
        funext k
        rw [← hvlt i w k, ← hvlt i w' k, ha]
      subst hw
      rfl
    · intro p
      induction p using Projectivization.ind with
      | h v hv =>
        let S := Finset.univ.filter (fun j => v j ≠ 0)
        have hS : S.Nonempty := by
          by_contra hc
          apply hv
          funext j
          by_contra hj
          exact hc ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
        let i := S.max' hS
        have hiS : v i ≠ 0 := (Finset.mem_filter.1 (S.max'_mem hS)).2
        have hgt : ∀ j : Fin n, i < j → v j = 0 := by
          intro j hj
          by_contra hj'
          exact absurd (S.le_max' j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj'⟩)) (not_le.2 hj)
        refine ⟨⟨i, fun k => (v i)⁻¹ * v ⟨k.val, lt_trans k.2 i.2⟩⟩, ?_⟩
        show Projectivization.mk K _ _ = Projectivization.mk K v hv
        rw [Projectivization.mk_eq_mk_iff']
        refine ⟨(v i)⁻¹, ?_⟩
        funext j
        rw [Pi.smul_apply, smul_eq_mul]
        simp only [vec]
        split_ifs with h1 h2
        · rfl
        · subst h2
          exact inv_mul_cancel₀ hiS
        · have hij : i < j := by
            rw [Fin.lt_def]
            have := Fin.val_ne_of_ne h2
            omega
          rw [hgt j hij, mul_zero]
  refine ⟨h1, ?_, ?_⟩
  · intro K _ _ n
    classical
    obtain ⟨e⟩ := h1 K n
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Fintype.card_fun, Fintype.card_fin]
  · intro n
    simp [Finset.card_powersetCard]
