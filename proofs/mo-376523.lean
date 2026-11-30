import OMAStatements.S_mo_376523

namespace OMA.X_mo_376523

open OMA.S_mo_376523

noncomputable def sgn {n : ℕ} (v : Fin n → ℝˣ) : ZMod 2 := by
  classical
  exact if ∀ i, ((v i : ℝˣ) : ℝ) < 0 then 1 else 0

noncomputable def sym (n : ℕ) : Words n ℝ →+ ZMod 2 := FreeAbelianGroup.lift sgn

lemma sgn_update {n : ℕ} (v : Fin n → ℝˣ) (i : Fin n) (c : ℝˣ) :
    sgn (Function.update v i c) =
      if (∀ j, j ≠ i → ((v j : ℝˣ) : ℝ) < 0) ∧ (c : ℝ) < 0 then 1 else 0 := by
  classical
  unfold sgn
  congr 1
  apply propext
  constructor
  · intro h
    refine ⟨fun j hj => ?_, ?_⟩
    · have := h j; rwa [Function.update_of_ne hj] at this
    · have := h i; rwa [Function.update_self] at this
  · rintro ⟨h1, h2⟩ j
    by_cases hj : j = i
    · subst hj; rwa [Function.update_self]
    · rw [Function.update_of_ne hj]; exact h1 j hj

lemma rel_ker {n : ℕ} : relations n ℝ ≤ (sym n).ker := by
  unfold relations
  show AddSubgroup.closure {r | Relation n ℝ r} ≤ _
  rw [AddSubgroup.closure_le]
  intro r hr
  rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
  cases hr with
  | multilinear v i a b =>
    simp only [sym, map_sub, FreeAbelianGroup.lift_apply_of, sgn_update]
    have ha := a.ne_zero
    have hb := b.ne_zero
    by_cases hj : ∀ j, j ≠ i → ((v j : ℝˣ) : ℝ) < 0
    · simp only [hj, true_and, Units.val_mul]
      rcases lt_or_gt_of_ne ha with ha' | ha' <;> rcases lt_or_gt_of_ne hb with hb' | hb'
      · have : ¬ ((a : ℝ) * b < 0) := not_lt.2 (mul_pos_of_neg_of_neg ha' hb').le
        simp [this, ha', hb']
      · have : (a : ℝ) * b < 0 := mul_neg_of_neg_of_pos ha' hb'
        simp [this, ha', hb'.not_gt]
      · have : (a : ℝ) * b < 0 := mul_neg_of_pos_of_neg ha' hb'
        simp [this, ha'.not_gt, hb']
      · have : ¬ ((a : ℝ) * b < 0) := not_lt.2 (mul_pos ha' hb').le
        simp [this, ha'.not_gt, hb'.not_gt]
    · simp [hj]
  | steinberg v i j h hs =>
    simp only [sym, FreeAbelianGroup.lift_apply_of, sgn]
    have : ¬ ∀ k, ((v k : ℝˣ) : ℝ) < 0 := by
      intro hall
      have := hall i
      have := hall j
      linarith
    simp [this]

lemma cls_mul {n : ℕ} {K : Type} [Field K] (v : Fin n → Kˣ) (i : Fin n) (a b : Kˣ) :
    (classOf (FreeAbelianGroup.of (Function.update v i (a * b))) : Milnor n K) =
      classOf (FreeAbelianGroup.of (Function.update v i a)) +
        classOf (FreeAbelianGroup.of (Function.update v i b)) := by
  have hr : FreeAbelianGroup.of (Function.update v i (a * b))
      - FreeAbelianGroup.of (Function.update v i a) - FreeAbelianGroup.of (Function.update v i b)
      ∈ relations n K := AddSubgroup.subset_closure (Relation.multilinear v i a b)
  have : (classOf (FreeAbelianGroup.of (Function.update v i (a * b))
      - FreeAbelianGroup.of (Function.update v i a) - FreeAbelianGroup.of (Function.update v i b))
      : Milnor n K) = 0 := (QuotientAddGroup.eq_zero_iff _).2 hr
  rw [map_sub, map_sub] at this
  rw [← sub_eq_zero, sub_add_eq_sub_sub]
  exact this

lemma cls_one {n : ℕ} {K : Type} [Field K] (v : Fin n → Kˣ) (i : Fin n) :
    (classOf (FreeAbelianGroup.of (Function.update v i 1)) : Milnor n K) = 0 := by
  have := cls_mul v i 1 1
  rw [mul_one] at this
  exact (add_eq_left.1 this.symm)

lemma complex_zero (n : ℕ) (hn : 2 ≤ n) :
    (classOf (FreeAbelianGroup.of (fun _ : Fin n => (-1 : ℂˣ))) : Milnor n ℂ) = 0 := by
  set w : Fin n → ℂˣ := fun _ => -1 with hw
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
  let I : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  have hII : I * I = -1 := by ext; simp [I]
  have e1 : Function.update w i0 (I * I) = w := by
    rw [hII]; funext j; by_cases hj : j = i0 <;> simp [hj, w]
  set u := Function.update w i0 I with hu
  have e2 : Function.update u i1 (-1) = u := by
    funext j
    by_cases hj : j = i1
    · subst hj; simp [u, w, Function.update_of_ne h01]
    · simp [hj]
  have h1 := cls_mul w i0 I I
  rw [e1] at h1
  have h2 := cls_mul u i1 (-1) (-1)
  have hm : (-1 : ℂˣ) * -1 = 1 := by simp
  rw [hm, cls_one, e2] at h2
  rw [h1, ← h2]

end OMA.X_mo_376523

open OMA.S_mo_376523 OMA.X_mo_376523 in
theorem OMA.solution : type_of% @OMA.S_mo_376523.main := by
  intro n hn hall
  obtain ⟨A, _, _, e, he⟩ := hall ℝ
  let f : ℝ →ₐ[ℝ] ℂ := Algebra.ofId ℝ ℂ
  let x : Words n ℝ := FreeAbelianGroup.of (fun _ => -1)
  have hmap : FreeAbelianGroup.map (fun v i => Units.map f.toMonoidHom (v i)) x =
      FreeAbelianGroup.of (fun _ : Fin n => (-1 : ℂˣ)) := by
    simp only [x, FreeAbelianGroup.map_of_apply]
    congr 1
    funext i
    ext
    simp
  have n1 := he ℝ ℂ f x
  have n0 := he ℝ ℂ f 0
  rw [hmap, complex_zero n hn] at n1
  simp only [map_zero] at n0
  have hc : f.comp (e ℝ (classOf x)) = f.comp (e ℝ 0) := n1.symm.trans n0
  have hinj : e ℝ (classOf x) = e ℝ 0 := by
    ext a
    have := congrArg (fun φ : A →ₐ[ℝ] ℂ => φ a) hc
    exact f.toRingHom.injective this
  have hx : classOf x = 0 := (e ℝ).injective hinj
  have hmem : x ∈ relations n ℝ := (QuotientAddGroup.eq_zero_iff _).1 hx
  have := rel_ker hmem
  rw [AddMonoidHom.mem_ker] at this
  simp [sym, x, sgn] at this
