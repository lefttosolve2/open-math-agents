import OMAReductions.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R8

-- Problem: opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R8.H1
-- Credit: @zhongyuhaole

namespace OMA.R8H1Proof

open SimpleGraph Finset Matrix OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees

section Kirchhoff

private def fullLap (n : ℕ) (w : Sym2 (Fin (n + 1)) → ℚ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  Matrix.of (fun i j =>
    if i = j then ∑ k : Fin (n + 1), if k = i then 0 else w s(i, k)
    else - w s(i, j))

private def redLap (n : ℕ) (w : Sym2 (Fin (n + 1)) → ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  (fullLap n w).submatrix Fin.castSucc Fin.castSucc

private lemma fullLap_symm (n : ℕ) (w : Sym2 (Fin (n + 1)) → ℚ) (i j : Fin (n + 1)) :
    fullLap n w i j = fullLap n w j i := by
  simp only [fullLap, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · rw [if_neg hij, if_neg (Ne.symm hij), Sym2.eq_swap]

private lemma fullLap_sum_row (n : ℕ) (w : Sym2 (Fin (n + 1)) → ℚ) (i : Fin (n + 1)) :
    ∑ j : Fin (n + 1), fullLap n w i j = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hdiag : fullLap n w i i = ∑ k ∈ Finset.univ.erase i, w s(i, k) := by
    simp only [fullLap, Matrix.of_apply, ↓reduceIte]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [if_neg (Finset.mem_erase.mp hk).1]
  have hoff : ∑ j ∈ Finset.univ.erase i, fullLap n w i j =
      - ∑ j ∈ Finset.univ.erase i, w s(i, j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    simp only [fullLap, Matrix.of_apply, if_neg hne]
  rw [hdiag, hoff, add_neg_cancel]

private lemma fullLap_sum_col (n : ℕ) (w : Sym2 (Fin (n + 1)) → ℚ) (j : Fin (n + 1)) :
    ∑ i : Fin (n + 1), fullLap n w i j = 0 := by
  have h : ∑ i : Fin (n + 1), fullLap n w i j = ∑ i : Fin (n + 1), fullLap n w j i :=
    Finset.sum_congr rfl fun i _ => fullLap_symm n w i j
  rw [h, fullLap_sum_row]

private lemma fullLap_perm (n : ℕ) (w : Sym2 (Fin (n + 1)) → ℚ)
    (σ : Equiv.Perm (Fin (n + 1))) (i j : Fin (n + 1)) :
    fullLap n (fun e => w (Sym2.map σ e)) i j = fullLap n w (σ i) (σ j) := by
  simp only [fullLap, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, if_pos rfl]
    refine Fintype.sum_equiv σ _ _ fun k => ?_
    by_cases hki : k = i
    · subst hki; simp
    · rw [if_neg hki, if_neg (σ.injective.ne hki)]
      simp [Sym2.map_mk]
  · rw [if_neg hij, if_neg (σ.injective.ne hij)]
    simp [Sym2.map_mk]

private lemma det_redLap_perm_fix_last (n : ℕ) (w : Sym2 (Fin (n + 1)) → ℚ)
    (σ : Equiv.Perm (Fin (n + 1))) (hfix : σ (Fin.last n) = Fin.last n) :
    (redLap n (fun e => w (Sym2.map σ e))).det = (redLap n w).det := by
  have hcast : ∀ i : Fin n, (σ i.castSucc).val < n := by
    intro i
    have hne : σ i.castSucc ≠ Fin.last n := by
      rw [← hfix]
      exact σ.injective.ne (Fin.castSucc_ne_last i)
    exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (σ i.castSucc).isLt)
      (fun h => hne (Fin.ext h))
  have hcast_inv : ∀ i : Fin n, (σ.symm i.castSucc).val < n := by
    intro i
    have hfix_inv : σ.symm (Fin.last n) = Fin.last n := by
      simpa using congrArg σ.symm hfix.symm
    have hne : σ.symm i.castSucc ≠ Fin.last n := by
      rw [← hfix_inv]
      exact σ.symm.injective.ne (Fin.castSucc_ne_last i)
    exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (σ.symm i.castSucc).isLt)
      (fun h => hne (Fin.ext h))
  let τ : Equiv.Perm (Fin n) :=
    { toFun := fun i => ⟨(σ i.castSucc).val, hcast i⟩
      invFun := fun i => ⟨(σ.symm i.castSucc).val, hcast_inv i⟩
      left_inv := fun i => by
        apply Fin.ext
        have h1 : (⟨(σ i.castSucc).val, hcast i⟩ : Fin n).castSucc = σ i.castSucc := Fin.ext rfl
        simp only [h1, Equiv.symm_apply_apply]
        rfl
      right_inv := fun i => by
        apply Fin.ext
        have h1 : (⟨(σ.symm i.castSucc).val, hcast_inv i⟩ : Fin n).castSucc = σ.symm i.castSucc :=
          Fin.ext rfl
        simp only [h1, Equiv.apply_symm_apply]
        rfl }
  have hmat : redLap n (fun e => w (Sym2.map σ e)) = (redLap n w).submatrix τ τ := by
    ext i j
    simp only [redLap, Matrix.submatrix_apply, fullLap_perm]
    have hi : (τ i).castSucc = σ i.castSucc := Fin.ext rfl
    have hj : (τ j).castSucc = σ j.castSucc := Fin.ext rfl
    rw [hi, hj]
  rw [hmat, Matrix.det_submatrix_equiv_self]

private lemma det_redLap_swap_last (n : ℕ) (w : Sym2 (Fin (n + 1)) → ℚ) (i₀ : Fin n) :
    (redLap n (fun e => w (Sym2.map (Equiv.swap i₀.castSucc (Fin.last n)) e))).det =
      (redLap n w).det := by
  let E : Matrix (Fin n) (Fin n) ℚ :=
    Matrix.of (fun i j => if i = i₀ then (-1 : ℚ) else if i = j then 1 else 0)
  have hEE : E * E = 1 := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.one_apply, E, Matrix.of_apply]
    by_cases hi : i = i₀
    · rcases hi with rfl
      simp only [↓reduceIte]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, mul_neg, mul_one, neg_neg]
      have hrest : ∑ x ∈ Finset.univ.erase i, -1 * (if x = i then (-1 : ℚ) else if x = k then 1 else 0) =
          if k = i then 0 else -1 := by
        by_cases hk : k = i
        · rcases hk with rfl
          simp only [↓reduceIte]
          refine Finset.sum_eq_zero fun x hx => ?_
          have hxne : x ≠ k := (Finset.mem_erase.mp hx).1
          rw [if_neg hxne, if_neg hxne, mul_zero]
        · have hkmem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩
          rw [← Finset.add_sum_erase _ _ hkmem]
          have hzero : ∑ x ∈ (Finset.univ.erase i).erase k,
              -1 * (if x = i then (-1 : ℚ) else if x = k then 1 else 0) = 0 := by
            refine Finset.sum_eq_zero fun x hx => ?_
            have hx1 := Finset.mem_erase.mp hx
            have hx2 := Finset.mem_erase.mp hx1.2
            rw [if_neg hx2.1, if_neg hx1.1, mul_zero]
          rw [hzero, add_zero, if_neg hk, if_pos rfl, mul_one, if_neg hk]
      rw [hrest]
      by_cases hk : k = i
      · subst hk; simp
      · rw [if_neg hk, if_neg (Ne.symm hk)]; ring
    · simp only [if_neg hi]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, one_mul, if_neg hi]
      have hzero : ∑ x ∈ Finset.univ.erase i,
          (if i = x then (1 : ℚ) else 0) * (if x = i₀ then -1 else if x = k then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [if_neg (Finset.mem_erase.mp hx).1.symm, zero_mul]
      rw [hzero, add_zero]
  have hdetE2 : E.det * E.det = 1 := by
    rw [← Matrix.det_mul, hEE, Matrix.det_one]
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap i₀.castSucc (Fin.last n)
  have hcol_sum : ∀ v : Fin (n + 1),
      ∑ r : Fin n, fullLap n w r.castSucc v = - fullLap n w (Fin.last n) v := by
    intro v
    have h := fullLap_sum_col n w v
    rw [Fin.sum_univ_castSucc] at h
    linarith
  have hrow_sum : ∀ u : Fin (n + 1),
      ∑ c : Fin n, fullLap n w u c.castSucc = - fullLap n w u (Fin.last n) := by
    intro u
    have h := fullLap_sum_row n w u
    rw [Fin.sum_univ_castSucc] at h
    linarith
  have hEM : E * redLap n w =
      Matrix.of (fun i j => fullLap n w (σ i.castSucc) j.castSucc) := by
    ext i j
    simp only [Matrix.mul_apply, redLap, Matrix.submatrix_apply, E, Matrix.of_apply]
    by_cases hi : i = i₀
    · rcases hi with rfl
      simp only [↓reduceIte, neg_one_mul, Finset.sum_neg_distrib, hcol_sum, neg_neg]
      have hσ : σ i.castSucc = Fin.last n := Equiv.swap_apply_left _ _
      rw [hσ]
    · simp only [if_neg hi]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, one_mul]
      have hzero : ∑ x ∈ Finset.univ.erase i, (if i = x then (1 : ℚ) else 0) * fullLap n w x.castSucc j.castSucc = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [if_neg (Finset.mem_erase.mp hx).1.symm, zero_mul]
      rw [hzero, add_zero]
      have hσ : σ i.castSucc = i.castSucc :=
        Equiv.swap_apply_of_ne_of_ne (fun h => hi (Fin.castSucc_inj.mp h)) (Fin.castSucc_ne_last i)
      rw [hσ]
  have hEME : E * redLap n w * E.transpose = redLap n (fun e => w (Sym2.map σ e)) := by
    rw [hEM]
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, redLap, Matrix.submatrix_apply,
      fullLap_perm, E, Matrix.of_apply]
    by_cases hj : j = i₀
    · rcases hj with rfl
      simp only [↓reduceIte, mul_neg, mul_one, Finset.sum_neg_distrib, hrow_sum, neg_neg]
      have hσ : σ j.castSucc = Fin.last n := Equiv.swap_apply_left _ _
      rw [hσ]
    · simp only [if_neg hj]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp only [↓reduceIte, mul_one]
      have hzero : ∑ x ∈ Finset.univ.erase j,
          fullLap n w (σ i.castSucc) x.castSucc * (if j = x then (1 : ℚ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [if_neg (Finset.mem_erase.mp hx).1.symm, mul_zero]
      rw [hzero, add_zero]
      have hσ : σ j.castSucc = j.castSucc :=
        Equiv.swap_apply_of_ne_of_ne (fun h => hj (Fin.castSucc_inj.mp h)) (Fin.castSucc_ne_last j)
      rw [hσ]
  calc (redLap n (fun e => w (Sym2.map σ e))).det
      = (E * redLap n w * E.transpose).det := by rw [hEME]
    _ = E.det * (redLap n w).det * E.det := by rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    _ = (E.det * E.det) * (redLap n w).det := by ring
    _ = (redLap n w).det := by rw [hdetE2, one_mul]

private lemma det_redLap_perm (n : ℕ) (w : Sym2 (Fin (n + 1)) → ℚ)
    (σ : Equiv.Perm (Fin (n + 1))) :
    (redLap n (fun e => w (Sym2.map σ e))).det = (redLap n w).det := by
  by_cases hfix : σ (Fin.last n) = Fin.last n
  · exact det_redLap_perm_fix_last n w σ hfix
  · have hlt : (σ (Fin.last n)).val < n :=
      Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (σ (Fin.last n)).isLt) (fun h => hfix (Fin.ext h))
    let i₀ : Fin n := ⟨(σ (Fin.last n)).val, hlt⟩
    have hi0 : i₀.castSucc = σ (Fin.last n) := Fin.ext rfl
    let sw : Equiv.Perm (Fin (n + 1)) := Equiv.swap i₀.castSucc (Fin.last n)
    let σ' : Equiv.Perm (Fin (n + 1)) := sw * σ
    have hfix' : σ' (Fin.last n) = Fin.last n := by
      simp only [σ', Equiv.Perm.mul_apply, ← hi0, sw, Equiv.swap_apply_left]
    have hcomp : ∀ e : Sym2 (Fin (n + 1)), Sym2.map σ e = Sym2.map sw (Sym2.map σ' e) := by
      intro e
      rw [Sym2.map_map]
      have hsw2 : (sw : Fin (n + 1) → Fin (n + 1)) ∘ σ' = σ := by
        ext x
        simp [σ', sw, Equiv.Perm.mul_apply]
      rw [hsw2]
    have h1 : (redLap n (fun e => w (Sym2.map σ e))).det =
        (redLap n (fun e => (fun e' => w (Sym2.map sw e')) (Sym2.map σ' e))).det := by
      congr 1; ext i j; simp [redLap, fullLap, hcomp]
    rw [h1, det_redLap_perm_fix_last n (fun e' => w (Sym2.map sw e')) σ' hfix', det_redLap_swap_last n w i₀]

private def mergeLast (n : ℕ) (x : Fin (n + 2)) : Fin (n + 1) :=
  if hx : x.val < n + 1 then ⟨x.val, hx⟩ else Fin.last n

private lemma mergeLast_castSucc (n : ℕ) (i : Fin (n + 1)) :
    mergeLast n i.castSucc = i := by
  dsimp [mergeLast]
  rw [if_pos i.isLt]

private lemma mergeLast_last (n : ℕ) :
    mergeLast n (Fin.last (n + 1)) = Fin.last n := by
  dsimp [mergeLast]
  rw [dif_neg (Nat.lt_irrefl (n + 1))]

private lemma mergeLast_eq_last_iff (n : ℕ) (x : Fin (n + 2)) :
    mergeLast n x = Fin.last n ↔ x = (Fin.last n).castSucc ∨ x = Fin.last (n + 1) := by
  dsimp [mergeLast]
  split_ifs with hx
  · constructor
    · intro h
      left
      exact Fin.ext (show x.val = n by simpa using congrArg Fin.val h)
    · rintro (rfl | rfl)
      · rfl
      · exact absurd hx (Nat.lt_irrefl _)
  · constructor
    · intro _
      right
      exact Fin.ext (by simp; omega)
    · intro _; rfl

private noncomputable def contractLast (n : ℕ) (w : Sym2 (Fin (n + 2)) → ℚ) :
    Sym2 (Fin (n + 1)) → ℚ := fun e' =>
  ∑ e ∈ Finset.univ.filter (fun e : Sym2 (Fin (n + 2)) => ¬ e.IsDiag ∧ Sym2.map (mergeLast n) e = e'),
    w e

private lemma contractLast_castSucc_castSucc (n : ℕ) (w : Sym2 (Fin (n + 2)) → ℚ)
    (i j : Fin n) (hij : i ≠ j) :
    contractLast n w s(i.castSucc, j.castSucc) = w s(i.castSucc.castSucc, j.castSucc.castSucc) := by
  classical
  dsimp [contractLast]
  have hfilt : Finset.univ.filter
      (fun e : Sym2 (Fin (n + 2)) => ¬ e.IsDiag ∧ Sym2.map (mergeLast n) e = s(i.castSucc, j.castSucc)) =
      {s(i.castSucc.castSucc, j.castSucc.castSucc)} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨_, heq⟩
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.map_mk, Sym2.eq_iff] at heq
        have hlt_eq : ∀ (x : Fin (n + 2)) (y : Fin n), mergeLast n x = y.castSucc → x = y.castSucc.castSucc := by
          intro x y hxy
          have hx : x.val < n + 1 := by
            by_contra hnx
            have hml : mergeLast n x = Fin.last n := by dsimp [mergeLast]; rw [dif_neg hnx]
            exact Fin.castSucc_ne_last y (hxy.symm.trans hml)
          have hval : x.val = y.val := by
            have := congrArg Fin.val hxy
            dsimp [mergeLast] at this
            rw [dif_pos hx] at this
            exact this
          exact Fin.ext hval
        rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [hlt_eq a i ha, hlt_eq b j hb]
        · rw [hlt_eq a j ha, hlt_eq b i hb, Sym2.eq_swap]
    · rintro rfl
      refine ⟨?_, ?_⟩
      · simp only [Sym2.isDiag_iff_proj_eq]
        exact fun h => hij (Fin.castSucc_inj.mp (Fin.castSucc_inj.mp h))
      · simp [Sym2.map_mk, mergeLast_castSucc]
  rw [hfilt, Finset.sum_singleton]

private lemma contractLast_castSucc_last (n : ℕ) (w : Sym2 (Fin (n + 2)) → ℚ) (i : Fin n) :
    contractLast n w s(i.castSucc, Fin.last n) =
      w s(i.castSucc.castSucc, (Fin.last n).castSucc) + w s(i.castSucc.castSucc, Fin.last (n + 1)) := by
  classical
  dsimp [contractLast]
  let e1 : Sym2 (Fin (n + 2)) := s(i.castSucc.castSucc, (Fin.last n).castSucc)
  let e2 : Sym2 (Fin (n + 2)) := s(i.castSucc.castSucc, Fin.last (n + 1))
  have hne : e1 ≠ e2 := by
    intro h
    dsimp [e1, e2] at h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Fin.castSucc_ne_last _ h2
    · have := congrArg Fin.val h1; simp at this; omega
  have hfilt : Finset.univ.filter
      (fun e : Sym2 (Fin (n + 2)) => ¬ e.IsDiag ∧ Sym2.map (mergeLast n) e = s(i.castSucc, Fin.last n)) =
      {e1, e2} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, heq⟩
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.map_mk, Sym2.eq_iff] at heq
        have hlt_eq : ∀ (x : Fin (n + 2)), mergeLast n x = i.castSucc → x = i.castSucc.castSucc := by
          intro x hx
          have hxlt : x.val < n + 1 := by
            by_contra hnx
            have hml : mergeLast n x = Fin.last n := by dsimp [mergeLast]; rw [dif_neg hnx]
            exact Fin.castSucc_ne_last i (hx.symm.trans hml)
          have hval : x.val = i.val := by
            have := congrArg Fin.val hx; dsimp [mergeLast] at this; rw [dif_pos hxlt] at this; exact this
          exact Fin.ext hval
        rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [hlt_eq a ha]
          rcases (mergeLast_eq_last_iff n b).mp hb with rfl | rfl
          · left; rfl
          · right; rfl
        · rw [hlt_eq b hb]
          rcases (mergeLast_eq_last_iff n a).mp ha with rfl | rfl
          · left; exact Sym2.eq_swap
          · right; exact Sym2.eq_swap
    · rintro (rfl | rfl)
      · refine ⟨?_, ?_⟩
        · simp only [e1, Sym2.isDiag_iff_proj_eq]
          intro h; exact Fin.castSucc_ne_last i (Fin.castSucc_inj.mp h)
        · simp [e1, Sym2.map_mk, mergeLast_castSucc]
      · refine ⟨?_, ?_⟩
        · simp only [e2, Sym2.isDiag_iff_proj_eq]
          intro h; exact Fin.castSucc_ne_last i.castSucc h
        · simp [e2, Sym2.map_mk, mergeLast_castSucc, mergeLast_last]
  rw [hfilt, Finset.sum_pair hne]

private lemma det_redLap_delete_contract_last (n : ℕ) (w : Sym2 (Fin (n + 2)) → ℚ) :
    let e₀ : Sym2 (Fin (n + 2)) := s((Fin.last n).castSucc, Fin.last (n + 1))
    let w₀ := Function.update w e₀ 0
    (redLap (n + 1) w).det = (redLap (n + 1) w₀).det + w e₀ * (redLap n (contractLast n w₀)).det := by
  classical
  intro e₀ w₀
  have hrow : redLap (n + 1) w =
      Matrix.updateRow (redLap (n + 1) w₀) (Fin.last n)
        (redLap (n + 1) w₀ (Fin.last n) + Pi.single (Fin.last n) (w e₀)) := by
    ext i j
    by_cases hi : i = Fin.last n
    · subst hi
      simp only [Matrix.updateRow_self, Pi.add_apply, redLap, Matrix.submatrix_apply, fullLap, Matrix.of_apply]
      by_cases hj : j = Fin.last n
      · subst hj
        simp only [↓reduceIte, Pi.single_eq_same]
        conv_lhs => rw [Fin.sum_univ_castSucc]
        conv_rhs => rw [Fin.sum_univ_castSucc]
        have hne_last : Fin.last (n + 1) ≠ (Fin.last n).castSucc := (Fin.castSucc_ne_last _).symm
        rw [if_neg hne_last, if_neg hne_last]
        have hw0_e0 : w₀ s((Fin.last n).castSucc, Fin.last (n + 1)) = 0 := by
          dsimp [w₀, e₀]; rw [Function.update_self]
        rw [hw0_e0, add_zero]
        have hsum_eq :
            ∑ k : Fin (n + 1), (if k.castSucc = (Fin.last n).castSucc then (0 : ℚ) else w s((Fin.last n).castSucc, k.castSucc)) =
            ∑ k : Fin (n + 1), (if k.castSucc = (Fin.last n).castSucc then (0 : ℚ) else w₀ s((Fin.last n).castSucc, k.castSucc)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : k.castSucc = (Fin.last n).castSucc
          · rw [if_pos hk, if_pos hk]
          · rw [if_neg hk, if_neg hk]
            have hne_e0 : s((Fin.last n).castSucc, k.castSucc) ≠ e₀ := by
              intro h; dsimp [e₀] at h; rw [Sym2.eq_iff] at h
              rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact Fin.castSucc_ne_last k h2
              · exact Fin.castSucc_ne_last (Fin.last n) h1
            dsimp [w₀]; rw [Function.update_of_ne hne_e0]
        rw [hsum_eq]
      · have hj' : (Fin.last n).castSucc ≠ j.castSucc := fun h => hj (Fin.castSucc_inj.mp h).symm
        simp only [if_neg hj', Pi.single_eq_of_ne hj, add_zero]
        have hne_e0 : s((Fin.last n).castSucc, j.castSucc) ≠ e₀ := by
          intro h; dsimp [e₀] at h; rw [Sym2.eq_iff] at h
          rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Fin.castSucc_ne_last j h2
          · exact Fin.castSucc_ne_last (Fin.last n) h1
        dsimp [w₀]; rw [Function.update_of_ne hne_e0]
    · simp only [Matrix.updateRow_ne hi, redLap, Matrix.submatrix_apply, fullLap, Matrix.of_apply]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k = i.castSucc
        · rw [if_pos hk, if_pos hk]
        · rw [if_neg hk, if_neg hk]
          have hne_e0 : s(i.castSucc, k) ≠ e₀ := by
            intro h; dsimp [e₀] at h; rw [Sym2.eq_iff] at h
            rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hi (Fin.castSucc_inj.mp h1)
            · exact Fin.castSucc_ne_last i h1
          dsimp [w₀]; rw [Function.update_of_ne hne_e0]
      · have hij' : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_inj.mp h)
        simp only [if_neg hij']
        have hne_e0 : s(i.castSucc, j.castSucc) ≠ e₀ := by
          intro h; dsimp [e₀] at h; rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hi (Fin.castSucc_inj.mp h1)
          · exact Fin.castSucc_ne_last i h1
        dsimp [w₀]; rw [Function.update_of_ne hne_e0]
  rw [hrow, Matrix.det_updateRow_add, Matrix.updateRow_eq_self]
  congr 1
  rw [Matrix.det_succ_row _ (Fin.last n)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last n))]
  have hzero : ∑ j ∈ Finset.univ.erase (Fin.last n),
      (-1 : ℚ) ^ ((Fin.last n : Fin (n + 1)) + j : ℕ) *
        Matrix.updateRow (redLap (n + 1) w₀) (Fin.last n) (Pi.single (Fin.last n) (w e₀)) (Fin.last n) j *
        ((Matrix.updateRow (redLap (n + 1) w₀) (Fin.last n) (Pi.single (Fin.last n) (w e₀))).submatrix
          (Fin.last n).succAbove j.succAbove).det = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjne : j ≠ Fin.last n := (Finset.mem_erase.mp hj).1
    simp [Matrix.updateRow_self, Pi.single_eq_of_ne hjne]
  rw [hzero, add_zero]
  have hsign : (-1 : ℚ) ^ ((Fin.last n : Fin (n + 1)) + (Fin.last n : Fin (n + 1)) : ℕ) = 1 := by
    have heven : Even ((Fin.last n : Fin (n + 1)).val + (Fin.last n : Fin (n + 1)).val) := ⟨n, by simp⟩
    exact heven.neg_one_pow
  rw [hsign, one_mul, Matrix.updateRow_self, Pi.single_eq_same]
  congr 1
  have hsub : (Matrix.updateRow (redLap (n + 1) w₀) (Fin.last n) (Pi.single (Fin.last n) (w e₀))).submatrix
      (Fin.last n).succAbove (Fin.last n).succAbove = redLap n (contractLast n w₀) := by
    ext i j
    simp only [Matrix.submatrix_apply, Fin.succAbove_last]
    rw [Matrix.updateRow_ne (Fin.castSucc_ne_last i)]
    simp only [redLap, Matrix.submatrix_apply, fullLap, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hne1 : (Fin.last n).castSucc ≠ i.castSucc.castSucc :=
        fun h => Fin.castSucc_ne_last i (Fin.castSucc_inj.mp h).symm
      have hne2 : Fin.last (n + 1) ≠ i.castSucc.castSucc :=
        fun h => Fin.castSucc_ne_last i.castSucc h.symm
      have hne3 : Fin.last n ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
      rw [if_neg hne1, if_neg hne2, if_neg hne3, contractLast_castSucc_last]
      rw [add_assoc]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hki : k = i
      · subst hki; simp
      · have h1 : k.castSucc.castSucc ≠ i.castSucc.castSucc := fun h => hki (Fin.castSucc_inj.mp (Fin.castSucc_inj.mp h))
        have h2 : k.castSucc ≠ i.castSucc := fun h => hki (Fin.castSucc_inj.mp h)
        rw [if_neg h1, if_neg h2, contractLast_castSucc_castSucc n w₀ i k (Ne.symm hki)]
    · have hij' : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_inj.mp h)
      have hij'' : i.castSucc.castSucc ≠ j.castSucc.castSucc := fun h => hij' (Fin.castSucc_inj.mp h)
      rw [if_neg hij'', if_neg hij', contractLast_castSucc_castSucc n w₀ i j hij]
  rw [hsub]

private noncomputable def treeFinsets (m : ℕ) : Finset (Finset (Sym2 (Fin m))) :=
  letI := Classical.decPred (fun T : Finset (Sym2 (Fin m)) =>
    (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin m)))).IsTree ∧ ∀ e ∈ T, ¬ e.IsDiag)
  Finset.univ.filter (fun T =>
    (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin m)))).IsTree ∧ ∀ e ∈ T, ¬ e.IsDiag)

private noncomputable def treeSum (n : ℕ) (w : Sym2 (Fin (n + 1)) → ℚ) : ℚ :=
  ∑ T ∈ treeFinsets (n + 1), ∏ e ∈ T, w e

private lemma isTree_fromEdgeSet_image_perm {m : ℕ} (σ : Equiv.Perm (Fin m))
    (T : Finset (Sym2 (Fin m))) :
    (SimpleGraph.fromEdgeSet ((T.image (Sym2.map σ) : Finset (Sym2 (Fin m))) : Set (Sym2 (Fin m)))).IsTree ↔
    (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin m)))).IsTree := by
  have hiso : SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin m))) ≃g
      SimpleGraph.fromEdgeSet ((T.image (Sym2.map σ) : Finset (Sym2 (Fin m))) : Set (Sym2 (Fin m))) :=
    { toEquiv := σ
      map_rel_iff' := by
        intro a b
        simp only [SimpleGraph.fromEdgeSet_adj, Finset.coe_image, Set.mem_image, Finset.mem_coe]
        constructor
        · rintro ⟨⟨e, he, heq⟩, hne⟩
          have he' : e = s(a, b) := Sym2.map.injective σ.injective (by simpa [Sym2.map_mk] using heq)
          subst he'
          exact ⟨he, fun h => hne (congrArg σ h)⟩
        · rintro ⟨hab, hne⟩
          exact ⟨⟨s(a, b), hab, rfl⟩, σ.injective.ne hne⟩ }
  constructor
  · intro h
    haveI : Nonempty (Fin m) := h.connected.nonempty
    refine ⟨⟨fun a b => ?_⟩, fun a c hc => h.isAcyclic (c.map hiso.toHom) (hc.map hiso.injective)⟩
    obtain ⟨wk⟩ := h.connected (hiso a) (hiso b)
    simpa using (wk.map hiso.symm.toHom).reachable
  · intro h
    haveI : Nonempty (Fin m) := h.connected.nonempty
    refine ⟨⟨fun a b => ?_⟩, fun a c hc => h.isAcyclic (c.map hiso.symm.toHom) (hc.map hiso.symm.injective)⟩
    obtain ⟨wk⟩ := h.connected (hiso.symm a) (hiso.symm b)
    simpa using (wk.map hiso.toHom).reachable

private lemma treeSum_perm (n : ℕ) (w : Sym2 (Fin (n + 1)) → ℚ)
    (σ : Equiv.Perm (Fin (n + 1))) :
    treeSum n (fun e => w (Sym2.map σ e)) = treeSum n w := by
  classical
  dsimp [treeSum]
  refine Finset.sum_nbij (fun T => T.image (Sym2.map σ)) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [treeFinsets, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
    refine ⟨(isTree_fromEdgeSet_image_perm σ T).mpr hT.1, ?_⟩
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    induction e' using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by simpa [Sym2.isDiag_iff_proj_eq] using hT.2 s(a, b) he'
      simpa [Sym2.map_mk, Sym2.isDiag_iff_proj_eq] using σ.injective.ne hab
  · intro T₁ _ T₂ _ heq
    dsimp only at heq
    ext e
    constructor
    · intro h
      have hmem : Sym2.map σ e ∈ T₂.image (Sym2.map σ) := heq ▸ Finset.mem_image_of_mem _ h
      obtain ⟨e', he', he'eq⟩ := Finset.mem_image.mp hmem
      exact (Sym2.map.injective σ.injective he'eq) ▸ he'
    · intro h
      have hmem : Sym2.map σ e ∈ T₁.image (Sym2.map σ) := heq.symm ▸ Finset.mem_image_of_mem _ h
      obtain ⟨e', he', he'eq⟩ := Finset.mem_image.mp hmem
      exact (Sym2.map.injective σ.injective he'eq) ▸ he'
  · intro T' hT'
    refine ⟨T'.image (Sym2.map σ.symm), ?_, ?_⟩
    · simp only [Finset.mem_coe, treeFinsets, Finset.mem_filter, Finset.mem_univ, true_and] at hT' ⊢
      refine ⟨(isTree_fromEdgeSet_image_perm σ.symm T').mpr hT'.1, ?_⟩
      intro e he
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
      induction e' using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by simpa [Sym2.isDiag_iff_proj_eq] using hT'.2 s(a, b) he'
        simpa [Sym2.map_mk, Sym2.isDiag_iff_proj_eq] using σ.symm.injective.ne hab
    · ext e
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨e', he', rfl⟩, rfl⟩
        simpa [Sym2.map_map] using he'
      · intro he
        refine ⟨Sym2.map σ.symm e, ⟨e, he, rfl⟩, ?_⟩
        simp [Sym2.map_map]
  · intro T _
    rw [Finset.prod_image]
    intro e₁ _ e₂ _ h
    exact Sym2.map.injective σ.injective h

private lemma walk_map_reachable_k {V W : Type*} {G : SimpleGraph V} {M : SimpleGraph W}
    (f : V → W) (hf : ∀ a b : V, G.Adj a b → f a = f b ∨ M.Adj (f a) (f b))
    {x y : V} (wk : G.Walk x y) : M.Reachable (f x) (f y) := by
  induction wk with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab _ ih =>
    rcases hf a b hab with heq | hadj
    · rw [heq]; exact ih
    · exact hadj.reachable.trans ih

private lemma fiber_reachable_last (n : ℕ) (F : Finset (Sym2 (Fin (n + 2)))) {a b : Fin (n + 2)}
    (h : mergeLast n a = mergeLast n b) :
    (SimpleGraph.fromEdgeSet ((insert s((Fin.last n).castSucc, Fin.last (n + 1)) F : Finset _) : Set _)).Reachable a b := by
  by_cases hlast : mergeLast n a = Fin.last n
  · have ha := (mergeLast_eq_last_iff n a).mp hlast
    have hb := (mergeLast_eq_last_iff n b).mp (h.symm.trans hlast)
    have hadj : (SimpleGraph.fromEdgeSet
        ((insert s((Fin.last n).castSucc, Fin.last (n + 1)) F : Finset _) : Set _)).Adj
        (Fin.last n).castSucc (Fin.last (n + 1)) := by
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨Finset.mem_coe.mpr (Finset.mem_insert_self _ _), Fin.castSucc_ne_last _⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact hadj.reachable
    · exact hadj.symm.reachable
    · exact SimpleGraph.Reachable.refl _
  · have ha : a.val < n + 1 := by
      by_contra hna; exact hlast (by dsimp [mergeLast]; rw [dif_neg hna])
    have hb : b.val < n + 1 := by
      by_contra hnb; exact hlast (h.trans (by dsimp [mergeLast]; rw [dif_neg hnb]))
    have heq : a = b := by
      apply Fin.ext
      have := congrArg Fin.val h; dsimp [mergeLast] at this; rw [dif_pos ha, dif_pos hb] at this; exact this
    subst heq
    exact SimpleGraph.Reachable.refl _

private lemma mergeLast_connected_iff (n : ℕ) (F : Finset (Sym2 (Fin (n + 2))))
    (hF_nd : ∀ e ∈ F, ¬ e.IsDiag) :
    (SimpleGraph.fromEdgeSet ((insert s((Fin.last n).castSucc, Fin.last (n + 1)) F : Finset (Sym2 (Fin (n + 2)))) : Set (Sym2 (Fin (n + 2))))).Connected ↔
    (SimpleGraph.fromEdgeSet ((F.image (Sym2.map (mergeLast n)) : Finset (Sym2 (Fin (n + 1)))) : Set (Sym2 (Fin (n + 1))))).Connected := by
  constructor
  · intro hconn
    haveI : Nonempty (Fin (n + 1)) := ⟨Fin.last n⟩
    refine ⟨fun x y => ?_⟩
    obtain ⟨wk⟩ := hconn x.castSucc y.castSucc
    have hr := walk_map_reachable_k
      (M := SimpleGraph.fromEdgeSet ((F.image (Sym2.map (mergeLast n)) : Finset _) : Set _))
      (mergeLast n) (fun a b hab => by
        rw [SimpleGraph.fromEdgeSet_adj] at hab
        have hmem := Finset.mem_coe.mp hab.1
        rcases Finset.mem_insert.mp hmem with heq | hFmem
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl (by rw [mergeLast_castSucc, mergeLast_last])
          · exact Or.inl (by rw [mergeLast_last, mergeLast_castSucc])
        · by_cases hsame : mergeLast n a = mergeLast n b
          · exact Or.inl hsame
          · right
            rw [SimpleGraph.fromEdgeSet_adj]
            exact ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hFmem), hsame⟩) wk
    simpa [mergeLast_castSucc] using hr
  · intro hconn
    haveI : Nonempty (Fin (n + 2)) := ⟨Fin.last (n + 1)⟩
    refine ⟨fun a b => ?_⟩
    obtain ⟨wk⟩ := hconn (mergeLast n a) (mergeLast n b)
    have hlift : ∀ {x y : Fin (n + 1)},
        (SimpleGraph.fromEdgeSet ((F.image (Sym2.map (mergeLast n)) : Finset _) : Set _)).Walk x y →
        ∀ a' b' : Fin (n + 2), mergeLast n a' = x → mergeLast n b' = y →
          (SimpleGraph.fromEdgeSet
            ((insert s((Fin.last n).castSucc, Fin.last (n + 1)) F : Finset _) : Set _)).Reachable a' b' := by
      intro x y wk'
      induction wk' with
      | nil =>
        intro a' b' ha' hb'
        exact fiber_reachable_last n F (ha'.trans hb'.symm)
      | @cons x y z hxy _ ih =>
        intro a' b' ha' hb'
        rw [SimpleGraph.fromEdgeSet_adj] at hxy
        obtain ⟨e, heF, he_eq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxy.1)
        induction e using Sym2.ind with
        | _ c d =>
          have hcd_ne : c ≠ d := by simpa [Sym2.isDiag_iff_proj_eq] using hF_nd s(c, d) heF
          have hcd_adj : (SimpleGraph.fromEdgeSet
              ((insert s((Fin.last n).castSucc, Fin.last (n + 1)) F : Finset _) : Set _)).Adj c d := by
            rw [SimpleGraph.fromEdgeSet_adj]
            exact ⟨Finset.mem_coe.mpr (Finset.mem_insert_of_mem heF), hcd_ne⟩
          simp only [Sym2.map_mk, Sym2.eq_iff] at he_eq
          rcases he_eq with ⟨hc, hd⟩ | ⟨hc, hd⟩
          · exact (fiber_reachable_last n F (ha'.trans hc.symm)).trans
              (hcd_adj.reachable.trans (ih d b' hd hb'))
          · exact (fiber_reachable_last n F (ha'.trans hd.symm)).trans
              (hcd_adj.symm.reachable.trans (ih c b' hc hb'))
    exact hlift wk a b rfl rfl

private lemma mergeLast_isTree_iff (n : ℕ) (F : Finset (Sym2 (Fin (n + 2))))
    (hF_nd : ∀ e ∈ F, ¬ e.IsDiag)
    (hnot_e0 : s((Fin.last n).castSucc, Fin.last (n + 1)) ∉ F) :
    (SimpleGraph.fromEdgeSet ((insert s((Fin.last n).castSucc, Fin.last (n + 1)) F : Finset (Sym2 (Fin (n + 2)))) : Set (Sym2 (Fin (n + 2))))).IsTree ↔
    (SimpleGraph.fromEdgeSet ((F.image (Sym2.map (mergeLast n)) : Finset (Sym2 (Fin (n + 1)))) : Set (Sym2 (Fin (n + 1))))).IsTree ∧
      (∀ e ∈ F, ¬ (Sym2.map (mergeLast n) e).IsDiag) ∧
      (F.image (Sym2.map (mergeLast n))).card = F.card := by
  classical
  haveI : Nonempty (Fin (n + 1)) := ⟨Fin.last n⟩
  haveI : Nonempty (Fin (n + 2)) := ⟨Fin.last (n + 1)⟩
  let e₀ : Sym2 (Fin (n + 2)) := s((Fin.last n).castSucc, Fin.last (n + 1))
  have hno_diag_img : ∀ e ∈ F, ¬ (Sym2.map (mergeLast n) e).IsDiag := by
    intro e he hdiag
    induction e using Sym2.ind with
    | _ a b =>
      have hab_ne : a ≠ b := by simpa [Sym2.isDiag_iff_proj_eq] using hF_nd s(a, b) he
      have hab_ml : mergeLast n a = mergeLast n b := by simpa [Sym2.map_mk, Sym2.isDiag_iff_proj_eq] using hdiag
      by_cases hlast : mergeLast n a = Fin.last n
      · have ha := (mergeLast_eq_last_iff n a).mp hlast
        have hb := (mergeLast_eq_last_iff n b).mp (hab_ml.symm.trans hlast)
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact hab_ne rfl
        · exact hnot_e0 he
        · exact hnot_e0 (Sym2.eq_swap ▸ he)
        · exact hab_ne rfl
      · have ha : a.val < n + 1 := by by_contra hna; exact hlast (by dsimp [mergeLast]; rw [dif_neg hna])
        have hb : b.val < n + 1 := by by_contra hnb; exact hlast (hab_ml.trans (by dsimp [mergeLast]; rw [dif_neg hnb]))
        apply hab_ne; apply Fin.ext
        have := congrArg Fin.val hab_ml; dsimp [mergeLast] at this; rw [dif_pos ha, dif_pos hb] at this; exact this
  have hedge1 : (SimpleGraph.fromEdgeSet ((insert e₀ F : Finset (Sym2 (Fin (n + 2)))) : Set (Sym2 (Fin (n + 2))))).edgeSet = (insert e₀ F : Finset (Sym2 (Fin (n + 2)))) := by
    ext e
    simp only [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    rcases Finset.mem_insert.mp h with rfl | hFmem
    · simp [e₀, Fin.castSucc_ne_last]
    · exact hF_nd e hFmem
  have hedge2 : (SimpleGraph.fromEdgeSet ((F.image (Sym2.map (mergeLast n)) : Finset (Sym2 (Fin (n + 1)))) : Set (Sym2 (Fin (n + 1))))).edgeSet =
      (F.image (Sym2.map (mergeLast n)) : Finset (Sym2 (Fin (n + 1)))) := by
    ext e
    simp only [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp h
    exact hno_diag_img e' he'
  rw [SimpleGraph.isTree_iff_connected_and_card, SimpleGraph.isTree_iff_connected_and_card]
  have hc1 : Nat.card (SimpleGraph.fromEdgeSet ((insert e₀ F : Finset (Sym2 (Fin (n + 2)))) : Set (Sym2 (Fin (n + 2))))).edgeSet = F.card + 1 := by
    rw [hedge1, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_insert_of_notMem hnot_e0]
  have hc2 : Nat.card (SimpleGraph.fromEdgeSet ((F.image (Sym2.map (mergeLast n)) : Finset (Sym2 (Fin (n + 1)))) : Set (Sym2 (Fin (n + 1))))).edgeSet =
      (F.image (Sym2.map (mergeLast n))).card := by
    rw [hedge2, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [hc1, hc2, Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [mergeLast_connected_iff n F hF_nd]
  constructor
  · rintro ⟨hconn, hcard⟩
    have hFcard : F.card = n := by omega
    have himg_le : (F.image (Sym2.map (mergeLast n))).card ≤ F.card := Finset.card_image_le
    -- Connected graph on Fin (n+1) has at least n edges!
    have himg_ge : n ≤ (F.image (Sym2.map (mergeLast n))).card := by
      have hgt := hconn.exists_isTree_le
      obtain ⟨T₀, hT0_le, hT0_tree⟩ := hgt
      have hT0_card := (SimpleGraph.isTree_iff_connected_and_card.mp hT0_tree).2
      rw [Nat.card_eq_fintype_card (α := Fin (n + 1)), Fintype.card_fin] at hT0_card
      have hsub : T₀.edgeSet ⊆ (F.image (Sym2.map (mergeLast n)) : Set _) := by
        rw [← hedge2]
        exact SimpleGraph.edgeSet_mono hT0_le
      have hle : Nat.card T₀.edgeSet ≤ (F.image (Sym2.map (mergeLast n))).card := by
        rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard hsub (Set.toFinite _)
      omega
    refine ⟨⟨hconn, by omega⟩, hno_diag_img, by omega⟩
  · rintro ⟨⟨hconn, hcard⟩, _, hceq⟩
    exact ⟨hconn, by omega⟩

private lemma treeSum_delete_contract_last (n : ℕ) (w : Sym2 (Fin (n + 2)) → ℚ) :
    let e₀ : Sym2 (Fin (n + 2)) := s((Fin.last n).castSucc, Fin.last (n + 1))
    let w₀ := Function.update w e₀ 0
    treeSum (n + 1) w = treeSum (n + 1) w₀ + w e₀ * treeSum n (contractLast n w₀) := by
  classical
  intro e₀ w₀
  dsimp [treeSum]
  -- Split treeFinsets (n+2) into e₀ ∉ T and e₀ ∈ T
  let S_out := (treeFinsets (n + 2)).filter (fun T => e₀ ∉ T)
  let S_in := (treeFinsets (n + 2)).filter (fun T => e₀ ∈ T)
  have hsplit : ∑ T ∈ treeFinsets (n + 2), ∏ e ∈ T, w e =
      (∑ T ∈ S_out, ∏ e ∈ T, w e) + (∑ T ∈ S_in, ∏ e ∈ T, w e) := by
    rw [← Finset.sum_filter_add_sum_filter_not (treeFinsets (n + 2)) (fun T => e₀ ∉ T)]
    congr 2
    ext T; simp [S_in]
  rw [hsplit]
  have hout : ∑ T ∈ S_out, ∏ e ∈ T, w e = ∑ T ∈ treeFinsets (n + 2), ∏ e ∈ T, w₀ e := by
    have hzero : ∑ T ∈ S_in, ∏ e ∈ T, w₀ e = 0 := by
      refine Finset.sum_eq_zero fun T hT => ?_
      have he0 : e₀ ∈ T := (Finset.mem_filter.mp hT).2
      exact Finset.prod_eq_zero he0 (by dsimp [w₀]; rw [Function.update_self])
    rw [← Finset.sum_filter_add_sum_filter_not (treeFinsets (n + 2)) (fun T => e₀ ∉ T)]
    have h2 : (treeFinsets (n + 2)).filter (fun T => ¬ e₀ ∉ T) = S_in := by ext T; simp [S_in]
    rw [h2, hzero, add_zero]
    refine Finset.sum_congr rfl fun T hT => Finset.prod_congr rfl fun e he => ?_
    have hne : e ≠ e₀ := fun h => (Finset.mem_filter.mp hT).2 (h ▸ he)
    dsimp [w₀]; rw [Function.update_of_ne hne]
  rw [hout]
  congr 1
  -- Group S_in by T' = (T.erase e₀).image (Sym2.map (mergeLast n)) ∈ treeFinsets (n + 1)
  have hmap_mem : ∀ T ∈ S_in, (T.erase e₀).image (Sym2.map (mergeLast n)) ∈ treeFinsets (n + 1) := by
    intro T hT
    obtain ⟨hTtree, he0T⟩ := Finset.mem_filter.mp hT
    simp only [treeFinsets, Finset.mem_filter, Finset.mem_univ, true_and] at hTtree ⊢
    have hF_nd : ∀ e ∈ T.erase e₀, ¬ e.IsDiag := fun e he => hTtree.2 e (Finset.mem_of_mem_erase he)
    have hT_eq : insert e₀ (T.erase e₀) = T := Finset.insert_erase he0T
    have htr := (mergeLast_isTree_iff n (T.erase e₀) hF_nd (Finset.notMem_erase e₀ T)).mp (hT_eq.symm ▸ hTtree.1)
    refine ⟨htr.1, fun e' he' => ?_⟩
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
    exact htr.2.1 e he
  rw [← Finset.sum_fiberwise_of_maps_to hmap_mem, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T' hT' => ?_
  -- Fiber over T' ∈ treeFinsets (n+1) is in bijection with Pi (e' : T') (preimg e')
  let preimg : Sym2 (Fin (n + 1)) → Finset (Sym2 (Fin (n + 2))) := fun e' =>
    Finset.univ.filter (fun e : Sym2 (Fin (n + 2)) => ¬ e.IsDiag ∧ Sym2.map (mergeLast n) e = e')
  have hprod_expand : ∏ e' ∈ T', contractLast n w₀ e' =
      ∑ g ∈ Fintype.piFinset (fun e' : T' => preimg e'.1), ∏ e' : T', w₀ (g e') := by
    have h1 : ∏ e' ∈ T', contractLast n w₀ e' = ∏ e' : T', ∑ e : preimg e'.1, w₀ e.1 := by
      rw [← Finset.prod_coe_sort T']
      refine Finset.prod_congr rfl fun e' _ => ?_
      dsimp [contractLast, preimg]
      exact (Finset.sum_coe_sort (preimg e'.1) w₀).symm
    rw [h1, Fintype.prod_sum]
    refine Finset.sum_nbij (fun f => fun e' : T' => (f e').1) ?_ ?_ ?_ ?_
    · intro f _
      exact Fintype.mem_piFinset.mpr fun e' => (f e').2
    · intro f₁ _ f₂ _ h
      funext e'
      exact Subtype.ext (congrFun h e')
    · intro g hg
      have hg' := Fintype.mem_piFinset.mp hg
      exact ⟨fun e' => ⟨g e', hg' e'⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  rw [hprod_expand, Finset.mul_sum]
  have hT'_prop : (SimpleGraph.fromEdgeSet (T' : Set (Sym2 (Fin (n + 1))))).IsTree ∧ ∀ e' ∈ T', ¬ e'.IsDiag := by
    simpa only [treeFinsets, Finset.mem_filter, Finset.mem_univ, true_and] using hT'
  have hT'_nd : ∀ e' ∈ T', ¬ e'.IsDiag := hT'_prop.2
  have hT'_tree : (SimpleGraph.fromEdgeSet (T' : Set (Sym2 (Fin (n + 1))))).IsTree := hT'_prop.1
  -- Bijection between PiFinset and fiber of S_in over T'
  symm
  refine Finset.sum_nbij
    (fun g : (e' : T') → Sym2 (Fin (n + 2)) =>
      insert e₀ (Finset.univ.image (fun e' : T' => g e'))) ?_ ?_ ?_ ?_
  · intro g hg
    have hg' := Fintype.mem_piFinset.mp hg
    let F : Finset (Sym2 (Fin (n + 2))) := Finset.univ.image (fun e' : T' => g e')
    have hg_inj : Function.Injective g := by
      intro x y hxy
      have hx := (Finset.mem_filter.mp (hg' x)).2.2
      have hy := (Finset.mem_filter.mp (hg' y)).2.2
      exact Subtype.ext (hx.symm.trans (by rw [hxy]; exact hy))
    have hF_nd : ∀ e ∈ F, ¬ e.IsDiag := by
      intro e he
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
      exact (Finset.mem_filter.mp (hg' x)).2.1
    have hF_not_e0 : e₀ ∉ F := by
      intro hc
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hc
      have hml := (Finset.mem_filter.mp (hg' x)).2.2
      have he0_diag : (Sym2.map (mergeLast n) e₀).IsDiag := by
        simp [e₀, Sym2.map_mk, mergeLast_castSucc, mergeLast_last]
      rw [hx] at hml
      exact hT'_nd x.1 x.2 (hml ▸ he0_diag)
    have hF_img : F.image (Sym2.map (mergeLast n)) = T' := by
      ext e'
      simp only [F, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        rw [(Finset.mem_filter.mp (hg' x)).2.2]
        exact x.2
      · intro he'
        exact ⟨g ⟨e', he'⟩, ⟨⟨e', he'⟩, rfl⟩, (Finset.mem_filter.mp (hg' ⟨e', he'⟩)).2.2⟩
    have hF_card : F.card = T'.card := by
      dsimp [F]
      rw [Finset.card_image_of_injective _ hg_inj, Finset.card_attach]
    have htree_ins : (SimpleGraph.fromEdgeSet ((insert e₀ F : Finset (Sym2 (Fin (n + 2)))) : Set (Sym2 (Fin (n + 2))))).IsTree := by
      rw [mergeLast_isTree_iff n F hF_nd hF_not_e0, hF_img, hF_card]
      refine ⟨hT'_tree, fun e he => ?_, rfl⟩
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
      rw [(Finset.mem_filter.mp (hg' x)).2.2]
      exact hT'_nd x.1 x.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, Finset.mem_insert_self e₀ F⟩, ?_⟩
    · simp only [treeFinsets, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨htree_ins, fun e he => ?_⟩
      rcases Finset.mem_insert.mp he with rfl | hmem
      · simp [e₀, Fin.castSucc_ne_last]
      · exact hF_nd e hmem
    · rw [Finset.erase_insert hF_not_e0, hF_img]
  · intro g₁ hg₁ g₂ hg₂ heq
    have hg1' := Fintype.mem_piFinset.mp hg₁
    have hg2' := Fintype.mem_piFinset.mp hg₂
    have hnot1 : e₀ ∉ Finset.univ.image (fun e' : T' => g₁ e') := by
      intro hc; obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hc
      have hml := (Finset.mem_filter.mp (hg1' x)).2.2
      rw [hx] at hml
      exact hT'_nd x.1 x.2 (hml ▸ (by simp [e₀, Sym2.map_mk, mergeLast_castSucc, mergeLast_last]))
    have hnot2 : e₀ ∉ Finset.univ.image (fun e' : T' => g₂ e') := by
      intro hc; obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hc
      have hml := (Finset.mem_filter.mp (hg2' x)).2.2
      rw [hx] at hml
      exact hT'_nd x.1 x.2 (hml ▸ (by simp [e₀, Sym2.map_mk, mergeLast_castSucc, mergeLast_last]))
    have himg_eq : Finset.univ.image (fun e' : T' => g₁ e') = Finset.univ.image (fun e' : T' => g₂ e') := by
      have := congrArg (fun S => S.erase e₀) heq
      rwa [Finset.erase_insert hnot1, Finset.erase_insert hnot2] at this
    funext x
    have hmem : g₁ x ∈ Finset.univ.image (fun e' : T' => g₂ e') :=
      himg_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x)
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hmem
    have hxy : x = y := by
      have hx_ml := (Finset.mem_filter.mp (hg1' x)).2.2
      have hy_ml := (Finset.mem_filter.mp (hg2' y)).2.2
      exact Subtype.ext (hx_ml.symm.trans (by rw [← hy]; exact hy_ml))
    subst hxy
    exact hy.symm
  · intro T hT
    obtain ⟨hTin, hTimg⟩ := Finset.mem_filter.mp hT
    obtain ⟨hTtree, he0T⟩ := Finset.mem_filter.mp hTin
    simp only [treeFinsets, Finset.mem_filter, Finset.mem_univ, true_and] at hTtree
    let F := T.erase e₀
    have hF_nd : ∀ e ∈ F, ¬ e.IsDiag := fun e he => hTtree.2 e (Finset.mem_of_mem_erase he)
    have hT_eq : insert e₀ F = T := Finset.insert_erase he0T
    have htr := (mergeLast_isTree_iff n F hF_nd (Finset.notMem_erase e₀ T)).mp (hT_eq.symm ▸ hTtree.1)
    have hF_inj : Set.InjOn (Sym2.map (mergeLast n)) (F : Set _) :=
      Finset.injOn_of_card_image_eq htr.2.2
    have hex : ∀ x : T', ∃ e ∈ F, Sym2.map (mergeLast n) e = x.1 := fun x =>
      Finset.mem_image.mp (hTimg.symm ▸ x.2)
    choose g hgF hgml using hex
    refine ⟨g, Fintype.mem_piFinset.mpr fun x => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hF_nd (g x) (hgF x), hgml x⟩, ?_⟩
    have himgF : Finset.univ.image g = F := by
      ext e
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, rfl⟩; exact hgF x
      · intro heF
        have hmemT' : Sym2.map (mergeLast n) e ∈ T' := hTimg ▸ Finset.mem_image_of_mem _ heF
        refine ⟨⟨Sym2.map (mergeLast n) e, hmemT'⟩, ?_⟩
        exact hF_inj (hgF _) heF (hgml _)
    dsimp only
    rw [himgF, hT_eq]
  · intro g hg
    have hg' := Fintype.mem_piFinset.mp hg
    have hg_inj : Function.Injective g := by
      intro x y hxy
      exact Subtype.ext ((Finset.mem_filter.mp (hg' x)).2.2.symm.trans
        (by rw [hxy]; exact (Finset.mem_filter.mp (hg' y)).2.2))
    have hnot : e₀ ∉ Finset.univ.image (fun e' : T' => g e') := by
      intro hc; obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hc
      have hml := (Finset.mem_filter.mp (hg' x)).2.2
      rw [hx] at hml
      exact hT'_nd x.1 x.2 (hml ▸ (by simp [e₀, Sym2.map_mk, mergeLast_castSucc, mergeLast_last]))
    rw [Finset.prod_insert hnot, Finset.prod_image (fun x _ y _ h => hg_inj h)]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    have hne : g x ≠ e₀ := fun h => hnot (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x))
    dsimp [w₀]; rw [Function.update_of_ne hne]

private lemma kirchhoff_weighted :
    ∀ (n : ℕ) (w : Sym2 (Fin (n + 1)) → ℚ), (redLap n w).det = treeSum n w := by
  intro n
  induction n with
  | zero =>
    intro w
    rw [Matrix.det_isEmpty]
    dsimp [treeSum]
    have htf : treeFinsets 1 = {∅} := by
      classical
      ext T
      simp only [treeFinsets, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hnd⟩
        ext e
        simp only [Finset.notMem_empty, iff_false]
        intro he
        induction e using Sym2.ind with
        | _ a b =>
          have hab : a = b := Subsingleton.elim a b
          exact hnd s(a, b) he (by simp [hab])
      · rintro rfl
        refine ⟨?_, by simp⟩
        rw [SimpleGraph.isTree_iff_connected_and_card]
        constructor
        · refine ⟨fun a b => ?_⟩
          rw [Subsingleton.elim a b]
        · simp
    rw [htf, Finset.sum_singleton, Finset.prod_empty]
  | succ n ih =>
    -- Induction on the number of non-diagonal edges with nonzero weight
    intro w
    let supp : (Sym2 (Fin (n + 2)) → ℚ) → Finset (Sym2 (Fin (n + 2))) := fun w' =>
      Finset.univ.filter (fun e => ¬ e.IsDiag ∧ w' e ≠ 0)
    have hstrong : ∀ (m : ℕ) (w' : Sym2 (Fin (n + 2)) → ℚ),
        (supp w').card = m → (redLap (n + 1) w').det = treeSum (n + 1) w' := by
      intro m
      induction m with
      | zero =>
        intro w' hm
        have hw0 : ∀ e : Sym2 (Fin (n + 2)), ¬ e.IsDiag → w' e = 0 := by
          intro e hnd
          by_contra hne
          have hmem : e ∈ supp w' :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ e, hnd, hne⟩
          have hpos : 0 < (supp w').card := Finset.card_pos.mpr ⟨e, hmem⟩
          omega
        have hmat0 : redLap (n + 1) w' = 0 := by
          ext i j
          simp only [redLap, Matrix.submatrix_apply, fullLap, Matrix.of_apply, Matrix.zero_apply]
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte]
            refine Finset.sum_eq_zero fun k _ => ?_
            by_cases hk : k = i.castSucc
            · rw [if_pos hk]
            · rw [if_neg hk, hw0 _ (by simp [Sym2.isDiag_iff_proj_eq, Ne.symm hk])]
          · have hij' : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_inj.mp h)
            rw [if_neg hij', hw0 _ (by simp [hij']), neg_zero]
        rw [hmat0, Matrix.det_zero]
        symm
        dsimp [treeSum]
        refine Finset.sum_eq_zero fun T hT => ?_
        have hTprop : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (n + 2))))).IsTree ∧ ∀ e ∈ T, ¬ e.IsDiag := by
          simpa only [treeFinsets, Finset.mem_filter, Finset.mem_univ, true_and] using hT
        have hTtree := hTprop.1
        have hTnd := hTprop.2
        have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp hTtree).2
        have hedge : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (n + 2))))).edgeSet = (T : Set (Sym2 (Fin (n + 2)))) := by
          ext e; simp only [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
          exact ⟨fun h => h.1, fun h => ⟨h, hTnd e h⟩⟩
        rw [hedge, Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
        have hne : T.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨e, heT⟩ := hne
        exact Finset.prod_eq_zero heT (hw0 e (hTnd e heT))
      | succ m ihm =>
        intro w' hm
        have hne : (supp w').Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨e₁, he₁⟩ := hne
        have he1_nd : ¬ e₁.IsDiag := (Finset.mem_filter.mp he₁).2.1
        have he1_nz : w' e₁ ≠ 0 := (Finset.mem_filter.mp he₁).2.2
        induction e₁ using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := by simpa [Sym2.isDiag_iff_proj_eq] using he1_nd
          -- Build a permutation σ sending (Fin.last n).castSucc ↦ a and Fin.last (n + 1) ↦ b
          let p1 : Equiv.Perm (Fin (n + 2)) := Equiv.swap (Fin.last (n + 1)) b
          let a' : Fin (n + 2) := p1.symm a
          have ha'_ne : a' ≠ Fin.last (n + 1) := by
            intro h
            have : a = b := by
              have h1 := congrArg p1 h
              simpa [a', p1] using h1
            exact hab this
          let p2 : Equiv.Perm (Fin (n + 2)) := Equiv.swap (Fin.last n).castSucc a'
          let σ : Equiv.Perm (Fin (n + 2)) := p1 * p2
          have hσ_b : σ (Fin.last (n + 1)) = b := by
            have hne1 : Fin.last (n + 1) ≠ (Fin.last n).castSucc := (Fin.castSucc_ne_last _).symm
            have hne2 : Fin.last (n + 1) ≠ a' := ha'_ne.symm
            simp only [σ, Equiv.Perm.mul_apply, p2, Equiv.swap_apply_of_ne_of_ne hne1 hne2,
              p1, Equiv.swap_apply_left]
          have hσ_a : σ (Fin.last n).castSucc = a := by
            simp only [σ, Equiv.Perm.mul_apply, p2, Equiv.swap_apply_left, a', Equiv.apply_symm_apply]
          let w1 : Sym2 (Fin (n + 2)) → ℚ := fun e => w' (Sym2.map σ e)
          let e₀ : Sym2 (Fin (n + 2)) := s((Fin.last n).castSucc, Fin.last (n + 1))
          have hσ_e0 : Sym2.map σ e₀ = s(a, b) := by
            simp [e₀, Sym2.map_mk, hσ_a, hσ_b]
          have hw1_e0 : w1 e₀ ≠ 0 := by
            dsimp [w1]; rw [hσ_e0]; exact he1_nz
          let w0 := Function.update w1 e₀ 0
          have hcard_w1 : (supp w1).card = m + 1 := by
            rw [← hm]
            refine Finset.card_nbij (Sym2.map σ) ?_ ?_ ?_
            · intro e he
              have he' := (Finset.mem_filter.mp he).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, he'.2⟩
              induction e using Sym2.ind with
              | _ x y =>
                have hxy : x ≠ y := by simpa [Sym2.isDiag_iff_proj_eq] using he'.1
                simpa [Sym2.map_mk, Sym2.isDiag_iff_proj_eq] using σ.injective.ne hxy
            · intro e₁ _ e₂ _ h; exact Sym2.map.injective σ.injective h
            · intro e he
              have he' := (Finset.mem_filter.mp he).2
              refine ⟨Sym2.map σ.symm e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
              · induction e using Sym2.ind with
                | _ x y =>
                  have hxy : x ≠ y := by simpa [Sym2.isDiag_iff_proj_eq] using he'.1
                  simpa [Sym2.map_mk, Sym2.isDiag_iff_proj_eq] using σ.symm.injective.ne hxy
              · dsimp [w1]; simpa [Sym2.map_map] using he'.2
              · simp [Sym2.map_map]
          have hsupp_w0 : supp w0 = (supp w1).erase e₀ := by
            ext e
            simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
            by_cases he : e = e₀
            · subst he; simp [w0]
            · simp [he, w0, Function.update_of_ne he]
          have he0_mem : e₀ ∈ supp w1 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [e₀, Fin.castSucc_ne_last], hw1_e0⟩
          have hcard_w0 : (supp w0).card = m := by
            rw [hsupp_w0, Finset.card_erase_of_mem he0_mem, hcard_w1]
            omega
          rw [← det_redLap_perm (n + 1) w' σ, ← treeSum_perm (n + 1) w' σ]
          change (redLap (n + 1) w1).det = treeSum (n + 1) w1
          rw [det_redLap_delete_contract_last n w1, treeSum_delete_contract_last n w1]
          rw [ihm w0 hcard_w0, ih (contractLast n w0)]
    exact hstrong (supp w).card w rfl

private lemma kirchhoff_simpleGraph {n : ℕ} (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj] :
    ((G.lapMatrix ℚ).submatrix Fin.castSucc Fin.castSucc).det = (numSpanningTrees G : ℚ) := by
  classical
  let w : Sym2 (Fin (n + 1)) → ℚ := fun e => if e ∈ G.edgeSet then 1 else 0
  have hmat : (G.lapMatrix ℚ).submatrix Fin.castSucc Fin.castSucc = redLap n w := by
    ext i j
    simp only [Matrix.submatrix_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
      SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply,
      redLap, fullLap, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      have hnot : ¬ G.Adj i.castSucc i.castSucc := G.loopless.irrefl _
      rw [if_pos rfl, if_neg hnot, sub_zero, if_pos rfl, SimpleGraph.degree_eq_sum_if_adj]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k = i.castSucc
      · subst hk; simp [hnot]
      · rw [if_neg hk]; simp [w, SimpleGraph.mem_edgeSet]
    · have hij' : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_inj.mp h)
      rw [if_neg hij', if_neg hij', zero_sub]
      dsimp [w]
      by_cases hadj : G.Adj i.castSucc j.castSucc
      · rw [if_pos hadj, if_pos (G.mem_edgeSet.mpr hadj)]
      · rw [if_neg hadj, if_neg (fun h => hadj (G.mem_edgeSet.mp h)), neg_zero]
  rw [hmat, kirchhoff_weighted n w]
  -- Show treeSum n w = (numSpanningTrees G : ℚ)
  dsimp [treeSum]
  unfold numSpanningTrees
  let S_fin : Finset (Finset (Sym2 (Fin (n + 1)))) :=
    (treeFinsets (n + 1)).filter (fun (T : Finset (Sym2 (Fin (n + 1)))) => (T : Set (Sym2 (Fin (n + 1)))) ⊆ G.edgeSet)
  have hsum_eq : ∑ T ∈ treeFinsets (n + 1), ∏ e ∈ T, w e = (S_fin.card : ℚ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (treeFinsets (n + 1))
      (fun (T : Finset (Sym2 (Fin (n + 1)))) => (T : Set (Sym2 (Fin (n + 1)))) ⊆ G.edgeSet)]
    have hzero : ∑ T ∈ (treeFinsets (n + 1)).filter
        (fun (T : Finset (Sym2 (Fin (n + 1)))) => ¬ (T : Set (Sym2 (Fin (n + 1)))) ⊆ G.edgeSet), ∏ e ∈ T, w e = 0 := by
      refine Finset.sum_eq_zero fun T hT => ?_
      have hnsub := (Finset.mem_filter.mp hT).2
      rw [Set.not_subset] at hnsub
      obtain ⟨e, heT, hneG⟩ := hnsub
      exact Finset.prod_eq_zero (Finset.mem_coe.mp heT) (if_neg hneG)
    rw [hzero, add_zero]
    have hones : ∑ T ∈ S_fin, ∏ e ∈ T, w e = ∑ _T ∈ S_fin, (1 : ℚ) := by
      refine Finset.sum_congr rfl fun T hT => Finset.prod_eq_one fun e he => ?_
      exact if_pos ((Finset.mem_filter.mp hT).2 (Finset.mem_coe.mpr he))
    rw [hones, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum_eq]
  congr 1
  -- Bijection between S_fin and {T : Set ... | T ⊆ G.edgeSet ∧ (fromEdgeSet T).IsTree}
  rw [← Set.ncard_coe_finset]
  have himg : (fun T : Finset (Sym2 (Fin (n + 1))) => (T : Set (Sym2 (Fin (n + 1))))) '' (S_fin : Set _) =
      {T : Set (Sym2 (Fin (n + 1))) | T ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree} := by
    ext T
    simp only [Set.mem_image, Finset.mem_coe, Set.mem_setOf_eq]
    constructor
    · rintro ⟨Tf, hTf, rfl⟩
      have h1 := Finset.mem_filter.mp hTf
      have h2 : (SimpleGraph.fromEdgeSet (Tf : Set (Sym2 (Fin (n + 1))))).IsTree ∧ ∀ e ∈ Tf, ¬ e.IsDiag := by
        simpa only [treeFinsets, Finset.mem_filter, Finset.mem_univ, true_and] using h1.1
      exact ⟨h1.2, h2.1⟩
    · rintro ⟨hTsub, hTtree⟩
      refine ⟨T.toFinset, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
      · simp only [treeFinsets, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨by simpa [Set.coe_toFinset] using hTtree, fun e he => ?_⟩
        exact G.not_isDiag_of_mem_edgeSet (hTsub (Set.mem_toFinset.mp he))
      · simpa [Set.coe_toFinset] using hTsub
      · exact Set.coe_toFinset T
  rw [← himg, Set.InjOn.ncard_image (fun _ _ _ _ h => Finset.coe_injective h)]

end Kirchhoff

section ChebGreen

private def chebPair (d : ℕ) (k : ℕ) : ℤ × ℤ :=
  Nat.rec (motive := fun _ => ℤ × ℤ) (1, (d : ℤ) + 1)
    (fun _ ab => (ab.2, ((d : ℤ) + 2) * ab.2 - ab.1)) k

private def cheb (d : ℕ) (k : ℕ) : ℤ := (chebPair d k).1

private def chebDelta (d N : ℕ) : ℤ :=
  ((d : ℤ) + 1) * cheb d (N - 1) - cheb d (N - 2)

private lemma cheb_zero (d : ℕ) : cheb d 0 = 1 := rfl

private lemma cheb_one (d : ℕ) : cheb d 1 = (d : ℤ) + 1 := rfl

private lemma cheb_succ_eq_snd (d k : ℕ) : cheb d (k + 1) = (chebPair d k).2 := rfl

private lemma cheb_succ_succ (d k : ℕ) :
    cheb d (k + 2) = ((d : ℤ) + 2) * cheb d (k + 1) - cheb d k := rfl

private lemma cheb_pair_strict (d : ℕ) (hd : 1 ≤ d) :
    ∀ k : ℕ, 1 ≤ (chebPair d k).1 ∧ (chebPair d k).1 < (chebPair d k).2 := by
  intro k
  induction k with
  | zero =>
    change 1 ≤ (1 : ℤ) ∧ (1 : ℤ) < (d : ℤ) + 1
    omega
  | succ k ih =>
    change 1 ≤ (chebPair d k).2 ∧ (chebPair d k).2 < ((d : ℤ) + 2) * (chebPair d k).2 - (chebPair d k).1
    have hd1 : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
    constructor
    · omega
    · nlinarith

private lemma cheb_delta_pos (d N : ℕ) (hd : 1 ≤ d) (hN : 2 ≤ N) : 0 < chebDelta d N := by
  dsimp only [chebDelta]
  have h1 : N - 1 = (N - 2) + 1 := by omega
  rw [h1, cheb_succ_eq_snd]
  have hp := cheb_pair_strict d hd (N - 2)
  have hd1 : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
  dsimp only [cheb] at hp ⊢
  nlinarith

private lemma cheb_wronskian (d N : ℕ) (hN : 2 ≤ N) :
    ∀ i : ℕ, i + 1 < N →
      cheb d (i + 1) * cheb d (N - 1 - i) - cheb d i * cheb d (N - 2 - i) = chebDelta d N := by
  intro i
  induction i with
  | zero =>
    intro _
    simp only [Nat.zero_add, Nat.sub_zero, cheb_zero, cheb_one, one_mul, chebDelta]
  | succ i ih =>
    intro hi
    have hprev := ih (by omega)
    have hsub1 : N - 1 - i = (N - 2 - (i + 1)) + 2 := by omega
    have hsub2 : N - 2 - i = (N - 2 - (i + 1)) + 1 := by omega
    have hsub3 : N - 1 - (i + 1) = (N - 2 - (i + 1)) + 1 := by omega
    rw [← hprev, cheb_succ_succ, hsub1, hsub2, hsub3, cheb_succ_succ]
    ring

private def Pmat (d n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of (fun i j =>
    if i = j then (if i.val = 0 then (d : ℤ) + 1 else (d : ℤ) + 2)
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1
    else 0)

private def Amat (d N : ℕ) : Matrix (Fin N) (Fin N) ℤ :=
  Matrix.of (fun i j =>
    if i = j then (d : ℤ) + (if i.val = 0 ∨ i.val + 1 = N then 1 else 2)
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1
    else 0)

private def Kmat (d N : ℕ) : Matrix (Fin N) (Fin N) ℤ :=
  Matrix.of (fun i j => cheb d (min i.val j.val) * cheb d (N - 1 - max i.val j.val))

private lemma det_trid_last_expand (d k : ℕ) (a : ℤ)
    (M : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ)
    (hdiag_last : M (Fin.last (k + 1)) (Fin.last (k + 1)) = a)
    (hother : ∀ i j : Fin (k + 2), ¬ (i = Fin.last (k + 1) ∧ j = Fin.last (k + 1)) →
      M i j = Pmat d (k + 2) i j) :
    M.det = a * (Pmat d (k + 1)).det - (Pmat d k).det := by
  rw [Matrix.det_succ_row M (Fin.last (k + 1))]
  let j0 : Fin (k + 2) := Fin.last (k + 1)
  let j1 : Fin (k + 2) := (Fin.last k).castSucc
  have hjne : j1 ≠ j0 := Fin.castSucc_ne_last (Fin.last k)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
  have hj1_mem : j1 ∈ Finset.univ.erase j0 := Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ j1⟩
  rw [← Finset.add_sum_erase _ _ hj1_mem]
  have hrest : ∑ j ∈ (Finset.univ.erase j0).erase j1,
      (-1 : ℤ) ^ ((Fin.last (k + 1) : Fin (k + 2)) + j : ℕ) * M (Fin.last (k + 1)) j *
        (M.submatrix (Fin.last (k + 1)).succAbove j.succAbove).det = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj1' : j ≠ j1 := (Finset.mem_erase.mp hj).1
    have hj0' : j ≠ j0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have hM0 : M (Fin.last (k + 1)) j = 0 := by
      rw [hother _ _ (fun h => hj0' h.2)]
      have hj0'' : Fin.last (k + 1) ≠ j := hj0'.symm
      simp only [Pmat, Matrix.of_apply, if_neg hj0'']
      have hna : ¬ ((Fin.last (k + 1)).val + 1 = j.val ∨ j.val + 1 = (Fin.last (k + 1)).val) := by
        have h1 : j.val ≠ k + 1 := fun h => hj0' (Fin.ext h)
        have h2 : j.val ≠ k := fun h => hj1' (Fin.ext h)
        have h3 := j.isLt
        simp only [Fin.val_last]
        omega
      rw [if_neg hna]
    rw [hM0, mul_zero, zero_mul]
  rw [hrest, add_zero]
  -- Term 1: j = j0 = Fin.last (k + 1)
  have hs0 : (-1 : ℤ) ^ ((Fin.last (k + 1) : Fin (k + 2)) + j0 : ℕ) = 1 := by
    have hev : Even ((Fin.last (k + 1) : Fin (k + 2)).val + j0.val) := ⟨k + 1, by simp [j0]⟩
    exact hev.neg_one_pow
  have hsub0 : M.submatrix (Fin.last (k + 1)).succAbove j0.succAbove = Pmat d (k + 1) := by
    ext r c
    simp only [Matrix.submatrix_apply, j0, Fin.succAbove_last]
    rw [hother _ _ (fun h => Fin.castSucc_ne_last r h.1)]
    simp only [Pmat, Matrix.of_apply, Fin.castSucc_inj, Fin.val_castSucc]
  -- Term 2: j = j1 = (Fin.last k).castSucc
  have hs1 : (-1 : ℤ) ^ ((Fin.last (k + 1) : Fin (k + 2)) + j1 : ℕ) = -1 := by
    have hodd : Odd ((Fin.last (k + 1) : Fin (k + 2)).val + j1.val) := ⟨k, by simp [j1]; omega⟩
    exact hodd.neg_one_pow
  have hM1 : M (Fin.last (k + 1)) j1 = -1 := by
    rw [hother _ _ (fun h => hjne h.2)]
    have hjne' : Fin.last (k + 1) ≠ j1 := hjne.symm
    simp only [Pmat, Matrix.of_apply, if_neg hjne']
    rw [if_pos (Or.inr (by simp [j1]))]
  let M1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := M.submatrix (Fin.last (k + 1)).succAbove j1.succAbove
  have hdetM1 : M1.det = -(Pmat d k).det := by
    rw [Matrix.det_succ_column M1 (Fin.last k)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last k))]
    have hcol0 : ∑ r ∈ Finset.univ.erase (Fin.last k),
        (-1 : ℤ) ^ (r + (Fin.last k : Fin (k + 1)) : ℕ) * M1 r (Fin.last k) *
          (M1.submatrix r.succAbove (Fin.last k).succAbove).det = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have hrne : r ≠ Fin.last k := (Finset.mem_erase.mp hr).1
      have hM1r : M1 r (Fin.last k) = 0 := by
        dsimp only [M1]
        simp only [Matrix.submatrix_apply, Fin.succAbove_last]
        have hj1_last : j1.succAbove (Fin.last k) = Fin.last (k + 1) := by
          apply Fin.ext
          rw [Fin.succAbove_of_le_castSucc]
          · simp
          · simp [j1]
        rw [hj1_last, hother _ _ (fun h => Fin.castSucc_ne_last r h.1)]
        simp only [Pmat, Matrix.of_apply, if_neg (Fin.castSucc_ne_last r)]
        have hna : ¬ (r.castSucc.val + 1 = (Fin.last (k + 1)).val ∨
            (Fin.last (k + 1)).val + 1 = r.castSucc.val) := by
          have hrlt := r.isLt
          have hne_k : r.val ≠ k := fun h => hrne (Fin.ext h)
          simp only [Fin.val_castSucc, Fin.val_last]
          omega
        rw [if_neg hna]
      rw [hM1r, mul_zero, zero_mul]
    rw [hcol0, add_zero]
    have hs2 : (-1 : ℤ) ^ ((Fin.last k : Fin (k + 1)) + (Fin.last k : Fin (k + 1)) : ℕ) = 1 := by
      have hev : Even ((Fin.last k : Fin (k + 1)).val + (Fin.last k : Fin (k + 1)).val) := ⟨k, by simp⟩
      exact hev.neg_one_pow
    have hM1last : M1 (Fin.last k) (Fin.last k) = -1 := by
      dsimp only [M1]
      simp only [Matrix.submatrix_apply, Fin.succAbove_last]
      have hj1_last : j1.succAbove (Fin.last k) = Fin.last (k + 1) := by
        apply Fin.ext
        rw [Fin.succAbove_of_le_castSucc]
        · simp
        · simp [j1]
      rw [hj1_last, hother _ _ (fun h => Fin.castSucc_ne_last (Fin.last k) h.1)]
      simp only [Pmat, Matrix.of_apply, if_neg (Fin.castSucc_ne_last (Fin.last k))]
      rw [if_pos (Or.inl (by simp))]
    have hsub2 : M1.submatrix (Fin.last k).succAbove (Fin.last k).succAbove = Pmat d k := by
      ext r c
      dsimp only [M1]
      simp only [Matrix.submatrix_apply, Fin.succAbove_last]
      have hc_sa : j1.succAbove c.castSucc = c.castSucc.castSucc :=
        Fin.succAbove_of_castSucc_lt j1 c.castSucc (by simp [j1, Fin.lt_def, c.isLt])
      rw [hc_sa, hother _ _ (fun h => Fin.castSucc_ne_last r.castSucc h.1)]
      simp only [Pmat, Matrix.of_apply, Fin.castSucc_inj, Fin.val_castSucc]
    rw [hs2, one_mul, hM1last, hsub2]
    ring
  rw [hs0, one_mul, hdiag_last, hsub0, hs1, hM1]
  change a * (Pmat d (k + 1)).det + (-1) * (-1) * M1.det = _
  rw [hdetM1]
  ring

private lemma det_Pmat (d : ℕ) : ∀ n : ℕ, (Pmat d n).det = cheb d n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      rw [Matrix.det_isEmpty, cheb_zero]
    | 1 =>
      rw [Matrix.det_fin_one, cheb_one]
      simp [Pmat]
    | k + 2 =>
      have h1 := det_trid_last_expand d k ((d : ℤ) + 2) (Pmat d (k + 2)) (by
        simp only [Pmat, Matrix.of_apply, ↓reduceIte, Fin.val_last]
        have hne : k + 1 ≠ 0 := by omega
        rw [if_neg hne]) (fun _ _ _ => rfl)
      rw [h1, ih (k + 1) (by omega), ih k (by omega), cheb_succ_succ]

private lemma det_Amat (d N : ℕ) (hN : 2 ≤ N) : (Amat d N).det = chebDelta d N := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
  have h1 := det_trid_last_expand d k ((d : ℤ) + 1) (Amat d (k + 2)) (by
    simp [Amat]) (fun i j hne => by
    simp only [Amat, Pmat, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hnotlast : i.val ≠ k + 1 := by
        intro h; apply hne; exact ⟨Fin.ext (by simp; omega), Fin.ext (by simp; omega)⟩
      by_cases hi0 : i.val = 0
      · simp [hi0]
      · simp [hi0, hnotlast]
    · simp only [if_neg hij])
  rw [h1, det_Pmat, det_Pmat]
  simp only [chebDelta, Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega]

private lemma Amat_mul_Kmat (d N : ℕ) (hN : 2 ≤ N) :
    Amat d N * Kmat d N = chebDelta d N • (1 : Matrix (Fin N) (Fin N) ℤ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  -- Case split on i.val = 0, i.val = N - 1, or 0 < i.val < N - 1
  by_cases hi0 : i.val = 0
  · -- Row 0: only k = i and k = i1 (= ⟨1, _⟩) contribute
    let i1 : Fin N := ⟨1, by omega⟩
    have hi_ne_i1 : i1 ≠ i := fun h => by have := congrArg Fin.val h; dsimp [i1] at this; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi_ne_i1, Finset.mem_univ i1⟩)]
    have hrest : ∑ x ∈ (Finset.univ.erase i).erase i1, Amat d N i x * Kmat d N x j = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx1 : x ≠ i1 := (Finset.mem_erase.mp hx).1
      have hx0 : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      have hA0 : Amat d N i x = 0 := by
        simp only [Amat, Matrix.of_apply, if_neg hx0.symm]
        have hna : ¬ (i.val + 1 = x.val ∨ x.val + 1 = i.val) := by
          have : x.val ≠ 1 := fun h => hx1 (Fin.ext h)
          omega
        rw [if_neg hna]
      rw [hA0, zero_mul]
    rw [hrest, add_zero]
    have hAii : Amat d N i i = (d : ℤ) + 1 := by simp [Amat, hi0]
    have hAii1 : Amat d N i i1 = -1 := by
      simp only [Amat, Matrix.of_apply, if_neg hi_ne_i1.symm]
      rw [if_pos (Or.inl (by dsimp [i1]; omega))]
    rw [hAii, hAii1]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, mul_one]
      simp only [Kmat, Matrix.of_apply, hi0, i1, Nat.min_self, Nat.max_self,
        show min 1 0 = 0 by decide, show max 1 0 = 1 by decide,
        cheb_zero, one_mul, Nat.sub_zero, show N - 1 - 1 = N - 2 by omega, chebDelta]
      ring
    · rw [if_neg hij, mul_zero]
      have hj1 : 1 ≤ j.val := by
        have : j.val ≠ 0 := fun h => hij (Fin.ext (by omega))
        omega
      simp only [Kmat, Matrix.of_apply, hi0, i1,
        show min 0 j.val = 0 by omega, show max 0 j.val = j.val by omega,
        show min 1 j.val = 1 by omega, show max 1 j.val = j.val by omega,
        cheb_zero, cheb_one]
      ring
  · by_cases hiN : i.val + 1 = N
    · -- Row N - 1: only k = i and k = ip (= ⟨N - 2, _⟩) contribute
      let ip : Fin N := ⟨N - 2, by omega⟩
      have hi_ne_ip : ip ≠ i := fun h => by have := congrArg Fin.val h; dsimp [ip] at this; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi_ne_ip, Finset.mem_univ ip⟩)]
      have hrest : ∑ x ∈ (Finset.univ.erase i).erase ip, Amat d N i x * Kmat d N x j = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxp : x ≠ ip := (Finset.mem_erase.mp hx).1
        have hx0 : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        have hA0 : Amat d N i x = 0 := by
          simp only [Amat, Matrix.of_apply, if_neg hx0.symm]
          have hna : ¬ (i.val + 1 = x.val ∨ x.val + 1 = i.val) := by
            have : x.val ≠ N - 2 := fun h => hxp (Fin.ext h)
            have hxlt := x.isLt
            omega
          rw [if_neg hna]
        rw [hA0, zero_mul]
      rw [hrest, add_zero]
      have hAii : Amat d N i i = (d : ℤ) + 1 := by simp [Amat, hiN]
      have hAiip : Amat d N i ip = -1 := by
        simp only [Amat, Matrix.of_apply, if_neg hi_ne_ip.symm]
        rw [if_pos (Or.inr (by dsimp [ip]; omega))]
      rw [hAii, hAiip]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, mul_one]
        simp only [Kmat, Matrix.of_apply, ip,
          show min i.val i.val = N - 1 by omega, show max i.val i.val = N - 1 by omega,
          show min (N - 2) i.val = N - 2 by omega, show max (N - 2) i.val = N - 1 by omega,
          Nat.sub_self, cheb_zero, mul_one, chebDelta]
        ring
      · rw [if_neg hij, mul_zero]
        have hj_le : j.val ≤ N - 2 := by
          have : j.val ≠ N - 1 := fun h => hij (Fin.ext (by omega))
          have hjlt := j.isLt
          omega
        simp only [Kmat, Matrix.of_apply, ip,
          show min i.val j.val = j.val by omega, show max i.val j.val = N - 1 by omega,
          show min (N - 2) j.val = j.val by omega, show max (N - 2) j.val = N - 2 by omega,
          Nat.sub_self, show N - 1 - (N - 2) = 1 by omega, cheb_zero, cheb_one]
        ring
    · -- Interior row 0 < i.val < N - 1: k = i, ip = i - 1, inx = i + 1
      have hilt : i.val + 1 < N := by have := i.isLt; omega
      let ip : Fin N := ⟨i.val - 1, by omega⟩
      let inx : Fin N := ⟨i.val + 1, hilt⟩
      have hne_p : ip ≠ i := fun h => by have := congrArg Fin.val h; dsimp [ip] at this; omega
      have hne_n : inx ≠ i := fun h => by have := congrArg Fin.val h; dsimp [inx] at this; omega
      have hne_np : inx ≠ ip := fun h => by have := congrArg Fin.val h; dsimp [ip, inx] at this; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_p, Finset.mem_univ ip⟩)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_np, Finset.mem_erase.mpr ⟨hne_n, Finset.mem_univ inx⟩⟩)]
      have hrest : ∑ x ∈ ((Finset.univ.erase i).erase ip).erase inx, Amat d N i x * Kmat d N x j = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxn : x ≠ inx := (Finset.mem_erase.mp hx).1
        have hx1 := Finset.mem_erase.mp (Finset.mem_erase.mp hx).2
        have hxp : x ≠ ip := hx1.1
        have hx0 : x ≠ i := (Finset.mem_erase.mp hx1.2).1
        have hA0 : Amat d N i x = 0 := by
          simp only [Amat, Matrix.of_apply, if_neg hx0.symm]
          have hna : ¬ (i.val + 1 = x.val ∨ x.val + 1 = i.val) := by
            have h1 : x.val ≠ i.val + 1 := fun h => hxn (Fin.ext h)
            have h2 : x.val ≠ i.val - 1 := fun h => hxp (Fin.ext h)
            omega
          rw [if_neg hna]
        rw [hA0, zero_mul]
      rw [hrest, add_zero]
      have hAii : Amat d N i i = (d : ℤ) + 2 := by simp [Amat, hi0, hiN]
      have hAip : Amat d N i ip = -1 := by
        simp only [Amat, Matrix.of_apply, if_neg hne_p.symm]
        rw [if_pos (Or.inr (by dsimp [ip]; omega))]
      have hAin : Amat d N i inx = -1 := by
        simp only [Amat, Matrix.of_apply, if_neg hne_n.symm]
        rw [if_pos (Or.inl rfl)]
      rw [hAii, hAip, hAin]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, mul_one]
        simp only [Kmat, Matrix.of_apply, ip, inx,
          Nat.min_self, Nat.max_self,
          show min (i.val - 1) i.val = i.val - 1 by omega,
          show max (i.val - 1) i.val = i.val by omega,
          show min (i.val + 1) i.val = i.val by omega,
          show max (i.val + 1) i.val = i.val + 1 by omega]
        have h1 : i.val = (i.val - 1) + 1 := by omega
        have hrec : ((d : ℤ) + 2) * cheb d i.val - cheb d (i.val - 1) = cheb d (i.val + 1) := by
          have := cheb_succ_succ d (i.val - 1)
          rw [show (i.val - 1) + 2 = i.val + 1 by omega, show (i.val - 1) + 1 = i.val by omega] at this
          linarith
        have hwr := cheb_wronskian d N hN i.val hilt
        have hsub : N - 1 - (i.val + 1) = N - 2 - i.val := by omega
        rw [hsub]
        have hcomb : ((d : ℤ) + 2) * (cheb d i.val * cheb d (N - 1 - i.val)) +
            (-1 * (cheb d (i.val - 1) * cheb d (N - 1 - i.val)) +
              -1 * (cheb d i.val * cheb d (N - 2 - i.val))) =
            (((d : ℤ) + 2) * cheb d i.val - cheb d (i.val - 1)) * cheb d (N - 1 - i.val) -
              cheb d i.val * cheb d (N - 2 - i.val) := by ring
        rw [hcomb, hrec, hwr]
      · rw [if_neg hij, mul_zero]
        have hlt_or_gt : j.val < i.val ∨ i.val < j.val := by
          have : i.val ≠ j.val := fun h => hij (Fin.ext h)
          omega
        rcases hlt_or_gt with hjlt | hjgt
        · simp only [Kmat, Matrix.of_apply, ip, inx,
            show min i.val j.val = j.val by omega, show max i.val j.val = i.val by omega,
            show min (i.val - 1) j.val = j.val by omega, show max (i.val - 1) j.val = i.val - 1 by omega,
            show min (i.val + 1) j.val = j.val by omega, show max (i.val + 1) j.val = i.val + 1 by omega]
          have hrec := cheb_succ_succ d (N - 1 - (i.val + 1))
          rw [show N - 1 - (i.val + 1) + 2 = N - 1 - (i.val - 1) by omega,
              show N - 1 - (i.val + 1) + 1 = N - 1 - i.val by omega] at hrec
          linear_combination -cheb d j.val * hrec
        · simp only [Kmat, Matrix.of_apply, ip, inx,
            show min i.val j.val = i.val by omega, show max i.val j.val = j.val by omega,
            show min (i.val - 1) j.val = i.val - 1 by omega, show max (i.val - 1) j.val = j.val by omega,
            show min (i.val + 1) j.val = i.val + 1 by omega, show max (i.val + 1) j.val = j.val by omega]
          have hrec := cheb_succ_succ d (i.val - 1)
          rw [show i.val - 1 + 2 = i.val + 1 by omega, show i.val - 1 + 1 = i.val by omega] at hrec
          linear_combination -cheb d (N - 1 - j.val) * hrec

private def hubRel {N s : ℕ} (S : Fin N → Finset (Fin s)) (a b : Fin (N + s)) : Prop :=
  if ha : a.val < N then
    if hb : b.val < N then a.val + 1 = b.val ∨ b.val + 1 = a.val
    else ⟨b.val - N, by omega⟩ ∈ S ⟨a.val, ha⟩
  else if hb : b.val < N then ⟨a.val - N, by omega⟩ ∈ S ⟨b.val, hb⟩
  else False

private def hubG {N s : ℕ} (S : Fin N → Finset (Fin s)) : SimpleGraph (Fin (N + s)) :=
  SimpleGraph.fromRel (hubRel S)

private lemma hubRel_symm {N s : ℕ} (S : Fin N → Finset (Fin s)) {a b : Fin (N + s)}
    (h : hubRel S a b) : hubRel S b a := by
  dsimp [hubRel] at h ⊢
  by_cases ha : a.val < N <;> by_cases hb : b.val < N <;> simp only [ha, hb, ↓reduceDIte] at h ⊢
  · exact h.symm
  · exact h
  · exact h

private lemma hubRel_irrefl {N s : ℕ} (S : Fin N → Finset (Fin s)) (a : Fin (N + s)) :
    ¬ hubRel S a a := by
  dsimp [hubRel]
  split_ifs with ha
  · omega
  · exact id

private lemma hubG_adj_iff {N s : ℕ} (S : Fin N → Finset (Fin s)) (a b : Fin (N + s)) :
    (hubG S).Adj a b ↔ hubRel S a b := by
  simp only [hubG, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact hubRel_symm S h
  · intro h
    exact ⟨fun heq => hubRel_irrefl S a (heq ▸ h), Or.inl h⟩

private lemma hubSubset_chebGreen {N d s : ℕ} (S : Fin N → Finset (Fin s))
    (hN : 2 ≤ N) (hd : 1 ≤ d) (hs : 2 ≤ s) (hcard : ∀ i : Fin N, (S i).card = d) :
    let Δ : ℤ := chebDelta d N
    let K : Matrix (Fin N) (Fin N) ℤ := Kmat d N
    let B : Matrix (Fin N) (Fin (s - 1)) ℤ :=
      Matrix.of (fun i a => if (⟨a.val, by omega⟩ : Fin s) ∈ S i then 1 else 0)
    let D : Matrix (Fin (s - 1)) (Fin (s - 1)) ℤ :=
      Matrix.diagonal (fun a =>
        ((Finset.univ.filter (fun i : Fin N => (⟨a.val, by omega⟩ : Fin s) ∈ S i)).card : ℤ))
    (numSpanningTrees (hubG S) : ℤ) * Δ ^ (s - 2) = (Δ • D - B.transpose * K * B).det := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  change let Δ : ℤ := chebDelta d N
    let K : Matrix (Fin N) (Fin N) ℤ := Kmat d N
    let B : Matrix (Fin N) (Fin m) ℤ :=
      Matrix.of (fun i a => if (⟨a.val, by omega⟩ : Fin (m + 1)) ∈ S i then 1 else 0)
    let D : Matrix (Fin m) (Fin m) ℤ :=
      Matrix.diagonal (fun a =>
        ((Finset.univ.filter (fun i : Fin N => (⟨a.val, by omega⟩ : Fin (m + 1)) ∈ S i)).card : ℤ))
    (numSpanningTrees (hubG S) : ℤ) * Δ ^ (m + 1 - 2) = (Δ • D - B.transpose * K * B).det
  intro Δ K B D
  -- Work in ℚ using Kirchhoff + Schur complement, then cast back to ℤ
  apply Int.cast_injective (α := ℚ)
  push_cast
  have hkir := kirchhoff_simpleGraph (n := N + m) (hubG (N := N) (s := m + 1) S)
  rw [← hkir]
  let e : Fin N ⊕ Fin m ≃ Fin (N + m) := finSumFinEquiv
  have hdet_e : (((hubG S).lapMatrix ℚ).submatrix Fin.castSucc Fin.castSucc).det =
      (((hubG S).lapMatrix ℚ).submatrix (Fin.castSucc ∘ e) (Fin.castSucc ∘ e)).det := by
    rw [← Matrix.submatrix_submatrix, Matrix.det_submatrix_equiv_self]
  rw [hdet_e]
  let Aq : Matrix (Fin N) (Fin N) ℚ := (Amat d N).map (Int.cast : ℤ → ℚ)
  let Kq : Matrix (Fin N) (Fin N) ℚ := K.map (Int.cast : ℤ → ℚ)
  let Bq : Matrix (Fin N) (Fin m) ℚ := B.map (Int.cast : ℤ → ℚ)
  let Dq : Matrix (Fin m) (Fin m) ℚ := D.map (Int.cast : ℤ → ℚ)
  have hblk : ((hubG S).lapMatrix ℚ).submatrix (Fin.castSucc ∘ e) (Fin.castSucc ∘ e) =
      Matrix.fromBlocks Aq (-Bq) (-Bq.transpose) Dq := by
    ext x y
    rcases x with i | a <;> rcases y with i' | a'
    · -- Top-left block = Aq
      simp only [Matrix.submatrix_apply, Function.comp_apply, Matrix.fromBlocks_apply₁₁,
        SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply,
        SimpleGraph.adjMatrix_apply, Aq, Matrix.map_apply, Amat, Matrix.of_apply,
        e, finSumFinEquiv_apply_left]
      by_cases hii : i = i'
      · subst hii
        have hnotG : ¬ (hubG S).Adj (Fin.castAdd m i).castSucc (Fin.castAdd m i).castSucc :=
          (hubG S).loopless.irrefl _
        rw [if_pos rfl, if_pos rfl, if_neg hnotG, sub_zero, SimpleGraph.degree_eq_sum_if_adj]
        let e2 : Fin N ⊕ Fin (m + 1) ≃ Fin (N + (m + 1)) := finSumFinEquiv
        rw [← Equiv.sum_comp e2, Fintype.sum_sum_type]
        have hright : ∑ c : Fin (m + 1),
            (if (hubG S).Adj (Fin.castAdd m i).castSucc (e2 (Sum.inr c)) then (1 : ℚ) else 0) = (d : ℚ) := by
          have hiff : ∀ c : Fin (m + 1),
              (hubG S).Adj (Fin.castAdd m i).castSucc (e2 (Sum.inr c)) ↔ c ∈ S i := by
            intro c
            rw [hubG_adj_iff]
            have hnotN : ¬ (N + c.val < N) := by omega
            simp [hubRel, e2, i.isLt, hnotN]
          simp_rw [hiff]
          rw [Finset.sum_boole]
          have hflt : Finset.univ.filter (fun c : Fin (m + 1) => c ∈ S i) = S i := by
            ext c; simp
          rw [hflt, hcard i]
        have hleft : ∑ k : Fin N,
            (if (hubG S).Adj (Fin.castAdd m i).castSucc (e2 (Sum.inl k)) then (1 : ℚ) else 0) =
            if i.val = 0 ∨ i.val + 1 = N then 1 else 2 := by
          have hiff : ∀ k : Fin N,
              (hubG S).Adj (Fin.castAdd m i).castSucc (e2 (Sum.inl k)) ↔ i.val + 1 = k.val ∨ k.val + 1 = i.val := by
            intro k
            rw [hubG_adj_iff]
            simp [hubRel, e2, i.isLt, k.isLt]
          simp_rw [hiff]
          rw [Finset.sum_boole]
          by_cases hi0 : i.val = 0
          · rw [if_pos (Or.inl hi0)]
            have hflt : Finset.univ.filter (fun k : Fin N => i.val + 1 = k.val ∨ k.val + 1 = i.val) =
                {⟨1, by omega⟩} := by
              ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
              omega
            rw [hflt, Finset.card_singleton]; norm_num
          · by_cases hiN : i.val + 1 = N
            · rw [if_pos (Or.inr hiN)]
              have hflt : Finset.univ.filter (fun k : Fin N => i.val + 1 = k.val ∨ k.val + 1 = i.val) =
                  {⟨N - 2, by omega⟩} := by
                ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
                have hklt := k.isLt
                omega
              rw [hflt, Finset.card_singleton]; norm_num
            · rw [if_neg (by tauto)]
              have hilt : i.val + 1 < N := by have := i.isLt; omega
              let kp : Fin N := ⟨i.val - 1, by omega⟩
              let kn : Fin N := ⟨i.val + 1, hilt⟩
              have hne_pn : kp ≠ kn := fun h => by have := congrArg Fin.val h; dsimp [kp, kn] at this; omega
              have hflt : Finset.univ.filter (fun k : Fin N => i.val + 1 = k.val ∨ k.val + 1 = i.val) =
                  {kp, kn} := by
                ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, kp, kn]
                omega
              rw [hflt, Finset.card_pair hne_pn]; norm_num
        rw [hleft, hright, add_comm]
        push_cast
        split_ifs <;> norm_num
      · have hne : (Fin.castAdd m i).castSucc ≠ (Fin.castAdd m i').castSucc := by
          intro h; apply hii; exact Fin.ext (by simpa using congrArg Fin.val h)
        rw [if_neg hne, if_neg hii, zero_sub]
        have hiff : (hubG S).Adj (Fin.castAdd m i).castSucc (Fin.castAdd m i').castSucc ↔
            i.val + 1 = i'.val ∨ i'.val + 1 = i.val := by
          rw [hubG_adj_iff]
          simp [hubRel, i.isLt, i'.isLt]
        by_cases h1 : i.val + 1 = i'.val ∨ i'.val + 1 = i.val
        · rw [if_pos (hiff.mpr h1), if_pos h1]; norm_num
        · rw [if_neg (fun h => h1 (hiff.mp h)), if_neg h1]; norm_num
    · -- Top-right block = -Bq
      simp only [Matrix.submatrix_apply, Function.comp_apply, Matrix.fromBlocks_apply₁₂,
        Matrix.neg_apply, Bq, Matrix.map_apply, B, Matrix.of_apply, SimpleGraph.lapMatrix,
        Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply,
        e, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
      have hne : (Fin.castAdd m i).castSucc ≠ (Fin.natAdd N a').castSucc := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      rw [if_neg hne, zero_sub]
      have hiff : (hubG S).Adj (Fin.castAdd m i).castSucc (Fin.natAdd N a').castSucc ↔
          (⟨a'.val, by omega⟩ : Fin (m + 1)) ∈ S i := by
        rw [hubG_adj_iff]
        have hnotN : ¬ (N + a'.val < N) := by omega
        simp [hubRel, i.isLt, hnotN]
      by_cases hmem : (⟨a'.val, by omega⟩ : Fin (m + 1)) ∈ S i
      · rw [if_pos (hiff.mpr hmem), if_pos hmem]; norm_num
      · rw [if_neg (fun h => hmem (hiff.mp h)), if_neg hmem]; norm_num
    · -- Bottom-left block = -Bqᵀ
      simp only [Matrix.submatrix_apply, Function.comp_apply, Matrix.fromBlocks_apply₂₁,
        Matrix.neg_apply, Matrix.transpose_apply, Bq, Matrix.map_apply, B, Matrix.of_apply,
        SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply,
        SimpleGraph.adjMatrix_apply, e, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
      have hne : (Fin.natAdd N a).castSucc ≠ (Fin.castAdd m i').castSucc := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      rw [if_neg hne, zero_sub]
      have hiff : (hubG S).Adj (Fin.natAdd N a).castSucc (Fin.castAdd m i').castSucc ↔
          (⟨a.val, by omega⟩ : Fin (m + 1)) ∈ S i' := by
        rw [hubG_adj_iff]
        have hnotN : ¬ (N + a.val < N) := by omega
        simp [hubRel, hnotN, i'.isLt]
      by_cases hmem : (⟨a.val, by omega⟩ : Fin (m + 1)) ∈ S i'
      · rw [if_pos (hiff.mpr hmem), if_pos hmem]; norm_num
      · rw [if_neg (fun h => hmem (hiff.mp h)), if_neg hmem]; norm_num
    · -- Bottom-right block = Dq
      simp only [Matrix.submatrix_apply, Function.comp_apply, Matrix.fromBlocks_apply₂₂,
        Dq, Matrix.map_apply, D, Matrix.diagonal_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
        SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, e, finSumFinEquiv_apply_right]
      have hnot_adj : ¬ (hubG S).Adj (Fin.natAdd N a).castSucc (Fin.natAdd N a').castSucc := by
        rw [hubG_adj_iff]
        have h1 : ¬ (N + a.val < N) := by omega
        have h2 : ¬ (N + a'.val < N) := by omega
        simp [hubRel, h1, h2]
      rw [if_neg hnot_adj, sub_zero]
      by_cases haa : a = a'
      · subst haa
        rw [if_pos rfl, if_pos rfl, SimpleGraph.degree_eq_sum_if_adj]
        let e2 : Fin N ⊕ Fin (m + 1) ≃ Fin (N + (m + 1)) := finSumFinEquiv
        rw [← Equiv.sum_comp e2, Fintype.sum_sum_type]
        have hright0 : ∑ c : Fin (m + 1),
            (if (hubG S).Adj (Fin.natAdd N a).castSucc (e2 (Sum.inr c)) then (1 : ℚ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun c _ => ?_
          have hna : ¬ (hubG S).Adj (Fin.natAdd N a).castSucc (e2 (Sum.inr c)) := by
            rw [hubG_adj_iff]
            have h1 : ¬ (N + a.val < N) := by omega
            have h2 : ¬ (N + c.val < N) := by omega
            simp [hubRel, e2, h1, h2]
          rw [if_neg hna]
        rw [hright0, add_zero]
        have hiff : ∀ i : Fin N,
            (hubG S).Adj (Fin.natAdd N a).castSucc (e2 (Sum.inl i)) ↔
              (⟨a.val, by omega⟩ : Fin (m + 1)) ∈ S i := by
          intro i
          rw [hubG_adj_iff]
          have h1 : ¬ (N + a.val < N) := by omega
          simp [hubRel, e2, h1, i.isLt]
        simp_rw [hiff]
        rw [Finset.sum_boole]
        norm_cast
      · have hne : (Fin.natAdd N a).castSucc ≠ (Fin.natAdd N a').castSucc := by
          intro h; apply haa; exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
        rw [if_neg hne, if_neg haa]; norm_num
  rw [hblk]
  have hΔpos : 0 < Δ := cheb_delta_pos d N hd hN
  have hΔq_ne : (Δ : ℚ) ≠ 0 := by exact_mod_cast hΔpos.ne'
  have hAq_det : Aq.det = (Δ : ℚ) := by
    have hmap : Aq = (Int.castRingHom ℚ).mapMatrix (Amat d N) := rfl
    rw [hmap, ← RingHom.map_det, det_Amat d N hN]
    rfl
  have hAq_mul : Aq * ((Δ : ℚ)⁻¹ • Kq) = 1 := by
    have hmulZ := Amat_mul_Kmat d N hN
    have hmulQ : Aq * Kq = (Δ : ℚ) • (1 : Matrix (Fin N) (Fin N) ℚ) := by
      have h1 : Aq * Kq = (Amat d N * K).map (Int.cast : ℤ → ℚ) := by
        ext i j; simp [Aq, Kq, Matrix.mul_apply]
      rw [h1, hmulZ]
      ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Δ]
      split_ifs <;> simp
    rw [Matrix.mul_smul, hmulQ, smul_smul, inv_mul_cancel₀ hΔq_ne, one_smul]
  have hunit : IsUnit Aq.det := isUnit_iff_ne_zero.mpr (hAq_det.symm ▸ hΔq_ne)
  letI : Invertible Aq := Matrix.invertibleOfIsUnitDet Aq hunit
  have hinv : ⅟Aq = (Δ : ℚ)⁻¹ • Kq := by
    rw [Matrix.invOf_eq_nonsing_inv]
    exact Matrix.inv_eq_right_inv hAq_mul
  rw [Matrix.det_fromBlocks₁₁, hAq_det, hinv]
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_smul, Matrix.smul_mul, smul_neg, neg_neg]
  have hpow_eq : (Δ : ℚ) * (Dq - (Δ : ℚ)⁻¹ • (Bq.transpose * Kq * Bq)).det * (Δ : ℚ) ^ (m - 1) =
      (Δ : ℚ) ^ m * (Dq - (Δ : ℚ)⁻¹ • (Bq.transpose * Kq * Bq)).det := by
    have hpow : (Δ : ℚ) * (Δ : ℚ) ^ (m - 1) = (Δ : ℚ) ^ m := by
      rw [← pow_succ', show (m - 1) + 1 = m by omega]
    linear_combination (Dq - (Δ : ℚ)⁻¹ • (Bq.transpose * Kq * Bq)).det * hpow
  rw [hpow_eq]
  have hsmul_det : (Δ : ℚ) ^ m * (Dq - (Δ : ℚ)⁻¹ • (Bq.transpose * Kq * Bq)).det =
      ((Δ : ℚ) • (Dq - (Δ : ℚ)⁻¹ • (Bq.transpose * Kq * Bq))).det := by
    rw [Matrix.det_smul, Fintype.card_fin]
  rw [hsmul_det, smul_sub, smul_smul, mul_inv_cancel₀ hΔq_ne, one_smul]
  -- Match ((Δ • D - Bᵀ * K * B).det : ℚ)
  have hcast_mat : (Δ : ℚ) • Dq - Bq.transpose * Kq * Bq =
      (Int.castRingHom ℚ).mapMatrix (Δ • D - B.transpose * K * B) := by
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Dq, Bq, Kq, smul_eq_mul, Int.coe_castRingHom]
    push_cast
    rfl
  rw [hcast_mat]
  rfl

end ChebGreen

end OMA.R8H1Proof

theorem OMA.solution :
    OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R8.H1 := by
  intro N d s S hN hd hs hcard
  exact OMA.R8H1Proof.hubSubset_chebGreen S hN hd hs hcard
