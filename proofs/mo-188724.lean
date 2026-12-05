import OMAStatements.S_mo_188724

namespace OMA.S_mo_188724

lemma marginal_prod {n : ℕ} {r : Fin n → ℕ} (f : ∀ j : Fin n, Fin (r j + 1) → ℝ)
    (hf : ∀ j, ∑ b, f j b = 1) (i : Fin n) (a : Fin (r i + 1)) :
    marginal (fun x : Joint n r => ∏ j, f j (x j)) i a = f i a := by
  unfold marginal
  rw [← Finset.sum_filter]
  have h1 : (Finset.univ.filter fun x : Joint n r => x i = a) =
      Fintype.piFinset (Function.update (fun j => (Finset.univ : Finset (Fin (r j + 1)))) i {a}) := by
    rw [Fintype.piFinset_update_singleton_eq_filter_piFinset_eq (fun j => (Finset.univ : Finset (Fin (r j + 1)))) i (Finset.mem_univ a)]
    simp
  rw [h1, ← Finset.prod_univ_sum]
  have h2 : ∀ j, (∑ b ∈ Function.update (fun j => (Finset.univ : Finset (Fin (r j + 1)))) i {a} j, f j b)
      = if j = i then f i a else 1 := by
    intro j
    by_cases h : j = i
    · subst h; simp
    · simp [h, hf]
  simp only [h2]
  simp

lemma sum_marginal {n : ℕ} {r : Fin n → ℕ} (p : Joint n r → ℝ) (i : Fin n) :
    ∑ a, marginal p i a = ∑ x, p x := by
  unfold marginal
  rw [Finset.sum_comm]
  simp

lemma marginal_add_smul {n : ℕ} {r : Fin n → ℕ} (p d : Joint n r → ℝ) (c : ℝ) (i : Fin n) (a) :
    marginal (fun x => p x + c * d x) i a = marginal p i a + c * marginal d i a := by
  unfold marginal
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> simp


/-- the cells with at most one nonzero coordinate -/
def cell {n : ℕ} {r : Fin n → ℕ} : Option (Σ i : Fin n, Fin (r i)) → Joint n r
  | none => fun _ => 0
  | some ⟨i, k⟩ => fun j => if h : j = i then (h ▸ k.succ : Fin (r j + 1)) else 0

lemma cell_some_self {n : ℕ} {r : Fin n → ℕ} (i : Fin n) (k : Fin (r i)) :
    cell (r := r) (some ⟨i, k⟩) i = k.succ := by
  simp [cell]

lemma cell_some_ne {n : ℕ} {r : Fin n → ℕ} (i j : Fin n) (k : Fin (r i)) (h : j ≠ i) :
    cell (r := r) (some ⟨i, k⟩) j = 0 := by
  simp [cell, h]

lemma cell_inj {n : ℕ} {r : Fin n → ℕ} : Function.Injective (cell (n := n) (r := r)) := by
  intro u v huv
  rcases u with _ | ⟨i, k⟩ <;> rcases v with _ | ⟨i', k'⟩
  · rfl
  · have := congrFun huv i'
    rw [cell_some_self] at this
    simp [cell] at this
    exact absurd this.symm (Fin.succ_ne_zero _)
  · have := congrFun huv i
    rw [cell_some_self] at this
    simp [cell] at this
  · by_cases h : i' = i
    · subst h
      have := congrFun huv i'
      rw [cell_some_self, cell_some_self] at this
      rw [Fin.succ_inj] at this
      subst this; rfl
    · have := congrFun huv i
      rw [cell_some_self, cell_some_ne _ _ _ (Ne.symm h)] at this
      exact absurd this (Fin.succ_ne_zero _)


lemma cell_mem_iff {n : ℕ} {r : Fin n → ℕ} (i : Fin n) (k : Fin (r i)) (x : Joint n r)
    (hx : x i = k.succ) (hc : x ∈ Finset.univ.image (cell (r := r))) :
    x = cell (some ⟨i, k⟩) := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hc
  obtain ⟨c, rfl⟩ := hc
  rcases c with _ | ⟨j, l⟩
  · simp [cell] at hx; exact absurd hx.symm (Fin.succ_ne_zero _)
  · by_cases h : i = j
    · subst h
      rw [cell_some_self, Fin.succ_inj] at hx
      rw [hx]
    · rw [cell_some_ne _ _ _ h] at hx
      exact absurd hx.symm (Fin.succ_ne_zero _)

lemma suff {n : ℕ} (hn : 0 < n) (r : Fin n → ℕ) :
    Sufficient (Finset.univ \ Finset.univ.image (cell (n := n) (r := r))) := by
  intro p _ hsum hS
  set m := marginal p with hm_def
  set q : Joint n r → ℝ := fun x => ∏ j, m j (x j) with hq
  have hm1 : ∀ j, ∑ b, m j b = 1 := fun j => by rw [hm_def, sum_marginal, hsum]
  have hqm : ∀ i a, marginal q i a = m i a := fun i a => marginal_prod m hm1 i a
  have hS' : ∀ x, x ∉ Finset.univ.image (cell (r := r)) → p x = q x := by
    intro x hx
    exact hS x (by simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]; exact hx)
  -- single cells
  have hsingle : ∀ i k, p (cell (some ⟨i, k⟩)) = q (cell (some ⟨i, k⟩)) := by
    intro i k
    have h1 : marginal p i k.succ = marginal q i k.succ := by rw [hqm]
    unfold marginal at h1
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
    rw [Finset.sum_eq_single (cell (some ⟨i, k⟩))] at h1
    · rw [if_pos (cell_some_self i k), if_pos (cell_some_self i k)] at h1
      have : p (cell (some ⟨i, k⟩)) - q (cell (some ⟨i, k⟩)) = 0 := by simpa using h1
      linarith
    · intro x _ hx
      by_cases hxi : x i = k.succ
      · rw [if_pos hxi, if_pos hxi]
        by_cases hc : x ∈ Finset.univ.image (cell (r := r))
        · exact absurd (cell_mem_iff i k x hxi hc) hx
        · rw [hS' x hc]; ring
      · rw [if_neg hxi, if_neg hxi]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  have hall : ∀ x, x ≠ cell none → p x = q x := by
    intro x hx
    by_cases hc : x ∈ Finset.univ.image (cell (r := r))
    · simp only [Finset.mem_image, Finset.mem_univ, true_and] at hc
      obtain ⟨c, rfl⟩ := hc
      rcases c with _ | ⟨i, k⟩
      · exact absurd rfl hx
      · exact hsingle i k
    · exact hS' x hc
  have hqsum : ∑ x, q x = 1 := by
    rw [← sum_marginal q ⟨0, hn⟩]
    simp only [hqm]; exact hm1 _
  have hzero : p (cell none) = q (cell none) := by
    have h1 : ∑ x, (p x - q x) = 0 := by rw [Finset.sum_sub_distrib, hsum, hqsum]; ring
    rw [Finset.sum_eq_single (cell none)] at h1
    · linarith
    · intro x _ hx; rw [hall x hx]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  intro x
  by_cases hx : x = cell none
  · subst hx; exact hzero
  · exact hall x hx


lemma lower {n : ℕ} (hn : 0 < n) (r : Fin n → ℕ) (T : Finset (Joint n r))
    (hT : T.card + (1 + ∑ i, r i) < Fintype.card (Joint n r)) : ¬ Sufficient T := by
  classical
  intro hsuf
  let C := Option (Σ i : Fin n, Fin (r i)) ⊕ T
  let M : Matrix C (Joint n r) ℝ := fun c x =>
    match c with
    | Sum.inl none => 1
    | Sum.inl (some ⟨i, k⟩) => if x i = k.succ then 1 else 0
    | Sum.inr y => if x = y.1 then 1 else 0
  have hcard : Fintype.card C = 1 + ∑ i, r i + T.card := by
    simp [C, Fintype.card_sum, Fintype.card_option, Fintype.card_sigma]; ring
  have hlt : Module.finrank ℝ (C → ℝ) < Module.finrank ℝ (Joint n r → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, hcard]; omega
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := Matrix.mulVecLin M) hlt
  obtain ⟨d, hd, hd0⟩ := (Submodule.ne_bot_iff _).1 hker
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hd
  have hdc : ∀ c, ∑ x, M c x * d x = 0 := fun c => by
    have := congrFun hd c; simpa [Matrix.mulVec, dotProduct] using this
  have htot : ∑ x, d x = 0 := by simpa [M] using hdc (Sum.inl none)
  have hT0 : ∀ y ∈ T, d y = 0 := by
    intro y hy
    simpa [M] using hdc (Sum.inr ⟨y, hy⟩)
  have hmarg : ∀ i a, marginal d i a = 0 := by
    intro i a
    have hs : ∀ k : Fin (r i), marginal d i k.succ = 0 := by
      intro k
      have := hdc (Sum.inl (some ⟨i, k⟩))
      unfold marginal
      refine Eq.trans ?_ this
      apply Finset.sum_congr rfl
      intro x _
      simp only [M]
      split_ifs <;> simp
    cases a using Fin.cases with
    | zero =>
      have h2 := sum_marginal d i
      rw [Fin.sum_univ_succ, htot] at h2
      simp only [hs, Finset.sum_const_zero, add_zero] at h2
      exact h2
    | succ k => exact hs k
  -- uniform distribution
  let f : ∀ j : Fin n, Fin (r j + 1) → ℝ := fun j _ => 1 / ((r j : ℝ) + 1)
  have hf : ∀ j, ∑ b, f j b = 1 := by
    intro j
    simp only [f, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  set u : Joint n r → ℝ := fun x => ∏ j, f j (x j) with hu
  have hU : ∀ x, u x = ∏ j : Fin n, (1 / ((r j : ℝ) + 1)) := fun x => rfl
  set U := ∏ j : Fin n, (1 / ((r j : ℝ) + 1)) with hUdef
  have hUpos : 0 < U := Finset.prod_pos (fun j _ => by positivity)
  set A := ∑ x, |d x| with hA
  have hApos : 0 ≤ A := Finset.sum_nonneg (fun x _ => abs_nonneg _)
  set c := U / (A + 1) with hc
  have hcpos : 0 < c := by positivity
  set p : Joint n r → ℝ := fun x => u x + c * d x with hp
  have hpm : ∀ i a, marginal p i a = f i a := by
    intro i a
    rw [hp, marginal_add_smul, hmarg, marginal_prod f hf]; ring
  have hnonneg : ∀ x, 0 ≤ p x := by
    intro x
    have h1 : |d x| ≤ A := Finset.single_le_sum (f := fun x => |d x|)
      (fun x _ => abs_nonneg _) (Finset.mem_univ x)
    have h2 : c * |d x| ≤ U := by
      rw [hc, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    have h3 : -|d x| ≤ d x := neg_abs_le _
    simp only [hp, hU]
    nlinarith
  have hpsum : ∑ x, p x = 1 := by
    rw [← sum_marginal p ⟨0, hn⟩]
    simp only [hpm]; exact hf _
  have hprod : ∀ x, ∏ i, marginal p i (x i) = u x := by
    intro x; simp only [hpm]; rfl
  have key := hsuf p hnonneg hpsum (by
    intro x hx
    rw [hprod]; simp [hp, hT0 x hx])
  apply hd0
  funext x
  have := key x
  rw [hprod] at this
  simp only [hp] at this
  have : c * d x = 0 := by linarith
  simpa [hcpos.ne'] using this

end OMA.S_mo_188724

theorem OMA.solution : type_of% @OMA.S_mo_188724.main := by
  intro n hn r
  classical
  refine ⟨Finset.univ \ Finset.univ.image (OMA.S_mo_188724.cell (n := n) (r := r)),
    OMA.S_mo_188724.suff hn r, ?_, ?_⟩
  · rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_image_of_injective _ OMA.S_mo_188724.cell_inj]
    simp [Fintype.card_option, Fintype.card_sigma, Fintype.card_pi]
    ring_nf
  · intro T hT
    by_contra hlt
    push_neg at hlt
    apply OMA.S_mo_188724.lower hn r T _ hT
    have h1 : (Finset.univ \ Finset.univ.image (OMA.S_mo_188724.cell (n := n) (r := r))).card
        = Fintype.card (OMA.S_mo_188724.Joint n r) - (1 + ∑ i, r i) := by
      rw [Finset.card_sdiff, Finset.inter_univ,
        Finset.card_image_of_injective _ OMA.S_mo_188724.cell_inj]
      simp [Fintype.card_option, Fintype.card_sigma]
      ring_nf
    omega
