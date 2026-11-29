import OMAStatements.S_mo_47591
open Matrix

section
variable {K : Type*} [Field K] {n : ℕ}

def Inv' (K : Type*) [Field K] (n : ℕ) : Set (GL (Fin n) K) := {g | orderOf g = 2}

def Good (K : Type*) [Field K] (n : ℕ) (M : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ u : GL (Fin n) K, (u : Matrix (Fin n) (Fin n) K) = M ∧ u ∈ Subgroup.closure (Inv' K n)

lemma good_mul {A B : Matrix (Fin n) (Fin n) K} (hA : Good K n A) (hB : Good K n B) :
    Good K n (A * B) := by
  obtain ⟨u, rfl, hu⟩ := hA
  obtain ⟨v, rfl, hv⟩ := hB
  exact ⟨u * v, by simp, Subgroup.mul_mem _ hu hv⟩

lemma good_one : Good K n 1 := ⟨1, by simp, Subgroup.one_mem _⟩

lemma good_of_sq {X : Matrix (Fin n) (Fin n) K} (h : X * X = 1) : Good K n X := by
  refine ⟨⟨X, X, h, h⟩, rfl, ?_⟩
  by_cases h1 : (⟨X, X, h, h⟩ : GL (Fin n) K) = 1
  · rw [h1]; exact Subgroup.one_mem _
  · apply Subgroup.subset_closure
    show orderOf _ = 2
    apply orderOf_eq_prime _ h1
    ext1; simpa [pow_two] using h

lemma good_transvection (i j : Fin n) (hij : i ≠ j) (c : K) :
    Good K n (transvection i j c) := by
  have hee : single j j (1:K) * single j j (1:K) = single j j 1 := by
    rw [single_mul_single_same]; simp
  have hef : single j j (1:K) * single i j c = 0 := by
    simp [Ne.symm hij]
  have hfe : single i j c * single j j (1:K) = single i j c := by
    rw [single_mul_single_same]; simp
  have hff : single i j c * single i j c = 0 := by
    simp [Ne.symm hij]
  have h1 : (1 - (2:K) • single j j (1:K) + single i j c) * (1 - (2:K) • single j j (1:K) + single i j c) = 1 := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hee, hef, hfe, hff, smul_zero]
    module
  have h0 : (1 - (2:K) • single j j (1:K)) * (1 - (2:K) • single j j (1:K)) = 1 := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hee]
    module
  have h2 : transvection i j c = (1 - (2:K) • single j j (1:K)) * (1 - (2:K) • single j j (1:K) + single i j c) := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hee, hef, hfe, hff, smul_zero, transvection]
    module
  rw [h2]
  exact good_mul (good_of_sq h0) (good_of_sq h1)


lemma diag_eq (p k : Fin n) (hpk : p ≠ k) (a : K) :
    diagonal (Function.update (Function.update (1 : Fin n → K) p a⁻¹) k a) =
      1 + (a⁻¹ - 1) • single p p (1:K) + (a - 1) • single k k (1:K) := by
  ext x y
  simp only [diagonal_apply, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, single_apply, Function.update_apply, Pi.one_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    by_cases h1 : x = p
    · subst h1; simp [hpk, Ne.symm hpk]
    · by_cases h2 : x = k
      · subst h2; simp [h1, Ne.symm h1, hpk]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  · simp [hxy]
    by_cases h1 : p = x ∧ p = y
    · exact absurd (h1.1.symm.trans h1.2) hxy
    · by_cases h2 : k = x ∧ k = y
      · exact absurd (h2.1.symm.trans h2.2) hxy
      · simp [h1, h2]

lemma W_sq (p k : Fin n) (hpk : p ≠ k) (a : K) (ha : a ≠ 0) :
    let W : Matrix (Fin n) (Fin n) K := 1 - single p p 1 - single k k 1 + single p k a + single k p a⁻¹
    W * W = 1 := by
  intro W
  have h1 : single p p (1:K) * single p p 1 = single p p 1 := by simp
  have h2 : single k k (1:K) * single k k 1 = single k k 1 := by simp
  have h3 : single p p (1:K) * single k k 1 = 0 := single_mul_single_of_ne _ p p k hpk 1
  have h4 : single k k (1:K) * single p p 1 = 0 := single_mul_single_of_ne _ k k p (Ne.symm hpk) 1
  have h5 : single p p (1:K) * single p k a = single p k a := by simp
  have h6 : single p p (1:K) * single k p a⁻¹ = 0 := single_mul_single_of_ne _ p p k hpk _
  have h7 : single k k (1:K) * single p k a = 0 := single_mul_single_of_ne _ k k p (Ne.symm hpk) _
  have h8 : single k k (1:K) * single k p a⁻¹ = single k p a⁻¹ := by simp
  have h9 : single p k a * single p p (1:K) = 0 := single_mul_single_of_ne _ p k p (Ne.symm hpk) _
  have h10 : single p k a * single k k (1:K) = single p k a := by simp
  have h11 : single k p a⁻¹ * single p p (1:K) = single k p a⁻¹ := by simp
  have h12 : single k p a⁻¹ * single k k (1:K) = 0 := single_mul_single_of_ne _ k p k hpk _
  have h13 : single p k a * single p k a = 0 := single_mul_single_of_ne _ p k p (Ne.symm hpk) _
  have h14 : single p k a * single k p a⁻¹ = single p p 1 := by simp [ha]
  have h15 : single k p a⁻¹ * single p k a = single k k 1 := by simp [ha]
  have h16 : single k p a⁻¹ * single k p a⁻¹ = 0 := single_mul_single_of_ne _ k p k hpk _
  simp only [W, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
  abel

lemma hs' (i j : Fin n) (c : K) : single i j c = c • single i j (1:K) := by
  ext x y; simp [single_apply]

lemma good_diag_pair (p k : Fin n) (hpk : p ≠ k) (a : K) (ha : a ≠ 0) :
    Good K n (diagonal (Function.update (Function.update (1 : Fin n → K) k a⁻¹) p a)) := by
  have hkp : k ≠ p := Ne.symm hpk
  have e1 := W_sq p k hpk a ha
  have e2 := W_sq p k hpk (1:K) one_ne_zero
  have key : (1 - single p p (1:K) - single k k 1 + single p k a + single k p a⁻¹) *
      (1 - single p p (1:K) - single k k 1 + single p k (1:K) + single k p (1:K)⁻¹) =
      diagonal (Function.update (Function.update (1 : Fin n → K) k a⁻¹) p a) := by
    rw [diag_eq k p hkp a]
    have h1 : single p p (1:K) * single p p 1 = single p p 1 := by simp
    have h2 : single k k (1:K) * single k k 1 = single k k 1 := by simp
    have h3 : single p p (1:K) * single k k 1 = 0 := single_mul_single_of_ne _ p p k hpk 1
    have h4 : single k k (1:K) * single p p 1 = 0 := single_mul_single_of_ne _ k k p hkp 1
    have h5 : single p p (1:K) * single p k a = single p k a := by simp
    have h6 : single p p (1:K) * single k p (1:K) = 0 := single_mul_single_of_ne _ p p k hpk _
    have h7 : single k k (1:K) * single p k a = 0 := single_mul_single_of_ne _ k k p hkp _
    have h8 : single k k (1:K) * single k p (1:K) = single k p 1 := by simp
    have h9 : single p k a * single p p (1:K) = 0 := single_mul_single_of_ne _ p k p hkp _
    have h10 : single p k a * single k k (1:K) = single p k a := by simp
    have h11 : single k p a⁻¹ * single p p (1:K) = single k p a⁻¹ := by simp
    have h12 : single k p a⁻¹ * single k k (1:K) = 0 := single_mul_single_of_ne _ k p k hpk _
    have h13 : single p k a * single p k (1:K) = 0 := single_mul_single_of_ne _ p k p hkp _
    have h14 : single p k a * single k p (1:K) = single p p a := by simp
    have h15 : single k p a⁻¹ * single p k (1:K) = single k k a⁻¹ := by simp
    have h16 : single k p a⁻¹ * single k p (1:K) = 0 := single_mul_single_of_ne _ k p k hpk _
    have h17 : single p p (1:K) * single p k (1:K) = single p k 1 := by simp
    have h18 : single k k (1:K) * single p k (1:K) = 0 := single_mul_single_of_ne _ k k p hkp _
    have h19 : single k k (1:K) * single k p (1:K) = single k p 1 := by simp
    have h20 : single k p a⁻¹ * single p p (1:K) = single k p a⁻¹ := by simp
    have h21 : single p k a * single p p (1:K) = 0 := h9
    simp only [inv_one, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
    rw [hs' p p a, hs' k k a⁻¹]
    module
  rw [← key]
  exact good_mul (good_of_sq e1) (good_of_sq e2)

lemma good_diag_eps (m : ℕ) (ε : K) (hε : ε = 1 ∨ ε = -1) :
    Good K (m+1) (diagonal (Function.update (1 : Fin (m+1) → K) 0 ε)) := by
  apply good_of_sq
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  by_cases h : i = 0
  · subst h; rcases hε with h | h <;> simp [h]
  · simp [h]

lemma good_diag (m : ℕ) (D : Fin (m+1) → K) (hD : ∀ i, D i ≠ 0)
    (hε : ∏ i, D i = 1 ∨ ∏ i, D i = -1) : Good K (m+1) (diagonal D) := by
  let T : Submonoid (Fin (m+1) → K) :=
    { carrier := {E | Good K (m+1) (diagonal E)}
      mul_mem' := by
        intro A B hA hB
        have := good_mul hA hB
        rwa [diagonal_mul_diagonal] at this
      one_mem' := by
        show Good K (m+1) (diagonal 1)
        have e : diagonal (1 : Fin (m+1) → K) = 1 := diagonal_one
        rw [e]; exact good_one }
  let H : Fin (m+1) → (Fin (m+1) → K) := fun k =>
    Function.update (Function.update (1 : Fin (m+1) → K) 0 (D k)⁻¹) k (D k)
  have hH : ∀ k ∈ Finset.univ.erase (0 : Fin (m+1)), H k ∈ T := by
    intro k hk
    have hk0 : k ≠ 0 := Finset.ne_of_mem_erase hk
    show Good K (m+1) _
    have := good_diag_pair k 0 hk0 (D k) (hD k)
    have e : H k = Function.update (Function.update (1 : Fin (m+1) → K) 0 (D k)⁻¹) k (D k) := rfl
    rw [e]
    exact this
  have hE : Function.update (1 : Fin (m+1) → K) 0 (∏ i, D i) ∈ T := good_diag_eps m _ hε
  have hprod : (∏ k ∈ Finset.univ.erase (0 : Fin (m+1)), H k) *
      Function.update (1 : Fin (m+1) → K) 0 (∏ i, D i) = D := by
    funext i
    rw [Pi.mul_apply, Finset.prod_apply]
    by_cases hi : i = 0
    · subst hi
      have : ∀ k ∈ Finset.univ.erase (0 : Fin (m+1)), H k 0 = (D k)⁻¹ := by
        intro k hk
        have hk0 : k ≠ 0 := Finset.ne_of_mem_erase hk
        simp [H, Function.update_apply, hk0, Ne.symm hk0]
      rw [Finset.prod_congr rfl this, Finset.prod_inv_distrib]
      simp only [Function.update_self]
      rw [← Finset.mul_prod_erase Finset.univ D (Finset.mem_univ 0)]
      have : ∏ x ∈ Finset.univ.erase (0 : Fin (m+1)), D x ≠ 0 :=
        Finset.prod_ne_zero_iff.2 (fun x _ => hD x)
      field_simp
    · have : ∀ k ∈ Finset.univ.erase (0 : Fin (m+1)), H k i = if i = k then D i else 1 := by
        intro k hk
        simp [H, hi, Function.update_apply]
        split_ifs with h
        · subst h; rfl
        · rfl
      rw [Finset.prod_congr rfl this]
      simp [Finset.prod_ite_eq, hi]
  rw [← hprod]
  exact T.mul_mem (T.prod_mem hH) hE


lemma good_diag_all (n : ℕ) (D : Fin n → K) (hε : ∏ i, D i = 1 ∨ ∏ i, D i = -1) :
    Good K n (diagonal D) := by
  cases n with
  | zero =>
    have : (diagonal D : Matrix (Fin 0) (Fin 0) K) = 1 := Subsingleton.elim _ _
    rw [this]; exact good_one
  | succ m =>
    apply good_diag m D _ hε
    intro i hi
    have hprod : ∏ i, D i ≠ 0 := by
      rcases hε with h | h <;> simp [h]
    exact hprod (Finset.prod_eq_zero (Finset.mem_univ i) hi)

end

theorem OMA.solution : type_of% @OMA.S_mo_47591.main := by
  intro K _ n
  ext g
  constructor
  · intro hg
    let T : Subgroup (GL (Fin n) K) :=
      { carrier := {g : Matrix.GeneralLinearGroup (Fin n) K | (g : Matrix (Fin n) (Fin n) K).det = 1 ∨
          (g : Matrix (Fin n) (Fin n) K).det = -1}
        mul_mem' := by
          intro a b ha hb
          simp only [Set.mem_setOf_eq, Units.val_mul, Matrix.det_mul] at *
          rcases ha with h | h <;> rcases hb with h' | h' <;> simp [h, h']
        one_mem' := by simp
        inv_mem' := by
          intro a ha
          simp only [Set.mem_setOf_eq, Matrix.coe_units_inv] at *
          rw [Matrix.det_nonsing_inv]
          rcases ha with h | h <;> simp [h] }
    have hle : Subgroup.closure (Inv' K n) ≤ T := by
      rw [Subgroup.closure_le]
      intro x hx
      have h2 : x ^ 2 = 1 := by
        have : orderOf x = 2 := hx
        rw [← this]; exact pow_orderOf_eq_one x
      have h3 : (x : Matrix (Fin n) (Fin n) K) * x = 1 := by
        have := congrArg (fun y : GL (Fin n) K => (y : Matrix (Fin n) (Fin n) K)) h2
        simpa [pow_two] using this
      have h4 : (x : Matrix (Fin n) (Fin n) K).det * (x : Matrix (Fin n) (Fin n) K).det = 1 := by
        rw [← Matrix.det_mul, h3, Matrix.det_one]
      exact mul_self_eq_one_iff.1 h4
    exact hle hg
  · intro hg
    have hd : (g : Matrix (Fin n) (Fin n) K).det = 1 ∨ (g : Matrix (Fin n) (Fin n) K).det = -1 := hg
    have hgood : Good K n (g : Matrix (Fin n) (Fin n) K) := by
      apply Matrix.diagonal_transvection_induction (Good K n) (g : Matrix (Fin n) (Fin n) K)
      · intro D hD
        rw [Matrix.det_diagonal] at hD
        exact good_diag_all n D (by rw [hD]; exact hd)
      · intro t
        obtain ⟨i, j, hij, c⟩ := t
        rw [Matrix.TransvectionStruct.toMatrix_mk]
        exact good_transvection i j hij c
      · intro A B hA hB
        exact good_mul hA hB
    obtain ⟨u, hu, hmem⟩ := hgood
    have : u = g := Units.ext hu
    rw [← this]
    exact hmem
