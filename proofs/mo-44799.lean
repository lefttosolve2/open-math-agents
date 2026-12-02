import OMAStatements.S_mo_44799

namespace OMAaux44799

open OMA.S_mo_44799

variable {R : Type*} [Ring R]

lemma ofFn_eq_range : ∀ (r : ℕ) (f : Fin r → R) (F : ℕ → R), (∀ i : Fin r, f i = F i) →
    (List.ofFn f).prod = ((List.range r).map F).prod := by
  intro r
  induction r with
  | zero => intro f F _; simp
  | succ n ih =>
    intro f F h
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.range_succ,
      List.map_append, List.prod_append,
      ih (fun i => f (Fin.castSucc i)) F (fun i => by rw [h]; rfl)]
    simp [h]

lemma range_congr (r : ℕ) (F G : ℕ → R) (h : ∀ j, j < r → F j = G j) :
    ((List.range r).map F).prod = ((List.range r).map G).prod := by
  congr 1
  apply List.map_congr_left
  intro j hj
  exact h j (List.mem_range.mp hj)

lemma range_swap (F : ℕ → R) (a : ℕ) (hc : Commute (F a) (F (a + 1))) :
    ∀ r, a + 2 ≤ r →
      ((List.range r).map (fun j => F (Equiv.swap a (a + 1) j))).prod
        = ((List.range r).map F).prod := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    have e : a + 2 = a + 1 + 1 := rfl
    have h0 := range_congr a (fun j => F (Equiv.swap a (a + 1) j)) F (fun j hj => by
      show F (Equiv.swap a (a + 1) j) = F j
      rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)])
    rw [e, List.range_succ, List.range_succ]
    simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [h0, mul_assoc, mul_assoc, hc.eq]
  | succ r hr ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_append, List.prod_append, ih]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

lemma ofFn_swap {r : ℕ} (f : Fin r → R) (a b : Fin r) (hab : (b : ℕ) = (a : ℕ) + 1)
    (hc : Commute (f a) (f b)) :
    (List.ofFn (fun j => f (Equiv.swap a b j))).prod = (List.ofFn f).prod := by
  have hf : ∀ i : Fin r, f i = (fun j : ℕ => if h : j < r then f ⟨j, h⟩ else 1) i := by
    intro i; simp
  have hFa : (fun j : ℕ => if h : j < r then f ⟨j, h⟩ else 1) (a : ℕ) = f a := (hf a).symm
  have hFb : (fun j : ℕ => if h : j < r then f ⟨j, h⟩ else 1) ((a : ℕ) + 1) = f b := by
    rw [← hab]; exact (hf b).symm
  have hval : ∀ i : Fin r, ((Equiv.swap a b i : Fin r) : ℕ) = Equiv.swap (a : ℕ) ((a : ℕ) + 1) (i : ℕ) := by
    intro i
    rw [← hab, Equiv.swap_apply_def, Equiv.swap_apply_def]
    by_cases h1 : i = a
    · subst h1; simp
    · by_cases h2 : i = b
      · subst h2
        have : (i : ℕ) ≠ (a : ℕ) := fun h => h1 (Fin.ext h)
        simp [h1, this]
      · have h1' : (i : ℕ) ≠ (a : ℕ) := fun h => h1 (Fin.ext h)
        have h2' : (i : ℕ) ≠ (b : ℕ) := fun h => h2 (Fin.ext h)
        simp [h1, h2, h1', h2']
  have h2 := ofFn_eq_range r (fun j => f (Equiv.swap a b j))
    (fun j : ℕ => (fun j : ℕ => if h : j < r then f ⟨j, h⟩ else 1)
      (Equiv.swap (a : ℕ) ((a : ℕ) + 1) j))
    (fun i => by
      show f (Equiv.swap a b i) = _
      rw [hf (Equiv.swap a b i), hval i])
  rw [h2, ofFn_eq_range r f (fun j : ℕ => if h : j < r then f ⟨j, h⟩ else 1) hf]
  have hcF : Commute ((fun j : ℕ => if h : j < r then f ⟨j, h⟩ else 1) (a : ℕ))
      ((fun j : ℕ => if h : j < r then f ⟨j, h⟩ else 1) ((a : ℕ) + 1)) := by
    rw [hFa, hFb]; exact hc
  exact range_swap (fun j : ℕ => if h : j < r then f ⟨j, h⟩ else 1) (a : ℕ) hcF r
    (by have := b.isLt; omega)

def partner {r : ℕ} (hr : Even r) (p : Fin r) : Fin r :=
  ⟨if (p : ℕ) % 2 = 0 then (p : ℕ) + 1 else (p : ℕ) - 1, by
    have := p.isLt
    obtain ⟨k, hk⟩ := hr
    split_ifs <;> omega⟩

lemma partner_adj {r : ℕ} (hr : Even r) (p : Fin r) :
    ((partner hr p : Fin r) : ℕ) = (p : ℕ) + 1 ∨ (p : ℕ) = ((partner hr p : Fin r) : ℕ) + 1 := by
  simp only [partner]
  split_ifs <;> omega

lemma partner_partner {r : ℕ} (hr : Even r) (p : Fin r) : partner hr (partner hr p) = p := by
  apply Fin.ext
  simp only [partner]
  split_ifs <;> omega

lemma partner_ne {r : ℕ} (hr : Even r) (p : Fin r) : partner hr p ≠ p := by
  intro h
  have := congrArg Fin.val h
  simp only [partner] at this
  split_ifs at this <;> omega

lemma stdPoly_central_zero {r : ℕ} (hr : Even r) (y : Fin r → R) (i : Fin r)
    (hc : ∀ z : R, Commute (y i) z) : stdPoly y = 0 := by
  unfold stdPoly
  apply Finset.sum_involution
    (fun σ _ => σ * Equiv.swap (σ.symm i) (partner hr (σ.symm i)))
  · intro σ _
    have hw : (List.ofFn fun j =>
          y ((σ * Equiv.swap (σ.symm i) (partner hr (σ.symm i))) j)).prod
        = (List.ofFn fun j => y (σ j)).prod := by
      have hyi : y (σ (σ.symm i)) = y i := by rw [Equiv.apply_symm_apply]
      rcases partner_adj hr (σ.symm i) with h | h
      · exact ofFn_swap (fun j => y (σ j)) (σ.symm i) (partner hr (σ.symm i)) h
          (by show Commute (y (σ (σ.symm i))) _; rw [hyi]; exact hc _)
      · have h3 := ofFn_swap (fun j => y (σ j)) (partner hr (σ.symm i)) (σ.symm i) h
          (by show Commute _ (y (σ (σ.symm i))); rw [hyi]; exact (hc _).symm)
        rw [Equiv.swap_comm] at h3
        exact h3
    rw [hw, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (partner_ne hr _).symm]
    simp
  · intro σ _ _ h
    have h1 : Equiv.swap (σ.symm i) (partner hr (σ.symm i)) = 1 := by
      have := congrArg (fun τ => σ⁻¹ * τ) h
      simpa using this
    exact partner_ne hr (σ.symm i) (Equiv.swap_eq_one_iff.mp h1).symm
  · intro σ _; exact Finset.mem_univ _
  · intro σ _
    have h1 : (σ * Equiv.swap (σ.symm i) (partner hr (σ.symm i))).symm i
        = partner hr (σ.symm i) := by
      rw [Equiv.symm_apply_eq]
      simp [Equiv.Perm.mul_apply]
    show σ * Equiv.swap (σ.symm i) (partner hr (σ.symm i))
        * Equiv.swap ((σ * Equiv.swap (σ.symm i) (partner hr (σ.symm i))).symm i)
            (partner hr ((σ * Equiv.swap (σ.symm i) (partner hr (σ.symm i))).symm i)) = σ
    rw [h1, partner_partner, mul_assoc, Equiv.swap_comm (partner hr (σ.symm i)),
      Equiv.swap_mul_self, mul_one]

lemma ofFn_update_prod {r : ℕ} (x : Fin r → R) (σ : Equiv.Perm (Fin r)) (i : Fin r) (v : R) :
    (List.ofFn fun j => Function.update x i v (σ j)).prod
      = ((List.ofFn fun j => x (σ j)).take (σ.symm i)).prod * v
          * ((List.ofFn fun j => x (σ j)).drop ((σ.symm i : ℕ) + 1)).prod := by
  have h : (List.ofFn fun j => Function.update x i v (σ j))
      = (List.ofFn fun j => x (σ j)).set (σ.symm i) v := by
    apply List.ext_getElem
    · simp
    · intro k h1 h2
      have hk : k < r := by simpa using h1
      simp only [List.getElem_ofFn, List.getElem_set, Function.update_apply]
      by_cases hk' : (σ.symm i : ℕ) = k
      · have h3 : σ ⟨k, hk⟩ = i := by
          rw [← Equiv.eq_symm_apply]; exact Fin.ext hk'.symm
        simp [hk', h3]
      · have h3 : σ ⟨k, hk⟩ ≠ i := by
          intro h; apply hk'; rw [← h]; simp
        simp [hk', h3]
  rw [h, List.prod_set]
  simp

lemma stdPoly_update_add {r : ℕ} (x : Fin r → R) (i : Fin r) (u v : R) :
    stdPoly (Function.update x i (u + v))
      = stdPoly (Function.update x i u) + stdPoly (Function.update x i v) := by
  unfold stdPoly
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [ofFn_update_prod, ofFn_update_prod, ofFn_update_prod, ← smul_add]
  congr 1
  rw [mul_add, add_mul]

lemma stdPoly_shift {r : ℕ} (hr : Even r) (x : Fin r → R) (i : Fin r) (c : R)
    (hc : ∀ z : R, Commute c z) :
    stdPoly (Function.update x i (x i + c)) = stdPoly x := by
  rw [stdPoly_update_add, Function.update_eq_self,
    stdPoly_central_zero hr (Function.update x i c) i (by simpa using hc), add_zero]

lemma stdPoly_shift_all {r : ℕ} (hr : Even r) (x c : Fin r → R)
    (hc : ∀ i, ∀ z : R, Commute (c i) z) (s : Finset (Fin r)) :
    stdPoly (fun j => if j ∈ s then x j + c j else x j) = stdPoly x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have e : (fun j => if j ∈ insert i s then x j + c j else x j)
        = Function.update (fun j => if j ∈ s then x j + c j else x j) i
            ((fun j => if j ∈ s then x j + c j else x j) i + c i) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [hi]
      · simp [hj]
    rw [e, stdPoly_shift hr _ i (c i) (hc i), ih]

end OMAaux44799

theorem OMA.solution : type_of% @OMA.S_mo_44799.main := by
  intro k _ n r hr A α
  have h := OMAaux44799.stdPoly_shift_all hr A
    (fun i => α i • (1 : Matrix (Fin n) (Fin n) k))
    (fun i z => by
      rw [← Algebra.algebraMap_eq_smul_one]
      exact Algebra.commute_algebraMap_left (α i) z) Finset.univ
  simpa using h
