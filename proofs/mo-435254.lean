import OMAStatements.S_mo_435254

namespace OMA.S_mo_435254
open Finset Matrix MvPolynomial

noncomputable section

def Amat {n : ℕ} (e : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => factEntry (e i) j

lemma strictMono_ge {n : ℕ} (e : Fin n → ℕ) (he : StrictMono e) (i : Fin n) : i.val ≤ e i := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih (by omega)
    have h2 : e ⟨k, by omega⟩ < e ⟨k+1, hk⟩ := he (by simp [Fin.lt_def])
    simp at h1 ⊢; omega

lemma det_Amat_val (n : ℕ) : (Amat (fun i : Fin n => i.val)).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · apply Finset.prod_eq_one
    intro i _
    simp [Amat, factEntry]
  · intro i j hij
    simp only [Amat, Matrix.of_apply, factEntry]
    have : i < j := hij
    rw [if_neg (by rw [Fin.lt_def] at this; omega)]

lemma L2 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (c : Fin n → ℚ) :
    ∑ i, (M.updateRow i (fun j => c j * M i j)).det = (∑ j, c j) * M.det := by
  simp only [Matrix.det_apply']
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  have : ∀ i, ∏ k, (M.updateRow i (fun j => c j * M i j)) (σ k) k = c (σ.symm i) * ∏ k, M (σ k) k := by
    intro i
    have h1 : ∀ k, (M.updateRow i (fun j => c j * M i j)) (σ k) k = (if k = σ.symm i then c k else 1) * M (σ k) k := by
      intro k
      rw [Matrix.updateRow_apply]
      by_cases h : σ k = i
      · subst h; simp
      · rw [if_neg h, if_neg]; · ring
        intro h'; apply h; rw [h']; simp
    simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp
  simp_rw [this]
  generalize (∏ k, M (σ k) k) = P
  generalize ((Equiv.Perm.sign σ : ℤ) : ℚ) = s
  rw [← Equiv.sum_comp σ.symm c, Finset.sum_mul]
  apply Finset.sum_congr rfl; intros; ring

lemma row_lower {n : ℕ} (e : Fin n → ℕ) (i : Fin n) (hi : 0 < e i) :
    Amat (lower e i) = (Amat e).updateRow i (fun j => ((e i : ℚ) - j) * Amat e i j) := by
  ext k j
  rw [Matrix.updateRow_apply]
  by_cases hk : k = i
  · subst hk
    simp only [if_true, Amat, Matrix.of_apply, lower, Function.update_self, factEntry]
    by_cases h1 : j.val ≤ e k - 1
    · rw [if_pos h1, if_pos (by omega)]
      have hc : ((e k : ℚ) - (j.val : ℚ)) = ((e k - 1 - j.val : ℕ) : ℚ) + 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      have : e k - j.val = (e k - 1 - j.val) + 1 := by omega
      rw [this, Nat.factorial_succ, hc]
      have : ((e k - 1 - j.val).factorial : ℚ) ≠ 0 := by positivity
      have : ((e k - 1 - j.val : ℕ) : ℚ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
    · rw [if_neg h1]
      by_cases h2 : j.val ≤ e k
      · rw [if_pos h2]
        have : j.val = e k := by omega
        rw [this]; simp
      · rw [if_neg h2]; simp
  · rw [if_neg hk]
    simp [Amat, lower, Function.update_of_ne hk]

lemma key {n : ℕ} (e : Fin n → ℕ) (he : StrictMono e) :
    (boxes e : ℚ) * (Amat e).det =
      ∑ i, ((Amat e).updateRow i (fun j => ((e i : ℚ) - j) * Amat e i j)).det := by
  have h1 : ∀ i, ((Amat e).updateRow i (fun j => ((e i : ℚ) - j) * Amat e i j)).det
      = (e i : ℚ) * (Amat e).det + ((Amat e).updateRow i (fun j : Fin n => (-(j.val : ℚ)) * Amat e i j)).det := by
    intro i
    have : (fun j : Fin n => ((e i : ℚ) - j) * Amat e i j) = (e i : ℚ) • (Amat e i : Fin n → ℚ) + (fun j : Fin n => (-(j.val : ℚ)) * Amat e i j) := by
      ext j; simp; ring
    rw [this, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
  simp_rw [h1]
  rw [Finset.sum_add_distrib, L2 (Amat e) (fun j : Fin n => -(j.val : ℚ)), ← Finset.sum_mul, ← add_mul]
  congr 1
  unfold boxes
  push_cast
  rw [Finset.sum_congr rfl (fun i _ => Nat.cast_sub (strictMono_ge e he i))]
  simp only [sub_eq_add_neg]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]

lemma term_zero {n : ℕ} (e : Fin n → ℕ) (he : StrictMono e) (i : Fin n) (hi : ¬ available e i) :
    ((Amat e).updateRow i (fun j => ((e i : ℚ) - j) * Amat e i j)).det = 0 := by
  by_cases h0 : e i = 0
  · apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    rw [Matrix.updateRow_self]
    simp only [Amat, Matrix.of_apply, factEntry, h0]
    by_cases hj : j.val ≤ 0
    · have : j.val = 0 := by omega
      simp [this]
    · simp [hj]
  · have hpos : 0 < e i := by omega
    have hns : ¬ StrictMono (lower e i) := fun h => hi ⟨hpos, h⟩
    -- find a with e a = e i - 1
    have : ∃ a, a ≠ i ∧ e a = e i - 1 := by
      by_contra hcon
      push Not at hcon
      apply hns
      intro a b hab
      simp only [lower]
      by_cases ha : a = i
      · subst ha
        rw [Function.update_self, Function.update_of_ne (ne_of_gt hab)]
        have := he hab; omega
      · rw [Function.update_of_ne ha]
        by_cases hb : b = i
        · subst hb
          rw [Function.update_self]
          have := he hab; have := hcon a ha; omega
        · rw [Function.update_of_ne hb]; exact he hab
    obtain ⟨a, hai, hea⟩ := this
    rw [← row_lower e i hpos]
    apply Matrix.det_zero_of_row_eq hai.symm
    ext j
    simp [Amat, lower, Function.update_of_ne hai, hea]

lemma card_succ {n : ℕ} (d : ℕ) (e : Fin n → ℕ) [DecidablePred (available e)] :
    Fintype.card (Filling (d+1) e) = ∑ i : {j : Fin n // available e j}, Fintype.card (Filling d (lower e i.val)) := by
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.refl _)

lemma card_zero {n : ℕ} (e : Fin n → ℕ) :
    Fintype.card (Filling 0 e) = if e = Fin.val then 1 else 0 := by
  rw [show Fintype.card (Filling 0 e) = Fintype.card (Fin (if e = Fin.val then 1 else 0)) from
    Fintype.card_congr (Equiv.refl _)]
  simp

lemma boxes_lower {n : ℕ} (e : Fin n → ℕ) (i : Fin n) (hi : available e i) (_he : StrictMono e) :
    boxes (lower e i) + 1 = boxes e := by
  unfold boxes
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have : ∑ x ∈ univ.erase i, (lower e i x - x.val) = ∑ x ∈ univ.erase i, (e x - x.val) := by
    apply Finset.sum_congr rfl
    intro x hx
    simp [lower, Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this]
  simp only [lower, Function.update_self]
  have h1 := strictMono_ge (lower e i) hi.2 i
  simp only [lower, Function.update_self] at h1
  have := hi.1
  omega

theorem FC {n : ℕ} : ∀ d (e : Fin n → ℕ), StrictMono e → boxes e = d →
    (Fintype.card (Filling d e) : ℚ) = (d.factorial : ℚ) * (Amat e).det := by
  intro d
  induction d with
  | zero =>
    intro e he hb
    have : e = Fin.val := by
      funext i
      have h1 := strictMono_ge e he i
      unfold boxes at hb
      have := (Finset.sum_eq_zero_iff.mp hb) i (Finset.mem_univ _)
      omega
    subst this
    rw [card_zero, if_pos rfl]
    rw [show (Fin.val : Fin n → ℕ) = fun i => i.val from rfl, det_Amat_val]; simp
  | succ d ih =>
    intro e he hb
    classical
    rw [card_succ]
    push_cast
    rw [Finset.sum_congr rfl (fun i _ => ih (lower e i.val) i.2.2 (by have := boxes_lower e i.val i.2 he; omega))]
    rw [← Finset.mul_sum, Nat.factorial_succ]
    push_cast
    rw [mul_comm ((d:ℚ)+1), mul_assoc]
    congr 1
    have hk := key e he
    rw [hb] at hk
    push_cast at hk
    rw [hk]
    rw [← Fintype.sum_subtype_add_sum_subtype (available e)]
    rw [(Finset.sum_eq_zero (fun i _ => term_zero e he i.val i.2) : ∑ i : {x // ¬ available e x}, ((Amat e).updateRow i.val (fun j => ((e i.val : ℚ) - j) * Amat e i.val j)).det = 0), add_zero]
    apply Finset.sum_congr rfl
    intro i _
    rw [row_lower e i.val i.2.1]

lemma L1 {m k R : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] [CommRing R]
    (P : Matrix m k R) (Q : Matrix k m R) :
    (P * Q).det = ∑ f : m → k, (P.submatrix id f).det * ∏ i, Q (f i) i := by
  simp only [Matrix.det_apply', Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro f _
  apply Finset.sum_congr rfl; intro σ _
  rw [Finset.prod_mul_distrib]
  simp only [Matrix.submatrix_apply, id]
  ring

lemma mono_iff {n : ℕ} (g : Fin n → Fin n) :
    (∑ i, Finsupp.single (g i) 1 = ones n) ↔ Function.Injective g := by
  constructor
  · intro h
    by_contra hg
    have hs : ¬ Function.Surjective g := fun hs => hg (Finite.injective_iff_surjective.mpr hs)
    simp only [Function.Surjective, not_forall] at hs
    obtain ⟨j, hj⟩ := hs
    have := congrArg (fun F => F j) h
    simp only [ones, Finsupp.finsetSum_apply, Finsupp.single_apply] at this
    rw [Finset.sum_eq_zero (fun i _ => if_neg (fun h' => hj ⟨i, h'⟩))] at this
    simp at this
  · intro hg
    unfold ones
    exact Equiv.sum_comp (Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)) (fun j => Finsupp.single j 1)

def Gm {n : ℕ} (f : Fin n → Slot n) : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i k => factEntry (f k) i

lemma coeff_det_kernel {K : Type} [CommRing K] [Algebra ℚ K] {n : ℕ} (x : Fin n → K) :
    MvPolynomial.coeff (ones n) (kernel x).det =
      ∑ f : Fin n → Slot n, (if Function.Injective (color ∘ f) then
        algebraMap ℚ K (Gm f).det * ∏ i, hEntry (List.ofFn x) (f i) i else 0) := by
  set P : Matrix (Fin n) (Slot n) (MvPolynomial (Fin n) K) :=
    Matrix.of fun i r => C (algebraMap ℚ K (factEntry r i)) with hP
  set Q : Matrix (Slot n) (Fin n) (MvPolynomial (Fin n) K) :=
    Matrix.of fun r j => X (color r) * C (hEntry (List.ofFn x) r j) with hQ
  have hk : kernel x = P * Q := by
    refine Matrix.ext fun i j => ?_
    simp only [kernel, hP, hQ, Matrix.mul_apply, Matrix.of_apply, map_mul]
    apply Finset.sum_congr rfl; intros; ring
  rw [hk, L1, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro f _
  have h1 : (P.submatrix id f).det = C (algebraMap ℚ K (Gm f).det) := by
    rw [← RingHom.comp_apply, RingHom.map_det]
    congr 1
  have h2 : ∏ i, Q (f i) i = C (∏ i, hEntry (List.ofFn x) (f i) i) *
      monomial (∑ i, Finsupp.single (color (f i)) 1) 1 := by
    simp only [hQ, Matrix.of_apply, Finset.prod_mul_distrib, map_prod, MvPolynomial.monomial_sum_one]
    rw [mul_comm]
    rfl
  rw [h1, h2, ← mul_assoc, ← map_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
  have := mono_iff (color ∘ f)
  simp only [Function.comp] at this
  by_cases hi : Function.Injective (color ∘ f)
  · rw [if_pos (this.mpr hi), if_pos hi, mul_one]
  · rw [if_neg (fun h => hi (this.mp h)), if_neg hi, mul_zero]

lemma color_val {n : ℕ} (r : Slot n) :
    (color r).val = if r.val < n then r.val else 2*n-1-r.val := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) r
  · simp [color, Fin.addCases_left]
  · simp only [color, Fin.addCases_right, Fin.val_rev, Fin.val_natAdd]
    rw [if_neg (by omega)]; omega

lemma color_eq {n : ℕ} (a b : Slot n) (h : color a = color b) :
    a = b ∨ b.val = 2*n-1-a.val := by
  have := congrArg Fin.val h
  rw [color_val, color_val] at this
  have ha := a.isLt; have hb := b.isLt
  split_ifs at this <;> first | (left; ext; omega) | (right; omega)

lemma color_rev {n : ℕ} (a : Slot n) : color (Fin.revPerm a) = color a := by
  ext
  rw [color_val, color_val]
  simp only [Fin.revPerm_apply, Fin.val_rev]
  have ha := a.isLt
  split_ifs <;> omega

lemma sc_iff {n : ℕ} (S : Diagram n) :
    transpose S = S ↔ Set.InjOn color (S.val : Set (Slot n)) := by
  have hmem : ∀ r, r ∈ (transpose S).val ↔ Fin.revPerm r ∉ S.val := by
    intro r
    simp only [transpose]
    rw [Finset.mem_map_equiv]
    simp
  constructor
  · intro h a ha b hb hab
    by_contra hne
    rcases color_eq a b hab with h1 | h1
    · exact hne h1
    · have : b = Fin.revPerm a := by ext; simp only [Fin.revPerm_apply, Fin.val_rev]; omega
      have h2 := (hmem a).mp (by rw [h]; exact ha)
      exact h2 (this ▸ hb)
  · intro h
    apply Subtype.ext
    ext r
    rw [hmem r]
    have hne : Fin.revPerm r ≠ r := by
      intro h'
      have := congrArg Fin.val h'
      simp only [Fin.revPerm_apply, Fin.val_rev] at this
      omega
    constructor
    · intro hr
      by_contra hr'
      have himg : (S.val.image color) = univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_image_of_injOn h, S.property, Fintype.card_fin]
      have : color r ∈ S.val.image color := by rw [himg]; exact mem_univ _
      obtain ⟨t, ht, htc⟩ := Finset.mem_image.mp this
      rcases color_eq r t htc.symm with h1 | h1
      · exact hr' (h1 ▸ ht)
      · have : t = Fin.revPerm r := by ext; simp only [Fin.revPerm_apply, Fin.val_rev]; omega
        exact hr (this ▸ ht)
    · intro hr hr2
      exact hne (h hr2 hr (color_rev r))

def posE {n : ℕ} (S : Diagram n) : Fin n → Slot n := fun i => S.val.orderEmbOfFin S.property i

lemma range_posE {n : ℕ} (S : Diagram n) : Set.range (posE S) = (S.val : Set (Slot n)) :=
  Finset.range_orderEmbOfFin _ _

lemma posE_inj {n : ℕ} (S : Diagram n) : Function.Injective (posE S) :=
  (S.val.orderEmbOfFin S.property).injective

lemma reindex {K : Type} [AddCommMonoid K] {n : ℕ} (T : (Fin n → Slot n) → K) :
    ∑ f : Fin n → Slot n, (if Function.Injective (color ∘ f) then T f else 0) =
      ∑ S : Diagram n, (if transpose S = S then ∑ σ : Equiv.Perm (Fin n), T (posE S ∘ σ) else 0) := by
  rw [← Finset.sum_filter]
  have : ∑ S : Diagram n, (if transpose S = S then ∑ σ : Equiv.Perm (Fin n), T (posE S ∘ σ) else 0)
      = ∑ p ∈ (univ.filter (fun S : Diagram n => transpose S = S)) ×ˢ (univ : Finset (Equiv.Perm (Fin n))),
          T (posE p.1 ∘ p.2) := by
    rw [Finset.sum_product, Finset.sum_filter]
  rw [this]
  symm
  apply Finset.sum_nbij (fun p => posE p.1 ∘ p.2)
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp ⊢
    have h := (sc_iff p.1).mp hp
    intro a b hab
    apply p.2.injective
    apply posE_inj p.1
    apply h (by rw [← range_posE]; exact ⟨_, rfl⟩) (by rw [← range_posE]; exact ⟨_, rfl⟩) hab
  · rintro ⟨S, σ⟩ _ ⟨T', τ⟩ _ heq
    simp only at heq
    have hST : S = T' := by
      apply Subtype.ext
      apply Finset.coe_injective
      rw [← range_posE, ← range_posE]
      rw [← σ.surjective.range_comp (posE S), ← τ.surjective.range_comp (posE T'), heq]
    subst hST
    have : σ = τ := by
      ext k
      have := congrFun heq k
      simp only [Function.comp] at this
      rw [posE_inj S this]
    rw [this]
  · intro f hf
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf
    have finj : Function.Injective f := Function.Injective.of_comp hf
    let S : Diagram n := ⟨univ.image f, by rw [Finset.card_image_of_injective _ finj]; simp⟩
    have hS : transpose S = S := by
      rw [sc_iff]
      intro a ha b hb hab
      simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ha hb
      obtain ⟨i, rfl⟩ := ha
      obtain ⟨j, rfl⟩ := hb
      rw [hf hab]
    have hmemS : ∀ k, f k ∈ Set.range (posE S) := by
      intro k; rw [range_posE]; simp [S]
    choose g hg using hmemS
    have ginj : Function.Injective g := by
      intro a b hab
      apply finj
      rw [← hg a, ← hg b, hab]
    refine ⟨(S, Equiv.ofBijective g (Finite.injective_iff_bijective.mp ginj)), ?_, ?_⟩
    · simp [hS]
    · funext k
      simp [hg]
  · intros; rfl

lemma inner_sum_S {K : Type} [CommRing K] [Algebra ℚ K] {n : ℕ} (x : Fin n → K) (S : Diagram n) :
    ∑ σ : Equiv.Perm (Fin n), algebraMap ℚ K (Gm (posE S ∘ σ)).det *
        ∏ i, hEntry (List.ofFn x) ((posE S ∘ σ) i) i =
      algebraMap ℚ K (Amat (positions S)).det * schur (List.ofFn x) S := by
  have hG : ∀ σ : Equiv.Perm (Fin n), Gm (posE S ∘ σ) = ((Amat (positions S)).submatrix σ id)ᵀ := by
    intro σ
    refine Matrix.ext fun i k => ?_
    rfl
  simp_rw [hG, Matrix.det_transpose, Matrix.det_permute, map_mul, map_intCast]
  unfold schur
  rw [Matrix.det_apply' (Matrix.of fun i j : Fin n => hEntry (List.ofFn x) (positions S i) j.val), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Matrix.of_apply, Function.comp, positions, posE]
  ring


end
end OMA.S_mo_435254

open OMA.S_mo_435254 in
theorem OMA.solution : type_of% @OMA.S_mo_435254.main := by
  intro K _ _ n x
  rw [coeff_det_kernel, reindex]
  apply Finset.sum_congr rfl
  intro S _
  split_ifs with h
  · rw [inner_sum_S]
    congr 1
    have hmono : StrictMono (positions S) := by
      intro a b hab
      simp only [positions]
      exact (S.val.orderEmbOfFin S.property).strictMono hab
    rw [FC _ _ hmono rfl]
    congr 1
    have : ((boxes (positions S)).factorial : ℚ) ≠ 0 := by positivity
    field_simp
  · rfl

