import OMAStatements.S_mo_511288

/-!
Credit: @Aranduil. Source: https://mathoverflow.net/questions/511288
The tests and the example are those in @Eloitor's formalization. For background
see Peluse and Soundararajan, arXiv:2603.28510, and Miller and Scheinerman,
arXiv:2310.07500.

We prove the three finite statements and reduce the two limits to the Type I
asymptotic and a one-sided upper estimate for the total number of zeros.

The argument works directly with coefficients of the alternant times power
sums. Nonzero coefficients have distinct exponent labels. Removing a part d
lowers one label by d. If t divides d, the multiset of residues is unchanged
and the sum of the quotients decreases by d/t. In each residue class, count
the positions below a label and subtract the occupied ones. The remaining
positions are precisely the cells with hook length divisible by t.

For the sign twist we use two label vectors e and f. In the interval from 0
through 2n-1 the second vector, reflected in the midpoint, fills the holes
of the first. Each admissible term in the coefficient recurrence exchanges
a pair of labels, one of each kind. This proves the conjugation relation by
induction on the power sums. For a self-conjugate shape the sign of the
combined permutation is the parity of the number of cells.
-/

namespace OMA.R_mo_511288_R1

open OMA.S_mo_511288
open MvPolynomial Finset Equiv
open Matrix hiding row col
variable {n : ℕ}

lemma typeI_stanley (p q : Nat.Partition n) : typeI p q → stanley p q := by
  rintro ⟨t,ht,_,hh⟩
  have hm : t ∈ q.parts.filter (fun k => t ∣ k) := Multiset.mem_filter.mpr ⟨ht,dvd_refl t⟩
  refine ⟨t,q.parts_pos ht,?_⟩
  rw [hh,mul_zero]
  exact (q.parts_pos ht).trans_le (Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ hm)

lemma delta_det (n : ℕ) :
    ∃ c : ℤ, (∏ i : Fin n, ∏ j ∈ univ.filter (fun j : Fin n => i < j), ((X i : MvPolynomial (Fin n) ℤ) - X j)) =
      C c * (vandermonde (fun i : Fin n => (X i : MvPolynomial (Fin n) ℤ))).det := by
  refine ⟨∏ i : Fin n, ∏ _j ∈ Ioi i, (-1:ℤ), ?_⟩
  rw [det_vandermonde,map_prod,← prod_mul_distrib]
  refine prod_congr rfl ?_
  intro i _
  rw [map_prod,← prod_mul_distrib]
  refine prod_congr (by ext j; simp) ?_
  intro j hj
  simp

lemma alter_v (σ : Perm (Fin n)) :
    rename σ (vandermonde (fun i : Fin n => (X i : MvPolynomial (Fin n) ℤ))).det =
      (Perm.sign σ : ℤ) • (vandermonde (fun i : Fin n => (X i : MvPolynomial (Fin n) ℤ))).det := by
  let v : Fin n → MvPolynomial (Fin n) ℤ := fun i => X i
  have h : rename σ (vandermonde v).det =
      ((vandermonde v).submatrix σ id).det := by
    refine (RingHom.map_det (rename (R := ℤ) σ).toRingHom (vandermonde v)).trans ?_
    apply congrArg Matrix.det
    ext i j : 2
    simp [vandermonde_apply, v]
  rw [show rename σ (vandermonde (fun i : Fin n => (X i : MvPolynomial (Fin n) ℤ))).det = _ from h,det_permute]
  simp [zsmul_eq_mul,v]

lemma alter_poly (σ : Perm (Fin n)) (r : Multiset ℕ) :
    rename σ ((vandermonde (fun i : Fin n => (X i : MvPolynomial (Fin n) ℤ))).det *
      (r.map (fun k : ℕ => ∑ i : Fin n, (X i : MvPolynomial (Fin n) ℤ) ^ k)).prod) =
    (Perm.sign σ : ℤ) • ((vandermonde (fun i : Fin n => (X i : MvPolynomial (Fin n) ℤ))).det *
      (r.map (fun k : ℕ => ∑ i : Fin n, (X i : MvPolynomial (Fin n) ℤ) ^ k)).prod) := by
  have hs (k : ℕ) : rename σ (∑ i : Fin n, (X i : MvPolynomial (Fin n) ℤ) ^ k) =
      ∑ i : Fin n, (X i : MvPolynomial (Fin n) ℤ) ^ k := by
    simp only [map_sum,map_pow,rename_X]
    exact Equiv.sum_comp σ (fun i => (X i : MvPolynomial (Fin n) ℤ)^k)
  have he : rename σ (r.map (fun k : ℕ => ∑ i : Fin n, (X i : MvPolynomial (Fin n) ℤ) ^ k)).prod =
      (r.map (fun k : ℕ => ∑ i : Fin n, (X i : MvPolynomial (Fin n) ℤ) ^ k)).prod := by
    induction r using Multiset.induction_on with
    | empty => simp
    | cons k r ih => simp only [Multiset.map_cons, Multiset.prod_cons, map_mul,hs,ih]
  rw [map_mul,alter_v,he,smul_mul_assoc]

/-- Alternation of the coefficient indexed by a vector of exponents. -/
lemma permutation_rule (e : Fin n → ℕ) (σ : Perm (Fin n)) (r : Multiset ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm (e ∘ σ))
      ((vandermonde (fun i : Fin n => (X i : MvPolynomial (Fin n) ℤ))).det *
        (r.map (fun k : ℕ => ∑ i : Fin n, (X i : MvPolynomial (Fin n) ℤ) ^ k)).prod) =
    (Perm.sign σ : ℤ) *
    coeff (Finsupp.equivFunOnFinite.symm e)
      ((vandermonde (fun i : Fin n => (X i : MvPolynomial (Fin n) ℤ))).det *
        (r.map (fun k : ℕ => ∑ i : Fin n, (X i : MvPolynomial (Fin n) ℤ) ^ k)).prod) := by
  have h := coeff_rename_mapDomain σ σ.injective
    ((vandermonde (fun i : Fin n => (X i : MvPolynomial (Fin n) ℤ))).det *
      (r.map (fun k : ℕ => ∑ i : Fin n, (X i : MvPolynomial (Fin n) ℤ) ^ k)).prod) (Finsupp.equivFunOnFinite.symm (e ∘ σ))
  have he : Finsupp.mapDomain σ (Finsupp.equivFunOnFinite.symm (e ∘ σ)) = (Finsupp.equivFunOnFinite.symm e) := by
    ext i
    rw [Finsupp.mapDomain_equiv_apply]
    simp
  rw [he,alter_poly,coeff_smul] at h
  exact h.symm

lemma high_zero (e : Fin n → ℕ) (i : Fin n) (hi : n ≤ e i) :
    coeff (Finsupp.equivFunOnFinite.symm e) (vandermonde (fun i : Fin n => (X i : MvPolynomial (Fin n) ℤ))).det = 0 := by
  rw [← det_transpose,det_apply,coeff_sum]
  apply sum_eq_zero
  intro σ _
  rw [coeff_smul]
  simp only [transpose_apply, vandermonde_apply]
  rw [coeff_prod_X_pow,if_neg,smul_zero]
  intro eq
  have he := DFunLike.congr_fun eq i
  rw [Finsupp.indicator_of_mem (mem_univ i)] at he
  simp at he
  omega

lemma coeff_step (e : Fin n → ℕ) (d : ℕ) (r : Multiset ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm e)
      ((vandermonde (fun i : Fin n => (X i : MvPolynomial (Fin n) ℤ))).det *
       ((d ::ₘ r).map (fun k : ℕ => ∑ i : Fin n, (X i : MvPolynomial (Fin n) ℤ) ^ k)).prod) =
    ∑ i : Fin n, if d ≤ e i then
      coeff (Finsupp.equivFunOnFinite.symm (Function.update e i (e i - d)))
        ((vandermonde (fun i : Fin n => (X i : MvPolynomial (Fin n) ℤ))).det *
          (r.map (fun k : ℕ => ∑ i : Fin n, (X i : MvPolynomial (Fin n) ℤ) ^ k)).prod) else 0 := by
  rw [Multiset.map_cons, Multiset.prod_cons, mul_comm _ (Multiset.prod _),
    ← mul_assoc, mul_sum, coeff_sum]
  apply sum_congr rfl
  intro i _
  have sub : (Finsupp.equivFunOnFinite.symm e) - Finsupp.single i d =
      Finsupp.equivFunOnFinite.symm (Function.update e i (e i-d)) := by
    ext j
    rw [Finsupp.tsub_apply]
    by_cases h : j = i
    · subst j; simp
    · simp [Function.update_of_ne h, Finsupp.single_eq_of_ne h]
  rw [X_pow_eq_monomial, coeff_mul_monomial']
  simp [Finsupp.single_le_iff, sub]

lemma exponents_inj (e : Fin n → ℕ) (r : Multiset ℕ)
    (hne : coeff (Finsupp.equivFunOnFinite.symm e)
      ((vandermonde (fun i : Fin n => (X i : MvPolynomial (Fin n) ℤ))).det *
        ((r).map (fun k : ℕ => ∑ i : Fin n, (X i : MvPolynomial (Fin n) ℤ) ^ k)).prod) ≠ 0) : Function.Injective e := by
  intro i j he
  by_contra ne
  have hh : e ∘ Equiv.swap i j = e := by
    funext a
    by_cases u : a = i
    · simp [u,he]
    by_cases v : a = j
    · simp [v,he]
    simp [Equiv.swap_apply_of_ne_of_ne u v]
  have hw := permutation_rule e (Equiv.swap i j) r
  rw [hh,Perm.sign_swap ne] at hw
  simp at hw
  exact hne (by omega)

/-- Each unordered pair of labels in the same residue class contributes one occupied position. -/
lemma twice_rank (e : Fin n → ℕ) (t : ℕ) (hin : Function.Injective e) :
    2 * (∑ i : Fin n, (univ.filter fun j : Fin n => e j < e i ∧ e j ≡ e i [MOD t]).card) =
    (∑ i : Fin n, ∑ j : Fin n, if i ≠ j ∧ e j ≡ e i [MOD t] then (1:ℕ) else 0) := by
  classical
  let F (i j : Fin n) : ℕ := if e j < e i ∧ e j ≡ e i [MOD t] then 1 else 0
  have ee (i : Fin n) :
      (univ.filter fun j : Fin n => e j < e i ∧ e j ≡ e i [MOD t]).card =
        ∑ j : Fin n, F i j := by simp [F]
  simp_rw [ee]
  rw [two_mul]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : i = j
  · subst j; simp [F]
  have hi := hin.ne h
  have sym : e i ≡ e j [MOD t] ↔ e j ≡ e i [MOD t] := ⟨.symm,.symm⟩
  rcases lt_or_gt_of_ne hi with hv|hv
  · simp [F,h,hv,hv.not_gt,sym]
  · simp [F,h,hv,hv.not_gt,sym]

lemma same_slots (t x : ℕ) (ht : 0 < t) :
    ((range x).filter fun a => a ≡ x [MOD t]).card = x/t := by
  symm
  rw [← card_range (x/t)]
  refine card_bij (fun i _ => x%t+t*i) ?_ ?_ ?_
  · intro i hi
    have hu : t*i < t*(x/t) := Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) ht
    rw [mem_filter, mem_range]
    refine ⟨by have := Nat.mod_add_div x t; omega,?_⟩
    unfold Nat.ModEq
    simp
  · intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left ht (Nat.add_left_cancel he)
  · intro a ha
    obtain ⟨h,h'⟩ := mem_filter.mp ha
    have ll := mem_range.mp h
    change a%t = x%t at h'
    have r := Nat.mod_add_div a t
    rw [h'] at r
    refine ⟨a/t,mem_range.mpr ?_,r⟩
    exact Nat.lt_of_mul_lt_mul_left (show t*(a/t)<t*(x/t) by have := Nat.mod_add_div x t;omega)

lemma rank_le (e : Fin n → ℕ) (t : ℕ) (ht : 0 < t) (hin : Function.Injective e) :
    (∑ i : Fin n, (univ.filter fun j : Fin n => e j < e i ∧ e j ≡ e i [MOD t]).card) ≤
      (∑ i : Fin n, e i / t) := by
  apply sum_le_sum
  intro i _
  rw [← same_slots t (e i) ht]
  apply card_le_card_of_injOn e
  · intro j hj
    have hh := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_range.mpr hh.1,hh.2⟩
  · exact hin.injOn

lemma move_rank (e f : Fin n → ℕ) (t : ℕ) (ie : Function.Injective e)
    (jf : Function.Injective f) (res : ∀ i, e i ≡ f i [MOD t]) :
    (∑ i : Fin n, (univ.filter fun j : Fin n => e j < e i ∧ e j ≡ e i [MOD t]).card) =
      (∑ i : Fin n, (univ.filter fun j : Fin n => f j < f i ∧ f j ≡ f i [MOD t]).card) := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [twice_rank e t ie,twice_rank f t jf]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have eq : e j ≡ e i [MOD t] ↔ f j ≡ f i [MOD t] :=
    ⟨fun h => (res j).symm.trans (h.trans (res i)),fun h => (res j).trans (h.trans (res i).symm)⟩
  simp only [eq]

lemma move_weight (e : Fin n → ℕ) (i : Fin n) (d t : ℕ)
    (ht : 0 < t) (hd : t ∣ d) (he : d ≤ e i) :
    t*(∑ i : Fin n, e i / t) = d + t*
      (∑ j : Fin n, Function.update e i (e i-d) j / t) := by
  have move (j : Fin n) :
      e j / t = (if j=i then d/t else 0) + Function.update e i (e i-d) j / t := by
    by_cases h : j=i
    · subst j
      simp only [↓reduceIte,Function.update_self]
      obtain ⟨k,rfl⟩ := hd
      rw [Nat.mul_div_cancel_left _ ht,add_comm]
      rw [← Nat.add_mul_div_left _ _ ht, Nat.sub_add_cancel he]
    · simp [h]
  have h := sum_congr (s₁:=univ) rfl (fun j (_ : j ∈ univ) => move j)
  rw [h,sum_add_distrib, Finset.sum_ite_eq', if_pos (mem_univ i),mul_add,Nat.mul_div_cancel' hd]

lemma removable (e : Fin n → ℕ) (d : ℕ) (r : Multiset ℕ)
    (hne : coeff (Finsupp.equivFunOnFinite.symm e)
      ((vandermonde (fun i : Fin n => (X i : MvPolynomial (Fin n) ℤ))).det *
        ((d ::ₘ r).map (fun k : ℕ => ∑ i : Fin n, (X i : MvPolynomial (Fin n) ℤ) ^ k)).prod) ≠ 0) :
    ∃ i : Fin n, d ≤ e i ∧
      coeff (Finsupp.equivFunOnFinite.symm (Function.update e i (e i-d)))
      ((vandermonde (fun i : Fin n => (X i : MvPolynomial (Fin n) ℤ))).det *
        ((r).map (fun k : ℕ => ∑ i : Fin n, (X i : MvPolynomial (Fin n) ℤ) ^ k)).prod) ≠ 0 := by
  rw [coeff_step] at hne
  by_contra! h
  apply hne
  apply sum_eq_zero
  intro i _
  split
  · exact h i (by assumption)
  · rfl

/-- Remove the selected parts first, without changing the rank sum. -/
lemma weight_bound (t : ℕ) (ht : 0 < t) (e : Fin n → ℕ) (a r : Multiset ℕ)
    (div : ∀ d ∈ a, t ∣ d)
    (hne : coeff (Finsupp.equivFunOnFinite.symm e)
      ((vandermonde (fun i : Fin n => (X i : MvPolynomial (Fin n) ℤ))).det *
        ((a + r).map (fun k : ℕ => ∑ i : Fin n, (X i : MvPolynomial (Fin n) ℤ) ^ k)).prod) ≠ 0) :
    a.sum + t*(∑ i : Fin n, (univ.filter fun j : Fin n => e j < e i ∧ e j ≡ e i [MOD t]).card) ≤
    t*(∑ i : Fin n, e i / t) := by
  induction a using Multiset.induction_on generalizing e with
  | empty =>
    simp only [Multiset.sum_zero,zero_add]
    exact Nat.mul_le_mul_left _ (rank_le e t ht (exponents_inj e _ hne))
  | cons d a ih =>
    rw [Multiset.cons_add] at hne
    obtain ⟨i,hi,rem⟩ := removable e d _ hne
    let f := Function.update e i (e i-d)
    have hd := div d (by simp)
    have sub := ih f (fun k h => div k (by simp [h])) rem
    have same : ∀ j, e j ≡ f j [MOD t] := by
      intro j
      by_cases hj : j=i
      · subst j
        have h0 := Nat.modEq_zero_iff_dvd.mpr hd
        have h := Nat.ModEq.sub hi (Nat.zero_le (e i)) (Nat.ModEq.refl (e i)) h0
        rw [Nat.sub_zero] at h
        simpa [f] using h.symm
      · simp [f, hj, Nat.ModEq.refl]
    rw [move_rank e f t (exponents_inj e _ hne) (exponents_inj f _ rem) same,
      move_weight e i d t ht hd hi,Multiset.sum_cons,add_assoc]
    exact Nat.add_le_add_left sub _

lemma row_filter (l : List ℕ) (hl : l.Pairwise (· ≥ ·)) (i j : ℕ) :
    j < l[i]?.getD 0 ↔ i < (l.filter (fun v => decide (j < v))).length := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    obtain ⟨le,pw⟩ := List.pairwise_cons.mp hl
    by_cases ha : j < a
    · cases i with
      | zero => simp [ha]
      | succ i => simpa [ha] using ih pw i
    · have he : l.filter (fun v => decide (j < v)) = [] :=
        List.filter_eq_nil_iff.mpr (fun x hx => by have := le x hx; simp; omega)
      cases i with
      | zero => simp [ha,he]
      | succ i =>
        have h := ih pw i
        simp [he] at h
        simp [ha,he,h]

lemma cell_iff (p : Nat.Partition n) (i j : ℕ) :
    j < row p i ↔ i < col p j := by
  have hc : col p j = ((p.parts.sort (· ≥ ·)).filter (fun v => decide (j < v))).length := by
    unfold OMA.S_mo_511288.col
    conv_lhs => rw [← Multiset.sort_eq p.parts (· ≥ ·),Multiset.filter_coe,Multiset.coe_card]
  rw [hc]
  exact row_filter _ (Multiset.pairwise_sort _ _) _ _

lemma parts_length (l : Multiset ℕ) (h : ∀ i ∈ l, 0 < i) : l.card ≤ l.sum := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons a l ih =>
    have := ih (fun i hi => h i (by simp [hi]))
    have ha := h a (by simp)
    rw [Multiset.card_cons, Multiset.sum_cons]
    omega

lemma row_le (p : Nat.Partition n) (i : ℕ) : row p i ≤ n := by
  unfold OMA.S_mo_511288.row
  by_cases hi : i < (p.parts.sort (· ≥ ·)).length
  · rw [List.getElem?_eq_getElem hi,Option.getD_some]
    have hm : (p.parts.sort (· ≥ ·))[i] ∈ p.parts := by
      exact (Multiset.mem_sort _).mp (List.getElem_mem hi)
    exact (Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ hm).trans_eq p.parts_sum
  · rw [List.getElem?_eq_none (by omega)]
    simp

lemma col_le (p : Nat.Partition n) (j : ℕ) : col p j ≤ n := by
  have hl := (parts_length p.parts (fun _ h => p.parts_pos h)).trans_eq p.parts_sum
  exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans hl

lemma row_anti (p : Nat.Partition n) : Antitone (row p) := by
  intro i j h
  by_contra! hle
  have hu := (cell_iff p j (row p i)).mp hle
  exact lt_irrefl _ ((cell_iff p i _).mpr (h.trans_lt hu))

lemma col_anti (p : Nat.Partition n) : Antitone (col p) := by
  intro i j h
  by_contra! hle
  have hu := (cell_iff p (col p i) j).mpr hle
  exact lt_irrefl _ ((cell_iff p _ i).mp (h.trans_lt hu))

lemma beta_decreasing (p : Nat.Partition n) :
    StrictAnti (fun i : Fin n => row p i.val + (n-1-i.val)) := by
  intro i j h
  have := row_anti p h.le
  dsimp
  omega

lemma holes_increasing (p : Nat.Partition n) : StrictMono (fun j => n+j-col p j) := by
  intro i j h
  have := col_anti p h.le
  have := col_le p i
  have := col_le p j
  dsimp
  omega

/-- A row label is above a column hole precisely when the cell is present. -/
lemma bead_hole (p : Nat.Partition n) (i : Fin n) (j : ℕ) :
    (n+j-col p j < row p i.val + (n-1-i.val) ↔ j < row p i.val) ∧
      n+j-col p j ≠ row p i.val + (n-1-i.val) := by
  have := cell_iff p i.val j
  have := col_le p j
  omega

lemma full_set (e h : Fin n → ℕ) (ie : Function.Injective e) (ih : Function.Injective h)
    (dis : ∀ i j, e i ≠ h j) (be : ∀ i, e i < 2*n) (bh : ∀ j, h j < 2*n)
    (x : ℕ) (hx : x < 2*n) :
    (∃ i, e i = x) ∨ ∃ j, h j = x := by
  have hd : Disjoint (univ.image e) (univ.image h) := by
    rw [disjoint_left]
    intro a ha hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,hj⟩ := mem_image.mp hb
    exact dis i j hj.symm
  have allv : univ.image e ∪ univ.image h = range (2*n) := by
    apply eq_of_subset_of_card_le
    · intro a ha
      rw [mem_union] at ha
      rcases ha with ha|ha
      · obtain ⟨i,_,rfl⟩ := mem_image.mp ha
        exact mem_range.mpr (be i)
      · obtain ⟨i,_,rfl⟩ := mem_image.mp ha
        exact mem_range.mpr (bh i)
    · rw [card_union_of_disjoint hd,card_image_of_injective _ ie,card_image_of_injective _ ih]
      simp [two_mul]
  have hx' := mem_range.mpr hx
  rw [← allv] at hx'
  simpa using hx'

lemma slot_split (e h : Fin n → ℕ) (ie : Function.Injective e) (ih : Function.Injective h)
    (dis : ∀ i j, e i ≠ h j) (be : ∀ i, e i < 2*n) (bh : ∀ j, h j < 2*n)
    (t : ℕ) (ht : 0 < t) (i : Fin n) :
    e i / t =
      (univ.filter fun j : Fin n => e j < e i ∧ e j ≡ e i [MOD t]).card +
      (univ.filter fun j : Fin n => h j < e i ∧ h j ≡ e i [MOD t]).card := by
  let A := univ.filter fun j : Fin n => e j < e i ∧ e j ≡ e i [MOD t]
  let B := univ.filter fun j : Fin n => h j < e i ∧ h j ≡ e i [MOD t]
  have hd : Disjoint (A.image e) (B.image h) := by
    rw [disjoint_left]
    intro a ha hb
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha
    obtain ⟨v,_,hv⟩ := mem_image.mp hb
    exact dis u v hv.symm
  have eq : ((range (e i)).filter fun a => a ≡ e i [MOD t]) = A.image e ∪ B.image h := by
    ext x
    rw [mem_filter,mem_range,mem_union]
    constructor
    · rintro ⟨hx,hxt⟩
      rcases full_set e h ie ih dis be bh x (hx.trans (be i)) with ⟨j,rfl⟩ | ⟨j,rfl⟩
      · exact Or.inl (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hx,hxt⟩,rfl⟩)
      · exact Or.inr (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hx,hxt⟩,rfl⟩)
    · rintro (ha|hb)
      · obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
        exact (mem_filter.mp hu).2
      · obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
        exact (mem_filter.mp hu).2
  rw [← same_slots t _ ht,eq,card_union_of_disjoint hd,card_image_of_injective _ ie,
    card_image_of_injective _ ih]

lemma hole_card (p : Nat.Partition n) (i : Fin n) (t : ℕ) :
    (univ.filter fun j : Fin n =>
      n+j.val-col p j.val < row p i.val + (n-1-i.val) ∧
        n+j.val-col p j.val ≡ row p i.val + (n-1-i.val) [MOD t]).card =
    ((range (row p i.val)).filter fun j =>
      t ∣ row p i.val - (j+1) + (col p j - (i.val+1)) + 1).card := by
  have equ (j : ℕ) (hj : j < row p i.val) :
      n+j-col p j ≡ row p i.val + (n-1-i.val) [MOD t] ↔
      t ∣ row p i.val - (j+1) + (col p j - (i.val+1)) + 1 := by
    have hu := (cell_iff p i.val j).mp hj
    have hv := (bead_hole p i j).1.mpr hj
    have hl := col_le p j
    rw [Nat.modEq_iff_dvd' hv.le]
    rw [show row p i.val + (n-1-i.val) - (n+j-col p j) =
      row p i.val - (j+1) + (col p j - (i.val+1)) + 1 by omega]
  apply card_bij (fun j _ => j.val)
  · intro j hj
    obtain ⟨hl,hh⟩ := (mem_filter.mp hj).2
    have hu := (bead_hole p i j.val).1.mp hl
    exact mem_filter.mpr ⟨mem_range.mpr hu,(equ _ hu).mp hh⟩
  · intro j _ k _ h
    exact Fin.ext h
  · intro j hj
    obtain ⟨hl,hh⟩ := mem_filter.mp hj
    have hu := mem_range.mp hl
    exact ⟨⟨j,hu.trans_le (row_le p _)⟩,
      mem_filter.mpr ⟨mem_univ _,(bead_hole p i j).1.mpr hu,(equ _ hu).mpr hh⟩,rfl⟩

/-- The hook lengths are differences of occupied and unoccupied positions. -/
lemma hook_weight (p : Nat.Partition n) (t : ℕ) (ht : 0 < t)
    (e : Fin n → ℕ) (he : e = fun i => row p i.val + (n-1-i.val)) :
    (∑ i : Fin n, e i / t) =
      (∑ i : Fin n, (univ.filter fun j : Fin n => e j < e i ∧ e j ≡ e i [MOD t]).card) +
      hookCount p t := by
  let h (j : Fin n) := n+j.val-col p j.val
  have ie : Function.Injective e := he.symm ▸ (beta_decreasing p).injective
  have ih : Function.Injective h := fun _ _ eq => Fin.ext ((holes_increasing p).injective eq)
  have dis (i j : Fin n) : e i ≠ h j := by rw [he]; exact (bead_hole p i j.val).2.symm
  have be (i : Fin n) : e i < 2*n := by rw [he];dsimp;have := row_le p i.val;omega
  have bh (j : Fin n) : h j < 2*n := by unfold h;omega
  unfold hookCount
  rw [sum_range,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [slot_split e h ie ih dis be bh t ht i]
  congr 1
  rw [he]
  exact hole_card p i t

lemma normalized_zero (p q : Nat.Partition n)
    (e : Fin n → ℕ) (he : e = fun i => row p i.val + (n-1-i.val))
    (h : coeff (Finsupp.equivFunOnFinite.symm e)
      ((vandermonde (fun i : Fin n => (X i : MvPolynomial (Fin n) ℤ))).det *
        ((q.parts).map (fun k : ℕ => ∑ i : Fin n, (X i : MvPolynomial (Fin n) ℤ) ^ k)).prod) = 0) : chi p q = 0 := by
  obtain ⟨c,hc⟩ := delta_det n
  unfold chi
  dsimp only
  rw [hc,mul_assoc,coeff_C_mul,← he,h,mul_zero]

lemma stanley_zero (p q : Nat.Partition n) : stanley p q → chi p q = 0 := by
  rintro ⟨t,ht,lt⟩
  let e (i : Fin n) := row p i.val + (n-1-i.val)
  apply normalized_zero p q e rfl
  by_contra hne
  rw [← Multiset.filter_add_not (fun d => t ∣ d) q.parts] at hne
  have bound := weight_bound t ht e _ _ (fun d h => (Multiset.mem_filter.mp h).2) hne
  rw [hook_weight p t ht e rfl, mul_add] at bound
  exact (not_le_of_gt lt) (Nat.le_of_add_le_add_right (by rw [add_comm (t * _)];exact bound))

lemma witness : ∃ (n : ℕ) (p q : Nat.Partition n), detected p q ∧ ¬ stanley p q := by
  let p : Nat.Partition 5 := ⟨↑([3,1,1] : List ℕ), by simp, by decide⟩
  let q : Nat.Partition 5 := ⟨↑([2,1,1,1] : List ℕ), by simp, by decide⟩
  have he : p.parts.sort (· ≥ ·) = [3,1,1] := by
    change Multiset.sort (↑([3,1,1] : List ℕ) : Multiset ℕ) (· ≥ ·) = _
    rw [Multiset.coe_sort]
    apply List.mergeSort_of_pairwise; decide
  have hrow : ∀ i, row p i = [3,1,1][i]?.getD 0 := by
    intro i
    unfold OMA.S_mo_511288.row
    rw [he]
  refine ⟨5,p,q,Or.inr ⟨?_,⟨0,by decide⟩⟩,?_⟩
  · simp_rw [hrow]
    decide +kernel
  · rintro ⟨t,ht,hl⟩
    by_cases small : t ≤ 2
    · unfold hookCount at hl
      simp_rw [hrow] at hl
      interval_cases t <;> revert hl <;> decide +kernel
    · have empty : q.parts.filter (fun k => t ∣ k) = 0 := by
        have n1 : ¬ t ∣ 1 := fun h => small ((Nat.le_of_dvd (by decide) h).trans (by decide))
        have n2 : ¬ t ∣ 2 := fun h => small (Nat.le_of_dvd (by decide) h)
        simp [q,n1,n2]
      rw [empty,Multiset.sum_zero] at hl
      omega

/-- A nonzero downward move must land in a hole. Index that hole by the other vector. -/
lemma pair_sum (a : (Fin n → ℕ) → Multiset ℕ → ℤ)
    (inj : ∀ e r, a e r ≠ 0 → Function.Injective e)
    (step : ∀ e d r, a e (d ::ₘ r) =
      ∑ i : Fin n, if d ≤ e i then a (Function.update e i (e i-d)) r else 0)
    (e f : Fin n → ℕ) (ie : Function.Injective e) (jf : Function.Injective f)
    (be : ∀ i, e i < 2*n) (bf : ∀ j, f j < 2*n)
    (dis : ∀ i j, e i + f j + 1 ≠ 2*n) (d : ℕ) (hd : 0 < d)
    (r : Multiset ℕ) :
    a e (d ::ₘ r) =
      ∑ i : Fin n, ∑ j : Fin n, if e i + f j + 1 = 2*n+d then
        a (Function.update e i (e i-d)) r else 0 := by
  let h (j : Fin n) := 2*n-1-f j
  have ih : Function.Injective h := by
    intro i j eq
    unfold h at eq
    have := bf i
    have := bf j
    apply jf
    omega
  have sep (i j : Fin n) : e i ≠ h j := by
    unfold h
    have := bf j
    have := dis i j
    omega
  have hs (j : Fin n) : h j < 2*n := by
    unfold h; have := bf j; omega
  rw [step]
  apply sum_congr rfl
  intro i _
  by_cases hit : ∃ j, e i + f j + 1 = 2*n+d
  · obtain ⟨j,hj⟩ := hit
    have := bf j
    rw [sum_eq_single j,if_pos hj,if_pos (show d ≤ e i by omega)]
    · intro l _ hl
      have ne := jf.ne hl
      exact if_neg (by omega)
    · simp
  · push Not at hit
    rw [sum_eq_zero (fun j _ => if_neg (hit j))]
    split
    · rename_i hle
      by_contra hn
      have inv := inj _ _ hn
      have hu := be i
      rcases full_set e h ie ih sep be hs (e i-d) (by omega) with ⟨j,hj⟩|⟨j,hj⟩
      · have ji : j ≠ i := by rintro rfl;omega
        exact ji (inv (by rw [Function.update_of_ne ji,Function.update_self,hj]))
      · unfold h at hj
        have := bf j
        exact hit j (by omega)
    · rfl

lemma low_labels (e f : Fin n → ℕ) (ie : Function.Injective e)
    (bf : ∀ j, f j < 2*n) (dis : ∀ i j, e i + f j + 1 ≠ 2*n) (low : ∀ i, e i < n) :
    (∃ τ : Perm (Fin n), ∀ i, e i = (τ i).val) ∧ ∀ j, f j < n := by
  let g (i : Fin n) : Fin n := ⟨e i,low i⟩
  have ig : Function.Injective g := fun i j h => ie (congrArg Fin.val h)
  let τ := Equiv.ofBijective g (Fintype.bijective_iff_injective_and_card _ |>.mpr ⟨ig,rfl⟩)
  refine ⟨⟨τ,fun i => rfl⟩,?_⟩
  intro j
  by_contra! h
  have := bf j
  obtain ⟨i,hi⟩ := τ.surjective ⟨2*n-1-f j,by omega⟩
  have he : e i = 2*n-1-f j := congrArg Fin.val hi
  exact dis i j (by omega)

lemma split_perm (L : Fin n ⊕ Fin n → ℕ)
    (il : Function.Injective L)
    (left : ∀ i, L (Sum.inl i) = i.val)
    (right : ∀ j, L (Sum.inr j) + j.val + 1 = 2*n)
    (σ : Perm (Fin n ⊕ Fin n)) (τ υ : Perm (Fin n))
    (le : ∀ i, L (σ (Sum.inl i)) = (τ i).val)
    (ri : ∀ j, L (σ (Sum.inr j)) + (υ j).val + 1 = 2*n) :
    σ = τ.sumCongr υ := by
  ext a
  apply il
  cases a with
  | inl i => simpa [left] using le i
  | inr j =>
    change L (σ (Sum.inr j)) = L (Sum.inr (υ j))
    have := right (υ j)
    have := ri j
    omega

lemma base_sign (a : (Fin n → ℕ) → Multiset ℕ → ℤ)
    (alt : ∀ τ : Perm (Fin n), a (Fin.val ∘ τ) 0 = (Perm.sign τ : ℤ) * a Fin.val 0)
    (high : ∀ e i, n ≤ e i → a e 0 = 0)
    (L : Fin n ⊕ Fin n → ℕ) (il : Function.Injective L)
    (left : ∀ i, L (Sum.inl i) = i.val)
    (right : ∀ j, L (Sum.inr j) + j.val + 1 = 2*n)
    (e f : Fin n → ℕ) (ie : Function.Injective e) (jf : Function.Injective f)
    (be : ∀ i, e i < 2*n) (bf : ∀ j, f j < 2*n)
    (dis : ∀ i j, e i + f j + 1 ≠ 2*n)
    (σ : Perm (Fin n ⊕ Fin n))
    (le : ∀ i, L (σ (Sum.inl i)) = e i)
    (ri : ∀ j, L (σ (Sum.inr j)) + f j + 1 = 2*n) :
    a e 0 = (Perm.sign σ : ℤ)*a f 0 := by
  have ds (j i : Fin n) : f j + e i + 1 ≠ 2*n := by rw [add_comm (f j)]; exact dis i j
  by_cases lo : ∀ i, e i < n
  · obtain ⟨⟨τ,ht⟩,lf⟩ := low_labels e f ie bf dis lo
    obtain ⟨⟨υ,hu⟩,_⟩ := low_labels f e jf be ds lf
    have es := split_perm L il left right σ τ υ (fun i => (le i).trans (ht i))
      (fun j => by rw [← hu j];exact ri j)
    have ht' : e = Fin.val ∘ τ := funext ht
    have hu' : f = Fin.val ∘ υ := funext hu
    rw [ht',hu',alt,alt,es,Perm.sign_sumCongr]
    have hs : (Perm.sign υ : ℤ) * (Perm.sign υ : ℤ) = 1 := by
      rw [← Units.val_mul,Int.units_mul_self,Units.val_one]
    rw [Units.val_mul,← mul_assoc, mul_assoc (Perm.sign τ : ℤ),hs,mul_one]
  · have lf : ¬ ∀ j, f j < n := fun h => lo (low_labels f e jf be ds h).2
    push Not at lo lf
    obtain ⟨i,hi⟩ := lo
    obtain ⟨j,hj⟩ := lf
    rw [high e i hi,high f j hj,mul_zero]

lemma swap_labels (L : Fin n ⊕ Fin n → ℕ)
    (e f : Fin n → ℕ) (σ : Perm (Fin n ⊕ Fin n))
    (le : ∀ i, L (σ (Sum.inl i)) = e i)
    (ri : ∀ j, L (σ (Sum.inr j)) + f j + 1 = 2*n)
    (i j : Fin n) (d : ℕ) (he : e i + f j + 1 = 2*n+d) (hi : e i < 2*n) :
    let τ := σ * Equiv.swap (Sum.inl i) (Sum.inr j)
    (∀ a, L (τ (Sum.inl a)) = Function.update e i (e i-d) a) ∧
    (∀ b, L (τ (Sum.inr b)) + Function.update f j (f j-d) b + 1 = 2*n) := by
  dsimp only
  constructor
  · intro a
    by_cases h : a = i
    · subst a
      rw [Perm.mul_apply, Equiv.swap_apply_left, Function.update_self]
      have := ri j
      omega
    · rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by simp [h]) (by simp), le,
        Function.update_of_ne h]
  · intro b
    by_cases h : b = j
    · subst b
      rw [Perm.mul_apply, Equiv.swap_apply_right, Function.update_self, le]
      omega
    · rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [h]),
        Function.update_of_ne h, ri]

/-- The sign changes once per removed power sum, by the transposition of a label and a hole. -/
lemma complement_rule (a : (Fin n → ℕ) → Multiset ℕ → ℤ)
    (inj : ∀ e r, a e r ≠ 0 → Function.Injective e)
    (step : ∀ e d r, a e (d ::ₘ r) =
      ∑ i : Fin n, if d ≤ e i then a (Function.update e i (e i-d)) r else 0)
    (alt : ∀ τ : Perm (Fin n), a (Fin.val ∘ τ) 0 = (Perm.sign τ : ℤ) * a Fin.val 0)
    (high : ∀ e i, n ≤ e i → a e 0 = 0)
    (L : Fin n ⊕ Fin n → ℕ) (il : Function.Injective L)
    (left : ∀ i, L (Sum.inl i) = i.val)
    (right : ∀ j, L (Sum.inr j) + j.val + 1 = 2*n)
    (r : Multiset ℕ) (pos : ∀ d ∈ r, 0 < d)
    (e f : Fin n → ℕ) (σ : Perm (Fin n ⊕ Fin n))
    (le : ∀ i, L (σ (Sum.inl i)) = e i)
    (ri : ∀ j, L (σ (Sum.inr j)) + f j + 1 = 2*n) :
    a e r = (-1:ℤ)^r.card * (Perm.sign σ : ℤ)*a f r := by
  induction r using Multiset.induction_on generalizing e f σ with
  | _ =>
    have ie : Function.Injective e := by
      intro i j h
      rw [← le, ← le] at h
      exact Sum.inl_injective (σ.injective (il h))
    have jf : Function.Injective f := by
      intro i j h
      have := ri i
      have := ri j
      apply Sum.inr_injective
      apply σ.injective
      apply il
      omega
    have ub (b : Fin n ⊕ Fin n) : L b < 2*n := by
      cases b with
      | inl i => rw [left];omega
      | inr j => have := right j;omega
    have be (i : Fin n) : e i < 2*n := by rw [← le];exact ub _
    have bf (j : Fin n) : f j < 2*n := by have := ri j; omega
    have dis (i j : Fin n) : e i + f j + 1 ≠ 2*n := by
      intro eq
      have := ri j
      have := le i
      have hn : (Sum.inl i : Fin n ⊕ Fin n) ≠ Sum.inr j := by simp
      exact hn (σ.injective (il (by omega)))
    first
    | rw [Multiset.card_zero,pow_zero,one_mul]
      exact base_sign a alt high L il left right e f ie jf be bf dis σ le ri
    | rename_i d r ih
      have hd := pos d (by simp)
      have hr (m : ℕ) (hm : m ∈ r) := pos m (by simp [hm])
      have ds (j i : Fin n) : f j + e i + 1 ≠ 2*n := by rw [add_comm (f j)]; exact dis i j
      rw [pair_sum a inj step e f ie jf be bf dis d hd r,
        pair_sum a inj step f e jf ie bf be ds d hd r]
      conv_rhs => rhs; rw [sum_comm]
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro j _
      rw [add_comm (f j) (e i)]
      split
      · rename_i eq
        obtain ⟨le',ri'⟩ := swap_labels L e f σ le ri i j d eq (be i)
        have hrec := ih hr _ _ _ le' ri'
        rw [hrec,Multiset.card_cons,pow_succ,Perm.sign_mul,
          Perm.sign_swap (by simp),Units.val_mul,Units.val_neg,Units.val_one]
        ring
      · rw [mul_zero]

lemma update_sub_sum (e : Fin n → ℕ) (i : Fin n) (d : ℕ) (h : d ≤ e i) :
    (∑ j, e j) = d + ∑ j, Function.update e i (e i-d) j := by
  have hh (j : Fin n) :
      e j = (if j=i then d else 0) + Function.update e i (e i-d) j := by
    by_cases ne : j = i
    · subst j; simp [Nat.add_sub_of_le h]
    · simp [ne]
  rw [sum_congr rfl (fun j (_ : j ∈ univ) => hh j), sum_add_distrib,
    Finset.sum_ite_eq', if_pos (mem_univ i)]

/-- In a symmetric configuration, reflect each high label to the low half. Every such reflection changes both parities. -/
lemma self_sign (L : Fin n ⊕ Fin n → ℕ) (il : Function.Injective L)
    (left : ∀ i, L (Sum.inl i) = i.val)
    (right : ∀ j, L (Sum.inr j) + j.val + 1 = 2*n)
    (e : Fin n → ℕ) (σ : Perm (Fin n ⊕ Fin n))
    (le : ∀ i, L (σ (Sum.inl i)) = e i)
    (ri : ∀ j, L (σ (Sum.inr j)) + e j + 1 = 2*n) :
    (-1:ℤ)^(∑ i, e i) = (Perm.sign σ : ℤ)*(-1:ℤ)^(∑ i : Fin n, i.val) := by
  induction hs : ∑ i, e i using Nat.strong_induction_on generalizing e σ with
  | h m ih =>
    by_cases low : ∀ i, e i < n
    · let g (i : Fin n) : Fin n := ⟨e i,low i⟩
      have ig : Function.Injective g := by
        intro i j h
        have eq : e i = e j := congrArg Fin.val h
        rw [← le,← le] at eq
        exact Sum.inl_injective (σ.injective (il eq))
      let τ := Equiv.ofBijective g (Fintype.bijective_iff_injective_and_card _ |>.mpr ⟨ig,rfl⟩)
      have es : σ = τ.sumCongr τ := split_perm L il left right σ τ τ le ri
      have hsum : ∑ i, e i = ∑ i : Fin n, i.val := Equiv.sum_comp τ Fin.val
      rw [← hs,hsum,es,Perm.sign_sumCongr,Int.units_mul_self,Units.val_one,one_mul]
    · push Not at low
      obtain ⟨i,hi⟩ := low
      have hu := ri i
      let d := e i + e i + 1 - 2*n
      have hd : 0 < d := by unfold d;omega
      have he : d ≤ e i := by unfold d;omega
      have ho : Odd d := ⟨e i - n,by unfold d;omega⟩
      obtain ⟨le',ri'⟩ := swap_labels L e e σ le ri i i d (by unfold d;omega) (by omega)
      have hsum := update_sub_sum e i d he
      have sm : ∑ j, Function.update e i (e i-d) j < m := by omega
      have hrec := ih _ sm _ _ le' ri' rfl
      rw [← hs,hsum,pow_add,ho.neg_one_pow,hrec,Perm.sign_mul,
        Perm.sign_swap (by simp),Units.val_mul,Units.val_neg,Units.val_one]
      ring

lemma padded_sum (m : ℕ) (l : List ℕ) (h : l.length ≤ m) :
    ∑ i ∈ range m, l[i]?.getD 0 = l.sum := by
  induction m generalizing l with
  | zero =>
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this]
  | succ m ih =>
    cases l with
    | nil => simp
    | cons a l =>
      rw [sum_range_succ']
      simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,List.sum_cons]
      rw [ih l (by simpa using h),add_comm]

lemma beta_sum (p : Nat.Partition n) :
    (∑ i : Fin n, (row p i.val + (n-1-i.val))) =
      n + ∑ i : Fin n, i.val := by
  have h := (parts_length p.parts (fun _ h => p.parts_pos h)).trans_eq p.parts_sum
  have eq : (∑ i : Fin n, row p i.val) = n := by
    rw [← sum_range]
    unfold OMA.S_mo_511288.row
    rw [padded_sum n _ (by simpa using h)]
    rw [← Multiset.sum_coe,Multiset.sort_eq,p.parts_sum]
  have eq' : (∑ i : Fin n, (n-1-i.val)) = ∑ i : Fin n, i.val :=
    (show (∑ i : Fin n, (n-1-i.val)) = ∑ i : Fin n, (Fin.revPerm i).val by
      apply sum_congr rfl
      intro i _
      change n-1-i.val = i.rev.val
      rw [Fin.val_rev]
      omega).trans (Equiv.sum_comp Fin.revPerm Fin.val)
  rw [sum_add_distrib,eq,eq']

lemma make_labels (e : Fin n → ℕ) (ie : Function.Injective e)
    (be : ∀ i, e i < 2*n) (dis : ∀ i j, e i + e j + 1 ≠ 2*n) :
    ∃ (L : Fin n ⊕ Fin n → ℕ) (σ : Perm (Fin n ⊕ Fin n)),
    Function.Injective L ∧ (∀ i, L (Sum.inl i) = i.val) ∧
    (∀ j, L (Sum.inr j) + j.val + 1 = 2*n) ∧
    (∀ i, L (σ (Sum.inl i)) = e i) ∧
    (∀ j, L (σ (Sum.inr j)) + e j + 1 = 2*n) := by
  let L : Fin n ⊕ Fin n → ℕ := Sum.elim Fin.val (fun j => 2*n-1-j.val)
  have il : Function.Injective L := by
    rintro (i|i) (j|j) h <;> simp only [L,Sum.elim_inl,Sum.elim_inr] at h
    · exact congrArg Sum.inl (Fin.ext h)
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  have lift (x : ℕ) (hx : x < 2*n) : ∃ a, L a = x := by
    by_cases h : x < n
    · exact ⟨Sum.inl ⟨x,h⟩, rfl⟩
    · refine ⟨Sum.inr ⟨2*n-1-x,by omega⟩,?_⟩
      simp only [L,Sum.elim_inr]
      omega
  choose g hg using fun i => lift (e i) (be i)
  choose h hh using fun j => lift (2*n-1-e j) (by have := be j; omega)
  have inj : Function.Injective (Sum.elim g h) := by
    rintro (i|i) (j|j) he
    all_goals
      have hw := congrArg L he
      simp only [Sum.elim_inl,Sum.elim_inr,hg,hh] at hw
      have := be i
      have := be j
    · exact congrArg Sum.inl (ie hw)
    · have := dis i j;omega
    · have := dis i j;omega
    · exact congrArg Sum.inr (ie (by omega))
  let σ := Equiv.ofBijective (Sum.elim g h) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩)
  refine ⟨L,σ,il,fun _ => rfl,?_,hg,?_⟩
  · intro j
    change 2*n-1-j.val+j.val+1=2*n
    omega
  · intro j
    change L (h j) + e j + 1 = 2*n
    rw [hh]
    have := be j
    omega

lemma sign_zero (p q : Nat.Partition n) (self : ∀ i : Fin n, row p i.val = col p i.val)
    (odd : Odd (n-q.parts.card)) : chi p q = 0 := by
  let e (i : Fin n) := row p i.val + (n-1-i.val)
  have be (i : Fin n) : e i < 2*n := by unfold e;have := row_le p i.val;omega
  have dis (i j : Fin n) : e i + e j + 1 ≠ 2*n := by
    have := (bead_hole p i j.val).2
    have := col_le p j.val
    unfold e
    rw [self j]
    omega
  obtain ⟨L,σ,il,left,right,le,ri⟩ := make_labels e (beta_decreasing p).injective be dis
  have s := self_sign L il left right e σ le ri
  have sgn : (Perm.sign σ : ℤ) = (-1:ℤ)^n := by
    change (-1:ℤ)^(∑ i : Fin n, (row p i.val + (n-1-i.val))) = _ at s
    rw [beta_sum, pow_add] at s
    exact mul_right_cancel₀ (by simp) s.symm
  let a (e : Fin n → ℕ) (r : Multiset ℕ) : ℤ :=
    coeff (Finsupp.equivFunOnFinite.symm e)
      ((vandermonde (fun i : Fin n => (X i : MvPolynomial (Fin n) ℤ))).det *
        ((r).map (fun k : ℕ => ∑ i : Fin n, (X i : MvPolynomial (Fin n) ℤ) ^ k)).prod)
  have high (u : Fin n → ℕ) (i : Fin n) (hu : n ≤ u i) : a u 0 = 0 := by
    simpa [a] using high_zero u i hu
  have key := complement_rule a exponents_inj coeff_step
    (fun τ => permutation_rule Fin.val τ 0) high L il left right q.parts
    (fun _ h => q.parts_pos h) e e σ le ri
  have hc := (parts_length q.parts (fun _ h => q.parts_pos h)).trans_eq q.parts_sum
  have ho : Odd (q.parts.card+n) := by
    obtain ⟨k,hk⟩ := odd
    exact ⟨k+q.parts.card,by omega⟩
  rw [sgn,← pow_add,ho.neg_one_pow] at key
  apply normalized_zero p q e rfl
  change a e q.parts = 0
  omega

lemma detected_zero (p q : Nat.Partition n) : detected p q → chi p q = 0 := by
  rintro (hs|⟨he,ho⟩)
  · exact stanley_zero p q hs
  · exact sign_zero p q he ho

lemma count_bound (m : ℕ) :
    countEntries m typeI ≤ countEntries m (fun p q => chi p q = 0) := by
  let f : {a : Nat.Partition m × Nat.Partition m // typeI a.1 a.2} →
      {a : Nat.Partition m × Nat.Partition m // chi a.1 a.2 = 0} :=
    fun a => ⟨a.val,stanley_zero _ _ (typeI_stanley _ _ a.property)⟩
  exact Nat.card_le_card_of_injective f (by
    intro x y h
    have e := congrArg Subtype.val h
    exact Subtype.ext e)

open Filter

/-- Type I asymptotic, Peluse and Soundararajan, arXiv:2603.28510, Theorem 1. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ =>
    (countEntries n typeI : ℝ) * Real.log n / (Fintype.card (Nat.Partition n) : ℝ) ^ 2)
    atTop (nhds 2)

/-- The upper estimate for the total number of zeros. -/
def H2 : Prop :=
  ∀ c : ℝ, 2 < c → ∀ᶠ n : ℕ in atTop,
    (countEntries n (fun p q => chi p q = 0) : ℝ) * Real.log n <
      c * (Fintype.card (Nat.Partition n) : ℝ)^2

theorem main : H1 → H2 → type_of% @OMA.S_mo_511288.main := by
  intro known upper
  refine ⟨fun _ => typeI_stanley, fun _ => detected_zero, witness, known,?_⟩
  let T (m : ℕ) := (countEntries m typeI : ℝ)
  let Z (m : ℕ) := (countEntries m (fun p q => chi p q = 0) : ℝ)
  let W (m : ℕ) := Real.log m / (Fintype.card (Nat.Partition m) : ℝ)^2
  have typ : Tendsto (fun m => T m * W m) atTop (nhds 2) := by
    unfold H1 at known
    simpa only [T,W,← mul_div_assoc] using known
  have allz : Tendsto (fun m => Z m * W m) atTop (nhds 2) := by
    apply tendsto_order.mpr
    constructor
    · intro c hc
      filter_upwards [typ.eventually_const_lt hc,eventually_ge_atTop 1] with m h hm
      have hz : T m ≤ Z m := by unfold T Z; exact_mod_cast count_bound m
      have hw : 0 ≤ W m := div_nonneg
        (Real.log_nonneg (by exact_mod_cast hm)) (sq_nonneg _)
      exact h.trans_le (mul_le_mul_of_nonneg_right hz hw)
    · intro c hc
      filter_upwards [upper c hc] with m h
      unfold Z W
      rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
      exact h
  have ratio := typ.div allz (by norm_num)
  rw [div_self (by norm_num : (2:ℝ) ≠ 0)] at ratio
  apply ratio.congr'
  filter_upwards [eventually_gt_atTop 1] with m hm
  have hw : W m ≠ 0 := div_ne_zero (Real.log_pos (by exact_mod_cast hm)).ne' (by positivity)
  exact mul_div_mul_right (T m) (Z m) hw

end OMA.R_mo_511288_R1
