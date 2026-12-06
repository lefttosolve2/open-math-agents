import OMAStatements.S_mo_423860

open Mo423860 MvPolynomial
open scoped ComplexOrder

namespace OMAH

def w {d : ℕ} (u : Exponents d) (i : ℕ) : ℕ :=
  if u.a ≤ i then u.c.choose (i - u.a) else 0

noncomputable def mono (d : ℕ) (i : Fin (d+1)) : MvPolynomial (Fin 2) ℂ :=
  X 0 ^ (i:ℕ) * X 1 ^ (d - i)

lemma w_eq_zero {d : ℕ} (u : Exponents d) (i : ℕ) (h : i < u.a ∨ u.a + u.c < i) : w u i = 0 := by
  unfold w
  split_ifs with h1
  · exact Nat.choose_eq_zero_of_lt (by omega)
  · rfl

lemma w_add {d : ℕ} (u : Exponents d) (m : ℕ) : w u (u.a + m) = u.c.choose m := by
  unfold w
  rw [if_pos (by omega), Nat.add_sub_cancel_left]

lemma sum_shift {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a n N : ℕ) (hN : a + n < N)
    (hz : ∀ i < N, (i < a ∨ a + n < i) → f i = 0) :
    ∑ i ∈ Finset.range N, f i = ∑ j ∈ Finset.range (n+1), f (a + j) := by
  have e := Finset.sum_map (Finset.range (n+1)) (addLeftEmbedding a) f
  simp only [addLeftEmbedding_apply] at e
  rw [← e]
  symm
  apply Finset.sum_subset
  · intro x hx
    simp only [Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    simp only [Finset.mem_range]; omega
  · intro x hx hnot
    simp only [Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply, not_exists, not_and] at hnot
    simp only [Finset.mem_range] at hx
    apply hz x hx
    by_contra hc
    exact hnot (x - a) (by omega) (by omega)

lemma binary_eq {d : ℕ} (u : Exponents d) :
    binary u = ∑ i : Fin (d+1), (w u i : ℂ) • mono d i := by
  have ht := u.total
  unfold mono
  rw [Fin.sum_univ_eq_sum_range (fun i => (w u i : ℂ) • ((X 0 : MvPolynomial (Fin 2) ℂ) ^ i * X 1 ^ (d - i))) (d+1)]
  rw [sum_shift _ u.a u.c (d+1) (by omega)]
  · unfold binary
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [Finset.mem_range] at hm
    rw [w_add, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    have e : d - (u.a + m) = u.b + (u.c - m) := by omega
    rw [e]
    ring
  · intro i _ hi
    rw [w_eq_zero u i hi]
    simp

lemma mono_eq (d : ℕ) (i : Fin (d+1)) :
    mono d i = monomial (Finsupp.single 0 (i:ℕ) + Finsupp.single 1 (d - i)) 1 := by
  rw [monomial_single_add, ← X_pow_eq_monomial]
  rfl

lemma mono_li (d : ℕ) : LinearIndependent ℂ (mono d) := by
  have : mono d = (MvPolynomial.basisMonomials (Fin 2) ℂ) ∘
      (fun i : Fin (d+1) => Finsupp.single 0 (i:ℕ) + Finsupp.single 1 (d - i)) := by
    funext i
    rw [Function.comp_apply, MvPolynomial.coe_basisMonomials, mono_eq]
  rw [this]
  refine (MvPolynomial.basisMonomials _ ℂ).linearIndependent.comp _ ?_
  intro i j h
  have := congrArg (fun f => f 0) h
  simp at this
  exact Fin.ext this

lemma gram {d : ℕ} (u v : Exponents d) :
    ∑ i : Fin (d+1), w u i * w v i = decorationCount u v := by
  have hu := u.total
  have hv := v.total
  rw [Fin.sum_univ_eq_sum_range (fun i => w u i * w v i) (d+1)]
  unfold decorationCount
  split_ifs with h
  · rw [sum_shift _ u.a (d - (u.a + v.b)) (d+1) (by omega)]
    · rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_range] at hj
      rw [w_add]
      congr 1
      unfold w
      split_ifs with h2
      · exact Nat.choose_symm_of_eq_add (by omega)
      · exact (Nat.choose_eq_zero_of_lt (by omega)).symm
    · intro i _ hi
      rcases hi with hi | hi
      · rw [w_eq_zero u i (Or.inl hi), zero_mul]
      · rw [w_eq_zero v i (by omega), mul_zero]
  · apply Finset.sum_eq_zero
    intro i _
    by_cases h1 : i < u.a ∨ u.a + u.c < i
    · rw [w_eq_zero u i h1, zero_mul]
    · rw [w_eq_zero v i (by omega), mul_zero]

lemma det_ne_zero_iff {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) :
    A.det ≠ 0 ↔ A.rank = Fintype.card m := by
  refine ⟨Matrix.rank_of_det_ne_zero, fun h => ?_⟩
  have hli : LinearIndependent ℂ A.row := by
    rw [linearIndependent_iff_card_eq_finrank_span, ← h, Matrix.rank_eq_finrank_span_row]
    rfl
  have := (Matrix.linearIndependent_rows_iff_isUnit.mp hli)
  rw [Matrix.isUnit_iff_isUnit_det] at this
  exact this.ne_zero

lemma li_iff_rank {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    LinearIndependent ℂ A.row ↔ A.rank = Fintype.card m := by
  rw [linearIndependent_iff_card_eq_finrank_span, Matrix.rank_eq_finrank_span_row, eq_comm]
  rfl

lemma key {d : ℕ} (t : Finset (Exponents d)) :
    LinearIndependent ℂ (fun x : t => binary x.val) ↔ matchingBalance t ≠ 0 := by
  classical
  let L := Fintype.linearCombination ℂ (mono d)
  have hL : LinearMap.ker L = ⊥ :=
    LinearMap.ker_eq_bot.mpr (linearIndependent_iff_injective_fintypeLinearCombination.mp (mono_li d))
  let W : Matrix t (Fin (d+1)) ℂ := Matrix.of fun x (i : Fin (d+1)) => (w x.val (i : ℕ) : ℂ)
  have h1 : (fun x : t => binary x.val) = L ∘ W.row := by
    funext x
    show _ = L (W.row x)
    rw [binary_eq, Fintype.linearCombination_apply]
    rfl
  have h2 : W * W.conjTranspose = Matrix.of (fun x y : t => (decorationCount x.val y.val : ℂ)) := by
    ext x y
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, W, Matrix.of_apply, star_natCast]
    rw [← gram]
    push_cast
    rfl
  have h3 : ((matchingBalance t : ℤ) : ℂ) = (W * W.conjTranspose).det := by
    rw [h2, Matrix.det_apply]
    unfold matchingBalance
    push_cast
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def]
    simp
  rw [h1, LinearMap.linearIndependent_iff L hL, li_iff_rank, ← Matrix.rank_self_mul_conjTranspose,
    ← det_ne_zero_iff, ← h3]
  simp

lemma range_eq {d : ℕ} (t : Finset (Exponents d)) :
    Set.range (fun x : t => binary x.val) = binary '' (t : Set (Exponents d)) := by
  ext y; simp

lemma card_le {d : ℕ} (s t : Finset (Exponents d)) (hts : t ⊆ s)
    (h : LinearIndependent ℂ (fun x : t => binary x.val)) :
    t.card ≤ Module.finrank ℂ (Submodule.span ℂ (binary '' (s : Set (Exponents d)))) := by
  have := (linearIndependent_iff_card_eq_finrank_span.mp h)
  rw [Fintype.card_coe] at this
  rw [this, Set.finrank, range_eq]
  have : FiniteDimensional ℂ (Submodule.span ℂ (binary '' (s : Set (Exponents d)))) :=
    FiniteDimensional.span_of_finite ℂ (s.finite_toSet.image _)
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  exact Set.image_mono (by exact_mod_cast hts)

end OMAH

open OMAH in
theorem OMA.solution : type_of% @OMA.S_mo_423860.main := by
  intro d s
  classical
  apply le_antisymm
  · obtain ⟨b, hbs, -, hspan, hli⟩ := exists_linearIndepOn_extension (K := ℂ) (v := binary)
      (linearIndepOn_empty ℂ binary) (Set.empty_subset (s : Set (Exponents d)))
    let tb := s.filter (· ∈ b)
    have htb : (tb : Set (Exponents d)) = b := by
      ext x
      simp only [tb, Finset.coe_filter, Set.mem_ofPred_eq]
      exact ⟨fun h => h.2, fun h => ⟨hbs h, h⟩⟩
    have hli' : LinearIndepOn ℂ binary (tb : Set (Exponents d)) := htb ▸ hli
    have hli'' : LinearIndependent ℂ (fun x : tb => binary x.val) := hli'
    have hsp : Submodule.span ℂ (binary '' (s : Set (Exponents d))) =
        Submodule.span ℂ (binary '' (tb : Set (Exponents d))) := by
      apply le_antisymm
      · rw [Submodule.span_le, htb]; exact hspan
      · apply Submodule.span_mono
        intro y hy
        obtain ⟨x, hx, rfl⟩ := hy
        exact ⟨x, (Finset.mem_filter.mp hx).1, rfl⟩
    have := (linearIndependent_iff_card_eq_finrank_span.mp hli'')
    rw [Fintype.card_coe, Set.finrank, range_eq] at this
    rw [hsp, ← this]
    have hb := (key tb).mp hli''
    refine le_trans ?_ (Finset.le_sup (f := fun t => if matchingBalance t = 0 then 0 else t.card)
      (Finset.mem_powerset.mpr (Finset.filter_subset (· ∈ b) s)))
    exact le_of_eq (if_neg hb).symm
  · apply Finset.sup_le
    intro t ht
    split_ifs with h
    · exact Nat.zero_le _
    · exact card_le s t (Finset.mem_powerset.mp ht) ((key t).mpr h)
