import OMAStatements.S_mo_234405

namespace OMA.S_mo_234405.Aux

open Matrix Kronecker

variable {K : Type} [RCLike K]

lemma rank_pos_of_entry {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ K) (i : ι) (j : κ)
    (h : A i j ≠ 0) : 1 ≤ A.rank := by
  classical
  have h1 := rank_submatrix_le A (fun _ : Unit => i) (fun _ : Unit => j)
  have h2 : A.submatrix (fun _ : Unit => i) (fun _ : Unit => j) = diagonal (fun _ => A i j) := by
    ext a b
    simp [Subsingleton.elim a b]
  rw [h2, rank_diagonal] at h1
  calc 1 = _ := (Fintype.card_eq_one_iff.mpr ⟨⟨(), h⟩, fun x => Subtype.ext rfl⟩).symm
    _ ≤ _ := h1

lemma rank_eq_zero_iff' {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ K) :
    A.rank = 0 ↔ A = 0 := by
  constructor
  · intro h
    by_contra hA
    have : ∃ i j, A i j ≠ 0 := by
      by_contra h'
      push Not at h'
      exact hA (Matrix.ext h')
    obtain ⟨i, j, hij⟩ := this
    have := rank_pos_of_entry A i j hij
    omega
  · rintro rfl
    exact rank_zero

lemma matM_eq_zero_iff {n : ℕ} (t : Fin n → Fin n → Fin n → Fin n → K) :
    matM t = 0 ↔ matN t = 0 := by
  constructor
  · intro h
    ext p q
    have := congr_fun (congr_fun h (p.1, q.1)) (p.2, q.2)
    simpa [matM, matN] using this
  · intro h
    ext p q
    have := congr_fun (congr_fun h (p.1, q.1)) (p.2, q.2)
    simpa [matM, matN] using this

lemma rankN_pos {n : ℕ} (t : Fin n → Fin n → Fin n → Fin n → K) (h : 1 ≤ (matM t).rank) :
    1 ≤ (matN t).rank := by
  by_contra h'
  have h0 : (matN t).rank = 0 := by omega
  rw [rank_eq_zero_iff', ← matM_eq_zero_iff, ← rank_eq_zero_iff'] at h0
  omega

lemma diag_form {ι : Type} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι K) :
    ∃ (V U : Matrix ι ι K) (w : ι → K), IsUnit V.det ∧ IsUnit U.det ∧
      V * C * U = diagonal w := by
  obtain ⟨V, U, e, hV, hU, h⟩ := exists_rank_normal_form C
  have hb : (fromBlocks 1 0 0 0 : Matrix (Fin C.rank ⊕ Fin (Fintype.card ι - C.rank))
      (Fin C.rank ⊕ Fin (Fintype.card ι - C.rank)) K)
      = diagonal (Sum.elim (fun _ => (1 : K)) (fun _ => 0)) := by
    rw [← fromBlocks_diagonal]
    simp
  rw [hb, submatrix_diagonal_equiv] at h
  exact ⟨V, U, _, (isUnit_iff_isUnit_det V).mp hV, (isUnit_iff_isUnit_det U).mp hU, h⟩

lemma rank_eq_card_of_diag [DecidableEq K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (C V U : Matrix ι ι K) (w : ι → K)
    (hV : IsUnit V.det) (hU : IsUnit U.det) (h : V * C * U = diagonal w) :
    C.rank = Fintype.card {i // w i ≠ 0} := by
  rw [← rank_mul_eq_right_of_isUnit_det V C hV, ← rank_mul_eq_left_of_isUnit_det U (V * C) hU, h,
    rank_diagonal]

lemma rank_kronecker' {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (C : Matrix ι ι K) (D : Matrix κ κ K) : (C ⊗ₖ D).rank = C.rank * D.rank := by
  classical
  obtain ⟨V, U, w, hV, hU, h⟩ := diag_form C
  obtain ⟨V', U', w', hV', hU', h'⟩ := diag_form D
  have hk : (V ⊗ₖ V') * (C ⊗ₖ D) * (U ⊗ₖ U') = diagonal (fun p : ι × κ => w p.1 * w' p.2) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, h, h', diagonal_kronecker_diagonal]
  have hkV : IsUnit (V ⊗ₖ V').det := by
    rw [det_kronecker]
    exact (hV.pow _).mul (hV'.pow _)
  have hkU : IsUnit (U ⊗ₖ U').det := by
    rw [det_kronecker]
    exact (hU.pow _).mul (hU'.pow _)
  rw [rank_eq_card_of_diag C V U w hV hU h, rank_eq_card_of_diag D V' U' w' hV' hU' h',
    rank_eq_card_of_diag _ _ _ _ hkV hkU hk, ← Fintype.card_prod]
  exact Fintype.card_congr
    { toFun := fun p => (⟨p.1.1, left_ne_zero_of_mul p.2⟩, ⟨p.1.2, right_ne_zero_of_mul p.2⟩)
      invFun := fun q => ⟨(q.1.1, q.2.1), mul_ne_zero q.1.2 q.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma rank_le_n {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : A.rank ≤ n := by
  simpa using rank_le_card_width A

lemma rank_one_dec {n : ℕ} (t : Fin n → Fin n → Fin n → Fin n → K) (h : (matN t).rank = 1) :
    ∃ a b : ℕ, 1 ≤ a ∧ a ≤ n ∧ 1 ≤ b ∧ b ≤ n ∧ a * b = (matM t).rank := by
  have h' := h
  rw [rank_eq_finrank_span_cols] at h
  obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.mp h
  choose c hc using fun j => hv ⟨(matN t).col j, Submodule.subset_span ⟨j, rfl⟩⟩
  have hN : ∀ p q, matN t p q = c q * (v : Fin n × Fin n → K) p := by
    intro p q
    have := congr_fun (congrArg Subtype.val (hc q)) p
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at this
    rw [this]
    rfl
  have hM : matM t = (Matrix.of fun i k => (v : Fin n × Fin n → K) (i, k)) ⊗ₖ
      (Matrix.of fun j l => c (j, l)) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    have := hN (i, k) (j, l)
    simp only [matN] at this
    simp only [matM, kronecker_apply, of_apply, this, mul_comm]
  refine ⟨_, _, ?_, rank_le_n _, ?_, rank_le_n _, (rank_kronecker' _ _).symm.trans (congrArg _ hM.symm)⟩
  · have hv' : (v : Fin n × Fin n → K) ≠ 0 := fun h0 => hv0 (Subtype.ext h0)
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hv'
    exact rank_pos_of_entry _ p.1 p.2 (by simpa using hp)
  · have hN0 : matN t ≠ 0 := by
      intro h0
      rw [← rank_eq_zero_iff'] at h0
      omega
    have : ∃ p q, matN t p q ≠ 0 := by
      by_contra h''
      push Not at h''
      exact hN0 (Matrix.ext h'')
    obtain ⟨p, q, hpq⟩ := this
    rw [hN] at hpq
    exact rank_pos_of_entry _ q.1 q.2 (by simpa using left_ne_zero_of_mul hpq)

lemma arith (n q s R i j : ℕ) (hR : R = q * n + s) (hs : s < n) (hj : j < n) :
    n * i + j < R ↔ i < q ∨ (i = q ∧ j < s) := by
  subst hR
  constructor
  · intro h
    rcases lt_trichotomy i q with h1 | h1 | h1
    · exact Or.inl h1
    · subst h1
      right
      refine ⟨rfl, ?_⟩
      nlinarith
    · exfalso
      have : n * (q + 1) ≤ n * i := Nat.mul_le_mul_left _ h1
      nlinarith
  · rintro (h1 | ⟨rfl, h2⟩)
    · have : n * (i + 1) ≤ n * q := Nat.mul_le_mul_left _ h1
      nlinarith
    · nlinarith

lemma card_lt {n R : ℕ} (hR : R ≤ n * n) :
    Fintype.card {p : Fin n × Fin n // n * (p.1 : ℕ) + p.2 < R} = R := by
  rw [Fintype.card_congr (Equiv.subtypeEquiv (q := fun x : Fin (n * n) => (x : ℕ) < R)
    finProdFinEquiv (fun p => by
      show _ ↔ (p.2 : ℕ) + n * p.1 < R
      rw [add_comm])), Fintype.card_subtype, Fin.card_filter_val_lt]
  omega

lemma rank_rank_one_plus_diag [DecidableEq K] {ι : Type} [Fintype ι] [DecidableEq ι] (o : ι)
    (b s : ι → K) (hb : b o = 1) (hs : s o = 0) (c : K) :
    (Matrix.of fun x y => c * b x * b y + if x = y then s x else 0).rank
      = Fintype.card {x // (if x = o then c else s x) ≠ 0} := by
  set β : ι → K := fun x => b x - if x = o then 1 else 0 with hβ
  set X : Matrix ι ι K := 1 + vecMulVec β (Pi.single o 1) with hX
  have hXdet : X.det = 1 := by
    rw [hX, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]
    simp [hβ, hb]
  have hXu : IsUnit X.det := by rw [hXdet]; exact isUnit_one
  have hXtu : IsUnit Xᵀ.det := by rw [det_transpose]; exact hXu
  have hfac : (Matrix.of fun x y => c * b x * b y + if x = y then s x else 0)
      = X * diagonal (fun x => if x = o then c else s x) * Xᵀ := by
    ext x y
    simp only [hX, hβ, of_apply, mul_apply, transpose_apply, Matrix.add_apply, Matrix.one_apply,
      vecMulVec_apply, Pi.single_apply, add_mul, mul_add, Finset.sum_add_distrib, ite_mul,
      mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    by_cases hx : x = o <;> by_cases hy : y = o <;> by_cases hxy : x = y <;>
      simp_all [@eq_comm _ o] <;> first | ring1 | (ring_nf; simp_all) | (ring_nf; tauto)
  rw [hfac, rank_mul_eq_left_of_isUnit_det _ _ hXtu, rank_mul_eq_right_of_isUnit_det _ _ hXu,
    rank_diagonal]

lemma max_construction {n : ℕ} (hn : 1 ≤ n) (R : ℕ) (hR1 : 1 ≤ R) (hR2 : R ≤ n ^ 2) :
    ∃ t : Fin n → Fin n → Fin n → Fin n → K, (matM t).rank = R ∧ (matN t).rank = n ^ 2 := by
  classical
  let o : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
  let b : Fin n × Fin n → K := fun p => if p.1 = p.2 then 1 else 0
  let s : Fin n × Fin n → K := fun p => if p ≠ o ∧ n * (p.1 : ℕ) + p.2 < R then 1 else 0
  let F : Fin n × Fin n → Fin n × Fin n → K :=
    fun x y => (n : K) * b x * b y + if x = y then s x else 0
  let T : Fin n → Fin n → Fin n → Fin n → K := fun i j k l => F (i, j) (k, l)
  refine ⟨T, ?_, ?_⟩
  · have hM : matM T = Matrix.of F := by
      ext x y
      rfl
    have hn0 : (n : K) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [hM, rank_rank_one_plus_diag o b s (by simp [b, o]) (by simp [s]) (n : K)]
    refine (Fintype.card_congr (Equiv.subtypeEquivRight fun x => ?_)).trans
      (card_lt (n := n) (R := R) (by rw [sq] at hR2; exact hR2))
    by_cases hx : x = o
    · subst hx
      simp [o, hn0]
      omega
    · simp [hx, s]
  · have hs01 : ∀ x, s x = 0 ∨ s x = 1 := fun x => by
      simp only [s]
      split_ifs <;> simp
    have hdiag : ∀ r : Fin n × Fin n, (n : ℝ) ≤ ‖matN T r r‖ := by
      intro r
      show (n : ℝ) ≤ ‖F (r.1, r.1) (r.2, r.2)‖
      have e1 : F (r.1, r.1) (r.2, r.2) = (n : K) + (if (r.1, r.1) = (r.2, r.2) then s (r.1, r.1) else 0) := by
        simp [F, b]
      rw [e1]
      split_ifs
      · rcases hs01 (r.1, r.1) with h0 | h0
        · rw [h0, add_zero, RCLike.norm_natCast]
        · rw [h0]
          have := RCLike.norm_natCast (K := K) (n + 1)
          push_cast at this
          rw [this]
          linarith
      · rw [add_zero, RCLike.norm_natCast]
    have hoff : ∀ r q : Fin n × Fin n, q ≠ r →
        ‖matN T r q‖ ≤ (if r.1 = r.2 ∧ q.1 = q.2 then (1 : ℝ) else 0) := by
      rintro ⟨i, k⟩ ⟨j, l⟩ hqr
      show ‖F (i, j) (k, l)‖ ≤ _
      have hb0 : (n : K) * b (i, j) * b (k, l) = 0 := by
        simp only [b]
        by_cases hij : i = j
        · by_cases hkl : k = l
          · exact (hqr (by rw [hij, hkl])).elim
          · simp [hkl]
        · simp [hij]
      simp only [F, hb0, zero_add]
      by_cases h : (i, j) = (k, l)
      · rw [if_pos h]
        simp only [Prod.mk.injEq] at h
        rw [if_pos ⟨h.1, h.2⟩]
        rcases hs01 (i, j) with h0 | h0 <;> simp [h0]
      · rw [if_neg h, norm_zero]
        split_ifs <;> norm_num
    have hdet : (matN T).det ≠ 0 := by
      apply det_ne_zero_of_sum_row_lt_diag
      intro r
      calc ∑ q ∈ Finset.univ.erase r, ‖matN T r q‖
          ≤ ∑ q ∈ Finset.univ.erase r, (if r.1 = r.2 ∧ q.1 = q.2 then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun q hq => hoff r q (Finset.ne_of_mem_erase hq)
        _ < n := by
            rw [Finset.sum_erase_eq_sub (Finset.mem_univ r)]
            by_cases hr : r.1 = r.2
            · simp only [hr, true_and, if_true]
              rw [Fintype.sum_prod_type]
              simp
            · simp [hr]
              exact_mod_cast hn
        _ ≤ ‖matN T r r‖ := hdiag r
    rw [rank_of_det_ne_zero hdet]
    simp [sq]

lemma tCD_M {n : ℕ} (C D : Matrix (Fin n) (Fin n) K) :
    matM (fun i j k l => C i k * D j l) = C ⊗ₖ D := by
  ext x y
  simp [matM]

lemma tCD_N {n : ℕ} (C D : Matrix (Fin n) (Fin n) K) :
    matN (fun i j k l => C i k * D j l)
      = vecMulVec (fun p : Fin n × Fin n => C p.1 p.2) (fun q : Fin n × Fin n => D q.1 q.2) := by
  ext x y
  simp [matN, vecMulVec_apply]

lemma rank_diag_lt {n a : ℕ} (ha : a ≤ n) :
    (diagonal (fun i : Fin n => if (i : ℕ) < a then (1 : K) else 0)).rank = a := by
  classical
  rw [rank_diagonal]
  rw [Fintype.card_congr (Equiv.subtypeEquivRight (q := fun i : Fin n => (i : ℕ) < a)
    (fun i => by split_ifs with h <;> simp [h])), Fintype.card_subtype, Fin.card_filter_val_lt]
  omega

lemma prod_construction {n : ℕ} (a b : ℕ) (ha1 : 1 ≤ a) (ha2 : a ≤ n) (hb1 : 1 ≤ b) (hb2 : b ≤ n) :
    ∃ t : Fin n → Fin n → Fin n → Fin n → K, (matM t).rank = a * b ∧ (matN t).rank = 1 := by
  let C : Matrix (Fin n) (Fin n) K := diagonal (fun i : Fin n => if (i : ℕ) < a then (1 : K) else 0)
  let D : Matrix (Fin n) (Fin n) K := diagonal (fun i : Fin n => if (i : ℕ) < b then (1 : K) else 0)
  have hM : (matM (fun i j k l => C i k * D j l)).rank = a * b := by
    rw [tCD_M, rank_kronecker', rank_diag_lt ha2, rank_diag_lt hb2]
  refine ⟨_, hM, le_antisymm ?_ (rankN_pos _ (by rw [hM]; nlinarith))⟩
  rw [tCD_N]
  exact rank_vecMulVec_le _ _

lemma nonprod_construction {n : ℕ} (hn : 1 ≤ n) (R : ℕ) (hR2 : R ≤ n ^ 2) :
    ∃ t : Fin n → Fin n → Fin n → Fin n → K, (matM t).rank = R ∧ (matN t).rank ≤ 2 := by
  classical
  have hR : R = R / n * n + R % n := by rw [Nat.mul_comm]; exact (Nat.div_add_mod R n).symm
  have hs : R % n < n := Nat.mod_lt _ (by omega)
  let q := R / n
  let s := R % n
  let T : Fin n → Fin n → Fin n → Fin n → K := fun i j k l =>
    (if i = k ∧ (i : ℕ) < q then 1 else 0) * (if j = l then 1 else 0) +
      (if i = k ∧ (i : ℕ) = q then 1 else 0) * (if j = l ∧ (j : ℕ) < s then 1 else 0)
  refine ⟨T, ?_, ?_⟩
  · have hM : matM T = diagonal (fun p : Fin n × Fin n =>
        if n * (p.1 : ℕ) + p.2 < R then (1 : K) else 0) := by
      ext ⟨i, j⟩ ⟨k, l⟩
      simp only [matM, T, diagonal_apply, Prod.mk.injEq]
      by_cases hik : i = k
      · subst hik
        by_cases hjl : j = l
        · subst hjl
          have h := arith n q s R i j hR hs j.2
          clear_value q s
          clear hR
          simp only [true_and, and_true, if_true, h]
          by_cases h1 : (i : ℕ) < q <;> by_cases h2 : (i : ℕ) = q <;>
            by_cases h3 : (j : ℕ) < s <;> simp [h1, h2, h3]
        · simp [hjl]
      · simp [hik]
    rw [hM, rank_diagonal]
    refine (Fintype.card_congr (Equiv.subtypeEquivRight fun x => ?_)).trans
      (card_lt (n := n) (R := R) (by rw [sq] at hR2; exact hR2))
    split_ifs with h <;> simp [h]
  · let U : Matrix (Fin n × Fin n) (Fin 2) K := Matrix.of fun p r =>
      ![if p.1 = p.2 ∧ (p.1 : ℕ) < q then 1 else 0, if p.1 = p.2 ∧ (p.1 : ℕ) = q then 1 else 0] r
    let W : Matrix (Fin 2) (Fin n × Fin n) K := Matrix.of fun r p =>
      ![if p.1 = p.2 then 1 else 0, if p.1 = p.2 ∧ (p.1 : ℕ) < s then 1 else 0] r
    have hN : matN T = U * W := by
      ext x y
      simp [matN, T, U, W, mul_apply, Fin.sum_univ_two]
    rw [hN]
    exact (rank_mul_le_left U W).trans (by simpa using rank_le_card_width U)

end OMA.S_mo_234405.Aux

theorem OMA.solution : type_of% @OMA.S_mo_234405.main := by
  intro K _ n hn
  refine ⟨fun t => ?_, fun R hR1 hR2 => ?_⟩
  · rw [OMA.S_mo_234405.Aux.rank_eq_zero_iff', OMA.S_mo_234405.Aux.rank_eq_zero_iff',
      OMA.S_mo_234405.Aux.matM_eq_zero_iff]
  · refine ⟨⟨OMA.S_mo_234405.Aux.max_construction hn R hR1 hR2, ?_⟩, fun h => ⟨?_, ?_⟩,
      fun h => ⟨?_, ?_⟩⟩
    · rintro r ⟨t, -, rfl⟩
      have := Matrix.rank_le_card_width (OMA.S_mo_234405.matN t)
      simpa [sq] using this
    · obtain ⟨a, b, ha1, ha2, hb1, hb2, rfl⟩ := h
      exact OMA.S_mo_234405.Aux.prod_construction a b ha1 ha2 hb1 hb2
    · rintro r ⟨t, hM, rfl⟩
      exact OMA.S_mo_234405.Aux.rankN_pos t (by omega)
    · obtain ⟨t, hM, hN⟩ := OMA.S_mo_234405.Aux.nonprod_construction (K := K) hn R hR2
      refine ⟨t, hM, le_antisymm hN ?_⟩
      have h1 := OMA.S_mo_234405.Aux.rankN_pos t (by omega)
      by_contra h2
      exact h (hM ▸ OMA.S_mo_234405.Aux.rank_one_dec t (by omega))
    · rintro r ⟨t, hM, rfl⟩
      have h1 := OMA.S_mo_234405.Aux.rankN_pos t (by omega)
      by_contra h2
      exact h (hM ▸ OMA.S_mo_234405.Aux.rank_one_dec t (by omega))
