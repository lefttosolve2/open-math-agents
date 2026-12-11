import OMAStatements.S_mo_483854

/-!
# Proof of MathOverflow 483854 (Orbit Space of $\mathrm{GL}(V)$ on $\mathrm{Gr}_k(V \wedge V)$)

Zero extra imports beyond `OMAStatements.S_mo_483854`, purely constructive
(zero `Classical.choice`).
-/

namespace OMA.P_mo_483854

open OMA.S_mo_483854

/-! ### Helper: 3-way partition of `Fin n × Fin n` into `<`, `=`, `>` -/

private lemma fin_prod_partition (n : ℕ) :
    let Slt := Finset.univ.filter (fun p : Fin n × Fin n => p.1.val < p.2.val)
    let Seq := Finset.univ.filter (fun p : Fin n × Fin n => p.1.val = p.2.val)
    let Sgt := Finset.univ.filter (fun p : Fin n × Fin n => p.2.val < p.1.val)
    (Finset.univ : Finset (Fin n × Fin n)) = Slt ∪ (Seq ∪ Sgt) ∧
    Disjoint Slt (Seq ∪ Sgt) ∧
    Disjoint Seq Sgt := by
  intro Slt Seq Sgt
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨i, j⟩
    simp only [Slt, Seq, Sgt, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      true_iff]
    omega
  · rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    simp only [Slt, Seq, Sgt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  · rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    simp only [Seq, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega

private lemma sum_swap_sgt {n : ℕ} {K : Type 0} [AddCommMonoid K]
    (f : Fin n × Fin n → K) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.2.val < p.1.val), f p =
    ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1.val < p.2.val), f (p.2, p.1) := by
  refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
  · intro ⟨i, j⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.swap] at h ⊢
    exact h
  · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
    simp only [Prod.swap, Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1
  · intro ⟨i, j⟩ h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact ⟨(j, i), by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; exact h, rfl⟩
  · intro ⟨i, j⟩ _; rfl

/-! ### Part (1): Congruence action & scalar center -/

private lemma cong_alt_action (n : ℕ) (K : Type 0) [CommRing K]
    (g h A : Matrix (Fin n) (Fin n) K) :
    (IsAlt A → IsAlt (congAct g A)) ∧
    congAct 1 A = A ∧
    congAct (g * h) A = congAct g (congAct h A) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨hskew, hdiag⟩
    have hent : ∀ i j, congAct g A i j =
        ∑ r : Fin n, ∑ s : Fin n, g i r * A r s * g j s := by
      intro i j
      simp only [congAct, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    refine ⟨?_, ?_⟩
    · intro i j
      rw [hent i j, hent j i]
      conv_rhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hskew r s, mul_neg, neg_mul, mul_comm (g i r * A s r) (g j s),
          mul_comm (g i r) (A s r), ← mul_assoc (g j s)]
    · intro i
      rw [hent i i, ← Fintype.sum_prod_type']
      obtain ⟨huniv, hd1, hd2⟩ := fin_prod_partition n
      set Slt := Finset.univ.filter (fun p : Fin n × Fin n => p.1.val < p.2.val)
      set Seq := Finset.univ.filter (fun p : Fin n × Fin n => p.1.val = p.2.val)
      set Sgt := Finset.univ.filter (fun p : Fin n × Fin n => p.2.val < p.1.val)
      rw [huniv, Finset.sum_union hd1, Finset.sum_union hd2]
      have hseq0 : ∑ p ∈ Seq, g i p.1 * A p.1 p.2 * g i p.2 = 0 := by
        refine Finset.sum_eq_zero fun ⟨r, s⟩ hp => ?_
        simp only [Seq, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hrs : r = s := Fin.ext hp
        subst hrs
        rw [hdiag r, mul_zero, zero_mul]
      have hsgt : ∑ p ∈ Sgt, g i p.1 * A p.1 p.2 * g i p.2 =
          -(∑ p ∈ Slt, g i p.1 * A p.1 p.2 * g i p.2) := by
        rw [sum_swap_sgt, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun ⟨r, s⟩ _ => ?_
        dsimp only
        rw [hskew s r, mul_neg, neg_mul, mul_assoc (g i s), mul_comm (g i s),
            mul_comm (A r s) (g i r)]
      rw [hseq0, zero_add, hsgt, add_neg_cancel]
  · simp only [congAct, Matrix.transpose_one, one_mul, mul_one]
  · simp only [congAct, Matrix.transpose_mul, Matrix.mul_assoc]

private lemma scalar_center_action (n : ℕ) (K : Type 0) [CommRing K]
    (c : K) (A : Matrix (Fin n) (Fin n) K) :
    congAct (c • (1 : Matrix (Fin n) (Fin n) K)) A = (c * c) • A ∧
    lieCong (c • (1 : Matrix (Fin n) (Fin n) K)) A = (2 * c) • A := by
  refine ⟨?_, ?_⟩
  · simp only [congAct, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul]
  · simp only [lieCong, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
    rw [← add_smul, ← two_mul]

/-! ### Part (2): Equivariant pairing duality & $\dim \mathrm{Alt}_n = \binom{n}{2}$ -/

private lemma altPairing_cong (n : ℕ) (K : Type 0) [CommRing K]
    (g A B : Matrix (Fin n) (Fin n) K) :
    altPairing (congAct g A) B = altPairing A (congAct g.transpose B) := by
  simp only [altPairing, congAct, Matrix.mul_apply, Matrix.transpose_apply]
  have hL : ∑ i : Fin n, ∑ j : Fin n,
      (∑ s : Fin n, (∑ r : Fin n, g i r * A r s) * g j s) * B i j =
      ∑ r : Fin n, ∑ s : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        g i r * A r s * g j s * B i j := by
    calc ∑ i : Fin n, ∑ j : Fin n,
          (∑ s : Fin n, (∑ r : Fin n, g i r * A r s) * g j s) * B i j
        = ∑ i : Fin n, ∑ j : Fin n, ∑ s : Fin n, ∑ r : Fin n,
            g i r * A r s * g j s * B i j := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
      _ = ∑ r : Fin n, ∑ s : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            g i r * A r s * g j s * B i j := by
          trans (∑ i : Fin n, ∑ s : Fin n, ∑ j : Fin n, ∑ r : Fin n,
            g i r * A r s * g j s * B i j)
          · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
          trans (∑ s : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n,
            g i r * A r s * g j s * B i j)
          · exact Finset.sum_comm
          trans (∑ s : Fin n, ∑ i : Fin n, ∑ r : Fin n, ∑ j : Fin n,
            g i r * A r s * g j s * B i j)
          · exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
          trans (∑ s : Fin n, ∑ r : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            g i r * A r s * g j s * B i j)
          · exact Finset.sum_congr rfl fun s _ => Finset.sum_comm
          exact Finset.sum_comm
  have hR : ∑ r : Fin n, ∑ s : Fin n,
      A r s * ∑ j : Fin n, (∑ i : Fin n, g i r * B i j) * g j s =
      ∑ r : Fin n, ∑ s : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        g i r * A r s * g j s * B i j := by
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc (g i r) (B i j), mul_comm (A r s),
        mul_assoc (g i r) (B i j * g j s), mul_comm (B i j * g j s) (A r s),
        mul_assoc (g i r) (A r s), mul_comm (B i j) (g j s),
        ← mul_assoc (g i r) (A r s), ← mul_assoc (g i r * A r s), mul_assoc (g i r) (A r s) (g j s)]
  rw [hL, hR]

private lemma card_lt_pairs (n : ℕ) :
    2 * (Finset.univ.filter (fun p : Fin n × Fin n => p.1.val < p.2.val)).card =
      n * (n - 1) := by
  obtain ⟨huniv, hd1, hd2⟩ := fin_prod_partition n
  set Slt := Finset.univ.filter (fun p : Fin n × Fin n => p.1.val < p.2.val)
  set Seq := Finset.univ.filter (fun p : Fin n × Fin n => p.1.val = p.2.val)
  set Sgt := Finset.univ.filter (fun p : Fin n × Fin n => p.2.val < p.1.val)
  have hcard_univ : (Finset.univ : Finset (Fin n × Fin n)).card = n * n := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hcard_sum : n * n = Slt.card + (Seq.card + Sgt.card) := by
    rw [← hcard_univ, huniv, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]
  have hcard_eq : Seq.card = n := by
    have hbij : Seq.card = (Finset.univ : Finset (Fin n)).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 heq
        simp only [Seq, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact Prod.ext heq (Fin.ext (by dsimp at heq; rw [← h1, ← h2, heq]))
      · intro i _
        exact ⟨(i, i), by simp [Seq], rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hcard_gt : Sgt.card = Slt.card := by
    have h := sum_swap_sgt (n := n) (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
    exact h
  rw [hcard_eq, hcard_gt] at hcard_sum
  cases n with
  | zero => simp [Slt]
  | succ m =>
    have hmul : (m + 1) * m + (m + 1) = (m + 1) * (m + 1) := by
      rw [Nat.mul_succ]
    simp only [Nat.add_sub_cancel]
    omega

/-! ### Part (3): Universal lower bound symmetry, positivity threshold & small-$k$ negativity -/

private lemma two_mul_div_two_of_mul_pred (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  have heven : 2 ∣ n * (n - 1) := by
    cases n with
    | zero => exact ⟨0, rfl⟩
    | succ m =>
      simp only [Nat.add_sub_cancel]
      rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
      · refine ⟨(m + 1) * t, ?_⟩
        rw [ht]
        have : (t + t + 1) * (t + t) = 2 * ((t + t + 1) * t) := by
          rw [← two_mul t, mul_left_comm]
        exact this
      · refine ⟨(t + 1) * m, ?_⟩
        rw [ht]
        have : (2 * t + 1 + 1) * (2 * t + 1) = 2 * ((t + 1) * (2 * t + 1)) := by
          have h1 : 2 * t + 1 + 1 = 2 * (t + 1) := by omega
          rw [h1, Nat.mul_assoc]
        exact this
  exact Nat.mul_div_cancel' heven

private lemma naiveModuliBound_symm (n k : ℕ) (hk : k ≤ n * (n - 1) / 2) :
    naiveModuliBound n (n * (n - 1) / 2 - k) = naiveModuliBound n k := by
  unfold naiveModuliBound
  set N : ℕ := n * (n - 1) / 2
  have hsub : ((N - k : ℕ) : ℤ) = (N : ℤ) - (k : ℤ) := Int.ofNat_sub hk
  rw [hsub, sub_sub_cancel, mul_comm]

private lemma naiveModuliBound_pos (n k : ℕ) (hn : 6 ≤ n) (hk3 : 3 ≤ k)
    (hkN : k + 3 ≤ n * (n - 1) / 2) :
    1 ≤ naiveModuliBound n k := by
  unfold naiveModuliBound
  set N : ℕ := n * (n - 1) / 2
  have h2N : 2 * N = n * (n - 1) := two_mul_div_two_of_mul_pred n
  have hquad_nonneg : (0 : ℤ) ≤ ((k : ℤ) - 3) * (((N : ℤ) - 3) - (k : ℤ)) :=
    mul_nonneg (by omega) (by omega)
  have hquad_id : (k : ℤ) * ((N : ℤ) - (k : ℤ)) =
      3 * ((N : ℤ) - 3) + ((k : ℤ) - 3) * (((N : ℤ) - 3) - (k : ℤ)) := by
    have h1 : ((k : ℤ) - 3) * (((N : ℤ) - 3) - (k : ℤ)) =
        (k : ℤ) * ((N : ℤ) - (k : ℤ)) - 3 * ((N : ℤ) - 3) := by
      have hL : (k : ℤ) * ((N : ℤ) - (k : ℤ)) = (k : ℤ) * (N : ℤ) - (k : ℤ) * (k : ℤ) :=
        mul_sub _ _ _
      rw [sub_mul, mul_sub, mul_sub, mul_sub, mul_sub, hL]
      omega
    omega
  have h3N : 3 * ((N : ℤ) - 3) ≤ (k : ℤ) * ((N : ℤ) - (k : ℤ)) := by omega
  have h2N_z : (2 : ℤ) * (N : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
    have hsub : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := Int.ofNat_sub (by omega)
    have := congrArg (fun t : ℕ => (t : ℤ)) h2N
    push_cast at this
    rw [hsub] at this
    exact this
  have hpoly : (2 : ℤ) ≤ (n : ℤ) * (n : ℤ) - 3 * (n : ℤ) - 16 := by
    have hfac : ((n : ℤ) - 6) * ((n : ℤ) + 3) + 2 = (n : ℤ) * (n : ℤ) - 3 * (n : ℤ) - 16 := by
      rw [sub_mul, mul_add, mul_add]; omega
    have hnn : (0 : ℤ) ≤ ((n : ℤ) - 6) * ((n : ℤ) + 3) :=
      mul_nonneg (by omega) (by omega)
    omega
  have h2bound : (2 : ℤ) ≤ 2 * (3 * ((N : ℤ) - 3) - ((n : ℤ) * (n : ℤ) - 1)) := by
    have : 2 * (3 * ((N : ℤ) - 3) - ((n : ℤ) * (n : ℤ) - 1)) =
        3 * ((2 : ℤ) * (N : ℤ)) - 18 - 2 * ((n : ℤ) * (n : ℤ)) + 2 := by omega
    rw [this, h2N_z, mul_sub, mul_one, mul_sub]
    omega
  omega

private lemma naiveModuliBound_small :
    naiveModuliBound 5 5 = 1 ∧
    (∀ n : ℕ, 2 ≤ n → naiveModuliBound n 1 ≤ 0) ∧
    (∀ n : ℕ, 3 ≤ n → naiveModuliBound n 2 < 0) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro n hn
    unfold naiveModuliBound
    have h2N := two_mul_div_two_of_mul_pred n
    have hsub : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := Int.ofNat_sub (by omega)
    have h2Nz : (2 : ℤ) * ((n * (n - 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
      have h := congrArg (fun t : ℕ => (t : ℤ)) h2N; rw [Nat.cast_mul, Nat.cast_mul, hsub] at h; exact h
    have hnn : (0 : ℤ) ≤ (n : ℤ) * (n : ℤ) := mul_nonneg (by omega) (by omega)
    rw [mul_sub, mul_one] at h2Nz
    omega
  · intro n hn
    unfold naiveModuliBound
    have h2N := two_mul_div_two_of_mul_pred n
    have hsub : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := Int.ofNat_sub (by omega)
    have h2Nz : (2 : ℤ) * ((n * (n - 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
      have h := congrArg (fun t : ℕ => (t : ℤ)) h2N; rw [Nat.cast_mul, Nat.cast_mul, hsub] at h; exact h
    rw [mul_sub, mul_one] at h2Nz
    omega

/-! ### Part (4): Exact $k = 1$ symplectic stabilizer $\mathfrak{gsp}_{2r}$ -/

private lemma gsp_stabilizer (r : ℕ) (K : Type 0) [CommRing K] (c : K)
    (A B C D : Matrix (Fin r) (Fin r) K) :
    lieCong (Matrix.fromBlocks A B C D) (sympJ r K) = c • sympJ r K ↔
      (B.transpose = B ∧ C.transpose = C ∧ A + D.transpose = c • 1) := by
  unfold lieCong sympJ
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_add, Matrix.fromBlocks_smul]
  simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, mul_neg, neg_mul,
    smul_zero, smul_neg]
  constructor
  · intro h
    have h11 : -B + B.transpose = 0 := by
      ext i j
      have := congrFun (congrFun h (Sum.inl i)) (Sum.inl j)
      simpa using this
    have h12 : A + D.transpose = c • 1 := by
      ext i j
      have := congrFun (congrFun h (Sum.inl i)) (Sum.inr j)
      simpa using this
    have h22 : C + -C.transpose = 0 := by
      ext i j
      have := congrFun (congrFun h (Sum.inr i)) (Sum.inr j)
      simpa using this
    refine ⟨?_, ?_, h12⟩
    · exact (neg_add_eq_zero.mp h11).symm
    · exact (add_neg_eq_zero.mp h22).symm
  · rintro ⟨hB, hC, hAD⟩
    have h21 : -D + -A.transpose = -(c • 1) := by
      have ht := congrArg Matrix.transpose hAD
      rw [Matrix.transpose_add, Matrix.transpose_transpose, Matrix.transpose_smul,
          Matrix.transpose_one] at ht
      rw [← neg_add, add_comm, ht]
    rw [hB, hC, neg_add_cancel, add_neg_cancel, hAD, h21]

/-! ### Part (5): $k = 2$ pencil invariants, Möbius invariance & surjective realization -/

private lemma cong_to_sim (n : ℕ) (K : Type 0) [CommRing K]
    (A Ainv B g ginv : Matrix (Fin n) (Fin n) K)
    (hAA : A * Ainv = 1) (hAA' : Ainv * A = 1)
    (hgg : g * ginv = 1) (hgg' : ginv * g = 1) :
    let Ag := congAct g A
    let Bg := congAct g B
    let Aginv := ginv.transpose * Ainv * ginv
    Ag * Aginv = 1 ∧ Aginv * Ag = 1 ∧
    Aginv * Bg = ginv.transpose * (Ainv * B) * g.transpose := by
  intro Ag Bg Aginv
  have hgt : g.transpose * ginv.transpose = 1 := by
    rw [← Matrix.transpose_mul, hgg', Matrix.transpose_one]
  have hgt' : ginv.transpose * g.transpose = 1 := by
    rw [← Matrix.transpose_mul, hgg, Matrix.transpose_one]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [Ag, Aginv, congAct]
    calc g * A * g.transpose * (ginv.transpose * Ainv * ginv)
        = g * (A * ((g.transpose * ginv.transpose) * Ainv)) * ginv := by
          simp only [Matrix.mul_assoc]
      _ = g * (A * Ainv) * ginv := by rw [hgt, one_mul]
      _ = 1 := by rw [hAA, mul_one, hgg]
  · dsimp only [Ag, Aginv, congAct]
    calc ginv.transpose * Ainv * ginv * (g * A * g.transpose)
        = ginv.transpose * (Ainv * ((ginv * g) * A)) * g.transpose := by
          simp only [Matrix.mul_assoc]
      _ = ginv.transpose * (Ainv * A) * g.transpose := by rw [hgg', one_mul]
      _ = 1 := by rw [hAA', mul_one, hgt']
  · dsimp only [Bg, Aginv, congAct]
    calc ginv.transpose * Ainv * ginv * (g * B * g.transpose)
        = ginv.transpose * (Ainv * ((ginv * g) * B)) * g.transpose := by
          simp only [Matrix.mul_assoc]
      _ = ginv.transpose * (Ainv * B) * g.transpose := by rw [hgg', one_mul, Matrix.mul_assoc]

private lemma sympJ_inv_and_pencil (r : ℕ) (K : Type 0) [CommRing K] (lam : Fin r → K) :
    sympJ r K * (-sympJ r K) = 1 ∧
    (-sympJ r K) * pencilB lam =
      Matrix.fromBlocks (Matrix.diagonal lam) 0 0 (Matrix.diagonal lam) := by
  refine ⟨?_, ?_⟩
  · unfold sympJ
    rw [Matrix.fromBlocks_neg, neg_zero, neg_neg, Matrix.fromBlocks_multiply]
    simp only [zero_mul, mul_zero, add_zero, zero_add, mul_one, neg_mul]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  · unfold sympJ pencilB
    rw [Matrix.fromBlocks_neg, neg_zero, neg_neg, Matrix.fromBlocks_multiply]
    simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul, neg_mul, mul_neg, neg_neg, neg_zero]

private lemma mobius_sub {K : Type 0} [Field K] (a b c d x y : K)
    (hx : c * x + d ≠ 0) (hy : c * y + d ≠ 0) :
    (a * x + b) / (c * x + d) - (a * y + b) / (c * y + d) =
      ((a * d - b * c) * (x - y)) / ((c * x + d) * (c * y + d)) := by
  rw [div_sub_div _ _ hx hy]
  congr 1
  have h1 : (a * x + b) * (c * y + d) - (c * x + d) * (a * y + b) =
      (a * d - b * c) * (x - y) := by
    have hl : (a * x + b) * (c * y + d) =
        a * c * (x * y) + a * d * x + b * c * y + b * d := by
      rw [add_mul, mul_add, mul_add]
      have p1 : a * x * (c * y) = a * c * (x * y) := by
        rw [mul_assoc a x (c * y), ← mul_assoc x c y, mul_comm x c, mul_assoc c x y, ← mul_assoc]
      have p2 : a * x * d = a * d * x := by
        rw [mul_assoc a x d, mul_comm x d, ← mul_assoc]
      have p3 : b * (c * y) = b * c * y := (mul_assoc b c y).symm
      rw [p1, p2, p3, ← add_assoc]
    have hr : (c * x + d) * (a * y + b) =
        a * c * (x * y) + b * c * x + a * d * y + b * d := by
      rw [add_mul, mul_add, mul_add]
      have p1 : c * x * (a * y) = a * c * (x * y) := by
        rw [mul_assoc c x (a * y), ← mul_assoc x a y, mul_comm x a, mul_assoc a x y,
            ← mul_assoc c a, mul_comm c a]
      have p2 : c * x * b = b * c * x := by
        rw [mul_comm (c * x) b, ← mul_assoc]
      have p3 : d * (a * y) = a * d * y := by
        rw [← mul_assoc d a y, mul_comm d a]
      have p4 : d * b = b * d := mul_comm d b
      rw [p1, p2, p3, p4, ← add_assoc]
    rw [hl, hr, sub_mul, mul_sub, mul_sub]
    have hcancel : ∀ P Q R S U T : K,
        (P + Q + R + T) - (P + S + U + T) = (Q - U) - (S - R) := fun P Q R S U T => by
      rw [add_sub_add_right_eq_sub, add_assoc P Q R, add_assoc P S U,
          add_sub_add_left_eq_sub, sub_eq_add_neg (Q + R), neg_add,
          sub_eq_add_neg Q U, sub_eq_add_neg S R, sub_eq_add_neg, neg_add, neg_neg,
          add_assoc Q R, add_comm R (-S + -U), add_assoc (-S) (-U) R,
          add_comm (-S) (-U + R), ← add_assoc Q (-U + R), ← add_assoc Q (-U) R,
          add_assoc (Q + -U) R (-S), add_comm R (-S)]
    exact hcancel (a * c * (x * y)) (a * d * x) (b * c * y) (b * c * x) (a * d * y) (b * d)
  exact h1

private lemma crossRatio_mobius (K : Type 0) [Field K] (a b c d x₁ x₂ x₃ x₄ : K)
    (hdet : a * d - b * c ≠ 0)
    (h1 : c * x₁ + d ≠ 0) (h2 : c * x₂ + d ≠ 0) (h3 : c * x₃ + d ≠ 0) (h4 : c * x₄ + d ≠ 0)
    (h14 : x₁ ≠ x₄) (h23 : x₂ ≠ x₃) :
    crossRatio ((a * x₁ + b) / (c * x₁ + d)) ((a * x₂ + b) / (c * x₂ + d))
      ((a * x₃ + b) / (c * x₃ + d)) ((a * x₄ + b) / (c * x₄ + d)) =
    crossRatio x₁ x₂ x₃ x₄ := by
  unfold crossRatio
  rw [mobius_sub a b c d x₁ x₃ h1 h3, mobius_sub a b c d x₂ x₄ h2 h4,
      mobius_sub a b c d x₁ x₄ h1 h4, mobius_sub a b c d x₂ x₃ h2 h3,
      div_mul_div_comm, div_mul_div_comm]
  have hden_eq : (c * x₁ + d) * (c * x₃ + d) * ((c * x₂ + d) * (c * x₄ + d)) =
      (c * x₁ + d) * (c * x₄ + d) * ((c * x₂ + d) * (c * x₃ + d)) := by
    rw [mul_assoc (c * x₁ + d) (c * x₃ + d),
        ← mul_assoc (c * x₃ + d) (c * x₂ + d) (c * x₄ + d),
        mul_comm (c * x₃ + d) (c * x₂ + d),
        mul_assoc (c * x₂ + d) (c * x₃ + d) (c * x₄ + d),
        mul_comm (c * x₃ + d) (c * x₄ + d),
        ← mul_assoc (c * x₂ + d) (c * x₄ + d) (c * x₃ + d),
        mul_comm (c * x₂ + d) (c * x₄ + d),
        mul_assoc (c * x₄ + d) (c * x₂ + d) (c * x₃ + d),
        ← mul_assoc (c * x₁ + d) (c * x₄ + d)]
  have hden_ne : (c * x₁ + d) * (c * x₄ + d) * ((c * x₂ + d) * (c * x₃ + d)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h1 h4) (mul_ne_zero h2 h3)
  rw [hden_eq, div_div_div_cancel_right₀ hden_ne]
  have hnum_l : (a * d - b * c) * (x₁ - x₃) * ((a * d - b * c) * (x₂ - x₄)) =
      ((a * d - b * c) * (a * d - b * c)) * ((x₁ - x₃) * (x₂ - x₄)) := by
    rw [mul_assoc (a * d - b * c), ← mul_assoc (x₁ - x₃) (a * d - b * c),
        mul_comm (x₁ - x₃) (a * d - b * c), mul_assoc (a * d - b * c) (x₁ - x₃),
        ← mul_assoc (a * d - b * c)]
  have hnum_r : (a * d - b * c) * (x₁ - x₄) * ((a * d - b * c) * (x₂ - x₃)) =
      ((a * d - b * c) * (a * d - b * c)) * ((x₁ - x₄) * (x₂ - x₃)) := by
    rw [mul_assoc (a * d - b * c), ← mul_assoc (x₁ - x₄) (a * d - b * c),
        mul_comm (x₁ - x₄) (a * d - b * c), mul_assoc (a * d - b * c) (x₁ - x₄),
        ← mul_assoc (a * d - b * c)]
  have _ := h14; have _ := h23
  rw [hnum_l, hnum_r, mul_div_mul_left _ _ (mul_ne_zero hdet hdet)]

private lemma crossRatio_surjective (K : Type 0) [Field K] (r : ℕ) (t : Fin (r - 3) → K)
    (h2 : (2 : K) ≠ 0) (ht : ∀ j, t j + 1 ≠ 0) :
    ∃ (lam : Fin r → K),
      ∀ (j : Fin (r - 3)) (h0 : 0 < r) (h1 : 1 < r) (h2r : 2 < r) (hj : j.val + 3 < r),
        crossRatio (lam ⟨0, h0⟩) (lam ⟨1, h1⟩) (lam ⟨2, h2r⟩) (lam ⟨j.val + 3, hj⟩) = t j := by
  let lam : Fin r → K := fun i =>
    if i.val = 0 then 0
    else if i.val = 1 then 2
    else if i.val = 2 then 1
    else if h : i.val - 3 < r - 3 then (2 : K) / (t ⟨i.val - 3, h⟩ + 1)
    else 0
  refine ⟨lam, fun j h0 h1 h2r hj => ?_⟩
  have hl0 : lam ⟨0, h0⟩ = 0 := by simp [lam]
  have hl1 : lam ⟨1, h1⟩ = 2 := by simp [lam]
  have hl2 : lam ⟨2, h2r⟩ = 1 := by simp [lam]
  have hlj : lam ⟨j.val + 3, hj⟩ = (2 : K) / (t j + 1) := by
    dsimp only [lam]
    have ha : j.val + 3 ≠ 0 := by omega
    have hb : j.val + 3 ≠ 1 := by omega
    have hc : j.val + 3 ≠ 2 := by omega
    have hd : j.val + 3 - 3 < r - 3 := by omega
    rw [if_neg ha, if_neg hb, if_neg hc, dif_pos hd]
    congr 2
  rw [hl0, hl1, hl2, hlj]
  unfold crossRatio
  have htj : t j + 1 ≠ 0 := ht j
  have h21 : (2 : K) - 1 = 1 := by
    rw [← one_add_one_eq_two, add_sub_cancel_right]
  rw [zero_sub, zero_sub, h21, mul_one, neg_one_mul, neg_div_neg_eq]
  have hnum : (2 : K) - (2 : K) / (t j + 1) = ((2 : K) * t j) / (t j + 1) := by
    calc (2 : K) - (2 : K) / (t j + 1)
        = ((2 : K) * (t j + 1)) / (t j + 1) - (2 : K) / (t j + 1) := by
            rw [mul_div_cancel_right₀ _ htj]
      _ = ((2 : K) * (t j + 1) - 2) / (t j + 1) := (sub_div _ _ _).symm
      _ = ((2 : K) * t j) / (t j + 1) := by rw [mul_add, mul_one, add_sub_cancel_right]
  rw [hnum, div_div_div_cancel_right₀ htj, mul_div_cancel_left₀ _ h2]

/-! ### Part (6): Exact pointwise stabilizer Lie algebra $\mathfrak{sl}_2^r$ of a regular pencil -/

private lemma regular_pencil_stabilizer (r : ℕ) (K : Type 0) [CommRing K] [IsDomain K]
    (lam : Fin r → K) (A B C D : Matrix (Fin r) (Fin r) K)
    (_h2 : (2 : K) ≠ 0)
    (hdist : ∀ i j : Fin r, i ≠ j → lam i ≠ lam j) :
    (lieCong (Matrix.fromBlocks A B C D) (sympJ r K) = 0 ∧
      lieCong (Matrix.fromBlocks A B C D) (pencilB lam) = 0) ↔
    ((∀ i j : Fin r, i ≠ j → A i j = 0 ∧ B i j = 0 ∧ C i j = 0 ∧ D i j = 0) ∧
      (∀ i : Fin r, D i i = -A i i)) := by
  have hJ_iff : lieCong (Matrix.fromBlocks A B C D) (sympJ r K) = 0 ↔
      (B.transpose = B ∧ C.transpose = C ∧ A + D.transpose = 0) := by
    have h := gsp_stabilizer r K 0 A B C D
    rw [zero_smul, zero_smul] at h
    exact h
  have hP_expand : lieCong (Matrix.fromBlocks A B C D) (pencilB lam) =
      Matrix.fromBlocks
        (-(B * Matrix.diagonal lam) + Matrix.diagonal lam * B.transpose)
        (A * Matrix.diagonal lam + Matrix.diagonal lam * D.transpose)
        (-(D * Matrix.diagonal lam) - Matrix.diagonal lam * A.transpose)
        (C * Matrix.diagonal lam - Matrix.diagonal lam * C.transpose) := by
    unfold lieCong pencilB
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
        Matrix.fromBlocks_add]
    simp only [mul_zero, zero_mul, add_zero, zero_add, mul_neg, neg_mul, sub_eq_add_neg]
  constructor
  · rintro ⟨hJ, hP⟩
    obtain ⟨hB, hC, hAD⟩ := hJ_iff.mp hJ
    rw [hP_expand] at hP
    have hDT : D.transpose = -A := eq_neg_of_add_eq_zero_right hAD
    have hD_eq : ∀ i j, D i j = -A j i := fun i j => congrFun (congrFun hDT j) i
    have hB_off : ∀ i j : Fin r, i ≠ j → B i j = 0 := by
      intro i j hij
      have h11 := congrFun (congrFun hP (Sum.inl i)) (Sum.inl j)
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.neg_apply,
        Matrix.mul_diagonal, Matrix.diagonal_mul, hB, Matrix.zero_apply] at h11
      have hfac : (lam i - lam j) * B i j = 0 := by
        rw [sub_mul, mul_comm (lam j) (B i j), sub_eq_add_neg, add_comm]
        exact h11
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr (hdist i j hij))
    have hC_off : ∀ i j : Fin r, i ≠ j → C i j = 0 := by
      intro i j hij
      have h22 := congrFun (congrFun hP (Sum.inr i)) (Sum.inr j)
      simp only [Matrix.fromBlocks_apply₂₂, Matrix.sub_apply,
        Matrix.mul_diagonal, Matrix.diagonal_mul, hC, Matrix.zero_apply] at h22
      have hfac : (lam j - lam i) * C i j = 0 := by
        rw [sub_mul, mul_comm (lam j) (C i j)]
        exact h22
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr (hdist j i (fun h => hij h.symm)))
    have hA_off : ∀ i j : Fin r, i ≠ j → A i j = 0 := by
      intro i j hij
      have h12 := congrFun (congrFun hP (Sum.inl i)) (Sum.inr j)
      simp only [Matrix.fromBlocks_apply₁₂, Matrix.add_apply,
        Matrix.mul_diagonal, Matrix.diagonal_mul, hDT, Matrix.neg_apply,
        Matrix.zero_apply, mul_neg] at h12
      have hfac : (lam j - lam i) * A i j = 0 := by
        rw [sub_mul, mul_comm (lam j) (A i j), sub_eq_add_neg]
        exact h12
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr (hdist j i (fun h => hij h.symm)))
    refine ⟨fun i j hij => ⟨hA_off i j hij, hB_off i j hij, hC_off i j hij, ?_⟩,
            fun i => hD_eq i i⟩
    rw [hD_eq i j, hA_off j i (fun h => hij h.symm), neg_zero]
  · rintro ⟨hoff, hdiag⟩
    have hB : B.transpose = B := by
      ext i j
      if hij : i = j then
        subst hij; rfl
      else
        rw [Matrix.transpose_apply, (hoff j i (fun h => hij h.symm)).2.1, (hoff i j hij).2.1]
    have hC : C.transpose = C := by
      ext i j
      if hij : i = j then
        subst hij; rfl
      else
        rw [Matrix.transpose_apply, (hoff j i (fun h => hij h.symm)).2.2.1, (hoff i j hij).2.2.1]
    have hAD : A + D.transpose = 0 := by
      ext i j
      simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply]
      if hij : i = j then
        subst hij; rw [hdiag i, add_neg_cancel]
      else
        rw [(hoff i j hij).1, (hoff j i (fun h => hij h.symm)).2.2.2, add_zero]
    have hDT : D.transpose = -A := eq_neg_of_add_eq_zero_right hAD
    refine ⟨hJ_iff.mpr ⟨hB, hC, hAD⟩, ?_⟩
    rw [hP_expand]
    ext idx₁ idx₂
    rcases idx₁ with i | i <;> rcases idx₂ with j | j
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.neg_apply,
        Matrix.mul_diagonal, Matrix.diagonal_mul, hB, Matrix.zero_apply]
      if hij : i = j then
        subst hij; rw [mul_comm (B i i) (lam i), neg_add_cancel]
      else
        rw [(hoff i j hij).2.1, zero_mul, mul_zero, neg_zero, add_zero]
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.add_apply,
        Matrix.mul_diagonal, Matrix.diagonal_mul, hDT, Matrix.neg_apply,
        Matrix.zero_apply, mul_neg]
      if hij : i = j then
        subst hij; rw [mul_comm (A i i) (lam i), add_neg_cancel]
      else
        rw [(hoff i j hij).1, zero_mul, mul_zero, neg_zero, add_zero]
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.sub_apply, Matrix.neg_apply,
        Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.zero_apply]
      if hij : i = j then
        subst hij; rw [Matrix.transpose_apply, hdiag i, neg_mul, neg_neg,
          mul_comm (A i i) (lam i), sub_self]
      else
        rw [(hoff i j hij).2.2.2, Matrix.transpose_apply, (hoff j i (fun h => hij h.symm)).1,
            zero_mul, mul_zero, neg_zero, sub_self]
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.sub_apply,
        Matrix.mul_diagonal, Matrix.diagonal_mul, hC, Matrix.zero_apply]
      if hij : i = j then
        subst hij; rw [mul_comm (C i i) (lam i), sub_self]
      else
        rw [(hoff i j hij).2.2.1, zero_mul, mul_zero, sub_self]

/-! ### Final Assembly -/

private lemma main_proof : type_of% @OMA.S_mo_483854.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact cong_alt_action
  · exact scalar_center_action
  · exact altPairing_cong
  · exact card_lt_pairs
  · exact naiveModuliBound_symm
  · exact naiveModuliBound_pos
  · exact naiveModuliBound_small
  · exact gsp_stabilizer
  · exact cong_to_sim
  · exact sympJ_inv_and_pencil
  · exact crossRatio_mobius
  · exact crossRatio_surjective
  · exact regular_pencil_stabilizer

end OMA.P_mo_483854

theorem OMA.solution : type_of% @OMA.S_mo_483854.main :=
  OMA.P_mo_483854.main_proof
