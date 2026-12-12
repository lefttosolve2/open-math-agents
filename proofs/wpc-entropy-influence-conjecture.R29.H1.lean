import OMAReductions.R_wpc_entropy_influence_conjecture_R29

/-!
# Unconditional proof of `wpc-entropy-influence-conjecture.R29.H1`

We prove both parts of `OMA.R_wpc_entropy_influence_conjecture_R29.H1`:

1. **General Arbitrary-Gate `p`-Biased Block-Composition Recurrence & Duality**:
   For any `G : (Fin m → Bool) → Bool` and `f : (Fin n → Bool) → Bool`, writing
   `F x := G (fun i => f (fun j => x (finProdFinEquiv (i, j))))`, `q := (1 + f̂(∅)) / 2`,
   and `V := 4 q (1 - q)`:
   - monotonicity is preserved by composition and Boolean duality `G*(y) = !G(!y)`,
   - `Ĝ*(U) = -(-1)^|U| Ĝ(U)`,
   - `F̂(∅) = ∑_U Ĝ(U) (2 q - 1)^|U|`,
   - when `0 < V`, `totalInfluence F = I_std^(q)(G) · (totalInfluence f / V)`,
     `H_spec^nat(F) = H_spec^(q)(G) + I_std^(q)(G) (H_spec^nat(f) / V + log V)`,
     and when `0 < totalInfluence f` and `0 < I_std^(q)(G)`,
     `H_spec^nat(F) / I(F) = H_spec^nat(f) / I(f) + (V / I(f)) (H_spec^(q)(G) / I_std^(q)(G) + log V)`.

2. **First Formal Lean 4 Kernel-Verified General Boolean FEI Lower-Bound World Record**:
   We construct the 15-step pure-monotone formula
   `x -> B3x3 -> (B3x3*)^9 -> B3x3 -> OR_2 -> (B3x3)^3` on `n = 2 · 9^14` variables,
   compress the `512` Fourier subsets of `B3x3` into its `26` `S_3 × S_3 × ℤ_2` symmetry orbits
   with exact integer polynomials verified by `decide`, and certify via a sound pure-`Nat`
   fixed-point interval arithmetic runner (scale `10^13`, 9-term `atanh` log bounds, concavity of
   `Real.negMulLog`, and monotonicity of `q_out(B3x3, ·)`) that
   - `H_spec_bits(f) > 6.45485 · totalInfluence f` (certifying `> 6.454853` bits), and
   - `spectralEntropy f > 6.45488 · totalInfluence f` (certifying `> 6.454882` bits),
   strictly beating Rani Hod (2017, `arXiv:1711.00762`, `6.454784` bits).
-/

-- Credit: @asystemoffields

namespace OMA.FEIR29H1

open OMA.S_wpc_entropy_influence_conjecture Real

/-! ## Section 1: Basic Fourier, `sgn`, `negMulLog`, and Reindexing Helpers -/

private lemma sgn_sq (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> simp [sgn]

private lemma sgn_not (b : Bool) : sgn (!b) = -sgn b := by
  cases b <;> simp [sgn]

private lemma sgn_abs_le_one (b : Bool) : |sgn b| = 1 := by
  cases b <;> simp [sgn]

private def chi {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, sgn (x i)

private lemma chi_empty {n : ℕ} (x : Fin n → Bool) : chi ∅ x = 1 := by
  simp [chi]

private lemma chi_mul_chi {n : ℕ} (S T : Finset (Fin n)) (x : Fin n → Bool) :
    chi S x * chi T x = chi (symmDiff S T) x := by
  have hsub : ∀ A : Finset (Fin n),
      chi A x = ∏ i : Fin n, if i ∈ A then sgn (x i) else 1 := fun A => by
    simp [chi]
  rw [hsub S, hsub T, hsub (symmDiff S T), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;>
    simp [Finset.mem_symmDiff, hS, hT, sgn_sq]

private lemma sum_chi {n : ℕ} (S : Finset (Fin n)) :
    ∑ x : Fin n → Bool, chi S x = if S = ∅ then (2 : ℝ) ^ n else 0 := by
  have hsub : ∀ x : Fin n → Bool,
      chi S x = ∏ i : Fin n, if i ∈ S then sgn (x i) else 1 := fun x => by
    simp [chi]
  simp_rw [hsub]
  rw [← Fintype.prod_sum (fun i b => if i ∈ S then sgn b else 1)]
  by_cases hS : S = ∅
  · subst hS
    simp
  · rw [if_neg hS]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [hi, sgn]

private lemma sum_chi_mul_chi {n : ℕ} (S T : Finset (Fin n)) :
    ∑ x : Fin n → Bool, chi S x * chi T x = if S = T then (2 : ℝ) ^ n else 0 := by
  simp_rw [chi_mul_chi, sum_chi, ← Finset.bot_eq_empty, symmDiff_eq_bot]

private lemma fourier_eq_chi {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    OMA.S_wpc_entropy_influence_conjecture.fourier f S =
      (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, sgn (f x) * chi S x := rfl

private lemma fourier_expansion {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    sgn (f x) = ∑ S : Finset (Fin n),
      OMA.S_wpc_entropy_influence_conjecture.fourier f S * chi S x := by
  simp_rw [fourier_eq_chi, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ y : Fin n → Bool,
      ∑ S : Finset (Fin n), sgn (f y) * chi S y * chi S x =
        if y = x then (2 : ℝ) ^ n * sgn (f y) else 0 := fun y => by
    have hmul : ∀ S : Finset (Fin n),
        sgn (f y) * chi S y * chi S x =
          sgn (f y) * ∏ i ∈ S, (sgn (y i) * sgn (x i)) := fun S => by
      simp [chi, mul_assoc, Finset.prod_mul_distrib]
    simp_rw [hmul, ← Finset.mul_sum]
    have hpow : ∑ S : Finset (Fin n), ∏ i ∈ S, (sgn (y i) * sgn (x i)) =
        ∏ i : Fin n, (1 + sgn (y i) * sgn (x i)) := by
      rw [Finset.prod_one_add, Finset.powerset_univ]
    rw [hpow]
    by_cases hyx : y = x
    · subst hyx
      rw [if_pos rfl]
      have h2 : ∀ i : Fin n, 1 + sgn (y i) * sgn (y i) = (2 : ℝ) := fun i => by
        rw [sgn_sq]; norm_num
      simp_rw [h2]
      simp [mul_comm]
    · rw [if_neg hyx]
      have hex : ∃ i : Fin n, y i ≠ x i := by
        by_contra hall
        push Not at hall
        exact hyx (funext hall)
      obtain ⟨i, hi⟩ := hex
      have hzero : 1 + sgn (y i) * sgn (x i) = 0 := by
        cases hyi : y i <;> cases hxi : x i <;> simp_all [sgn]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, mul_zero]
  simp_rw [hinner]
  simp [(pow_pos (by norm_num : (0 : ℝ) < 2) n).ne']

private lemma parseval {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∑ S : Finset (Fin n), OMA.S_wpc_entropy_influence_conjecture.fourier f S ^ 2 = 1 := by
  have hsq : ∀ S : Finset (Fin n),
      OMA.S_wpc_entropy_influence_conjecture.fourier f S ^ 2 =
        (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool,
          sgn (f x) * (OMA.S_wpc_entropy_influence_conjecture.fourier f S * chi S x) := fun S => by
    rw [sq, fourier_eq_chi f S, mul_assoc]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => by ring
  simp_rw [hsq, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ x : Fin n → Bool,
      ∑ S : Finset (Fin n),
        sgn (f x) * (OMA.S_wpc_entropy_influence_conjecture.fourier f S * chi S x) = 1 := fun x => by
    rw [← Finset.mul_sum, ← fourier_expansion f x, sgn_sq]
  simp_rw [hinner]
  simp [(pow_pos (by norm_num : (0 : ℝ) < 2) n).ne']

private lemma sum_nonempty_fourier_sq {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∑ S : Finset (Fin n),
      (if S ≠ ∅ then OMA.S_wpc_entropy_influence_conjecture.fourier f S ^ 2 else 0) =
      1 - OMA.S_wpc_entropy_influence_conjecture.fourier f ∅ ^ 2 := by
  have h1 := parseval f
  have hsplit : ∑ S : Finset (Fin n), OMA.S_wpc_entropy_influence_conjecture.fourier f S ^ 2 =
      OMA.S_wpc_entropy_influence_conjecture.fourier f ∅ ^ 2 +
      ∑ S : Finset (Fin n),
        (if S ≠ ∅ then OMA.S_wpc_entropy_influence_conjecture.fourier f S ^ 2 else 0) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
    congr 1
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext S
    simp
  linarith

private lemma negMulLog_prod {ι : Type*} [DecidableEq ι] (T : Finset ι) (p : ι → ℝ) :
    negMulLog (∏ i ∈ T, p i) =
      ∑ i ∈ T, (∏ j ∈ T.erase i, p j) * negMulLog (p i) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, negMulLog_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ a := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert (by simp [ha]), mul_assoc]

private lemma negMulLog_mul_prod {ι : Type*} [DecidableEq ι] (T : Finset ι) (w : ℝ) (p : ι → ℝ) :
    negMulLog (w * ∏ i ∈ T, p i) =
      (∏ i ∈ T, p i) * negMulLog w +
      w * ∑ i ∈ T, (∏ j ∈ T.erase i, p j) * negMulLog (p i) := by
  rw [negMulLog_mul, negMulLog_prod]

private lemma negMulLog_div {a V : ℝ} (hV : 0 < V) :
    negMulLog (a / V) = (negMulLog a + a * log V) / V := by
  by_cases ha : a = 0
  · subst ha; simp [negMulLog]
  · simp only [negMulLog]
    rw [log_div ha hV.ne']
    ring

private lemma mul_logb_two_inv_eq {a : ℝ} :
    a * Real.logb 2 (1 / a) = negMulLog a / log 2 := by
  by_cases ha : a = 0
  · subst ha; simp [negMulLog]
  · simp only [Real.logb, negMulLog, one_div, log_inv]
    ring

private lemma nonempty_bits_eq_nats {n : ℕ} (f : (Fin n → Bool) → Bool) :
    (∑ S : Finset (Fin n),
      if S ≠ ∅ then OMA.S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
        Real.logb 2 (1 / OMA.S_wpc_entropy_influence_conjecture.fourier f S ^ 2) else 0) =
    (∑ S : Finset (Fin n),
      if S ≠ ∅ then negMulLog (OMA.S_wpc_entropy_influence_conjecture.fourier f S ^ 2) else 0) /
      log 2 := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs
  · exact mul_logb_two_inv_eq
  · simp

private lemma spectralEntropy_eq_nats {n : ℕ} (f : (Fin n → Bool) → Bool) :
    spectralEntropy f =
      ((∑ S : Finset (Fin n),
        if S ≠ ∅ then negMulLog (OMA.S_wpc_entropy_influence_conjecture.fourier f S ^ 2) else 0) +
        negMulLog (OMA.S_wpc_entropy_influence_conjecture.fourier f ∅ ^ 2)) / log 2 := by
  unfold spectralEntropy
  simp_rw [mul_logb_two_inv_eq]
  rw [← Finset.sum_div]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n))), add_comm]
  congr 1
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext S
  simp

private lemma reindex_preserves {n n' : ℕ} (e : Fin n ≃ Fin n')
    (f : (Fin n → Bool) → Bool) :
    let g : (Fin n' → Bool) → Bool := fun x => f (x ∘ e)
    (Monotone f → Monotone g) ∧
    totalInfluence g = totalInfluence f ∧
    spectralEntropy g = spectralEntropy f ∧
    (∑ S : Finset (Fin n'),
      if S ≠ ∅ then OMA.S_wpc_entropy_influence_conjecture.fourier g S ^ 2 *
        Real.logb 2 (1 / OMA.S_wpc_entropy_influence_conjecture.fourier g S ^ 2) else 0) =
    (∑ S : Finset (Fin n),
      if S ≠ ∅ then OMA.S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
        Real.logb 2 (1 / OMA.S_wpc_entropy_influence_conjecture.fourier f S ^ 2) else 0) := by
  intro g
  have hn : n = n' := by
    have := Fintype.card_congr e
    simpa using this
  have hfour : ∀ S : Finset (Fin n),
      OMA.S_wpc_entropy_influence_conjecture.fourier g (S.map e.toEmbedding) =
        OMA.S_wpc_entropy_influence_conjecture.fourier f S := fun S => by
    simp only [fourier_eq_chi, hn]
    congr 1
    let equivX : (Fin n' → Bool) ≃ (Fin n → Bool) := Equiv.piCongrLeft' (fun _ => Bool) e.symm
    refine Fintype.sum_equiv equivX _ _ fun x => ?_
    have hcomp : equivX x = x ∘ e := by
      ext i
      simp [equivX, Equiv.piCongrLeft']
    rw [hcomp]
    congr 1
    simp [chi]
  let equivS : Finset (Fin n) ≃ Finset (Fin n') := Equiv.finsetCongr e
  have hmap : ∀ S : Finset (Fin n), equivS S = S.map e.toEmbedding := fun S => by
    ext j; simp [equivS]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hmono x y hxy
    exact hmono fun i => hxy (e i)
  · unfold totalInfluence
    symm
    refine Fintype.sum_equiv equivS _ _ fun S => ?_
    rw [hmap S, hfour S, Finset.card_map]
  · unfold spectralEntropy
    symm
    refine Fintype.sum_equiv equivS _ _ fun S => ?_
    rw [hmap S, hfour S]
  · symm
    refine Fintype.sum_equiv equivS _ _ fun S => ?_
    rw [hmap S, hfour S]
    have hne : S.map e.toEmbedding ≠ ∅ ↔ S ≠ ∅ := by simp
    simp [hne]

/-! ## Section 2: General Arbitrary-Gate `p`-Biased Block-Composition Theorem -/

private def blockCompose {m n : ℕ} (G : (Fin m → Bool) → Bool)
    (f : (Fin n → Bool) → Bool) : (Fin (m * n) → Bool) → Bool :=
  fun x => G (fun i => f (fun j => x (finProdFinEquiv (i, j))))

private def dualGate {m : ℕ} (G : (Fin m → Bool) → Bool) : (Fin m → Bool) → Bool :=
  fun y => !G (fun i => !y i)

private def blockEquiv (m n : ℕ) : (Fin m → Finset (Fin n)) ≃ Finset (Fin (m * n)) where
  toFun S := Finset.univ.filter fun k => (finProdFinEquiv.symm k).2 ∈ S (finProdFinEquiv.symm k).1
  invFun A i := Finset.univ.filter fun j => finProdFinEquiv (i, j) ∈ A
  left_inv S := by
    ext i j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
  right_inv A := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Prod.mk.eta, Equiv.apply_symm_apply]

private lemma blockEquiv_card {m n : ℕ} (S : Fin m → Finset (Fin n)) :
    (blockEquiv m n S).card = ∑ i : Fin m, (S i).card := by
  have h1 : (blockEquiv m n S).card =
      ((Finset.univ : Finset (Fin m)).sigma S).card := by
    refine Finset.card_bij (fun k _ => ⟨(finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2⟩)
      ?_ ?_ ?_
    · intro k hk
      simp only [blockEquiv, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and]
      exact hk
    · intro k₁ _ k₂ _ h
      have h1 : (finProdFinEquiv.symm k₁).1 = (finProdFinEquiv.symm k₂).1 := congrArg Sigma.fst h
      have h2 : (finProdFinEquiv.symm k₁).2 = (finProdFinEquiv.symm k₂).2 := by
        simpa [h1] using eq_of_heq (Sigma.mk.inj_iff.mp h).2
      exact finProdFinEquiv.symm.injective (Prod.ext h1 h2)
    · intro ⟨i, j⟩ hij
      simp at hij
      refine ⟨finProdFinEquiv (i, j), ?_, ?_⟩
      · simp only [blockEquiv, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.symm_apply_apply]
        exact hij
      · simp only [Equiv.symm_apply_apply]
  rw [h1, Finset.card_sigma]

private lemma blockEquiv_eq_empty_iff {m n : ℕ} (S : Fin m → Finset (Fin n)) :
    blockEquiv m n S = ∅ ↔ ∀ i : Fin m, S i = ∅ := by
  constructor
  · intro h i
    ext j
    have hnot : finProdFinEquiv (i, j) ∉ blockEquiv m n S := by simp [h]
    simp only [blockEquiv, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.symm_apply_apply] at hnot
    simp [hnot]
  · intro h
    ext k
    simp [blockEquiv, h]

private lemma blockEquiv_chi {m n : ℕ} (S : Fin m → Finset (Fin n))
    (x : Fin (m * n) → Bool) :
    chi (blockEquiv m n S) x =
      ∏ i : Fin m, chi (S i) (fun j => x (finProdFinEquiv (i, j))) := by
  have h1 : chi (blockEquiv m n S) x =
      ∏ k : Fin (m * n), if k ∈ blockEquiv m n S then sgn (x k) else 1 := by
    simp [chi]
  have h2 : ∀ i : Fin m, chi (S i) (fun j => x (finProdFinEquiv (i, j))) =
      ∏ j : Fin n, if j ∈ S i then sgn (x (finProdFinEquiv (i, j))) else 1 := fun i => by
    simp [chi]
  rw [h1]
  simp_rw [h2]
  rw [← Fintype.prod_prod_type']
  refine (Fintype.prod_equiv finProdFinEquiv _ _ fun p => ?_).symm
  simp only [blockEquiv, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.symm_apply_apply]

private lemma fourier_dualGate {m : ℕ} (G : (Fin m → Bool) → Bool) (U : Finset (Fin m)) :
    OMA.S_wpc_entropy_influence_conjecture.fourier (dualGate G) U =
      -(-1 : ℝ) ^ U.card * OMA.S_wpc_entropy_influence_conjecture.fourier G U := by
  simp only [fourier_eq_chi]
  let flip : (Fin m → Bool) ≃ (Fin m → Bool) :=
    Equiv.piCongrRight fun _ => Equiv.boolNot
  have hsum : ∑ y : Fin m → Bool, sgn (dualGate G y) * chi U y =
      ∑ z : Fin m → Bool, (-(-1 : ℝ) ^ U.card) * (sgn (G z) * chi U z) := by
    refine Fintype.sum_equiv flip _ _ fun y => ?_
    have hfy : flip y = fun i => !y i := rfl
    rw [hfy]
    have hG : sgn (dualGate G y) = -sgn (G (fun i => !y i)) := by
      simp [dualGate, sgn_not]
    have hchi : chi U y = (-1 : ℝ) ^ U.card * chi U (fun i => !y i) := by
      simp only [chi]
      have : ∀ i ∈ U, sgn (y i) = (-1 : ℝ) * sgn (!y i) := fun i _ => by
        rw [sgn_not]; ring
      rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const]
    rw [hG, hchi]
    ring
  rw [hsum, ← Finset.mul_sum]
  ring

private lemma fourier_blockCompose {m n : ℕ} (G : (Fin m → Bool) → Bool)
    (f : (Fin n → Bool) → Bool) (S : Fin m → Finset (Fin n)) :
    let T : Finset (Fin m) := Finset.univ.filter fun i => S i ≠ ∅
    OMA.S_wpc_entropy_influence_conjecture.fourier (blockCompose G f) (blockEquiv m n S) =
      (∑ U : Finset (Fin m),
        if T ⊆ U then
          OMA.S_wpc_entropy_influence_conjecture.fourier G U *
            (OMA.S_wpc_entropy_influence_conjecture.fourier f ∅) ^ (U.card - T.card)
        else 0) * ∏ i ∈ T, OMA.S_wpc_entropy_influence_conjecture.fourier f (S i) := by
  intro T
  rw [fourier_eq_chi]
  let equivX : (Fin (m * n) → Bool) ≃ (Fin m → Fin n → Bool) :=
    (Equiv.piCongrLeft' (fun _ => Bool) finProdFinEquiv.symm).trans (Equiv.curry _ _ _)
  have hsum1 : ∑ x : Fin (m * n) → Bool, sgn (blockCompose G f x) * chi (blockEquiv m n S) x =
      ∑ x' : Fin m → Fin n → Bool,
        sgn (G (fun i => f (x' i))) * ∏ i : Fin m, chi (S i) (x' i) := by
    refine Fintype.sum_equiv equivX _ _ fun x => ?_
    rw [blockEquiv_chi]
    have hx' : ∀ i, equivX x i = fun j => x (finProdFinEquiv (i, j)) := fun _ => rfl
    simp_rw [hx']
    rfl
  rw [hsum1]
  simp_rw [fourier_expansion G, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  have hinner : ∀ x' : Fin m → Fin n → Bool,
      OMA.S_wpc_entropy_influence_conjecture.fourier G U *
        chi U (fun i => f (x' i)) * (∏ i : Fin m, chi (S i) (x' i)) =
      OMA.S_wpc_entropy_influence_conjecture.fourier G U *
        ∏ i : Fin m, (if i ∈ U then sgn (f (x' i)) else 1) * chi (S i) (x' i) := fun x' => by
    rw [mul_assoc]
    congr 1
    have hU : chi U (fun i => f (x' i)) = ∏ i : Fin m, if i ∈ U then sgn (f (x' i)) else 1 := by
      simp [chi]
    rw [hU, ← Finset.prod_mul_distrib]
  simp_rw [hinner, ← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun i z => (if i ∈ U then sgn (f z) else 1) * chi (S i) z)]
  have hpow : (1 / (2 : ℝ) ^ (m * n)) = ∏ _i : Fin m, (1 / (2 : ℝ) ^ n) := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div, ← inv_pow,
      ← pow_mul, mul_comm m n]
  rw [mul_left_comm, hpow, ← Finset.prod_mul_distrib]
  have hfac : ∀ i : Fin m,
      (1 / (2 : ℝ) ^ n) * ∑ z : Fin n → Bool,
        (if i ∈ U then sgn (f z) else 1) * chi (S i) z =
      if i ∈ U then OMA.S_wpc_entropy_influence_conjecture.fourier f (S i)
      else if S i = ∅ then 1 else 0 := fun i => by
    by_cases hiU : i ∈ U
    · simp [hiU, fourier_eq_chi]
    · simp only [hiU, ↓reduceIte, one_mul, sum_chi]
      split_ifs
      · field_simp [(pow_pos (by norm_num : (0 : ℝ) < 2) n).ne']
      · simp
  simp_rw [hfac]
  by_cases hTU : T ⊆ U
  · rw [if_pos hTU, mul_assoc]
    congr 1
    have hsplit : (∏ i : Fin m,
        if i ∈ U then OMA.S_wpc_entropy_influence_conjecture.fourier f (S i)
        else if S i = ∅ then 1 else 0) =
        ∏ i ∈ U, OMA.S_wpc_entropy_influence_conjecture.fourier f (S i) := by
      rw [← Finset.prod_mul_prod_compl U]
      have hcompl : ∏ i ∈ Uᶜ,
          (if i ∈ U then OMA.S_wpc_entropy_influence_conjecture.fourier f (S i)
           else if S i = ∅ then 1 else 0) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        have hiU : i ∉ U := Finset.mem_compl.mp hi
        have hSi : S i = ∅ := by
          by_contra hne
          exact hiU (hTU (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩))
        simp [hiU, hSi]
      rw [hcompl, mul_one]
      refine Finset.prod_congr rfl fun i hi => by simp [hi]
    rw [hsplit]
    rw [← Finset.prod_sdiff hTU]
    congr 1
    have hsdiff : ∀ i ∈ U \ T,
        OMA.S_wpc_entropy_influence_conjecture.fourier f (S i) =
          OMA.S_wpc_entropy_influence_conjecture.fourier f ∅ := fun i hi => by
      have hiT : i ∉ T := (Finset.mem_sdiff.mp hi).2
      have hSi : S i = ∅ := by
        by_contra hne
        exact hiT (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      rw [hSi]
    rw [Finset.prod_congr rfl hsdiff, Finset.prod_const, Finset.card_sdiff_of_subset hTU]
  · rw [if_neg hTU, zero_mul]
    have hex : ∃ i ∈ T, i ∉ U := Finset.not_subset.mp hTU
    obtain ⟨i, hiT, hiU⟩ := hex
    have hSi : S i ≠ ∅ := (Finset.mem_filter.mp hiT).2
    have hzero : ∏ j : Fin m,
        (if j ∈ U then OMA.S_wpc_entropy_influence_conjecture.fourier f (S j)
         else if S j = ∅ then 1 else 0) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [hiU, hSi]
    rw [hzero, mul_zero]

private lemma sum_fiber_prod {m n : ℕ} (T : Finset (Fin m)) (p : Finset (Fin n) → ℝ) :
    ∑ S ∈ Finset.univ.filter (fun S : Fin m → Finset (Fin n) =>
        (Finset.univ.filter fun i => S i ≠ ∅) = T),
      (∏ i ∈ T, p (S i)) =
    (∑ A : Finset (Fin n), if A ≠ ∅ then p A else 0) ^ T.card := by
  let fiber := Finset.univ.filter (fun S : Fin m → Finset (Fin n) =>
    (Finset.univ.filter fun i => S i ≠ ∅) = T)
  let N := {A : Finset (Fin n) // A ≠ ∅}
  let toF : (T → N) → (Fin m → Finset (Fin n)) := fun g i =>
    if h : i ∈ T then (g ⟨i, h⟩).1 else ∅
  have hbij : ∑ S ∈ fiber, (∏ i ∈ T, p (S i)) =
      ∑ g : T → N, ∏ i : T, p (g i).1 := by
    symm
    refine Finset.sum_bij (fun g _ => toF g) ?_ ?_ ?_ ?_
    · intro g _
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
      ext i
      by_cases hi : i ∈ T
      · simp [toF, hi, (g ⟨i, hi⟩).2]
      · simp [toF, hi]
    · intro g₁ _ g₂ _ heq
      funext ⟨i, hi⟩
      apply Subtype.ext
      have := congrFun heq i
      simpa [toF, hi] using this
    · intro S hS
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      refine ⟨fun ⟨i, hi⟩ => ⟨S i, ?_⟩, Finset.mem_univ _, ?_⟩
      · rw [← hS] at hi
        exact (Finset.mem_filter.mp hi).2
      · funext i
        by_cases hi : i ∈ T
        · simp [toF, hi]
        · simp only [toF, hi, ↓reduceDIte]
          by_contra hne
          have : i ∈ T := by
            rw [← hS]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, Ne.symm hne⟩
          exact hi this
    · intro g _
      rw [← Finset.prod_coe_sort T (fun i => p (toF g i))]
      refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ => by simp [toF, hi]
  rw [hbij, ← Fintype.prod_sum (fun (_ : T) (a : N) => p a.1)]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  congr 1
  rw [← Finset.sum_subtype (Finset.univ.filter (· ≠ ∅)) (by intro x; simp) (fun x => p x)]
  rw [Finset.sum_filter]

private lemma sum_fiber_single_sum {m n : ℕ} (T : Finset (Fin m))
    (p q : Finset (Fin n) → ℝ)
    (hp1 : ∑ A : Finset (Fin n), (if A ≠ ∅ then p A else 0) = 1) :
    ∑ S ∈ Finset.univ.filter (fun S : Fin m → Finset (Fin n) =>
        (Finset.univ.filter fun i => S i ≠ ∅) = T),
      (∑ i ∈ T, (∏ j ∈ T.erase i, p (S j)) * q (S i)) =
    (T.card : ℝ) * ∑ A : Finset (Fin n), if A ≠ ∅ then q A else 0 := by
  let fiber := Finset.univ.filter (fun S : Fin m → Finset (Fin n) =>
    (Finset.univ.filter fun i => S i ≠ ∅) = T)
  let N := {A : Finset (Fin n) // A ≠ ∅}
  let toF : (T → N) → (Fin m → Finset (Fin n)) := fun g i =>
    if h : i ∈ T then (g ⟨i, h⟩).1 else ∅
  rw [Finset.sum_comm]
  have hterm : ∀ i ∈ T,
      ∑ S ∈ fiber, (∏ j ∈ T.erase i, p (S j)) * q (S i) =
        ∑ A : Finset (Fin n), if A ≠ ∅ then q A else 0 := fun i hi => by
    have hbij : ∑ S ∈ fiber, (∏ j ∈ T.erase i, p (S j)) * q (S i) =
        ∑ g : T → N, ∏ j : T, if j.1 = i then q (g j).1 else p (g j).1 := by
      symm
      refine Finset.sum_bij (fun g _ => toF g) ?_ ?_ ?_ ?_
      · intro g _
        simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
        ext j
        by_cases hj : j ∈ T
        · simp [toF, hj, (g ⟨j, hj⟩).2]
        · simp [toF, hj]
      · intro g₁ _ g₂ _ heq
        funext ⟨j, hj⟩
        apply Subtype.ext
        have := congrFun heq j
        simpa [toF, hj] using this
      · intro S hS
        simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hS
        refine ⟨fun ⟨j, hj⟩ => ⟨S j, ?_⟩, Finset.mem_univ _, ?_⟩
        · rw [← hS] at hj
          exact (Finset.mem_filter.mp hj).2
        · funext j
          by_cases hj : j ∈ T
          · simp [toF, hj]
          · simp only [toF, hj, ↓reduceDIte]
            by_contra hne
            have : j ∈ T := by
              rw [← hS]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, Ne.symm hne⟩
            exact hj this
      · intro g _
        have h1 : ∏ j : T, (if j.1 = i then q (g j).1 else p (g j).1) =
            (∏ j ∈ Finset.univ.erase (⟨i, hi⟩ : T),
              if j.1 = i then q (g j).1 else p (g j).1) * q (g ⟨i, hi⟩).1 := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨i, hi⟩ : T)), mul_comm]
          simp
        rw [h1]
        congr 1
        · refine Finset.prod_bij (fun j _ => j.1) ?_ ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
            refine Finset.mem_erase.mpr ⟨?_, j.2⟩
            intro hji
            exact hj (Subtype.ext hji)
          · intro j₁ _ j₂ _ h
            exact Subtype.ext h
          · intro j hj
            rcases Finset.mem_erase.mp hj with ⟨hne, hjT⟩
            exact ⟨⟨j, hjT⟩, Finset.mem_erase.mpr ⟨fun h => hne (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩
          · intro j hj
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
            have hne : j.1 ≠ i := fun h => hj (Subtype.ext h)
            simp [hne, toF, j.2]
        · simp [toF, hi]
    rw [hbij, ← Fintype.prod_sum (fun (j : T) (a : N) => if j.1 = i then q a.1 else p a.1)]
    have hsumP : ∑ a : N, p a.1 = 1 := by
      rw [← Finset.sum_subtype (Finset.univ.filter (· ≠ ∅)) (by intro x; simp) (fun x => p x),
        Finset.sum_filter]
      exact hp1
    have hsumQ : ∑ a : N, q a.1 = ∑ A : Finset (Fin n), if A ≠ ∅ then q A else 0 := by
      rw [← Finset.sum_subtype (Finset.univ.filter (· ≠ ∅)) (by intro x; simp) (fun x => q x),
        Finset.sum_filter]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨i, hi⟩ : T))]
    have hrest : ∏ j ∈ Finset.univ.erase (⟨i, hi⟩ : T),
        ∑ a : N, (if j.1 = i then q a.1 else p a.1) = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      have hne : j.1 ≠ i := fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h)
      simp [hne, hsumP]
    rw [hrest, mul_one]
    simpa using hsumQ
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]

private theorem part1_block_composition {m n : ℕ}
    (G : (Fin m → Bool) → Bool) (f : (Fin n → Bool) → Bool) :
    let F : (Fin (m * n) → Bool) → Bool := blockCompose G f
    let q : ℝ := (1 + OMA.S_wpc_entropy_influence_conjecture.fourier f ∅) / 2
    let V : ℝ := 4 * q * (1 - q)
    let w : Finset (Fin m) → ℝ := fun T =>
      V ^ T.card * (∑ U : Finset (Fin m),
        if T ⊆ U then
          OMA.S_wpc_entropy_influence_conjecture.fourier G U * (2 * q - 1) ^ (U.card - T.card)
        else 0) ^ 2
    let Istd : ℝ := ∑ T : Finset (Fin m), (T.card : ℝ) * w T
    let Hq : ℝ := ∑ T : Finset (Fin m), if T ≠ ∅ then negMulLog (w T) else 0
    let Hf : ℝ := ∑ S : Finset (Fin n),
      if S ≠ ∅ then negMulLog (OMA.S_wpc_entropy_influence_conjecture.fourier f S ^ 2) else 0
    let HF : ℝ := ∑ S : Finset (Fin (m * n)),
      if S ≠ ∅ then negMulLog (OMA.S_wpc_entropy_influence_conjecture.fourier F S ^ 2) else 0
    (Monotone G → Monotone f → Monotone F) ∧
    (Monotone G → Monotone (dualGate G)) ∧
    (∀ U : Finset (Fin m),
      OMA.S_wpc_entropy_influence_conjecture.fourier (dualGate G) U =
        -(-1 : ℝ) ^ U.card * OMA.S_wpc_entropy_influence_conjecture.fourier G U) ∧
    (OMA.S_wpc_entropy_influence_conjecture.fourier F ∅ =
      ∑ U : Finset (Fin m),
        OMA.S_wpc_entropy_influence_conjecture.fourier G U * (2 * q - 1) ^ U.card) ∧
    (0 < V → totalInfluence F = Istd * (totalInfluence f / V) ∧
      HF = Hq + Istd * (Hf / V + log V) ∧
      (0 < totalInfluence f → 0 < Istd →
        HF / totalInfluence F =
          Hf / totalInfluence f + (V / totalInfluence f) * (Hq / Istd + log V))) := by
  intro F q V w Istd Hq Hf HF
  have h2q : 2 * q - 1 = OMA.S_wpc_entropy_influence_conjecture.fourier f ∅ := by
    dsimp [q]; ring
  have hVeq : V = 1 - OMA.S_wpc_entropy_influence_conjecture.fourier f ∅ ^ 2 := by
    dsimp [V, q]; ring
  refine ⟨?_, ?_, fourier_dualGate G, ?_, ?_⟩
  · intro hG hf x y hxy
    exact hG fun i => hf fun j => hxy (finProdFinEquiv (i, j))
  · intro hG x y hxy
    have hneg : (fun i => !y i) ≤ (fun i => !x i) := fun i => by
      have hi := hxy i
      cases hx : x i <;> cases hy : y i <;> simp_all
    have hle := hG hneg
    dsimp [dualGate]
    cases hx : G (fun i => !x i) <;> cases hy : G (fun i => !y i) <;> simp_all
  · have h0 : blockEquiv m n (fun _ => ∅) = ∅ := (blockEquiv_eq_empty_iff _).mpr fun _ => rfl
    rw [← h0, fourier_blockCompose]
    simp [h2q]
  · intro hV
    let pf : Finset (Fin n) → ℝ := fun A =>
      OMA.S_wpc_entropy_influence_conjecture.fourier f A ^ 2 / V
    have hpf1 : ∑ A : Finset (Fin n), (if A ≠ ∅ then pf A else 0) = 1 := by
      have : ∑ A : Finset (Fin n), (if A ≠ ∅ then pf A else 0) =
          (∑ A : Finset (Fin n),
            if A ≠ ∅ then OMA.S_wpc_entropy_influence_conjecture.fourier f A ^ 2 else 0) / V := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun A _ => by split_ifs <;> simp [pf]
      rw [this, sum_nonempty_fourier_sq, ← hVeq, div_self hV.ne']
    have hsq : ∀ S : Fin m → Finset (Fin n),
        let T := Finset.univ.filter fun i => S i ≠ ∅
        OMA.S_wpc_entropy_influence_conjecture.fourier F (blockEquiv m n S) ^ 2 =
          w T * ∏ i ∈ T, pf (S i) := fun S => by
      intro T
      rw [fourier_blockCompose, mul_pow, ← Finset.prod_pow]
      dsimp [w, pf]
      rw [h2q, Finset.prod_div_distrib, Finset.prod_const]
      field_simp [hV.ne']
      rfl
    -- 1) Total influence identity
    have hIF : totalInfluence F = Istd * (totalInfluence f / V) := by
      unfold totalInfluence
      rw [← Fintype.sum_equiv (blockEquiv m n) _ _ (fun _ => rfl)]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun S : Fin m → Finset (Fin n) => Finset.univ.filter fun i => S i ≠ ∅)
        (fun _ _ => Finset.mem_univ _)]
      dsimp [Istd]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun T _ => ?_
      have hfib : ∑ S ∈ Finset.univ.filter (fun S : Fin m → Finset (Fin n) =>
            (Finset.univ.filter fun i => S i ≠ ∅) = T),
          ((blockEquiv m n S).card : ℝ) *
            OMA.S_wpc_entropy_influence_conjecture.fourier F (blockEquiv m n S) ^ 2 =
          w T * ∑ S ∈ Finset.univ.filter (fun S : Fin m → Finset (Fin n) =>
            (Finset.univ.filter fun i => S i ≠ ∅) = T),
            ∑ i ∈ T, (∏ j ∈ T.erase i, pf (S j)) * ((S i).card * pf (S i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hST : (Finset.univ.filter fun i => S i ≠ ∅) = T := (Finset.mem_filter.mp hS).2
        have hsqS := hsq S
        dsimp only at hsqS
        rw [hST] at hsqS
        rw [hsqS, blockEquiv_card, Nat.cast_sum]
        have hcardT : ∑ i : Fin m, ((S i).card : ℝ) = ∑ i ∈ T, ((S i).card : ℝ) := by
          rw [← Finset.sum_subset (Finset.subset_univ T)]
          intro i _ hiT
          have hSi : S i = ∅ := by
            by_contra hne
            exact hiT (hST ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          simp [hSi]
        rw [hcardT, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Finset.mul_prod_erase T (fun j => pf (S j)) hi]
        ring
      rw [hfib, sum_fiber_single_sum T pf (fun A => (A.card : ℝ) * pf A) hpf1]
      have hqsum : ∑ A : Finset (Fin n), (if A ≠ ∅ then (A.card : ℝ) * pf A else 0) =
          (∑ A : Finset (Fin n),
            (A.card : ℝ) * OMA.S_wpc_entropy_influence_conjecture.fourier f A ^ 2) / V := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun A _ => ?_
        by_cases hA : A = ∅
        · simp [hA]
        · simp [hA, pf, mul_div_assoc]
      rw [hqsum]
      ring
    -- 2) Nonempty spectral entropy identity
    have hHF : HF = Hq + Istd * (Hf / V + log V) := by
      dsimp [HF]
      rw [← Fintype.sum_equiv (blockEquiv m n) _ _ (fun _ => rfl)]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun S : Fin m → Finset (Fin n) => Finset.univ.filter fun i => S i ≠ ∅)
        (fun _ _ => Finset.mem_univ _)]
      dsimp [Hq, Istd]
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun T _ => ?_
      by_cases hT : T = ∅
      · subst hT
        simp only [not_true_eq_false, ↓reduceIte, Finset.card_empty, Nat.cast_zero,
          zero_mul, add_zero]
        refine Finset.sum_eq_zero fun S hS => ?_
        have hST : (Finset.univ.filter fun i => S i ≠ ∅) = ∅ := (Finset.mem_filter.mp hS).2
        have hall : ∀ i, S i = ∅ := fun i => by
          by_contra hne
          have : i ∈ (∅ : Finset (Fin m)) := hST ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
          simp at this
        have hb : blockEquiv m n S = ∅ := (blockEquiv_eq_empty_iff S).mpr hall
        simp [hb]
      · rw [if_pos hT]
        have hfib : ∑ S ∈ Finset.univ.filter (fun S : Fin m → Finset (Fin n) =>
              (Finset.univ.filter fun i => S i ≠ ∅) = T),
            (if blockEquiv m n S ≠ ∅ then
              negMulLog (OMA.S_wpc_entropy_influence_conjecture.fourier F (blockEquiv m n S) ^ 2)
             else 0) =
            (∑ S ∈ Finset.univ.filter (fun S : Fin m → Finset (Fin n) =>
              (Finset.univ.filter fun i => S i ≠ ∅) = T),
              (∏ i ∈ T, pf (S i))) * negMulLog (w T) +
            w T * ∑ S ∈ Finset.univ.filter (fun S : Fin m → Finset (Fin n) =>
              (Finset.univ.filter fun i => S i ≠ ∅) = T),
              ∑ i ∈ T, (∏ j ∈ T.erase i, pf (S j)) * negMulLog (pf (S i)) := by
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun S hS => ?_
          have hST : (Finset.univ.filter fun i => S i ≠ ∅) = T := (Finset.mem_filter.mp hS).2
          have hbne : blockEquiv m n S ≠ ∅ := by
            intro h0
            have hall := (blockEquiv_eq_empty_iff S).mp h0
            have : T = ∅ := by
              rw [← hST]
              ext i
              simp [hall i]
            exact hT this
          rw [if_pos hbne]
          have hsqS := hsq S
          dsimp only at hsqS
          rw [hST] at hsqS
          rw [hsqS, negMulLog_mul_prod]
        rw [hfib, sum_fiber_prod T pf, hpf1, one_pow, one_mul,
          sum_fiber_single_sum T pf (fun A => negMulLog (pf A)) hpf1]
        have hnpf : ∑ A : Finset (Fin n), (if A ≠ ∅ then negMulLog (pf A) else 0) =
            Hf / V + log V := by
          have h1 : ∑ A : Finset (Fin n), (if A ≠ ∅ then negMulLog (pf A) else 0) =
              (∑ A : Finset (Fin n),
                if A ≠ ∅ then
                  negMulLog (OMA.S_wpc_entropy_influence_conjecture.fourier f A ^ 2) +
                  OMA.S_wpc_entropy_influence_conjecture.fourier f A ^ 2 * log V
                else 0) / V := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun A _ => ?_
            split_ifs
            · exact negMulLog_div hV
            · simp
          rw [h1]
          have h2 : ∑ A : Finset (Fin n),
              (if A ≠ ∅ then
                negMulLog (OMA.S_wpc_entropy_influence_conjecture.fourier f A ^ 2) +
                OMA.S_wpc_entropy_influence_conjecture.fourier f A ^ 2 * log V
              else 0) =
              Hf + (∑ A : Finset (Fin n),
                if A ≠ ∅ then OMA.S_wpc_entropy_influence_conjecture.fourier f A ^ 2 else 0) *
                log V := by
            dsimp [Hf]
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun A _ => by split_ifs <;> simp
          rw [h2, sum_nonempty_fourier_sq, ← hVeq, add_div, mul_div_cancel_left₀ _ hV.ne']
        rw [hnpf]
        ring
    refine ⟨hIF, hHF, fun hIf hIstd => ?_⟩
    rw [hIF, hHF]
    field_simp [hV.ne', hIf.ne', hIstd.ne']
    ring

/-! ## Section 3: Exact `Q_G` Polynomial Identity, `OR_2`, and `B3x3` 26-Orbit Compression -/

private noncomputable def qPolyEval {m : ℕ} (G : (Fin m → Bool) → Bool) (T : Finset (Fin m)) (q : ℝ) : ℝ :=
  (2 : ℝ) ^ T.card * ∑ U : Finset (Fin m),
    if T ⊆ U then
      OMA.S_wpc_entropy_influence_conjecture.fourier G U * (2 * q - 1) ^ (U.card - T.card)
    else 0

private lemma w_eq_pq_mul_qPolyEval_sq {m : ℕ} (G : (Fin m → Bool) → Bool)
    (T : Finset (Fin m)) (q : ℝ) :
    (4 * q * (1 - q)) ^ T.card * (∑ U : Finset (Fin m),
      if T ⊆ U then
        OMA.S_wpc_entropy_influence_conjecture.fourier G U * (2 * q - 1) ^ (U.card - T.card)
      else 0) ^ 2 =
    (q * (1 - q)) ^ T.card * qPolyEval G T q ^ 2 := by
  dsimp [qPolyEval]
  have h4 : (4 * q * (1 - q)) ^ T.card = ((2 : ℝ) ^ T.card) ^ 2 * (q * (1 - q)) ^ T.card := by
    rw [← pow_mul, mul_comm T.card 2, pow_mul, ← mul_pow]
    congr 1; ring
  rw [h4]
  ring

private lemma qPolyEval_eq_bernoulli_sum {m : ℕ} (G : (Fin m → Bool) → Bool)
    (T : Finset (Fin m)) (q : ℝ) :
    qPolyEval G T q =
      ∑ x : Fin m → Bool,
        sgn (G x) * chi T x * ∏ i ∈ Tᶜ, (if x i then 1 - q else q) := by
  dsimp [qPolyEval]
  simp_rw [fourier_eq_chi]
  have hswap : ∑ U : Finset (Fin m),
      (if T ⊆ U then
        ((1 / (2 : ℝ) ^ m) * ∑ x : Fin m → Bool, sgn (G x) * chi U x) *
          (2 * q - 1) ^ (U.card - T.card)
      else 0) =
      (1 / (2 : ℝ) ^ m) * ∑ x : Fin m → Bool,
        sgn (G x) * ∑ U ∈ Finset.univ.filter (T ⊆ ·),
          chi U x * (2 * q - 1) ^ (U.card - T.card) := by
    rw [← Finset.sum_filter, Finset.mul_sum]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Finset.sum_congr rfl fun U _ => by ring
  rw [hswap, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hbij : ∑ U ∈ Finset.univ.filter (T ⊆ ·),
        chi U x * (2 * q - 1) ^ (U.card - T.card) =
      chi T x * ∑ V ∈ Tᶜ.powerset, ∏ i ∈ V, ((2 * q - 1) * sgn (x i)) := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun V _ => T ∪ V) ?_ ?_ ?_ ?_
    · intro V _
      simp [Finset.subset_union_left]
    · intro V₁ hV₁ V₂ hV₂ heq
      have hd1 : Disjoint T V₁ := Finset.disjoint_left.mpr fun i hiT hiV =>
        (Finset.mem_compl.mp (Finset.mem_powerset.mp hV₁ hiV)) hiT
      have hd2 : Disjoint T V₂ := Finset.disjoint_left.mpr fun i hiT hiV =>
        (Finset.mem_compl.mp (Finset.mem_powerset.mp hV₂ hiV)) hiT
      have h1 : (T ∪ V₁) \ T = V₁ := Finset.union_sdiff_cancel_left hd1
      have h2 : (T ∪ V₂) \ T = V₂ := Finset.union_sdiff_cancel_left hd2
      rw [← h1, ← h2, heq]
    · intro U hU
      have hTU : T ⊆ U := (Finset.mem_filter.mp hU).2
      refine ⟨U \ T, Finset.mem_powerset.mpr ?_, Finset.union_sdiff_of_subset hTU⟩
      intro i hi
      exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
    · intro V hV
      have hd : Disjoint T V := Finset.disjoint_left.mpr fun i hiT hiV =>
        (Finset.mem_compl.mp (Finset.mem_powerset.mp hV hiV)) hiT
      have hcard : (T ∪ V).card - T.card = V.card := by
        rw [Finset.card_union_of_disjoint hd, Nat.add_sub_cancel_left]
      dsimp only [chi]
      rw [hcard, Finset.prod_union hd, Finset.prod_mul_distrib, Finset.prod_const]
      ring
  rw [hbij]
  have hprod : ∑ V ∈ Tᶜ.powerset, ∏ i ∈ V, ((2 * q - 1) * sgn (x i)) =
      (2 : ℝ) ^ Tᶜ.card * ∏ i ∈ Tᶜ, (if x i then 1 - q else q) := by
    rw [← Finset.prod_one_add]
    have hfac : ∀ i ∈ Tᶜ, 1 + (2 * q - 1) * sgn (x i) = 2 * (if x i then 1 - q else q) :=
      fun i _ => by cases x i <;> (simp [sgn]; try ring)
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const]
  rw [hprod]
  have hpow : (2 : ℝ) ^ T.card * (1 / (2 : ℝ) ^ m) * (2 : ℝ) ^ Tᶜ.card = 1 := by
    have hadd : T.card + Tᶜ.card = m := by
      simp [Finset.card_add_card_compl]
    rw [mul_comm ((2 : ℝ) ^ T.card), mul_assoc, ← pow_add, hadd]
    field_simp [(pow_pos (by norm_num : (0 : ℝ) < 2) m).ne']
  calc
    (2 : ℝ) ^ T.card * (1 / (2 : ℝ) ^ m) *
        (sgn (G x) * (chi T x * ((2 : ℝ) ^ Tᶜ.card * ∏ i ∈ Tᶜ, if x i then 1 - q else q)))
      = ((2 : ℝ) ^ T.card * (1 / (2 : ℝ) ^ m) * (2 : ℝ) ^ Tᶜ.card) *
          (sgn (G x) * chi T x * ∏ i ∈ Tᶜ, if x i then 1 - q else q) := by ring
    _ = sgn (G x) * chi T x * ∏ i ∈ Tᶜ, if x i then 1 - q else q := by rw [hpow, one_mul]

private lemma qPolyEval_symm {m : ℕ} (G : (Fin m → Bool) → Bool)
    (σ : Equiv.Perm (Fin m)) (hG : ∀ x, G (x ∘ σ) = G x)
    (T : Finset (Fin m)) (q : ℝ) :
    qPolyEval G (T.map σ.toEmbedding) q = qPolyEval G T q := by
  rw [qPolyEval_eq_bernoulli_sum, qPolyEval_eq_bernoulli_sum]
  let equivX : (Fin m → Bool) ≃ (Fin m → Bool) := Equiv.piCongrLeft' (fun _ => Bool) σ.symm
  refine Fintype.sum_equiv equivX _ _ fun x => ?_
  have hx : equivX x = x ∘ σ := by
    ext i; simp [equivX, Equiv.piCongrLeft']
  rw [hx, hG x]
  congr 1
  · congr 1
    simp [chi]
  · refine Finset.prod_bij (fun i _ => σ.symm i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_compl, Finset.mem_map, Equiv.toEmbedding_apply] at hi ⊢
      intro hmem
      exact hi ⟨σ.symm i, hmem, σ.apply_symm_apply i⟩
    · intro i₁ _ i₂ _ h
      exact σ.symm.injective h
    · intro j hj
      refine ⟨σ j, ?_, σ.symm_apply_apply j⟩
      simp only [Finset.mem_compl, Finset.mem_map, Equiv.toEmbedding_apply] at hj ⊢
      rintro ⟨k, hk, hkj⟩
      exact hj (σ.injective hkj ▸ hk)
    · intro i _
      simp

private lemma qPolyEval_parseval {m : ℕ} (G : (Fin m → Bool) → Bool) (q : ℝ) :
    ∑ T : Finset (Fin m), (q * (1 - q)) ^ T.card * qPolyEval G T q ^ 2 = 1 := by
  have hterm : ∀ T : Finset (Fin m),
      (q * (1 - q)) ^ T.card * qPolyEval G T q ^ 2 =
        ∑ x : Fin m → Bool, ∑ y : Fin m → Bool,
          sgn (G x) * sgn (G y) *
            ∏ i : Fin m,
              if i ∈ T then q * (1 - q) * sgn (x i) * sgn (y i)
              else (if x i then 1 - q else q) * (if y i then 1 - q else q) := fun T => by
    rw [qPolyEval_eq_bernoulli_sum, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hprod : ∏ i : Fin m,
        (if i ∈ T then q * (1 - q) * sgn (x i) * sgn (y i)
         else (if x i then 1 - q else q) * (if y i then 1 - q else q)) =
        (q * (1 - q)) ^ T.card * chi T x * chi T y *
          (∏ i ∈ Tᶜ, if x i then 1 - q else q) * (∏ i ∈ Tᶜ, if y i then 1 - q else q) := by
      rw [← Finset.prod_mul_prod_compl T]
      have hT : ∏ i ∈ T,
          (if i ∈ T then q * (1 - q) * sgn (x i) * sgn (y i)
           else (if x i then 1 - q else q) * (if y i then 1 - q else q)) =
          (q * (1 - q)) ^ T.card * chi T x * chi T y := by
        have h1 : ∀ i ∈ T,
            (if i ∈ T then q * (1 - q) * sgn (x i) * sgn (y i)
             else (if x i then 1 - q else q) * (if y i then 1 - q else q)) =
            (q * (1 - q)) * sgn (x i) * sgn (y i) := fun i hi => by simp [hi]
        rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
          Finset.prod_const]
        rfl
      have hTc : ∏ i ∈ Tᶜ,
          (if i ∈ T then q * (1 - q) * sgn (x i) * sgn (y i)
           else (if x i then 1 - q else q) * (if y i then 1 - q else q)) =
          (∏ i ∈ Tᶜ, if x i then 1 - q else q) * (∏ i ∈ Tᶜ, if y i then 1 - q else q) := by
        have h1 : ∀ i ∈ Tᶜ,
            (if i ∈ T then q * (1 - q) * sgn (x i) * sgn (y i)
             else (if x i then 1 - q else q) * (if y i then 1 - q else q)) =
            (if x i then 1 - q else q) * (if y i then 1 - q else q) := fun i hi => by
          simp [Finset.mem_compl.mp hi]
        rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib]
      rw [hT, hTc]
      ring
    rw [hprod]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hinner : ∀ x : Fin m → Bool,
      ∑ T : Finset (Fin m), ∑ y : Fin m → Bool,
        sgn (G x) * sgn (G y) *
          ∏ i : Fin m,
            (if i ∈ T then q * (1 - q) * sgn (x i) * sgn (y i)
             else (if x i then 1 - q else q) * (if y i then 1 - q else q)) =
      ∏ i : Fin m, if x i then 1 - q else q := fun x => by
    rw [Finset.sum_comm]
    have hsumT : ∀ y : Fin m → Bool,
        ∑ T : Finset (Fin m),
          sgn (G x) * sgn (G y) *
            ∏ i : Fin m,
              (if i ∈ T then q * (1 - q) * sgn (x i) * sgn (y i)
               else (if x i then 1 - q else q) * (if y i then 1 - q else q)) =
        if y = x then ∏ i : Fin m, if x i then 1 - q else q else 0 := fun y => by
      rw [← Finset.mul_sum]
      have hpow : ∑ T : Finset (Fin m),
          ∏ i : Fin m,
            (if i ∈ T then q * (1 - q) * sgn (x i) * sgn (y i)
             else (if x i then 1 - q else q) * (if y i then 1 - q else q)) =
          ∏ i : Fin m,
            (q * (1 - q) * sgn (x i) * sgn (y i) +
              (if x i then 1 - q else q) * (if y i then 1 - q else q)) := by
        rw [Finset.prod_add]
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [← Finset.prod_mul_prod_compl T]
        congr 1
        · refine Finset.prod_congr rfl fun i hi => by simp [hi]
        · refine Finset.prod_congr rfl fun i hi => by simp [Finset.mem_compl.mp hi]
      rw [hpow]
      have hfac : ∀ i : Fin m,
          q * (1 - q) * sgn (x i) * sgn (y i) +
            (if x i then 1 - q else q) * (if y i then 1 - q else q) =
          if y i = x i then (if x i then 1 - q else q) else 0 := fun i => by
        cases hx : x i <;> cases hy : y i <;> simp [sgn] <;> ring
      simp_rw [hfac]
      by_cases hyx : y = x
      · subst hyx
        simp [sgn_sq]
      · rw [if_neg hyx]
        have hex : ∃ i, y i ≠ x i := by
          by_contra hall
          push Not at hall
          exact hyx (funext hall)
        obtain ⟨i, hi⟩ := hex
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
    simp_rw [hsumT]
    simp
  simp_rw [hinner]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => if b then 1 - q else q)]
  simp

private lemma w_le_one {m : ℕ} (G : (Fin m → Bool) → Bool) (T : Finset (Fin m))
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (q * (1 - q)) ^ T.card * qPolyEval G T q ^ 2 ≤ 1 := by
  have h1 := qPolyEval_parseval G q
  have hnn : ∀ S : Finset (Fin m), 0 ≤ (q * (1 - q)) ^ S.card * qPolyEval G S q ^ 2 := fun S =>
    mul_nonneg (pow_nonneg (mul_nonneg hq0 (sub_nonneg.mpr hq1)) _) (sq_nonneg _)
  have hle : (q * (1 - q)) ^ T.card * qPolyEval G T q ^ 2 ≤
      ∑ S : Finset (Fin m), (q * (1 - q)) ^ S.card * qPolyEval G S q ^ 2 :=
    Finset.single_le_sum (fun S _ => hnn S) (Finset.mem_univ T)
  linarith

/-! ### `OR_2` Gate -/

private def or2Gate (x : Fin 2 → Bool) : Bool := x 0 || x 1

private lemma monotone_or2Gate : Monotone or2Gate := by
  intro x y hxy
  have h0 := hxy 0
  have h1 := hxy 1
  dsimp [or2Gate]
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hy0 : y 0 <;> cases hy1 : y 1 <;> simp_all

private def fin2PairEquiv : (Fin 2 → Bool) ≃ Bool × Bool where
  toFun x := (x 0, x 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv p := by cases p; rfl

private lemma or2_qPolyEval_empty (q : ℝ) : qPolyEval or2Gate ∅ q = 2 * q ^ 2 - 1 := by
  rw [qPolyEval_eq_bernoulli_sum, ← Fintype.sum_equiv fin2PairEquiv.symm _ _ (fun _ => rfl)]
  simp [Fintype.sum_prod_type, fin2PairEquiv, or2Gate, chi, sgn, Fin.prod_univ_two]
  ring

private lemma or2_qPolyEval_0 (q : ℝ) : qPolyEval or2Gate ({0} : Finset (Fin 2)) q = 2 * q := by
  rw [qPolyEval_eq_bernoulli_sum, ← Fintype.sum_equiv fin2PairEquiv.symm _ _ (fun _ => rfl)]
  have hc : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  rw [hc]
  simp [Fintype.sum_prod_type, fin2PairEquiv, or2Gate, chi, sgn]
  ring

private lemma or2_qPolyEval_1 (q : ℝ) : qPolyEval or2Gate ({1} : Finset (Fin 2)) q = 2 * q := by
  rw [qPolyEval_eq_bernoulli_sum, ← Fintype.sum_equiv fin2PairEquiv.symm _ _ (fun _ => rfl)]
  have hc : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
  rw [hc]
  simp [Fintype.sum_prod_type, fin2PairEquiv, or2Gate, chi, sgn]
  ring

private lemma or2_qPolyEval_01 (q : ℝ) : qPolyEval or2Gate ({0, 1} : Finset (Fin 2)) q = 2 := by
  rw [qPolyEval_eq_bernoulli_sum, ← Fintype.sum_equiv fin2PairEquiv.symm _ _ (fun _ => rfl)]
  have hc : ({0, 1} : Finset (Fin 2))ᶜ = ∅ := by decide
  rw [hc]
  simp [Fintype.sum_prod_type, fin2PairEquiv, or2Gate, chi, sgn]
  ring

private lemma finset_fin2_univ :
    (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide

private lemma or2_Istd (q : ℝ) :
    (∑ T : Finset (Fin 2), (T.card : ℝ) *
      ((q * (1 - q)) ^ T.card * qPolyEval or2Gate T q ^ 2)) =
    2 * (4 * q ^ 3 * (1 - q)) + 2 * (4 * q ^ 2 * (1 - q) ^ 2) := by
  rw [finset_fin2_univ]
  have hd : (∅ : Finset (Fin 2)) ∉ ({({0} : Finset (Fin 2)), {1}, {0, 1}} : Finset _) ∧
      ({0} : Finset (Fin 2)) ∉ ({({1} : Finset (Fin 2)), {0, 1}} : Finset _) ∧
      ({1} : Finset (Fin 2)) ∉ ({({0, 1} : Finset (Fin 2))} : Finset _) := by decide
  rw [Finset.sum_insert hd.1, Finset.sum_insert hd.2.1, Finset.sum_insert hd.2.2,
    Finset.sum_singleton]
  rw [or2_qPolyEval_0, or2_qPolyEval_1, or2_qPolyEval_01]
  have hc01 : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
  simp only [Finset.card_empty, Nat.cast_zero, zero_mul, zero_add, Finset.card_singleton,
    Nat.cast_one, one_mul, pow_one, hc01, Nat.cast_ofNat]
  ring

private lemma or2_Hq (q : ℝ) :
    (∑ T : Finset (Fin 2), if T ≠ ∅ then
      negMulLog ((q * (1 - q)) ^ T.card * qPolyEval or2Gate T q ^ 2) else 0) =
    2 * negMulLog (4 * q ^ 3 * (1 - q)) + negMulLog (4 * q ^ 2 * (1 - q) ^ 2) := by
  rw [finset_fin2_univ]
  have hd : (∅ : Finset (Fin 2)) ∉ ({({0} : Finset (Fin 2)), {1}, {0, 1}} : Finset _) ∧
      ({0} : Finset (Fin 2)) ∉ ({({1} : Finset (Fin 2)), {0, 1}} : Finset _) ∧
      ({1} : Finset (Fin 2)) ∉ ({({0, 1} : Finset (Fin 2))} : Finset _) := by decide
  rw [Finset.sum_insert hd.1, Finset.sum_insert hd.2.1, Finset.sum_insert hd.2.2,
    Finset.sum_singleton]
  have hne0 : ({0} : Finset (Fin 2)) ≠ ∅ := by decide
  have hne1 : ({1} : Finset (Fin 2)) ≠ ∅ := by decide
  have hne01 : ({0, 1} : Finset (Fin 2)) ≠ ∅ := by decide
  have hc01 : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, hne0, hne1, hne01, not_false_eq_true,
    zero_add, Finset.card_singleton, pow_one, hc01]
  rw [or2_qPolyEval_0, or2_qPolyEval_1, or2_qPolyEval_01]
  have e1 : q * (1 - q) * (2 * q) ^ 2 = 4 * q ^ 3 * (1 - q) := by ring
  have e2 : (q * (1 - q)) ^ 2 * 2 ^ 2 = 4 * q ^ 2 * (1 - q) ^ 2 := by ring
  rw [e1, e2]
  ring

/-! ### `B3x3` Gate, Symmetries, and 26-Orbit Exact Polynomials -/

private def b3x3Gate (x : Fin 9 → Bool) : Bool :=
  (x 0 && x 1 && x 2) || (x 3 && x 4 && x 5) || (x 6 && x 7 && x 8) ||
  (x 0 && x 3 && x 6) || (x 1 && x 4 && x 7) || (x 2 && x 5 && x 8)

private lemma bool_and_mono {a b c d : Bool} (h1 : a ≤ c) (h2 : b ≤ d) :
    (a && b) ≤ (c && d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private lemma bool_or_mono {a b c d : Bool} (h1 : a ≤ c) (h2 : b ≤ d) :
    (a || b) ≤ (c || d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private lemma monotone_b3x3Gate : Monotone b3x3Gate := by
  intro x y hxy
  dsimp [b3x3Gate]
  exact bool_or_mono (bool_or_mono (bool_or_mono (bool_or_mono (bool_or_mono
    (bool_and_mono (bool_and_mono (hxy 0) (hxy 1)) (hxy 2))
    (bool_and_mono (bool_and_mono (hxy 3) (hxy 4)) (hxy 5)))
    (bool_and_mono (bool_and_mono (hxy 6) (hxy 7)) (hxy 8)))
    (bool_and_mono (bool_and_mono (hxy 0) (hxy 3)) (hxy 6)))
    (bool_and_mono (bool_and_mono (hxy 1) (hxy 4)) (hxy 7)))
    (bool_and_mono (bool_and_mono (hxy 2) (hxy 5)) (hxy 8))

private lemma exists_fin3 (P : Fin 3 → Prop) : (∃ i : Fin 3, P i) ↔ P 0 ∨ P 1 ∨ P 2 := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  · rintro (h | h | h); exact ⟨0, h⟩; exact ⟨1, h⟩; exact ⟨2, h⟩

private lemma forall_fin3 (P : Fin 3 → Prop) : (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ i; fin_cases i <;> assumption

private lemma b3x3Gate_eq_grid (x : Fin 9 → Bool) :
    b3x3Gate x = decide (
      (∃ r : Fin 3, ∀ c : Fin 3, x ⟨3 * r.1 + c.1, by omega⟩ = true) ∨
      (∃ c : Fin 3, ∀ r : Fin 3, x ⟨3 * r.1 + c.1, by omega⟩ = true)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, exists_fin3, forall_fin3]
  dsimp [b3x3Gate]
  simp only [Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro (((((⟨⟨h0, h1⟩, h2⟩ | ⟨⟨h3, h4⟩, h5⟩) | ⟨⟨h6, h7⟩, h8⟩) |
        ⟨⟨h0, h3⟩, h6⟩) | ⟨⟨h1, h4⟩, h7⟩) | ⟨⟨h2, h5⟩, h8⟩)
    · exact Or.inl (Or.inl ⟨h0, h1, h2⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨h3, h4, h5⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨h6, h7, h8⟩))
    · exact Or.inr (Or.inl ⟨h0, h3, h6⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h4, h7⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h2, h5, h8⟩))
  · rintro ((⟨h0, h1, h2⟩ | ⟨h3, h4, h5⟩ | ⟨h6, h7, h8⟩) |
        (⟨h0, h3, h6⟩ | ⟨h1, h4, h7⟩ | ⟨h2, h5, h8⟩))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨h0, h1⟩, h2⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨h3, h4⟩, h5⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨h6, h7⟩, h8⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨⟨h0, h3⟩, h6⟩))
    · exact Or.inl (Or.inr ⟨⟨h1, h4⟩, h7⟩)
    · exact Or.inr ⟨⟨h2, h5⟩, h8⟩

private def s3Fun (p i : ℕ) : ℕ :=
  match p, i with
  | 0, 0 => 0 | 0, 1 => 1 | 0, _ => 2
  | 1, 0 => 0 | 1, 1 => 2 | 1, _ => 1
  | 2, 0 => 1 | 2, 1 => 0 | 2, _ => 2
  | 3, 0 => 1 | 3, 1 => 2 | 3, _ => 0
  | 4, 0 => 2 | 4, 1 => 0 | 4, _ => 1
  | _, 0 => 2 | _, 1 => 1 | _, _ => 0

private def s3InvFun (p i : ℕ) : ℕ :=
  match p with
  | 3 => s3Fun 4 i
  | 4 => s3Fun 3 i
  | _ => s3Fun p i

private def s3Perm (p : Fin 6) : Equiv.Perm (Fin 3) where
  toFun i := ⟨s3Fun p.1 i.1, by fin_cases p <;> fin_cases i <;> decide⟩
  invFun i := ⟨s3InvFun p.1 i.1, by fin_cases p <;> fin_cases i <;> decide⟩
  left_inv i := by fin_cases p <;> fin_cases i <;> decide
  right_inv i := by fin_cases p <;> fin_cases i <;> decide

private def gridPermNat (si i : ℕ) : ℕ :=
  let rp := si / 12
  let cp := (si % 12) / 2
  let tr := si % 2 == 1
  let r := i / 3
  let c := i % 3
  let nr := s3Fun rp r
  let nc := s3Fun cp c
  if tr then 3 * nc + nr else 3 * nr + nc

private def gridPermInvNat (si j : ℕ) : ℕ :=
  let rp := si / 12
  let cp := (si % 12) / 2
  let tr := si % 2 == 1
  let r' := j / 3
  let c' := j % 3
  let r := if tr then s3InvFun rp c' else s3InvFun rp r'
  let c := if tr then s3InvFun cp r' else s3InvFun cp c'
  3 * r + c

private lemma gridPerm_lt (si : Fin 72) (i : Fin 9) : gridPermNat si.1 i.1 < 9 := by
  have h1 : ∀ a : Fin 6, ∀ b : Fin 3, s3Fun a.1 b.1 < 3 := by decide
  have hnr : s3Fun (si.1 / 12) (i.1 / 3) < 3 := h1 ⟨si.1 / 12, by omega⟩ ⟨i.1 / 3, by omega⟩
  have hnc : s3Fun ((si.1 % 12) / 2) (i.1 % 3) < 3 :=
    h1 ⟨(si.1 % 12) / 2, by omega⟩ ⟨i.1 % 3, by omega⟩
  dsimp [gridPermNat]
  split_ifs <;> omega

private lemma gridPermInv_lt (si : Fin 72) (j : Fin 9) : gridPermInvNat si.1 j.1 < 9 := by
  have h1 : ∀ a : Fin 6, ∀ b : Fin 3, s3InvFun a.1 b.1 < 3 := by decide
  have hnr1 : s3InvFun (si.1 / 12) (j.1 / 3) < 3 := h1 ⟨si.1 / 12, by omega⟩ ⟨j.1 / 3, by omega⟩
  have hnr2 : s3InvFun (si.1 / 12) (j.1 % 3) < 3 := h1 ⟨si.1 / 12, by omega⟩ ⟨j.1 % 3, by omega⟩
  have hnc1 : s3InvFun ((si.1 % 12) / 2) (j.1 % 3) < 3 :=
    h1 ⟨(si.1 % 12) / 2, by omega⟩ ⟨j.1 % 3, by omega⟩
  have hnc2 : s3InvFun ((si.1 % 12) / 2) (j.1 / 3) < 3 :=
    h1 ⟨(si.1 % 12) / 2, by omega⟩ ⟨j.1 / 3, by omega⟩
  dsimp [gridPermInvNat]
  split_ifs <;> omega

private lemma gridPerm_left_inv :
    ∀ si : Fin 72, ∀ i : Fin 9, gridPermInvNat si.1 (gridPermNat si.1 i.1) = i.1 := by decide

private lemma gridPerm_right_inv :
    ∀ si : Fin 72, ∀ j : Fin 9, gridPermNat si.1 (gridPermInvNat si.1 j.1) = j.1 := by decide

private def gridEquiv (si : Fin 72) : Equiv.Perm (Fin 9) where
  toFun i := ⟨gridPermNat si.1 i.1, gridPerm_lt si i⟩
  invFun j := ⟨gridPermInvNat si.1 j.1, gridPermInv_lt si j⟩
  left_inv i := Fin.ext (gridPerm_left_inv si i)
  right_inv j := Fin.ext (gridPerm_right_inv si j)

private lemma gridEquiv_apply_rc (si : Fin 72) (r c : Fin 3) :
    let rp := s3Perm ⟨si.1 / 12, by omega⟩
    let cp := s3Perm ⟨(si.1 % 12) / 2, by omega⟩
    (gridEquiv si ⟨3 * r.1 + c.1, by omega⟩).1 =
      if si.1 % 2 == 1 then 3 * (cp c).1 + (rp r).1 else 3 * (rp r).1 + (cp c).1 := by
  change gridPermNat si.1 (3 * r.1 + c.1) = _
  dsimp only [gridPermNat, s3Perm, Equiv.coe_fn_mk]
  have hdiv : (3 * r.1 + c.1) / 3 = r.1 := by omega
  have hmod : (3 * r.1 + c.1) % 3 = c.1 := by omega
  rw [hdiv, hmod]

private lemma b3x3Gate_symm (si : Fin 72) (x : Fin 9 → Bool) :
    b3x3Gate (x ∘ gridEquiv si) = b3x3Gate x := by
  rw [b3x3Gate_eq_grid, b3x3Gate_eq_grid]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Function.comp_apply]
  let rp := s3Perm ⟨si.1 / 12, by omega⟩
  let cp := s3Perm ⟨(si.1 % 12) / 2, by omega⟩
  by_cases htr : si.1 % 2 == 1
  · have hrc : ∀ r c : Fin 3,
        gridEquiv si ⟨3 * r.1 + c.1, by omega⟩ = ⟨3 * (cp c).1 + (rp r).1, by omega⟩ :=
      fun r c => Fin.ext (by simpa [htr] using gridEquiv_apply_rc si r c)
    simp_rw [hrc]
    constructor
    · rintro (⟨r, hr⟩ | ⟨c, hc⟩)
      · right; exact ⟨rp r, fun r' => by simpa using hr (cp.symm r')⟩
      · left; exact ⟨cp c, fun c' => by simpa using hc (rp.symm c')⟩
    · rintro (⟨r', hr'⟩ | ⟨c', hc'⟩)
      · right; exact ⟨cp.symm r', fun r => by simpa using hr' (rp r)⟩
      · left; exact ⟨rp.symm c', fun c => by simpa using hc' (cp c)⟩
  · have hrc : ∀ r c : Fin 3,
        gridEquiv si ⟨3 * r.1 + c.1, by omega⟩ = ⟨3 * (rp r).1 + (cp c).1, by omega⟩ :=
      fun r c => Fin.ext (by simpa [htr] using gridEquiv_apply_rc si r c)
    simp_rw [hrc]
    constructor
    · rintro (⟨r, hr⟩ | ⟨c, hc⟩)
      · left; exact ⟨rp r, fun c' => by simpa using hr (cp.symm c')⟩
      · right; exact ⟨cp c, fun r' => by simpa using hc (rp.symm r')⟩
    · rintro (⟨r', hr'⟩ | ⟨c', hc'⟩)
      · left; exact ⟨rp.symm r', fun c => by simpa using hr' (cp c)⟩
      · right; exact ⟨cp.symm c', fun r => by simpa using hc' (rp r)⟩

/-! ### Bit-Mask Equivalence `Fin 512 ≃ Finset (Fin 9)` and 26-Orbit Partition -/

private def finsetOfMask (m : Fin 512) : Finset (Fin 9) :=
  Finset.univ.filter fun i : Fin 9 => m.1.testBit i.1

private def maskOfFinset (T : Finset (Fin 9)) : Fin 512 :=
  ⟨∑ i ∈ T, 2 ^ i.1, by
    have hle : ∑ i ∈ T, 2 ^ i.1 ≤ ∑ i : Fin 9, 2 ^ i.1 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have htot : ∑ i : Fin 9, 2 ^ i.1 = 511 := by decide
    omega⟩

private lemma sum_range_two_pow (k : ℕ) : ∑ i ∈ Finset.range k, 2 ^ i + 1 = 2 ^ k := by
  induction k with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ]; omega

private lemma testBit_add_pow_two_of_lt_local {s k j : ℕ} (hj : j < k) :
    (s + 2 ^ k).testBit j = s.testBit j := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ k = (2 * 2 ^ (k - j - 1)) * 2 ^ j := by
    rw [mul_assoc, ← pow_add, ← pow_succ']
    congr 1; omega
  rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j)]
  have hmod : (s / 2 ^ j + 2 * 2 ^ (k - j - 1)) % 2 = (s / 2 ^ j) % 2 := by omega
  rw [hmod]

private lemma testBit_sum_pow_two (T : Finset (Fin 9)) (j : Fin 9) :
    (∑ i ∈ T, 2 ^ i.1).testBit j.1 = decide (j ∈ T) := by
  have hstep : ∀ k : ℕ, k ≤ 9 → ∀ S : Finset (Fin 9), (∀ i ∈ S, i.1 < k) →
      ∀ j : Fin 9, (∑ i ∈ S, 2 ^ i.1).testBit j.1 = decide (j ∈ S) := by
    intro k
    induction k with
    | zero =>
      intro _ S hS j
      have h0 : S = ∅ := by
        ext i; simp only [Finset.notMem_empty, iff_false]
        intro hi; have := hS i hi; omega
      simp [h0]
    | succ k ih =>
      intro hk S hS j
      let a : Fin 9 := ⟨k, by omega⟩
      by_cases ha : a ∈ S
      · have hS' : ∀ i ∈ S.erase a, i.1 < k := fun i hi => by
          have h1 := hS i (Finset.mem_erase.mp hi).2
          have h2 : i ≠ a := (Finset.mem_erase.mp hi).1
          have h3 : i.1 ≠ k := fun h => h2 (Fin.ext h)
          omega
        have hlt : ∑ i ∈ S.erase a, 2 ^ i.1 < 2 ^ k := by
          have hle : ∑ i ∈ S.erase a, 2 ^ i.1 ≤ ∑ i ∈ Finset.range k, 2 ^ i := by
            have hinj : ∑ i ∈ S.erase a, 2 ^ i.1 =
                ∑ i ∈ (S.erase a).image Fin.val, 2 ^ i := by
              rw [Finset.sum_image (fun x _ y _ h => Fin.ext h)]
            rw [hinj]
            exact Finset.sum_le_sum_of_subset fun x hx => by
              rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
              exact Finset.mem_range.mpr (hS' i hi)
          have hgeom := sum_range_two_pow k
          omega
        rw [← Finset.add_sum_erase _ _ ha, add_comm]
        by_cases hj : j.1 < k
        · have hne : j ≠ a := fun h => by
            have : j.1 = k := congrArg Fin.val h
            omega
          rw [testBit_add_pow_two_of_lt_local hj, ih (by omega) (S.erase a) hS' j]
          simp [Finset.mem_erase, hne]
        · by_cases hjk : j.1 = k
          · have hja : j = a := Fin.ext hjk
            subst hja
            simp only [ha, decide_true]
            rw [Nat.testBit_eq_decide_div_mod_eq]
            have : (∑ i ∈ S.erase a, 2 ^ i.1 + 2 ^ k) / 2 ^ k = 1 := by
              rw [Nat.add_div_right _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hlt]
            simp [a, this]
          · have hgt : k < j.1 := by omega
            have hnot : j ∉ S := fun hjS => by have := hS j hjS; omega
            simp only [hnot, decide_false]
            have htot : ∑ i ∈ S.erase a, 2 ^ i.1 + 2 ^ k < 2 ^ j.1 := by
              have h1 : 2 ^ (k + 1) ≤ 2 ^ j.1 := Nat.pow_le_pow_right (by omega) (by omega)
              have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
              omega
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt htot]
            simp
      · exact ih (by omega) S (fun i hi => by
          have h1 := hS i hi
          have h2 : i ≠ a := fun h => ha (h ▸ hi)
          have h3 : i.1 ≠ k := fun h => h2 (Fin.ext h)
          omega) j
  exact hstep 9 le_rfl T (fun i _ => i.2) j

private lemma finsetOfMask_maskOfFinset (T : Finset (Fin 9)) :
    finsetOfMask (maskOfFinset T) = T := by
  ext j
  simp [finsetOfMask, maskOfFinset, testBit_sum_pow_two]

private lemma maskOfFinset_finsetOfMask (m : Fin 512) :
    maskOfFinset (finsetOfMask m) = m := by
  apply Fin.ext
  have htb : ∀ j : ℕ, (maskOfFinset (finsetOfMask m)).1.testBit j = m.1.testBit j := fun j => by
    by_cases hj : j < 9
    · let jf : Fin 9 := ⟨j, hj⟩
      change (maskOfFinset (finsetOfMask m)).1.testBit jf.1 = m.1.testBit jf.1
      rw [maskOfFinset, testBit_sum_pow_two]
      simp [finsetOfMask]
    · have h1 : (maskOfFinset (finsetOfMask m)).1 < 2 ^ j :=
        lt_of_lt_of_le (maskOfFinset (finsetOfMask m)).2
          (by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 9 ≤ j); simpa using this)
      have h2 : m.1 < 2 ^ j :=
        lt_of_lt_of_le m.2
          (by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 9 ≤ j); simpa using this)
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
        Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2]
  exact Nat.eq_of_testBit_eq htb

private def maskEquiv : Fin 512 ≃ Finset (Fin 9) where
  toFun := finsetOfMask
  invFun := maskOfFinset
  left_inv := maskOfFinset_finsetOfMask
  right_inv := finsetOfMask_maskOfFinset

private def repMaskNat (o : ℕ) : ℕ :=
  match o with
  | 0 => 0x000 | 1 => 0x001 | 2 => 0x003 | 3 => 0x00a | 4 => 0x007
  | 5 => 0x00b | 6 => 0x00e | 7 => 0x054 | 8 => 0x00f | 9 => 0x01b
  | 10 => 0x01d | 11 => 0x04e | 12 => 0x055 | 13 => 0x01f | 14 => 0x04f
  | 15 => 0x057 | 16 => 0x05e | 17 => 0x076 | 18 => 0x03f | 19 => 0x05f
  | 20 => 0x077 | 21 => 0x0ee | 22 => 0x07f | 23 => 0x0ef | 24 => 0x0ff
  | _ => 0x1ff

private def orbitDegNat (o : ℕ) : ℕ :=
  match o with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 3
  | 5 => 3 | 6 => 3 | 7 => 3 | 8 => 4 | 9 => 4
  | 10 => 4 | 11 => 4 | 12 => 4 | 13 => 5 | 14 => 5
  | 15 => 5 | 16 => 5 | 17 => 5 | 18 => 6 | 19 => 6
  | 20 => 6 | 21 => 6 | 22 => 7 | 23 => 7 | 24 => 8
  | _ => 9

private def orbitMultNat (o : ℕ) : ℕ :=
  match o with
  | 0 => 1 | 1 => 9 | 2 => 18 | 3 => 18 | 4 => 6
  | 5 => 36 | 6 => 36 | 7 => 6 | 8 => 36 | 9 => 9
  | 10 => 36 | 11 => 9 | 12 => 36 | 13 => 36 | 14 => 9
  | 15 => 36 | 16 => 36 | 17 => 9 | 18 => 6 | 19 => 36
  | 20 => 36 | 21 => 6 | 22 => 18 | 23 => 18 | 24 => 9
  | _ => 1

private def witChunk (c : ℕ) : ℕ :=
  match c with
  | 0 => 53278269019494803741804422638320894487876391923283399742500751869464234554371685663381600253729514820703300453698413014441821752907882840130114577685065248837193886077225374397490824409869755818812225317490540544
  | 1 => 65123571726185500342614169510961646860956513611374890211302612652878771836202677108447262835513304456576285326525916622243665339756919983625757831331018688012709897714484477687821347502087705582827695062586267729
  | 2 => 65286627441824036633233648348772970184168309420574515775768615387535954048445308332100480796770493129786386976132725037664824220897012138821320794805613760301098477203862004361880144961061289738694545762882619497
  | 3 => 71045641803148789318742700627225765027172893884674977185545768262513458638609166641555783584575834996353218556359617412814513691793100759592809152900859868370392498682905660147357763998081801632757821366069856448
  | 4 => 65451086285468747887179511844139844640637459505210771549238602600734368873921863915676881935924375978594528935579468055721983657043515681329055100856285655150468372732194026609109785120032960929823609739721269376
  | 5 => 71127911101704367407176368007510164745250344555713312840826522361218435000240399387909531712514799691106733474468158725962300301986048036307889125442956132141237614835554464166257018603777304638817955778153670850
  | 6 => 71291027073598056649357131744870335696722946772659027893348748433733008347689732228058022542493021304395997680622893158127150240969805711739074999131633229111675589640151490754893732121174316236163233260868927686
  | _ => 74006194752106404536342195965161183890927323461127096862434193899481024267134958041739671733908175366078269960693330755394583281673701613262468010110300429295094676298519796521312057803027699663243174723007512912

private def witCode (m : ℕ) : ℕ :=
  (witChunk (m / 64) >>> (11 * (m % 64))) % 2048

private def orbitOfNat (m : ℕ) : ℕ := witCode m / 72
private def symOfNat (m : ℕ) : ℕ := witCode m % 72

private def checkMaskSym (m : ℕ) : Bool :=
  let o := orbitOfNat m
  let s := symOfNat m
  let r := repMaskNat o
  decide (o < 26) && decide (s < 72) &&
    (m.testBit 0 == r.testBit (gridPermInvNat s 0)) &&
    (m.testBit 1 == r.testBit (gridPermInvNat s 1)) &&
    (m.testBit 2 == r.testBit (gridPermInvNat s 2)) &&
    (m.testBit 3 == r.testBit (gridPermInvNat s 3)) &&
    (m.testBit 4 == r.testBit (gridPermInvNat s 4)) &&
    (m.testBit 5 == r.testBit (gridPermInvNat s 5)) &&
    (m.testBit 6 == r.testBit (gridPermInvNat s 6)) &&
    (m.testBit 7 == r.testBit (gridPermInvNat s 7)) &&
    (m.testBit 8 == r.testBit (gridPermInvNat s 8))

private def checkRangeSymBin (lo : ℕ) : ℕ → Bool
  | 0 => checkMaskSym lo
  | d + 1 => checkRangeSymBin lo d && checkRangeSymBin (lo + 2 ^ d) d

private lemma checkRangeSym_512 : checkRangeSymBin 0 9 = true := by decide

private lemma checkRangeSymBin_sound {lo d m : ℕ}
    (h : checkRangeSymBin lo d = true) (h1 : lo ≤ m) (h2 : m < lo + 2 ^ d) :
    checkMaskSym m = true := by
  induction d generalizing lo with
  | zero =>
    have hmeq : m = lo := by omega
    subst hmeq; exact h
  | succ d ih =>
    simp only [checkRangeSymBin, Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    by_cases hmid : m < lo + 2 ^ d
    · exact ih h.1 h1 hmid
    · exact ih h.2 (by omega) (by omega)

private lemma orbitOfNat_lt (m : Fin 512) : orbitOfNat m.1 < 26 := by
  have h := checkRangeSymBin_sound checkRangeSym_512 (Nat.zero_le m.1) (by simp [m.2])
  simp only [checkMaskSym, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1

private lemma symOfNat_lt (m : Fin 512) : symOfNat m.1 < 72 := by
  have h := checkRangeSymBin_sound checkRangeSym_512 (Nat.zero_le m.1) (by simp [m.2])
  simp only [checkMaskSym, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.2

private def repMaskFin (o : Fin 26) : Fin 512 :=
  ⟨repMaskNat o.1, by fin_cases o <;> decide⟩

private def repFinset (o : Fin 26) : Finset (Fin 9) :=
  finsetOfMask (repMaskFin o)

private def orbitOf (m : Fin 512) : Fin 26 := ⟨orbitOfNat m.1, orbitOfNat_lt m⟩
private def symOf (m : Fin 512) : Fin 72 := ⟨symOfNat m.1, symOfNat_lt m⟩

private lemma finsetOfMask_eq_map_rep (m : Fin 512) :
    finsetOfMask m = (repFinset (orbitOf m)).map (gridEquiv (symOf m)).toEmbedding := by
  have h := checkRangeSymBin_sound checkRangeSym_512 (Nat.zero_le m.1) (by simp [m.2])
  simp only [checkMaskSym, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  ext j
  have hmemL : j ∈ finsetOfMask m ↔ m.1.testBit j.1 = true := by simp [finsetOfMask]
  have hmemR : j ∈ (repFinset (orbitOf m)).map (gridEquiv (symOf m)).toEmbedding ↔
      (repMaskNat (orbitOfNat m.1)).testBit (gridPermInvNat (symOfNat m.1) j.1) = true := by
    simp only [Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have ha' : (repMaskNat (orbitOfNat m.1)).testBit a.1 = true := by
        simp only [repFinset, finsetOfMask, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact ha
      have hinv : gridPermInvNat (symOfNat m.1) (gridEquiv (symOf m) a).1 = a.1 :=
        gridPerm_left_inv (symOf m) a
      rw [hinv]
      exact ha'
    · intro hj
      refine ⟨(gridEquiv (symOf m)).symm j, ?_, (gridEquiv (symOf m)).apply_symm_apply j⟩
      simp only [repFinset, finsetOfMask, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hj
  rw [hmemL, hmemR]
  fin_cases j
  · exact iff_of_eq (congrArg (· = true) h.1.1.1.1.1.1.1.1.2)
  · exact iff_of_eq (congrArg (· = true) h.1.1.1.1.1.1.1.2)
  · exact iff_of_eq (congrArg (· = true) h.1.1.1.1.1.1.2)
  · exact iff_of_eq (congrArg (· = true) h.1.1.1.1.1.2)
  · exact iff_of_eq (congrArg (· = true) h.1.1.1.1.2)
  · exact iff_of_eq (congrArg (· = true) h.1.1.1.2)
  · exact iff_of_eq (congrArg (· = true) h.1.1.2)
  · exact iff_of_eq (congrArg (· = true) h.1.2)
  · exact iff_of_eq (congrArg (· = true) h.2)

private lemma repFinset_card (o : Fin 26) : (repFinset o).card = orbitDegNat o.1 := by
  fin_cases o <;> decide

private def countOrbitBin (o lo : ℕ) : ℕ → ℕ
  | 0 => if orbitOfNat lo == o then 1 else 0
  | d + 1 => countOrbitBin o lo d + countOrbitBin o (lo + 2 ^ d) d

private lemma countOrbitBin_512 :
    ∀ o : Fin 26, countOrbitBin o.1 0 9 = orbitMultNat o.1 := by decide

private lemma card_orbit_fiber (o : Fin 26) :
    (Finset.univ.filter fun m : Fin 512 => orbitOf m = o).card = orbitMultNat o.1 := by
  rw [← countOrbitBin_512 o]
  have haux : ∀ d lo : ℕ,
      ((Finset.Ico lo (lo + 2 ^ d)).filter fun m => orbitOfNat m == o.1).card =
        countOrbitBin o.1 lo d := by
    intro d
    induction d with
    | zero =>
      intro lo
      have hico : Finset.Ico lo (lo + 2 ^ 0) = {lo} := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_singleton, pow_zero]; omega
      rw [hico, countOrbitBin]
      by_cases h : orbitOfNat lo = o.1
      · have hb : (orbitOfNat lo == o.1) = true := beq_iff_eq.mpr h
        rw [if_pos hb]
        have hf : ({lo} : Finset ℕ).filter (fun m => (orbitOfNat m == o.1) = true) = {lo} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_singleton, beq_iff_eq]
          constructor
          · exact fun hx => hx.1
          · intro hx; exact ⟨hx, hx ▸ h⟩
        rw [hf, Finset.card_singleton]
      · have hb : (orbitOfNat lo == o.1) = false := beq_false_of_ne h
        rw [if_neg (by simp [hb])]
        have hf : ({lo} : Finset ℕ).filter (fun m => (orbitOfNat m == o.1) = true) = ∅ := by
          ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
            beq_iff_eq, iff_false, not_and]
          intro hx; exact hx ▸ h
        rw [hf, Finset.card_empty]
    | succ d ih =>
      intro lo
      have hpow : lo + 2 ^ (d + 1) = (lo + 2 ^ d) + 2 ^ d := by ring
      have hunion : Finset.Ico lo (lo + 2 ^ (d + 1)) =
          Finset.Ico lo (lo + 2 ^ d) ∪ Finset.Ico (lo + 2 ^ d) ((lo + 2 ^ d) + 2 ^ d) := by
        rw [hpow, Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right _ _) (Nat.le_add_right _ _)]
      have hdisj : Disjoint ((Finset.Ico lo (lo + 2 ^ d)).filter fun m => orbitOfNat m == o.1)
          ((Finset.Ico (lo + 2 ^ d) ((lo + 2 ^ d) + 2 ^ d)).filter fun m => orbitOfNat m == o.1) := by
        refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
        have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx1).1).2
        have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx2).1).1
        omega
      rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint hdisj, countOrbitBin,
        ih lo, ih (lo + 2 ^ d)]
  have h512 := haux 9 0
  rw [← h512]
  refine Finset.card_bij (fun m _ => m.1) ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, orbitOf, Fin.ext_iff] at hm
    simp [Finset.mem_filter, m.2, hm]
  · intro m₁ _ m₂ _ h
    exact Fin.ext h
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ico, beq_iff_eq] at hk
    exact ⟨⟨k, by omega⟩, by simp [orbitOf, Fin.ext_iff, hk.2], rfl⟩

/-! ### Exact 26 Orbit Polynomials (`Poly10`) Checked by `decide` -/

private structure Poly10 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ
  c6 : ℤ
  c7 : ℤ
  c8 : ℤ
  c9 : ℤ
deriving DecidableEq

private def Poly10.zero : Poly10 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

private def Poly10.add (p q : Poly10) : Poly10 :=
  ⟨p.c0 + q.c0, p.c1 + q.c1, p.c2 + q.c2, p.c3 + q.c3, p.c4 + q.c4,
   p.c5 + q.c5, p.c6 + q.c6, p.c7 + q.c7, p.c8 + q.c8, p.c9 + q.c9⟩

private def Poly10.neg (p : Poly10) : Poly10 :=
  ⟨-p.c0, -p.c1, -p.c2, -p.c3, -p.c4, -p.c5, -p.c6, -p.c7, -p.c8, -p.c9⟩

private def Poly10.coeff (p : Poly10) (d : ℕ) : ℤ :=
  match d with
  | 0 => p.c0 | 1 => p.c1 | 2 => p.c2 | 3 => p.c3 | 4 => p.c4
  | 5 => p.c5 | 6 => p.c6 | 7 => p.c7 | 8 => p.c8 | 9 => p.c9
  | _ => 0

private def Poly10.eval (p : Poly10) (q : ℝ) : ℝ :=
  (p.c0 : ℝ) + (p.c1 : ℝ) * q + (p.c2 : ℝ) * q ^ 2 + (p.c3 : ℝ) * q ^ 3 +
  (p.c4 : ℝ) * q ^ 4 + (p.c5 : ℝ) * q ^ 5 + (p.c6 : ℝ) * q ^ 6 +
  (p.c7 : ℝ) * q ^ 7 + (p.c8 : ℝ) * q ^ 8 + (p.c9 : ℝ) * q ^ 9

private lemma Poly10.eval_zero (q : ℝ) : Poly10.zero.eval q = 0 := by
  simp [Poly10.zero, Poly10.eval]

private lemma Poly10.eval_add (p₁ p₂ : Poly10) (q : ℝ) :
    (p₁.add p₂).eval q = p₁.eval q + p₂.eval q := by
  simp only [Poly10.add, Poly10.eval, Int.cast_add]
  ring

private lemma Poly10.eval_neg (p : Poly10) (q : ℝ) :
    p.neg.eval q = -p.eval q := by
  simp only [Poly10.neg, Poly10.eval, Int.cast_neg]
  ring

private def oneMinusQPow (a : ℕ) : Poly10 :=
  match a with
  | 0 => ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 1 => ⟨1, -1, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 2 => ⟨1, -2, 1, 0, 0, 0, 0, 0, 0, 0⟩
  | 3 => ⟨1, -3, 3, -1, 0, 0, 0, 0, 0, 0⟩
  | 4 => ⟨1, -4, 6, -4, 1, 0, 0, 0, 0, 0⟩
  | 5 => ⟨1, -5, 10, -10, 5, -1, 0, 0, 0, 0⟩
  | 6 => ⟨1, -6, 15, -20, 15, -6, 1, 0, 0, 0⟩
  | 7 => ⟨1, -7, 21, -35, 35, -21, 7, -1, 0, 0⟩
  | 8 => ⟨1, -8, 28, -56, 70, -56, 28, -8, 1, 0⟩
  | _ => ⟨1, -9, 36, -84, 126, -126, 84, -36, 9, -1⟩

private def shiftPoly (b : ℕ) (p : Poly10) : Poly10 :=
  match b with
  | 0 => p
  | 1 => ⟨0, p.c0, p.c1, p.c2, p.c3, p.c4, p.c5, p.c6, p.c7, p.c8⟩
  | 2 => ⟨0, 0, p.c0, p.c1, p.c2, p.c3, p.c4, p.c5, p.c6, p.c7⟩
  | 3 => ⟨0, 0, 0, p.c0, p.c1, p.c2, p.c3, p.c4, p.c5, p.c6⟩
  | 4 => ⟨0, 0, 0, 0, p.c0, p.c1, p.c2, p.c3, p.c4, p.c5⟩
  | 5 => ⟨0, 0, 0, 0, 0, p.c0, p.c1, p.c2, p.c3, p.c4⟩
  | 6 => ⟨0, 0, 0, 0, 0, 0, p.c0, p.c1, p.c2, p.c3⟩
  | 7 => ⟨0, 0, 0, 0, 0, 0, 0, p.c0, p.c1, p.c2⟩
  | 8 => ⟨0, 0, 0, 0, 0, 0, 0, 0, p.c0, p.c1⟩
  | _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, p.c0⟩

private lemma shiftPoly_oneMinusQPow_eval {a b : ℕ} (hab : a + b ≤ 9) (q : ℝ) :
    (shiftPoly b (oneMinusQPow a)).eval q = (1 - q) ^ a * q ^ b := by
  have ha : a ≤ 9 := by omega
  have hb : b ≤ 9 := by omega
  interval_cases a <;> interval_cases b <;> first | omega | (simp [shiftPoly, oneMinusQPow, Poly10.eval]; try ring)

private def b3x3Mask (x : ℕ) : Bool :=
  let b0 := x.testBit 0; let b1 := x.testBit 1; let b2 := x.testBit 2
  let b3 := x.testBit 3; let b4 := x.testBit 4; let b5 := x.testBit 5
  let b6 := x.testBit 6; let b7 := x.testBit 7; let b8 := x.testBit 8
  (b0 && b1 && b2) || (b3 && b4 && b5) || (b6 && b7 && b8) ||
  (b0 && b3 && b6) || (b1 && b4 && b7) || (b2 && b5 && b8)

private def popcnt9 (m : ℕ) : ℕ :=
  (if m.testBit 0 then 1 else 0) + (if m.testBit 1 then 1 else 0) +
  (if m.testBit 2 then 1 else 0) + (if m.testBit 3 then 1 else 0) +
  (if m.testBit 4 then 1 else 0) + (if m.testBit 5 then 1 else 0) +
  (if m.testBit 6 then 1 else 0) + (if m.testBit 7 then 1 else 0) +
  (if m.testBit 8 then 1 else 0)

private def termPoly (rep x : ℕ) : Poly10 :=
  let a := popcnt9 (x &&& (511 - rep))
  let b := 9 - popcnt9 rep - a
  let base := shiftPoly b (oneMinusQPow a)
  let negSign := b3x3Mask x != (popcnt9 (x &&& rep) % 2 == 1)
  if negSign then base.neg else base

private def computeOrbitPolyBin (rep lo : ℕ) : ℕ → Poly10
  | 0 => termPoly rep lo
  | d + 1 => (computeOrbitPolyBin rep lo d).add (computeOrbitPolyBin rep (lo + 2 ^ d) d)

private def certOrbitPoly (o : ℕ) : Poly10 :=
  match o with
  | 0 => ⟨-1, 0, 0, 12, 18, -90, 96, -36, 0, 2⟩
  | 1 => ⟨0, 0, 4, 8, -50, 64, -28, 0, 2, 0⟩
  | 2 => ⟨0, 0, 2, -20, 36, -20, 0, 2, 0, 0⟩
  | 3 => ⟨0, 2, 4, -30, 44, -22, 0, 2, 0, 0⟩
  | 4 => ⟨0, 0, 0, 12, -12, 0, 2, 0, 0, 0⟩
  | 5 => ⟨0, 0, -8, 20, -14, 0, 2, 0, 0, 0⟩
  | 6 => ⟨0, 2, -14, 26, -16, 0, 2, 0, 0, 0⟩
  | 7 => ⟨2, 0, -18, 32, -18, 0, 2, 0, 0, 0⟩
  | 8 => ⟨0, 0, 6, -8, 0, 2, 0, 0, 0, 0⟩
  | 9 => ⟨0, -2, 8, -8, 0, 2, 0, 0, 0, 0⟩
  | 10 => ⟨0, -4, 12, -10, 0, 2, 0, 0, 0, 0⟩
  | 11 => ⟨2, -8, 16, -12, 0, 2, 0, 0, 0, 0⟩
  | 12 => ⟨0, -6, 16, -12, 0, 2, 0, 0, 0, 0⟩
  | 13 => ⟨0, 2, -4, 0, 2, 0, 0, 0, 0, 0⟩
  | 14 => ⟨0, 0, -4, 0, 2, 0, 0, 0, 0, 0⟩
  | 15 => ⟨0, 4, -6, 0, 2, 0, 0, 0, 0, 0⟩
  | 16 => ⟨-2, 8, -8, 0, 2, 0, 0, 0, 0, 0⟩
  | 17 => ⟨-2, 8, -8, 0, 2, 0, 0, 0, 0, 0⟩
  | 18 => ⟨0, 0, 0, 2, 0, 0, 0, 0, 0, 0⟩
  | 19 => ⟨0, -2, 0, 2, 0, 0, 0, 0, 0, 0⟩
  | 20 => ⟨2, -4, 0, 2, 0, 0, 0, 0, 0, 0⟩
  | 21 => ⟨4, -6, 0, 2, 0, 0, 0, 0, 0, 0⟩
  | 22 => ⟨0, 0, 2, 0, 0, 0, 0, 0, 0, 0⟩
  | 23 => ⟨-2, 0, 2, 0, 0, 0, 0, 0, 0, 0⟩
  | 24 => ⟨0, 2, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | _ => ⟨2, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

private lemma sum_fin9_eq (f : Fin 9 → ℕ) :
    ∑ i : Fin 9, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + f 8))))))) = _
  omega

private lemma popcnt9_eq_card (m : Fin 512) :
    popcnt9 m.1 = (finsetOfMask m).card := by
  dsimp [popcnt9, finsetOfMask]
  rw [Finset.card_filter, sum_fin9_eq]
  rfl

private def checkSub511One (r : ℕ) : Bool :=
  ((511 - r).testBit 0 == !(r.testBit 0)) &&
  ((511 - r).testBit 1 == !(r.testBit 1)) &&
  ((511 - r).testBit 2 == !(r.testBit 2)) &&
  ((511 - r).testBit 3 == !(r.testBit 3)) &&
  ((511 - r).testBit 4 == !(r.testBit 4)) &&
  ((511 - r).testBit 5 == !(r.testBit 5)) &&
  ((511 - r).testBit 6 == !(r.testBit 6)) &&
  ((511 - r).testBit 7 == !(r.testBit 7)) &&
  ((511 - r).testBit 8 == !(r.testBit 8))

private def checkSub511Bin (lo : ℕ) : ℕ → Bool
  | 0 => checkSub511One lo
  | d + 1 => checkSub511Bin lo d && checkSub511Bin (lo + 2 ^ d) d

private lemma checkSub511Bin_512 : checkSub511Bin 0 9 = true := by decide

private lemma checkSub511Bin_sound {lo d r : ℕ}
    (h : checkSub511Bin lo d = true) (h1 : lo ≤ r) (h2 : r < lo + 2 ^ d) :
    checkSub511One r = true := by
  induction d generalizing lo with
  | zero =>
    have hreq : r = lo := by omega
    subst hreq; exact h
  | succ d ih =>
    simp only [checkSub511Bin, Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    by_cases hmid : r < lo + 2 ^ d
    · exact ih h.1 h1 hmid
    · exact ih h.2 (by omega) (by omega)

private lemma testBit_sub_511 (r : Fin 512) (j : Fin 9) :
    (511 - r.1).testBit j.1 = !(r.1.testBit j.1) := by
  have h := checkSub511Bin_sound checkSub511Bin_512 (Nat.zero_le r.1) (by simp [r.2])
  simp only [checkSub511One, Bool.and_eq_true, beq_iff_eq] at h
  fin_cases j
  · exact h.1.1.1.1.1.1.1.1
  · exact h.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.2
  · exact h.1.1.1.1.2
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

/-! ### Packed-`Nat` Accelerator for the 26 Orbit Polynomial Identities -/

private def packB : ℕ := 1048576
private def packBiasAll : ℕ := 1569276930425774066857372322015450020249134173171761546240

private def powB : ℕ → ℕ
  | 0 => 1
  | 1 => 1048576
  | 2 => 1099511627776
  | 3 => 1152921504606846976
  | 4 => 1208925819614629174706176
  | 5 => 1267650600228229401496703205376
  | 6 => 1329227995784915872903807060280344576
  | 7 => 1393796574908163946345982392040522594123776
  | 8 => 1461501637330902918203684832716283019655932542976
  | 9 => 1532495540865888858358347027150309183618739122183602176
  | _ => 0

private def posA : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1099511627777
  | 3 => 3298534883329
  | 4 => 1208925819621226244472833
  | 5 => 6044629098084140989808641
  | 6 => 1329227995803049760198042990575353857
  | 7 => 9304595970536723514013184532821311489
  | 8 => 1461501637368121302085747101964962672172337201153
  | 9 => 13153514736089781415479248752423738452825373409281
  | _ => 0

private def negA : ℕ → ℕ
  | 0 => 0
  | 1 => 1048576
  | 2 => 2097152
  | 3 => 1152921504609992704
  | 4 => 4611686018431582208
  | 5 => 1267650600239758616542776918016
  | 6 => 7605903601392434839072362463232
  | 7 => 1393796574934784608950815561724614608420864
  | 8 => 11150372599336300004380704546412254124310528
  | 9 => 1532495540916065535055200653194393403482192907160518656
  | _ => 0

private abbrev Poly10.bounded (M : ℤ) (p : Poly10) : Prop :=
  -M ≤ p.c0 ∧ p.c0 ≤ M ∧ -M ≤ p.c1 ∧ p.c1 ≤ M ∧ -M ≤ p.c2 ∧ p.c2 ≤ M ∧
  -M ≤ p.c3 ∧ p.c3 ≤ M ∧ -M ≤ p.c4 ∧ p.c4 ≤ M ∧ -M ≤ p.c5 ∧ p.c5 ≤ M ∧
  -M ≤ p.c6 ∧ p.c6 ≤ M ∧ -M ≤ p.c7 ∧ p.c7 ≤ M ∧ -M ≤ p.c8 ∧ p.c8 ≤ M ∧
  -M ≤ p.c9 ∧ p.c9 ≤ M

private def packPoly (N : ℕ) (p : Poly10) : ℕ :=
  let b : ℤ := (N : ℤ) * 1024
  (p.c0 + b).toNat * powB 0 + (p.c1 + b).toNat * powB 1 + (p.c2 + b).toNat * powB 2 +
  (p.c3 + b).toNat * powB 3 + (p.c4 + b).toNat * powB 4 + (p.c5 + b).toNat * powB 5 +
  (p.c6 + b).toNat * powB 6 + (p.c7 + b).toNat * powB 7 + (p.c8 + b).toNat * powB 8 +
  (p.c9 + b).toNat * powB 9

private lemma powB_eq_pow :
    powB 0 = 1 ∧ powB 1 = packB ∧ powB 2 = packB ^ 2 ∧ powB 3 = packB ^ 3 ∧
    powB 4 = packB ^ 4 ∧ powB 5 = packB ^ 5 ∧ powB 6 = packB ^ 6 ∧
    powB 7 = packB ^ 7 ∧ powB 8 = packB ^ 8 ∧ powB 9 = packB ^ 9 := by decide

private lemma packPoly_add {N₁ N₂ : ℕ} {p₁ p₂ : Poly10}
    (h1 : p₁.bounded ((N₁ : ℤ) * 126)) (h2 : p₂.bounded ((N₂ : ℤ) * 126)) :
    packPoly N₁ p₁ + packPoly N₂ p₂ = packPoly (N₁ + N₂) (p₁.add p₂) ∧
    (p₁.add p₂).bounded (((N₁ + N₂ : ℕ) : ℤ) * 126) := by
  dsimp only [Poly10.bounded, Poly10.add, packPoly] at h1 h2 ⊢
  rcases h1 with ⟨a0l, a0u, a1l, a1u, a2l, a2u, a3l, a3u, a4l, a4u,
                  a5l, a5u, a6l, a6u, a7l, a7u, a8l, a8u, a9l, a9u⟩
  rcases h2 with ⟨b0l, b0u, b1l, b1u, b2l, b2u, b3l, b3u, b4l, b4u,
                  b5l, b5u, b6l, b6u, b7l, b7u, b8l, b8u, b9l, b9u⟩
  have hadd : ∀ (x y : ℤ), -((N₁ : ℤ) * 126) ≤ x → -((N₂ : ℤ) * 126) ≤ y →
      (x + (N₁ : ℤ) * 1024).toNat + (y + (N₂ : ℤ) * 1024).toNat =
      (x + y + ((N₁ + N₂ : ℕ) : ℤ) * 1024).toNat := fun x y hx hy => by omega
  have hlo : ∀ (x y : ℤ), -((N₁ : ℤ) * 126) ≤ x → -((N₂ : ℤ) * 126) ≤ y →
      -(((N₁ + N₂ : ℕ) : ℤ) * 126) ≤ x + y := fun x y hx hy => by omega
  have hhi : ∀ (x y : ℤ), x ≤ (N₁ : ℤ) * 126 → y ≤ (N₂ : ℤ) * 126 →
      x + y ≤ ((N₁ + N₂ : ℕ) : ℤ) * 126 := fun x y hx hy => by omega
  constructor
  · rw [← hadd _ _ a0l b0l, ← hadd _ _ a1l b1l, ← hadd _ _ a2l b2l, ← hadd _ _ a3l b3l,
      ← hadd _ _ a4l b4l, ← hadd _ _ a5l b5l, ← hadd _ _ a6l b6l, ← hadd _ _ a7l b7l,
      ← hadd _ _ a8l b8l, ← hadd _ _ a9l b9l]
    ring
  · exact ⟨hlo _ _ a0l b0l, hhi _ _ a0u b0u, hlo _ _ a1l b1l, hhi _ _ a1u b1u,
           hlo _ _ a2l b2l, hhi _ _ a2u b2u, hlo _ _ a3l b3l, hhi _ _ a3u b3u,
           hlo _ _ a4l b4l, hhi _ _ a4u b4u, hlo _ _ a5l b5l, hhi _ _ a5u b5u,
           hlo _ _ a6l b6l, hhi _ _ a6u b6u, hlo _ _ a7l b7l, hhi _ _ a7u b7u,
           hlo _ _ a8l b8l, hhi _ _ a8u b8u, hlo _ _ a9l b9l, hhi _ _ a9u b9u⟩

private lemma baseB_inj {a b c d : ℕ} (ha : a < packB) (hc : c < packB)
    (h : a + packB * b = c + packB * d) : a = c ∧ b = d := by
  dsimp [packB] at ha hc h
  omega

private lemma packPoly_horner (N : ℕ) (p : Poly10) :
    let d1 := fun x : ℤ => (x + (N : ℤ) * 1024).toNat
    packPoly N p =
      d1 p.c0 + packB * (d1 p.c1 + packB * (d1 p.c2 + packB * (d1 p.c3 + packB * (d1 p.c4 +
      packB * (d1 p.c5 + packB * (d1 p.c6 + packB * (d1 p.c7 + packB * (d1 p.c8 +
      packB * d1 p.c9)))))))) := by
  dsimp only [packPoly]
  have hp := powB_eq_pow
  rw [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2]
  ring

private lemma packPoly_inj {N : ℕ} (hN : N ≤ 512) {p₁ p₂ : Poly10}
    (h1 : p₁.bounded ((N : ℤ) * 126)) (h2 : p₂.bounded ((N : ℤ) * 126))
    (heq : packPoly N p₁ = packPoly N p₂) : p₁ = p₂ := by
  have hlt : ∀ x : ℤ, -((N : ℤ) * 126) ≤ x → x ≤ (N : ℤ) * 126 →
      (x + (N : ℤ) * 1024).toNat < packB := fun x hx1 hx2 => by dsimp [packB]; omega
  have hback : ∀ x y : ℤ, -((N : ℤ) * 126) ≤ x → -((N : ℤ) * 126) ≤ y →
      (x + (N : ℤ) * 1024).toNat = (y + (N : ℤ) * 1024).toNat → x = y :=
    fun x y hx hy h => by omega
  dsimp only [Poly10.bounded] at h1 h2
  rcases h1 with ⟨a0l, a0u, a1l, a1u, a2l, a2u, a3l, a3u, a4l, a4u,
                  a5l, a5u, a6l, a6u, a7l, a7u, a8l, a8u, a9l, a9u⟩
  rcases h2 with ⟨b0l, b0u, b1l, b1u, b2l, b2u, b3l, b3u, b4l, b4u,
                  b5l, b5u, b6l, b6u, b7l, b7u, b8l, b8u, b9l, b9u⟩
  rw [packPoly_horner N p₁, packPoly_horner N p₂] at heq
  dsimp only at heq
  have ⟨e0, r1⟩ := baseB_inj (hlt _ a0l a0u) (hlt _ b0l b0u) heq
  have ⟨e1, r2⟩ := baseB_inj (hlt _ a1l a1u) (hlt _ b1l b1u) r1
  have ⟨e2, r3⟩ := baseB_inj (hlt _ a2l a2u) (hlt _ b2l b2u) r2
  have ⟨e3, r4⟩ := baseB_inj (hlt _ a3l a3u) (hlt _ b3l b3u) r3
  have ⟨e4, r5⟩ := baseB_inj (hlt _ a4l a4u) (hlt _ b4l b4u) r4
  have ⟨e5, r6⟩ := baseB_inj (hlt _ a5l a5u) (hlt _ b5l b5u) r5
  have ⟨e6, r7⟩ := baseB_inj (hlt _ a6l a6u) (hlt _ b6l b6u) r6
  have ⟨e7, r8⟩ := baseB_inj (hlt _ a7l a7u) (hlt _ b7l b7u) r7
  have ⟨e8, e9⟩ := baseB_inj (hlt _ a8l a8u) (hlt _ b8l b8u) r8
  have c0 := hback _ _ a0l b0l e0
  have c1 := hback _ _ a1l b1l e1
  have c2 := hback _ _ a2l b2l e2
  have c3 := hback _ _ a3l b3l e3
  have c4 := hback _ _ a4l b4l e4
  have c5 := hback _ _ a5l b5l e5
  have c6 := hback _ _ a6l b6l e6
  have c7 := hback _ _ a7l b7l e7
  have c8 := hback _ _ a8l b8l e8
  have c9 := hback _ _ a9l b9l e9
  cases p₁; cases p₂
  dsimp only at c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  subst c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  rfl

private def termPacked (rep rcnt x : ℕ) : ℕ :=
  let b0 := x % 2; let x1 := x / 2; let b1 := x1 % 2; let x2 := x1 / 2; let b2 := x2 % 2
  let x3 := x2 / 2; let b3 := x3 % 2; let x4 := x3 / 2; let b4 := x4 % 2; let x5 := x4 / 2
  let b5 := x5 % 2; let x6 := x5 / 2; let b6 := x6 % 2; let x7 := x6 / 2; let b7 := x7 % 2
  let b8 := x7 / 2
  let r0 := rep % 2; let y1 := rep / 2; let r1 := y1 % 2; let y2 := y1 / 2; let r2 := y2 % 2
  let y3 := y2 / 2; let r3 := y3 % 2; let y4 := y3 / 2; let r4 := y4 % 2; let y5 := y4 / 2
  let r5 := y5 % 2; let y6 := y5 / 2; let r6 := y6 % 2; let y7 := y6 / 2; let r7 := y7 % 2
  let r8 := y7 / 2
  let g := (b0*b1*b2 + b3*b4*b5 + b6*b7*b8 + b0*b3*b6 + b1*b4*b7 + b2*b5*b8) != 0
  let inter := b0*r0 + b1*r1 + b2*r2 + b3*r3 + b4*r4 + b5*r5 + b6*r6 + b7*r7 + b8*r8
  let a := b0*(1-r0) + b1*(1-r1) + b2*(1-r2) + b3*(1-r3) + b4*(1-r4) + b5*(1-r5) + b6*(1-r6) + b7*(1-r7) + b8*(1-r8)
  let b := 9 - rcnt - a
  let pb := powB b
  let p := pb * posA a
  let q := pb * negA a
  if g != (inter % 2 == 1) then packBiasAll + q - p else packBiasAll + p - q

private def sumPacked (rep rcnt lo : ℕ) : ℕ → ℕ
  | 0 => termPacked rep rcnt lo
  | d + 1 => sumPacked rep rcnt lo d + sumPacked rep rcnt (lo + 2 ^ d) d

private lemma pack_shift_pos :
    ∀ a b : Fin 10, a.1 + b.1 ≤ 9 →
      packBiasAll + powB b.1 * posA a.1 - powB b.1 * negA a.1 =
        packPoly 1 (shiftPoly b.1 (oneMinusQPow a.1)) := by decide

private lemma pack_shift_neg :
    ∀ a b : Fin 10, a.1 + b.1 ≤ 9 →
      packBiasAll + powB b.1 * negA a.1 - powB b.1 * posA a.1 =
        packPoly 1 (shiftPoly b.1 (oneMinusQPow a.1)).neg := by decide

private lemma shift_bounded_126 :
    ∀ a b : Fin 10, a.1 + b.1 ≤ 9 →
      (shiftPoly b.1 (oneMinusQPow a.1)).bounded 126 := by decide

private lemma neg_bounded {M : ℤ} {p : Poly10} (h : p.bounded M) : p.neg.bounded M := by
  dsimp only [Poly10.bounded, Poly10.neg] at h ⊢
  rcases h with ⟨a0l, a0u, a1l, a1u, a2l, a2u, a3l, a3u, a4l, a4u,
                 a5l, a5u, a6l, a6u, a7l, a7u, a8l, a8u, a9l, a9u⟩
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
         by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
         by omega, by omega, by omega, by omega⟩

private lemma div_mod_eq_bit (n j : ℕ) :
    (n / 2 ^ j) % 2 = if n.testBit j then 1 else 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hmod : (n / 2 ^ j) % 2 = 0 ∨ (n / 2 ^ j) % 2 = 1 := by omega
  rcases hmod with h | h <;> simp [h]

private lemma bit8_eq_div256 {n : ℕ} (hn : n < 512) :
    n / 256 = if n.testBit 8 then 1 else 0 := by
  have h1 := div_mod_eq_bit n 8
  have h2 : n / 256 < 2 := by omega
  have h3 : (n / 2 ^ 8) % 2 = n / 256 := by norm_num; omega
  rw [← h3]; exact h1

private lemma termPacked_eq_packPoly (rep x : Fin 512) :
    termPacked rep.1 (popcnt9 rep.1) x.1 = packPoly 1 (termPoly rep.1 x.1) ∧
    (termPoly rep.1 x.1).bounded 126 := by
  have hb0 : x.1 % 2 = if x.1.testBit 0 then 1 else 0 := by simpa using div_mod_eq_bit x.1 0
  have hb1 : x.1 / 2 % 2 = if x.1.testBit 1 then 1 else 0 := by simpa using div_mod_eq_bit x.1 1
  have hb2 : x.1 / 2 / 2 % 2 = if x.1.testBit 2 then 1 else 0 := by
    have := div_mod_eq_bit x.1 2; rwa [Nat.div_div_eq_div_mul]
  have hb3 : x.1 / 2 / 2 / 2 % 2 = if x.1.testBit 3 then 1 else 0 := by
    have := div_mod_eq_bit x.1 3; simp only [Nat.div_div_eq_div_mul]; exact this
  have hb4 : x.1 / 2 / 2 / 2 / 2 % 2 = if x.1.testBit 4 then 1 else 0 := by
    have := div_mod_eq_bit x.1 4; simp only [Nat.div_div_eq_div_mul]; exact this
  have hb5 : x.1 / 2 / 2 / 2 / 2 / 2 % 2 = if x.1.testBit 5 then 1 else 0 := by
    have := div_mod_eq_bit x.1 5; simp only [Nat.div_div_eq_div_mul]; exact this
  have hb6 : x.1 / 2 / 2 / 2 / 2 / 2 / 2 % 2 = if x.1.testBit 6 then 1 else 0 := by
    have := div_mod_eq_bit x.1 6; simp only [Nat.div_div_eq_div_mul]; exact this
  have hb7 : x.1 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 = if x.1.testBit 7 then 1 else 0 := by
    have := div_mod_eq_bit x.1 7; simp only [Nat.div_div_eq_div_mul]; exact this
  have hb8 : x.1 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 = if x.1.testBit 8 then 1 else 0 := by
    have := bit8_eq_div256 x.2; simp only [Nat.div_div_eq_div_mul]; exact this
  have hr0 : rep.1 % 2 = if rep.1.testBit 0 then 1 else 0 := by simpa using div_mod_eq_bit rep.1 0
  have hr1 : rep.1 / 2 % 2 = if rep.1.testBit 1 then 1 else 0 := by simpa using div_mod_eq_bit rep.1 1
  have hr2 : rep.1 / 2 / 2 % 2 = if rep.1.testBit 2 then 1 else 0 := by
    have := div_mod_eq_bit rep.1 2; rwa [Nat.div_div_eq_div_mul]
  have hr3 : rep.1 / 2 / 2 / 2 % 2 = if rep.1.testBit 3 then 1 else 0 := by
    have := div_mod_eq_bit rep.1 3; simp only [Nat.div_div_eq_div_mul]; exact this
  have hr4 : rep.1 / 2 / 2 / 2 / 2 % 2 = if rep.1.testBit 4 then 1 else 0 := by
    have := div_mod_eq_bit rep.1 4; simp only [Nat.div_div_eq_div_mul]; exact this
  have hr5 : rep.1 / 2 / 2 / 2 / 2 / 2 % 2 = if rep.1.testBit 5 then 1 else 0 := by
    have := div_mod_eq_bit rep.1 5; simp only [Nat.div_div_eq_div_mul]; exact this
  have hr6 : rep.1 / 2 / 2 / 2 / 2 / 2 / 2 % 2 = if rep.1.testBit 6 then 1 else 0 := by
    have := div_mod_eq_bit rep.1 6; simp only [Nat.div_div_eq_div_mul]; exact this
  have hr7 : rep.1 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 = if rep.1.testBit 7 then 1 else 0 := by
    have := div_mod_eq_bit rep.1 7; simp only [Nat.div_div_eq_div_mul]; exact this
  have hr8 : rep.1 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 = if rep.1.testBit 8 then 1 else 0 := by
    have := bit8_eq_div256 rep.2; simp only [Nat.div_div_eq_div_mul]; exact this
  have hand : ∀ j : ℕ,
      (if x.1.testBit j then 1 else 0) * (if rep.1.testBit j then 1 else 0) =
      (if (x.1 &&& rep.1).testBit j then 1 else 0) := fun j => by
    rw [Nat.testBit_and]; cases x.1.testBit j <;> cases rep.1.testBit j <;> rfl
  have hcomp : ∀ j : ℕ, j < 9 →
      (if x.1.testBit j then 1 else 0) * (1 - if rep.1.testBit j then 1 else 0) =
      (if (x.1 &&& (511 - rep.1)).testBit j then 1 else 0) := fun j hj => by
    rw [Nat.testBit_and, testBit_sub_511 rep ⟨j, hj⟩]
    cases x.1.testBit j <;> cases rep.1.testBit j <;> rfl
  have htriple : ∀ a b c : Bool,
      ((if a then 1 else 0) * (if b then 1 else 0) * (if c then 1 else 0)) =
      if (a && b && c) then 1 else 0 := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  have hor6 : ∀ a b c d e f : Bool,
      (((if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) +
        (if d then 1 else 0) + (if e then 1 else 0) + (if f then 1 else 0)) != 0) =
      (a || b || c || d || e || f) := fun a b c d e f => by
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
  dsimp only [termPacked, termPoly]
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8]
  have hinter :
      (if x.1.testBit 0 then 1 else 0) * (if rep.1.testBit 0 then 1 else 0) +
      (if x.1.testBit 1 then 1 else 0) * (if rep.1.testBit 1 then 1 else 0) +
      (if x.1.testBit 2 then 1 else 0) * (if rep.1.testBit 2 then 1 else 0) +
      (if x.1.testBit 3 then 1 else 0) * (if rep.1.testBit 3 then 1 else 0) +
      (if x.1.testBit 4 then 1 else 0) * (if rep.1.testBit 4 then 1 else 0) +
      (if x.1.testBit 5 then 1 else 0) * (if rep.1.testBit 5 then 1 else 0) +
      (if x.1.testBit 6 then 1 else 0) * (if rep.1.testBit 6 then 1 else 0) +
      (if x.1.testBit 7 then 1 else 0) * (if rep.1.testBit 7 then 1 else 0) +
      (if x.1.testBit 8 then 1 else 0) * (if rep.1.testBit 8 then 1 else 0) =
      popcnt9 (x.1 &&& rep.1) := by
    dsimp only [popcnt9]
    rw [hand 0, hand 1, hand 2, hand 3, hand 4, hand 5, hand 6, hand 7, hand 8]
  have ha :
      (if x.1.testBit 0 then 1 else 0) * (1 - if rep.1.testBit 0 then 1 else 0) +
      (if x.1.testBit 1 then 1 else 0) * (1 - if rep.1.testBit 1 then 1 else 0) +
      (if x.1.testBit 2 then 1 else 0) * (1 - if rep.1.testBit 2 then 1 else 0) +
      (if x.1.testBit 3 then 1 else 0) * (1 - if rep.1.testBit 3 then 1 else 0) +
      (if x.1.testBit 4 then 1 else 0) * (1 - if rep.1.testBit 4 then 1 else 0) +
      (if x.1.testBit 5 then 1 else 0) * (1 - if rep.1.testBit 5 then 1 else 0) +
      (if x.1.testBit 6 then 1 else 0) * (1 - if rep.1.testBit 6 then 1 else 0) +
      (if x.1.testBit 7 then 1 else 0) * (1 - if rep.1.testBit 7 then 1 else 0) +
      (if x.1.testBit 8 then 1 else 0) * (1 - if rep.1.testBit 8 then 1 else 0) =
      popcnt9 (x.1 &&& (511 - rep.1)) := by
    dsimp only [popcnt9]
    rw [hcomp 0 (by omega), hcomp 1 (by omega), hcomp 2 (by omega), hcomp 3 (by omega),
      hcomp 4 (by omega), hcomp 5 (by omega), hcomp 6 (by omega), hcomp 7 (by omega),
      hcomp 8 (by omega)]
  have hg :
      ((if x.1.testBit 0 then 1 else 0) * (if x.1.testBit 1 then 1 else 0) * (if x.1.testBit 2 then 1 else 0) +
       (if x.1.testBit 3 then 1 else 0) * (if x.1.testBit 4 then 1 else 0) * (if x.1.testBit 5 then 1 else 0) +
       (if x.1.testBit 6 then 1 else 0) * (if x.1.testBit 7 then 1 else 0) * (if x.1.testBit 8 then 1 else 0) +
       (if x.1.testBit 0 then 1 else 0) * (if x.1.testBit 3 then 1 else 0) * (if x.1.testBit 6 then 1 else 0) +
       (if x.1.testBit 1 then 1 else 0) * (if x.1.testBit 4 then 1 else 0) * (if x.1.testBit 7 then 1 else 0) +
       (if x.1.testBit 2 then 1 else 0) * (if x.1.testBit 5 then 1 else 0) * (if x.1.testBit 8 then 1 else 0) != 0) =
      b3x3Mask x.1 := by
    rw [htriple, htriple, htriple, htriple, htriple, htriple, hor6]; rfl
  rw [hinter, ha, hg]
  set av := popcnt9 (x.1 &&& (511 - rep.1))
  set bv := 9 - popcnt9 rep.1 - av
  have hav_le : av ≤ 9 := by
    have hbit1 : ∀ b : Bool, (if b = true then 1 else 0) ≤ 1 := fun b => by cases b <;> decide
    dsimp only [av, popcnt9]
    have b0 := hbit1 ((x.1 &&& (511 - rep.1)).testBit 0)
    have b1 := hbit1 ((x.1 &&& (511 - rep.1)).testBit 1)
    have b2 := hbit1 ((x.1 &&& (511 - rep.1)).testBit 2)
    have b3 := hbit1 ((x.1 &&& (511 - rep.1)).testBit 3)
    have b4 := hbit1 ((x.1 &&& (511 - rep.1)).testBit 4)
    have b5 := hbit1 ((x.1 &&& (511 - rep.1)).testBit 5)
    have b6 := hbit1 ((x.1 &&& (511 - rep.1)).testBit 6)
    have b7 := hbit1 ((x.1 &&& (511 - rep.1)).testBit 7)
    have b8 := hbit1 ((x.1 &&& (511 - rep.1)).testBit 8)
    omega
  have hab_le : av + bv ≤ 9 := by
    have h1 : popcnt9 (x.1 &&& (511 - rep.1)) ≤ 9 - popcnt9 rep.1 := by
      rw [popcnt9_eq_card rep]
      have h2 : popcnt9 (x.1 &&& (511 - rep.1)) ≤ (finsetOfMask rep)ᶜ.card := by
        have h3 : (finsetOfMask rep)ᶜ.card =
            ∑ i : Fin 9, if ¬rep.1.testBit i.1 = true then 1 else 0 := by
          rw [← Finset.card_filter]; congr 1; ext i; simp [finsetOfMask]
        rw [h3, sum_fin9_eq]; dsimp only [popcnt9]
        have hle : ∀ j : ℕ, j < 9 →
            (if (x.1 &&& (511 - rep.1)).testBit j = true then 1 else 0) ≤
            (if ¬rep.1.testBit j = true then 1 else 0) := fun j hj => by
          rw [Nat.testBit_and, testBit_sub_511 rep ⟨j, hj⟩]
          cases x.1.testBit j <;> cases rep.1.testBit j <;> decide
        have l0 := hle 0 (by omega); have l1 := hle 1 (by omega); have l2 := hle 2 (by omega)
        have l3 := hle 3 (by omega); have l4 := hle 4 (by omega); have l5 := hle 5 (by omega)
        have l6 := hle 6 (by omega); have l7 := hle 7 (by omega); have l8 := hle 8 (by omega)
        change _ ≤ (if ¬rep.1.testBit 0 = true then 1 else 0) +
          (if ¬rep.1.testBit 1 = true then 1 else 0) + (if ¬rep.1.testBit 2 = true then 1 else 0) +
          (if ¬rep.1.testBit 3 = true then 1 else 0) + (if ¬rep.1.testBit 4 = true then 1 else 0) +
          (if ¬rep.1.testBit 5 = true then 1 else 0) + (if ¬rep.1.testBit 6 = true then 1 else 0) +
          (if ¬rep.1.testBit 7 = true then 1 else 0) + (if ¬rep.1.testBit 8 = true then 1 else 0)
        omega
      have hc := Finset.card_add_card_compl (finsetOfMask rep)
      simp only [Fintype.card_fin] at hc
      omega
    omega
  have hbv_le : bv ≤ 9 := by omega
  have hpos := pack_shift_pos ⟨av, by omega⟩ ⟨bv, by omega⟩ hab_le
  have hneg := pack_shift_neg ⟨av, by omega⟩ ⟨bv, by omega⟩ hab_le
  have hbd := shift_bounded_126 ⟨av, by omega⟩ ⟨bv, by omega⟩ hab_le
  split_ifs
  · exact ⟨hneg, neg_bounded hbd⟩
  · exact ⟨hpos, hbd⟩

private lemma sumPacked_eq_packPoly (rep : Fin 512) :
    ∀ d lo : ℕ, lo + 2 ^ d ≤ 512 →
      sumPacked rep.1 (popcnt9 rep.1) lo d = packPoly (2 ^ d) (computeOrbitPolyBin rep.1 lo d) ∧
      (computeOrbitPolyBin rep.1 lo d).bounded (((2 ^ d : ℕ) : ℤ) * 126) := by
  intro d
  induction d with
  | zero =>
    intro lo hle
    simpa [sumPacked, computeOrbitPolyBin] using termPacked_eq_packPoly rep ⟨lo, by omega⟩
  | succ d ih =>
    intro lo hle
    have hpow : lo + 2 ^ (d + 1) = (lo + 2 ^ d) + 2 ^ d := by ring
    have hle2 : lo + 2 ^ d + 2 ^ d ≤ 512 := by rw [← hpow]; exact hle
    have hle1 : lo + 2 ^ d ≤ 512 := le_trans (Nat.le_add_right _ _) hle2
    have h1 := ih lo hle1
    have h2 := ih (lo + 2 ^ d) hle2
    have hadd := packPoly_add h1.2 h2.2
    have h2pow : 2 ^ d + 2 ^ d = 2 ^ (d + 1) := by ring
    rw [h2pow] at hadd
    dsimp only [sumPacked, computeOrbitPolyBin]
    rw [h1.1, h2.1]
    exact hadd

private def certOrbitPacked (o : ℕ) : ℕ :=
  match o with
  | 0 => 803472853369078003832142254645569462194494528147836941893631
  | 1 => 803469788380919325505599216405565380356872880446331098234880
  | 2 => 803469788377996325018567778662885334576263340413810211553280
  | 3 => 803469788377996325018567778660350043047201909315003159674880
  | 4 => 803469788377996322230977287327901965692206503960567658053632
  | 5 => 803469788377996322230977287327901963274364088094550070394880
  | 6 => 803469788377996322230977287327901960856519366387722294394880
  | 7 => 803469788377996322230977287327901958438674644683093537456130
  | 8 => 803469788377996322230974628874445711568003932101495533076480
  | 9 => 803469788377996322230974628874445711568003932103694554234880
  | 10 => 803469788377996322230974628874445711568001626265083384954880
  | 11 => 803469788377996322230974628874445711567999320426472213577730
  | 12 => 803469788377996322230974628874445711567999320426472215674880
  | 13 => 803469788377996322230974628871910412785408335888802216673280
  | 14 => 803469788377996322230974628871910412785408335888802214576128
  | 15 => 803469788377996322230974628871910412785408335886603195514880
  | 16 => 803469788377996322230974628871910412785408335884404176453630
  | 17 => 803469788377996322230974628871910412785408335884404176453630
  | 18 => 803469788377996322230974628871910410367559002506951125368832
  | 19 => 803469788377996322230974628871910410367559002506951123271680
  | 20 => 803469788377996322230974628871910410367559002506951121174530
  | 21 => 803469788377996322230974628871910410367559002506951119077380
  | 22 => 803469788377996322230974628871910410367556696666140934930432
  | 23 => 803469788377996322230974628871910410367556696666140934930430
  | 24 => 803469788377996322230974628871910410367556696663941913772032
  | _ => 803469788377996322230974628871910410367556696663941911674882

private lemma orb_packed_0 : sumPacked (repMaskNat 0) (orbitDegNat 0) 0 9 = certOrbitPacked 0 := by decide
private lemma orb_packed_1 : sumPacked (repMaskNat 1) (orbitDegNat 1) 0 9 = certOrbitPacked 1 := by decide
private lemma orb_packed_2 : sumPacked (repMaskNat 2) (orbitDegNat 2) 0 9 = certOrbitPacked 2 := by decide
private lemma orb_packed_3 : sumPacked (repMaskNat 3) (orbitDegNat 3) 0 9 = certOrbitPacked 3 := by decide
private lemma orb_packed_4 : sumPacked (repMaskNat 4) (orbitDegNat 4) 0 9 = certOrbitPacked 4 := by decide
private lemma orb_packed_5 : sumPacked (repMaskNat 5) (orbitDegNat 5) 0 9 = certOrbitPacked 5 := by decide
private lemma orb_packed_6 : sumPacked (repMaskNat 6) (orbitDegNat 6) 0 9 = certOrbitPacked 6 := by decide
private lemma orb_packed_7 : sumPacked (repMaskNat 7) (orbitDegNat 7) 0 9 = certOrbitPacked 7 := by decide
private lemma orb_packed_8 : sumPacked (repMaskNat 8) (orbitDegNat 8) 0 9 = certOrbitPacked 8 := by decide
private lemma orb_packed_9 : sumPacked (repMaskNat 9) (orbitDegNat 9) 0 9 = certOrbitPacked 9 := by decide
private lemma orb_packed_10 : sumPacked (repMaskNat 10) (orbitDegNat 10) 0 9 = certOrbitPacked 10 := by decide
private lemma orb_packed_11 : sumPacked (repMaskNat 11) (orbitDegNat 11) 0 9 = certOrbitPacked 11 := by decide
private lemma orb_packed_12 : sumPacked (repMaskNat 12) (orbitDegNat 12) 0 9 = certOrbitPacked 12 := by decide
private lemma orb_packed_13 : sumPacked (repMaskNat 13) (orbitDegNat 13) 0 9 = certOrbitPacked 13 := by decide
private lemma orb_packed_14 : sumPacked (repMaskNat 14) (orbitDegNat 14) 0 9 = certOrbitPacked 14 := by decide
private lemma orb_packed_15 : sumPacked (repMaskNat 15) (orbitDegNat 15) 0 9 = certOrbitPacked 15 := by decide
private lemma orb_packed_16 : sumPacked (repMaskNat 16) (orbitDegNat 16) 0 9 = certOrbitPacked 16 := by decide
private lemma orb_packed_17 : sumPacked (repMaskNat 17) (orbitDegNat 17) 0 9 = certOrbitPacked 17 := by decide
private lemma orb_packed_18 : sumPacked (repMaskNat 18) (orbitDegNat 18) 0 9 = certOrbitPacked 18 := by decide
private lemma orb_packed_19 : sumPacked (repMaskNat 19) (orbitDegNat 19) 0 9 = certOrbitPacked 19 := by decide
private lemma orb_packed_20 : sumPacked (repMaskNat 20) (orbitDegNat 20) 0 9 = certOrbitPacked 20 := by decide
private lemma orb_packed_21 : sumPacked (repMaskNat 21) (orbitDegNat 21) 0 9 = certOrbitPacked 21 := by decide
private lemma orb_packed_22 : sumPacked (repMaskNat 22) (orbitDegNat 22) 0 9 = certOrbitPacked 22 := by decide
private lemma orb_packed_23 : sumPacked (repMaskNat 23) (orbitDegNat 23) 0 9 = certOrbitPacked 23 := by decide
private lemma orb_packed_24 : sumPacked (repMaskNat 24) (orbitDegNat 24) 0 9 = certOrbitPacked 24 := by decide
private lemma orb_packed_25 : sumPacked (repMaskNat 25) (orbitDegNat 25) 0 9 = certOrbitPacked 25 := by decide

private lemma certOrbitPoly_pack_check :
    ∀ o : Fin 26,
      packPoly 512 (certOrbitPoly o.1) = certOrbitPacked o.1 ∧
      popcnt9 (repMaskNat o.1) = orbitDegNat o.1 ∧
      (certOrbitPoly o.1).bounded ((512 : ℤ) * 126) := by decide

private lemma all_26_orbits_poly_eq (o : Fin 26) :
    computeOrbitPolyBin (repMaskNat o.1) 0 9 = certOrbitPoly o.1 := by
  have hchk := certOrbitPoly_pack_check o
  have hsum := sumPacked_eq_packPoly (repMaskFin o) 9 0 (by norm_num)
  have hval : (repMaskFin o).1 = repMaskNat o.1 := rfl
  rw [hval, hchk.2.1] at hsum
  have horb : sumPacked (repMaskNat o.1) (orbitDegNat o.1) 0 9 = certOrbitPacked o.1 := by
    fin_cases o
    · exact orb_packed_0
    · exact orb_packed_1
    · exact orb_packed_2
    · exact orb_packed_3
    · exact orb_packed_4
    · exact orb_packed_5
    · exact orb_packed_6
    · exact orb_packed_7
    · exact orb_packed_8
    · exact orb_packed_9
    · exact orb_packed_10
    · exact orb_packed_11
    · exact orb_packed_12
    · exact orb_packed_13
    · exact orb_packed_14
    · exact orb_packed_15
    · exact orb_packed_16
    · exact orb_packed_17
    · exact orb_packed_18
    · exact orb_packed_19
    · exact orb_packed_20
    · exact orb_packed_21
    · exact orb_packed_22
    · exact orb_packed_23
    · exact orb_packed_24
    · exact orb_packed_25
  have hpack : packPoly 512 (computeOrbitPolyBin (repMaskNat o.1) 0 9) =
      packPoly 512 (certOrbitPoly o.1) := by
    rw [hchk.1, ← horb]
    simpa using hsum.1.symm
  exact packPoly_inj le_rfl (by simpa using hsum.2) hchk.2.2 hpack

private lemma popcnt9_land_eq_card_inter (x rep : Fin 512) :
    popcnt9 (x.1 &&& rep.1) = ((finsetOfMask rep).filter fun i => x.1.testBit i.1).card := by
  have hfilt : (finsetOfMask rep).filter (fun i => x.1.testBit i.1) =
      Finset.univ.filter (fun i : Fin 9 => rep.1.testBit i.1 = true ∧ x.1.testBit i.1 = true) := by
    ext i; simp [finsetOfMask]
  rw [hfilt, Finset.card_filter, sum_fin9_eq]
  have hbit : ∀ j : Fin 9,
      (if (x.1 &&& rep.1).testBit j.1 = true then 1 else 0) =
      (if rep.1.testBit j.1 = true ∧ x.1.testBit j.1 = true then 1 else 0) := fun j => by
    rw [Nat.testBit_and]
    cases x.1.testBit j.1 <;> cases rep.1.testBit j.1 <;> rfl
  change (if (x.1 &&& rep.1).testBit (0 : Fin 9).1 = true then 1 else 0) +
    (if (x.1 &&& rep.1).testBit (1 : Fin 9).1 = true then 1 else 0) +
    (if (x.1 &&& rep.1).testBit (2 : Fin 9).1 = true then 1 else 0) +
    (if (x.1 &&& rep.1).testBit (3 : Fin 9).1 = true then 1 else 0) +
    (if (x.1 &&& rep.1).testBit (4 : Fin 9).1 = true then 1 else 0) +
    (if (x.1 &&& rep.1).testBit (5 : Fin 9).1 = true then 1 else 0) +
    (if (x.1 &&& rep.1).testBit (6 : Fin 9).1 = true then 1 else 0) +
    (if (x.1 &&& rep.1).testBit (7 : Fin 9).1 = true then 1 else 0) +
    (if (x.1 &&& rep.1).testBit (8 : Fin 9).1 = true then 1 else 0) = _
  rw [hbit 0, hbit 1, hbit 2, hbit 3, hbit 4, hbit 5, hbit 6, hbit 7, hbit 8]

private lemma popcnt9_land_compl_eq_card (x rep : Fin 512) :
    popcnt9 (x.1 &&& (511 - rep.1)) =
      ((finsetOfMask rep)ᶜ.filter fun i => x.1.testBit i.1).card := by
  have hfilt : (finsetOfMask rep)ᶜ.filter (fun i => x.1.testBit i.1) =
      Finset.univ.filter (fun i : Fin 9 => ¬rep.1.testBit i.1 = true ∧ x.1.testBit i.1 = true) := by
    ext i; simp [finsetOfMask]
  rw [hfilt, Finset.card_filter, sum_fin9_eq]
  have hbit : ∀ j : Fin 9,
      (if (x.1 &&& (511 - rep.1)).testBit j.1 = true then 1 else 0) =
      (if ¬rep.1.testBit j.1 = true ∧ x.1.testBit j.1 = true then 1 else 0) := fun j => by
    rw [Nat.testBit_and, testBit_sub_511]
    cases x.1.testBit j.1 <;> cases rep.1.testBit j.1 <;> rfl
  change (if (x.1 &&& (511 - rep.1)).testBit (0 : Fin 9).1 = true then 1 else 0) +
    (if (x.1 &&& (511 - rep.1)).testBit (1 : Fin 9).1 = true then 1 else 0) +
    (if (x.1 &&& (511 - rep.1)).testBit (2 : Fin 9).1 = true then 1 else 0) +
    (if (x.1 &&& (511 - rep.1)).testBit (3 : Fin 9).1 = true then 1 else 0) +
    (if (x.1 &&& (511 - rep.1)).testBit (4 : Fin 9).1 = true then 1 else 0) +
    (if (x.1 &&& (511 - rep.1)).testBit (5 : Fin 9).1 = true then 1 else 0) +
    (if (x.1 &&& (511 - rep.1)).testBit (6 : Fin 9).1 = true then 1 else 0) +
    (if (x.1 &&& (511 - rep.1)).testBit (7 : Fin 9).1 = true then 1 else 0) +
    (if (x.1 &&& (511 - rep.1)).testBit (8 : Fin 9).1 = true then 1 else 0) = _
  rw [hbit 0, hbit 1, hbit 2, hbit 3, hbit 4, hbit 5, hbit 6, hbit 7, hbit 8]

private def boolFnOfMask (m : Fin 512) : Fin 9 → Bool := fun i => m.1.testBit i.1

private def boolMaskEquiv : Fin 512 ≃ (Fin 9 → Bool) where
  toFun := boolFnOfMask
  invFun f := maskOfFinset (Finset.univ.filter fun i => f i = true)
  left_inv m := by
    change maskOfFinset (finsetOfMask m) = m
    exact maskOfFinset_finsetOfMask m
  right_inv f := by
    ext j
    dsimp [boolFnOfMask, maskOfFinset]
    rw [testBit_sum_pow_two]
    simp

private lemma termPoly_eval (rep x : Fin 512) (q : ℝ) :
    (termPoly rep.1 x.1).eval q =
      sgn (b3x3Gate (boolFnOfMask x)) * chi (finsetOfMask rep) (boolFnOfMask x) *
        ∏ i ∈ (finsetOfMask rep)ᶜ, if boolFnOfMask x i then 1 - q else q := by
  let T := finsetOfMask rep
  let bx := boolFnOfMask x
  have hb3 : b3x3Gate bx = b3x3Mask x.1 := rfl
  have ha_eq : popcnt9 (x.1 &&& (511 - rep.1)) = (Tᶜ.filter fun i => bx i = true).card :=
    popcnt9_land_compl_eq_card x rep
  have hcard_compl : Tᶜ.card = 9 - popcnt9 rep.1 := by
    have h1 := Finset.card_add_card_compl T
    rw [← popcnt9_eq_card rep] at h1
    simp only [Fintype.card_fin] at h1
    omega
  have ha_le : (Tᶜ.filter fun i => bx i = true).card ≤ Tᶜ.card := Finset.card_filter_le _ _
  have hb_eq : 9 - popcnt9 rep.1 - popcnt9 (x.1 &&& (511 - rep.1)) =
      (Tᶜ.filter fun i => bx i = false).card := by
    have hunion : Tᶜ.filter (fun i => bx i = true) ∪ Tᶜ.filter (fun i => bx i = false) = Tᶜ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter]; cases bx i <;> simp
    have hdisj : Disjoint (Tᶜ.filter fun i => bx i = true) (Tᶜ.filter fun i => bx i = false) := by
      refine Finset.disjoint_left.mpr fun i h1 h2 => ?_
      have hb1 := (Finset.mem_filter.mp h1).2
      have hb2 := (Finset.mem_filter.mp h2).2
      rw [hb1] at hb2; exact Bool.noConfusion hb2
    have hsplit : (Tᶜ.filter fun i => bx i = true).card +
        (Tᶜ.filter fun i => bx i = false).card = Tᶜ.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    omega
  have hab : popcnt9 (x.1 &&& (511 - rep.1)) +
      (9 - popcnt9 rep.1 - popcnt9 (x.1 &&& (511 - rep.1))) ≤ 9 := by omega
  have hprod : ∏ i ∈ Tᶜ, (if bx i then 1 - q else q) =
      (1 - q) ^ popcnt9 (x.1 &&& (511 - rep.1)) *
      q ^ (9 - popcnt9 rep.1 - popcnt9 (x.1 &&& (511 - rep.1))) := by
    rw [hb_eq, ha_eq, ← Finset.prod_filter_mul_prod_filter_not Tᶜ (fun i => bx i = true)]
    congr 1
    · have heq : ∏ i ∈ Tᶜ.filter (fun i => bx i = true), (if bx i then 1 - q else q) =
          ∏ _i ∈ Tᶜ.filter (fun i => bx i = true), (1 - q) :=
        Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
      rw [heq, Finset.prod_const]
    · have hneg : Tᶜ.filter (fun i => ¬bx i = true) = Tᶜ.filter (fun i => bx i = false) := by
        ext i; simp
      rw [hneg]
      have heq : ∏ i ∈ Tᶜ.filter (fun i => bx i = false), (if bx i then 1 - q else q) =
          ∏ _i ∈ Tᶜ.filter (fun i => bx i = false), q :=
        Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
      rw [heq, Finset.prod_const]
  have hchi : chi T bx = if popcnt9 (x.1 &&& rep.1) % 2 == 1 then -1 else 1 := by
    dsimp [chi]
    rw [← Finset.prod_filter_mul_prod_filter_not T (fun i => bx i = true)]
    have h1 : ∏ i ∈ T.filter (fun i => bx i = true), sgn (bx i) =
        (-1 : ℝ) ^ (T.filter (fun i => bx i = true)).card := by
      have heq : ∏ i ∈ T.filter (fun i => bx i = true), sgn (bx i) =
          ∏ _i ∈ T.filter (fun i => bx i = true), (-1 : ℝ) :=
        Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2, sgn]
      rw [heq, Finset.prod_const]
    have h2 : ∏ i ∈ T.filter (fun i => ¬bx i = true), sgn (bx i) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hbi : bx i = false := by
        have := (Finset.mem_filter.mp hi).2
        cases h : bx i <;> simp_all
      simp [hbi, sgn]
    have hcnt : (T.filter (fun i => bx i = true)).card = popcnt9 (x.1 &&& rep.1) :=
      (popcnt9_land_eq_card_inter x rep).symm
    rw [h1, h2, mul_one, hcnt]
    rcases Nat.even_or_odd (popcnt9 (x.1 &&& rep.1)) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hmod : (popcnt9 (x.1 &&& rep.1) % 2 == 1) = false := by
        apply beq_false_of_ne; omega
      rw [hmod, hk, ← two_mul, pow_mul]; norm_num
    · have hmod : (popcnt9 (x.1 &&& rep.1) % 2 == 1) = true := by
        apply beq_iff_eq.mpr; omega
      rw [hmod, hk, pow_add, pow_mul]; norm_num
  dsimp only [termPoly]
  rw [hprod, ← shiftPoly_oneMinusQPow_eval hab q, hb3, hchi]
  cases b3x3Mask x.1 <;> cases (popcnt9 (x.1 &&& rep.1) % 2 == 1) <;>
    simp [sgn, Poly10.eval_neg]

private lemma computeOrbitPolyBin_eval (rep : Fin 512) (q : ℝ) :
    ∀ d lo : ℕ, lo + 2 ^ d ≤ 512 →
      (computeOrbitPolyBin rep.1 lo d).eval q =
        ∑ x ∈ Finset.univ.filter (fun x : Fin 512 => lo ≤ x.1 ∧ x.1 < lo + 2 ^ d),
          sgn (b3x3Gate (boolFnOfMask x)) * chi (finsetOfMask rep) (boolFnOfMask x) *
            ∏ i ∈ (finsetOfMask rep)ᶜ, if boolFnOfMask x i then 1 - q else q := by
  intro d
  induction d with
  | zero =>
    intro lo hle
    let xlo : Fin 512 := ⟨lo, by omega⟩
    have hfilt : (Finset.univ.filter fun x : Fin 512 => lo ≤ x.1 ∧ x.1 < lo + 2 ^ 0) = {xlo} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        xlo, Fin.ext_iff, pow_zero]
      omega
    rw [hfilt, Finset.sum_singleton, computeOrbitPolyBin]
    exact termPoly_eval rep xlo q
  | succ d ih =>
    intro lo hle
    have hpow : lo + 2 ^ (d + 1) = (lo + 2 ^ d) + 2 ^ d := by ring
    have hunion :
        (Finset.univ.filter fun x : Fin 512 => lo ≤ x.1 ∧ x.1 < lo + 2 ^ (d + 1)) =
        (Finset.univ.filter fun x : Fin 512 => lo ≤ x.1 ∧ x.1 < lo + 2 ^ d) ∪
        (Finset.univ.filter fun x : Fin 512 => lo + 2 ^ d ≤ x.1 ∧ x.1 < (lo + 2 ^ d) + 2 ^ d) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hdisj : Disjoint
        (Finset.univ.filter fun x : Fin 512 => lo ≤ x.1 ∧ x.1 < lo + 2 ^ d)
        (Finset.univ.filter fun x : Fin 512 => lo + 2 ^ d ≤ x.1 ∧ x.1 < (lo + 2 ^ d) + 2 ^ d) := by
      refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
      have hx1 := (Finset.mem_filter.mp h1).2
      have hx2 := (Finset.mem_filter.mp h2).2
      omega
    have hle2 : lo + 2 ^ d + 2 ^ d ≤ 512 := by rw [← hpow]; exact hle
    have hle1 : lo + 2 ^ d ≤ 512 := le_trans (Nat.le_add_right _ _) hle2
    rw [computeOrbitPolyBin, Poly10.eval_add, hunion, Finset.sum_union hdisj,
      ih lo hle1, ih (lo + 2 ^ d) hle2]

private lemma qPolyEval_b3x3_rep (o : Fin 26) (q : ℝ) :
    qPolyEval b3x3Gate (repFinset o) q = (certOrbitPoly o.1).eval q := by
  rw [← all_26_orbits_poly_eq o]
  have h512 := computeOrbitPolyBin_eval (repMaskFin o) q 9 0 (by norm_num)
  have huniv : (Finset.univ.filter fun x : Fin 512 => 0 ≤ x.1 ∧ x.1 < 0 + 2 ^ 9) = Finset.univ := by
    ext x
    have h512n : 0 + 2 ^ 9 = 512 := by norm_num
    rw [h512n]
    simp
  rw [huniv] at h512
  have hval : (repMaskFin o).1 = repMaskNat o.1 := rfl
  rw [hval] at h512
  rw [h512, repFinset, qPolyEval_eq_bernoulli_sum]
  exact (Fintype.sum_equiv boolMaskEquiv _ _ fun _ => rfl).symm

private lemma b3x3_orbit_sum (q : ℝ) (F : ℝ → ℕ → ℝ) :
    ∑ T : Finset (Fin 9), F (qPolyEval b3x3Gate T q) T.card =
      ∑ o : Fin 26, (orbitMultNat o.1 : ℝ) * F ((certOrbitPoly o.1).eval q) (orbitDegNat o.1) := by
  rw [← Fintype.sum_equiv maskEquiv _ _ (fun _ => rfl)]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := orbitOf) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun o _ => ?_
  have hconst : ∀ m ∈ Finset.univ.filter (fun m : Fin 512 => orbitOf m = o),
      F (qPolyEval b3x3Gate (maskEquiv m) q) (maskEquiv m).card =
        F ((certOrbitPoly o.1).eval q) (orbitDegNat o.1) := fun m hm => by
    have hmo : orbitOf m = o := (Finset.mem_filter.mp hm).2
    change F (qPolyEval b3x3Gate (finsetOfMask m) q) (finsetOfMask m).card = _
    rw [finsetOfMask_eq_map_rep m, hmo,
      qPolyEval_symm b3x3Gate (gridEquiv (symOf m)) (b3x3Gate_symm (symOf m)),
      qPolyEval_b3x3_rep o q, Finset.card_map, repFinset_card o]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_orbit_fiber o, nsmul_eq_mul]

private def qOutB3x3 (q : ℝ) : ℝ :=
  6 * q ^ 3 + 9 * q ^ 4 - 45 * q ^ 5 + 48 * q ^ 6 - 18 * q ^ 7 + q ^ 9

private lemma b3x3_qOut_eq (q : ℝ) :
    (1 + qPolyEval b3x3Gate ∅ q) / 2 = qOutB3x3 q := by
  have h0 : (∅ : Finset (Fin 9)) = repFinset 0 := by decide
  rw [h0, qPolyEval_b3x3_rep 0 q]
  simp only [certOrbitPoly, Poly10.eval, qOutB3x3]
  norm_num
  ring

private lemma b3x3_Istd_eq (q : ℝ) :
    (∑ T : Finset (Fin 9), (T.card : ℝ) *
      ((q * (1 - q)) ^ T.card * qPolyEval b3x3Gate T q ^ 2)) =
    ∑ o : Fin 26, (orbitMultNat o.1 : ℝ) * (orbitDegNat o.1 : ℝ) *
      ((q * (1 - q)) ^ orbitDegNat o.1 * (certOrbitPoly o.1).eval q ^ 2) := by
  have h := b3x3_orbit_sum q (fun val k => (k : ℝ) * ((q * (1 - q)) ^ k * val ^ 2))
  rw [h]
  refine Finset.sum_congr rfl fun o _ => by ring

private lemma b3x3_Hq_eq (q : ℝ) :
    (∑ T : Finset (Fin 9), if T ≠ ∅ then
      negMulLog ((q * (1 - q)) ^ T.card * qPolyEval b3x3Gate T q ^ 2) else 0) =
    ∑ o : Fin 26, if o.1 ≠ 0 then
      (orbitMultNat o.1 : ℝ) *
        negMulLog ((q * (1 - q)) ^ orbitDegNat o.1 * (certOrbitPoly o.1).eval q ^ 2) else 0 := by
  have hne_iff : ∀ T : Finset (Fin 9), (T ≠ ∅) ↔ (T.card ≠ 0) := fun T =>
    by rw [ne_eq, ne_eq, Finset.card_eq_zero]
  simp_rw [hne_iff]
  have h := b3x3_orbit_sum q (fun val k => if k ≠ 0 then negMulLog ((q * (1 - q)) ^ k * val ^ 2) else 0)
  rw [h]
  refine Finset.sum_congr rfl fun o _ => ?_
  have hdeg : (orbitDegNat o.1 ≠ 0) ↔ (o.1 ≠ 0) := by fin_cases o <;> decide
  simp [hdeg]

/-! ## Section 4: Analytic Inequalities (`qOutB3x3` Monotonicity, `negMulLog` Concavity, `atanh` Bounds) -/

private lemma qOutB3x3_monotoneOn : MonotoneOn qOutB3x3 (Set.Icc (0 : ℝ) 1) := by
  have hderiv : ∀ x : ℝ, HasDerivAt qOutB3x3
      (9 * x ^ 2 * (1 - x) ^ 2 * ((x ^ 2 + x - 1) ^ 2 + 10 * x * (1 - x) + 1)) x := fun x => by
    unfold qOutB3x3
    have h1 := (((((((hasDerivAt_pow 3 x).const_mul 6).add
      ((hasDerivAt_pow 4 x).const_mul 9)).sub
      ((hasDerivAt_pow 5 x).const_mul 45)).add
      ((hasDerivAt_pow 6 x).const_mul 48)).sub
      ((hasDerivAt_pow 7 x).const_mul 18)).add
      (hasDerivAt_pow 9 x))
    have heq : 6 * (↑3 * x ^ (3 - 1)) + 9 * (↑4 * x ^ (4 - 1)) - 45 * (↑5 * x ^ (5 - 1)) +
        48 * (↑6 * x ^ (6 - 1)) - 18 * (↑7 * x ^ (7 - 1)) + ↑9 * x ^ (9 - 1) =
        9 * x ^ 2 * (1 - x) ^ 2 * ((x ^ 2 + x - 1) ^ 2 + 10 * x * (1 - x) + 1) := by
      norm_num; ring
    rw [← heq]
    exact h1
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
    (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  have hxi := interior_subset hx
  rw [(hderiv x).deriv]
  have hx0 : 0 ≤ x := hxi.1
  have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hxi.2
  positivity

private lemma negMulLog_min_le {a w b : ℝ} (ha : 0 ≤ a) (haw : a ≤ w) (hwb : w ≤ b) :
    min (negMulLog a) (negMulLog b) ≤ negMulLog w := by
  by_cases hab : a = b
  · have hwa : w = a := le_antisymm (hab ▸ hwb) haw
    subst hwa
    exact min_le_left _ _
  · have hlt : a < b := lt_of_le_of_ne (le_trans haw hwb) hab
    have hba : 0 < b - a := sub_pos.mpr hlt
    let u : ℝ := (b - w) / (b - a)
    let v : ℝ := (w - a) / (b - a)
    have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hwb) hba.le
    have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr haw) hba.le
    have huv : u + v = 1 := by dsimp [u, v]; field_simp [hba.ne']; ring
    have hcomb : u • a + v • b = w := by
      simp only [smul_eq_mul, u, v]; field_simp [hba.ne']; ring
    have hconc := Real.concaveOn_negMulLog.2 ha (le_trans ha hlt.le) hu hv huv
    rw [hcomb] at hconc
    simp only [smul_eq_mul] at hconc
    have hmin : min (negMulLog a) (negMulLog b) ≤ u * negMulLog a + v * negMulLog b := by
      calc min (negMulLog a) (negMulLog b)
          = (u + v) * min (negMulLog a) (negMulLog b) := by rw [huv, one_mul]
        _ = u * min (negMulLog a) (negMulLog b) + v * min (negMulLog a) (negMulLog b) := by ring
        _ ≤ u * negMulLog a + v * negMulLog b :=
            add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hu)
              (mul_le_mul_of_nonneg_left (min_le_right _ _) hv)
    exact le_trans hmin hconc

private noncomputable def atanhSum (K : ℕ) (t : ℝ) : ℝ :=
  2 * ∑ j ∈ Finset.range K, t ^ (2 * j + 1) / (2 * j + 1 : ℝ)

private lemma hasDerivAt_atanhSum (K : ℕ) (t : ℝ) :
    HasDerivAt (atanhSum K) (2 * ∑ j ∈ Finset.range K, (t ^ 2) ^ j) t := by
  unfold atanhSum
  have hterm : ∀ j ∈ Finset.range K,
      HasDerivAt (fun x : ℝ => x ^ (2 * j + 1) / (2 * j + 1 : ℝ)) ((t ^ 2) ^ j) t := fun j _ => by
    have hpos : (2 * j + 1 : ℝ) ≠ 0 := by positivity
    have h1 := (hasDerivAt_pow (2 * j + 1) t).div_const (2 * j + 1 : ℝ)
    have heq : (↑(2 * j + 1) * t ^ (2 * j + 1 - 1)) / (2 * j + 1 : ℝ) = (t ^ 2) ^ j := by
      have hsub : 2 * j + 1 - 1 = 2 * j := Nat.add_sub_cancel _ 1
      rw [hsub, pow_mul]
      push_cast
      field_simp [hpos]
    rw [← heq]
    exact h1
  simpa using (HasDerivAt.sum hterm).const_mul 2

private lemma hasDerivAt_log_atanh {t : ℝ} (ht0 : -1 < t) (ht1 : t < 1) :
    HasDerivAt (fun x : ℝ => log ((1 + x) / (1 - x))) (2 / (1 - t ^ 2)) t := by
  have hp : 1 + t ≠ 0 := by linarith
  have hm : 1 - t ≠ 0 := by linarith
  have h1t2 : 1 - t ^ 2 ≠ 0 := by nlinarith
  have hd1 : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
  have hd2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  have hq : HasDerivAt (fun x : ℝ => (1 + x) / (1 - x)) (2 / (1 - t) ^ 2) t := by
    have h1 := hd1.div hd2 hm
    have heq : (1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2 = 2 / (1 - t) ^ 2 := by ring
    rw [← heq]; exact h1
  have hne : (1 + t) / (1 - t) ≠ 0 := div_ne_zero hp hm
  have hlog := hq.log hne
  have heq : (2 / (1 - t) ^ 2) / ((1 + t) / (1 - t)) = 2 / (1 - t ^ 2) := by
    field_simp [hp, hm, h1t2]; ring
  rw [← heq]; exact hlog

private lemma atanhSum_le_log (K : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    atanhSum K t ≤ log ((1 + t) / (1 - t)) := by
  let f : ℝ → ℝ := fun x => log ((1 + x) / (1 - x)) - atanhSum K x
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt f (2 * (x ^ 2) ^ K / (1 - x ^ 2)) x := fun x hx => by
    have hx0 : -1 < x := by linarith [hx.1]
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 ht1
    have h1x2 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1]
    have h1 := (hasDerivAt_log_atanh hx0 hx1).sub (hasDerivAt_atanhSum K x)
    have hgeom : (∑ j ∈ Finset.range K, (x ^ 2) ^ j) * (1 - x ^ 2) = 1 - (x ^ 2) ^ K := by
      have := geom_sum_mul (x ^ 2) K
      linarith
    have heq : 2 / (1 - x ^ 2) - 2 * ∑ j ∈ Finset.range K, (x ^ 2) ^ j =
        2 * (x ^ 2) ^ K / (1 - x ^ 2) := by
      rw [eq_div_iff h1x2, sub_mul, div_mul_cancel₀ _ h1x2, mul_assoc, hgeom]
      ring
    rw [← heq]; exact h1
  have hmono : MonotoneOn f (Set.Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx => by
        have hxi := interior_subset hx
        rw [(hderiv x hxi).deriv]
        have hx1 : x < 1 := lt_of_le_of_lt hxi.2 ht1
        have hden : 0 < 1 - x ^ 2 := by nlinarith [hxi.1]
        positivity
  have h0 : f 0 = 0 := by simp [f, atanhSum]
  have hle := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  rw [h0] at hle
  dsimp [f] at hle
  linarith

private lemma log_le_atanhSum_add (K : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht3 : t ≤ 1 / 3) :
    log ((1 + t) / (1 - t)) ≤
      atanhSum K t + (9 / 4 : ℝ) * t ^ (2 * K + 1) / (2 * K + 1 : ℝ) := by
  let g : ℝ → ℝ := fun x =>
    atanhSum K x + (9 / 4 : ℝ) * x ^ (2 * K + 1) / (2 * K + 1 : ℝ) - log ((1 + x) / (1 - x))
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt g ((9 / 4 - 2 / (1 - x ^ 2)) * (x ^ 2) ^ K) x := fun x hx => by
    have hx0 : -1 < x := by linarith [hx.1]
    have hx1 : x < 1 := by linarith [hx.2]
    have h1x2 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1]
    have hrem : HasDerivAt (fun y : ℝ => (9 / 4 : ℝ) * y ^ (2 * K + 1) / (2 * K + 1 : ℝ))
        ((9 / 4 : ℝ) * (x ^ 2) ^ K) x := by
      have hpos : (2 * K + 1 : ℝ) ≠ 0 := by positivity
      have h1 := ((hasDerivAt_pow (2 * K + 1) x).const_mul (9 / 4 : ℝ)).div_const (2 * K + 1 : ℝ)
      have heq : (9 / 4 : ℝ) * (↑(2 * K + 1) * x ^ (2 * K + 1 - 1)) / (2 * K + 1 : ℝ) =
          (9 / 4 : ℝ) * (x ^ 2) ^ K := by
        have hsub : 2 * K + 1 - 1 = 2 * K := Nat.add_sub_cancel _ 1
        rw [hsub, pow_mul]
        push_cast
        field_simp [hpos]
      rw [← heq]; exact h1
    have h1 := ((hasDerivAt_atanhSum K x).add hrem).sub (hasDerivAt_log_atanh hx0 hx1)
    have hgeom : (∑ j ∈ Finset.range K, (x ^ 2) ^ j) * (1 - x ^ 2) = 1 - (x ^ 2) ^ K := by
      have := geom_sum_mul (x ^ 2) K
      linarith
    have heq : 2 * ∑ j ∈ Finset.range K, (x ^ 2) ^ j + (9 / 4 : ℝ) * (x ^ 2) ^ K -
        2 / (1 - x ^ 2) = (9 / 4 - 2 / (1 - x ^ 2)) * (x ^ 2) ^ K := by
      have h1x2_pos : 1 - x ^ 2 ≠ 0 := h1x2
      have hmul : (2 * ∑ j ∈ Finset.range K, (x ^ 2) ^ j + (9 / 4 : ℝ) * (x ^ 2) ^ K -
          2 / (1 - x ^ 2)) * (1 - x ^ 2) =
          ((9 / 4 - 2 / (1 - x ^ 2)) * (x ^ 2) ^ K) * (1 - x ^ 2) := by
        rw [sub_mul, add_mul, mul_assoc (2 : ℝ), hgeom, div_mul_cancel₀ _ h1x2_pos,
          mul_right_comm ((9 / 4 : ℝ) - _), sub_mul, div_mul_cancel₀ _ h1x2_pos]
        ring
      exact mul_right_cancel₀ h1x2_pos hmul
    rw [← heq]; exact h1
  have hmono : MonotoneOn g (Set.Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx => by
        have hxi := interior_subset hx
        rw [(hderiv x hxi).deriv]
        have hx3 : x ≤ 1 / 3 := le_trans hxi.2 ht3
        have hden : 8 / 9 ≤ 1 - x ^ 2 := by nlinarith [hxi.1]
        have hpos : 0 < 1 - x ^ 2 := by linarith
        have hfrac : 2 / (1 - x ^ 2) ≤ 9 / 4 := by
          rw [div_le_iff₀ hpos]
          linarith
        exact mul_nonneg (sub_nonneg.mpr hfrac) (by positivity)
  have h0 : g 0 = 0 := by simp [g, atanhSum]
  have hle := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  rw [h0] at hle
  dsimp [g] at hle
  linarith

private lemma atanhSum_mono (K : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    atanhSum K a ≤ atanhSum K b := by
  unfold atanhSum
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by norm_num)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ ha hab _) (by positivity)

/-! ## Section 5: Sound Pure-`Nat` Fixed-Point Interval Arithmetic (`S = 10^13`, `K = 9`) -/

private def S : ℕ := 10000000000000
private abbrev SR : ℝ := (S : ℝ)

private lemma S_pos : 0 < S := by decide
private lemma SR_pos : (0 : ℝ) < SR := by exact_mod_cast S_pos

private def mulLo (a b : ℕ) : ℕ := (a * b) / S
private def mulHi (a b : ℕ) : ℕ := (a * b + S - 1) / S
private def divLo (a b : ℕ) : ℕ := (a * S) / b
private def divHi (a b : ℕ) : ℕ := (a * S + b - 1) / b

private lemma mulLo_sound (a b : ℕ) :
    (mulLo a b : ℝ) / SR ≤ ((a : ℝ) / SR) * ((b : ℝ) / SR) := by
  have hle : ((mulLo a b : ℕ) : ℝ) * SR ≤ (a : ℝ) * (b : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (a * b) S
  have hS := SR_pos
  rw [div_mul_div_comm, div_le_div_iff₀ hS (mul_pos hS hS)]
  nlinarith

private lemma max_div_nonneg {a b c : ℝ} (hc : 0 ≤ c) :
    max a b / c = max (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hc)]
  · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hc)]

private lemma min_div_nonneg {a b c : ℝ} (hc : 0 ≤ c) :
    min a b / c = min (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hc)]
  · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hc)]

private lemma nat_ceil_div_mul_ge {n d : ℕ} (hd : 0 < d) :
    n ≤ ((n + d - 1) / d) * d := by
  have h1 := Nat.div_add_mod (n + d - 1) d
  have h2 := Nat.mod_lt (n + d - 1) hd
  rw [mul_comm] at h1
  omega

private lemma mulHi_sound (a b : ℕ) :
    ((a : ℝ) / SR) * ((b : ℝ) / SR) ≤ (mulHi a b : ℝ) / SR := by
  have hnat : a * b ≤ mulHi a b * S := nat_ceil_div_mul_ge S_pos
  have hle : (a : ℝ) * (b : ℝ) ≤ (mulHi a b : ℝ) * SR := by exact_mod_cast hnat
  have hS := SR_pos
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hS hS) hS]
  nlinarith

private lemma divLo_sound (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (divLo a b : ℝ) / SR ≤ (a : ℝ) / (b : ℝ) := by
  have hle : (divLo a b : ℝ) * (b : ℝ) ≤ (a : ℝ) * SR := by
    exact_mod_cast Nat.div_mul_le_self (a * S) b
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_div_iff₀ SR_pos hbR]
  exact hle

private lemma divLo_ratio_sound (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (divLo a b : ℝ) / SR ≤ ((a : ℝ) / SR) / ((b : ℝ) / SR) := by
  rw [div_div_div_cancel_right₀ SR_pos.ne']
  exact divLo_sound a hb

private lemma divHi_sound (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (divHi a b : ℝ) / SR := by
  have hnat : a * S ≤ divHi a b * b := nat_ceil_div_mul_ge hb
  have hle : (a : ℝ) * SR ≤ (divHi a b : ℝ) * (b : ℝ) := by exact_mod_cast hnat
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_div_iff₀ hbR SR_pos]
  exact hle

private def powLo (a : ℕ) : ℕ → ℕ
  | 0 => S
  | k + 1 => mulLo (powLo a k) a

private def powHi (a : ℕ) : ℕ → ℕ
  | 0 => S
  | k + 1 => mulHi (powHi a k) a

private lemma powLo_sound (a : ℕ) (k : ℕ) :
    (powLo a k : ℝ) / SR ≤ ((a : ℝ) / SR) ^ k := by
  induction k with
  | zero => simp [powLo, div_self SR_pos.ne']
  | succ k ih =>
    rw [powLo, pow_succ]
    exact le_trans (mulLo_sound _ _) (mul_le_mul_of_nonneg_right ih (by positivity))

private lemma powHi_sound (a : ℕ) (k : ℕ) :
    ((a : ℝ) / SR) ^ k ≤ (powHi a k : ℝ) / SR := by
  induction k with
  | zero => simp [powHi, div_self SR_pos.ne']
  | succ k ih =>
    rw [powHi, pow_succ]
    exact le_trans (mul_le_mul_of_nonneg_right ih (by positivity)) (mulHi_sound _ _)

private def atanhLoRec (t t2 : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, t)
  | j + 1 =>
    let r := atanhLoRec t t2 j
    (r.1 + (2 * r.2) / (2 * j + 1), mulLo r.2 t2)

private def atanhHiRec (t t2 : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, t)
  | j + 1 =>
    let r := atanhHiRec t t2 j
    (r.1 + (2 * r.2 + 2 * j) / (2 * j + 1), mulHi r.2 t2)

private lemma atanhLoRec_sound (t : ℕ) (j : ℕ) :
    ((atanhLoRec t (mulLo t t) j).1 : ℝ) / SR ≤ atanhSum j ((t : ℝ) / SR) ∧
    ((atanhLoRec t (mulLo t t) j).2 : ℝ) / SR ≤ ((t : ℝ) / SR) ^ (2 * j + 1) := by
  induction j with
  | zero => simp [atanhLoRec, atanhSum]
  | succ j ih =>
    dsimp only [atanhLoRec]
    have hdiv : (((2 * (atanhLoRec t (mulLo t t) j).2) / (2 * j + 1) : ℕ) : ℝ) / SR ≤
        2 * (((t : ℝ) / SR) ^ (2 * j + 1) / (2 * j + 1 : ℝ)) := by
      have h1 : (((2 * (atanhLoRec t (mulLo t t) j).2) / (2 * j + 1) : ℕ) : ℝ) *
          (2 * j + 1 : ℝ) ≤ (2 : ℝ) * ((atanhLoRec t (mulLo t t) j).2 : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (2 * (atanhLoRec t (mulLo t t) j).2) (2 * j + 1)
      have hpos : (0 : ℝ) < (2 * j + 1 : ℝ) := by positivity
      have h2 : (((2 * (atanhLoRec t (mulLo t t) j).2) / (2 * j + 1) : ℕ) : ℝ) / SR ≤
          2 * (((atanhLoRec t (mulLo t t) j).2 : ℝ) / SR) / (2 * j + 1 : ℝ) := by
        rw [div_le_div_iff₀ SR_pos hpos]
        have : (((2 * (atanhLoRec t (mulLo t t) j).2) / (2 * j + 1) : ℕ) : ℝ) * (2 * j + 1 : ℝ) ≤
            2 * ((atanhLoRec t (mulLo t t) j).2 : ℝ) := h1
        have hcancel : 2 * (((atanhLoRec t (mulLo t t) j).2 : ℝ) / SR) * SR =
            2 * ((atanhLoRec t (mulLo t t) j).2 : ℝ) := by field_simp [SR_pos.ne']
        linarith
      calc (((2 * (atanhLoRec t (mulLo t t) j).2) / (2 * j + 1) : ℕ) : ℝ) / SR
          ≤ 2 * (((atanhLoRec t (mulLo t t) j).2 : ℝ) / SR) / (2 * j + 1 : ℝ) := h2
        _ ≤ 2 * (((t : ℝ) / SR) ^ (2 * j + 1)) / (2 * j + 1 : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ih.2 (by norm_num)) hpos.le
        _ = 2 * (((t : ℝ) / SR) ^ (2 * j + 1) / (2 * j + 1 : ℝ)) := by ring
    constructor
    · rw [Nat.cast_add, add_div, atanhSum, Finset.sum_range_succ, mul_add]
      exact add_le_add ih.1 hdiv
    · have ht2 : (mulLo t t : ℝ) / SR ≤ ((t : ℝ) / SR) ^ 2 := by
        simpa [sq] using mulLo_sound t t
      calc (mulLo (atanhLoRec t (mulLo t t) j).2 (mulLo t t) : ℝ) / SR
          ≤ (((atanhLoRec t (mulLo t t) j).2 : ℝ) / SR) * ((mulLo t t : ℝ) / SR) :=
            mulLo_sound _ _
        _ ≤ ((t : ℝ) / SR) ^ (2 * j + 1) * ((t : ℝ) / SR) ^ 2 :=
            mul_le_mul ih.2 ht2 (by positivity) (by positivity)
        _ = ((t : ℝ) / SR) ^ (2 * (j + 1) + 1) := by rw [← pow_add]; congr 1

private lemma atanhHiRec_sound (t : ℕ) (j : ℕ) :
    atanhSum j ((t : ℝ) / SR) ≤ ((atanhHiRec t (mulHi t t) j).1 : ℝ) / SR ∧
    ((t : ℝ) / SR) ^ (2 * j + 1) ≤ ((atanhHiRec t (mulHi t t) j).2 : ℝ) / SR := by
  induction j with
  | zero => simp [atanhHiRec, atanhSum]
  | succ j ih =>
    dsimp only [atanhHiRec]
    have hdiv : 2 * (((t : ℝ) / SR) ^ (2 * j + 1) / (2 * j + 1 : ℝ)) ≤
        (((2 * (atanhHiRec t (mulHi t t) j).2 + 2 * j) / (2 * j + 1) : ℕ) : ℝ) / SR := by
      have hnat : 2 * (atanhHiRec t (mulHi t t) j).2 ≤
          ((2 * (atanhHiRec t (mulHi t t) j).2 + 2 * j) / (2 * j + 1)) * (2 * j + 1) := by
        simpa [Nat.add_sub_cancel] using
          nat_ceil_div_mul_ge (n := 2 * (atanhHiRec t (mulHi t t) j).2) (d := 2 * j + 1) (by omega)
      have h1 : (2 : ℝ) * ((atanhHiRec t (mulHi t t) j).2 : ℝ) ≤
          (((2 * (atanhHiRec t (mulHi t t) j).2 + 2 * j) / (2 * j + 1) : ℕ) : ℝ) *
            (2 * j + 1 : ℝ) := by exact_mod_cast hnat
      have hpos : (0 : ℝ) < (2 * j + 1 : ℝ) := by positivity
      calc 2 * (((t : ℝ) / SR) ^ (2 * j + 1) / (2 * j + 1 : ℝ))
          = 2 * ((t : ℝ) / SR) ^ (2 * j + 1) / (2 * j + 1 : ℝ) := by ring
        _ ≤ 2 * (((atanhHiRec t (mulHi t t) j).2 : ℝ) / SR) / (2 * j + 1 : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ih.2 (by norm_num)) hpos.le
        _ ≤ (((2 * (atanhHiRec t (mulHi t t) j).2 + 2 * j) / (2 * j + 1) : ℕ) : ℝ) / SR := by
            rw [div_le_div_iff₀ hpos SR_pos]
            have hcancel : 2 * (((atanhHiRec t (mulHi t t) j).2 : ℝ) / SR) * SR =
                2 * ((atanhHiRec t (mulHi t t) j).2 : ℝ) := by field_simp [SR_pos.ne']
            linarith
    constructor
    · rw [Nat.cast_add, add_div, atanhSum, Finset.sum_range_succ, mul_add]
      exact add_le_add ih.1 hdiv
    · have ht2 : ((t : ℝ) / SR) ^ 2 ≤ (mulHi t t : ℝ) / SR := by
        simpa [sq] using mulHi_sound t t
      calc ((t : ℝ) / SR) ^ (2 * (j + 1) + 1)
          = ((t : ℝ) / SR) ^ (2 * j + 1) * ((t : ℝ) / SR) ^ 2 := by rw [← pow_add]; congr 1
        _ ≤ (((atanhHiRec t (mulHi t t) j).2 : ℝ) / SR) * ((mulHi t t : ℝ) / SR) :=
            mul_le_mul ih.2 ht2 (by positivity) (by positivity)
        _ ≤ (mulHi (atanhHiRec t (mulHi t t) j).2 (mulHi t t) : ℝ) / SR :=
            mulHi_sound _ _

private def atanhLo (t : ℕ) : ℕ := (atanhLoRec t (mulLo t t) 9).1

private def atanhHi (t : ℕ) : ℕ :=
  let r := atanhHiRec t (mulHi t t) 9
  r.1 + (9 * r.2 + 75) / 76

private lemma atanhLo_sound (t : ℕ) :
    (atanhLo t : ℝ) / SR ≤ atanhSum 9 ((t : ℝ) / SR) :=
  (atanhLoRec_sound t 9).1

private lemma atanhHi_sound (t : ℕ) :
    atanhSum 9 ((t : ℝ) / SR) + (9 / 4 : ℝ) * ((t : ℝ) / SR) ^ 19 / 19 ≤
      (atanhHi t : ℝ) / SR := by
  dsimp [atanhHi]
  have hr := atanhHiRec_sound t 9
  rcases hdef : atanhHiRec t (mulHi t t) 9 with ⟨a1, a2⟩
  rw [hdef] at hr
  dsimp only at hr ⊢
  rw [Nat.cast_add, add_div]
  refine add_le_add hr.1 ?_
  have hnat : 9 * a2 ≤ ((9 * a2 + 75) / 76) * 76 :=
    nat_ceil_div_mul_ge (n := 9 * a2) (d := 76) (by omega)
  have h1 : (9 : ℝ) * (a2 : ℝ) ≤ (((9 * a2 + 75) / 76 : ℕ) : ℝ) * 76 := by exact_mod_cast hnat
  have h2 : ((t : ℝ) / SR) ^ 19 ≤ (a2 : ℝ) / SR := hr.2
  have hcancel : (a2 : ℝ) / SR * SR = (a2 : ℝ) := div_mul_cancel₀ _ SR_pos.ne'
  rw [le_div_iff₀ SR_pos]
  nlinarith [SR_pos]

private def log2Lo : ℕ := 6931471804588
private def log2Hi : ℕ := 6931471805619

private lemma log2Lo_eq : atanhLo (S / 3) = log2Lo := by decide
private lemma log2Hi_eq : atanhHi ((S + 2) / 3) = log2Hi := by decide

private lemma log2Lo_sound : (log2Lo : ℝ) / SR ≤ log 2 := by
  rw [← log2Lo_eq]
  have h1 : ((S / 3 : ℕ) : ℝ) / SR ≤ 1 / 3 := by
    have hnat : (S / 3) * 3 ≤ S := Nat.div_mul_le_self S 3
    have hR : ((S / 3 : ℕ) : ℝ) * 3 ≤ SR := by exact_mod_cast hnat
    rw [div_le_div_iff₀ SR_pos (by norm_num)]
    linarith
  have h2 : log 2 = log ((1 + (1 / 3 : ℝ)) / (1 - (1 / 3 : ℝ))) := by norm_num
  rw [h2]
  exact le_trans (atanhLo_sound _)
    (le_trans (atanhSum_mono 9 (by positivity) h1) (atanhSum_le_log 9 (by norm_num) (by norm_num)))

private lemma log2Hi_sound : log 2 ≤ (log2Hi : ℝ) / SR := by
  rw [← log2Hi_eq]
  have h1 : (1 / 3 : ℝ) ≤ (((S + 2) / 3 : ℕ) : ℝ) / SR := by
    have hnat : S ≤ ((S + 2) / 3) * 3 := by decide
    have hR : SR ≤ (((S + 2) / 3 : ℕ) : ℝ) * 3 := by exact_mod_cast hnat
    rw [div_le_div_iff₀ (by norm_num) SR_pos]
    linarith
  have h2 : log 2 = log ((1 + (1 / 3 : ℝ)) / (1 - (1 / 3 : ℝ))) := by norm_num
  rw [h2]
  have hstep1 := log_le_atanhSum_add 9 (by norm_num : (0 : ℝ) ≤ 1 / 3) le_rfl
  have hstep2 : atanhSum 9 (1 / 3 : ℝ) + (9 / 4 : ℝ) * (1 / 3 : ℝ) ^ (2 * 9 + 1) / (2 * 9 + 1 : ℝ) ≤
      atanhSum 9 ((((S + 2) / 3 : ℕ) : ℝ) / SR) +
        (9 / 4 : ℝ) * ((((S + 2) / 3 : ℕ) : ℝ) / SR) ^ 19 / 19 := by
    refine add_le_add (atanhSum_mono 9 (by norm_num) h1) ?_
    have hp : (1 / 3 : ℝ) ^ 19 ≤ ((((S + 2) / 3 : ℕ) : ℝ) / SR) ^ 19 :=
      pow_le_pow_left₀ (by norm_num) h1 19
    norm_num
    linarith
  exact le_trans hstep1 (le_trans hstep2 (atanhHi_sound _))

private def findShift : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, b, m => (m, b)
  | fuel + 1, a, b, m => if 2 * b ≤ a then findShift fuel a (2 * b) (m + 1) else (m, b)

private lemma findShift_sound (fuel a b0 b m : ℕ) (hb : b = b0 * 2 ^ m) (hle : b ≤ a) :
    (findShift fuel a b m).2 = b0 * 2 ^ (findShift fuel a b m).1 ∧
    (findShift fuel a b m).2 ≤ a := by
  induction fuel generalizing b m with
  | zero => exact ⟨hb, hle⟩
  | succ fuel ih =>
    dsimp only [findShift]
    split_ifs with h
    · exact ih (2 * b) (m + 1) (by rw [hb, pow_succ]; ring) h
    · exact ⟨hb, hle⟩

private def logRatioLo (a b : ℕ) : ℕ :=
  let r := findShift 60 a b 0
  let t := divLo (a - r.2) (a + r.2)
  r.1 * log2Lo + atanhLo t

private lemma logRatioLo_sound {a b : ℕ} (hb : 0 < b) (hba : b ≤ a) :
    (logRatioLo a b : ℝ) / SR ≤ log ((a : ℝ) / (b : ℝ)) := by
  dsimp [logRatioLo]
  have hfs := findShift_sound 60 a b b 0 (by simp) hba
  rcases hdef : findShift 60 a b 0 with ⟨m, b2⟩
  rw [hdef] at hfs
  dsimp only at hfs ⊢
  have hb2_pos : 0 < b2 := by rw [hfs.1]; positivity
  have hb2R : (0 : ℝ) < (b2 : ℝ) := by exact_mod_cast hb2_pos
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (lt_of_lt_of_le hb hba)
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hsub : ((a - b2 : ℕ) : ℝ) = (a : ℝ) - (b2 : ℝ) := Nat.cast_sub hfs.2
  have hadd : ((a + b2 : ℕ) : ℝ) = (a : ℝ) + (b2 : ℝ) := Nat.cast_add a b2
  let tR : ℝ := ((a : ℝ) - (b2 : ℝ)) / ((a : ℝ) + (b2 : ℝ))
  have htR0 : 0 ≤ tR := by
    dsimp [tR]
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hfs.2)) (by positivity)
  have htR1 : tR < 1 := by
    dsimp [tR]
    rw [div_lt_one (by positivity)]
    linarith
  have ht_le : (divLo (a - b2) (a + b2) : ℝ) / SR ≤ tR := by
    have h1 := divLo_sound (a - b2) (b := a + b2) (Nat.add_pos_right a hb2_pos)
    rw [hsub, hadd] at h1
    exact h1
  have hratio : (1 + tR) / (1 - tR) = (a : ℝ) / (b2 : ℝ) := by
    dsimp [tR]
    have hden : (a : ℝ) + (b2 : ℝ) ≠ 0 := by positivity
    field_simp [hden, hb2R.ne']
    ring
  have hterm1 : ((m * log2Lo : ℕ) : ℝ) / SR ≤ (m : ℝ) * log 2 := by
    rw [Nat.cast_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left log2Lo_sound (Nat.cast_nonneg m)
  have hterm2 : (atanhLo (divLo (a - b2) (a + b2)) : ℝ) / SR ≤ log ((a : ℝ) / (b2 : ℝ)) := by
    rw [← hratio]
    exact le_trans (atanhLo_sound _)
      (le_trans (atanhSum_mono 9 (by positivity) ht_le) (atanhSum_le_log 9 htR0 htR1))
  have hdecomp : log ((a : ℝ) / (b : ℝ)) = (m : ℝ) * log 2 + log ((a : ℝ) / (b2 : ℝ)) := by
    have hb2_eq : (b2 : ℝ) = (b : ℝ) * (2 : ℝ) ^ m := by exact_mod_cast hfs.1
    have hmul : (a : ℝ) / (b : ℝ) = (2 : ℝ) ^ m * ((a : ℝ) / (b2 : ℝ)) := by
      rw [hb2_eq]
      field_simp [hbR.ne', (pow_pos (by norm_num : (0 : ℝ) < 2) m).ne']
    rw [hmul, log_mul (pow_pos (by norm_num) m).ne' (div_pos haR hb2R).ne', log_pow]
  rw [Nat.cast_add, add_div, hdecomp]
  exact add_le_add hterm1 hterm2

private def logInvHi (v : ℕ) : ℕ := atanhHi (divHi (S - v) (S + v))

private lemma logInvHi_sound {v : ℕ} (hv0 : 0 < v) (hvS : v ≤ S) (h2v : S < 2 * v) :
    log (SR / (v : ℝ)) ≤ (logInvHi v : ℝ) / SR := by
  dsimp [logInvHi]
  have hvR : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv0
  let tR : ℝ := (SR - (v : ℝ)) / (SR + (v : ℝ))
  have htR0 : 0 ≤ tR := by
    dsimp [tR]
    have : (v : ℝ) ≤ SR := by exact_mod_cast hvS
    exact div_nonneg (by linarith) (by positivity)
  have htR3 : tR ≤ 1 / 3 := by
    dsimp [tR]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : SR < 2 * (v : ℝ) := by exact_mod_cast h2v
    linarith
  have hsub : ((S - v : ℕ) : ℝ) = SR - (v : ℝ) := Nat.cast_sub hvS
  have hadd : ((S + v : ℕ) : ℝ) = SR + (v : ℝ) := Nat.cast_add S v
  have ht_le : tR ≤ (divHi (S - v) (S + v) : ℝ) / SR := by
    have h1 := divHi_sound (S - v) (b := S + v) (by omega)
    rw [hsub, hadd] at h1
    exact h1
  have hratio : (1 + tR) / (1 - tR) = SR / (v : ℝ) := by
    dsimp [tR]
    have hden : SR + (v : ℝ) ≠ 0 := by positivity
    field_simp [hden, hvR.ne']
    ring
  rw [← hratio]
  have h1 := log_le_atanhSum_add 9 htR0 htR3
  have h2 : atanhSum 9 tR + (9 / 4 : ℝ) * tR ^ (2 * 9 + 1) / (2 * 9 + 1 : ℝ) ≤
      atanhSum 9 ((divHi (S - v) (S + v) : ℝ) / SR) +
        (9 / 4 : ℝ) * ((divHi (S - v) (S + v) : ℝ) / SR) ^ 19 / 19 := by
    refine add_le_add (atanhSum_mono 9 htR0 ht_le) ?_
    have hp : tR ^ 19 ≤ ((divHi (S - v) (S + v) : ℝ) / SR) ^ 19 :=
      pow_le_pow_left₀ htR0 ht_le 19
    norm_num
    linarith
  exact le_trans h1 (le_trans h2 (atanhHi_sound _))

private def negMulLogLo (w : ℕ) : ℕ :=
  if w == 0 || S ≤ w then 0 else mulLo w (logRatioLo S w)

private lemma negMulLogLo_sound {w : ℕ} (hwS : w ≤ S) :
    (negMulLogLo w : ℝ) / SR ≤ negMulLog ((w : ℝ) / SR) := by
  dsimp [negMulLogLo]
  by_cases h0 : w = 0
  · subst h0; simp
  · by_cases hS : S ≤ w
    · have hw : w = S := le_antisymm hwS hS
      subst hw
      simp [div_self SR_pos.ne']
    · have hcond : (w == 0 || decide (S ≤ w)) = false := by
        simp [h0, hS]
      rw [hcond]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hw_pos : 0 < w := by omega
      have hwR : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw_pos
      have hlog : negMulLog ((w : ℝ) / SR) = ((w : ℝ) / SR) * log (SR / (w : ℝ)) := by
        simp only [negMulLog]
        rw [log_div hwR.ne' SR_pos.ne', log_div SR_pos.ne' hwR.ne']
        ring
      rw [hlog]
      exact le_trans (mulLo_sound _ _)
        (mul_le_mul_of_nonneg_left (logRatioLo_sound hw_pos hwS) (by positivity))

/-! ### Polynomial Interval Evaluation in Pure `Nat` -/

private def posCoeff (c : ℤ) : ℕ := if c > 0 then c.toNat else 0
private def negCoeff (c : ℤ) : ℕ := if c < 0 then (-c).toNat else 0

private lemma int_eq_pos_sub_neg (c : ℤ) :
    (c : ℝ) = (posCoeff c : ℝ) - (negCoeff c : ℝ) := by
  dsimp [posCoeff, negCoeff]
  split_ifs with h1 h2
  · omega
  · have : (c.toNat : ℤ) = c := Int.toNat_of_nonneg (by omega)
    have hR : (c.toNat : ℝ) = (c : ℝ) := by exact_mod_cast this
    simp only [Nat.cast_zero]; linarith
  · have : ((-c).toNat : ℤ) = -c := Int.toNat_of_nonneg (by omega)
    have hR : ((-c).toNat : ℝ) = -(c : ℝ) := by exact_mod_cast this
    simp only [Nat.cast_zero]; linarith
  · have hc0 : c = 0 := by omega
    subst hc0; simp

private structure Pow10 where
  p0 : ℕ
  p1 : ℕ
  p2 : ℕ
  p3 : ℕ
  p4 : ℕ
  p5 : ℕ
  p6 : ℕ
  p7 : ℕ
  p8 : ℕ
  p9 : ℕ

private def mkPow10Lo (q : ℕ) : Pow10 :=
  let p0 := S
  let p1 := mulLo p0 q
  let p2 := mulLo p1 q
  let p3 := mulLo p2 q
  let p4 := mulLo p3 q
  let p5 := mulLo p4 q
  let p6 := mulLo p5 q
  let p7 := mulLo p6 q
  let p8 := mulLo p7 q
  let p9 := mulLo p8 q
  ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9⟩

private def mkPow10Hi (q : ℕ) : Pow10 :=
  let p0 := S
  let p1 := mulHi p0 q
  let p2 := mulHi p1 q
  let p3 := mulHi p2 q
  let p4 := mulHi p3 q
  let p5 := mulHi p4 q
  let p6 := mulHi p5 q
  let p7 := mulHi p6 q
  let p8 := mulHi p7 q
  let p9 := mulHi p8 q
  ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9⟩

private def Pow10.get (pw : Pow10) : ℕ → ℕ
  | 0 => pw.p0 | 1 => pw.p1 | 2 => pw.p2 | 3 => pw.p3 | 4 => pw.p4
  | 5 => pw.p5 | 6 => pw.p6 | 7 => pw.p7 | 8 => pw.p8 | _ => pw.p9

private lemma mkPow10Lo_p0 (q : ℕ) : (mkPow10Lo q).p0 = powLo q 0 := rfl
private lemma mkPow10Lo_p1 (q : ℕ) : (mkPow10Lo q).p1 = powLo q 1 := rfl
private lemma mkPow10Lo_p2 (q : ℕ) : (mkPow10Lo q).p2 = powLo q 2 := rfl
private lemma mkPow10Lo_p3 (q : ℕ) : (mkPow10Lo q).p3 = powLo q 3 := rfl
private lemma mkPow10Lo_p4 (q : ℕ) : (mkPow10Lo q).p4 = powLo q 4 := rfl
private lemma mkPow10Lo_p5 (q : ℕ) : (mkPow10Lo q).p5 = powLo q 5 := rfl
private lemma mkPow10Lo_p6 (q : ℕ) : (mkPow10Lo q).p6 = powLo q 6 := rfl
private lemma mkPow10Lo_p7 (q : ℕ) : (mkPow10Lo q).p7 = powLo q 7 := rfl
private lemma mkPow10Lo_p8 (q : ℕ) : (mkPow10Lo q).p8 = powLo q 8 := rfl
private lemma mkPow10Lo_p9 (q : ℕ) : (mkPow10Lo q).p9 = powLo q 9 := rfl

private lemma mkPow10Hi_p0 (q : ℕ) : (mkPow10Hi q).p0 = powHi q 0 := rfl
private lemma mkPow10Hi_p1 (q : ℕ) : (mkPow10Hi q).p1 = powHi q 1 := rfl
private lemma mkPow10Hi_p2 (q : ℕ) : (mkPow10Hi q).p2 = powHi q 2 := rfl
private lemma mkPow10Hi_p3 (q : ℕ) : (mkPow10Hi q).p3 = powHi q 3 := rfl
private lemma mkPow10Hi_p4 (q : ℕ) : (mkPow10Hi q).p4 = powHi q 4 := rfl
private lemma mkPow10Hi_p5 (q : ℕ) : (mkPow10Hi q).p5 = powHi q 5 := rfl
private lemma mkPow10Hi_p6 (q : ℕ) : (mkPow10Hi q).p6 = powHi q 6 := rfl
private lemma mkPow10Hi_p7 (q : ℕ) : (mkPow10Hi q).p7 = powHi q 7 := rfl
private lemma mkPow10Hi_p8 (q : ℕ) : (mkPow10Hi q).p8 = powHi q 8 := rfl
private lemma mkPow10Hi_p9 (q : ℕ) : (mkPow10Hi q).p9 = powHi q 9 := rfl

private lemma Pow10_get_0 (pw : Pow10) : pw.get 0 = pw.p0 := rfl
private lemma Pow10_get_1 (pw : Pow10) : pw.get 1 = pw.p1 := rfl
private lemma Pow10_get_2 (pw : Pow10) : pw.get 2 = pw.p2 := rfl
private lemma Pow10_get_3 (pw : Pow10) : pw.get 3 = pw.p3 := rfl
private lemma Pow10_get_4 (pw : Pow10) : pw.get 4 = pw.p4 := rfl
private lemma Pow10_get_5 (pw : Pow10) : pw.get 5 = pw.p5 := rfl
private lemma Pow10_get_6 (pw : Pow10) : pw.get 6 = pw.p6 := rfl
private lemma Pow10_get_7 (pw : Pow10) : pw.get 7 = pw.p7 := rfl
private lemma Pow10_get_8 (pw : Pow10) : pw.get 8 = pw.p8 := rfl
private lemma Pow10_get_9 (pw : Pow10) : pw.get 9 = pw.p9 := rfl

private lemma mkPow10Lo_get_eq (q : ℕ) {k : ℕ} (hk : k ≤ 9) :
    (mkPow10Lo q).get k = powLo q k := by
  match k with
  | 0 => rw [Pow10_get_0, mkPow10Lo_p0]
  | 1 => rw [Pow10_get_1, mkPow10Lo_p1]
  | 2 => rw [Pow10_get_2, mkPow10Lo_p2]
  | 3 => rw [Pow10_get_3, mkPow10Lo_p3]
  | 4 => rw [Pow10_get_4, mkPow10Lo_p4]
  | 5 => rw [Pow10_get_5, mkPow10Lo_p5]
  | 6 => rw [Pow10_get_6, mkPow10Lo_p6]
  | 7 => rw [Pow10_get_7, mkPow10Lo_p7]
  | 8 => rw [Pow10_get_8, mkPow10Lo_p8]
  | 9 => rw [Pow10_get_9, mkPow10Lo_p9]
  | _ + 10 => omega

private lemma mkPow10Hi_get_eq (q : ℕ) {k : ℕ} (hk : k ≤ 9) :
    (mkPow10Hi q).get k = powHi q k := by
  match k with
  | 0 => rw [Pow10_get_0, mkPow10Hi_p0]
  | 1 => rw [Pow10_get_1, mkPow10Hi_p1]
  | 2 => rw [Pow10_get_2, mkPow10Hi_p2]
  | 3 => rw [Pow10_get_3, mkPow10Hi_p3]
  | 4 => rw [Pow10_get_4, mkPow10Hi_p4]
  | 5 => rw [Pow10_get_5, mkPow10Hi_p5]
  | 6 => rw [Pow10_get_6, mkPow10Hi_p6]
  | 7 => rw [Pow10_get_7, mkPow10Hi_p7]
  | 8 => rw [Pow10_get_8, mkPow10Hi_p8]
  | 9 => rw [Pow10_get_9, mkPow10Hi_p9]
  | _ + 10 => omega

private def evalPolyPosWith (p : Poly10) (pw : Pow10) : ℕ :=
  posCoeff p.c0 * pw.p0 + posCoeff p.c1 * pw.p1 +
  posCoeff p.c2 * pw.p2 + posCoeff p.c3 * pw.p3 +
  posCoeff p.c4 * pw.p4 + posCoeff p.c5 * pw.p5 +
  posCoeff p.c6 * pw.p6 + posCoeff p.c7 * pw.p7 +
  posCoeff p.c8 * pw.p8 + posCoeff p.c9 * pw.p9

private def evalPolyNegWith (p : Poly10) (pw : Pow10) : ℕ :=
  negCoeff p.c0 * pw.p0 + negCoeff p.c1 * pw.p1 +
  negCoeff p.c2 * pw.p2 + negCoeff p.c3 * pw.p3 +
  negCoeff p.c4 * pw.p4 + negCoeff p.c5 * pw.p5 +
  negCoeff p.c6 * pw.p6 + negCoeff p.c7 * pw.p7 +
  negCoeff p.c8 * pw.p8 + negCoeff p.c9 * pw.p9

private def evalPolyPosLo (p : Poly10) (qLo : ℕ) : ℕ :=
  posCoeff p.c0 * powLo qLo 0 + posCoeff p.c1 * powLo qLo 1 +
  posCoeff p.c2 * powLo qLo 2 + posCoeff p.c3 * powLo qLo 3 +
  posCoeff p.c4 * powLo qLo 4 + posCoeff p.c5 * powLo qLo 5 +
  posCoeff p.c6 * powLo qLo 6 + posCoeff p.c7 * powLo qLo 7 +
  posCoeff p.c8 * powLo qLo 8 + posCoeff p.c9 * powLo qLo 9

private def evalPolyPosHi (p : Poly10) (qHi : ℕ) : ℕ :=
  posCoeff p.c0 * powHi qHi 0 + posCoeff p.c1 * powHi qHi 1 +
  posCoeff p.c2 * powHi qHi 2 + posCoeff p.c3 * powHi qHi 3 +
  posCoeff p.c4 * powHi qHi 4 + posCoeff p.c5 * powHi qHi 5 +
  posCoeff p.c6 * powHi qHi 6 + posCoeff p.c7 * powHi qHi 7 +
  posCoeff p.c8 * powHi qHi 8 + posCoeff p.c9 * powHi qHi 9

private def evalPolyNegLo (p : Poly10) (qLo : ℕ) : ℕ :=
  negCoeff p.c0 * powLo qLo 0 + negCoeff p.c1 * powLo qLo 1 +
  negCoeff p.c2 * powLo qLo 2 + negCoeff p.c3 * powLo qLo 3 +
  negCoeff p.c4 * powLo qLo 4 + negCoeff p.c5 * powLo qLo 5 +
  negCoeff p.c6 * powLo qLo 6 + negCoeff p.c7 * powLo qLo 7 +
  negCoeff p.c8 * powLo qLo 8 + negCoeff p.c9 * powLo qLo 9

private def evalPolyNegHi (p : Poly10) (qHi : ℕ) : ℕ :=
  negCoeff p.c0 * powHi qHi 0 + negCoeff p.c1 * powHi qHi 1 +
  negCoeff p.c2 * powHi qHi 2 + negCoeff p.c3 * powHi qHi 3 +
  negCoeff p.c4 * powHi qHi 4 + negCoeff p.c5 * powHi qHi 5 +
  negCoeff p.c6 * powHi qHi 6 + negCoeff p.c7 * powHi qHi 7 +
  negCoeff p.c8 * powHi qHi 8 + negCoeff p.c9 * powHi qHi 9

private lemma evalPolyPosWith_lo (p : Poly10) (qLo : ℕ) :
    evalPolyPosWith p (mkPow10Lo qLo) = evalPolyPosLo p qLo := by
  dsimp only [evalPolyPosWith, evalPolyPosLo]
  rw [mkPow10Lo_p0, mkPow10Lo_p1, mkPow10Lo_p2, mkPow10Lo_p3, mkPow10Lo_p4,
    mkPow10Lo_p5, mkPow10Lo_p6, mkPow10Lo_p7, mkPow10Lo_p8, mkPow10Lo_p9]

private lemma evalPolyPosWith_hi (p : Poly10) (qHi : ℕ) :
    evalPolyPosWith p (mkPow10Hi qHi) = evalPolyPosHi p qHi := by
  dsimp only [evalPolyPosWith, evalPolyPosHi]
  rw [mkPow10Hi_p0, mkPow10Hi_p1, mkPow10Hi_p2, mkPow10Hi_p3, mkPow10Hi_p4,
    mkPow10Hi_p5, mkPow10Hi_p6, mkPow10Hi_p7, mkPow10Hi_p8, mkPow10Hi_p9]

private lemma evalPolyNegWith_lo (p : Poly10) (qLo : ℕ) :
    evalPolyNegWith p (mkPow10Lo qLo) = evalPolyNegLo p qLo := by
  dsimp only [evalPolyNegWith, evalPolyNegLo]
  rw [mkPow10Lo_p0, mkPow10Lo_p1, mkPow10Lo_p2, mkPow10Lo_p3, mkPow10Lo_p4,
    mkPow10Lo_p5, mkPow10Lo_p6, mkPow10Lo_p7, mkPow10Lo_p8, mkPow10Lo_p9]

private lemma evalPolyNegWith_hi (p : Poly10) (qHi : ℕ) :
    evalPolyNegWith p (mkPow10Hi qHi) = evalPolyNegHi p qHi := by
  dsimp only [evalPolyNegWith, evalPolyNegHi]
  rw [mkPow10Hi_p0, mkPow10Hi_p1, mkPow10Hi_p2, mkPow10Hi_p3, mkPow10Hi_p4,
    mkPow10Hi_p5, mkPow10Hi_p6, mkPow10Hi_p7, mkPow10Hi_p8, mkPow10Hi_p9]

private def polyPosEval (p : Poly10) (q : ℝ) : ℝ :=
  (posCoeff p.c0 : ℝ) + (posCoeff p.c1 : ℝ) * q + (posCoeff p.c2 : ℝ) * q ^ 2 +
  (posCoeff p.c3 : ℝ) * q ^ 3 + (posCoeff p.c4 : ℝ) * q ^ 4 + (posCoeff p.c5 : ℝ) * q ^ 5 +
  (posCoeff p.c6 : ℝ) * q ^ 6 + (posCoeff p.c7 : ℝ) * q ^ 7 + (posCoeff p.c8 : ℝ) * q ^ 8 +
  (posCoeff p.c9 : ℝ) * q ^ 9

private def polyNegEval (p : Poly10) (q : ℝ) : ℝ :=
  (negCoeff p.c0 : ℝ) + (negCoeff p.c1 : ℝ) * q + (negCoeff p.c2 : ℝ) * q ^ 2 +
  (negCoeff p.c3 : ℝ) * q ^ 3 + (negCoeff p.c4 : ℝ) * q ^ 4 + (negCoeff p.c5 : ℝ) * q ^ 5 +
  (negCoeff p.c6 : ℝ) * q ^ 6 + (negCoeff p.c7 : ℝ) * q ^ 7 + (negCoeff p.c8 : ℝ) * q ^ 8 +
  (negCoeff p.c9 : ℝ) * q ^ 9

private lemma poly_eval_eq_pos_sub_neg (p : Poly10) (q : ℝ) :
    p.eval q = polyPosEval p q - polyNegEval p q := by
  dsimp [Poly10.eval, polyPosEval, polyNegEval]
  rw [int_eq_pos_sub_neg p.c0, int_eq_pos_sub_neg p.c1, int_eq_pos_sub_neg p.c2,
    int_eq_pos_sub_neg p.c3, int_eq_pos_sub_neg p.c4, int_eq_pos_sub_neg p.c5,
    int_eq_pos_sub_neg p.c6, int_eq_pos_sub_neg p.c7, int_eq_pos_sub_neg p.c8,
    int_eq_pos_sub_neg p.c9]
  ring

private lemma term_lo_le {c qLo k : ℕ} {q : ℝ} (hq : (qLo : ℝ) / SR ≤ q) :
    ((c * powLo qLo k : ℕ) : ℝ) / SR ≤ (c : ℝ) * q ^ k := by
  rw [Nat.cast_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (le_trans (powLo_sound qLo k) (pow_le_pow_left₀ (by positivity) hq k)) (Nat.cast_nonneg c)

private lemma term_hi_le {c qHi k : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ (qHi : ℝ) / SR) :
    (c : ℝ) * q ^ k ≤ ((c * powHi qHi k : ℕ) : ℝ) / SR := by
  rw [Nat.cast_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (le_trans (pow_le_pow_left₀ hq0 hq k) (powHi_sound qHi k)) (Nat.cast_nonneg c)

private lemma evalPolyPosLo_sound (p : Poly10) {qLo : ℕ} {q : ℝ} (hq : (qLo : ℝ) / SR ≤ q) :
    (evalPolyPosLo p qLo : ℝ) / SR ≤ polyPosEval p q := by
  dsimp [evalPolyPosLo, polyPosEval]
  simp only [Nat.cast_add, add_div]
  have h0 := term_lo_le (c := posCoeff p.c0) (k := 0) hq
  have h1 := term_lo_le (c := posCoeff p.c1) (k := 1) hq
  have h2 := term_lo_le (c := posCoeff p.c2) (k := 2) hq
  have h3 := term_lo_le (c := posCoeff p.c3) (k := 3) hq
  have h4 := term_lo_le (c := posCoeff p.c4) (k := 4) hq
  have h5 := term_lo_le (c := posCoeff p.c5) (k := 5) hq
  have h6 := term_lo_le (c := posCoeff p.c6) (k := 6) hq
  have h7 := term_lo_le (c := posCoeff p.c7) (k := 7) hq
  have h8 := term_lo_le (c := posCoeff p.c8) (k := 8) hq
  have h9 := term_lo_le (c := posCoeff p.c9) (k := 9) hq
  simp only [pow_zero, mul_one, pow_one] at h0 h1
  linarith

private lemma evalPolyPosHi_sound (p : Poly10) {qHi : ℕ} {q : ℝ}
    (hq0 : 0 ≤ q) (hq : q ≤ (qHi : ℝ) / SR) :
    polyPosEval p q ≤ (evalPolyPosHi p qHi : ℝ) / SR := by
  dsimp [evalPolyPosHi, polyPosEval]
  simp only [Nat.cast_add, add_div]
  have h0 := term_hi_le (c := posCoeff p.c0) (k := 0) hq0 hq
  have h1 := term_hi_le (c := posCoeff p.c1) (k := 1) hq0 hq
  have h2 := term_hi_le (c := posCoeff p.c2) (k := 2) hq0 hq
  have h3 := term_hi_le (c := posCoeff p.c3) (k := 3) hq0 hq
  have h4 := term_hi_le (c := posCoeff p.c4) (k := 4) hq0 hq
  have h5 := term_hi_le (c := posCoeff p.c5) (k := 5) hq0 hq
  have h6 := term_hi_le (c := posCoeff p.c6) (k := 6) hq0 hq
  have h7 := term_hi_le (c := posCoeff p.c7) (k := 7) hq0 hq
  have h8 := term_hi_le (c := posCoeff p.c8) (k := 8) hq0 hq
  have h9 := term_hi_le (c := posCoeff p.c9) (k := 9) hq0 hq
  simp only [pow_zero, mul_one, pow_one] at h0 h1
  linarith

private lemma evalPolyNegLo_sound (p : Poly10) {qLo : ℕ} {q : ℝ} (hq : (qLo : ℝ) / SR ≤ q) :
    (evalPolyNegLo p qLo : ℝ) / SR ≤ polyNegEval p q := by
  dsimp [evalPolyNegLo, polyNegEval]
  simp only [Nat.cast_add, add_div]
  have h0 := term_lo_le (c := negCoeff p.c0) (k := 0) hq
  have h1 := term_lo_le (c := negCoeff p.c1) (k := 1) hq
  have h2 := term_lo_le (c := negCoeff p.c2) (k := 2) hq
  have h3 := term_lo_le (c := negCoeff p.c3) (k := 3) hq
  have h4 := term_lo_le (c := negCoeff p.c4) (k := 4) hq
  have h5 := term_lo_le (c := negCoeff p.c5) (k := 5) hq
  have h6 := term_lo_le (c := negCoeff p.c6) (k := 6) hq
  have h7 := term_lo_le (c := negCoeff p.c7) (k := 7) hq
  have h8 := term_lo_le (c := negCoeff p.c8) (k := 8) hq
  have h9 := term_lo_le (c := negCoeff p.c9) (k := 9) hq
  simp only [pow_zero, mul_one, pow_one] at h0 h1
  linarith

private lemma evalPolyNegHi_sound (p : Poly10) {qHi : ℕ} {q : ℝ}
    (hq0 : 0 ≤ q) (hq : q ≤ (qHi : ℝ) / SR) :
    polyNegEval p q ≤ (evalPolyNegHi p qHi : ℝ) / SR := by
  dsimp [evalPolyNegHi, polyNegEval]
  simp only [Nat.cast_add, add_div]
  have h0 := term_hi_le (c := negCoeff p.c0) (k := 0) hq0 hq
  have h1 := term_hi_le (c := negCoeff p.c1) (k := 1) hq0 hq
  have h2 := term_hi_le (c := negCoeff p.c2) (k := 2) hq0 hq
  have h3 := term_hi_le (c := negCoeff p.c3) (k := 3) hq0 hq
  have h4 := term_hi_le (c := negCoeff p.c4) (k := 4) hq0 hq
  have h5 := term_hi_le (c := negCoeff p.c5) (k := 5) hq0 hq
  have h6 := term_hi_le (c := negCoeff p.c6) (k := 6) hq0 hq
  have h7 := term_hi_le (c := negCoeff p.c7) (k := 7) hq0 hq
  have h8 := term_hi_le (c := negCoeff p.c8) (k := 8) hq0 hq
  have h9 := term_hi_le (c := negCoeff p.c9) (k := 9) hq0 hq
  simp only [pow_zero, mul_one, pow_one] at h0 h1
  linarith

private lemma nat_abs_diff_bounds {aLo aHi bLo bHi : ℕ} {a b : ℝ}
    (ha1 : (aLo : ℝ) / SR ≤ a) (ha2 : a ≤ (aHi : ℝ) / SR)
    (hb1 : (bLo : ℝ) / SR ≤ b) (hb2 : b ≤ (bHi : ℝ) / SR) :
    ((max (aLo - bHi) (bLo - aHi) : ℕ) : ℝ) / SR ≤ |a - b| ∧
    |a - b| ≤ ((max (aHi - bLo) (bHi - aLo) : ℕ) : ℝ) / SR := by
  have hsub_le : ∀ x y : ℕ, ((x - y : ℕ) : ℝ) / SR =
      if y ≤ x then (x : ℝ) / SR - (y : ℝ) / SR else 0 := fun x y => by
    split_ifs with h
    · rw [Nat.cast_sub h, sub_div]
    · have : x - y = 0 := Nat.sub_eq_zero_of_le (by omega)
      simp [this]
  constructor
  · rw [Nat.cast_max, max_div_nonneg SR_pos.le]
    refine max_le ?_ ?_
    · rw [hsub_le]
      split_ifs with h
      · exact le_trans (by linarith) (le_abs_self (a - b))
      · exact abs_nonneg _
    · rw [hsub_le]
      split_ifs with h
      · exact le_trans (by linarith) (neg_le_abs (a - b))
      · exact abs_nonneg _
  · rw [Nat.cast_max, max_div_nonneg SR_pos.le, abs_le]
    constructor
    · have h1 : (b - a) ≤ ((bHi - aLo : ℕ) : ℝ) / SR := by
        rw [hsub_le]
        split_ifs with h
        · linarith
        · have : (bHi : ℝ) / SR ≤ (aLo : ℝ) / SR := by
            exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : bHi ≤ aLo)) SR_pos.le
          linarith
      exact neg_le.mp (le_trans (by linarith) (le_max_right _ _))
    · have h1 : (a - b) ≤ ((aHi - bLo : ℕ) : ℝ) / SR := by
        rw [hsub_le]
        split_ifs with h
        · linarith
        · have : (aHi : ℝ) / SR ≤ (bLo : ℝ) / SR := by
            exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : aHi ≤ bLo)) SR_pos.le
          linarith
      exact le_trans h1 (le_max_left _ _)

/-! ### Pure-`Nat` 15-Step Interval Runner & Soundness -/

private def qOutPoly : Poly10 := ⟨0, 0, 0, 6, 9, -45, 48, -18, 0, 1⟩

private lemma qOutPoly_eval (q : ℝ) : qOutPoly.eval q = qOutB3x3 q := by
  simp [qOutPoly, Poly10.eval, qOutB3x3]; ring

private def evalQOutLo (qLo : ℕ) : ℕ :=
  evalPolyPosLo qOutPoly qLo - evalPolyNegHi qOutPoly qLo

private def evalQOutHi (qHi : ℕ) : ℕ :=
  evalPolyPosHi qOutPoly qHi - evalPolyNegLo qOutPoly qHi

private lemma evalQOutLo_sound {qLo : ℕ} {q : ℝ}
    (hqLo : (qLo : ℝ) / SR ≤ q) (hq1 : q ≤ 1) :
    (evalQOutLo qLo : ℝ) / SR ≤ qOutB3x3 q := by
  have hqLo1 : (qLo : ℝ) / SR ≤ 1 := le_trans hqLo hq1
  have hmono : qOutB3x3 ((qLo : ℝ) / SR) ≤ qOutB3x3 q :=
    qOutB3x3_monotoneOn ⟨by positivity, hqLo1⟩ ⟨le_trans (by positivity) hqLo, hq1⟩ hqLo
  have hle : (evalQOutLo qLo : ℝ) / SR ≤ qOutB3x3 ((qLo : ℝ) / SR) := by
    rw [← qOutPoly_eval, poly_eval_eq_pos_sub_neg]
    dsimp [evalQOutLo]
    by_cases hsub : evalPolyNegHi qOutPoly qLo ≤ evalPolyPosLo qOutPoly qLo
    · rw [Nat.cast_sub hsub, sub_div]
      have h1 := evalPolyPosLo_sound qOutPoly (le_rfl : (qLo : ℝ) / SR ≤ (qLo : ℝ) / SR)
      have h2 := evalPolyNegHi_sound qOutPoly (by positivity) (le_rfl : (qLo : ℝ) / SR ≤ (qLo : ℝ) / SR)
      linarith
    · have h0 : evalPolyPosLo qOutPoly qLo - evalPolyNegHi qOutPoly qLo = 0 :=
        Nat.sub_eq_zero_of_le (by omega)
      rw [h0]; simp only [Nat.cast_zero, zero_div]
      rw [← poly_eval_eq_pos_sub_neg, qOutPoly_eval]
      have h00 : qOutB3x3 0 = 0 := by simp [qOutB3x3]
      rw [← h00]
      exact qOutB3x3_monotoneOn ⟨le_rfl, by norm_num⟩ ⟨by positivity, hqLo1⟩ (by positivity)
  exact le_trans hle hmono

private lemma evalQOutHi_sound {qHi : ℕ} {q : ℝ}
    (hq0 : 0 ≤ q) (hqHi : q ≤ (qHi : ℝ) / SR) (hqHiS : qHi ≤ S) :
    qOutB3x3 q ≤ (evalQOutHi qHi : ℝ) / SR := by
  have hqHi1 : (qHi : ℝ) / SR ≤ 1 := by
    rw [div_le_one SR_pos]
    exact_mod_cast hqHiS
  have hmono : qOutB3x3 q ≤ qOutB3x3 ((qHi : ℝ) / SR) :=
    qOutB3x3_monotoneOn ⟨hq0, le_trans hqHi hqHi1⟩ ⟨by positivity, hqHi1⟩ hqHi
  have hle : qOutB3x3 ((qHi : ℝ) / SR) ≤ (evalQOutHi qHi : ℝ) / SR := by
    rw [← qOutPoly_eval, poly_eval_eq_pos_sub_neg]
    dsimp [evalQOutHi]
    have h1 := evalPolyPosHi_sound qOutPoly (by positivity) (le_rfl : (qHi : ℝ) / SR ≤ (qHi : ℝ) / SR)
    have h2 := evalPolyNegLo_sound qOutPoly (le_rfl : (qHi : ℝ) / SR ≤ (qHi : ℝ) / SR)
    by_cases hsub : evalPolyNegLo qOutPoly qHi ≤ evalPolyPosHi qOutPoly qHi
    · rw [Nat.cast_sub hsub, sub_div]
      linarith
    · have hlt : (evalPolyPosHi qOutPoly qHi : ℝ) / SR ≤ (evalPolyNegLo qOutPoly qHi : ℝ) / SR :=
        div_le_div_of_nonneg_right (by exact_mod_cast (by omega : evalPolyPosHi qOutPoly qHi ≤ evalPolyNegLo qOutPoly qHi)) SR_pos.le
      have h0 : evalPolyPosHi qOutPoly qHi - evalPolyNegLo qOutPoly qHi = 0 :=
        Nat.sub_eq_zero_of_le (by omega)
      rw [h0]; simp only [Nat.cast_zero, zero_div]
      linarith
  exact le_trans hmono hle

private def b3x3OrbitBounds (qLo qHi pqLo pqHi o : ℕ) : ℕ × ℕ × ℕ :=
  let k := orbitDegNat o
  let mult := orbitMultNat o
  let P := certOrbitPoly o
  let aLo := evalPolyPosLo P qLo
  let aHi := evalPolyPosHi P qHi
  let bLo := evalPolyNegLo P qLo
  let bHi := evalPolyNegHi P qHi
  let xLo := max (aLo - bHi) (bLo - aHi)
  let xHi := max (aHi - bLo) (bHi - aLo)
  let wLo := mulLo (powLo pqLo k) (mulLo xLo xLo)
  let wHi := min S (mulHi (powHi pqHi k) (mulHi xHi xHi))
  let iLo := mult * k * wLo
  let iHi := mult * k * wHi
  let hLo := if o == 0 then 0 else mult * min (negMulLogLo wLo) (negMulLogLo wHi)
  (iLo, iHi, hLo)

private def b3x3SumOrbits (qLo qHi pqLo pqHi : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (0, 0, 0)
  | n + 1 =>
    let r := b3x3SumOrbits qLo qHi pqLo pqHi n
    let t := b3x3OrbitBounds qLo qHi pqLo pqHi n
    (r.1 + t.1, r.2.1 + t.2.1, r.2.2 + t.2.2)

private lemma b3x3OrbitBounds_sound {qLo qHi : ℕ} {q : ℝ}
    (hq1 : (qLo : ℝ) / SR ≤ q) (hq2 : q ≤ (qHi : ℝ) / SR) (hqHiS : qHi ≤ S) (o : Fin 26) :
    let pqLo := mulLo qLo (S - qHi)
    let pqHi := mulHi qHi (S - qLo)
    let res := b3x3OrbitBounds qLo qHi pqLo pqHi o.1
    let wVal := (q * (1 - q)) ^ orbitDegNat o.1 * (certOrbitPoly o.1).eval q ^ 2
    (res.1 : ℝ) / SR ≤ (orbitMultNat o.1 : ℝ) * (orbitDegNat o.1 : ℝ) * wVal ∧
    (orbitMultNat o.1 : ℝ) * (orbitDegNat o.1 : ℝ) * wVal ≤ (res.2.1 : ℝ) / SR ∧
    (res.2.2 : ℝ) / SR ≤ (if o.1 ≠ 0 then (orbitMultNat o.1 : ℝ) * negMulLog wVal else 0) := by
  intro pqLo pqHi res wVal
  have hq0 : 0 ≤ q := le_trans (by positivity) hq1
  have hqLe1 : q ≤ 1 := le_trans hq2 (by rw [div_le_one SR_pos]; exact_mod_cast hqHiS)
  have hqLoLeHi : qLo ≤ qHi := by
    have : (qLo : ℝ) / SR ≤ (qHi : ℝ) / SR := le_trans hq1 hq2
    have hR : (qLo : ℝ) ≤ (qHi : ℝ) := (div_le_div_iff_of_pos_right SR_pos).mp this
    exact_mod_cast hR
  have h1q_lo : ((S - qHi : ℕ) : ℝ) / SR ≤ 1 - q := by
    rw [Nat.cast_sub hqHiS, sub_div, div_self SR_pos.ne']
    linarith
  have h1q_hi : 1 - q ≤ ((S - qLo : ℕ) : ℝ) / SR := by
    rw [Nat.cast_sub (le_trans hqLoLeHi hqHiS), sub_div, div_self SR_pos.ne']
    linarith
  have hpq_lo : (pqLo : ℝ) / SR ≤ q * (1 - q) :=
    le_trans (mulLo_sound _ _) (mul_le_mul hq1 h1q_lo (by positivity) hq0)
  have hpq_hi : q * (1 - q) ≤ (pqHi : ℝ) / SR :=
    le_trans (mul_le_mul hq2 h1q_hi (sub_nonneg.mpr hqLe1) (by positivity)) (mulHi_sound _ _)
  let P := certOrbitPoly o.1
  have habs := nat_abs_diff_bounds
    (evalPolyPosLo_sound P hq1) (evalPolyPosHi_sound P hq0 hq2)
    (evalPolyNegLo_sound P hq1) (evalPolyNegHi_sound P hq0 hq2)
  rw [← poly_eval_eq_pos_sub_neg] at habs
  set xLo := max (evalPolyPosLo P qLo - evalPolyNegHi P qHi)
                 (evalPolyNegLo P qLo - evalPolyPosHi P qHi)
  set xHi := max (evalPolyPosHi P qHi - evalPolyNegLo P qLo)
                 (evalPolyNegHi P qHi - evalPolyPosLo P qLo)
  have hsq_lo : (mulLo xLo xLo : ℝ) / SR ≤ (P.eval q) ^ 2 := by
    rw [← sq_abs]
    have h1 := mulLo_sound xLo xLo
    have h2 : ((xLo : ℝ) / SR) * ((xLo : ℝ) / SR) ≤ |P.eval q| ^ 2 := by
      rw [sq]
      exact mul_le_mul habs.1 habs.1 (by positivity) (abs_nonneg _)
    exact le_trans h1 h2
  have hsq_hi : (P.eval q) ^ 2 ≤ (mulHi xHi xHi : ℝ) / SR := by
    rw [← sq_abs]
    have h1 : |P.eval q| ^ 2 ≤ ((xHi : ℝ) / SR) * ((xHi : ℝ) / SR) := by
      rw [sq]
      exact mul_le_mul habs.2 habs.2 (abs_nonneg _) (by positivity)
    exact le_trans h1 (mulHi_sound xHi xHi)
  set wLo := mulLo (powLo pqLo (orbitDegNat o.1)) (mulLo xLo xLo)
  set wHi := min S (mulHi (powHi pqHi (orbitDegNat o.1)) (mulHi xHi xHi))
  have hw_lo : (wLo : ℝ) / SR ≤ wVal := by
    have h1 := mulLo_sound (powLo pqLo (orbitDegNat o.1)) (mulLo xLo xLo)
    have hp := le_trans (powLo_sound pqLo (orbitDegNat o.1))
      (pow_le_pow_left₀ (by positivity) hpq_lo _)
    exact le_trans h1 (mul_le_mul hp hsq_lo (by positivity) (by positivity))
  have hw_le_one : wVal ≤ 1 := by
    dsimp [wVal]
    rw [← qPolyEval_b3x3_rep o q, ← repFinset_card o]
    exact w_le_one b3x3Gate (repFinset o) hq0 hqLe1
  have hw_hi : wVal ≤ (wHi : ℝ) / SR := by
    dsimp [wHi]
    rw [Nat.cast_min, min_div_nonneg SR_pos.le, div_self SR_pos.ne']
    refine le_min hw_le_one ?_
    have hp := le_trans (pow_le_pow_left₀ (mul_nonneg hq0 (sub_nonneg.mpr hqLe1)) hpq_hi _)
      (powHi_sound pqHi (orbitDegNat o.1))
    exact le_trans (mul_le_mul hp hsq_hi (sq_nonneg _) (by positivity)) (mulHi_sound _ _)
  have hwHiS : wHi ≤ S := min_le_left _ _
  have hwLoS : wLo ≤ S := by
    have h1 : (wLo : ℝ) / SR ≤ 1 := le_trans hw_lo hw_le_one
    have h2 : (wLo : ℝ) ≤ SR := (div_le_one SR_pos).mp h1
    exact_mod_cast h2
  refine ⟨?_, ?_, ?_⟩
  · change ((orbitMultNat o.1 * orbitDegNat o.1 * wLo : ℕ) : ℝ) / SR ≤ _
    rw [Nat.cast_mul, Nat.cast_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hw_lo (by positivity)
  · change _ ≤ ((orbitMultNat o.1 * orbitDegNat o.1 * wHi : ℕ) : ℝ) / SR
    rw [Nat.cast_mul, Nat.cast_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hw_hi (by positivity)
  · by_cases ho0 : o.1 = 0
    · simp [res, b3x3OrbitBounds, ho0]
    · have hcond : (o.1 == 0) = false := by simp [ho0]
      change ((if o.1 == 0 then 0 else orbitMultNat o.1 * min (negMulLogLo wLo) (negMulLogLo wHi) : ℕ) : ℝ) / SR ≤ _
      rw [hcond, if_pos ho0]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_mul, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [Nat.cast_min, min_div_nonneg SR_pos.le]
      have hmin := negMulLog_min_le (by positivity) hw_lo hw_hi
      exact le_trans (min_le_min (negMulLogLo_sound hwLoS) (negMulLogLo_sound hwHiS)) hmin

private lemma b3x3SumOrbits_sound {qLo qHi : ℕ} {q : ℝ}
    (hq1 : (qLo : ℝ) / SR ≤ q) (hq2 : q ≤ (qHi : ℝ) / SR) (hqHiS : qHi ≤ S) :
    let pqLo := mulLo qLo (S - qHi)
    let pqHi := mulHi qHi (S - qLo)
    let res := b3x3SumOrbits qLo qHi pqLo pqHi 26
    (res.1 : ℝ) / SR ≤
      (∑ T : Finset (Fin 9), (T.card : ℝ) *
        ((q * (1 - q)) ^ T.card * qPolyEval b3x3Gate T q ^ 2)) ∧
    (∑ T : Finset (Fin 9), (T.card : ℝ) *
      ((q * (1 - q)) ^ T.card * qPolyEval b3x3Gate T q ^ 2)) ≤ (res.2.1 : ℝ) / SR ∧
    (res.2.2 : ℝ) / SR ≤
      (∑ T : Finset (Fin 9), if T ≠ ∅ then
        negMulLog ((q * (1 - q)) ^ T.card * qPolyEval b3x3Gate T q ^ 2) else 0) := by
  intro pqLo pqHi
  rw [b3x3_Istd_eq q, b3x3_Hq_eq q]
  have haux : ∀ k : ℕ, k ≤ 26 →
      let r := b3x3SumOrbits qLo qHi pqLo pqHi k
      (r.1 : ℝ) / SR ≤
        (∑ o ∈ Finset.univ.filter (fun o : Fin 26 => o.1 < k),
          (orbitMultNat o.1 : ℝ) * (orbitDegNat o.1 : ℝ) *
            ((q * (1 - q)) ^ orbitDegNat o.1 * (certOrbitPoly o.1).eval q ^ 2)) ∧
      (∑ o ∈ Finset.univ.filter (fun o : Fin 26 => o.1 < k),
        (orbitMultNat o.1 : ℝ) * (orbitDegNat o.1 : ℝ) *
          ((q * (1 - q)) ^ orbitDegNat o.1 * (certOrbitPoly o.1).eval q ^ 2)) ≤ (r.2.1 : ℝ) / SR ∧
      (r.2.2 : ℝ) / SR ≤
        (∑ o ∈ Finset.univ.filter (fun o : Fin 26 => o.1 < k),
          if o.1 ≠ 0 then
            (orbitMultNat o.1 : ℝ) *
              negMulLog ((q * (1 - q)) ^ orbitDegNat o.1 * (certOrbitPoly o.1).eval q ^ 2)
          else 0) := by
    intro k
    induction k with
    | zero => intro _; simp [b3x3SumOrbits]
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      let ok : Fin 26 := ⟨k, by omega⟩
      have hterm := b3x3OrbitBounds_sound hq1 hq2 hqHiS ok
      have hfilt : (Finset.univ.filter fun o : Fin 26 => o.1 < k + 1) =
          insert ok (Finset.univ.filter fun o : Fin 26 => o.1 < k) := by
        ext o; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          ok, Fin.ext_iff]; omega
      have hnot : ok ∉ Finset.univ.filter (fun o : Fin 26 => o.1 < k) := by simp [ok]
      dsimp only [b3x3SumOrbits]
      rw [hfilt, Finset.sum_insert hnot, Finset.sum_insert hnot]
      refine ⟨?_, ?_, ?_⟩
      · rw [Nat.cast_add, add_div]
        linarith [hterm.1, hprev.1]
      · rw [Nat.cast_add, add_div]
        linarith [hterm.2.1, hprev.2.1]
      · rw [Nat.cast_add, add_div]
        linarith [hterm.2.2, hprev.2.2]
  have h26 := haux 26 le_rfl
  have huniv : (Finset.univ.filter fun o : Fin 26 => o.1 < 26) = Finset.univ := by
    ext o; simp
  simpa [huniv] using h26

/-! ### Step Runner for `B3x3`, `B3x3*`, and `OR_2` -/

private inductive StepOp
  | b3x3
  | b3x3Dual
  | or2

private def b3x3OrbitBoundsFast (pwLo pwHi pqPwLo pqPwHi : Pow10) (o : ℕ) : ℕ × ℕ × ℕ :=
  let k := orbitDegNat o
  let mult := orbitMultNat o
  let P := certOrbitPoly o
  let aLo := evalPolyPosWith P pwLo
  let aHi := evalPolyPosWith P pwHi
  let bLo := evalPolyNegWith P pwLo
  let bHi := evalPolyNegWith P pwHi
  let xLo := max (aLo - bHi) (bLo - aHi)
  let xHi := max (aHi - bLo) (bHi - aLo)
  let wLo := mulLo (pqPwLo.get k) (mulLo xLo xLo)
  let wHi := min S (mulHi (pqPwHi.get k) (mulHi xHi xHi))
  let iLo := mult * k * wLo
  let iHi := mult * k * wHi
  let hLo := if o == 0 then 0 else mult * min (negMulLogLo wLo) (negMulLogLo wHi)
  (iLo, iHi, hLo)

private def b3x3SumOrbitsFast (pwLo pwHi pqPwLo pqPwHi : Pow10) : ℕ → ℕ × ℕ × ℕ
  | 0 => (0, 0, 0)
  | n + 1 =>
    let r := b3x3SumOrbitsFast pwLo pwHi pqPwLo pqPwHi n
    let t := b3x3OrbitBoundsFast pwLo pwHi pqPwLo pqPwHi n
    (r.1 + t.1, r.2.1 + t.2.1, r.2.2 + t.2.2)

private lemma orbitDegNat_le_9 (o : ℕ) : orbitDegNat o ≤ 9 := by
  dsimp [orbitDegNat]; split <;> omega

private lemma b3x3OrbitBoundsFast_eq (qLo qHi pqLo pqHi o : ℕ) :
    b3x3OrbitBoundsFast (mkPow10Lo qLo) (mkPow10Hi qHi) (mkPow10Lo pqLo) (mkPow10Hi pqHi) o =
      b3x3OrbitBounds qLo qHi pqLo pqHi o := by
  dsimp only [b3x3OrbitBoundsFast, b3x3OrbitBounds]
  rw [evalPolyPosWith_lo, evalPolyPosWith_hi, evalPolyNegWith_lo, evalPolyNegWith_hi,
    mkPow10Lo_get_eq pqLo (orbitDegNat_le_9 o), mkPow10Hi_get_eq pqHi (orbitDegNat_le_9 o)]

private lemma b3x3SumOrbitsFast_eq (qLo qHi pqLo pqHi : ℕ) : ∀ n : ℕ,
    b3x3SumOrbitsFast (mkPow10Lo qLo) (mkPow10Hi qHi) (mkPow10Lo pqLo) (mkPow10Hi pqHi) n =
      b3x3SumOrbits qLo qHi pqLo pqHi n
  | 0 => rfl
  | n + 1 => by
    dsimp [b3x3SumOrbitsFast, b3x3SumOrbits]
    rw [b3x3SumOrbitsFast_eq qLo qHi pqLo pqHi n, b3x3OrbitBoundsFast_eq]

private def stepB3x3Calc (qLo qHi : ℕ) : ℕ × ℕ × ℕ × ℕ × Bool :=
  let pwLo := mkPow10Lo qLo
  let pwHi := mkPow10Hi qHi
  let qoLo := evalPolyPosWith qOutPoly pwLo - evalPolyNegWith qOutPoly (mkPow10Hi qLo)
  let qoHi := evalPolyPosWith qOutPoly pwHi - evalPolyNegWith qOutPoly (mkPow10Lo qHi)
  let pqLo := mulLo qLo (S - qHi)
  let pqHi := mulHi qHi (S - qLo)
  let pqPwLo := mkPow10Lo pqLo
  let pqPwHi := mkPow10Hi pqHi
  let vLo := 4 * pqLo
  let vOutLo := 4 * mulLo qoLo (S - qoHi)
  let sums := b3x3SumOrbitsFast pwLo pwHi pqPwLo pqPwHi 26
  let iLo := sums.1
  let iHi := sums.2.1
  let hLo := sums.2.2
  let logInv := logInvHi vLo
  let hDiv := divLo hLo iHi
  let multLo := divLo vOutLo iHi
  let deltaLo := hDiv - logInv
  let ok := decide (0 < qoLo) && decide (qoHi < S) && decide (0 < iLo) &&
            decide (0 < iHi) && decide (0 < vLo) && decide (vLo ≤ S) &&
            decide (S < 2 * vLo) && decide (logInv ≤ hDiv)
  (qoLo, qoHi, multLo, deltaLo, ok)

private def stepOr2Calc (qLo qHi : ℕ) : ℕ × ℕ × ℕ × ℕ × Bool :=
  let qoLo := mulLo qLo qLo
  let qoHi := mulHi qHi qHi
  let pqLo := mulLo qLo (S - qHi)
  let pqHi := mulHi qHi (S - qLo)
  let vLo := 4 * pqLo
  let vOutLo := 4 * mulLo qoLo (S - qoHi)
  let w1Lo := 4 * mulLo (mulLo qLo qLo) pqLo
  let w1Hi := min S (4 * mulHi (mulHi qHi qHi) pqHi)
  let w2Lo := 4 * mulLo pqLo pqLo
  let w2Hi := min S (4 * mulHi pqHi pqHi)
  let iLo := 2 * w1Lo + 2 * w2Lo
  let iHi := 2 * w1Hi + 2 * w2Hi
  let hLo := 2 * min (negMulLogLo w1Lo) (negMulLogLo w1Hi) +
             min (negMulLogLo w2Lo) (negMulLogLo w2Hi)
  let logInv := logInvHi vLo
  let hDiv := divLo hLo iHi
  let multLo := divLo vOutLo iHi
  let deltaLo := hDiv - logInv
  let ok := decide (0 < qoLo) && decide (qoHi < S) && decide (0 < iLo) &&
            decide (0 < iHi) && decide (0 < vLo) && decide (vLo ≤ S) &&
            decide (S < 2 * vLo) && decide (logInv ≤ hDiv)
  (qoLo, qoHi, multLo, deltaLo, ok)

private def runStep (op : StepOp) (st : ℕ × ℕ × ℕ × ℕ × Bool) : ℕ × ℕ × ℕ × ℕ × Bool :=
  let (qLo, qHi, rLo, kLo, okPrev) := st
  let res := match op with
    | StepOp.b3x3 => stepB3x3Calc qLo qHi
    | StepOp.b3x3Dual =>
      let r := stepB3x3Calc (S - qHi) (S - qLo)
      (S - r.2.1, S - r.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2)
    | StepOp.or2 => stepOr2Calc qLo qHi
  let (qoLo, qoHi, multLo, deltaLo, okStep) := res
  (qoLo, qoHi, mulLo rLo multLo, kLo + mulLo rLo deltaLo, okPrev && okStep)

private def runSteps : List StepOp → ℕ × ℕ × ℕ × ℕ × Bool → ℕ × ℕ × ℕ × ℕ × Bool
  | [], st => st
  | op :: ops, st => runSteps ops (runStep op st)

private def opArity : StepOp → ℕ
  | StepOp.b3x3 => 9
  | StepOp.b3x3Dual => 9
  | StepOp.or2 => 2

private def applyOp (op : StepOp) {n : ℕ} (f : (Fin n → Bool) → Bool) :
    (Fin (opArity op * n) → Bool) → Bool :=
  match op with
  | StepOp.b3x3 => blockCompose b3x3Gate f
  | StepOp.b3x3Dual => blockCompose (dualGate b3x3Gate) f
  | StepOp.or2 => blockCompose or2Gate f

private def opsDim : List StepOp → ℕ → ℕ
  | [], n => n
  | op :: ops, n => opsDim ops (opArity op * n)

private def applyOps : (ops : List StepOp) → {n : ℕ} → ((Fin n → Bool) → Bool) →
    (Fin (opsDim ops n) → Bool) → Bool
  | [], _, f => f
  | op :: ops, _, f => applyOps ops (applyOp op f)

private def StepState (qLo qHi rLo kLo : ℕ) {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  Monotone f ∧
  0 < totalInfluence f ∧
  (qLo : ℝ) / SR ≤ (1 + OMA.S_wpc_entropy_influence_conjecture.fourier f ∅) / 2 ∧
  (1 + OMA.S_wpc_entropy_influence_conjecture.fourier f ∅) / 2 ≤ (qHi : ℝ) / SR ∧
  0 < qLo ∧ qHi < S ∧
  (rLo : ℝ) / SR ≤
    (4 * ((1 + OMA.S_wpc_entropy_influence_conjecture.fourier f ∅) / 2) *
      (1 - (1 + OMA.S_wpc_entropy_influence_conjecture.fourier f ∅) / 2)) / totalInfluence f ∧
  (kLo : ℝ) / SR ≤
    (∑ T : Finset (Fin n),
      if T ≠ ∅ then negMulLog (OMA.S_wpc_entropy_influence_conjecture.fourier f T ^ 2) else 0) /
      totalInfluence f

private lemma step_update_from_bounds {m n : ℕ} (G : (Fin m → Bool) → Bool)
    (f : (Fin n → Bool) → Bool) (hGmono : Monotone G)
    {qLo qHi rLo kLo qoLo qoHi multLo deltaLo : ℕ}
    (hst : StepState qLo qHi rLo kLo f)
    (hqoLo_pos : 0 < qoLo) (hqoHi_lt : qoHi < S)
    (hIstd_pos : 0 < ∑ T : Finset (Fin m), (T.card : ℝ) *
      (((((1 + OMA.S_wpc_entropy_influence_conjecture.fourier f ∅) / 2) *
        (1 - (1 + OMA.S_wpc_entropy_influence_conjecture.fourier f ∅) / 2)) ^ T.card) *
        qPolyEval G T ((1 + OMA.S_wpc_entropy_influence_conjecture.fourier f ∅) / 2) ^ 2))
    (hqo_lo : (qoLo : ℝ) / SR ≤
      (1 + qPolyEval G ∅ ((1 + OMA.S_wpc_entropy_influence_conjecture.fourier f ∅) / 2)) / 2)
    (hqo_hi :
      (1 + qPolyEval G ∅ ((1 + OMA.S_wpc_entropy_influence_conjecture.fourier f ∅) / 2)) / 2 ≤
        (qoHi : ℝ) / SR)
    (hmult : (multLo : ℝ) / SR ≤
      (4 * ((1 + qPolyEval G ∅ ((1 + OMA.S_wpc_entropy_influence_conjecture.fourier f ∅) / 2)) / 2) *
        (1 - (1 + qPolyEval G ∅ ((1 + OMA.S_wpc_entropy_influence_conjecture.fourier f ∅) / 2)) / 2)) /
      (∑ T : Finset (Fin m), (T.card : ℝ) *
        (((((1 + OMA.S_wpc_entropy_influence_conjecture.fourier f ∅) / 2) *
          (1 - (1 + OMA.S_wpc_entropy_influence_conjecture.fourier f ∅) / 2)) ^ T.card) *
          qPolyEval G T ((1 + OMA.S_wpc_entropy_influence_conjecture.fourier f ∅) / 2) ^ 2)))
    (hdelta : (deltaLo : ℝ) / SR ≤
      (∑ T : Finset (Fin m), if T ≠ ∅ then negMulLog
        (((((1 + OMA.S_wpc_entropy_influence_conjecture.fourier f ∅) / 2) *
          (1 - (1 + OMA.S_wpc_entropy_influence_conjecture.fourier f ∅) / 2)) ^ T.card) *
          qPolyEval G T ((1 + OMA.S_wpc_entropy_influence_conjecture.fourier f ∅) / 2) ^ 2) else 0) /
      (∑ T : Finset (Fin m), (T.card : ℝ) *
        (((((1 + OMA.S_wpc_entropy_influence_conjecture.fourier f ∅) / 2) *
          (1 - (1 + OMA.S_wpc_entropy_influence_conjecture.fourier f ∅) / 2)) ^ T.card) *
          qPolyEval G T ((1 + OMA.S_wpc_entropy_influence_conjecture.fourier f ∅) / 2) ^ 2)) +
      log (4 * ((1 + OMA.S_wpc_entropy_influence_conjecture.fourier f ∅) / 2) *
        (1 - (1 + OMA.S_wpc_entropy_influence_conjecture.fourier f ∅) / 2))) :
    StepState qoLo qoHi (mulLo rLo multLo) (kLo + mulLo rLo deltaLo) (blockCompose G f) := by
  rcases hst with ⟨hfmono, hIf, hq1, hq2, hqLoPos, hqHiLt, hrLo, hkLo⟩
  set q := (1 + OMA.S_wpc_entropy_influence_conjecture.fourier f ∅) / 2
  set V := 4 * q * (1 - q)
  have hq_pos : 0 < q := lt_of_lt_of_le (div_pos (by exact_mod_cast hqLoPos) SR_pos) hq1
  have hq_lt1 : q < 1 := lt_of_le_of_lt hq2 ((div_lt_one SR_pos).mpr (by exact_mod_cast hqHiLt))
  have hV_pos : 0 < V := by dsimp [V]; nlinarith
  have hcomp := part1_block_composition G f
  dsimp only at hcomp
  have hw_eq : ∀ T : Finset (Fin m),
      V ^ T.card * (∑ U : Finset (Fin m),
        if T ⊆ U then
          OMA.S_wpc_entropy_influence_conjecture.fourier G U * (2 * q - 1) ^ (U.card - T.card)
        else 0) ^ 2 =
      (q * (1 - q)) ^ T.card * qPolyEval G T q ^ 2 := fun T => w_eq_pq_mul_qPolyEval_sq G T q
  have hIstd_eq : (∑ T : Finset (Fin m), (T.card : ℝ) *
      (V ^ T.card * (∑ U : Finset (Fin m),
        if T ⊆ U then
          OMA.S_wpc_entropy_influence_conjecture.fourier G U * (2 * q - 1) ^ (U.card - T.card)
        else 0) ^ 2)) =
      ∑ T : Finset (Fin m), (T.card : ℝ) * ((q * (1 - q)) ^ T.card * qPolyEval G T q ^ 2) := by
    refine Finset.sum_congr rfl fun T _ => by rw [hw_eq T]
  have hHq_eq : (∑ T : Finset (Fin m), if T ≠ ∅ then
      negMulLog (V ^ T.card * (∑ U : Finset (Fin m),
        if T ⊆ U then
          OMA.S_wpc_entropy_influence_conjecture.fourier G U * (2 * q - 1) ^ (U.card - T.card)
        else 0) ^ 2) else 0) =
      ∑ T : Finset (Fin m), if T ≠ ∅ then
        negMulLog ((q * (1 - q)) ^ T.card * qPolyEval G T q ^ 2) else 0 := by
    refine Finset.sum_congr rfl fun T _ => by split_ifs <;> simp [hw_eq T]
  have hF0 : OMA.S_wpc_entropy_influence_conjecture.fourier (blockCompose G f) ∅ =
      qPolyEval G ∅ q := by
    rw [hcomp.2.2.2.1]
    simp [qPolyEval]
    rfl
  have hrec := hcomp.2.2.2.2 hV_pos
  have hIstd_pos' : 0 < ∑ T : Finset (Fin m), (T.card : ℝ) *
      (V ^ T.card * (∑ U : Finset (Fin m),
        if T ⊆ U then
          OMA.S_wpc_entropy_influence_conjecture.fourier G U * (2 * q - 1) ^ (U.card - T.card)
        else 0) ^ 2) := by rw [hIstd_eq]; exact hIstd_pos
  have hIF_pos : 0 < totalInfluence (blockCompose G f) := by
    rw [hrec.1]
    exact mul_pos hIstd_pos' (div_pos hIf hV_pos)
  refine ⟨hcomp.1 hGmono hfmono, hIF_pos, hF0 ▸ hqo_lo, hF0 ▸ hqo_hi, hqoLo_pos, hqoHi_lt, ?_, ?_⟩
  · rw [hF0, hrec.1, hIstd_eq]
    set Istd := ∑ T : Finset (Fin m), (T.card : ℝ) * ((q * (1 - q)) ^ T.card * qPolyEval G T q ^ 2)
    set qOut := (1 + qPolyEval G ∅ q) / 2
    have hVout_eq : (4 * qOut * (1 - qOut)) / (Istd * (totalInfluence f / V)) =
        (V / totalInfluence f) * ((4 * qOut * (1 - qOut)) / Istd) := by
      field_simp [hIstd_pos.ne', hIf.ne', hV_pos.ne']
    rw [hVout_eq]
    exact le_trans (mulLo_sound rLo multLo) (mul_le_mul hrLo hmult (by positivity) (by positivity))
  · rw [hrec.2.2 hIf hIstd_pos', hIstd_eq, hHq_eq, Nat.cast_add, add_div]
    refine add_le_add hkLo ?_
    exact le_trans (mulLo_sound rLo deltaLo)
      (mul_le_mul hrLo hdelta (by positivity) (by positivity))

private lemma stepB3x3Calc_sound {qLo qHi : ℕ} {q : ℝ}
    (hq1 : (qLo : ℝ) / SR ≤ q) (hq2 : q ≤ (qHi : ℝ) / SR) (hqHiLt : qHi < S)
    (hok : (stepB3x3Calc qLo qHi).2.2.2.2 = true) :
    let res := stepB3x3Calc qLo qHi
    let Istd := ∑ T : Finset (Fin 9), (T.card : ℝ) *
      ((q * (1 - q)) ^ T.card * qPolyEval b3x3Gate T q ^ 2)
    let Hq := ∑ T : Finset (Fin 9), if T ≠ ∅ then
      negMulLog ((q * (1 - q)) ^ T.card * qPolyEval b3x3Gate T q ^ 2) else 0
    0 < res.1 ∧ res.2.1 < S ∧ 0 < Istd ∧
    (res.1 : ℝ) / SR ≤ (1 + qPolyEval b3x3Gate ∅ q) / 2 ∧
    (1 + qPolyEval b3x3Gate ∅ q) / 2 ≤ (res.2.1 : ℝ) / SR ∧
    (res.2.2.1 : ℝ) / SR ≤
      (4 * ((1 + qPolyEval b3x3Gate ∅ q) / 2) * (1 - (1 + qPolyEval b3x3Gate ∅ q) / 2)) / Istd ∧
    (res.2.2.2.1 : ℝ) / SR ≤ Hq / Istd + log (4 * q * (1 - q)) := by
  intro res Istd Hq
  have hsumsEq : b3x3SumOrbitsFast (mkPow10Lo qLo) (mkPow10Hi qHi)
      (mkPow10Lo (mulLo qLo (S - qHi))) (mkPow10Hi (mulHi qHi (S - qLo))) 26 =
      b3x3SumOrbits qLo qHi (mulLo qLo (S - qHi)) (mulHi qHi (S - qLo)) 26 :=
    b3x3SumOrbitsFast_eq qLo qHi (mulLo qLo (S - qHi)) (mulHi qHi (S - qLo)) 26
  have hqHiS : qHi ≤ S := hqHiLt.le
  have hsums := b3x3SumOrbits_sound hq1 hq2 hqHiS
  dsimp only at hsums
  rcases hsumsDef : b3x3SumOrbits qLo qHi (mulLo qLo (S - qHi)) (mulHi qHi (S - qLo)) 26 with
    ⟨iLo, iHi, hLo⟩
  rw [hsumsDef] at hsumsEq hsums
  dsimp only [res, stepB3x3Calc] at hok ⊢
  rw [hsumsEq, evalPolyPosWith_lo, evalPolyPosWith_hi, evalPolyNegWith_lo, evalPolyNegWith_hi] at hok ⊢
  change _ at hok ⊢
  dsimp only at hok hsums ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨hqoLoPos, hqoHiLt⟩, hiLoPos⟩, hiHiPos⟩, hvLoPos⟩, hvLoS⟩, h2vLo⟩, hlogLe⟩
  have hq0 : 0 ≤ q := le_trans (by positivity) hq1
  have hqLe1 : q ≤ 1 := le_trans hq2 (by rw [div_le_one SR_pos]; exact_mod_cast hqHiS)
  have hqOutLo : (evalQOutLo qLo : ℝ) / SR ≤ (1 + qPolyEval b3x3Gate ∅ q) / 2 := by
    rw [b3x3_qOut_eq]; exact evalQOutLo_sound hq1 hqLe1
  have hqOutHi : (1 + qPolyEval b3x3Gate ∅ q) / 2 ≤ (evalQOutHi qHi : ℝ) / SR := by
    rw [b3x3_qOut_eq]; exact evalQOutHi_sound hq0 hq2 hqHiS
  have hIstd_pos : 0 < Istd :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast hiLoPos) SR_pos) hsums.1
  have hIstd_le : Istd ≤ (iHi : ℝ) / SR := hsums.2.1
  have hHq_ge : (hLo : ℝ) / SR ≤ Hq := hsums.2.2
  have hqoHiLe : evalQOutHi qHi ≤ S := hqoHiLt.le
  have h1qo_lo : ((S - evalQOutHi qHi : ℕ) : ℝ) / SR ≤ 1 - (1 + qPolyEval b3x3Gate ∅ q) / 2 := by
    rw [Nat.cast_sub hqoHiLe, sub_div, div_self SR_pos.ne']; linarith
  have hVout_lo : ((4 * mulLo (evalQOutLo qLo) (S - evalQOutHi qHi) : ℕ) : ℝ) / SR ≤
      4 * ((1 + qPolyEval b3x3Gate ∅ q) / 2) * (1 - (1 + qPolyEval b3x3Gate ∅ q) / 2) := by
    rw [Nat.cast_mul, mul_div_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact le_trans (mulLo_sound _ _)
      (mul_le_mul hqOutLo h1qo_lo (by positivity) (le_trans (by positivity) hqOutLo))
  have h1q_lo : ((S - qHi : ℕ) : ℝ) / SR ≤ 1 - q := by
    rw [Nat.cast_sub hqHiS, sub_div, div_self SR_pos.ne']; linarith
  have hV_lo : ((4 * mulLo qLo (S - qHi) : ℕ) : ℝ) / SR ≤ 4 * q * (1 - q) := by
    rw [Nat.cast_mul, mul_div_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact le_trans (mulLo_sound _ _) (mul_le_mul hq1 h1q_lo (by positivity) hq0)
  have hV_pos : 0 < 4 * q * (1 - q) :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast hvLoPos) SR_pos) hV_lo
  have hlogV : -((logInvHi (4 * mulLo qLo (S - qHi)) : ℝ) / SR) ≤ log (4 * q * (1 - q)) := by
    have h1 := logInvHi_sound hvLoPos hvLoS h2vLo
    have h2 : log (((4 * mulLo qLo (S - qHi) : ℕ) : ℝ) / SR) ≤ log (4 * q * (1 - q)) :=
      log_le_log (div_pos (by exact_mod_cast hvLoPos) SR_pos) hV_lo
    have hvne : ((4 * mulLo qLo (S - qHi) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hvLoPos.ne'
    have h3 : log (SR / ((4 * mulLo qLo (S - qHi) : ℕ) : ℝ)) =
        -log (((4 * mulLo qLo (S - qHi) : ℕ) : ℝ) / SR) := by
      rw [log_div SR_pos.ne' hvne, log_div hvne SR_pos.ne']; ring
    linarith
  refine ⟨hqoLoPos, hqoHiLt, hIstd_pos, hqOutLo, hqOutHi, ?_, ?_⟩
  · exact le_trans (divLo_ratio_sound _ hiHiPos)
      (div_le_div₀ (le_trans (by positivity) hVout_lo) hVout_lo hIstd_pos hIstd_le)
  · rw [Nat.cast_sub hlogLe, sub_div]
    have hdiv : (divLo hLo iHi : ℝ) / SR ≤ Hq / Istd :=
      le_trans (divLo_ratio_sound _ hiHiPos)
        (div_le_div₀ (le_trans (by positivity) hHq_ge) hHq_ge hIstd_pos hIstd_le)
    linarith

private lemma qPolyEval_dualGate {m : ℕ} (G : (Fin m → Bool) → Bool)
    (T : Finset (Fin m)) (q : ℝ) :
    qPolyEval (dualGate G) T q = -(-1 : ℝ) ^ T.card * qPolyEval G T (1 - q) := by
  dsimp [qPolyEval]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  split_ifs with hTU
  · rw [fourier_dualGate G U]
    have h2 : 2 * q - 1 = -(2 * (1 - q) - 1) := by ring
    rw [h2, neg_pow (2 * (1 - q) - 1)]
    have hadd : T.card + (U.card - T.card) = U.card := Nat.add_sub_of_le (Finset.card_le_card hTU)
    have hsign : (-1 : ℝ) ^ T.card * (-1 : ℝ) ^ (U.card - T.card) = (-1 : ℝ) ^ U.card := by
      rw [← pow_add, hadd]
    have hsq : ((-1 : ℝ) ^ (U.card - T.card)) * ((-1 : ℝ) ^ (U.card - T.card)) = 1 := by
      rw [← mul_pow]; norm_num
    calc
      (2 : ℝ) ^ T.card * (-(-1 : ℝ) ^ U.card * OMA.S_wpc_entropy_influence_conjecture.fourier G U *
          ((-1 : ℝ) ^ (U.card - T.card) * (2 * (1 - q) - 1) ^ (U.card - T.card)))
        = -(((-1 : ℝ) ^ T.card * (-1 : ℝ) ^ (U.card - T.card)) * (-1 : ℝ) ^ (U.card - T.card)) *
            ((2 : ℝ) ^ T.card * (OMA.S_wpc_entropy_influence_conjecture.fourier G U *
              (2 * (1 - q) - 1) ^ (U.card - T.card))) := by rw [hsign]; ring
      _ = -(-1 : ℝ) ^ T.card * ((2 : ℝ) ^ T.card *
            (OMA.S_wpc_entropy_influence_conjecture.fourier G U *
              (2 * (1 - q) - 1) ^ (U.card - T.card))) := by
          rw [mul_assoc ((-1 : ℝ) ^ T.card), hsq, mul_one]
  · simp

private lemma runStep_sound (op : StepOp) {n : ℕ} (f : (Fin n → Bool) → Bool)
    {qLo qHi rLo kLo : ℕ} (hst : StepState qLo qHi rLo kLo f)
    (hok : (runStep op (qLo, qHi, rLo, kLo, true)).2.2.2.2 = true) :
    let st' := runStep op (qLo, qHi, rLo, kLo, true)
    StepState st'.1 st'.2.1 st'.2.2.1 st'.2.2.2.1 (applyOp op f) := by
  cases op with
  | b3x3 =>
    dsimp only [runStep, applyOp] at hok ⊢
    simp only [Bool.true_and] at hok
    have hb := stepB3x3Calc_sound hst.2.2.1 hst.2.2.2.1 hst.2.2.2.2.2.1 hok
    exact step_update_from_bounds b3x3Gate f monotone_b3x3Gate hst
      hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2
  | b3x3Dual =>
    dsimp only [runStep, applyOp] at hok ⊢
    simp only [Bool.true_and] at hok
    set q := (1 + OMA.S_wpc_entropy_influence_conjecture.fourier f ∅) / 2
    have hq1 : (qLo : ℝ) / SR ≤ q := hst.2.2.1
    have hq2 : q ≤ (qHi : ℝ) / SR := hst.2.2.2.1
    have hqLoPos := hst.2.2.2.2.1
    have hqHiLt := hst.2.2.2.2.2.1
    have h1q1 : ((S - qHi : ℕ) : ℝ) / SR ≤ 1 - q := by
      rw [Nat.cast_sub hqHiLt.le, sub_div, div_self SR_pos.ne']; linarith
    have h1q2 : 1 - q ≤ ((S - qLo : ℕ) : ℝ) / SR := by
      have hqLoS : qLo ≤ S := by
        have hR : (qLo : ℝ) / SR ≤ (qHi : ℝ) / SR := le_trans hq1 hq2
        have : (qLo : ℝ) ≤ (qHi : ℝ) := (div_le_div_iff_of_pos_right SR_pos).mp hR
        have : qLo ≤ qHi := by exact_mod_cast this
        omega
      rw [Nat.cast_sub hqLoS, sub_div, div_self SR_pos.ne']; linarith
    have h1qLt : S - qLo < S := by omega
    have hb := stepB3x3Calc_sound h1q1 h1q2 h1qLt hok
    rcases hresDef : stepB3x3Calc (S - qHi) (S - qLo) with ⟨r1, r2, r3, r4, r5⟩
    rw [hresDef] at hb
    dsimp only at hb ⊢
    have hr1_le_r2 : r1 ≤ r2 := by
      have hR : (r1 : ℝ) / SR ≤ (r2 : ℝ) / SR := le_trans hb.2.2.2.1 hb.2.2.2.2.1
      have hR' : (r1 : ℝ) ≤ (r2 : ℝ) := (div_le_div_iff_of_pos_right SR_pos).mp hR
      exact_mod_cast hR'
    have hr1_le_S : r1 ≤ S := le_trans hr1_le_r2 hb.2.1.le
    have hmonoDual : Monotone (dualGate b3x3Gate) :=
      (part1_block_composition b3x3Gate f).2.1 monotone_b3x3Gate
    have hq0_dual : (1 + qPolyEval (dualGate b3x3Gate) ∅ q) / 2 =
        1 - (1 + qPolyEval b3x3Gate ∅ (1 - q)) / 2 := by
      rw [qPolyEval_dualGate]; simp; ring
    have hw_dual : ∀ T : Finset (Fin 9),
        (q * (1 - q)) ^ T.card * qPolyEval (dualGate b3x3Gate) T q ^ 2 =
        ((1 - q) * (1 - (1 - q))) ^ T.card * qPolyEval b3x3Gate T (1 - q) ^ 2 := fun T => by
      rw [qPolyEval_dualGate]
      have hsq : (-(-1 : ℝ) ^ T.card) ^ 2 = 1 := by
        rw [neg_sq, ← pow_mul, mul_comm, pow_mul]; norm_num
      have h1 : (1 - q) * (1 - (1 - q)) = q * (1 - q) := by ring
      rw [h1, mul_pow (-(-1 : ℝ) ^ T.card), hsq, one_mul]
    have hV_dual : 4 * (1 - q) * (1 - (1 - q)) = 4 * q * (1 - q) := by ring
    have hVout_dual :
        4 * (1 - (1 + qPolyEval b3x3Gate ∅ (1 - q)) / 2) *
          (1 - (1 - (1 + qPolyEval b3x3Gate ∅ (1 - q)) / 2)) =
        4 * ((1 + qPolyEval b3x3Gate ∅ (1 - q)) / 2) *
          (1 - (1 + qPolyEval b3x3Gate ∅ (1 - q)) / 2) := by ring
    refine step_update_from_bounds (dualGate b3x3Gate) f hmonoDual hst
      (Nat.sub_pos_of_lt hb.2.1) (Nat.sub_lt S_pos hb.1) ?_ ?_ ?_ ?_ ?_
    · change 0 < ∑ T : Finset (Fin 9), (T.card : ℝ) *
        ((q * (1 - q)) ^ T.card * qPolyEval (dualGate b3x3Gate) T q ^ 2)
      simp_rw [hw_dual]
      exact hb.2.2.1
    · change _ ≤ (1 + qPolyEval (dualGate b3x3Gate) ∅ q) / 2
      rw [hq0_dual, Nat.cast_sub hb.2.1.le, sub_div, div_self SR_pos.ne']
      linarith [hb.2.2.2.2.1]
    · change (1 + qPolyEval (dualGate b3x3Gate) ∅ q) / 2 ≤ _
      rw [hq0_dual, Nat.cast_sub hr1_le_S, sub_div, div_self SR_pos.ne']
      linarith [hb.2.2.2.1]
    · change _ ≤ (4 * ((1 + qPolyEval (dualGate b3x3Gate) ∅ q) / 2) *
        (1 - (1 + qPolyEval (dualGate b3x3Gate) ∅ q) / 2)) /
        (∑ T : Finset (Fin 9), (T.card : ℝ) *
          ((q * (1 - q)) ^ T.card * qPolyEval (dualGate b3x3Gate) T q ^ 2))
      simp_rw [hw_dual, hq0_dual, hVout_dual]
      exact hb.2.2.2.2.2.1
    · change _ ≤ (∑ T : Finset (Fin 9), if T ≠ ∅ then
        negMulLog ((q * (1 - q)) ^ T.card * qPolyEval (dualGate b3x3Gate) T q ^ 2) else 0) /
        (∑ T : Finset (Fin 9), (T.card : ℝ) *
          ((q * (1 - q)) ^ T.card * qPolyEval (dualGate b3x3Gate) T q ^ 2)) +
        log (4 * q * (1 - q))
      simp_rw [hw_dual, ← hV_dual]
      exact hb.2.2.2.2.2.2
  | or2 =>
    dsimp only [runStep, applyOp, stepOr2Calc] at hok ⊢
    simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨⟨hqoLoPos, hqoHiLt⟩, hiLoPos⟩, hiHiPos⟩, hvLoPos⟩, hvLoS⟩, h2vLo⟩, hlogLe⟩
    set q := (1 + OMA.S_wpc_entropy_influence_conjecture.fourier f ∅) / 2
    have hq1 : (qLo : ℝ) / SR ≤ q := hst.2.2.1
    have hq2 : q ≤ (qHi : ℝ) / SR := hst.2.2.2.1
    have hqHiS : qHi ≤ S := hst.2.2.2.2.2.1.le
    have hq0 : 0 ≤ q := le_trans (by positivity) hq1
    have hqLe1 : q ≤ 1 := le_trans hq2 (by rw [div_le_one SR_pos]; exact_mod_cast hqHiS)
    have hqLoLeHi : qLo ≤ qHi := by
      have : (qLo : ℝ) / SR ≤ (qHi : ℝ) / SR := le_trans hq1 hq2
      have hR : (qLo : ℝ) ≤ (qHi : ℝ) := (div_le_div_iff_of_pos_right SR_pos).mp this
      exact_mod_cast hR
    have h1q_lo : ((S - qHi : ℕ) : ℝ) / SR ≤ 1 - q := by
      rw [Nat.cast_sub hqHiS, sub_div, div_self SR_pos.ne']; linarith
    have h1q_hi : 1 - q ≤ ((S - qLo : ℕ) : ℝ) / SR := by
      rw [Nat.cast_sub (le_trans hqLoLeHi hqHiS), sub_div, div_self SR_pos.ne']; linarith
    have hpq_lo : (mulLo qLo (S - qHi) : ℝ) / SR ≤ q * (1 - q) :=
      le_trans (mulLo_sound _ _) (mul_le_mul hq1 h1q_lo (by positivity) hq0)
    have hpq_hi : q * (1 - q) ≤ (mulHi qHi (S - qLo) : ℝ) / SR :=
      le_trans (mul_le_mul hq2 h1q_hi (sub_nonneg.mpr hqLe1) (by positivity)) (mulHi_sound _ _)
    have hqo_eq : (1 + qPolyEval or2Gate ∅ q) / 2 = q ^ 2 := by rw [or2_qPolyEval_empty]; ring
    have hqoLo : (mulLo qLo qLo : ℝ) / SR ≤ q ^ 2 := by
      rw [sq]; exact le_trans (mulLo_sound _ _) (mul_le_mul hq1 hq1 (by positivity) hq0)
    have hqoHi : q ^ 2 ≤ (mulHi qHi qHi : ℝ) / SR := by
      rw [sq]; exact le_trans (mul_le_mul hq2 hq2 hq0 (by positivity)) (mulHi_sound _ _)
    have hw1_le1 : 4 * q ^ 3 * (1 - q) ≤ 1 := by
      have h := w_le_one or2Gate ({0} : Finset (Fin 2)) hq0 hqLe1
      rw [or2_qPolyEval_0, Finset.card_singleton, pow_one] at h
      linarith
    have hw2_le1 : 4 * q ^ 2 * (1 - q) ^ 2 ≤ 1 := by
      have h := w_le_one or2Gate ({0, 1} : Finset (Fin 2)) hq0 hqLe1
      have hc : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
      rw [or2_qPolyEval_01, hc] at h
      linarith
    set w1Lo := 4 * mulLo (mulLo qLo qLo) (mulLo qLo (S - qHi))
    set w1Hi := min S (4 * mulHi (mulHi qHi qHi) (mulHi qHi (S - qLo)))
    set w2Lo := 4 * mulLo (mulLo qLo (S - qHi)) (mulLo qLo (S - qHi))
    set w2Hi := min S (4 * mulHi (mulHi qHi (S - qLo)) (mulHi qHi (S - qLo)))
    have hw1_lo : (w1Lo : ℝ) / SR ≤ 4 * q ^ 3 * (1 - q) := by
      dsimp [w1Lo]; rw [Nat.cast_mul, mul_div_assoc]
      have h1 : (mulLo (mulLo qLo qLo) (mulLo qLo (S - qHi)) : ℝ) / SR ≤ q ^ 2 * (q * (1 - q)) :=
        le_trans (mulLo_sound _ _) (mul_le_mul hqoLo hpq_lo (by positivity) (by positivity))
      linarith
    have hw1_hi : 4 * q ^ 3 * (1 - q) ≤ (w1Hi : ℝ) / SR := by
      dsimp [w1Hi]
      rw [Nat.cast_min, min_div_nonneg SR_pos.le, div_self SR_pos.ne']
      refine le_min hw1_le1 ?_
      rw [Nat.cast_mul, mul_div_assoc]
      have h1 : q ^ 2 * (q * (1 - q)) ≤ (mulHi (mulHi qHi qHi) (mulHi qHi (S - qLo)) : ℝ) / SR :=
        le_trans (mul_le_mul hqoHi hpq_hi (mul_nonneg hq0 (sub_nonneg.mpr hqLe1)) (by positivity))
          (mulHi_sound _ _)
      linarith
    have hw2_lo : (w2Lo : ℝ) / SR ≤ 4 * q ^ 2 * (1 - q) ^ 2 := by
      dsimp [w2Lo]; rw [Nat.cast_mul, mul_div_assoc]
      have h1 : (mulLo (mulLo qLo (S - qHi)) (mulLo qLo (S - qHi)) : ℝ) / SR ≤
          (q * (1 - q)) * (q * (1 - q)) :=
        le_trans (mulLo_sound _ _) (mul_le_mul hpq_lo hpq_lo (by positivity) (by positivity))
      linarith
    have hw2_hi : 4 * q ^ 2 * (1 - q) ^ 2 ≤ (w2Hi : ℝ) / SR := by
      dsimp [w2Hi]
      rw [Nat.cast_min, min_div_nonneg SR_pos.le, div_self SR_pos.ne']
      refine le_min hw2_le1 ?_
      rw [Nat.cast_mul, mul_div_assoc]
      have h1 : (q * (1 - q)) * (q * (1 - q)) ≤
          (mulHi (mulHi qHi (S - qLo)) (mulHi qHi (S - qLo)) : ℝ) / SR :=
        le_trans (mul_le_mul hpq_hi hpq_hi (mul_nonneg hq0 (sub_nonneg.mpr hqLe1)) (by positivity))
          (mulHi_sound _ _)
      linarith
    have hw1LoS : w1Lo ≤ S := by
      have : (w1Lo : ℝ) ≤ SR := (div_le_one SR_pos).mp (le_trans hw1_lo hw1_le1)
      exact_mod_cast this
    have hw2LoS : w2Lo ≤ S := by
      have : (w2Lo : ℝ) ≤ SR := (div_le_one SR_pos).mp (le_trans hw2_lo hw2_le1)
      exact_mod_cast this
    have hIstd_lo : ((2 * w1Lo + 2 * w2Lo : ℕ) : ℝ) / SR ≤
        2 * (4 * q ^ 3 * (1 - q)) + 2 * (4 * q ^ 2 * (1 - q) ^ 2) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_div, mul_div_assoc]
      linarith
    have hIstd_hi : 2 * (4 * q ^ 3 * (1 - q)) + 2 * (4 * q ^ 2 * (1 - q) ^ 2) ≤
        ((2 * w1Hi + 2 * w2Hi : ℕ) : ℝ) / SR := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_div, mul_div_assoc]
      linarith
    have hIstd_pos : 0 < 2 * (4 * q ^ 3 * (1 - q)) + 2 * (4 * q ^ 2 * (1 - q) ^ 2) :=
      lt_of_lt_of_le (div_pos (by exact_mod_cast hiLoPos) SR_pos) hIstd_lo
    have hHq_lo : ((2 * min (negMulLogLo w1Lo) (negMulLogLo w1Hi) +
        min (negMulLogLo w2Lo) (negMulLogLo w2Hi) : ℕ) : ℝ) / SR ≤
        2 * negMulLog (4 * q ^ 3 * (1 - q)) + negMulLog (4 * q ^ 2 * (1 - q) ^ 2) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_div, mul_div_assoc,
        Nat.cast_min, min_div_nonneg SR_pos.le]
      have h1 := le_trans (min_le_min (negMulLogLo_sound hw1LoS) (negMulLogLo_sound (min_le_left _ _)))
        (negMulLog_min_le (by positivity) hw1_lo hw1_hi)
      have h2 := le_trans (min_le_min (negMulLogLo_sound hw2LoS) (negMulLogLo_sound (min_le_left _ _)))
        (negMulLog_min_le (by positivity) hw2_lo hw2_hi)
      linarith
    have h1qo_lo : ((S - mulHi qHi qHi : ℕ) : ℝ) / SR ≤ 1 - q ^ 2 := by
      rw [Nat.cast_sub hqoHiLt.le, sub_div, div_self SR_pos.ne']; linarith
    have hVout_lo : ((4 * mulLo (mulLo qLo qLo) (S - mulHi qHi qHi) : ℕ) : ℝ) / SR ≤
        4 * q ^ 2 * (1 - q ^ 2) := by
      rw [Nat.cast_mul, mul_div_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact le_trans (mulLo_sound _ _) (mul_le_mul hqoLo h1qo_lo (by positivity) (by positivity))
    have hV_lo : ((4 * mulLo qLo (S - qHi) : ℕ) : ℝ) / SR ≤ 4 * q * (1 - q) := by
      rw [Nat.cast_mul, mul_div_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact le_trans (mulLo_sound _ _) (mul_le_mul hq1 h1q_lo (by positivity) hq0)
    have hlogV : -((logInvHi (4 * mulLo qLo (S - qHi)) : ℝ) / SR) ≤ log (4 * q * (1 - q)) := by
      have h1 := logInvHi_sound hvLoPos hvLoS h2vLo
      have h2 : log (((4 * mulLo qLo (S - qHi) : ℕ) : ℝ) / SR) ≤ log (4 * q * (1 - q)) :=
        log_le_log (div_pos (by exact_mod_cast hvLoPos) SR_pos) hV_lo
      have hvne : ((4 * mulLo qLo (S - qHi) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hvLoPos.ne'
      have h3 : log (SR / ((4 * mulLo qLo (S - qHi) : ℕ) : ℝ)) =
          -log (((4 * mulLo qLo (S - qHi) : ℕ) : ℝ) / SR) := by
        rw [log_div SR_pos.ne' hvne, log_div hvne SR_pos.ne']; ring
      linarith
    refine step_update_from_bounds or2Gate f monotone_or2Gate hst hqoLoPos hqoHiLt ?_ ?_ ?_ ?_ ?_
    · change 0 < ∑ T : Finset (Fin 2), (T.card : ℝ) *
        ((q * (1 - q)) ^ T.card * qPolyEval or2Gate T q ^ 2)
      rw [or2_Istd]; exact hIstd_pos
    · change _ ≤ (1 + qPolyEval or2Gate ∅ q) / 2
      rw [hqo_eq]; exact hqoLo
    · change (1 + qPolyEval or2Gate ∅ q) / 2 ≤ _
      rw [hqo_eq]; exact hqoHi
    · change _ ≤ (4 * ((1 + qPolyEval or2Gate ∅ q) / 2) * (1 - (1 + qPolyEval or2Gate ∅ q) / 2)) /
        (∑ T : Finset (Fin 2), (T.card : ℝ) * ((q * (1 - q)) ^ T.card * qPolyEval or2Gate T q ^ 2))
      rw [hqo_eq, or2_Istd]
      exact le_trans (divLo_ratio_sound _ hiHiPos)
        (div_le_div₀ (le_trans (by positivity) hVout_lo) hVout_lo hIstd_pos hIstd_hi)
    · change _ ≤ (∑ T : Finset (Fin 2), if T ≠ ∅ then
        negMulLog ((q * (1 - q)) ^ T.card * qPolyEval or2Gate T q ^ 2) else 0) /
        (∑ T : Finset (Fin 2), (T.card : ℝ) * ((q * (1 - q)) ^ T.card * qPolyEval or2Gate T q ^ 2)) +
        log (4 * q * (1 - q))
      rw [or2_Istd, or2_Hq, Nat.cast_sub hlogLe, sub_div]
      have hdiv := le_trans (divLo_ratio_sound _ hiHiPos)
        (div_le_div₀ (le_trans (by positivity) hHq_lo) hHq_lo hIstd_pos hIstd_hi)
      linarith

private lemma runSteps_ok_mono (ops : List StepOp) (qLo qHi rLo kLo : ℕ) :
    (runSteps ops (qLo, qHi, rLo, kLo, false)).2.2.2.2 = false := by
  induction ops generalizing qLo qHi rLo kLo with
  | nil => rfl
  | cons op ops ih =>
    dsimp [runSteps, runStep]
    exact ih _ _ _ _

private lemma runSteps_sound (ops : List StepOp) {n : ℕ} (f : (Fin n → Bool) → Bool)
    {qLo qHi rLo kLo : ℕ} (hst : StepState qLo qHi rLo kLo f)
    (hok : (runSteps ops (qLo, qHi, rLo, kLo, true)).2.2.2.2 = true) :
    let st' := runSteps ops (qLo, qHi, rLo, kLo, true)
    StepState st'.1 st'.2.1 st'.2.2.1 st'.2.2.2.1 (applyOps ops f) := by
  induction ops generalizing n qLo qHi rLo kLo with
  | nil => exact hst
  | cons op ops ih =>
    dsimp only [runSteps, applyOps] at hok ⊢
    set st1 := runStep op (qLo, qHi, rLo, kLo, true)
    have hok1 : st1.2.2.2.2 = true := by
      by_cases h : st1.2.2.2.2 = true
      · exact h
      · have hf : st1.2.2.2.2 = false := Bool.eq_false_iff.mpr h
        have hbad : (runSteps ops st1).2.2.2.2 = false := by
          rcases st1 with ⟨a, b, c, d, e⟩
          dsimp only at hf
          subst hf
          exact runSteps_ok_mono ops a b c d
        rw [hbad] at hok
        exact absurd hok (by decide)
    have hst1 := runStep_sound op f hst hok1
    rcases hst1_eq : runStep op (qLo, qHi, rLo, kLo, true) with ⟨a, b, c, d, e⟩
    dsimp only [st1] at hok1 hst1 hok ⊢
    rw [hst1_eq] at hok1 hst1 hok ⊢
    dsimp only at hok1 hst1 hok ⊢
    subst hok1
    exact ih (applyOp op f) hst1 hok

/-! ## Section 6: The 15-Step Pure-Monotone World Record (`> 6.45485` / `> 6.45488` bits) -/

private def baseDictator : (Fin 1 → Bool) → Bool := fun x => x 0

private def fin1BoolEquiv : (Fin 1 → Bool) ≃ Bool where
  toFun x := x 0
  invFun b _ := b
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl

private lemma baseDictator_state : StepState (S / 2) (S / 2) S 0 baseDictator := by
  have hmono : Monotone baseDictator := fun x y hxy => hxy 0
  have h0 : OMA.S_wpc_entropy_influence_conjecture.fourier baseDictator ∅ = 0 := by
    rw [fourier_eq_chi, ← Fintype.sum_equiv fin1BoolEquiv.symm _ _ (fun _ => rfl)]
    simp [fin1BoolEquiv, baseDictator, chi, sgn]
  have h1 : OMA.S_wpc_entropy_influence_conjecture.fourier baseDictator ({0} : Finset (Fin 1)) = 1 := by
    rw [fourier_eq_chi, ← Fintype.sum_equiv fin1BoolEquiv.symm _ _ (fun _ => rfl)]
    simp [fin1BoolEquiv, baseDictator, chi, sgn]
    norm_num
  have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  have hne : (∅ : Finset (Fin 1)) ∉ ({({0} : Finset (Fin 1))} : Finset _) := by decide
  have hI : totalInfluence baseDictator = 1 := by
    unfold totalInfluence
    rw [huniv, Finset.sum_insert hne, Finset.sum_singleton, h1]
    simp
  have hS2 : ((S / 2 : ℕ) : ℝ) / SR = 1 / 2 := by
    dsimp [S, SR]; norm_num
  refine ⟨hmono, by rw [hI]; norm_num, ?_, ?_, by decide, by decide, ?_, ?_⟩
  · rw [h0, hS2]; norm_num
  · rw [h0, hS2]; norm_num
  · rw [h0, hI, div_self SR_pos.ne']; norm_num
  · simp only [Nat.cast_zero, zero_div, hI, div_one]
    rw [huniv, Finset.sum_insert hne, Finset.sum_singleton, h1]
    simp

private def ops15 : List StepOp :=
  [StepOp.b3x3,
   StepOp.b3x3Dual, StepOp.b3x3Dual, StepOp.b3x3Dual, StepOp.b3x3Dual,
   StepOp.b3x3Dual, StepOp.b3x3Dual, StepOp.b3x3Dual, StepOp.b3x3Dual,
   StepOp.b3x3Dual,
   StepOp.b3x3,
   StepOp.or2,
   StepOp.b3x3, StepOp.b3x3, StepOp.b3x3]

private lemma step_1_eq : runStep StepOp.b3x3 (S / 2, S / 2, S, 0, true) =
    (5175781250000, 5175781250000, 4984085647897, 22429987650267, true) := by decide
private lemma step_2_eq : runStep StepOp.b3x3Dual
    (5175781250000, 5175781250000, 4984085647897, 22429987650267, true) =
    (5176979088493, 5176979088741, 2482467993919, 33630262342987, true) := by decide
private lemma step_3_eq : runStep StepOp.b3x3Dual
    (5176979088493, 5176979088741, 2482467993919, 33630262342987, true) =
    (5179383955101, 5179383955854, 1236453558722, 39208934010716, true) := by decide
private lemma step_4_eq : runStep StepOp.b3x3Dual
    (5179383955101, 5179383955854, 1236453558722, 39208934010716, true) =
    (5184212077018, 5184212078753, 615834229988, 41987577646183, true) := by decide
private lemma step_5_eq : runStep StepOp.b3x3Dual
    (5184212077018, 5184212078753, 615834229988, 41987577646183, true) =
    (5193904973256, 5193904976918, 306713696141, 43371572467200, true) := by decide
private lemma step_6_eq : runStep StepOp.b3x3Dual
    (5193904973256, 5193904976918, 306713696141, 43371572467200, true) =
    (5213363119826, 5213363127356, 152745238870, 44060913409511, true) := by decide
private lemma step_7_eq : runStep StepOp.b3x3Dual
    (5213363119826, 5213363127356, 152745238870, 44060913409511, true) =
    (5252418428302, 5252418443604, 76054824615, 44404253964198, true) := by decide
private lemma step_8_eq : runStep StepOp.b3x3Dual
    (5252418428302, 5252418443604, 76054824615, 44404253964198, true) =
    (5330772593227, 5330772624178, 37854045229, 44575247841633, true) := by decide
private lemma step_9_eq : runStep StepOp.b3x3Dual
    (5330772593227, 5330772624178, 37854045229, 44575247841633, true) =
    (5487742973178, 5487743035316, 18821762811, 44660379404103, true) := by decide
private lemma step_10_eq : runStep StepOp.b3x3Dual
    (5487742973178, 5487743035316, 18821762811, 44660379404103, true) =
    (5800625374294, 5800625497779, 9331956367, 44702705769225, true) := by decide
private lemma step_11_eq : runStep StepOp.b3x3
    (5800625374294, 5800625497779, 9331956367, 44702705769225, true) =
    (6729539212599, 6729539439870, 4585906377, 44723182227937, true) := by decide
private lemma step_12_eq : runStep StepOp.or2
    (6729539212599, 6729539439870, 4585906377, 44723182227937, true) =
    (4528669801390, 4528670107277, 3836004467, 44726666489304, true) := by decide
private lemma step_13_eq : runStep StepOp.b3x3
    (4528669801390, 4528670107277, 3836004467, 44726666489304, true) =
    (4231957137560, 4231957745354, 1902576748, 44735293261414, true) := by decide
private lemma step_14_eq : runStep StepOp.b3x3
    (4231957137560, 4231957745354, 1902576748, 44735293261414, true) =
    (3650085518820, 3650086692125, 935955644, 44739562205058, true) := by decide
private lemma step_15_eq : runStep StepOp.b3x3
    (3650085518820, 3650086692125, 935955644, 44739562205058, true) =
    (2580721708332, 2580723733463, 448010258, 44741634659826, true) := by decide

private lemma runSteps_ops15_eq :
    runSteps ops15 (S / 2, S / 2, S, 0, true) =
      (2580721708332, 2580723733463, 448010258, 44741634659826, true) := by
  dsimp only [ops15, runSteps]
  rw [step_1_eq, step_2_eq, step_3_eq, step_4_eq, step_5_eq,
    step_6_eq, step_7_eq, step_8_eq, step_9_eq, step_10_eq,
    step_11_eq, step_12_eq, step_13_eq, step_14_eq, step_15_eq]

private def finalCertCheckState (st : ℕ × ℕ × ℕ × ℕ × Bool) : Bool :=
  let (qLo, qHi, rLo, kLo, ok) := st
  let muLo := S - 2 * qHi
  let muHi := S - 2 * qLo
  let e0Lo := mulLo muLo muLo
  let e0Hi := min S (mulHi muHi muHi)
  let hEmptyLo := min (negMulLogLo e0Lo) (negMulLogLo e0Hi)
  let v15Hi := 4 * mulHi qHi (S - qLo)
  let kFullLo := kLo + mulLo rLo (divLo hEmptyLo v15Hi)
  ok &&
  decide (2 * qHi < S) &&
  decide (0 < v15Hi) &&
  decide (645485 * log2Hi < 100000 * kLo) &&
  decide (645488 * log2Hi < 100000 * kFullLo)

private def finalCertCheck : Bool :=
  finalCertCheckState (runSteps ops15 (S / 2, S / 2, S, 0, true))

private lemma finalCertCheck_true : finalCertCheck = true := by
  dsimp only [finalCertCheck]
  rw [runSteps_ops15_eq]
  decide

private lemma ops15_dim_eq : opsDim ops15 1 = 2 * 9 ^ 14 := by decide

private theorem part2_world_record_witness :
    ∃ f : (Fin (2 * 9 ^ 14) → Bool) → Bool,
      Monotone f ∧
      0 < totalInfluence f ∧
      (645485 / 100000 : ℝ) * totalInfluence f <
        (∑ S : Finset (Fin (2 * 9 ^ 14)),
          if S ≠ ∅ then OMA.S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
            Real.logb 2 (1 / OMA.S_wpc_entropy_influence_conjecture.fourier f S ^ 2) else 0) ∧
      (645488 / 100000 : ℝ) * totalInfluence f < spectralEntropy f := by
  have hchk := finalCertCheck_true
  dsimp only [finalCertCheck] at hchk
  rw [runSteps_ops15_eq] at hchk
  dsimp only [finalCertCheckState] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨_, h2qHi⟩, hv15HiPos⟩, hspecNat⟩, hfullNat⟩
  have hok : (runSteps ops15 (S / 2, S / 2, S, 0, true)).2.2.2.2 = true := by
    rw [runSteps_ops15_eq]
  have hst := runSteps_sound ops15 baseDictator baseDictator_state hok
  rw [runSteps_ops15_eq] at hst
  dsimp only at hst
  set f15 := applyOps ops15 baseDictator
  set qLo : ℕ := 2580721708332
  set qHi : ℕ := 2580723733463
  set rLo : ℕ := 448010258
  set kLo : ℕ := 44741634659826
  rcases hst with ⟨hmono15, hIf15, hq1, hq2, hqLoPos, hqHiLt, hrLo, hkLo⟩
  set q := (1 + OMA.S_wpc_entropy_influence_conjecture.fourier f15 ∅) / 2
  set Hspec := ∑ T : Finset (Fin (opsDim ops15 1)),
    if T ≠ ∅ then negMulLog (OMA.S_wpc_entropy_influence_conjecture.fourier f15 T ^ 2) else 0
  have hlog2_pos : 0 < log 2 := log_pos one_lt_two
  -- 1) Nonempty spectral entropy strict lower bound (> 6.45485 bits)
  have hspec_gt : (645485 / 100000 : ℝ) * totalInfluence f15 <
      (∑ T : Finset (Fin (opsDim ops15 1)),
        if T ≠ ∅ then OMA.S_wpc_entropy_influence_conjecture.fourier f15 T ^ 2 *
          Real.logb 2 (1 / OMA.S_wpc_entropy_influence_conjecture.fourier f15 T ^ 2) else 0) := by
    rw [nonempty_bits_eq_nats]
    have hnatR : (645485 : ℝ) * (log2Hi : ℝ) < (100000 : ℝ) * (kLo : ℝ) := by
      exact_mod_cast hspecNat
    have hdiv : (645485 / 100000 : ℝ) * ((log2Hi : ℝ) / SR) < (kLo : ℝ) / SR := by
      rw [← mul_div_assoc, div_lt_div_iff_of_pos_right SR_pos, div_mul_eq_mul_div,
        div_lt_iff₀ (by norm_num : (0 : ℝ) < 100000)]
      linarith
    have hlog_lt : (645485 / 100000 : ℝ) * log 2 < Hspec / totalInfluence f15 := by
      calc (645485 / 100000 : ℝ) * log 2
          ≤ (645485 / 100000 : ℝ) * ((log2Hi : ℝ) / SR) :=
            mul_le_mul_of_nonneg_left log2Hi_sound (by norm_num)
        _ < (kLo : ℝ) / SR := hdiv
        _ ≤ Hspec / totalInfluence f15 := hkLo
    have h1 : (645485 / 100000 : ℝ) * log 2 * totalInfluence f15 < Hspec :=
      (lt_div_iff₀ hIf15).mp hlog_lt
    rw [lt_div_iff₀ hlog2_pos]
    linarith
  -- 2) Full spectral entropy strict lower bound (> 6.45488 bits)
  have hfull_gt : (645488 / 100000 : ℝ) * totalInfluence f15 < spectralEntropy f15 := by
    rw [spectralEntropy_eq_nats]
    have hqLoLeHi : qLo ≤ qHi := by
      have : (qLo : ℝ) / SR ≤ (qHi : ℝ) / SR := le_trans hq1 hq2
      have hR : (qLo : ℝ) ≤ (qHi : ℝ) := (div_le_div_iff_of_pos_right SR_pos).mp this
      exact_mod_cast hR
    have hq0 : 0 ≤ q := le_trans (div_nonneg (Nat.cast_nonneg _) SR_pos.le) hq1
    have hqLe1 : q ≤ 1 := le_trans hq2 (by rw [div_le_one SR_pos]; exact_mod_cast hqHiLt.le)
    have hmu_eq : -OMA.S_wpc_entropy_influence_conjecture.fourier f15 ∅ = 1 - 2 * q := by
      dsimp [q]; ring
    have hmu_lo : ((S - 2 * qHi : ℕ) : ℝ) / SR ≤ 1 - 2 * q := by
      rw [Nat.cast_sub h2qHi.le, sub_div, div_self SR_pos.ne', Nat.cast_mul, Nat.cast_ofNat,
        mul_div_assoc]
      linarith
    have hmu_nonneg : 0 ≤ 1 - 2 * q :=
      le_trans (div_nonneg (Nat.cast_nonneg _) SR_pos.le) hmu_lo
    have hmu_hi : 1 - 2 * q ≤ ((S - 2 * qLo : ℕ) : ℝ) / SR := by
      rw [Nat.cast_sub (by omega : 2 * qLo ≤ S), sub_div, div_self SR_pos.ne',
        Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
      linarith
    have he0_eq : OMA.S_wpc_entropy_influence_conjecture.fourier f15 ∅ ^ 2 = (1 - 2 * q) ^ 2 := by
      rw [← neg_sq, hmu_eq]
    have he0_le1 : (1 - 2 * q) ^ 2 ≤ 1 := by nlinarith
    set e0Lo := mulLo (S - 2 * qHi) (S - 2 * qHi)
    set e0Hi := min S (mulHi (S - 2 * qLo) (S - 2 * qLo))
    have he0_lo : (e0Lo : ℝ) / SR ≤ (1 - 2 * q) ^ 2 := by
      rw [sq]
      exact le_trans (mulLo_sound _ _)
        (mul_le_mul hmu_lo hmu_lo (div_nonneg (Nat.cast_nonneg _) SR_pos.le) hmu_nonneg)
    have he0_hi : (1 - 2 * q) ^ 2 ≤ (e0Hi : ℝ) / SR := by
      dsimp [e0Hi]
      rw [Nat.cast_min, min_div_nonneg SR_pos.le, div_self SR_pos.ne']
      refine le_min he0_le1 ?_
      rw [sq]
      exact le_trans
        (mul_le_mul hmu_hi hmu_hi hmu_nonneg (div_nonneg (Nat.cast_nonneg _) SR_pos.le))
        (mulHi_sound _ _)
    have he0LoS : e0Lo ≤ S := by
      have : (e0Lo : ℝ) ≤ SR := (div_le_one SR_pos).mp (le_trans he0_lo he0_le1)
      exact_mod_cast this
    have hhEmpty_lo : ((min (negMulLogLo e0Lo) (negMulLogLo e0Hi) : ℕ) : ℝ) / SR ≤
        negMulLog (OMA.S_wpc_entropy_influence_conjecture.fourier f15 ∅ ^ 2) := by
      rw [he0_eq, Nat.cast_min, min_div_nonneg SR_pos.le]
      exact le_trans (min_le_min (negMulLogLo_sound he0LoS) (negMulLogLo_sound (min_le_left _ _)))
        (negMulLog_min_le (div_nonneg (Nat.cast_nonneg _) SR_pos.le) he0_lo he0_hi)
    have h1q_hi : 1 - q ≤ ((S - qLo : ℕ) : ℝ) / SR := by
      rw [Nat.cast_sub (by omega : qLo ≤ S), sub_div, div_self SR_pos.ne']; linarith
    set v15Hi := 4 * mulHi qHi (S - qLo)
    have hV15_hi : 4 * q * (1 - q) ≤ (v15Hi : ℝ) / SR := by
      dsimp [v15Hi]; rw [Nat.cast_mul, mul_div_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact le_trans
        (mul_le_mul hq2 h1q_hi (sub_nonneg.mpr hqLe1) (div_nonneg (Nat.cast_nonneg _) SR_pos.le))
        (mulHi_sound _ _)
    have hV15_pos : 0 < 4 * q * (1 - q) := by
      have hq_pos : 0 < q := lt_of_lt_of_le (div_pos (by exact_mod_cast hqLoPos) SR_pos) hq1
      have hq_lt1 : q < 1 := lt_of_le_of_lt hq2 ((div_lt_one SR_pos).mpr (by exact_mod_cast hqHiLt))
      nlinarith
    have hterm_full :
        ((mulLo rLo (divLo (min (negMulLogLo e0Lo) (negMulLogLo e0Hi)) v15Hi) : ℕ) : ℝ) / SR ≤
        negMulLog (OMA.S_wpc_entropy_influence_conjecture.fourier f15 ∅ ^ 2) / totalInfluence f15 := by
      have hdiv := le_trans (divLo_ratio_sound (min (negMulLogLo e0Lo) (negMulLogLo e0Hi)) hv15HiPos)
        (div_le_div₀ (le_trans (div_nonneg (Nat.cast_nonneg _) SR_pos.le) hhEmpty_lo)
          hhEmpty_lo hV15_pos hV15_hi)
      have hprod := le_trans (mulLo_sound _ _)
        (mul_le_mul hrLo hdiv (div_nonneg (Nat.cast_nonneg _) SR_pos.le)
          (div_nonneg hV15_pos.le hIf15.le))
      have heq : (4 * q * (1 - q) / totalInfluence f15) *
          (negMulLog (OMA.S_wpc_entropy_influence_conjecture.fourier f15 ∅ ^ 2) / (4 * q * (1 - q))) =
          negMulLog (OMA.S_wpc_entropy_influence_conjecture.fourier f15 ∅ ^ 2) / totalInfluence f15 := by
        rw [div_mul_div_comm, mul_comm (totalInfluence f15), mul_div_mul_left _ _ hV15_pos.ne']
      linarith
    set kFullLo := kLo + mulLo rLo (divLo (min (negMulLogLo e0Lo) (negMulLogLo e0Hi)) v15Hi)
    have hkFull_le : (kFullLo : ℝ) / SR ≤
        (Hspec + negMulLog (OMA.S_wpc_entropy_influence_conjecture.fourier f15 ∅ ^ 2)) /
          totalInfluence f15 := by
      dsimp [kFullLo]
      rw [Nat.cast_add, add_div, add_div]
      exact add_le_add hkLo hterm_full
    have hnatR : (645488 : ℝ) * (log2Hi : ℝ) < (100000 : ℝ) * (kFullLo : ℝ) := by
      exact_mod_cast hfullNat
    have hdiv : (645488 / 100000 : ℝ) * ((log2Hi : ℝ) / SR) < (kFullLo : ℝ) / SR := by
      rw [← mul_div_assoc, div_lt_div_iff_of_pos_right SR_pos, div_mul_eq_mul_div,
        div_lt_iff₀ (by norm_num : (0 : ℝ) < 100000)]
      linarith
    have hlog_lt : (645488 / 100000 : ℝ) * log 2 <
        (Hspec + negMulLog (OMA.S_wpc_entropy_influence_conjecture.fourier f15 ∅ ^ 2)) /
          totalInfluence f15 := by
      calc (645488 / 100000 : ℝ) * log 2
          ≤ (645488 / 100000 : ℝ) * ((log2Hi : ℝ) / SR) :=
            mul_le_mul_of_nonneg_left log2Hi_sound (by norm_num)
        _ < (kFullLo : ℝ) / SR := hdiv
        _ ≤ (Hspec + negMulLog (OMA.S_wpc_entropy_influence_conjecture.fourier f15 ∅ ^ 2)) /
              totalInfluence f15 := hkFull_le
    have h1 : (645488 / 100000 : ℝ) * log 2 * totalInfluence f15 <
        Hspec + negMulLog (OMA.S_wpc_entropy_influence_conjecture.fourier f15 ∅ ^ 2) :=
      (lt_div_iff₀ hIf15).mp hlog_lt
    rw [lt_div_iff₀ hlog2_pos]
    linarith
  -- 3) Reindex Fin (opsDim ops15 1) to Fin (2 * 9 ^ 14)
  let e : Fin (opsDim ops15 1) ≃ Fin (2 * 9 ^ 14) := Equiv.cast (congrArg Fin ops15_dim_eq)
  have hre := reindex_preserves e f15
  dsimp only at hre
  refine ⟨fun x => f15 (x ∘ e), hre.1 hmono15, ?_, ?_, ?_⟩
  · rw [hre.2.1]; exact hIf15
  · rw [hre.2.1, hre.2.2.2]; exact hspec_gt
  · rw [hre.2.1, hre.2.2.1]; exact hfull_gt

end OMA.FEIR29H1

/-- **Complete unconditional proof of `OMA.R_wpc_entropy_influence_conjecture_R29.H1`**. -/
theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R29.H1 :=
  ⟨fun G f => OMA.FEIR29H1.part1_block_composition G f, OMA.FEIR29H1.part2_world_record_witness⟩

