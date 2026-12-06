import OMAStatements.S_mo_317678

namespace OMA.MO317678

noncomputable section

open Matrix

abbrev F := AlgebraicClosure (ZMod 3)

instance fact3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

abbrev ι : ℕ → Type
  | 0 => Unit
  | n+1 => ι n ⊕ ι n

instance instFintypeι : ∀ n, Fintype (ι n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => @instFintypeSum _ _ (instFintypeι n) (instFintypeι n)

instance instDecEqι : ∀ n, DecidableEq (ι n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n+1 => @instDecidableEqSum _ _ (instDecEqι n) (instDecEqι n)

instance instInhabitedι : ∀ n, Inhabited (ι n)
  | 0 => ⟨()⟩
  | n+1 => ⟨Sum.inl (instInhabitedι n).default⟩

def step (n : ℕ) : (ι n ⊕ ι n) × ℕ ≃ ι n × ℕ :=
  (Equiv.sumProdDistrib _ _ _).trans
    ((Equiv.prodSumDistrib _ _ _).symm.trans (Equiv.prodCongr (Equiv.refl _) Equiv.natSumNatEquivNat))

def E : ∀ n, ι n × ℕ ≃ ℕ
  | 0 => Equiv.punitProd ℕ
  | n+1 => (step n).trans (E n)

lemma E_inl (n : ℕ) (t : ι n) (q : ℕ) : E (n+1) (Sum.inl t, q) = E n (t, 2*q) := by
  show E n (step n (Sum.inl t, q)) = _
  simp [step, Equiv.prodSumDistrib, Equiv.sumProdDistrib, Equiv.natSumNatEquivNat_apply]

lemma E_inr (n : ℕ) (t : ι n) (q : ℕ) : E (n+1) (Sum.inr t, q) = E n (t, 2*q+1) := by
  show E n (step n (Sum.inr t, q)) = _
  simp [step, Equiv.prodSumDistrib, Equiv.sumProdDistrib, Equiv.natSumNatEquivNat_apply]

def act (n : ℕ) (A : Matrix (ι n) (ι n) F) (f : ℕ → F) : ℕ → F :=
  fun k => (A *ᵥ fun t => f (E n (t, ((E n).symm k).2))) ((E n).symm k).1

lemma act_E (n : ℕ) (A : Matrix (ι n) (ι n) F) (f : ℕ → F) (s : ι n) (q : ℕ) :
    act n A f (E n (s, q)) = (A *ᵥ fun t => f (E n (t, q))) s := by
  simp [act]

lemma act_mul (n : ℕ) (A B : Matrix (ι n) (ι n) F) (f : ℕ → F) :
    act n (A * B) f = act n A (act n B f) := by
  funext k
  obtain ⟨⟨s, q⟩, rfl⟩ := (E n).surjective k
  have : (fun t => act n B f (E n (t, q))) = B *ᵥ fun t => f (E n (t, q)) := by
    funext t; exact act_E n B f t q
  rw [act_E, act_E, this, mulVec_mulVec]

lemma act_one (n : ℕ) (f : ℕ → F) : act n 1 f = f := by
  funext k
  obtain ⟨⟨s, q⟩, rfl⟩ := (E n).surjective k
  rw [act_E, one_mulVec]

lemma act_up (n : ℕ) (A : Matrix (ι n) (ι n) F) :
    act (n+1) (fromBlocks A 0 0 A : Matrix (ι n ⊕ ι n) (ι n ⊕ ι n) F) = act n A := by
  funext f k
  obtain ⟨⟨s, q⟩, rfl⟩ := (E (n+1)).surjective k
  rw [act_E]
  rcases s with t | t
  · rw [E_inl, act_E]
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr rfl (fun x _ => by rw [E_inl])
  · rw [E_inr, act_E]
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
    exact Finset.sum_congr rfl (fun x _ => by rw [E_inr])

abbrev SL (n : ℕ) := Matrix.SpecialLinearGroup (ι n) F

def ρ (n : ℕ) : SL n →* Equiv.Perm (ℕ → F) where
  toFun A :=
    { toFun := act n A.1
      invFun := act n (A⁻¹).1
      left_inv := fun f => by
        rw [← act_mul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.SpecialLinearGroup.coe_one, act_one]
      right_inv := fun f => by
        rw [← act_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
          Matrix.SpecialLinearGroup.coe_one, act_one] }
  map_one' := by
    ext f : 1
    simp [act_one]
  map_mul' A B := by
    ext f : 1
    simp [act_mul]

lemma ρ_apply (n : ℕ) (A : SL n) (f : ℕ → F) : ρ n A f = act n A.1 f := rfl

section Core

variable {κ : Type} [Fintype κ] [DecidableEq κ] {K : Type} [Field K]

omit [Fintype κ] in
lemma single_eq_vecMulVec (i j : κ) (c : K) :
    Matrix.single i j c = vecMulVec (Pi.single i 1) (Pi.single j c) := by
  ext a b
  simp only [Matrix.single_apply, vecMulVec_apply, Pi.single_apply]
  split_ifs <;> simp_all

lemma coe_inv_of (A : Matrix.SpecialLinearGroup κ K) (X Y : Matrix κ κ K)
    (hA : (A : Matrix κ κ K) = X) (hYX : Y * X = 1) :
    ((A⁻¹ : Matrix.SpecialLinearGroup κ K) : Matrix κ κ K) = Y := by
  have h1 : ((A⁻¹ : Matrix.SpecialLinearGroup κ K) : Matrix κ κ K)
      = Y * X * ((A⁻¹ : Matrix.SpecialLinearGroup κ K) : Matrix κ κ K) := by
    rw [hYX, one_mul]
  rw [h1, mul_assoc, ← hA, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, mul_one]

lemma ring_comm_identity {R : Type*} [Ring R] (P Q : R) (hPP : P * P = 0) (hQQ : Q * Q = 0)
    (hQP : Q * P = 0) : (1 + P) * (1 + Q) * (1 - P) * (1 - Q) = 1 + P * Q := by
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, mul_assoc, hPP, hQQ, hQP,
    mul_zero, zero_mul]
  abel

lemma rank1_comm (A B : Matrix.SpecialLinearGroup κ K) (a x b y : κ → K)
    (hA : (A : Matrix κ κ K) = 1 + vecMulVec a x) (hB : (B : Matrix κ κ K) = 1 + vecMulVec b y)
    (hxa : x ⬝ᵥ a = 0) (hyb : y ⬝ᵥ b = 0) (hya : y ⬝ᵥ a = 0) :
    ((A * B * A⁻¹ * B⁻¹ : Matrix.SpecialLinearGroup κ K) : Matrix κ κ K)
      = 1 + vecMulVec a ((x ⬝ᵥ b) • y) := by
  have hPP : vecMulVec a x * vecMulVec a x = 0 := by
    rw [vecMulVec_mul_vecMulVec, hxa, zero_smul, vecMulVec_zero]
  have hQQ : vecMulVec b y * vecMulVec b y = 0 := by
    rw [vecMulVec_mul_vecMulVec, hyb, zero_smul, vecMulVec_zero]
  have hQP : vecMulVec b y * vecMulVec a x = 0 := by
    rw [vecMulVec_mul_vecMulVec, hya, zero_smul, vecMulVec_zero]
  have hAi : ((A⁻¹ : Matrix.SpecialLinearGroup κ K) : Matrix κ κ K) = 1 - vecMulVec a x :=
    coe_inv_of A _ _ hA (by rw [sub_mul, one_mul, mul_add, mul_one, hPP]; abel)
  have hBi : ((B⁻¹ : Matrix.SpecialLinearGroup κ K) : Matrix κ κ K) = 1 - vecMulVec b y :=
    coe_inv_of B _ _ hB (by rw [sub_mul, one_mul, mul_add, mul_one, hQQ]; abel)
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul, hA, hB, hAi, hBi,
    ring_comm_identity _ _ hPP hQQ hQP, vecMulVec_mul_vecMulVec]

lemma transvection_coe_vec {i j : κ} (hij : i ≠ j) (c : K) :
    ((Matrix.SpecialLinearGroup.transvection hij c : Matrix.SpecialLinearGroup κ K) : Matrix κ κ K)
      = 1 + vecMulVec (Pi.single i 1) (Pi.single j c) := by
  rw [Matrix.SpecialLinearGroup.transvection_coe, single_eq_vecMulVec]

lemma steinberg {i k j : κ} (hik : i ≠ k) (hkj : k ≠ j) (hij : i ≠ j) (x y : K) :
    (Matrix.SpecialLinearGroup.transvection hik x : Matrix.SpecialLinearGroup κ K) *
      Matrix.SpecialLinearGroup.transvection hkj y *
      (Matrix.SpecialLinearGroup.transvection hik x)⁻¹ *
      (Matrix.SpecialLinearGroup.transvection hkj y)⁻¹
      = Matrix.SpecialLinearGroup.transvection hij (x * y) := by
  apply Subtype.ext
  rw [rank1_comm _ _ (Pi.single i 1) (Pi.single k x) (Pi.single k 1) (Pi.single j y)
    (transvection_coe_vec hik x) (transvection_coe_vec hkj y), transvection_coe_vec]
  · congr 2
    ext m
    simp [Pi.single_apply]
  · simp [hik]
  · simp [hkj]
  · simp [hij]

lemma tmul_same (i j : κ) (c : K) (M : Matrix κ κ K) (b : κ) :
    (Matrix.transvection i j c * M) i b = M i b + c * M j b :=
  Matrix.transvection_mul_apply_same (i := i) (j := j) b c M

lemma tmul_ne {i j a : κ} (h : a ≠ i) (c : K) (M : Matrix κ κ K) (b : κ) :
    (Matrix.transvection i j c * M) a b = M a b :=
  Matrix.transvection_mul_apply_of_ne (i := i) (j := j) a b h c M

omit [Fintype κ] in
lemma t_apply (i j : κ) (c : K) (a b : κ) :
    Matrix.transvection i j c a b = (if a = b then 1 else 0) + (if a = i ∧ b = j then c else 0) := by
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  congr 1
  split_ifs <;> simp_all

lemma diag2n_eq {i j : κ} (hij : i ≠ j) (a : K) (ha : a ≠ 0) :
    Matrix.SpecialLinearGroup.diag2n hij a ha =
      Matrix.SpecialLinearGroup.transvection hij 1 *
      Matrix.SpecialLinearGroup.transvection hij.symm (a - 1) *
      Matrix.SpecialLinearGroup.transvection hij (-a⁻¹) *
      Matrix.SpecialLinearGroup.transvection hij.symm (a - a ^ 2) := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.diag2n_coe]
  change _ = Matrix.transvection i j 1 * Matrix.transvection j i (a - 1) *
    Matrix.transvection i j (-a⁻¹) * Matrix.transvection j i (a - a ^ 2)
  simp only [mul_assoc]
  have hji := hij.symm
  ext k l
  by_cases hk : k = i
  · subst hk
    simp only [tmul_same, tmul_ne hij, tmul_ne hji, t_apply, Matrix.diagonal_apply]
    by_cases hl : l = k
    · subst hl; simp [hij, hji]; field_simp; ring
    · by_cases hl' : l = j
      · subst hl'; simp [hij, hji]; field_simp; ring
      · simp [hij, hji, hl, hl', Ne.symm hl, Ne.symm hl']
  · by_cases hk' : k = j
    · subst hk'
      simp only [tmul_same, tmul_ne hij, tmul_ne hji, t_apply, Matrix.diagonal_apply]
      by_cases hl : l = i
      · subst hl; simp [hij, hji]; field_simp; ring
      · by_cases hl' : l = k
        · subst hl'; simp [hij, hji, hl]; field_simp; ring
        · simp [hij, hji, hl, hl', Ne.symm hl, Ne.symm hl', hk]
    · simp only [tmul_ne hk, tmul_ne hk', t_apply, Matrix.diagonal_apply]
      simp [hk, hk', Ne.symm hk, Ne.symm hk']

lemma eq_top_of_transvections [Nontrivial κ] (H : Subgroup (Matrix.SpecialLinearGroup κ K))
    (hH : ∀ (i j : κ) (h : i ≠ j) (c : K), Matrix.SpecialLinearGroup.transvection h c ∈ H) :
    H = ⊤ := by
  refine eq_top_iff.2 fun M _ => ?_
  refine Matrix.SpecialLinearGroup.diagonal_transvection_induction' (· ∈ H) M ?_ ?_ ?_
  · intro i j hij c hc
    rw [diag2n_eq]
    exact H.mul_mem (H.mul_mem (H.mul_mem (hH _ _ _ _) (hH _ _ _ _)) (hH _ _ _ _)) (hH _ _ _ _)
  · intro i j hij a
    exact hH _ _ _ _
  · intro A B hA hB
    exact H.mul_mem hA hB


lemma vecMulVec_eq_rep (u v : κ → K) :
    vecMulVec u v = Matrix.replicateCol Unit u * Matrix.replicateRow Unit v := by
  ext a b; simp [vecMulVec_apply, Matrix.mul_apply]

lemma det_rk1 (u v : κ → K) (h : v ⬝ᵥ u = 0) : (1 + vecMulVec u v).det = 1 := by
  rw [vecMulVec_eq_rep, Matrix.det_one_add_replicateCol_mul_replicateRow, h, add_zero]

def rk1 (u v : κ → K) (h : v ⬝ᵥ u = 0) : Matrix.SpecialLinearGroup κ K :=
  ⟨1 + vecMulVec u v, det_rk1 u v h⟩

lemma rk1_coe (u v : κ → K) (h : v ⬝ᵥ u = 0) :
    ((rk1 u v h : Matrix.SpecialLinearGroup κ K) : Matrix κ κ K) = 1 + vecMulVec u v := rfl

lemma prop_of_ker {x y : κ → K} (hy : y ≠ 0) (h : ∀ b, y ⬝ᵥ b = 0 → x ⬝ᵥ b = 0) :
    ∃ l : K, x = l • y := by
  obtain ⟨k, hk⟩ : ∃ k, y k ≠ 0 := by
    by_contra hc; push Not at hc; exact hy (funext hc)
  refine ⟨x k / y k, funext fun j => ?_⟩
  have := h (Pi.single j (y k) - Pi.single k (y j)) (by
    simp [dotProduct_sub, dotProduct_single]; ring)
  simp [dotProduct_sub, dotProduct_single] at this
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination this

/-- the predicate: all rank-one unipotents `1 + a ⊗ (c x)` lie in `H`. -/
def PP (H : Subgroup (Matrix.SpecialLinearGroup κ K)) (a x : κ → K) : Prop :=
  a ≠ 0 ∧ x ≠ 0 ∧ x ⬝ᵥ a = 0 ∧ ∀ c : K, ∀ T : Matrix.SpecialLinearGroup κ K,
    (T : Matrix κ κ K) = 1 + vecMulVec a (c • x) → T ∈ H

lemma PP_row {H : Subgroup (Matrix.SpecialLinearGroup κ K)} [H.Normal] {a x y : κ → K}
    (hP : PP H a x) (hy : y ≠ 0) (hya : y ⬝ᵥ a = 0) : PP H a y := by
  obtain ⟨ha, hx, hxa, hT⟩ := hP
  refine ⟨ha, hy, hya, fun c T hTc => ?_⟩
  by_cases hex : ∃ b, y ⬝ᵥ b = 0 ∧ x ⬝ᵥ b ≠ 0
  · obtain ⟨b, hyb, hxb⟩ := hex
    have hc' : (c / (x ⬝ᵥ b)) • x ⬝ᵥ a = 0 := by rw [smul_dotProduct, hxa, smul_zero]
    set A := rk1 a ((c / (x ⬝ᵥ b)) • x) hc'
    set B := rk1 b y hyb
    have hA : A ∈ H := hT (c / (x ⬝ᵥ b)) A rfl
    have hcomm := rank1_comm A B a ((c / (x ⬝ᵥ b)) • x) b y rfl rfl hc' hyb hya
    have : T = A * B * A⁻¹ * B⁻¹ := by
      apply Subtype.ext
      rw [hcomm, hTc, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hxb]
    rw [this, mul_assoc, mul_assoc]
    refine H.mul_mem hA ?_
    rw [← mul_assoc]
    exact Subgroup.Normal.conj_mem inferInstance _ (H.inv_mem hA) B
  · push Not at hex
    obtain ⟨l, hl⟩ := prop_of_ker hy hex
    have hl0 : l ≠ 0 := by rintro rfl; exact hx (by rw [hl, zero_smul])
    exact hT (c / l) T (by rw [hTc, hl, smul_smul, div_mul_cancel₀ _ hl0])

lemma PP_col {H : Subgroup (Matrix.SpecialLinearGroup κ K)} [H.Normal] {a b y : κ → K}
    (hP : PP H b y) (ha : a ≠ 0) (hya : y ⬝ᵥ a = 0) : PP H a y := by
  obtain ⟨hb, hy, hyb, hT⟩ := hP
  refine ⟨ha, hy, hya, fun c T hTc => ?_⟩
  by_cases hex : ∃ x, x ⬝ᵥ a = 0 ∧ x ⬝ᵥ b ≠ 0
  · obtain ⟨x, hxa, hxb⟩ := hex
    have hc' : (c / (x ⬝ᵥ b)) • y ⬝ᵥ b = 0 := by rw [smul_dotProduct, hyb, smul_zero]
    have hc'' : (c / (x ⬝ᵥ b)) • y ⬝ᵥ a = 0 := by rw [smul_dotProduct, hya, smul_zero]
    set A := rk1 a x hxa
    set B := rk1 b ((c / (x ⬝ᵥ b)) • y) hc'
    have hB : B ∈ H := hT (c / (x ⬝ᵥ b)) B rfl
    have hcomm := rank1_comm A B a x b ((c / (x ⬝ᵥ b)) • y) rfl rfl hxa hc' hc''
    have : T = A * B * A⁻¹ * B⁻¹ := by
      apply Subtype.ext
      rw [hcomm, hTc, smul_smul, mul_div_cancel₀ _ hxb]
    rw [this]
    exact H.mul_mem (Subgroup.Normal.conj_mem inferInstance _ hB A) (H.inv_mem hB)
  · push Not at hex
    obtain ⟨l, hl⟩ := prop_of_ker ha (fun x hx => by
      rw [dotProduct_comm] at hx ⊢; exact hex x hx)
    have hl0 : l ≠ 0 := by rintro rfl; exact hb (by rw [hl, zero_smul])
    refine hT (c / l) T ?_
    rw [hTc, hl]
    ext i j
    simp [vecMulVec_apply]
    field_simp

omit [DecidableEq κ] in
lemma exists_orth (h4 : 4 ≤ Fintype.card κ) (v1 v2 v3 : κ → K) :
    ∃ z : κ → K, z ≠ 0 ∧ z ⬝ᵥ v1 = 0 ∧ z ⬝ᵥ v2 = 0 ∧ z ⬝ᵥ v3 = 0 := by
  let M : Matrix (Fin 3) κ K := Matrix.of ![v1, v2, v3]
  have hk : LinearMap.ker (Matrix.mulVecLin M) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    omega
  obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff _).1 hk
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hz
  refine ⟨z, hz0, ?_, ?_, ?_⟩
  · have := congrFun hz 0; simpa [M, mulVec, dotProduct_comm] using this
  · have := congrFun hz 1; simpa [M, mulVec, dotProduct_comm] using this
  · have := congrFun hz 2; simpa [M, mulVec, dotProduct_comm] using this

lemma single_ne_zero' (i : κ) : (Pi.single i (1 : K) : κ → K) ≠ 0 := by
  intro h; have := congrFun h i; simp at this

lemma PP_transvection (h4 : 4 ≤ Fintype.card κ)
    {H : Subgroup (Matrix.SpecialLinearGroup κ K)} [H.Normal] {a z : κ → K}
    (hP : PP H a z) {i j : κ} (hij : i ≠ j) (c : K) :
    Matrix.SpecialLinearGroup.transvection hij c ∈ H := by
  obtain ⟨y, hy0, hya, hyi, -⟩ := exists_orth h4 a (Pi.single i 1) (Pi.single i 1)
  have h1 : PP H a y := PP_row hP hy0 hya
  have h2 : PP H (Pi.single i 1) y := PP_col h1 (single_ne_zero' i) hyi
  have h3 : PP H (Pi.single i 1) (Pi.single j 1) :=
    PP_row h2 (single_ne_zero' j) (by simp [Pi.single_apply, hij.symm])
  refine h3.2.2.2 c _ ?_
  rw [transvection_coe_vec]
  congr 2
  ext m; simp [Pi.single_apply]

lemma PP_of_ne_one {H : Subgroup (Matrix.SpecialLinearGroup κ K)} [H.Normal]
    (u : Matrix.SpecialLinearGroup κ K) (hu : u ∈ H) (d z : κ → K) (hd : (u : Matrix κ κ K) *ᵥ d ≠ d)
    (hz : z ≠ 0) (hzd : z ⬝ᵥ d = 0) (hzu : z ᵥ* (u : Matrix κ κ K) = z) :
    PP H (d - (u : Matrix κ κ K) *ᵥ d) z := by
  have hzui : z ᵥ* ((u⁻¹ : Matrix.SpecialLinearGroup κ K) : Matrix κ κ K) = z := by
    conv_lhs => rw [← hzu]
    rw [vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, vecMul_one]
  have hzud : z ⬝ᵥ (u : Matrix κ κ K) *ᵥ d = 0 := by
    rw [dotProduct_mulVec, hzu, hzd]
  refine ⟨sub_ne_zero.2 (Ne.symm hd), hz, by rw [dotProduct_sub, hzd, hzud, sub_zero], ?_⟩
  intro c T hT
  have hcd : (c • z) ⬝ᵥ d = 0 := by rw [smul_dotProduct, hzd, smul_zero]
  set s := rk1 d (c • z) hcd
  have hsi : ((s⁻¹ : Matrix.SpecialLinearGroup κ K) : Matrix κ κ K) = 1 - vecMulVec d (c • z) :=
    coe_inv_of s (1 + vecMulVec d (c • z)) (1 - vecMulVec d (c • z)) rfl (by
      rw [sub_mul, one_mul, mul_add, mul_one, vecMulVec_mul_vecMulVec, hcd, zero_smul,
        vecMulVec_zero]; abel)
  have hcu : (c • z) ᵥ* (u : Matrix κ κ K) = c • z := by rw [smul_vecMul, hzu]
  have hcui : (c • z) ᵥ* ((u⁻¹ : Matrix.SpecialLinearGroup κ K) : Matrix κ κ K) = c • z := by
    rw [smul_vecMul, hzui]
  have : T = s * u * s⁻¹ * u⁻¹ := by
    apply Subtype.ext
    rw [hT, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul, hsi, rk1_coe]
    have e1 : (1 + vecMulVec d (c • z)) * (u : Matrix κ κ K) * (1 - vecMulVec d (c • z)) *
        ((u⁻¹ : Matrix.SpecialLinearGroup κ K) : Matrix κ κ K)
        = (u : Matrix κ κ K) * ((u⁻¹ : Matrix.SpecialLinearGroup κ K) : Matrix κ κ K)
          + vecMulVec d (c • z) * (u : Matrix κ κ K) * ((u⁻¹ : Matrix.SpecialLinearGroup κ K) : Matrix κ κ K)
          - (u : Matrix κ κ K) * vecMulVec d (c • z) * ((u⁻¹ : Matrix.SpecialLinearGroup κ K) : Matrix κ κ K)
          - vecMulVec d (c • z) * (u : Matrix κ κ K) * vecMulVec d (c • z) *
            ((u⁻¹ : Matrix.SpecialLinearGroup κ K) : Matrix κ κ K) := by
      noncomm_ring
    rw [e1, mul_assoc (vecMulVec d (c • z)), ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, mul_one, mul_vecMulVec, vecMulVec_mul, vecMulVec_mul,
      vecMulVec_mul_vecMulVec, hcu, hcui, hcd, zero_smul, vecMulVec_zero,
      zero_mul, sub_zero]
    ext p q
    simp [vecMulVec_apply, Matrix.sub_apply, Matrix.add_apply]
    ring
  rw [this, mul_assoc s u]
  refine H.mul_mem ?_ (H.inv_mem hu)
  have := Subgroup.Normal.conj_mem inferInstance u hu s
  simpa [mul_assoc] using this

lemma normal_eq_top (h4 : 4 ≤ Fintype.card κ)
    (H : Subgroup (Matrix.SpecialLinearGroup κ K)) [H.Normal]
    (A : Matrix.SpecialLinearGroup κ K) (hAH : A ∈ H)
    (hA : A ∉ Subgroup.center (Matrix.SpecialLinearGroup κ K)) : H = ⊤ := by
  have hnt : Nontrivial κ := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨t, ht⟩ : ∃ t : Matrix.TransvectionStruct κ K, ¬ Commute t.toMatrix (A : Matrix κ κ K) := by
    by_contra hc
    push Not at hc
    obtain ⟨r, hr⟩ := Matrix.mem_range_scalar_of_commute_transvectionStruct hc
    apply hA
    rw [Matrix.SpecialLinearGroup.mem_center_iff]
    refine ⟨r, ?_, hr⟩
    have := A.2
    rw [← hr] at this
    simpa [Matrix.scalar_apply, Matrix.det_diagonal, Finset.prod_const] using this
  set τ := Matrix.SpecialLinearGroup.transvection t.hij t.c
  set w : κ → K := Pi.single t.j t.c
  have hτ : (τ : Matrix κ κ K) = 1 + vecMulVec (Pi.single t.i 1) w := transvection_coe_vec _ _
  have hwi : w ⬝ᵥ (Pi.single t.i 1) = 0 := by
    simp [w, Pi.single_apply, t.hij.symm]
  have hτi : ((τ⁻¹ : Matrix.SpecialLinearGroup κ K) : Matrix κ κ K) = 1 - vecMulVec (Pi.single t.i 1) w :=
    coe_inv_of τ _ _ hτ (by
      rw [sub_mul, one_mul, mul_add, mul_one, vecMulVec_mul_vecMulVec, hwi, zero_smul,
        vecMulVec_zero]; abel)
  set u := A * τ * A⁻¹ * τ⁻¹
  have huH : u ∈ H := by
    have := Subgroup.Normal.conj_mem inferInstance A⁻¹ (H.inv_mem hAH) τ
    have h2 := H.mul_mem hAH this
    simpa [u, mul_assoc] using h2
  have hu1 : u ≠ 1 := by
    intro h
    apply ht
    have h' : A * τ = τ * A := by
      have : u * τ * A = τ * A := by rw [h, one_mul]
      simpa [u, mul_assoc] using this
    have := congrArg (fun M : Matrix.SpecialLinearGroup κ K => (M : Matrix κ κ K)) h'
    simp only [Matrix.SpecialLinearGroup.coe_mul] at this
    have e : (τ : Matrix κ κ K) = t.toMatrix := by
      rw [Matrix.SpecialLinearGroup.transvection_coe]; rfl
    rw [e] at this
    exact this.symm
  obtain ⟨k, hk⟩ : ∃ k, (u : Matrix κ κ K) *ᵥ Pi.single k 1 ≠ Pi.single k 1 := by
    by_contra hc
    push Not at hc
    apply hu1
    apply Subtype.ext
    ext r q
    have := congrFun (hc q) r
    rw [mulVec_single_one] at this
    simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using this
  obtain ⟨z, hz0, hz1, hz2, hz3⟩ :=
    exists_orth h4 ((A : Matrix κ κ K) *ᵥ Pi.single t.i 1) (Pi.single t.i 1) (Pi.single k 1)
  have hzu : z ᵥ* (u : Matrix κ κ K) = z := by
    have h1 : (z ᵥ* (A : Matrix κ κ K)) ᵥ* (τ : Matrix κ κ K) = z ᵥ* (A : Matrix κ κ K) := by
      rw [hτ, vecMul_add, vecMul_one, vecMul_vecMulVec, ← dotProduct_mulVec, hz1, zero_smul,
        add_zero]
    have h2 : (z ᵥ* (A : Matrix κ κ K)) ᵥ* ((A⁻¹ : Matrix.SpecialLinearGroup κ K) : Matrix κ κ K)
        = z := by
      rw [vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.SpecialLinearGroup.coe_one, vecMul_one]
    have h3 : z ᵥ* ((τ⁻¹ : Matrix.SpecialLinearGroup κ K) : Matrix κ κ K) = z := by
      rw [hτi, vecMul_sub, vecMul_one, vecMul_vecMulVec, hz2, zero_smul, sub_zero]
    simp only [u, Matrix.SpecialLinearGroup.coe_mul, ← vecMul_vecMul]
    rw [h1, h2, h3]
  have hP := PP_of_ne_one u huH (Pi.single k 1) z hk hz0 hz3 hzu
  exact eq_top_of_transvections H (fun i j hij c => PP_transvection h4 hP hij c)

end Core

section Global

lemma card_ι : ∀ n, Fintype.card (ι n) = 2 ^ n
  | 0 => rfl
  | n+1 => by
    have h := @Fintype.card_sum (ι n) (ι n) (instFintypeι n) (instFintypeι n)
    rw [card_ι n] at h
    rw [pow_succ, mul_two, ← h]

def upM (n : ℕ) (A : SL n) : SL (n+1) :=
  ⟨(fromBlocks A.1 0 0 A.1 : Matrix (ι n ⊕ ι n) (ι n ⊕ ι n) F), by
    rw [Matrix.det_fromBlocks_zero₂₁, A.2, one_mul]⟩

lemma ρ_up (n : ℕ) (A : SL n) : ρ (n+1) (upM n A) = ρ n A := by
  ext f : 1
  exact congrFun (act_up n A.1) f

lemma range_mono : Monotone (fun n => (ρ n).range) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rintro _ ⟨A, rfl⟩
  exact ⟨upM n A, ρ_up n A⟩

def Gs : Subgroup (Equiv.Perm (ℕ → F)) := ⨆ n, (ρ n).range

lemma mem_Gs {g : Equiv.Perm (ℕ → F)} : g ∈ Gs ↔ ∃ n A, ρ n A = g := by
  rw [Gs, Subgroup.mem_iSup_of_directed range_mono.directed_le]
  simp [MonoidHom.mem_range]

lemma mem_Gs_ge {g : Equiv.Perm (ℕ → F)} (hg : g ∈ Gs) (N : ℕ) :
    ∃ m, N ≤ m ∧ ∃ A, ρ m A = g := by
  obtain ⟨n, A, rfl⟩ := mem_Gs.1 hg
  obtain ⟨B, hB⟩ := range_mono (le_max_left n N) ⟨A, rfl⟩
  exact ⟨max n N, le_max_right _ _, B, hB⟩

abbrev Gt := ↥Gs

def ψ (n : ℕ) : SL n →* Gt := (ρ n).codRestrict Gs (fun A => mem_Gs.2 ⟨n, A, rfl⟩)

lemma ψ_val (n : ℕ) (A : SL n) : ((ψ n A : Gt) : Equiv.Perm (ℕ → F)) = ρ n A := rfl

lemma ρ_injective (n : ℕ) : Function.Injective (ρ n) := by
  intro A B h
  have key : ∀ v : ι n → F, A.1 *ᵥ v = B.1 *ᵥ v := by
    intro v
    funext s
    have := congrArg (fun p : Equiv.Perm (ℕ → F) => p (fun k => v ((E n).symm k).1) (E n (s, 0))) h
    simpa [ρ_apply, act_E] using this
  apply Subtype.ext
  ext i j
  have := congrFun (key (Pi.single j 1)) i
  simpa [mulVec_single_one] using this

def σ (r : Fˣ) : Equiv.Perm (ℕ → F) where
  toFun f := (r : F) • f
  invFun f := ((r⁻¹ : Fˣ) : F) • f
  left_inv f := by simp [smul_smul]
  right_inv f := by simp [smul_smul]

lemma σ_apply (r : Fˣ) (f : ℕ → F) : σ r f = (r : F) • f := rfl

def scal (n : ℕ) (r : Fˣ) (h : (r : F) ^ (2 ^ n) = 1) : SL n :=
  ⟨scalar (ι n) (r : F), by simp [Matrix.scalar_apply, Matrix.det_diagonal, card_ι, h]⟩

lemma ρ_scal (n : ℕ) (r : Fˣ) (h : (r : F) ^ (2 ^ n) = 1) : ρ n (scal n r h) = σ r := by
  ext f k : 2
  obtain ⟨⟨s, q⟩, rfl⟩ := (E n).surjective k
  rw [ρ_apply, act_E]
  simp [scal, σ_apply, Matrix.scalar_apply]

lemma σ_comm_ρ (r : Fˣ) (n : ℕ) (A : SL n) : σ r * ρ n A = ρ n A * σ r := by
  ext f k : 2
  obtain ⟨⟨s, q⟩, rfl⟩ := (E n).surjective k
  simp only [Equiv.Perm.mul_apply, ρ_apply, act_E, σ_apply]
  have : (fun t => ((r : F) • f) (E n (t, q))) = (r : F) • fun t => f (E n (t, q)) := rfl
  rw [this, mulVec_smul]
  rw [Pi.smul_apply, Pi.smul_apply, act_E]

lemma σ_mem_center (r : Fˣ) (h : σ r ∈ Gs) : (⟨σ r, h⟩ : Gt) ∈ Subgroup.center Gt := by
  rw [Subgroup.mem_center_iff]
  rintro ⟨g, hg⟩
  obtain ⟨n, A, rfl⟩ := mem_Gs.1 hg
  apply Subtype.ext
  exact (σ_comm_ρ r n A).symm

lemma center_SL_of (n : ℕ) (A : SL n) (h : ψ n A ∈ Subgroup.center Gt) :
    A ∈ Subgroup.center (SL n) := by
  rw [Subgroup.mem_center_iff] at h ⊢
  intro B
  apply ρ_injective n
  have := congrArg Subtype.val (h (ψ n B))
  simpa [ψ_val, map_mul] using this

lemma scal_of_center (n : ℕ) (A : SL n) (h : A ∈ Subgroup.center (SL n)) :
    ∃ r : Fˣ, ∃ hr : (r : F) ^ (2 ^ n) = 1, A = scal n r hr := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff] at h
  obtain ⟨r, hr, hA⟩ := h
  rw [card_ι] at hr
  have hr0 : r ≠ 0 := by
    rintro rfl; simp at hr
  refine ⟨Units.mk0 r hr0, by simpa using hr, Subtype.ext ?_⟩
  rw [← hA]; rfl

lemma ψ_center_of (n : ℕ) (A : SL n) (h : A ∈ Subgroup.center (SL n)) :
    ψ n A ∈ Subgroup.center Gt := by
  obtain ⟨r, hr, rfl⟩ := scal_of_center n A h
  have hm : σ r ∈ Gs := mem_Gs.2 ⟨n, _, ρ_scal n r hr⟩
  have : ψ n (scal n r hr) = ⟨σ r, hm⟩ := Subtype.ext (ρ_scal n r hr)
  rw [this]
  exact σ_mem_center r hm

lemma center_Gt (z : Gt) (hz : z ∈ Subgroup.center Gt) :
    ∃ n, ∃ r : Fˣ, (r : F) ^ (2 ^ n) = 1 ∧ (z : Equiv.Perm (ℕ → F)) = σ r := by
  obtain ⟨n, A, hA⟩ := mem_Gs.1 z.2
  have hz' : ψ n A = z := Subtype.ext hA
  rw [← hz'] at hz
  obtain ⟨r, hr, rfl⟩ := scal_of_center n A (center_SL_of n A hz)
  exact ⟨n, r, hr, by rw [← hz', ψ_val, ρ_scal]⟩

lemma four_le (m : ℕ) (hm : 2 ≤ m) : 4 ≤ Fintype.card (ι m) := by
  rw [card_ι]
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm

lemma normal_Gt (N : Subgroup Gt) [N.Normal] (x : Gt) (hxN : x ∈ N)
    (hx : x ∉ Subgroup.center Gt) : N = ⊤ := by
  rw [eq_top_iff]
  intro y _
  obtain ⟨n, A, hA⟩ := mem_Gs.1 x.2
  obtain ⟨m, hm, B, hB⟩ := mem_Gs_ge y.2 (max n 2)
  obtain ⟨A', hA'⟩ := range_mono (le_trans (le_max_left n 2) hm) ⟨A, rfl⟩
  have hxA' : ψ m A' = x := Subtype.ext (by rw [ψ_val]; exact hA'.trans hA)
  have hyB : ψ m B = y := Subtype.ext hB
  have hH : N.comap (ψ m) = ⊤ :=
    normal_eq_top (four_le m (le_trans (le_max_right n 2) hm)) _ A'
      (by rw [Subgroup.mem_comap, hxA']; exact hxN)
      (fun hc => hx (hxA' ▸ ψ_center_of m A' hc))
  have : B ∈ N.comap (ψ m) := hH ▸ Subgroup.mem_top B
  rw [Subgroup.mem_comap, hyB] at this
  exact this

lemma transv_injective_quot :
    Function.Injective (fun c : F => (QuotientGroup.mk (ψ 1
      (Matrix.SpecialLinearGroup.transvection (Sum.inl_ne_inr : (Sum.inl () : ι 1) ≠ Sum.inr ()) c))
        : Gt ⧸ Subgroup.center Gt)) := by
  intro c d h
  simp only at h
  rw [QuotientGroup.eq, ← map_inv, ← map_mul] at h
  have h2 := center_SL_of 1 _ h
  have e : (Matrix.SpecialLinearGroup.transvection (Sum.inl_ne_inr : (Sum.inl () : ι 1) ≠ Sum.inr ()) c)⁻¹ *
      Matrix.SpecialLinearGroup.transvection (Sum.inl_ne_inr : (Sum.inl () : ι 1) ≠ Sum.inr ()) d =
      Matrix.SpecialLinearGroup.transvection (Sum.inl_ne_inr : (Sum.inl () : ι 1) ≠ Sum.inr ()) (-c + d) := by
    rw [inv_mul_eq_iff_eq_mul]
    apply Subtype.ext
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.transvection_coe]
    rw [← Matrix.transvection, ← Matrix.transvection, ← Matrix.transvection,
      Matrix.transvection_mul_transvection_same]
    · ring_nf
    · exact Sum.inl_ne_inr
  rw [e, Matrix.SpecialLinearGroup.transvection_mem_center_iff] at h2
  linear_combination -h2

instance infinite_quot : Infinite (Gt ⧸ Subgroup.center Gt) :=
  Infinite.of_injective _ transv_injective_quot

lemma simple_quot : IsSimpleGroup (Gt ⧸ Subgroup.center Gt) := by
  constructor
  intro N' hN'
  by_cases h : N'.comap (QuotientGroup.mk' (Subgroup.center Gt)) ≤ Subgroup.center Gt
  · left
    rw [eq_bot_iff]
    intro q hq
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff]
    exact h hq
  · right
    obtain ⟨x, hxN, hx⟩ := Set.not_subset.1 h
    have := normal_Gt (N'.comap (QuotientGroup.mk' (Subgroup.center Gt))) x hxN hx
    rw [eq_top_iff]
    intro q _
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    have hy : y ∈ N'.comap (QuotientGroup.mk' (Subgroup.center Gt)) := this ▸ Subgroup.mem_top y
    exact hy

lemma exists_third {m : ℕ} (hm : 2 ≤ m) (i j : ι m) : ∃ k, i ≠ k ∧ k ≠ j := by
  by_contra hc
  push Not at hc
  have hsub : (Finset.univ : Finset (ι m)) ⊆ {i, j} := by
    intro k _
    by_cases hik : i = k
    · simp [hik]
    · simp [(hc k hik).symm]
  have := Finset.card_le_card hsub
  rw [Finset.card_univ] at this
  have h2 := Finset.card_le_two (a := i) (b := j)
  have h4 := four_le m hm
  omega

lemma commutator_Gt : commutator Gt = ⊤ := by
  rw [eq_top_iff]
  intro y _
  obtain ⟨m, hm, B, hB⟩ := mem_Gs_ge y.2 2
  have hyB : ψ m B = y := Subtype.ext hB
  have : Nontrivial (ι m) := Fintype.one_lt_card_iff_nontrivial.1 (by have := four_le m hm; omega)
  have hH : (commutator Gt).comap (ψ m) = ⊤ := by
    apply eq_top_of_transvections
    intro i j hij c
    obtain ⟨k, hik, hkj⟩ := exists_third hm i j
    rw [← one_mul c, ← steinberg hik hkj hij, Subgroup.mem_comap]
    simp only [map_mul, map_inv]
    rw [← commutatorElement_def, commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have : B ∈ (commutator Gt).comap (ψ m) := hH ▸ Subgroup.mem_top B
  rw [Subgroup.mem_comap, hyB] at this
  exact this

end Global

end

end OMA.MO317678

namespace OMA.MO317678

noncomputable section

section Iso

variable {A B : Type*} [Group A] [Group B]

lemma lift_pow (a : ℕ → A) (ha : ∀ n, a (n+1) ^ 2 = a n) (n : ℕ) :
    ∀ j, a n = a (n+j) ^ (2^j)
  | 0 => by simp
  | j+1 => by
    rw [lift_pow a ha n j, ← ha (n+j), ← pow_mul, pow_succ', Nat.add_assoc]

lemma lift_zpow (a : ℕ → A) (ha : ∀ n, a (n+1) ^ 2 = a n) (n m : ℕ) (k : ℤ) :
    a n ^ k = a (n+m) ^ ((2:ℤ)^m * k) := by
  rw [zpow_mul, lift_pow a ha n m]
  norm_cast

lemma key_iff (a : ℕ → A) (ha : ∀ n, a (n+1) ^ 2 = a n) (hoa : ∀ n, orderOf (a n) = 2^n)
    (n m : ℕ) (k l : ℤ) :
    a n ^ k = a m ^ l ↔ ((2:ℤ)^(n+m)) ∣ (2:ℤ)^n * l - (2:ℤ)^m * k := by
  rw [lift_zpow a ha n m k, lift_zpow a ha m n l, Nat.add_comm m n, zpow_eq_zpow_iff_modEq,
    Int.modEq_iff_dvd, hoa]
  push_cast
  rfl

lemma transfer (a : ℕ → A) (ha : ∀ n, a (n+1) ^ 2 = a n) (hoa : ∀ n, orderOf (a n) = 2^n)
    (b : ℕ → B) (hb : ∀ n, b (n+1) ^ 2 = b n) (hob : ∀ n, orderOf (b n) = 2^n)
    (n m : ℕ) (k l : ℤ) (h : a n ^ k = a m ^ l) : b n ^ k = b m ^ l := by
  rw [key_iff b hb hob]; rw [key_iff a ha hoa] at h; exact h

lemma iso_of_seq (a : ℕ → A) (ha : ∀ n, a (n+1) ^ 2 = a n) (hoa : ∀ n, orderOf (a n) = 2^n)
    (b : ℕ → B) (hb : ∀ n, b (n+1) ^ 2 = b n) (hob : ∀ n, orderOf (b n) = 2^n)
    (hA : ∀ x, ∃ n, ∃ k : ℤ, x = a n ^ k) (hB : ∀ y, ∃ n, ∃ k : ℤ, y = b n ^ k) :
    Nonempty (A ≃* B) := by
  classical
  let N : A → ℕ := fun x => (hA x).choose
  let K : A → ℤ := fun x => (hA x).choose_spec.choose
  have hNK : ∀ x, x = a (N x) ^ (K x) := fun x => (hA x).choose_spec.choose_spec
  let f : A → B := fun x => b (N x) ^ (K x)
  have hf : ∀ n (k : ℤ), f (a n ^ k) = b n ^ k := fun n k =>
    transfer a ha hoa b hb hob (N (a n ^ k)) n (K (a n ^ k)) k (hNK (a n ^ k)).symm
  let fh : A →* B :=
    { toFun := f
      map_one' := by
        have := hf 0 0
        simpa using this
      map_mul' := by
        intro x y
        obtain ⟨n, k, rfl⟩ := hA x
        obtain ⟨m, l, rfl⟩ := hA y
        show f _ = f _ * f _
        rw [hf, hf, lift_zpow a ha n m k,
          lift_zpow a ha m n l, Nat.add_comm m n, ← zpow_add, hf,
          lift_zpow b hb n m k, lift_zpow b hb m n l,
          Nat.add_comm m n, ← zpow_add] }
  refine ⟨MulEquiv.ofBijective fh ⟨?_, ?_⟩⟩
  · intro x y hxy
    obtain ⟨n, k, rfl⟩ := hA x
    obtain ⟨m, l, rfl⟩ := hA y
    change f _ = f _ at hxy
    rw [hf, hf] at hxy
    exact transfer b hb hob a ha hoa _ _ _ _ hxy
  · intro y
    obtain ⟨n, k, rfl⟩ := hB y
    exact ⟨a n ^ k, hf n k⟩

end Iso

end

end OMA.MO317678

namespace OMA.MO317678

noncomputable section

example : CharP F 3 := inferInstance
example : PerfectRing F 3 := inferInstance

lemma neg_one_ne_one_F : (-1 : F) ≠ 1 := by
  intro h
  have h2 : ((2 : ℕ) : F) = 0 := by
    push_cast; linear_combination -h
  rw [CharP.cast_eq_zero_iff F 3] at h2
  omega

def ζ : ℕ → F
  | 0 => 1
  | 1 => -1
  | n+2 => Classical.choose (IsAlgClosed.exists_pow_nat_eq (ζ (n+1)) two_pos)

lemma ζ_sq : ∀ n, ζ (n+1) ^ 2 = ζ n
  | 0 => by simp [ζ]
  | n+1 => Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (ζ (n+1)) two_pos)

lemma ζ_pow : ∀ n, ζ n ^ (2^n) = 1
  | 0 => by simp [ζ]
  | n+1 => by rw [pow_succ', pow_mul, ζ_sq, ζ_pow n]

lemma ζ_half : ∀ n, ζ (n+1) ^ (2^n) = -1
  | 0 => by simp [ζ]
  | n+1 => by rw [pow_succ', pow_mul, ζ_sq, ζ_half n]

lemma ζ_ne (n : ℕ) : ζ n ≠ 0 := by
  intro h
  have := ζ_pow n
  rw [h, zero_pow (by positivity)] at this
  exact zero_ne_one this

def u (n : ℕ) : Fˣ := Units.mk0 (ζ n) (ζ_ne n)

lemma u_sq (n : ℕ) : u (n+1) ^ 2 = u n := Units.ext (by simp [u, ζ_sq])

lemma u_order : ∀ n, orderOf (u n) = 2 ^ n
  | 0 => by
    have : u 0 = 1 := Units.ext (by simp [u, ζ])
    simp [this]
  | n+1 => by
    apply orderOf_eq_prime_pow
    · intro h
      have := congrArg Units.val h
      simp [u, ζ_half] at this
      exact neg_one_ne_one_F this
    · exact Units.ext (by simp [u, ζ_pow])

def σh : Fˣ →* Equiv.Perm (ℕ → F) where
  toFun := σ
  map_one' := by ext f k : 2; simp [σ_apply]
  map_mul' r s := by ext f k : 2; simp [σ_apply, mul_assoc]

lemma σh_injective : Function.Injective σh := by
  intro r s h
  have := congrFun (congrArg (fun p : Equiv.Perm (ℕ → F) => p (fun _ => 1)) h) 0
  simp [σh, σ_apply] at this
  exact Units.ext this

lemma σu_mem (n : ℕ) : σ (u n) ∈ Gs := mem_Gs.2 ⟨n, _, ρ_scal n (u n) (by simp [u, ζ_pow])⟩

def bz (n : ℕ) : Subgroup.center Gt :=
  ⟨⟨σ (u n), σu_mem n⟩, σ_mem_center _ _⟩

lemma bz_val (n : ℕ) (k : ℤ) : (((bz n ^ k : Subgroup.center Gt) : Gt) : Equiv.Perm (ℕ → F))
    = σh (u n ^ k) := by
  rw [map_zpow]
  simp [bz]
  rfl

lemma bz_sq (n : ℕ) : bz (n+1) ^ 2 = bz n := by
  apply Subtype.ext; apply Subtype.ext
  have := bz_val (n+1) 2
  simp only [zpow_ofNat] at this
  rw [this, u_sq]; rfl

lemma bz_order (n : ℕ) : orderOf (bz n) = 2 ^ n := by
  rw [← Subgroup.orderOf_coe, ← Subgroup.orderOf_coe]
  show orderOf (σh (u n)) = _
  rw [orderOf_injective σh σh_injective, u_order]

lemma bz_cover (z : Subgroup.center Gt) : ∃ n, ∃ k : ℤ, z = bz n ^ k := by
  obtain ⟨n, r, hr, hz⟩ := center_Gt z z.2
  have hprim : IsPrimitiveRoot (ζ n) (2^n) := by
    have := IsPrimitiveRoot.orderOf (u n)
    rw [u_order] at this
    exact IsPrimitiveRoot.coe_units_iff.mpr this
  obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one hr
  refine ⟨n, i, ?_⟩
  apply Subtype.ext; apply Subtype.ext
  rw [bz_val, hz]
  have : u n ^ (i : ℤ) = r := Units.ext (by simp [u, hi])
  rw [this]; rfl

end

end OMA.MO317678

namespace OMA.MO317678

noncomputable section

open OMA.S_mo_317678 in
def ap (n : ℕ) : Multiplicative (pruefer 2) :=
  Multiplicative.ofAdd ⟨(((1:ℚ) / 2 ^ n : ℚ) : AddCircle (1:ℚ)), ⟨n, by
    show (2^n : ℕ) • (((1:ℚ)/2^n : ℚ) : AddCircle (1:ℚ)) = 0
    rw [← AddCircle.coe_nsmul (p := (1:ℚ)), nsmul_eq_mul]
    push_cast
    rw [mul_one_div_cancel (by positivity : (2:ℚ)^n ≠ 0)]
    exact AddCircle.coe_period (p := (1:ℚ))⟩⟩

lemma ap_sq (n : ℕ) : ap (n+1) ^ 2 = ap n := by
  unfold ap
  rw [← ofAdd_nsmul]
  congr 1
  apply Subtype.ext
  show (2:ℕ) • (((1:ℚ) / 2 ^ (n+1) : ℚ) : AddCircle (1:ℚ)) = _
  rw [← AddCircle.coe_nsmul]
  congr 1
  rw [nsmul_eq_mul, pow_succ]; push_cast; field_simp

lemma ap_order (n : ℕ) : orderOf (ap n) = 2 ^ n := by
  unfold ap
  rw [orderOf_ofAdd_eq_addOrderOf, ← addOrderOf_injective (OMA.S_mo_317678.pruefer 2).subtype Subtype.val_injective]
  show addOrderOf ((((1:ℚ) / 2 ^ n : ℚ) : AddCircle (1:ℚ))) = _
  have : ((1:ℚ) / 2 ^ n) = (1:ℚ) / ((2 ^ n : ℕ) : ℚ) := by push_cast; rfl
  rw [this, AddCircle.addOrderOf_period_div (by positivity)]

open OMA.S_mo_317678 in
lemma ap_cover (x : Multiplicative (pruefer 2)) : ∃ n, ∃ k : ℤ, x = ap n ^ k := by
  obtain ⟨⟨c, n, hn⟩, rfl⟩ : ∃ y, Multiplicative.ofAdd y = x := ⟨Multiplicative.toAdd x, rfl⟩
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective c
  change (2 ^ n) • ((q : ℚ) : AddCircle (1:ℚ)) = 0 at hn
  rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at hn
  obtain ⟨m, hm⟩ := hn
  refine ⟨n, m, ?_⟩
  unfold ap
  rw [← ofAdd_zsmul]
  congr 1
  apply Subtype.ext
  show ((q : ℚ) : AddCircle (1:ℚ)) = m • (((1:ℚ) / 2 ^ n : ℚ) : AddCircle (1:ℚ))
  rw [← AddCircle.coe_zsmul]
  congr 1
  rw [zsmul_eq_mul, nsmul_eq_mul] at hm
  rw [zsmul_eq_mul]
  push_cast at hm
  field_simp
  linarith

def Φ (φ : F ≃+* F) : Equiv.Perm (ℕ → F) where
  toFun f := fun k => φ (f k)
  invFun f := fun k => φ.symm (f k)
  left_inv f := by funext k; simp
  right_inv f := by funext k; simp

lemma Φ_ρ (φ : F ≃+* F) (n : ℕ) (A : SL n) :
    Φ φ * ρ n A = ρ n (Matrix.SpecialLinearGroup.map φ.toRingHom A) * Φ φ := by
  ext f k : 2
  obtain ⟨⟨s, q⟩, rfl⟩ := (E n).surjective k
  show φ (act n A.1 f (E n (s, q))) = act n (Matrix.SpecialLinearGroup.map φ.toRingHom A).1
    (fun k => φ (f k)) (E n (s, q))
  rw [act_E, act_E]
  exact RingHom.map_mulVec φ.toRingHom _ _ _

lemma Φ_symm (φ : F ≃+* F) : (Φ φ)⁻¹ = Φ φ.symm := by
  ext f k : 2
  rfl

lemma conj_mem (φ : F ≃+* F) (g : Equiv.Perm (ℕ → F)) (hg : g ∈ Gs) :
    Φ φ * g * (Φ φ)⁻¹ ∈ Gs := by
  obtain ⟨n, A, rfl⟩ := mem_Gs.1 hg
  rw [Φ_ρ, mul_inv_cancel_right]
  exact mem_Gs.2 ⟨n, _, rfl⟩

def conjAut (φ : F ≃+* F) : MulAut Gt where
  toFun g := ⟨Φ φ * g * (Φ φ)⁻¹, conj_mem φ g g.2⟩
  invFun g := ⟨(Φ φ)⁻¹ * g * Φ φ, by
    have := conj_mem φ.symm g g.2
    rwa [Φ_symm φ.symm, RingEquiv.symm_symm, ← Φ_symm φ] at this⟩
  left_inv g := by apply Subtype.ext; simp [mul_assoc]
  right_inv g := by apply Subtype.ext; simp [mul_assoc]
  map_mul' g h := by apply Subtype.ext; simp [mul_assoc]

abbrev φ3 : F ≃+* F := frobeniusEquiv F 3

lemma φ3_apply (x : F) : φ3 x = x ^ 3 := rfl

lemma conjAut_pow (φ : F ≃+* F) : ∀ (m : ℕ) (g : Gt),
    (((conjAut φ ^ m) g : Gt) : Equiv.Perm (ℕ → F)) = Φ φ ^ m * g * (Φ φ ^ m)⁻¹
  | 0, g => by simp
  | m+1, g => by
    rw [pow_succ', MulAut.mul_apply]
    show Φ φ * (((conjAut φ ^ m) g : Gt) : Equiv.Perm (ℕ → F)) * (Φ φ)⁻¹ = _
    rw [conjAut_pow φ m g, pow_succ']
    group

lemma Φ_σ (r : Fˣ) : Φ φ3 * σ r * (Φ φ3)⁻¹ = σ (r ^ 3) := by
  rw [mul_inv_eq_iff_eq_mul]
  ext f k : 2
  show φ3 ((r : F) * f k) = ((r ^ 3 : Fˣ) : F) * φ3 (f k)
  rw [map_mul, φ3_apply, φ3_apply, Units.val_pow_eq_pow_val]

lemma Φ_pow_σ (r : Fˣ) : ∀ m : ℕ, Φ φ3 ^ m * σ r * (Φ φ3 ^ m)⁻¹ = σ (r ^ (3 ^ m))
  | 0 => by simp
  | m+1 => by
    have h := Φ_σ (r ^ (3 ^ m))
    rw [← Φ_pow_σ r m] at h
    rw [pow_succ (3:ℕ) m, pow_mul, ← h, pow_succ']
    group

lemma not_dvd_aux (m : ℕ) (hm : 0 < m) : ¬ (4 ^ m ∣ 3 ^ m - 1) := by
  intro h
  have h1 : 1 < 3 ^ m := Nat.one_lt_pow (by omega) (by norm_num)
  have h2 : 3 ^ m < 4 ^ m := Nat.pow_lt_pow_left (by norm_num) (by omega)
  have := Nat.le_of_dvd (by omega) h
  omega

end

end OMA.MO317678

open OMA.MO317678 in
theorem OMA.solution : type_of% @OMA.S_mo_317678.main := by
  refine ⟨Gt, inferInstance, commutator_Gt, ⟨2, Nat.prime_two, ?_⟩,
    Or.inl ⟨infinite_quot, simple_quot⟩, conjAut φ3, ?_⟩
  · obtain ⟨e⟩ := iso_of_seq ap ap_sq ap_order bz bz_sq bz_order ap_cover bz_cover
    exact ⟨e.symm⟩
  · intro m hm
    refine ⟨bz (2 * m), ?_⟩
    intro h
    have h1 := conjAut_pow φ3 m (bz (2 * m))
    rw [h] at h1
    have h2 : σ (u (2 * m)) = σ (u (2 * m) ^ (3 ^ m)) := by
      rw [← Φ_pow_σ]; exact h1
    have h3 : u (2 * m) ^ (3 ^ m) = u (2 * m) ^ 1 := by
      rw [pow_one]; exact (σh_injective h2).symm
    rw [pow_eq_pow_iff_modEq, u_order] at h3
    apply not_dvd_aux m hm
    have h4 : 3 ^ m - 1 + 1 ≡ 0 + 1 [MOD 2 ^ (2 * m)] := by
      have : 3 ^ m - 1 + 1 = 3 ^ m := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num))
      rw [this]; exact h3
    have h5 := Nat.ModEq.add_right_cancel' 1 h4
    rw [pow_mul] at h5
    exact (Nat.modEq_zero_iff_dvd.1 h5)
