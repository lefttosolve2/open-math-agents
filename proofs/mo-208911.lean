import OMAStatements.S_mo_208911

namespace OMA.P_mo_208911

open OMA.S_mo_208911

/-! ### Section 1: Finite Sums and Matrix Algebra Primitives -/

private theorem finSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h ⟨k, Nat.lt_succ_self k⟩]

private theorem finSum_zero {n : Nat} : finSum (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum, ih, Int.add_zero]

private theorem finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

private theorem finSum_sub {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

private theorem finSum_neg {n : Nat} (f : Fin n → Int) :
    finSum (fun i => -(f i)) = -(finSum f) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc)]
    omega

private theorem finSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), Int.mul_add]

private theorem finSum_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), Int.add_mul]

private theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → Int) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    exact finSum_zero.symm
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j), ← finSum_add]

private theorem finSum_single {n : Nat} (f : Fin n → Int) (i₀ : Fin n)
    (h : ∀ i : Fin n, i ≠ i₀ → f i = 0) :
    finSum f = f i₀ := by
  induction n with
  | zero => exact Fin.elim0 i₀
  | succ k ih =>
    simp only [finSum]
    by_cases hlast : i₀.val = k
    · have hi₀ : i₀ = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hlast
      subst hi₀
      have hzero : finSum (fun i : Fin k => f i.castSucc) = 0 := by
        rw [finSum_congr (fun i => h i.castSucc (fun h1 => by
          have := congrArg Fin.val h1
          simp only [Fin.val_castSucc] at this
          omega))]
        exact finSum_zero
      rw [hzero, Int.zero_add]
    · have hlt : i₀.val < k := by omega
      let j₀ : Fin k := ⟨i₀.val, hlt⟩
      have hj₀ : j₀.castSucc = i₀ := Fin.ext rfl
      have h0 : f ⟨k, Nat.lt_succ_self k⟩ = 0 := h ⟨k, Nat.lt_succ_self k⟩ (fun h1 => by
        have := congrArg Fin.val h1
        dsimp only at this
        omega)
      rw [h0, Int.add_zero]
      have hrec := ih (fun i : Fin k => f i.castSucc) j₀ (fun i hi =>
        h i.castSucc (fun h1 => hi (Fin.ext (by
          have := congrArg Fin.val h1
          simp only [Fin.val_castSucc] at this
          exact this))))
      rw [hrec, hj₀]

private theorem matMul_assoc {n : Nat} (A B C : Mat n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  unfold matMul
  calc
    finSum (fun k => finSum (fun l => A i l * B l k) * C k j)
      = finSum (fun k => finSum (fun l => A i l * B l k * C k j)) := by
          apply finSum_congr; intro k; rw [← finSum_mul_right]
    _ = finSum (fun l => finSum (fun k => A i l * B l k * C k j)) := finSum_comm _
    _ = finSum (fun l => finSum (fun k => A i l * (B l k * C k j))) := by
          apply finSum_congr; intro l; apply finSum_congr; intro k; exact Int.mul_assoc _ _ _
    _ = finSum (fun l => A i l * finSum (fun k => B l k * C k j)) := by
          apply finSum_congr; intro l; rw [finSum_mul_left]

private theorem matMul_id_left {n : Nat} (A : Mat n) : matMul matId A = A := by
  funext i j
  unfold matMul matId
  rw [finSum_single _ i (fun k hk => by
    have hne : i ≠ k := fun h => hk h.symm
    simp [hne])]
  simp

private theorem matMul_id_right {n : Nat} (A : Mat n) : matMul A matId = A := by
  funext i j
  unfold matMul matId
  rw [finSum_single _ j (fun k hk => by simp [hk])]
  simp

private theorem matMul_add_left {n : Nat} (A B C : Mat n) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j
  unfold matMul matAdd
  rw [← finSum_add]
  apply finSum_congr; intro k; exact Int.add_mul _ _ _

private theorem matMul_add_right {n : Nat} (A B C : Mat n) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j
  unfold matMul matAdd
  rw [← finSum_add]
  apply finSum_congr; intro k; exact Int.mul_add _ _ _

private theorem matMul_neg_left {n : Nat} (A B : Mat n) :
    matMul (matNeg A) B = matNeg (matMul A B) := by
  funext i j
  unfold matMul matNeg
  rw [← finSum_neg]
  apply finSum_congr; intro k; exact Int.neg_mul _ _

private theorem matMul_neg_right {n : Nat} (A B : Mat n) :
    matMul A (matNeg B) = matNeg (matMul A B) := by
  funext i j
  unfold matMul matNeg
  rw [← finSum_neg]
  apply finSum_congr; intro k; exact Int.mul_neg _ _

private theorem matMul_scale_left {n : Nat} (c : Int) (A B : Mat n) :
    matMul (matScale c A) B = matScale c (matMul A B) := by
  funext i j
  unfold matMul matScale
  rw [← finSum_mul_left]
  apply finSum_congr; intro k; exact Int.mul_assoc _ _ _

private theorem matMul_scale_right {n : Nat} (c : Int) (A B : Mat n) :
    matMul A (matScale c B) = matScale c (matMul A B) := by
  funext i j
  unfold matMul matScale
  rw [← finSum_mul_left]
  apply finSum_congr; intro k
  rw [← Int.mul_assoc, Int.mul_comm (A i k) c, Int.mul_assoc]

private theorem matNeg_neg {n : Nat} (A : Mat n) : matNeg (matNeg A) = A := by
  funext i j; unfold matNeg; omega

private theorem matTrans_mul {n : Nat} (A B : Mat n) :
    matTrans (matMul A B) = matMul (matTrans B) (matTrans A) := by
  funext i j
  unfold matTrans matMul
  apply finSum_congr; intro k; exact Int.mul_comm _ _

private theorem matTrace_mul_comm {n : Nat} (A B : Mat n) :
    matTrace (matMul A B) = matTrace (matMul B A) := by
  unfold matTrace matMul
  rw [finSum_comm]
  apply finSum_congr; intro i; apply finSum_congr; intro j; exact Int.mul_comm _ _

private theorem matTrace_neg {n : Nat} (A : Mat n) :
    matTrace (matNeg A) = -(matTrace A) := by
  unfold matTrace matNeg
  exact finSum_neg _

private theorem matTrace_sub {n : Nat} (A B : Mat n) :
    matTrace (matSub A B) = matTrace A - matTrace B := by
  unfold matTrace matSub
  exact finSum_sub _ _

private theorem matTrace_scale {n : Nat} (c : Int) (A : Mat n) :
    matTrace (matScale c A) = c * matTrace A := by
  unfold matTrace matScale
  exact finSum_mul_left _ _

private theorem isSkew_entry {n : Nat} {A : Mat n} (hA : IsSkew A) (i j : Fin n) :
    A j i = -(A i j) := by
  have := congrFun (congrFun hA i) j
  exact this

private theorem isSkew_diag {n : Nat} {A : Mat n} (hA : IsSkew A) (i : Fin n) :
    A i i = 0 := by
  have h := isSkew_entry hA i i
  omega

private theorem isSkew_bracket {n : Nat} {A B : Mat n} (hA : IsSkew A) (hB : IsSkew B) :
    IsSkew (matBracket A B) := by
  unfold IsSkew matBracket
  funext i j
  have h1 : matTrans (matMul A B) = matMul B A := by
    rw [matTrans_mul, hB, hA, matMul_neg_left, matMul_neg_right, matNeg_neg]
  have h2 : matTrans (matMul B A) = matMul A B := by
    rw [matTrans_mul, hA, hB, matMul_neg_left, matMul_neg_right, matNeg_neg]
  have e1 := congrFun (congrFun h1 i) j
  have e2 := congrFun (congrFun h2 i) j
  unfold matTrans at e1 e2
  unfold matTrans matSub matNeg
  dsimp only
  omega

/-! ### Section 2: Concrete Clifford Identities on `cliffG` -/

private theorem cliffG_skew_entry : ∀ (a : Fin 7) (i j : Fin 8),
    matTrans (cliffG a) i j = matNeg (cliffG a) i j := by
  decide

private theorem cliffG_skew (a : Fin 7) : IsSkew (cliffG a) := by
  funext i j
  exact cliffG_skew_entry a i j

private theorem cliffG_sq_entry : ∀ (a : Fin 7) (i j : Fin 8),
    matMul (cliffG a) (cliffG a) i j = matNeg matId i j := by
  decide

private theorem cliffG_sq (a : Fin 7) : matMul (cliffG a) (cliffG a) = matNeg matId := by
  funext i j
  exact cliffG_sq_entry a i j

private theorem cliffG_anticomm_entry : ∀ (a b : Fin 7) (i j : Fin 8),
    a ≠ b → matAdd (matMul (cliffG a) (cliffG b)) (matMul (cliffG b) (cliffG a)) i j = 0 := by
  decide

private theorem cliffG_anticomm (a b : Fin 7) (hab : a ≠ b) :
    matAdd (matMul (cliffG a) (cliffG b)) (matMul (cliffG b) (cliffG a)) = matZero := by
  funext i j
  exact cliffG_anticomm_entry a b i j hab

private theorem cliffG_mul_swap (a b : Fin 7) (hab : a ≠ b) :
    matMul (cliffG a) (cliffG b) = matNeg (matMul (cliffG b) (cliffG a)) := by
  funext i j
  have h := cliffG_anticomm_entry a b i j hab
  unfold matAdd at h
  unfold matNeg
  omega

private theorem cliffG_prod_skew (a b : Fin 7) (hab : a ≠ b) :
    IsSkew (matMul (cliffG b) (cliffG a)) := by
  unfold IsSkew
  rw [matTrans_mul, cliffG_skew a, cliffG_skew b, matMul_neg_left, matMul_neg_right, matNeg_neg]
  exact cliffG_mul_swap a b hab

private theorem cliffG_trace_triple : ∀ (a b c : Fin 7),
    b ≠ c → matTrace (matMul (cliffG a) (matMul (cliffG b) (cliffG c))) = 0 := by
  decide

private theorem cliffG_trace_quad : ∀ (a b c d : Fin 7),
    a ≠ b → c.val < d.val →
    matTrace (matMul (matMul (cliffG a) (cliffG b)) (matMul (cliffG d) (cliffG c))) =
    if a = c ∧ b = d then 8 else if a = d ∧ b = c then -8 else 0 := by
  decide

private theorem cliffG_trace_pair : ∀ (a b : Fin 7),
    matTrace (matMul (cliffG a) (cliffG b)) = if a = b then -8 else 0 := by
  decide

/-! ### Section 3: Standard Skew-Symmetric Basis and Linearity -/

/-- Standard skew-symmetric basis matrix `E_{p,q} - E_{q,p}` in `so(n)`. -/
private def basisE {n : Nat} (p q : Fin n) : Mat n :=
  fun i j => (if i = p ∧ j = q then 1 else 0) - (if i = q ∧ j = p then 1 else 0)

private theorem skew_basis_decomp {n : Nat} {A : Mat n} (hA : IsSkew A) (i j : Fin n) :
    A i j =
    finSum (fun p : Fin n =>
      finSum (fun q : Fin n =>
        if p.val < q.val then A p q * basisE p q i j else 0)) := by
  by_cases hij : i.val = j.val
  · have heq : i = j := Fin.ext hij
    subst heq
    rw [isSkew_diag hA i]
    symm
    have h0 : ∀ p : Fin n, finSum (fun q : Fin n =>
        if p.val < q.val then A p q * basisE p q i i else 0) = 0 := by
      intro p
      rw [finSum_congr (g := fun _ => 0) (fun q => by
        by_cases hlt : p.val < q.val
        · simp only [hlt, ↓reduceIte, basisE]
          have hne : p ≠ q := fun h => by subst h; omega
          by_cases hip : i = p
          · subst hip; simp [hne]
          · simp [hip]
        · simp [hlt])]
      exact finSum_zero
    rw [finSum_congr h0]
    exact finSum_zero
  · by_cases hlt : i.val < j.val
    · rw [finSum_single _ i (fun p hp => by
        rw [finSum_congr (g := fun _ => 0) (fun q => by
          by_cases hpq : p.val < q.val
          · simp only [hpq, ↓reduceIte, basisE]
            have h1 : ¬ (i = p ∧ j = q) := fun h => hp h.1.symm
            have h2 : ¬ (i = q ∧ j = p) := fun h => by
              have := congrArg Fin.val h.1
              have := congrArg Fin.val h.2
              omega
            simp [h1, h2]
          · simp [hpq])]
        exact finSum_zero)]
      rw [finSum_single _ j (fun q hq => by
        by_cases hiq : i.val < q.val
        · simp only [hiq, ↓reduceIte, basisE]
          have h1 : j ≠ q := hq.symm
          have h2 : ¬ (i = q ∧ j = i) := fun h => by
            have := congrArg Fin.val h.1; omega
          simp [h1, h2]
        · simp [hiq])]
      simp only [hlt, ↓reduceIte, basisE]
      have hne : ¬ (i = j ∧ j = i) := fun h => hij (congrArg Fin.val h.1)
      simp [hne]
    · have hgt : j.val < i.val := by omega
      rw [finSum_single _ j (fun p hp => by
        rw [finSum_congr (g := fun _ => 0) (fun q => by
          by_cases hpq : p.val < q.val
          · simp only [hpq, ↓reduceIte, basisE]
            have h1 : ¬ (i = p ∧ j = q) := fun h => by
              have := congrArg Fin.val h.1
              have := congrArg Fin.val h.2
              omega
            have h2 : ¬ (i = q ∧ j = p) := fun h => hp h.2.symm
            simp [h1, h2]
          · simp [hpq])]
        exact finSum_zero)]
      rw [finSum_single _ i (fun q hq => by
        by_cases hjq : j.val < q.val
        · simp only [hjq, ↓reduceIte, basisE]
          have h1 : ¬ (i = j ∧ j = q) := fun h => hij (congrArg Fin.val h.1)
          have h2 : i ≠ q := hq.symm
          simp [h1, h2]
        · simp [hjq])]
      simp only [hgt, ↓reduceIte, basisE]
      have hne : ¬ (i = j ∧ j = i) := fun h => hij (congrArg Fin.val h.1)
      have hsk := isSkew_entry hA j i
      simp only [hne, and_self, ↓reduceIte]
      omega

private theorem spinEmb_basisE (a b : Fin 7) (hab : a.val < b.val) :
    spinEmb (basisE a b) = matMul (cliffG b) (cliffG a) := by
  funext i j
  unfold spinEmb
  rw [finSum_single _ a (fun p hp => by
    rw [finSum_congr (g := fun _ => 0) (fun q => by
      by_cases hpq : p.val < q.val
      · simp only [hpq, ↓reduceIte, basisE]
        have h1 : ¬ (p = a ∧ q = b) := fun h => hp h.1
        have h2 : ¬ (p = b ∧ q = a) := fun h => by
          have := congrArg Fin.val h.1
          have := congrArg Fin.val h.2
          omega
        simp [h1, h2]
      · simp [hpq])]
    exact finSum_zero)]
  rw [finSum_single _ b (fun q hq => by
    by_cases haq : a.val < q.val
    · simp only [haq, ↓reduceIte, basisE]
      have h2 : ¬ (a = b ∧ q = a) := fun h => by
        have := congrArg Fin.val h.1; omega
      simp [hq, h2]
    · simp [haq])]
  simp only [hab, ↓reduceIte, basisE]
  have hne : ¬ (a = b ∧ b = a) := fun h => by
    have := congrArg Fin.val h.1; omega
  simp [hne]

/-! ### Section 4: Part 1 — Spinor Lie Homomorphism and Left Inverse -/

private theorem spinEmb_inSpin7 (X : Mat 7) : InSpin7 (spinEmb X) := by
  refine ⟨?_, ?_⟩
  · unfold IsSkew matTrans matNeg spinEmb
    funext i j
    rw [← finSum_neg]
    apply finSum_congr; intro a
    rw [← finSum_neg]
    apply finSum_congr; intro b
    by_cases hab : a.val < b.val
    · simp only [hab, ↓reduceIte]
      have hne : a ≠ b := fun h => by subst h; omega
      have hsk := isSkew_entry (cliffG_prod_skew a b hne) i j
      rw [hsk, Int.mul_neg]
    · simp [hab]
  · intro c
    unfold matTrace matMul spinEmb
    calc
      finSum (fun i => finSum (fun k => cliffG c i k *
          finSum (fun a => finSum (fun b => if a.val < b.val then X a b * matMul (cliffG b) (cliffG a) k i else 0))))
        = finSum (fun i => finSum (fun k => finSum (fun a => finSum (fun b =>
            cliffG c i k * (if a.val < b.val then X a b * matMul (cliffG b) (cliffG a) k i else 0))))) := by
            apply finSum_congr; intro i; apply finSum_congr; intro k
            rw [← finSum_mul_left]
            apply finSum_congr; intro a; rw [← finSum_mul_left]
      _ = finSum (fun a => finSum (fun b => finSum (fun i => finSum (fun k =>
            cliffG c i k * (if a.val < b.val then X a b * matMul (cliffG b) (cliffG a) k i else 0))))) := by
            rw [finSum_comm (fun i k => _)]
            have h1 : ∀ k, finSum (fun i => finSum (fun a => finSum (fun b =>
                cliffG c i k * (if a.val < b.val then X a b * matMul (cliffG b) (cliffG a) k i else 0)))) =
                finSum (fun a => finSum (fun b => finSum (fun i =>
                cliffG c i k * (if a.val < b.val then X a b * matMul (cliffG b) (cliffG a) k i else 0)))) := by
              intro k
              rw [finSum_comm]
              apply finSum_congr; intro a; rw [finSum_comm]
            rw [finSum_congr h1, finSum_comm]
            apply finSum_congr; intro a
            rw [finSum_comm]
            apply finSum_congr; intro b
            rw [finSum_comm]
      _ = finSum (fun a => finSum (fun b =>
            if a.val < b.val then X a b * matTrace (matMul (cliffG c) (matMul (cliffG b) (cliffG a))) else 0)) := by
            apply finSum_congr; intro a; apply finSum_congr; intro b
            by_cases hab : a.val < b.val
            · simp only [hab, ↓reduceIte, matTrace, matMul]
              rw [← finSum_mul_left]
              apply finSum_congr; intro i
              rw [← finSum_mul_left]
              apply finSum_congr; intro k
              rw [← Int.mul_assoc, Int.mul_comm (cliffG c i k) (X a b), Int.mul_assoc]
            · simp only [hab, ↓reduceIte, Int.mul_zero]
              rw [finSum_congr (fun _ => finSum_zero), finSum_zero]
      _ = 0 := by
            rw [finSum_congr (g := fun _ => 0) (fun a => by
              rw [finSum_congr (g := fun _ => 0) (fun b => by
                by_cases hab : a.val < b.val
                · have hne : b ≠ a := fun h => by subst h; omega
                  simp only [hab, ↓reduceIte, cliffG_trace_triple c b a hne, Int.mul_zero]
                · simp [hab])]
              exact finSum_zero)]
            exact finSum_zero

private theorem spinProj_spinEmb {X : Mat 7} (hX : InSO7 X) :
    spinProj (spinEmb X) = matScale 8 X := by
  funext a b
  unfold spinProj matScale
  by_cases hab : a = b
  · subst hab
    simp [isSkew_diag hX a]
  · simp only [hab, ↓reduceIte]
    unfold matTrace matMul spinEmb
    calc
      finSum (fun i => finSum (fun k => matMul (cliffG a) (cliffG b) i k *
          finSum (fun c => finSum (fun d => if c.val < d.val then X c d * matMul (cliffG d) (cliffG c) k i else 0))))
        = finSum (fun c => finSum (fun d =>
            if c.val < d.val then X c d * matTrace (matMul (matMul (cliffG a) (cliffG b)) (matMul (cliffG d) (cliffG c))) else 0)) := by
            have hstep : ∀ i k, matMul (cliffG a) (cliffG b) i k *
                finSum (fun c => finSum (fun d => if c.val < d.val then X c d * matMul (cliffG d) (cliffG c) k i else 0)) =
                finSum (fun c => finSum (fun d =>
                  matMul (cliffG a) (cliffG b) i k * (if c.val < d.val then X c d * matMul (cliffG d) (cliffG c) k i else 0))) := by
              intro i k
              rw [← finSum_mul_left]
              apply finSum_congr; intro c; rw [← finSum_mul_left]
            rw [finSum_congr (fun i => finSum_congr (fun k => hstep i k))]
            rw [finSum_comm (fun i k => _)]
            have h1 : ∀ k, finSum (fun i => finSum (fun c => finSum (fun d =>
                matMul (cliffG a) (cliffG b) i k * (if c.val < d.val then X c d * matMul (cliffG d) (cliffG c) k i else 0)))) =
                finSum (fun c => finSum (fun d => finSum (fun i =>
                matMul (cliffG a) (cliffG b) i k * (if c.val < d.val then X c d * matMul (cliffG d) (cliffG c) k i else 0)))) := by
              intro k; rw [finSum_comm]; apply finSum_congr; intro c; rw [finSum_comm]
            rw [finSum_congr h1, finSum_comm]
            apply finSum_congr; intro c; rw [finSum_comm]
            apply finSum_congr; intro d; rw [finSum_comm]
            by_cases hcd : c.val < d.val
            · simp only [hcd, ↓reduceIte, matTrace, matMul]
              rw [← finSum_mul_left]
              apply finSum_congr; intro i
              rw [← finSum_mul_left]
              apply finSum_congr; intro k
              rw [← Int.mul_assoc, Int.mul_comm _ (X c d), Int.mul_assoc]
            · simp only [hcd, ↓reduceIte, Int.mul_zero]
              rw [finSum_congr (g := fun _ => 0) (fun _ => finSum_zero), finSum_zero]
      _ = 8 * X a b := by
            by_cases hlt : a.val < b.val
            · rw [finSum_single _ a (fun c hc => by
                rw [finSum_congr (g := fun _ => 0) (fun d => by
                  by_cases hcd : c.val < d.val
                  · rw [if_pos hcd, cliffG_trace_quad a b c d hab hcd]
                    have h1 : ¬ (a = c ∧ b = d) := fun h => hc h.1.symm
                    have h2 : ¬ (a = d ∧ b = c) := fun h => by
                      have := congrArg Fin.val h.1
                      have := congrArg Fin.val h.2
                      omega
                    simp [h1, h2]
                  · simp [hcd])]
                exact finSum_zero)]
              rw [finSum_single _ b (fun d hd => by
                by_cases had : a.val < d.val
                · rw [if_pos had, cliffG_trace_quad a b a d hab had]
                  have h1 : b ≠ d := hd.symm
                  have h2 : b ≠ a := Ne.symm hab
                  simp [h1, h2]
                · simp [had])]
              rw [if_pos hlt, cliffG_trace_quad a b a b hab hlt]
              simp only [and_self, ↓reduceIte]
              exact Int.mul_comm _ _
            · have hgt : b.val < a.val := by
                have : a.val ≠ b.val := fun h => hab (Fin.ext h)
                omega
              rw [finSum_single _ b (fun c hc => by
                rw [finSum_congr (g := fun _ => 0) (fun d => by
                  by_cases hcd : c.val < d.val
                  · rw [if_pos hcd, cliffG_trace_quad a b c d hab hcd]
                    have h1 : ¬ (a = c ∧ b = d) := fun h => by
                      have := congrArg Fin.val h.1
                      have := congrArg Fin.val h.2
                      omega
                    have h2 : ¬ (a = d ∧ b = c) := fun h => hc h.2.symm
                    simp [h1, h2]
                  · simp [hcd])]
                exact finSum_zero)]
              rw [finSum_single _ a (fun d hd => by
                by_cases hbd : b.val < d.val
                · rw [if_pos hbd, cliffG_trace_quad a b b d hab hbd]
                  have h1 : a ≠ b := hab
                  have h2 : a ≠ d := hd.symm
                  simp [h1, h2]
                · simp [hbd])]
              rw [if_pos hgt, cliffG_trace_quad a b b a hab hgt]
              have hne : ¬ (a = b ∧ b = a) := fun h => hab h.1
              simp only [hne, and_self, ↓reduceIte]
              have hsk := isSkew_entry hX b a
              omega

private theorem cliffG_prod_bracket_basis (a b c d : Fin 7) (hab : a.val < b.val) (hcd : c.val < d.val) :
    matBracket (matMul (cliffG b) (cliffG a)) (matMul (cliffG d) (cliffG c)) =
    matScale 2 (spinEmb (matBracket (basisE a b) (basisE c d))) := by
  have hba : b ≠ a := fun h => by subst h; omega
  have hdc : d ≠ c := fun h => by subst h; omega
  have h1 : ∀ p q : Fin 7, p ≠ q →
      spinEmb (basisE p q) = if p.val < q.val then matMul (cliffG q) (cliffG p) else matNeg (matMul (cliffG p) (cliffG q)) := by
    intro p q hpq
    by_cases hlt : p.val < q.val
    · simp only [hlt, ↓reduceIte]; exact spinEmb_basisE p q hlt
    · have hgt : q.val < p.val := by have : p.val ≠ q.val := fun h => hpq (Fin.ext h); omega
      simp only [hlt, ↓reduceIte]
      have hneg : basisE p q = matNeg (basisE q p) := by
        funext i j; unfold basisE matNeg; dsimp only; omega
      rw [hneg]
      have hspin_neg : ∀ M : Mat 7, spinEmb (matNeg M) = matNeg (spinEmb M) := by
        intro M; funext i j; unfold spinEmb matNeg
        rw [← finSum_neg]; apply finSum_congr; intro u
        rw [← finSum_neg]; apply finSum_congr; intro v
        by_cases huv : u.val < v.val
        · simp only [huv, ↓reduceIte, Int.neg_mul]
        · simp [huv]
      rw [hspin_neg, spinEmb_basisE q p hgt]
  have h2 : ∀ p q : Fin 7, p ≠ q → spinEmb (basisE p q) = matMul (cliffG q) (cliffG p) := by
    intro p q hpq
    rw [h1 p q hpq]
    by_cases hlt : p.val < q.val
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      exact (cliffG_mul_swap q p hpq.symm).symm
  have h3 : ∀ p q r s : Fin 7, p ≠ q → r ≠ s →
      matBracket (basisE p q) (basisE r s) =
      if q = r then (if p = s then matZero else basisE p s)
      else if p = s then basisE q r
      else if p = r then (if q = s then matZero else basisE s q)
      else if q = s then basisE r p
      else matZero := by
    intro p q r s hpq hrs
    funext i j
    unfold matBracket matSub matMul basisE matZero
    have hE : ∀ u v : Fin 7, u ≠ v → finSum (fun k : Fin 7 =>
        ((if i = u ∧ k = v then (1 : Int) else 0) - (if i = v ∧ k = u then 1 else 0)) *
        ((if k = r ∧ j = s then 1 else 0) - (if k = s ∧ j = r then 1 else 0))) =
        (if i = u ∧ v = r ∧ j = s then 1 else 0) -
        (if i = u ∧ v = s ∧ j = r then 1 else 0) -
        (if i = v ∧ u = r ∧ j = s then 1 else 0) +
        (if i = v ∧ u = s ∧ j = r then 1 else 0) := by
      intro u v huv
      have hsub : ∀ k : Fin 7,
          ((if i = u ∧ k = v then (1 : Int) else 0) - (if i = v ∧ k = u then 1 else 0)) *
          ((if k = r ∧ j = s then 1 else 0) - (if k = s ∧ j = r then 1 else 0)) =
          (if k = v then (if i = u ∧ k = r ∧ j = s then 1 else 0) - (if i = u ∧ k = s ∧ j = r then 1 else 0) else 0) +
          (if k = u then (if i = v ∧ k = s ∧ j = r then 1 else 0) - (if i = v ∧ k = r ∧ j = s then 1 else 0) else 0) := by
        intro k
        by_cases hkv : k = v
        · rw [hkv]
          by_cases hiu : i = u <;> simp [huv.symm, hiu]
        · by_cases hku : k = u
          · rw [hku]
            by_cases hiv : i = v <;> simp [huv, hiv] <;> omega
          · simp [hkv, hku]
      rw [finSum_congr hsub, finSum_add,
          finSum_single _ v (fun k hk => by simp [hk]),
          finSum_single _ u (fun k hk => by simp [hk])]
      simp only [↓reduceIte]
      omega
    have hE2 : ∀ u v : Fin 7, finSum (fun k : Fin 7 =>
        ((if i = r ∧ k = s then (1 : Int) else 0) - (if i = s ∧ k = r then 1 else 0)) *
        ((if k = u ∧ j = v then 1 else 0) - (if k = v ∧ j = u then 1 else 0))) =
        (if i = r ∧ s = u ∧ j = v then 1 else 0) -
        (if i = r ∧ s = v ∧ j = u then 1 else 0) -
        (if i = s ∧ r = u ∧ j = v then 1 else 0) +
        (if i = s ∧ r = v ∧ j = u then 1 else 0) := by
      intro u v
      have hsub : ∀ k : Fin 7,
          ((if i = r ∧ k = s then (1 : Int) else 0) - (if i = s ∧ k = r then 1 else 0)) *
          ((if k = u ∧ j = v then 1 else 0) - (if k = v ∧ j = u then 1 else 0)) =
          (if k = s then (if i = r ∧ k = u ∧ j = v then 1 else 0) - (if i = r ∧ k = v ∧ j = u then 1 else 0) else 0) +
          (if k = r then (if i = s ∧ k = v ∧ j = u then 1 else 0) - (if i = s ∧ k = u ∧ j = v then 1 else 0) else 0) := by
        intro k
        by_cases hks : k = s
        · rw [hks]
          by_cases hir : i = r <;> simp [hrs.symm, hir]
        · by_cases hkr : k = r
          · rw [hkr]
            by_cases his : i = s <;> simp [hrs, his] <;> omega
          · simp [hks, hkr]
      rw [finSum_congr hsub, finSum_add,
          finSum_single _ s (fun k hk => by simp [hk]),
          finSum_single _ r (fun k hk => by simp [hk])]
      simp only [↓reduceIte]
      omega
    rw [hE p q hpq, hE2 p q]
    by_cases hqr : q = r
    · subst hqr
      by_cases hps : p = s
      · subst hps
        have hpq' : p ≠ q := hpq
        have hqp' : q ≠ p := hpq.symm
        simp [hpq', hqp']
        omega
      · simp only [hps, ↓reduceIte]
        by_cases hip : i = p <;> by_cases hiq : i = q <;> by_cases his : i = s <;>
        by_cases hjp : j = p <;> by_cases hjq : j = q <;> by_cases hjs : j = s <;>
        simp [hip, hiq, his, hjp, hjq, hjs, hpq, hpq.symm, hrs, hrs.symm, hps, Ne.symm hps]
    · simp only [hqr, ↓reduceIte]
      by_cases hps : p = s
      · subst hps
        have hqp : q ≠ p := hpq.symm
        have hrp : r ≠ p := hrs
        have hpr : p ≠ r := hrs.symm
        have hrq : r ≠ q := fun h => hqr h.symm
        simp only [↓reduceIte]
        by_cases hip : i = p <;> by_cases hiq : i = q <;> by_cases hir : i = r <;>
        by_cases hjp : j = p <;> by_cases hjq : j = q <;> by_cases hjr : j = r <;>
        simp [hip, hiq, hir, hjp, hjq, hjr, hpq, hqp, hrp, hpr, hrq, hqr]
      · simp only [hps, ↓reduceIte]
        by_cases hpr : p = r
        · subst hpr
          by_cases hqs : q = s
          · subst hqs
            simp [hpq, hpq.symm]
          · simp only [hqs, ↓reduceIte]
            by_cases hip : i = p <;> by_cases hiq : i = q <;> by_cases his : i = s <;>
            by_cases hjp : j = p <;> by_cases hjq : j = q <;> by_cases hjs : j = s <;>
            simp [hip, hiq, his, hjp, hjq, hjs, hpq, hpq.symm, hrs, hrs.symm, hqs, Ne.symm hqs]
        · simp only [hpr, ↓reduceIte]
          by_cases hqs : q = s
          · subst hqs
            have hqp : q ≠ p := hpq.symm
            have hqr' : q ≠ r := hqr
            have hrq : r ≠ q := fun h => hqr h.symm
            have hrp : r ≠ p := fun h => hpr h.symm
            simp only [↓reduceIte]
            by_cases hip : i = p <;> by_cases hiq : i = q <;> by_cases hir : i = r <;>
            by_cases hjp : j = p <;> by_cases hjq : j = q <;> by_cases hjr : j = r <;>
            simp [hip, hiq, hir, hjp, hjq, hjr, hpq, hqp, hqr', hrq, hpr, hrp]
          · simp only [hqs, ↓reduceIte]
            have hsq : s ≠ q := fun h => hqs h.symm
            have hrp : r ≠ p := fun h => hpr h.symm
            have hsp : s ≠ p := fun h => hps h.symm
            have hrq : r ≠ q := fun h => hqr h.symm
            simp [hsq, hrp, hsp, hrq]
  have hspin_zero : spinEmb matZero = matZero := by
    funext i j; unfold spinEmb matZero
    rw [finSum_congr (g := fun _ => 0) (fun _ => by
      rw [finSum_congr (g := fun _ => 0) (fun _ => by split_ifs <;> simp)]
      exact finSum_zero)]
    exact finSum_zero
  have hbr_helper : ∀ u v w : Fin 7, u ≠ v → v ≠ w → u ≠ w →
      matBracket (matMul (cliffG v) (cliffG u)) (matMul (cliffG w) (cliffG v)) =
      matScale 2 (matMul (cliffG w) (cliffG u)) := by
    intro u v w huv hvw huw
    have hmul1 : matMul (matMul (cliffG v) (cliffG u)) (matMul (cliffG w) (cliffG v)) =
        matMul (cliffG w) (cliffG u) := by
      calc
        matMul (matMul (cliffG v) (cliffG u)) (matMul (cliffG w) (cliffG v))
          = matMul (cliffG v) (matMul (cliffG u) (matMul (cliffG w) (cliffG v))) := by
              rw [matMul_assoc]
        _ = matMul (cliffG v) (matMul (cliffG u) (matNeg (matMul (cliffG v) (cliffG w)))) := by
              rw [cliffG_mul_swap w v hvw.symm]
        _ = matNeg (matMul (cliffG v) (matMul (matMul (cliffG u) (cliffG v)) (cliffG w))) := by
              rw [matMul_neg_right, matMul_neg_right, ← matMul_assoc (cliffG u)]
        _ = matNeg (matMul (cliffG v) (matMul (matNeg (matMul (cliffG v) (cliffG u))) (cliffG w))) := by
              rw [cliffG_mul_swap u v huv]
        _ = matMul (matMul (cliffG v) (cliffG v)) (matMul (cliffG u) (cliffG w)) := by
              rw [matMul_neg_left, matMul_neg_right, matNeg_neg,
                  matMul_assoc (cliffG v) (cliffG u) (cliffG w),
                  ← matMul_assoc (cliffG v) (cliffG v)]
        _ = matNeg (matMul (cliffG u) (cliffG w)) := by
              rw [cliffG_sq v, matMul_neg_left, matMul_id_left]
        _ = matMul (cliffG w) (cliffG u) := by
              rw [cliffG_mul_swap u w huw, matNeg_neg]
    have hmul2 : matMul (matMul (cliffG w) (cliffG v)) (matMul (cliffG v) (cliffG u)) =
        matNeg (matMul (cliffG w) (cliffG u)) := by
      calc
        matMul (matMul (cliffG w) (cliffG v)) (matMul (cliffG v) (cliffG u))
          = matMul (cliffG w) (matMul (matMul (cliffG v) (cliffG v)) (cliffG u)) := by
              rw [matMul_assoc, ← matMul_assoc (cliffG v)]
        _ = matNeg (matMul (cliffG w) (cliffG u)) := by
              rw [cliffG_sq v, matMul_neg_left, matMul_id_left, matMul_neg_right]
    unfold matBracket
    rw [hmul1, hmul2]
    funext i j; unfold matSub matNeg matScale; omega
  have hbr_comm : ∀ u v w z : Fin 7, u ≠ w → u ≠ z → v ≠ w → v ≠ z →
      matBracket (matMul (cliffG v) (cliffG u)) (matMul (cliffG z) (cliffG w)) = matZero := by
    intro u v w z huw huz hvw hvz
    have hcomm : matMul (matMul (cliffG v) (cliffG u)) (matMul (cliffG z) (cliffG w)) =
        matMul (matMul (cliffG z) (cliffG w)) (matMul (cliffG v) (cliffG u)) := by
      calc
        matMul (matMul (cliffG v) (cliffG u)) (matMul (cliffG z) (cliffG w))
          = matMul (cliffG v) (matMul (matMul (cliffG u) (cliffG z)) (cliffG w)) := by
              rw [matMul_assoc, ← matMul_assoc (cliffG u)]
        _ = matNeg (matMul (cliffG v) (matMul (matMul (cliffG z) (cliffG u)) (cliffG w))) := by
              rw [cliffG_mul_swap u z huz, matMul_neg_left, matMul_neg_right]
        _ = matNeg (matMul (matMul (cliffG v) (cliffG z)) (matMul (cliffG u) (cliffG w))) := by
              rw [matMul_assoc (cliffG z), ← matMul_assoc (cliffG v)]
        _ = matMul (matMul (cliffG z) (cliffG v)) (matMul (cliffG u) (cliffG w)) := by
              rw [cliffG_mul_swap v z hvz, matMul_neg_left, matNeg_neg]
        _ = matNeg (matMul (matMul (cliffG z) (cliffG v)) (matMul (cliffG w) (cliffG u))) := by
              rw [cliffG_mul_swap u w huw, matMul_neg_right]
        _ = matNeg (matMul (cliffG z) (matMul (matMul (cliffG v) (cliffG w)) (cliffG u))) := by
              rw [matMul_assoc, ← matMul_assoc (cliffG v)]
        _ = matMul (cliffG z) (matMul (matMul (cliffG w) (cliffG v)) (cliffG u)) := by
              rw [cliffG_mul_swap v w hvw, matMul_neg_left, matMul_neg_right, matNeg_neg]
        _ = matMul (matMul (cliffG z) (cliffG w)) (matMul (cliffG v) (cliffG u)) := by
              rw [matMul_assoc (cliffG w), ← matMul_assoc (cliffG z)]
    unfold matBracket
    rw [hcomm]
    funext i j; unfold matSub matZero; omega
  rw [h3 a b c d hba.symm hdc.symm]
  by_cases hbc : b = c
  · subst hbc
    have had : a ≠ d := fun h => by subst h; omega
    simp only [had, ↓reduceIte]
    rw [h2 a d had]
    exact hbr_helper a b d hba.symm hdc.symm had
  · simp only [hbc, ↓reduceIte]
    by_cases had : a = d
    · subst had
      have hcb : c ≠ b := fun h => hbc h.symm
      simp only [↓reduceIte]
      rw [h2 b c hcb.symm]
      have hsym : matBracket (matMul (cliffG b) (cliffG a)) (matMul (cliffG a) (cliffG c)) =
          matNeg (matBracket (matMul (cliffG a) (cliffG c)) (matMul (cliffG b) (cliffG a))) := by
        funext i j; unfold matBracket matSub matNeg; dsimp only; omega
      rw [hsym, hbr_helper c a b hdc.symm hba.symm hcb, cliffG_mul_swap b c hcb.symm]
      funext i j; unfold matScale matNeg; dsimp only; omega
    · simp only [had, ↓reduceIte]
      by_cases hac : a = c
      · subst hac
        by_cases hbd : b = d
        · subst hbd
          simp only [↓reduceIte, hspin_zero]
          funext i j; unfold matBracket matSub matScale matZero; omega
        · simp only [hbd, ↓reduceIte]
          rw [h2 d b (Ne.symm hbd)]
          rw [cliffG_mul_swap b a hba]
          have h1' : matBracket (matNeg (matMul (cliffG a) (cliffG b))) (matMul (cliffG d) (cliffG a)) =
              matNeg (matBracket (matMul (cliffG a) (cliffG b)) (matMul (cliffG d) (cliffG a))) := by
            unfold matBracket; rw [matMul_neg_left, matMul_neg_right]
            funext i j; unfold matSub matNeg; dsimp only; omega
          rw [h1', hbr_helper b a d hba hdc.symm hbd, cliffG_mul_swap d b (Ne.symm hbd)]
          funext i j; unfold matScale matNeg; dsimp only; omega
      · simp only [hac, ↓reduceIte]
        by_cases hbd : b = d
        · subst hbd
          simp only [↓reduceIte]
          rw [h2 c a (Ne.symm hac)]
          rw [cliffG_mul_swap b c hdc]
          have h1' : matBracket (matMul (cliffG b) (cliffG a)) (matNeg (matMul (cliffG c) (cliffG b))) =
              matNeg (matBracket (matMul (cliffG b) (cliffG a)) (matMul (cliffG c) (cliffG b))) := by
            unfold matBracket; rw [matMul_neg_left, matMul_neg_right]
            funext i j; unfold matSub matNeg; dsimp only; omega
          rw [h1', hbr_helper a b c hba.symm hdc hac, cliffG_mul_swap c a (Ne.symm hac)]
          funext i j; unfold matScale matNeg; dsimp only; omega
        · simp only [hbd, ↓reduceIte, hspin_zero]
          rw [hbr_comm a b c d hac had hbc hbd]
          funext i j; unfold matScale matZero; omega

private theorem spinEmb_bracket {X Y : Mat 7} (hX : InSO7 X) (hY : InSO7 Y) :
    matBracket (spinEmb X) (spinEmb Y) = matScale 2 (spinEmb (matBracket X Y)) := by
  have hlin_br : ∀ (f g : Fin 7 → Fin 7 → Mat 8) (c d : Fin 7 → Fin 7 → Int),
      matBracket
        (fun i j => finSum (fun a => finSum (fun b => c a b * f a b i j)))
        (fun i j => finSum (fun p => finSum (fun q => d p q * g p q i j))) =
      fun i j => finSum (fun a => finSum (fun b => finSum (fun p => finSum (fun q =>
        c a b * d p q * matBracket (f a b) (g p q) i j)))) := by
    intro f g c d
    funext i j
    have hmul : ∀ (U V : Fin 7 → Fin 7 → Mat 8) (cu cv : Fin 7 → Fin 7 → Int),
        matMul (fun i j => finSum (fun a => finSum (fun b => cu a b * U a b i j)))
               (fun i j => finSum (fun p => finSum (fun q => cv p q * V p q i j))) i j =
        finSum (fun a => finSum (fun b => finSum (fun p => finSum (fun q =>
          cu a b * cv p q * matMul (U a b) (V p q) i j)))) := by
      intro U V cu cv
      unfold matMul
      calc
        finSum (fun k => finSum (fun a => finSum (fun b => cu a b * U a b i k)) *
                         finSum (fun p => finSum (fun q => cv p q * V p q k j)))
          = finSum (fun k => finSum (fun a => finSum (fun b => finSum (fun p => finSum (fun q =>
              cu a b * cv p q * (U a b i k * V p q k j)))))) := by
              apply finSum_congr; intro k
              rw [← finSum_mul_right]
              apply finSum_congr; intro a
              rw [← finSum_mul_right]
              apply finSum_congr; intro b
              rw [← finSum_mul_left]
              apply finSum_congr; intro p
              rw [← finSum_mul_left]
              apply finSum_congr; intro q
              have : (cu a b * U a b i k) * (cv p q * V p q k j) =
                  cu a b * cv p q * (U a b i k * V p q k j) := by
                rw [Int.mul_assoc, ← Int.mul_assoc (U a b i k), Int.mul_comm (U a b i k) (cv p q),
                    Int.mul_assoc (cv p q), ← Int.mul_assoc]
              exact this
        _ = finSum (fun a => finSum (fun b => finSum (fun p => finSum (fun q =>
              finSum (fun k => cu a b * cv p q * (U a b i k * V p q k j)))))) := by
              rw [finSum_comm]; apply finSum_congr; intro a
              rw [finSum_comm]; apply finSum_congr; intro b
              rw [finSum_comm]; apply finSum_congr; intro p
              rw [finSum_comm]
        _ = finSum (fun a => finSum (fun b => finSum (fun p => finSum (fun q =>
              cu a b * cv p q * finSum (fun k => U a b i k * V p q k j))))) := by
              apply finSum_congr; intro a; apply finSum_congr; intro b
              apply finSum_congr; intro p; apply finSum_congr; intro q
              exact finSum_mul_left _ _
    unfold matBracket matSub
    rw [hmul f g c d, hmul g f d c]
    have hswap : finSum (fun p => finSum (fun q => finSum (fun a => finSum (fun b =>
        d p q * c a b * matMul (g p q) (f a b) i j)))) =
        finSum (fun a => finSum (fun b => finSum (fun p => finSum (fun q =>
        c a b * d p q * matMul (g p q) (f a b) i j)))) := by
      rw [finSum_comm (fun p q => _)]
      have h1 : ∀ q, finSum (fun p => finSum (fun a => finSum (fun b =>
          d p q * c a b * matMul (g p q) (f a b) i j))) =
          finSum (fun a => finSum (fun b => finSum (fun p =>
          d p q * c a b * matMul (g p q) (f a b) i j))) := by
        intro q; rw [finSum_comm]; apply finSum_congr; intro a; rw [finSum_comm]
      rw [finSum_congr h1, finSum_comm]
      apply finSum_congr; intro a; rw [finSum_comm]
      apply finSum_congr; intro b; rw [finSum_comm]
      apply finSum_congr; intro p; apply finSum_congr; intro q
      rw [Int.mul_comm (d p q) (c a b)]
    rw [hswap, ← finSum_sub]
    apply finSum_congr; intro a; rw [← finSum_sub]
    apply finSum_congr; intro b; rw [← finSum_sub]
    apply finSum_congr; intro p; rw [← finSum_sub]
    apply finSum_congr; intro q
    rw [← Int.mul_sub]
  have hspin_lin : ∀ (F : Fin 7 → Fin 7 → Fin 7 → Fin 7 → Mat 7) (w : Fin 7 → Fin 7 → Fin 7 → Fin 7 → Int),
      spinEmb (fun u v => finSum (fun a => finSum (fun b => finSum (fun p => finSum (fun q =>
        w a b p q * F a b p q u v))))) =
      fun i j => finSum (fun a => finSum (fun b => finSum (fun p => finSum (fun q =>
        w a b p q * spinEmb (F a b p q) i j)))) := by
    intro F w
    funext i j
    unfold spinEmb
    calc
      finSum (fun u => finSum (fun v =>
          if u.val < v.val then
            finSum (fun a => finSum (fun b => finSum (fun p => finSum (fun q =>
              w a b p q * F a b p q u v)))) * matMul (cliffG v) (cliffG u) i j
          else 0))
        = finSum (fun u => finSum (fun v =>
            finSum (fun a => finSum (fun b => finSum (fun p => finSum (fun q =>
              w a b p q * (if u.val < v.val then F a b p q u v * matMul (cliffG v) (cliffG u) i j else 0))))))) := by
            apply finSum_congr; intro u; apply finSum_congr; intro v
            by_cases huv : u.val < v.val
            · simp only [huv, ↓reduceIte]
              rw [← finSum_mul_right]; apply finSum_congr; intro a
              rw [← finSum_mul_right]; apply finSum_congr; intro b
              rw [← finSum_mul_right]; apply finSum_congr; intro p
              rw [← finSum_mul_right]; apply finSum_congr; intro q
              exact Int.mul_assoc _ _ _
            · simp only [huv, ↓reduceIte, Int.mul_zero]
              rw [finSum_congr (fun _ => by
                rw [finSum_congr (fun _ => by
                  rw [finSum_congr (fun _ => finSum_zero), finSum_zero]), finSum_zero]), finSum_zero]
      _ = finSum (fun a => finSum (fun b => finSum (fun p => finSum (fun q =>
            w a b p q * finSum (fun u => finSum (fun v =>
              if u.val < v.val then F a b p q u v * matMul (cliffG v) (cliffG u) i j else 0)))))) := by
            have hswap2 : ∀ (G : Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → Int),
                finSum (fun u => finSum (fun v => finSum (fun a => finSum (fun b => finSum (fun p => finSum (fun q => G u v a b p q)))))) =
                finSum (fun a => finSum (fun b => finSum (fun p => finSum (fun q => finSum (fun u => finSum (fun v => G u v a b p q)))))) := by
              intro G
              have hv : ∀ u, finSum (fun v => finSum (fun a => finSum (fun b => finSum (fun p => finSum (fun q => G u v a b p q))))) =
                  finSum (fun a => finSum (fun b => finSum (fun p => finSum (fun q => finSum (fun v => G u v a b p q))))) := by
                intro u
                rw [finSum_comm]; apply finSum_congr; intro a
                rw [finSum_comm]; apply finSum_congr; intro b
                rw [finSum_comm]; apply finSum_congr; intro p
                rw [finSum_comm]
              rw [finSum_congr hv]
              rw [finSum_comm]; apply finSum_congr; intro a
              rw [finSum_comm]; apply finSum_congr; intro b
              rw [finSum_comm]; apply finSum_congr; intro p
              rw [finSum_comm]
            rw [hswap2]
            apply finSum_congr; intro a; apply finSum_congr; intro b
            apply finSum_congr; intro p; apply finSum_congr; intro q
            rw [← finSum_mul_left]; apply finSum_congr; intro u
            rw [← finSum_mul_left]
  have hbr7 : matBracket X Y =
      fun u v => finSum (fun a => finSum (fun b => finSum (fun p => finSum (fun q =>
        (if a.val < b.val then X a b else 0) * (if p.val < q.val then Y p q else 0) *
        matBracket (basisE a b) (basisE p q) u v)))) := by
    have hX' : X = fun u v => finSum (fun a => finSum (fun b =>
        (if a.val < b.val then X a b else 0) * basisE a b u v)) := by
      funext u v
      rw [skew_basis_decomp hX u v]
      apply finSum_congr; intro a; apply finSum_congr; intro b
      by_cases hab : a.val < b.val <;> simp [hab]
    have hY' : Y = fun u v => finSum (fun p => finSum (fun q =>
        (if p.val < q.val then Y p q else 0) * basisE p q u v)) := by
      funext u v
      rw [skew_basis_decomp hY u v]
      apply finSum_congr; intro p; apply finSum_congr; intro q
      by_cases hpq : p.val < q.val <;> simp [hpq]
    have hlin7 : ∀ (f g : Fin 7 → Fin 7 → Mat 7) (c d : Fin 7 → Fin 7 → Int),
        matBracket
          (fun i j => finSum (fun a => finSum (fun b => c a b * f a b i j)))
          (fun i j => finSum (fun p => finSum (fun q => d p q * g p q i j))) =
        fun i j => finSum (fun a => finSum (fun b => finSum (fun p => finSum (fun q =>
          c a b * d p q * matBracket (f a b) (g p q) i j)))) := by
      intro f g c d
      funext i j
      have hmul : ∀ (U V : Fin 7 → Fin 7 → Mat 7) (cu cv : Fin 7 → Fin 7 → Int),
          matMul (fun i j => finSum (fun a => finSum (fun b => cu a b * U a b i j)))
                 (fun i j => finSum (fun p => finSum (fun q => cv p q * V p q i j))) i j =
          finSum (fun a => finSum (fun b => finSum (fun p => finSum (fun q =>
            cu a b * cv p q * matMul (U a b) (V p q) i j)))) := by
        intro U V cu cv
        unfold matMul
        calc
          finSum (fun k => finSum (fun a => finSum (fun b => cu a b * U a b i k)) *
                           finSum (fun p => finSum (fun q => cv p q * V p q k j)))
            = finSum (fun k => finSum (fun a => finSum (fun b => finSum (fun p => finSum (fun q =>
                cu a b * cv p q * (U a b i k * V p q k j)))))) := by
                apply finSum_congr; intro k
                rw [← finSum_mul_right]; apply finSum_congr; intro a
                rw [← finSum_mul_right]; apply finSum_congr; intro b
                rw [← finSum_mul_left]; apply finSum_congr; intro p
                rw [← finSum_mul_left]; apply finSum_congr; intro q
                rw [Int.mul_assoc, ← Int.mul_assoc (U a b i k), Int.mul_comm (U a b i k) (cv p q),
                    Int.mul_assoc (cv p q), ← Int.mul_assoc]
          _ = finSum (fun a => finSum (fun b => finSum (fun p => finSum (fun q =>
                cu a b * cv p q * finSum (fun k => U a b i k * V p q k j))))) := by
                rw [finSum_comm]; apply finSum_congr; intro a
                rw [finSum_comm]; apply finSum_congr; intro b
                rw [finSum_comm]; apply finSum_congr; intro p
                rw [finSum_comm]; apply finSum_congr; intro q
                exact finSum_mul_left _ _
      unfold matBracket matSub
      rw [hmul f g c d, hmul g f d c]
      have hswap : finSum (fun p => finSum (fun q => finSum (fun a => finSum (fun b =>
          d p q * c a b * matMul (g p q) (f a b) i j)))) =
          finSum (fun a => finSum (fun b => finSum (fun p => finSum (fun q =>
          c a b * d p q * matMul (g p q) (f a b) i j)))) := by
        rw [finSum_comm (fun p q => _)]
        have h1 : ∀ q, finSum (fun p => finSum (fun a => finSum (fun b =>
            d p q * c a b * matMul (g p q) (f a b) i j))) =
            finSum (fun a => finSum (fun b => finSum (fun p =>
            d p q * c a b * matMul (g p q) (f a b) i j))) := by
          intro q; rw [finSum_comm]; apply finSum_congr; intro a; rw [finSum_comm]
        rw [finSum_congr h1, finSum_comm]
        apply finSum_congr; intro a; rw [finSum_comm]
        apply finSum_congr; intro b; rw [finSum_comm]
        apply finSum_congr; intro p; apply finSum_congr; intro q
        rw [Int.mul_comm (d p q) (c a b)]
      rw [hswap, ← finSum_sub]
      apply finSum_congr; intro a; rw [← finSum_sub]
      apply finSum_congr; intro b; rw [← finSum_sub]
      apply finSum_congr; intro p; rw [← finSum_sub]
      apply finSum_congr; intro q
      rw [← Int.mul_sub]
    have h := hlin7 basisE basisE
      (fun a b => if a.val < b.val then X a b else 0)
      (fun p q => if p.val < q.val then Y p q else 0)
    rw [← hX', ← hY'] at h
    exact h
  have hEmbX : spinEmb X = fun i j => finSum (fun a => finSum (fun b =>
      (if a.val < b.val then X a b else 0) * matMul (cliffG b) (cliffG a) i j)) := by
    funext i j; unfold spinEmb
    apply finSum_congr; intro a; apply finSum_congr; intro b
    by_cases hab : a.val < b.val <;> simp [hab]
  have hEmbY : spinEmb Y = fun i j => finSum (fun p => finSum (fun q =>
      (if p.val < q.val then Y p q else 0) * matMul (cliffG q) (cliffG p) i j)) := by
    funext i j; unfold spinEmb
    apply finSum_congr; intro p; apply finSum_congr; intro q
    by_cases hpq : p.val < q.val <;> simp [hpq]
  rw [hEmbX, hEmbY, hlin_br, hbr7, hspin_lin]
  funext i j
  unfold matScale
  rw [← finSum_mul_left]; apply finSum_congr; intro a
  rw [← finSum_mul_left]; apply finSum_congr; intro b
  rw [← finSum_mul_left]; apply finSum_congr; intro p
  rw [← finSum_mul_left]; apply finSum_congr; intro q
  by_cases hab : a.val < b.val
  · by_cases hpq : p.val < q.val
    · simp only [hab, hpq, ↓reduceIte]
      have h := congrFun (congrFun (cliffG_prod_bracket_basis a b p q hab hpq) i) j
      unfold matScale at h
      rw [h]
      rw [← Int.mul_assoc, Int.mul_comm (X a b * Y p q) 2, Int.mul_assoc]
    · simp [hpq]
  · simp [hab]

/-! ### Section 5: Part 2 — Orthogonal Decomposition `so(8) = spin(7) ⊕ spin(7)^⊥` and Subalgebras -/

private theorem spinProj_isSkew (A : Mat 8) : InSO7 (spinProj A) := by
  unfold InSO7 IsSkew matTrans matNeg spinProj
  funext a b
  by_cases hab : a = b
  · subst hab; simp
  · have hba : b ≠ a := fun h => hab h.symm
    simp only [hab, hba, ↓reduceIte]
    rw [cliffG_mul_swap b a hba, matMul_neg_left, matTrace_neg]

private def basisQuad (i j : Fin 8) :
    (Fin 7 × Int) × (Fin 7 × Fin 7 × Int) × (Fin 7 × Fin 7 × Int) × (Fin 7 × Fin 7 × Int) :=
  match i.val, j.val with
  | 0, 1 => ((⟨6, by omega⟩, -1), (⟨0, by omega⟩, ⟨5, by omega⟩, 1), (⟨1, by omega⟩, ⟨4, by omega⟩, 1), (⟨2, by omega⟩, ⟨3, by omega⟩, 1))
  | 0, 2 => ((⟨3, by omega⟩, -1), (⟨0, by omega⟩, ⟨1, by omega⟩, 1), (⟨2, by omega⟩, ⟨6, by omega⟩, -1), (⟨4, by omega⟩, ⟨5, by omega⟩, 1))
  | 0, 3 => ((⟨2, by omega⟩, -1), (⟨0, by omega⟩, ⟨4, by omega⟩, 1), (⟨1, by omega⟩, ⟨5, by omega⟩, -1), (⟨3, by omega⟩, ⟨6, by omega⟩, 1))
  | 0, 4 => ((⟨5, by omega⟩, -1), (⟨0, by omega⟩, ⟨6, by omega⟩, -1), (⟨1, by omega⟩, ⟨2, by omega⟩, 1), (⟨3, by omega⟩, ⟨4, by omega⟩, 1))
  | 0, 5 => ((⟨0, by omega⟩, -1), (⟨1, by omega⟩, ⟨3, by omega⟩, 1), (⟨2, by omega⟩, ⟨4, by omega⟩, -1), (⟨5, by omega⟩, ⟨6, by omega⟩, 1))
  | 0, 6 => ((⟨4, by omega⟩, -1), (⟨0, by omega⟩, ⟨2, by omega⟩, -1), (⟨1, by omega⟩, ⟨6, by omega⟩, -1), (⟨3, by omega⟩, ⟨5, by omega⟩, -1))
  | 0, 7 => ((⟨1, by omega⟩, -1), (⟨0, by omega⟩, ⟨3, by omega⟩, -1), (⟨2, by omega⟩, ⟨5, by omega⟩, 1), (⟨4, by omega⟩, ⟨6, by omega⟩, 1))
  | 1, 2 => ((⟨2, by omega⟩, -1), (⟨0, by omega⟩, ⟨4, by omega⟩, -1), (⟨1, by omega⟩, ⟨5, by omega⟩, 1), (⟨3, by omega⟩, ⟨6, by omega⟩, 1))
  | 1, 3 => ((⟨3, by omega⟩, 1), (⟨0, by omega⟩, ⟨1, by omega⟩, 1), (⟨2, by omega⟩, ⟨6, by omega⟩, 1), (⟨4, by omega⟩, ⟨5, by omega⟩, 1))
  | 1, 4 => ((⟨0, by omega⟩, -1), (⟨1, by omega⟩, ⟨3, by omega⟩, -1), (⟨2, by omega⟩, ⟨4, by omega⟩, 1), (⟨5, by omega⟩, ⟨6, by omega⟩, 1))
  | 1, 5 => ((⟨5, by omega⟩, 1), (⟨0, by omega⟩, ⟨6, by omega⟩, 1), (⟨1, by omega⟩, ⟨2, by omega⟩, 1), (⟨3, by omega⟩, ⟨4, by omega⟩, 1))
  | 1, 6 => ((⟨1, by omega⟩, -1), (⟨0, by omega⟩, ⟨3, by omega⟩, 1), (⟨2, by omega⟩, ⟨5, by omega⟩, -1), (⟨4, by omega⟩, ⟨6, by omega⟩, 1))
  | 1, 7 => ((⟨4, by omega⟩, 1), (⟨0, by omega⟩, ⟨2, by omega⟩, -1), (⟨1, by omega⟩, ⟨6, by omega⟩, 1), (⟨3, by omega⟩, ⟨5, by omega⟩, -1))
  | 2, 3 => ((⟨6, by omega⟩, -1), (⟨0, by omega⟩, ⟨5, by omega⟩, -1), (⟨1, by omega⟩, ⟨4, by omega⟩, -1), (⟨2, by omega⟩, ⟨3, by omega⟩, 1))
  | 2, 4 => ((⟨4, by omega⟩, -1), (⟨0, by omega⟩, ⟨2, by omega⟩, 1), (⟨1, by omega⟩, ⟨6, by omega⟩, 1), (⟨3, by omega⟩, ⟨5, by omega⟩, -1))
  | 2, 5 => ((⟨1, by omega⟩, 1), (⟨0, by omega⟩, ⟨3, by omega⟩, 1), (⟨2, by omega⟩, ⟨5, by omega⟩, 1), (⟨4, by omega⟩, ⟨6, by omega⟩, 1))
  | 2, 6 => ((⟨5, by omega⟩, 1), (⟨0, by omega⟩, ⟨6, by omega⟩, -1), (⟨1, by omega⟩, ⟨2, by omega⟩, 1), (⟨3, by omega⟩, ⟨4, by omega⟩, -1))
  | 2, 7 => ((⟨0, by omega⟩, -1), (⟨1, by omega⟩, ⟨3, by omega⟩, 1), (⟨2, by omega⟩, ⟨4, by omega⟩, 1), (⟨5, by omega⟩, ⟨6, by omega⟩, -1))
  | 3, 4 => ((⟨1, by omega⟩, 1), (⟨0, by omega⟩, ⟨3, by omega⟩, -1), (⟨2, by omega⟩, ⟨5, by omega⟩, -1), (⟨4, by omega⟩, ⟨6, by omega⟩, 1))
  | 3, 5 => ((⟨4, by omega⟩, 1), (⟨0, by omega⟩, ⟨2, by omega⟩, 1), (⟨1, by omega⟩, ⟨6, by omega⟩, -1), (⟨3, by omega⟩, ⟨5, by omega⟩, -1))
  | 3, 6 => ((⟨0, by omega⟩, -1), (⟨1, by omega⟩, ⟨3, by omega⟩, -1), (⟨2, by omega⟩, ⟨4, by omega⟩, -1), (⟨5, by omega⟩, ⟨6, by omega⟩, -1))
  | 3, 7 => ((⟨5, by omega⟩, -1), (⟨0, by omega⟩, ⟨6, by omega⟩, 1), (⟨1, by omega⟩, ⟨2, by omega⟩, 1), (⟨3, by omega⟩, ⟨4, by omega⟩, -1))
  | 4, 5 => ((⟨6, by omega⟩, -1), (⟨0, by omega⟩, ⟨5, by omega⟩, 1), (⟨1, by omega⟩, ⟨4, by omega⟩, -1), (⟨2, by omega⟩, ⟨3, by omega⟩, -1))
  | 4, 6 => ((⟨3, by omega⟩, -1), (⟨0, by omega⟩, ⟨1, by omega⟩, -1), (⟨2, by omega⟩, ⟨6, by omega⟩, 1), (⟨4, by omega⟩, ⟨5, by omega⟩, 1))
  | 4, 7 => ((⟨2, by omega⟩, 1), (⟨0, by omega⟩, ⟨4, by omega⟩, 1), (⟨1, by omega⟩, ⟨5, by omega⟩, 1), (⟨3, by omega⟩, ⟨6, by omega⟩, 1))
  | 5, 6 => ((⟨2, by omega⟩, 1), (⟨0, by omega⟩, ⟨4, by omega⟩, -1), (⟨1, by omega⟩, ⟨5, by omega⟩, -1), (⟨3, by omega⟩, ⟨6, by omega⟩, 1))
  | 5, 7 => ((⟨3, by omega⟩, 1), (⟨0, by omega⟩, ⟨1, by omega⟩, -1), (⟨2, by omega⟩, ⟨6, by omega⟩, -1), (⟨4, by omega⟩, ⟨5, by omega⟩, 1))
  | 6, 7 => ((⟨6, by omega⟩, -1), (⟨0, by omega⟩, ⟨5, by omega⟩, -1), (⟨1, by omega⟩, ⟨4, by omega⟩, 1), (⟨2, by omega⟩, ⟨3, by omega⟩, -1))
  | _, _ => ((⟨0, by omega⟩, 0), (⟨0, by omega⟩, ⟨1, by omega⟩, 0), (⟨0, by omega⟩, ⟨1, by omega⟩, 0), (⟨0, by omega⟩, ⟨1, by omega⟩, 0))

private theorem basisQuad_lt : ∀ (i j : Fin 8), i.val < j.val →
    let q := basisQuad i j
    q.2.1.1 ≠ q.2.1.2.1 ∧ q.2.2.1.1 ≠ q.2.2.1.2.1 ∧ q.2.2.2.1 ≠ q.2.2.2.2.1 := by
  decide

private theorem basisQuad_eq : ∀ (i j r c : Fin 8), i.val < j.val →
    let q := basisQuad i j
    q.1.2 * cliffG q.1.1 r c +
    q.2.1.2.2 * matMul (cliffG q.2.1.1) (cliffG q.2.1.2.1) r c +
    q.2.2.1.2.2 * matMul (cliffG q.2.2.1.1) (cliffG q.2.2.1.2.1) r c +
    q.2.2.2.2.2 * matMul (cliffG q.2.2.2.1) (cliffG q.2.2.2.2.1) r c =
    4 * basisE i j r c := by
  decide

private theorem matTrace_basisE_skew {D : Mat 8} (hD : IsSkew D) (i j : Fin 8) (hij : i.val < j.val) :
    matTrace (matMul (basisE i j) D) = -2 * D i j := by
  have hne : i ≠ j := fun h => by subst h; omega
  unfold matTrace matMul basisE
  have hrow : ∀ r : Fin 8,
      finSum (fun k : Fin 8 =>
        ((if r = i ∧ k = j then (1 : Int) else 0) - (if r = j ∧ k = i then 1 else 0)) * D k r) =
      if r = i then D j i else if r = j then -(D i j) else 0 := by
    intro r
    by_cases hri : r = i
    · rw [hri, if_pos rfl]
      rw [finSum_single _ j (fun k hk => by simp [hk, hne])]
      simp [hne]
    · by_cases hrj : r = j
      · rw [if_neg hri, if_pos hrj, hrj]
        rw [finSum_single _ i (fun k hk => by simp [hk, hne.symm])]
        simp [hne.symm]
      · rw [if_neg hri, if_neg hrj]
        rw [finSum_congr (g := fun _ => 0) (fun k => by
          simp [hri, hrj])]
        exact finSum_zero
  rw [finSum_congr hrow]
  have hsplit : ∀ r : Fin 8,
      (if r = i then D j i else if r = j then -(D i j) else 0) =
      (if r = i then D j i else 0) + (if r = j then -(D i j) else 0) := by
    intro r
    by_cases hri : r = i
    · subst hri; simp [hne]
    · by_cases hrj : r = j
      · subst hrj; simp [hri]
      · simp [hri, hrj]
  rw [finSum_congr hsplit, finSum_add,
      finSum_single _ i (fun r hr => by simp [hr]),
      finSum_single _ j (fun r hr => by simp [hr])]
  simp only [↓reduceIte]
  have hsk := isSkew_entry hD i j
  omega

private theorem skew_zero_of_traces {D : Mat 8} (hD : IsSkew D)
    (h1 : ∀ a : Fin 7, matTrace (matMul (cliffG a) D) = 0)
    (h2 : ∀ a b : Fin 7, a ≠ b → matTrace (matMul (matMul (cliffG a) (cliffG b)) D) = 0) :
    D = matZero := by
  have hlt : ∀ i j : Fin 8, i.val < j.val → D i j = 0 := by
    intro i j hij
    let q := basisQuad i j
    have hqlt := basisQuad_lt i j hij
    have h4 : matScale 4 (basisE i j) =
        matAdd (matAdd (matAdd (matScale q.1.2 (cliffG q.1.1))
          (matScale q.2.1.2.2 (matMul (cliffG q.2.1.1) (cliffG q.2.1.2.1))))
          (matScale q.2.2.1.2.2 (matMul (cliffG q.2.2.1.1) (cliffG q.2.2.1.2.1))))
          (matScale q.2.2.2.2.2 (matMul (cliffG q.2.2.2.1) (cliffG q.2.2.2.2.1))) := by
      funext r c
      unfold matScale matAdd
      exact (basisQuad_eq i j r c hij).symm
    have htr_add : ∀ U V : Mat 8, matTrace (matAdd U V) = matTrace U + matTrace V := by
      intro U V; unfold matTrace matAdd; exact finSum_add _ _
    have htr0 : matTrace (matMul (matScale 4 (basisE i j)) D) = 0 := by
      rw [h4, matMul_add_left, matMul_add_left, matMul_add_left,
          matMul_scale_left, matMul_scale_left, matMul_scale_left, matMul_scale_left,
          htr_add, htr_add, htr_add,
          matTrace_scale, matTrace_scale, matTrace_scale, matTrace_scale,
          h1 q.1.1, h2 q.2.1.1 q.2.1.2.1 hqlt.1,
          h2 q.2.2.1.1 q.2.2.1.2.1 hqlt.2.1, h2 q.2.2.2.1 q.2.2.2.2.1 hqlt.2.2]
      omega
    rw [matMul_scale_left, matTrace_scale, matTrace_basisE_skew hD i j hij] at htr0
    omega
  funext i j
  unfold matZero
  by_cases heq : i.val = j.val
  · have h := Fin.ext heq; subst h; exact isSkew_diag hD i
  · by_cases h : i.val < j.val
    · exact hlt i j h
    · have hgt : j.val < i.val := by omega
      have hji := hlt j i hgt
      have hsk := isSkew_entry hD j i
      omega

private theorem perpProj_isSkew (A : Mat 8) : IsSkew (perpProj A) := by
  funext i j
  unfold matTrans matNeg perpProj
  rw [← finSum_neg]
  apply finSum_congr; intro a
  have hsk := isSkew_entry (cliffG_skew a) i j
  rw [hsk, Int.mul_neg]

private theorem perpProj_trace_G (A : Mat 8) (c : Fin 7) :
    matTrace (matMul (cliffG c) (perpProj A)) = 8 * matTrace (matMul (cliffG c) A) := by
  unfold matTrace matMul perpProj
  calc
    finSum (fun i => finSum (fun k => cliffG c i k *
        finSum (fun a => -(matTrace (matMul (cliffG a) A)) * cliffG a k i)))
      = finSum (fun a => -(matTrace (matMul (cliffG a) A)) * matTrace (matMul (cliffG c) (cliffG a))) := by
          have hs : ∀ i k, cliffG c i k *
              finSum (fun a => -(matTrace (matMul (cliffG a) A)) * cliffG a k i) =
              finSum (fun a => cliffG c i k * (-(matTrace (matMul (cliffG a) A)) * cliffG a k i)) :=
            fun _ _ => (finSum_mul_left _ _).symm
          rw [finSum_congr (fun i => finSum_congr (fun k => hs i k)), finSum_comm (fun i k => _)]
          rw [finSum_congr (fun k => finSum_comm _), finSum_comm]
          apply finSum_congr; intro a
          rw [finSum_comm]
          unfold matTrace matMul
          rw [← finSum_mul_left]; apply finSum_congr; intro i
          rw [← finSum_mul_left]; apply finSum_congr; intro k
          rw [← Int.mul_assoc, Int.mul_comm _ (-finSum _), Int.mul_assoc]
    _ = 8 * matTrace (matMul (cliffG c) A) := by
          rw [finSum_single _ c (fun a ha => by
            have hne : c ≠ a := fun h => ha h.symm
            rw [cliffG_trace_pair c a]
            simp [hne])]
          rw [cliffG_trace_pair c c]
          simp only [↓reduceIte]
          omega

private theorem perpProj_trace_GG (A : Mat 8) (a b : Fin 7) (hab : a ≠ b) :
    matTrace (matMul (matMul (cliffG a) (cliffG b)) (perpProj A)) = 0 := by
  unfold matTrace matMul perpProj
  calc
    finSum (fun i => finSum (fun k => matMul (cliffG a) (cliffG b) i k *
        finSum (fun c => -(matTrace (matMul (cliffG c) A)) * cliffG c k i)))
      = finSum (fun c => -(matTrace (matMul (cliffG c) A)) *
          matTrace (matMul (cliffG c) (matMul (cliffG a) (cliffG b)))) := by
          have hs : ∀ i k, matMul (cliffG a) (cliffG b) i k *
              finSum (fun c => -(matTrace (matMul (cliffG c) A)) * cliffG c k i) =
              finSum (fun c => matMul (cliffG a) (cliffG b) i k *
                (-(matTrace (matMul (cliffG c) A)) * cliffG c k i)) :=
            fun _ _ => (finSum_mul_left _ _).symm
          rw [finSum_congr (fun i => finSum_congr (fun k => hs i k)), finSum_comm (fun i k => _)]
          rw [finSum_congr (fun k => finSum_comm _), finSum_comm]
          apply finSum_congr; intro c
          rw [finSum_comm]
          have hcomm := matTrace_mul_comm (matMul (cliffG a) (cliffG b)) (cliffG c)
          rw [← hcomm]
          unfold matTrace matMul
          rw [← finSum_mul_left]; apply finSum_congr; intro i
          rw [← finSum_mul_left]; apply finSum_congr; intro k
          rw [← Int.mul_assoc, Int.mul_comm _ (-finSum _), Int.mul_assoc]
    _ = 0 := by
          rw [finSum_congr (g := fun _ => 0) (fun c => by
            rw [cliffG_trace_triple c a b hab, Int.mul_zero])]
          exact finSum_zero

private theorem decomp_so8 {A : Mat 8} (hA : InSO8 A) :
    matScale 8 A = matAdd (spinEmb (spinProj A)) (perpProj A) := by
  let D : Mat 8 := matSub (matScale 8 A) (matAdd (spinEmb (spinProj A)) (perpProj A))
  have hD_skew : IsSkew D := by
    funext i j
    unfold D matTrans matNeg matSub matScale matAdd
    have h1 := isSkew_entry hA i j
    have h2 := isSkew_entry (spinEmb_inSpin7 (spinProj A)).1 i j
    have h3 := isSkew_entry (perpProj_isSkew A) i j
    omega
  have hmul_sub : ∀ U V W : Mat 8, matMul U (matSub V W) = matSub (matMul U V) (matMul U W) := by
    intro U V W; funext i j; unfold matMul matSub; rw [← finSum_sub]
    apply finSum_congr; intro k; exact Int.mul_sub _ _ _
  have htr_add : ∀ U V : Mat 8, matTrace (matAdd U V) = matTrace U + matTrace V := by
    intro U V; unfold matTrace matAdd; exact finSum_add _ _
  have hD1 : ∀ c : Fin 7, matTrace (matMul (cliffG c) D) = 0 := by
    intro c
    unfold D
    rw [hmul_sub, matTrace_sub, matMul_scale_right, matTrace_scale,
        matMul_add_right, htr_add, (spinEmb_inSpin7 (spinProj A)).2 c, perpProj_trace_G A c]
    omega
  have hD2 : ∀ a b : Fin 7, a ≠ b → matTrace (matMul (matMul (cliffG a) (cliffG b)) D) = 0 := by
    intro a b hab
    unfold D
    rw [hmul_sub, matTrace_sub, matMul_scale_right, matTrace_scale,
        matMul_add_right, htr_add, perpProj_trace_GG A a b hab]
    have hsp := congrFun (congrFun (spinProj_spinEmb (spinProj_isSkew A)) a) b
    change (if a = b then 0 else matTrace (matMul (matMul (cliffG a) (cliffG b)) (spinEmb (spinProj A)))) =
      8 * (if a = b then 0 else matTrace (matMul (matMul (cliffG a) (cliffG b)) A)) at hsp
    simp only [hab, ↓reduceIte] at hsp
    rw [hsp]
    omega
  have hD0 := skew_zero_of_traces hD_skew hD1 hD2
  funext i j
  have h := congrFun (congrFun hD0 i) j
  unfold D matSub matZero at h
  omega

private theorem inSpin7_iff_eq_spinEmb {A : Mat 8} (hA : InSO8 A) :
    InSpin7 A ↔ matScale 8 A = spinEmb (spinProj A) := by
  constructor
  · intro hS
    have hperp : perpProj A = matZero := by
      funext i j; unfold perpProj matZero
      rw [finSum_congr (g := fun _ => 0) (fun a => by rw [hS.2 a]; simp)]
      exact finSum_zero
    have hd := decomp_so8 hA
    rw [hperp] at hd
    funext i j
    have := congrFun (congrFun hd i) j
    unfold matAdd matZero at this
    omega
  · intro heq
    refine ⟨hA, fun a => ?_⟩
    have htr : matTrace (matMul (cliffG a) (matScale 8 A)) = 0 := by
      rw [heq]
      exact (spinEmb_inSpin7 (spinProj A)).2 a
    rw [matMul_scale_right, matTrace_scale] at htr
    omega

private theorem inSpin7_bracket {A B : Mat 8} (hA : InSpin7 A) (hB : InSpin7 B) :
    InSpin7 (matBracket A B) := by
  refine ⟨isSkew_bracket hA.1 hB.1, fun a => ?_⟩
  have h8A := (inSpin7_iff_eq_spinEmb hA.1).mp hA
  have h8B := (inSpin7_iff_eq_spinEmb hB.1).mp hB
  have h64 : matScale 64 (matBracket A B) =
      matScale 2 (spinEmb (matBracket (spinProj A) (spinProj B))) := by
    have hbr_sc : matBracket (matScale 8 A) (matScale 8 B) = matScale 64 (matBracket A B) := by
      unfold matBracket
      rw [matMul_scale_left, matMul_scale_right, matMul_scale_left, matMul_scale_right]
      funext i j; unfold matSub matScale; dsimp only; omega
    rw [← hbr_sc, h8A, h8B]
    exact spinEmb_bracket (spinProj_isSkew A) (spinProj_isSkew B)
  have htr : matTrace (matMul (cliffG a) (matScale 64 (matBracket A B))) = 0 := by
    rw [h64, matMul_scale_right, matTrace_scale, (spinEmb_inSpin7 _).2 a, Int.mul_zero]
  rw [matMul_scale_right, matTrace_scale] at htr
  omega

private theorem inSU4_bracket {A B : Mat 8} (hA : InSU4 A) (hB : InSU4 B) :
    InSU4 (matBracket A B) := by
  have hAJ : matMul A (cliffG ⟨6, by omega⟩) = matMul (cliffG ⟨6, by omega⟩) A := by
    funext i j
    have := congrFun (congrFun hA.1.2 i) j
    unfold matBracket matSub matZero at this
    omega
  have hBJ : matMul B (cliffG ⟨6, by omega⟩) = matMul (cliffG ⟨6, by omega⟩) B := by
    funext i j
    have := congrFun (congrFun hB.1.2 i) j
    unfold matBracket matSub matZero at this
    omega
  refine ⟨⟨isSkew_bracket hA.1.1 hB.1.1, ?_⟩, ?_⟩
  · unfold matBracket
    have h1 : matMul (matSub (matMul A B) (matMul B A)) (cliffG ⟨6, by omega⟩) =
        matMul (cliffG ⟨6, by omega⟩) (matSub (matMul A B) (matMul B A)) := by
      funext i j
      have hsub_r : ∀ U V W : Mat 8, matMul (matSub U V) W = matSub (matMul U W) (matMul V W) := by
        intro U V W; funext x y; unfold matMul matSub; rw [← finSum_sub]
        apply finSum_congr; intro k; exact Int.sub_mul _ _ _
      have hsub_l : ∀ U V W : Mat 8, matMul U (matSub V W) = matSub (matMul U V) (matMul U W) := by
        intro U V W; funext x y; unfold matMul matSub; rw [← finSum_sub]
        apply finSum_congr; intro k; exact Int.mul_sub _ _ _
      have heq : matMul (matSub (matMul A B) (matMul B A)) (cliffG ⟨6, by omega⟩) =
          matMul (cliffG ⟨6, by omega⟩) (matSub (matMul A B) (matMul B A)) := by
        rw [hsub_r, hsub_l, matMul_assoc, hBJ, ← matMul_assoc, hAJ, matMul_assoc,
            matMul_assoc B A, hAJ, ← matMul_assoc B, hBJ, matMul_assoc]
      exact congrFun (congrFun heq i) j
    rw [h1]
    funext i j; unfold matSub matZero; omega
  · unfold matBracket
    have hsub_l : ∀ U V W : Mat 8, matMul U (matSub V W) = matSub (matMul U V) (matMul U W) := by
      intro U V W; funext x y; unfold matMul matSub; rw [← finSum_sub]
      apply finSum_congr; intro k; exact Int.mul_sub _ _ _
    rw [hsub_l, matTrace_sub]
    have htr : matTrace (matMul (cliffG ⟨6, by omega⟩) (matMul A B)) =
        matTrace (matMul (cliffG ⟨6, by omega⟩) (matMul B A)) := by
      calc
        matTrace (matMul (cliffG ⟨6, by omega⟩) (matMul A B))
          = matTrace (matMul (matMul (cliffG ⟨6, by omega⟩) A) B) := by rw [matMul_assoc]
        _ = matTrace (matMul B (matMul (cliffG ⟨6, by omega⟩) A)) := matTrace_mul_comm _ _
        _ = matTrace (matMul (matMul B (cliffG ⟨6, by omega⟩)) A) := by rw [matMul_assoc]
        _ = matTrace (matMul (matMul (cliffG ⟨6, by omega⟩) B) A) := by rw [hBJ]
        _ = matTrace (matMul (cliffG ⟨6, by omega⟩) (matMul B A)) := by rw [matMul_assoc]
    rw [htr]; omega

/-! ### Section 6: Part 3 — Chain `su(4) ⊂ spin(7) ⊂ so(8)`, `su(4) ≅ so(6)`, and Witnesses -/

private theorem inSU4_imp_inSpin7 {A : Mat 8} (hA : InSU4 A) : InSpin7 A := by
  refine ⟨hA.1.1, fun a => ?_⟩
  by_cases ha : a = ⟨6, by omega⟩
  · subst ha; exact hA.2
  · have hAJ : matMul A (cliffG ⟨6, by omega⟩) = matMul (cliffG ⟨6, by omega⟩) A := by
      funext i j
      have := congrFun (congrFun hA.1.2 i) j
      unfold matBracket matSub matZero at this
      omega
    have hneg : matTrace (matMul (cliffG a) A) = -(matTrace (matMul (cliffG a) A)) := by
      calc
        matTrace (matMul (cliffG a) A)
          = -(matTrace (matMul (matNeg matId) (matMul (cliffG a) A))) := by
              rw [matMul_neg_left, matMul_id_left, matTrace_neg]; omega
        _ = -(matTrace (matMul (matMul (cliffG ⟨6, by omega⟩) (cliffG ⟨6, by omega⟩)) (matMul (cliffG a) A))) := by
              rw [cliffG_sq ⟨6, by omega⟩]
        _ = -(matTrace (matMul (cliffG ⟨6, by omega⟩) (matMul (cliffG ⟨6, by omega⟩) (matMul (cliffG a) A)))) := by
              rw [matMul_assoc]
        _ = -(matTrace (matMul (matMul (cliffG ⟨6, by omega⟩) (matMul (cliffG a) A)) (cliffG ⟨6, by omega⟩))) := by
              rw [matTrace_mul_comm]
        _ = -(matTrace (matMul (cliffG ⟨6, by omega⟩) (matMul (cliffG a) (matMul A (cliffG ⟨6, by omega⟩))))) := by
              rw [matMul_assoc, matMul_assoc]
        _ = -(matTrace (matMul (cliffG ⟨6, by omega⟩) (matMul (cliffG a) (matMul (cliffG ⟨6, by omega⟩) A)))) := by
              rw [hAJ]
        _ = -(matTrace (matMul (cliffG ⟨6, by omega⟩) (matMul (matMul (cliffG a) (cliffG ⟨6, by omega⟩)) A))) := by
              rw [← matMul_assoc (cliffG a)]
        _ = -(matTrace (matMul (cliffG ⟨6, by omega⟩) (matMul (matNeg (matMul (cliffG ⟨6, by omega⟩) (cliffG a))) A))) := by
              rw [cliffG_mul_swap a ⟨6, by omega⟩ ha]
        _ = matTrace (matMul (matMul (cliffG ⟨6, by omega⟩) (cliffG ⟨6, by omega⟩)) (matMul (cliffG a) A)) := by
              rw [matMul_neg_left, matMul_neg_right, matTrace_neg,
                  matMul_assoc (cliffG ⟨6, by omega⟩) (cliffG a) A,
                  ← matMul_assoc (cliffG ⟨6, by omega⟩) (cliffG ⟨6, by omega⟩)]
              omega
        _ = -(matTrace (matMul (cliffG a) A)) := by
              rw [cliffG_sq ⟨6, by omega⟩, matMul_neg_left, matMul_id_left, matTrace_neg]
    omega

private theorem inSU4_spinEmb_iff {X : Mat 7} (hX : InSO7 X) :
    InSU4 (spinEmb X) ↔ InSO6 X := by
  have hbr : matBracket (spinEmb X) (cliffG ⟨6, by omega⟩) =
      fun i j => finSum (fun a : Fin 7 => if a.val < 6 then 2 * X a ⟨6, by omega⟩ * cliffG a i j else 0) := by
    have h1 : ∀ a b : Fin 7, a.val < b.val →
        matBracket (matMul (cliffG b) (cliffG a)) (cliffG ⟨6, by omega⟩) =
        if b = ⟨6, by omega⟩ then matScale 2 (cliffG a) else matZero := by
      intro a b hab
      by_cases hb6 : b = ⟨6, by omega⟩
      · rw [hb6, if_pos rfl]
        have ha6 : a ≠ ⟨6, by omega⟩ := fun h => by
          have h1 := congrArg Fin.val h; dsimp at h1
          have h2 := congrArg Fin.val hb6; dsimp at h2
          omega
        have hm1 : matMul (matMul (cliffG ⟨6, by omega⟩) (cliffG a)) (cliffG ⟨6, by omega⟩) = cliffG a := by
          rw [matMul_assoc, cliffG_mul_swap a ⟨6, by omega⟩ ha6, matMul_neg_right,
              ← matMul_assoc, cliffG_sq ⟨6, by omega⟩, matMul_neg_left, matMul_id_left, matNeg_neg]
        have hm2 : matMul (cliffG ⟨6, by omega⟩) (matMul (cliffG ⟨6, by omega⟩) (cliffG a)) = matNeg (cliffG a) := by
          rw [← matMul_assoc, cliffG_sq ⟨6, by omega⟩, matMul_neg_left, matMul_id_left]
        unfold matBracket; rw [hm1, hm2]
        funext i j; unfold matSub matNeg matScale; omega
      · simp only [hb6, ↓reduceIte]
        have ha6 : a ≠ ⟨6, by omega⟩ := fun h => by
          have h1 := congrArg Fin.val h; dsimp at h1
          have := b.isLt; omega
        have hcomm : matMul (matMul (cliffG b) (cliffG a)) (cliffG ⟨6, by omega⟩) =
            matMul (cliffG ⟨6, by omega⟩) (matMul (cliffG b) (cliffG a)) := by
          rw [matMul_assoc, cliffG_mul_swap a ⟨6, by omega⟩ ha6, matMul_neg_right,
              ← matMul_assoc, cliffG_mul_swap b ⟨6, by omega⟩ hb6, matMul_neg_left, matNeg_neg, matMul_assoc]
        unfold matBracket; rw [hcomm]
        funext i j; unfold matSub matZero; omega
    funext i j
    unfold matBracket matSub matMul spinEmb
    have hL : finSum (fun k => finSum (fun a => finSum (fun b =>
        if a.val < b.val then X a b * matMul (cliffG b) (cliffG a) i k else 0)) * cliffG ⟨6, by omega⟩ k j) =
        finSum (fun a => finSum (fun b =>
        if a.val < b.val then X a b * matMul (matMul (cliffG b) (cliffG a)) (cliffG ⟨6, by omega⟩) i j else 0)) := by
      calc
        finSum (fun k => finSum (fun a => finSum (fun b =>
            if a.val < b.val then X a b * matMul (cliffG b) (cliffG a) i k else 0)) * cliffG ⟨6, by omega⟩ k j)
          = finSum (fun k => finSum (fun a => finSum (fun b =>
              (if a.val < b.val then X a b * matMul (cliffG b) (cliffG a) i k else 0) * cliffG ⟨6, by omega⟩ k j))) := by
              apply finSum_congr; intro k; rw [← finSum_mul_right]
              apply finSum_congr; intro a; rw [← finSum_mul_right]
        _ = finSum (fun a => finSum (fun b => finSum (fun k =>
              (if a.val < b.val then X a b * matMul (cliffG b) (cliffG a) i k else 0) * cliffG ⟨6, by omega⟩ k j))) := by
              rw [finSum_comm]; apply finSum_congr; intro a; rw [finSum_comm]
        _ = finSum (fun a => finSum (fun b =>
              if a.val < b.val then X a b * matMul (matMul (cliffG b) (cliffG a)) (cliffG ⟨6, by omega⟩) i j else 0)) := by
              apply finSum_congr; intro a; apply finSum_congr; intro b
              by_cases hab : a.val < b.val
              · simp only [hab, ↓reduceIte, matMul]
                rw [← finSum_mul_left]; apply finSum_congr; intro k; exact Int.mul_assoc _ _ _
              · simp only [hab, ↓reduceIte, Int.zero_mul]; exact finSum_zero
    have hR : finSum (fun k => cliffG ⟨6, by omega⟩ i k * finSum (fun a => finSum (fun b =>
        if a.val < b.val then X a b * matMul (cliffG b) (cliffG a) k j else 0))) =
        finSum (fun a => finSum (fun b =>
        if a.val < b.val then X a b * matMul (cliffG ⟨6, by omega⟩) (matMul (cliffG b) (cliffG a)) i j else 0)) := by
      calc
        finSum (fun k => cliffG ⟨6, by omega⟩ i k * finSum (fun a => finSum (fun b =>
            if a.val < b.val then X a b * matMul (cliffG b) (cliffG a) k j else 0)))
          = finSum (fun k => finSum (fun a => finSum (fun b =>
              cliffG ⟨6, by omega⟩ i k * (if a.val < b.val then X a b * matMul (cliffG b) (cliffG a) k j else 0)))) := by
              apply finSum_congr; intro k; rw [← finSum_mul_left]
              apply finSum_congr; intro a; rw [← finSum_mul_left]
        _ = finSum (fun a => finSum (fun b => finSum (fun k =>
              cliffG ⟨6, by omega⟩ i k * (if a.val < b.val then X a b * matMul (cliffG b) (cliffG a) k j else 0)))) := by
              rw [finSum_comm]; apply finSum_congr; intro a; rw [finSum_comm]
        _ = finSum (fun a => finSum (fun b =>
              if a.val < b.val then X a b * matMul (cliffG ⟨6, by omega⟩) (matMul (cliffG b) (cliffG a)) i j else 0)) := by
              apply finSum_congr; intro a; apply finSum_congr; intro b
              by_cases hab : a.val < b.val
              · simp only [hab, ↓reduceIte, matMul]
                rw [← finSum_mul_left]; apply finSum_congr; intro k
                rw [← Int.mul_assoc, Int.mul_comm (cliffG ⟨6, by omega⟩ i k) (X a b), Int.mul_assoc]
              · simp only [hab, ↓reduceIte, Int.mul_zero]; exact finSum_zero
    rw [hL, hR, ← finSum_sub]
    apply finSum_congr; intro a
    rw [← finSum_sub]
    have hinner : finSum (fun b : Fin 7 =>
        (if a.val < b.val then X a b * matMul (matMul (cliffG b) (cliffG a)) (cliffG ⟨6, by omega⟩) i j else 0) -
        (if a.val < b.val then X a b * matMul (cliffG ⟨6, by omega⟩) (matMul (cliffG b) (cliffG a)) i j else 0)) =
        if a.val < 6 then 2 * X a ⟨6, by omega⟩ * cliffG a i j else 0 := by
      by_cases ha6 : a.val < 6
      · simp only [ha6, ↓reduceIte]
        rw [finSum_single _ ⟨6, by omega⟩ (fun b hb => by
          by_cases hab : a.val < b.val
          · simp only [hab, ↓reduceIte, ← Int.mul_sub]
            have h := congrFun (congrFun (h1 a b hab) i) j
            simp only [hb, ↓reduceIte, matBracket, matSub, matZero] at h
            rw [h, Int.mul_zero]
          · simp [hab])]
        have hlt : a.val < (⟨6, by omega⟩ : Fin 7).val := ha6
        simp only [hlt, ↓reduceIte, ← Int.mul_sub]
        have h := congrFun (congrFun (h1 a ⟨6, by omega⟩ hlt) i) j
        simp only [↓reduceIte, matBracket, matSub, matScale] at h
        rw [h]
        rw [← Int.mul_assoc, Int.mul_comm (X a ⟨6, by omega⟩) 2]
      · simp only [ha6, ↓reduceIte]
        rw [finSum_congr (g := fun _ => 0) (fun b => by
          have hab : ¬ (a.val < b.val) := by have := b.isLt; omega
          simp [hab])]
        exact finSum_zero
    exact hinner
  constructor
  · intro hSU
    refine ⟨hX, fun a => ?_⟩
    by_cases ha6 : a.val < 6
    · have htr : matTrace (matMul (cliffG a) (matBracket (spinEmb X) (cliffG ⟨6, by omega⟩))) = 0 := by
        rw [hSU.1.2]
        unfold matTrace matMul matZero
        rw [finSum_congr (g := fun _ => 0) (fun _ => by rw [finSum_congr (g := fun _ => 0) (fun _ => Int.mul_zero _)]; exact finSum_zero)]
        exact finSum_zero
      rw [hbr] at htr
      have hcalc : matTrace (matMul (cliffG a)
          (fun i j => finSum (fun c : Fin 7 => if c.val < 6 then 2 * X c ⟨6, by omega⟩ * cliffG c i j else 0))) =
          -16 * X a ⟨6, by omega⟩ := by
        unfold matTrace matMul
        calc
          finSum (fun i => finSum (fun k => cliffG a i k *
              finSum (fun c : Fin 7 => if c.val < 6 then 2 * X c ⟨6, by omega⟩ * cliffG c k i else 0)))
            = finSum (fun c : Fin 7 =>
                if c.val < 6 then 2 * X c ⟨6, by omega⟩ * matTrace (matMul (cliffG a) (cliffG c)) else 0) := by
                have hs : ∀ i k, cliffG a i k *
                    finSum (fun c : Fin 7 => if c.val < 6 then 2 * X c ⟨6, by omega⟩ * cliffG c k i else 0) =
                    finSum (fun c : Fin 7 => cliffG a i k *
                      (if c.val < 6 then 2 * X c ⟨6, by omega⟩ * cliffG c k i else 0)) := fun _ _ => (finSum_mul_left _ _).symm
                rw [finSum_congr (fun i => finSum_congr (fun k => hs i k)), finSum_comm (fun i k => _)]
                rw [finSum_congr (fun k => finSum_comm _), finSum_comm]
                apply finSum_congr; intro c
                rw [finSum_comm]
                by_cases hc6 : c.val < 6
                · simp only [hc6, ↓reduceIte, matTrace, matMul]
                  rw [← finSum_mul_left]; apply finSum_congr; intro i
                  rw [← finSum_mul_left]; apply finSum_congr; intro k
                  rw [← Int.mul_assoc, Int.mul_comm (cliffG a i k) (2 * X c ⟨6, by omega⟩), Int.mul_assoc]
                · simp only [hc6, ↓reduceIte, Int.mul_zero]
                  rw [finSum_congr (fun _ => finSum_zero), finSum_zero]
          _ = -16 * X a ⟨6, by omega⟩ := by
                rw [finSum_single _ a (fun c hc => by
                  by_cases hc6 : c.val < 6
                  · have hne : a ≠ c := fun h => hc h.symm
                    simp only [hc6, ↓reduceIte, cliffG_trace_pair a c, hne, Int.mul_zero]
                  · simp [hc6])]
                simp only [ha6, ↓reduceIte, cliffG_trace_pair a a]
                omega
      rw [hcalc] at htr
      omega
    · have haEq : a = ⟨6, by omega⟩ := Fin.ext (by have := a.isLt; dsimp; omega)
      rw [haEq]
      exact isSkew_diag hX ⟨6, by omega⟩
  · intro hSO6
    have hsp := spinEmb_inSpin7 X
    refine ⟨⟨hsp.1, ?_⟩, hsp.2 ⟨6, by omega⟩⟩
    rw [hbr]
    funext i j; unfold matZero
    rw [finSum_congr (g := fun _ => 0) (fun a => by
      by_cases ha6 : a.val < 6
      · simp only [ha6, ↓reduceIte]
        have h0 : X a ⟨6, by omega⟩ = 0 := hSO6.2 a
        rw [h0]; simp
      · simp [ha6])]
    exact finSum_zero

private theorem basisE_skew {n : Nat} (p q : Fin n) : IsSkew (basisE p q) := by
  funext i j; unfold matTrans matNeg basisE
  by_cases hip : i = p <;> by_cases hiq : i = q <;>
  by_cases hjp : j = p <;> by_cases hjq : j = q <;>
  simp [hip, hiq, hjp, hjq] <;> omega

private theorem part3_witnesses :
    (∃ A : Mat 8, InSU4 A ∧ A ≠ matZero) ∧
    (∃ A : Mat 8, InSpin7 A ∧ ¬ InSU4 A) ∧
    (∃ A : Mat 8, InU4 A ∧ ¬ InSpin7 A) ∧
    (∃ A : Mat 8, InSO8 A ∧ ¬ InSpin7 A ∧ ¬ InU4 A) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨matMul (cliffG ⟨1, by omega⟩) (cliffG ⟨0, by omega⟩), ?_, ?_⟩
    · have heq := spinEmb_basisE ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide)
      rw [← heq]
      apply (inSU4_spinEmb_iff (basisE_skew ⟨0, by omega⟩ ⟨1, by omega⟩)).mpr
      refine ⟨basisE_skew ⟨0, by omega⟩ ⟨1, by omega⟩, ?_⟩
      intro a; revert a; decide
    · intro h
      have h0 := congrFun (congrFun h ⟨0, by omega⟩) ⟨2, by omega⟩
      have hne : matMul (cliffG ⟨1, by omega⟩) (cliffG ⟨0, by omega⟩) ⟨0, by omega⟩ ⟨2, by omega⟩ ≠ 0 := by decide
      exact hne h0
  · refine ⟨matMul (cliffG ⟨6, by omega⟩) (cliffG ⟨0, by omega⟩), ?_, ?_⟩
    · have heq := spinEmb_basisE ⟨0, by omega⟩ ⟨6, by omega⟩ (by decide)
      rw [← heq]
      exact spinEmb_inSpin7 _
    · intro h
      have heq := spinEmb_basisE ⟨0, by omega⟩ ⟨6, by omega⟩ (by decide)
      rw [← heq] at h
      have hSO6 := (inSU4_spinEmb_iff (basisE_skew ⟨0, by omega⟩ ⟨6, by omega⟩)).mp h
      have h06 := hSO6.2 ⟨0, by omega⟩
      have hne : basisE (⟨0, by omega⟩ : Fin 7) ⟨6, by omega⟩ ⟨0, by omega⟩ ⟨6, by omega⟩ ≠ 0 := by decide
      exact hne h06
  · refine ⟨cliffG ⟨6, by omega⟩, ⟨cliffG_skew _, ?_⟩, ?_⟩
    · funext i j; unfold matBracket matSub matZero; omega
    · intro h
      have htr := h.2 ⟨6, by omega⟩
      rw [cliffG_trace_pair] at htr
      simp at htr
  · refine ⟨cliffG ⟨0, by omega⟩, cliffG_skew _, ?_, ?_⟩
    · intro h
      have htr := h.2 ⟨0, by omega⟩
      rw [cliffG_trace_pair] at htr
      simp at htr
    · intro h
      have h0 := congrFun (congrFun h.2 ⟨0, by omega⟩) ⟨4, by omega⟩
      have hne : matBracket (cliffG ⟨0, by omega⟩) (cliffG ⟨6, by omega⟩) ⟨0, by omega⟩ ⟨4, by omega⟩ ≠ 0 := by decide
      exact hne h0

/-! ### Section 7: Part 4 — Cartan Subalgebras, Hyperplane Characterization, and Maximality -/

private theorem cartanSO7_isSkew (t : Fin 3 → Int) : InSO7 (cartanSO7 t) := by
  funext a b
  unfold matTrans matNeg cartanSO7
  split_ifs <;> omega

private theorem cartanSO7_comm (t s : Fin 3 → Int) :
    matBracket (cartanSO7 t) (cartanSO7 s) = matZero := by
  have hmul : ∀ (u v : Fin 3 → Int) (i j : Fin 7),
      matMul (cartanSO7 u) (cartanSO7 v) i j =
      if i = j then
        if i.val = 0 ∨ i.val = 5 then -(u ⟨0, by omega⟩ * v ⟨0, by omega⟩)
        else if i.val = 1 ∨ i.val = 4 then -(u ⟨1, by omega⟩ * v ⟨1, by omega⟩)
        else if i.val = 2 ∨ i.val = 3 then -(u ⟨2, by omega⟩ * v ⟨2, by omega⟩)
        else 0
      else 0 := by
    intro u v i j
    unfold matMul
    have eval_row : ∀ (a : Fin 7) (b : Fin 7) (c : Int),
        (∀ k : Fin 7, k ≠ b → cartanSO7 u a k = 0) →
        cartanSO7 u a b = c →
        finSum (fun k : Fin 7 => cartanSO7 u a k * cartanSO7 v k j) = c * cartanSO7 v b j := by
      intro a b c h0 hc
      rw [finSum_single _ b (fun k hk => by rw [h0 k hk, Int.zero_mul]), hc]
    rcases i with ⟨iv, hi⟩
    match iv, hi with
    | 0, _ =>
      rw [eval_row ⟨0, by omega⟩ ⟨5, by omega⟩ (u ⟨0, by omega⟩)
        (fun k hk => by have : k.val ≠ 5 := fun h => hk (Fin.ext h); unfold cartanSO7; simp [this])
        (by unfold cartanSO7; simp)]
      unfold cartanSO7
      by_cases heq : (⟨0, by omega⟩ : Fin 7) = j
      · rw [if_pos heq, ← heq]; simp [Int.mul_neg]
      · have hj : j.val ≠ 0 := fun h => heq (Fin.ext h.symm)
        rw [if_neg heq]; simp [hj]
    | 5, _ =>
      rw [eval_row ⟨5, by omega⟩ ⟨0, by omega⟩ (-(u ⟨0, by omega⟩))
        (fun k hk => by have : k.val ≠ 0 := fun h => hk (Fin.ext h); unfold cartanSO7; simp [this])
        (by unfold cartanSO7; simp)]
      unfold cartanSO7
      by_cases heq : (⟨5, by omega⟩ : Fin 7) = j
      · rw [if_pos heq, ← heq]; simp [Int.neg_mul]
      · have hj : j.val ≠ 5 := fun h => heq (Fin.ext h.symm)
        rw [if_neg heq]; simp [hj]
    | 1, _ =>
      rw [eval_row ⟨1, by omega⟩ ⟨4, by omega⟩ (u ⟨1, by omega⟩)
        (fun k hk => by have : k.val ≠ 4 := fun h => hk (Fin.ext h); unfold cartanSO7; simp [this])
        (by unfold cartanSO7; simp)]
      unfold cartanSO7
      by_cases heq : (⟨1, by omega⟩ : Fin 7) = j
      · rw [if_pos heq, ← heq]; simp [Int.mul_neg]
      · have hj : j.val ≠ 1 := fun h => heq (Fin.ext h.symm)
        rw [if_neg heq]; simp [hj]
    | 4, _ =>
      rw [eval_row ⟨4, by omega⟩ ⟨1, by omega⟩ (-(u ⟨1, by omega⟩))
        (fun k hk => by have : k.val ≠ 1 := fun h => hk (Fin.ext h); unfold cartanSO7; simp [this])
        (by unfold cartanSO7; simp)]
      unfold cartanSO7
      by_cases heq : (⟨4, by omega⟩ : Fin 7) = j
      · rw [if_pos heq, ← heq]; simp [Int.neg_mul]
      · have hj : j.val ≠ 4 := fun h => heq (Fin.ext h.symm)
        rw [if_neg heq]; simp [hj]
    | 2, _ =>
      rw [eval_row ⟨2, by omega⟩ ⟨3, by omega⟩ (u ⟨2, by omega⟩)
        (fun k hk => by have : k.val ≠ 3 := fun h => hk (Fin.ext h); unfold cartanSO7; simp [this])
        (by unfold cartanSO7; simp)]
      unfold cartanSO7
      by_cases heq : (⟨2, by omega⟩ : Fin 7) = j
      · rw [if_pos heq, ← heq]; simp [Int.mul_neg]
      · have hj : j.val ≠ 2 := fun h => heq (Fin.ext h.symm)
        rw [if_neg heq]; simp [hj]
    | 3, _ =>
      rw [eval_row ⟨3, by omega⟩ ⟨2, by omega⟩ (-(u ⟨2, by omega⟩))
        (fun k hk => by have : k.val ≠ 2 := fun h => hk (Fin.ext h); unfold cartanSO7; simp [this])
        (by unfold cartanSO7; simp)]
      unfold cartanSO7
      by_cases heq : (⟨3, by omega⟩ : Fin 7) = j
      · rw [if_pos heq, ← heq]; simp [Int.neg_mul]
      · have hj : j.val ≠ 3 := fun h => heq (Fin.ext h.symm)
        rw [if_neg heq]; simp [hj]
    | 6, _ =>
      rw [finSum_congr (g := fun _ => 0) (fun k => by unfold cartanSO7; simp), finSum_zero]
      by_cases heq : (⟨6, by omega⟩ : Fin 7) = j
      · rw [if_pos heq]; simp
      · rw [if_neg heq]
  funext i j
  unfold matBracket matSub matZero
  rw [hmul t s i j, hmul s t i j]
  by_cases heq : i = j
  · simp only [heq, ↓reduceIte]
    by_cases h05 : j.val = 0 ∨ j.val = 5
    · simp only [h05, ↓reduceIte, Int.mul_comm (t _) (s _)]; omega
    · by_cases h14 : j.val = 1 ∨ j.val = 4
      · simp only [h05, h14, ↓reduceIte, Int.mul_comm (t _) (s _)]; omega
      · by_cases h23 : j.val = 2 ∨ j.val = 3
        · simp only [h05, h14, h23, ↓reduceIte, Int.mul_comm (t _) (s _)]; omega
        · rw [if_neg h05, if_neg h14, if_neg h23]; omega
  · simp [heq]

private theorem cliffG50_cartan : ∀ i j : Fin 8,
    matMul (cliffG ⟨5, by omega⟩) (cliffG ⟨0, by omega⟩) i j =
    cartanSO8 (fun k => match k.val with | 0 => 1 | 1 => -1 | 2 => 1 | _ => -1) i j := by
  decide

private theorem cliffG41_cartan : ∀ i j : Fin 8,
    matMul (cliffG ⟨4, by omega⟩) (cliffG ⟨1, by omega⟩) i j =
    cartanSO8 (fun k => match k.val with | 0 => 1 | 1 => -1 | 2 => -1 | _ => 1) i j := by
  decide

private theorem cliffG32_cartan : ∀ i j : Fin 8,
    matMul (cliffG ⟨3, by omega⟩) (cliffG ⟨2, by omega⟩) i j =
    cartanSO8 (fun k => match k.val with | 0 => 1 | 1 => 1 | 2 => -1 | _ => -1) i j := by
  decide

private theorem spinEmb_cartanSO7 (t : Fin 3 → Int) :
    spinEmb (cartanSO7 t) = cartanSO8 (cartanSpinWeights t) := by
  funext i j
  unfold spinEmb
  have hinner : ∀ a : Fin 7,
      finSum (fun b : Fin 7 =>
        if a.val < b.val then cartanSO7 t a b * matMul (cliffG b) (cliffG a) i j else 0) =
      if a.val = 0 then t ⟨0, by omega⟩ * matMul (cliffG ⟨5, by omega⟩) (cliffG ⟨0, by omega⟩) i j
      else if a.val = 1 then t ⟨1, by omega⟩ * matMul (cliffG ⟨4, by omega⟩) (cliffG ⟨1, by omega⟩) i j
      else if a.val = 2 then t ⟨2, by omega⟩ * matMul (cliffG ⟨3, by omega⟩) (cliffG ⟨2, by omega⟩) i j
      else 0 := by
    intro a
    rcases a with ⟨av, ha⟩
    match av, ha with
    | 0, _ =>
      rw [finSum_single _ ⟨5, by omega⟩ (fun b hb => by
        have hne : b.val ≠ 5 := fun h => hb (Fin.ext h)
        by_cases hlt : 0 < b.val
        · simp only [hlt, ↓reduceIte, cartanSO7, hne]; simp
        · simp [hlt])]
      simp [cartanSO7]
    | 1, _ =>
      rw [finSum_single _ ⟨4, by omega⟩ (fun b hb => by
        have hne : b.val ≠ 4 := fun h => hb (Fin.ext h)
        by_cases hlt : 1 < b.val
        · simp only [hlt, ↓reduceIte, cartanSO7, hne]; simp
        · simp [hlt])]
      simp [cartanSO7]
    | 2, _ =>
      rw [finSum_single _ ⟨3, by omega⟩ (fun b hb => by
        have hne : b.val ≠ 3 := fun h => hb (Fin.ext h)
        by_cases hlt : 2 < b.val
        · simp only [hlt, ↓reduceIte, cartanSO7, hne]; simp
        · simp [hlt])]
      simp [cartanSO7]
    | 3, _ =>
      rw [finSum_congr (g := fun _ => 0) (fun b => by
        by_cases hlt : 3 < b.val
        · have : b.val ≠ 2 := by omega
          simp [hlt, cartanSO7, this]
        · simp [hlt]), finSum_zero]
      simp
    | 4, _ =>
      rw [finSum_congr (g := fun _ => 0) (fun b => by
        by_cases hlt : 4 < b.val
        · have : b.val ≠ 1 := by omega
          simp [hlt, cartanSO7, this]
        · simp [hlt]), finSum_zero]
      simp
    | 5, _ =>
      rw [finSum_congr (g := fun _ => 0) (fun b => by
        by_cases hlt : 5 < b.val
        · have : b.val ≠ 0 := by omega
          simp [hlt, cartanSO7, this]
        · simp [hlt]), finSum_zero]
      simp
    | 6, _ =>
      rw [finSum_congr (g := fun _ => 0) (fun b => by
        have hlt : ¬ (6 < b.val) := by have := b.isLt; omega
        simp [hlt]), finSum_zero]
      simp
  rw [finSum_congr hinner]
  have hsum :
      finSum (fun a : Fin 7 =>
        if a.val = 0 then t ⟨0, by omega⟩ * matMul (cliffG ⟨5, by omega⟩) (cliffG ⟨0, by omega⟩) i j
        else if a.val = 1 then t ⟨1, by omega⟩ * matMul (cliffG ⟨4, by omega⟩) (cliffG ⟨1, by omega⟩) i j
        else if a.val = 2 then t ⟨2, by omega⟩ * matMul (cliffG ⟨3, by omega⟩) (cliffG ⟨2, by omega⟩) i j
        else 0) =
      t ⟨0, by omega⟩ * matMul (cliffG ⟨5, by omega⟩) (cliffG ⟨0, by omega⟩) i j +
      t ⟨1, by omega⟩ * matMul (cliffG ⟨4, by omega⟩) (cliffG ⟨1, by omega⟩) i j +
      t ⟨2, by omega⟩ * matMul (cliffG ⟨3, by omega⟩) (cliffG ⟨2, by omega⟩) i j := by
    simp [finSum]
    omega
  rw [hsum, cliffG50_cartan i j, cliffG41_cartan i j, cliffG32_cartan i j]
  unfold cartanSO8 cartanSpinWeights
  by_cases hblk : i.val / 2 = j.val / 2
  · simp only [hblk, ↓reduceIte]
    have hq : j.val / 2 < 4 := by have := j.isLt; omega
    have hw : ∀ k : Nat, k < 4 →
        t ⟨0, by omega⟩ * (match k with | 0 => (1 : Int) | 1 => -1 | 2 => 1 | _ => -1) +
        t ⟨1, by omega⟩ * (match k with | 0 => 1 | 1 => -1 | 2 => -1 | _ => 1) +
        t ⟨2, by omega⟩ * (match k with | 0 => 1 | 1 => 1 | 2 => -1 | _ => -1) =
        match k with
        | 0 => t ⟨0, by omega⟩ + t ⟨1, by omega⟩ + t ⟨2, by omega⟩
        | 1 => -t ⟨0, by omega⟩ - t ⟨1, by omega⟩ + t ⟨2, by omega⟩
        | 2 => t ⟨0, by omega⟩ - t ⟨1, by omega⟩ - t ⟨2, by omega⟩
        | _ => -t ⟨0, by omega⟩ + t ⟨1, by omega⟩ - t ⟨2, by omega⟩ := by
      intro k hk
      match k, hk with
      | 0, _ => simp only [Int.mul_one]
      | 1, _ => simp only [Int.mul_one, Int.mul_neg]; omega
      | 2, _ => simp only [Int.mul_one, Int.mul_neg]; omega
      | 3, _ => simp only [Int.mul_one, Int.mul_neg]; omega
    have hwk := hw (j.val / 2) hq
    by_cases h01 : i.val % 2 = 0 ∧ j.val % 2 = 1
    · rw [if_pos h01, if_pos h01, if_pos h01, if_pos h01, Int.mul_neg, Int.mul_neg, Int.mul_neg]
      have hneg3 : ∀ x y z : Int, -x + -y + -z = -(x + y + z) := fun _ _ _ => by omega
      rw [hneg3]
      exact congrArg Neg.neg hwk
    · by_cases h10 : i.val % 2 = 1 ∧ j.val % 2 = 0
      · rw [if_neg h01, if_neg h01, if_neg h01, if_neg h01,
            if_pos h10, if_pos h10, if_pos h10, if_pos h10]
        exact hwk
      · simp [h01, h10]
  · simp [hblk]

private theorem cartanSO8_comm (lam mu : Fin 4 → Int) :
    matBracket (cartanSO8 lam) (cartanSO8 mu) = matZero := by
  funext i j
  unfold matBracket matSub matMul matZero cartanSO8
  by_cases hij : i.val / 2 = j.val / 2
  · have hmul : ∀ (f g : Fin 4 → Int),
        finSum (fun k : Fin 8 =>
          (if i.val / 2 = k.val / 2 then
            if i.val % 2 = 0 ∧ k.val % 2 = 1 then -f ⟨i.val / 2, by omega⟩
            else if i.val % 2 = 1 ∧ k.val % 2 = 0 then f ⟨i.val / 2, by omega⟩ else 0
          else 0) *
          (if k.val / 2 = j.val / 2 then
            if k.val % 2 = 0 ∧ j.val % 2 = 1 then -g ⟨k.val / 2, by omega⟩
            else if k.val % 2 = 1 ∧ j.val % 2 = 0 then g ⟨k.val / 2, by omega⟩ else 0
          else 0)) =
        if i = j then -(f ⟨i.val / 2, by omega⟩ * g ⟨i.val / 2, by omega⟩) else 0 := by
      intro f g
      let k₀ : Fin 8 := ⟨2 * (i.val / 2) + (1 - i.val % 2), by omega⟩
      rw [finSum_single _ k₀ (fun k hk => by
        by_cases hbk : i.val / 2 = k.val / 2
        · have hne : k.val % 2 ≠ 1 - i.val % 2 := fun hc => hk (Fin.ext (by dsimp [k₀]; omega))
          have h1 : ¬ (i.val % 2 = 0 ∧ k.val % 2 = 1) := by omega
          have h2 : ¬ (i.val % 2 = 1 ∧ k.val % 2 = 0) := by omega
          simp [hbk, h1, h2]
        · simp [hbk])]
      have hk_blk : i.val / 2 = k₀.val / 2 := by dsimp [k₀]; omega
      have hk_blk2 : k₀.val / 2 = j.val / 2 := by dsimp [k₀]; omega
      have hidx : (⟨k₀.val / 2, by omega⟩ : Fin 4) = ⟨i.val / 2, by omega⟩ := Fin.ext hk_blk.symm
      rw [if_pos hk_blk, if_pos hk_blk2, hidx]
      by_cases hi0 : i.val % 2 = 0
      · have hk1 : k₀.val % 2 = 1 := by dsimp [k₀]; omega
        by_cases hj0 : j.val % 2 = 0
        · have heq : i = j := Fin.ext (by omega)
          rw [if_pos heq, if_pos ⟨hi0, hk1⟩, if_neg (by omega), if_pos ⟨hk1, hj0⟩]
          exact Int.neg_mul _ _
        · have hne : i ≠ j := fun h => hj0 (by rw [← h]; exact hi0)
          simp only [hi0, hk1, hne, ↓reduceIte]
          have : ¬ (1 = 0 ∧ j.val % 2 = 1) := by omega
          have : ¬ (1 = 1 ∧ j.val % 2 = 0) := by omega
          simp [hj0]
      · have hi1 : i.val % 2 = 1 := by omega
        have hk0 : k₀.val % 2 = 0 := by dsimp [k₀]; omega
        by_cases hj1 : j.val % 2 = 1
        · have heq : i = j := Fin.ext (by omega)
          rw [if_pos heq, if_neg (by omega), if_pos ⟨hi1, hk0⟩, if_pos ⟨hk0, hj1⟩]
          exact Int.mul_neg _ _
        · have hne : i ≠ j := fun h => hj1 (by rw [← h]; exact hi1)
          simp only [hi1, hk0, hne, ↓reduceIte]
          have : ¬ (0 = 1 ∧ j.val % 2 = 0) := by omega
          simp [hj1]
    rw [hmul lam mu, hmul mu lam]
    by_cases heq : i = j
    · simp only [heq, ↓reduceIte, Int.mul_comm (lam _) (mu _)]; omega
    · simp [heq]
  · have hzero : ∀ (f g : Fin 4 → Int),
        finSum (fun k : Fin 8 =>
          (if i.val / 2 = k.val / 2 then
            if i.val % 2 = 0 ∧ k.val % 2 = 1 then -f ⟨i.val / 2, by omega⟩
            else if i.val % 2 = 1 ∧ k.val % 2 = 0 then f ⟨i.val / 2, by omega⟩ else 0
          else 0) *
          (if k.val / 2 = j.val / 2 then
            if k.val % 2 = 0 ∧ j.val % 2 = 1 then -g ⟨k.val / 2, by omega⟩
            else if k.val % 2 = 1 ∧ j.val % 2 = 0 then g ⟨k.val / 2, by omega⟩ else 0
          else 0)) = 0 := by
      intro f g
      rw [finSum_congr (g := fun _ => 0) (fun k => by
        by_cases h1 : i.val / 2 = k.val / 2
        · have h2 : ¬ (k.val / 2 = j.val / 2) := fun hc => hij (h1.trans hc)
          simp [h2]
        · simp [h1])]
      exact finSum_zero
    rw [hzero lam mu, hzero mu lam]; omega

private theorem cartanSO8_inU4 (lam : Fin 4 → Int) : InU4 (cartanSO8 lam) := by
  refine ⟨?_, ?_⟩
  · funext i j; unfold matTrans matNeg cartanSO8
    by_cases h : i.val / 2 = j.val / 2
    · have h' : j.val / 2 = i.val / 2 := h.symm
      rw [if_pos h', if_pos h]
      have hidx : (⟨j.val / 2, by omega⟩ : Fin 4) = ⟨i.val / 2, by omega⟩ := Fin.ext h'
      rw [hidx]
      by_cases h1 : i.val % 2 = 0 ∧ j.val % 2 = 1
      · have h2 : ¬ (i.val % 2 = 1 ∧ j.val % 2 = 0) := by omega
        have h3 : j.val % 2 = 1 ∧ i.val % 2 = 0 := ⟨h1.2, h1.1⟩
        have h4 : ¬ (j.val % 2 = 0 ∧ i.val % 2 = 1) := by omega
        rw [if_neg h4, if_pos h3, if_pos h1]; omega
      · by_cases h2 : i.val % 2 = 1 ∧ j.val % 2 = 0
        · have h3 : j.val % 2 = 0 ∧ i.val % 2 = 1 := ⟨h2.2, h2.1⟩
          rw [if_pos h3, if_neg h1, if_pos h2]
        · have h3 : ¬ (j.val % 2 = 0 ∧ i.val % 2 = 1) := fun hc => h2 ⟨hc.2, hc.1⟩
          have h4 : ¬ (j.val % 2 = 1 ∧ i.val % 2 = 0) := fun hc => h1 ⟨hc.2, hc.1⟩
          rw [if_neg h3, if_neg h4, if_neg h1, if_neg h2]; rfl
    · have h' : ¬ (j.val / 2 = i.val / 2) := fun hc => h hc.symm
      rw [if_neg h', if_neg h]; rfl
  · have hG6 : cliffG ⟨6, by omega⟩ = cartanSO8 (fun _ => 1) := by
      funext i j; revert i j; decide
    rw [hG6]
    exact cartanSO8_comm lam (fun _ => 1)

private theorem cartanSO8_trace_G6 (lam : Fin 4 → Int) :
    matTrace (matMul (cliffG ⟨6, by omega⟩) (cartanSO8 lam)) =
    -2 * (lam ⟨0, by omega⟩ + lam ⟨1, by omega⟩ + lam ⟨2, by omega⟩ + lam ⟨3, by omega⟩) := by
  have hG6 : cliffG ⟨6, by omega⟩ = cartanSO8 (fun _ => 1) := by
    funext i j; revert i j; decide
  rw [hG6]
  have hdiag : ∀ i : Fin 8,
      matMul (cartanSO8 (fun _ => 1)) (cartanSO8 lam) i i = -(lam ⟨i.val / 2, by omega⟩) := by
    intro i
    unfold matMul cartanSO8
    by_cases hi0 : i.val % 2 = 0
    · let k₀ : Fin 8 := ⟨2 * (i.val / 2) + 1, by omega⟩
      rw [finSum_single _ k₀ (fun k hk => by
        by_cases hbk : i.val / 2 = k.val / 2
        · have hk1 : k.val % 2 ≠ 1 := fun hc => hk (Fin.ext (by dsimp [k₀]; omega))
          have h1 : ¬ (i.val % 2 = 0 ∧ k.val % 2 = 1) := by omega
          have h2 : ¬ (i.val % 2 = 1 ∧ k.val % 2 = 0) := by omega
          simp [hbk, h1, h2]
        · simp [hbk])]
      have h1 : i.val / 2 = k₀.val / 2 := by dsimp [k₀]; omega
      have h2 : k₀.val / 2 = i.val / 2 := h1.symm
      have hk1 : k₀.val % 2 = 1 := by dsimp [k₀]; omega
      have hidx : (⟨k₀.val / 2, by omega⟩ : Fin 4) = ⟨i.val / 2, by omega⟩ := Fin.ext h2
      rw [if_pos h1, if_pos h2, if_pos ⟨hi0, hk1⟩, if_neg (by omega), if_pos ⟨hk1, hi0⟩, hidx]
      dsimp only
      omega
    · have hi1 : i.val % 2 = 1 := by omega
      let k₀ : Fin 8 := ⟨2 * (i.val / 2), by omega⟩
      rw [finSum_single _ k₀ (fun k hk => by
        by_cases hbk : i.val / 2 = k.val / 2
        · have hk0 : k.val % 2 ≠ 0 := fun hc => hk (Fin.ext (by dsimp [k₀]; omega))
          have h1 : ¬ (i.val % 2 = 0 ∧ k.val % 2 = 1) := by omega
          have h2 : ¬ (i.val % 2 = 1 ∧ k.val % 2 = 0) := by omega
          simp [hbk, h1, h2]
        · simp [hbk])]
      have h1 : i.val / 2 = k₀.val / 2 := by dsimp [k₀]; omega
      have h2 : k₀.val / 2 = i.val / 2 := h1.symm
      have hk0 : k₀.val % 2 = 0 := by dsimp [k₀]; omega
      have hidx : (⟨k₀.val / 2, by omega⟩ : Fin 4) = ⟨i.val / 2, by omega⟩ := Fin.ext h2
      rw [if_pos h1, if_pos h2, if_neg (by omega), if_pos ⟨hi1, hk0⟩, if_pos ⟨hk0, hi1⟩, hidx]
      dsimp only
      omega
  unfold matTrace
  rw [finSum_congr hdiag]
  have h8 : ∀ f : Fin 8 → Int, finSum f =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ +
      f ⟨4, by omega⟩ + f ⟨5, by omega⟩ + f ⟨6, by omega⟩ + f ⟨7, by omega⟩ := by
    intro f; simp only [finSum, Fin.castSucc_mk]; omega
  have hdiv : ∀ (n m : Nat) (h1 : n / 2 < 4) (h2 : m < 4), n / 2 = m →
      (⟨n / 2, h1⟩ : Fin 4) = ⟨m, h2⟩ := fun _ _ _ _ h => Fin.ext h
  rw [h8]
  dsimp only
  rw [hdiv 0 0 _ (by omega) rfl, hdiv 1 0 _ (by omega) rfl, hdiv 2 1 _ (by omega) rfl, hdiv 3 1 _ (by omega) rfl,
      hdiv 4 2 _ (by omega) rfl, hdiv 5 2 _ (by omega) rfl, hdiv 6 3 _ (by omega) rfl, hdiv 7 3 _ (by omega) rfl]
  omega

private theorem cartanSO8_hyperplane (lam : Fin 4 → Int) :
    (InSpin7 (cartanSO8 lam) ↔ InSU4 (cartanSO8 lam)) ∧
    (InSpin7 (cartanSO8 lam) ↔
      lam ⟨0, by omega⟩ + lam ⟨1, by omega⟩ + lam ⟨2, by omega⟩ + lam ⟨3, by omega⟩ = 0) := by
  have h1 : InSU4 (cartanSO8 lam) ↔
      lam ⟨0, by omega⟩ + lam ⟨1, by omega⟩ + lam ⟨2, by omega⟩ + lam ⟨3, by omega⟩ = 0 := by
    constructor
    · intro h
      have htr := h.2
      rw [cartanSO8_trace_G6] at htr
      omega
    · intro hsum
      refine ⟨cartanSO8_inU4 lam, ?_⟩
      rw [cartanSO8_trace_G6, hsum]; omega
  have h2 : InSpin7 (cartanSO8 lam) ↔ InSU4 (cartanSO8 lam) := by
    constructor
    · intro h
      exact ⟨cartanSO8_inU4 lam, h.2 ⟨6, by omega⟩⟩
    · exact inSU4_imp_inSpin7
  exact ⟨h2, h2.trans h1⟩

private theorem spinEmb_cartanInv (lam : Fin 4 → Int)
    (hsum : lam ⟨0, by omega⟩ + lam ⟨1, by omega⟩ + lam ⟨2, by omega⟩ + lam ⟨3, by omega⟩ = 0) :
    spinEmb (cartanSO7 (cartanInvWeights lam)) = matScale 2 (cartanSO8 lam) := by
  have hwt : ∀ k : Fin 4, cartanSpinWeights (cartanInvWeights lam) k = 2 * lam k := by
    intro ⟨kv, hk⟩
    unfold cartanSpinWeights cartanInvWeights
    match kv, hk with
    | 0, _ => simp only; omega
    | 1, _ => simp only; omega
    | 2, _ => simp only; omega
    | 3, _ => simp only; omega
  rw [spinEmb_cartanSO7]
  funext i j
  unfold cartanSO8 matScale
  dsimp only
  by_cases hblk : i.val / 2 = j.val / 2
  · rw [if_pos hblk, if_pos hblk, hwt]
    by_cases h01 : i.val % 2 = 0 ∧ j.val % 2 = 1
    · rw [if_pos h01, if_pos h01]; omega
    · by_cases h10 : i.val % 2 = 1 ∧ j.val % 2 = 0
      · rw [if_neg h01, if_neg h01, if_pos h10, if_pos h10]
      · simp [h01, h10]
  · simp [hblk]

private def regLam (k : Fin 4) : Int :=
  match k.val with
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | _ => -7

private theorem regLam_sum :
    regLam ⟨0, by omega⟩ + regLam ⟨1, by omega⟩ + regLam ⟨2, by omega⟩ + regLam ⟨3, by omega⟩ = 0 := by
  rfl

private theorem centralizer_regLam {A : Mat 8} (hA : InSO8 A)
    (hcomm : matBracket A (cartanSO8 regLam) = matZero) :
    ∃ mu : Fin 4 → Int, A = cartanSO8 mu := by
  let mu : Fin 4 → Int := fun k => -(A ⟨2 * k.val, by omega⟩ ⟨2 * k.val + 1, by omega⟩)
  refine ⟨mu, ?_⟩
  have hmul_r : ∀ i j : Fin 8, matMul A (cartanSO8 regLam) i j =
      if j.val % 2 = 0 then
        A i ⟨2 * (j.val / 2) + 1, by omega⟩ * regLam ⟨j.val / 2, by omega⟩
      else
        -(A i ⟨2 * (j.val / 2), by omega⟩ * regLam ⟨j.val / 2, by omega⟩) := by
    intro i j
    unfold matMul cartanSO8
    by_cases hj0 : j.val % 2 = 0
    · rw [if_pos hj0]
      let k₀ : Fin 8 := ⟨2 * (j.val / 2) + 1, by omega⟩
      rw [finSum_single _ k₀ (fun k hk => by
        by_cases hbk : k.val / 2 = j.val / 2
        · have hk1 : k.val % 2 ≠ 1 := fun hc => hk (Fin.ext (by dsimp [k₀]; omega))
          rw [if_pos hbk, if_neg (by omega), if_neg (by omega), Int.mul_zero]
        · rw [if_neg hbk, Int.mul_zero])]
      have hk_blk : k₀.val / 2 = j.val / 2 := by dsimp [k₀]; omega
      have hk1 : k₀.val % 2 = 1 := by dsimp [k₀]; omega
      have hidx : (⟨k₀.val / 2, by omega⟩ : Fin 4) = ⟨j.val / 2, by omega⟩ := Fin.ext hk_blk
      rw [if_pos hk_blk, if_neg (by omega), if_pos ⟨hk1, hj0⟩, hidx]
    · rw [if_neg hj0]
      have hj1 : j.val % 2 = 1 := by omega
      let k₀ : Fin 8 := ⟨2 * (j.val / 2), by omega⟩
      rw [finSum_single _ k₀ (fun k hk => by
        by_cases hbk : k.val / 2 = j.val / 2
        · have hk0 : k.val % 2 ≠ 0 := fun hc => hk (Fin.ext (by dsimp [k₀]; omega))
          rw [if_pos hbk, if_neg (by omega), if_neg (by omega), Int.mul_zero]
        · rw [if_neg hbk, Int.mul_zero])]
      have hk_blk : k₀.val / 2 = j.val / 2 := by dsimp [k₀]; omega
      have hk0 : k₀.val % 2 = 0 := by dsimp [k₀]; omega
      have hidx : (⟨k₀.val / 2, by omega⟩ : Fin 4) = ⟨j.val / 2, by omega⟩ := Fin.ext hk_blk
      rw [if_pos hk_blk, if_pos ⟨hk0, hj1⟩, hidx]
      exact Int.mul_neg _ _
  have hmul_l : ∀ i j : Fin 8, matMul (cartanSO8 regLam) A i j =
      if i.val % 2 = 0 then
        -(regLam ⟨i.val / 2, by omega⟩ * A ⟨2 * (i.val / 2) + 1, by omega⟩ j)
      else
        regLam ⟨i.val / 2, by omega⟩ * A ⟨2 * (i.val / 2), by omega⟩ j := by
    intro i j
    unfold matMul cartanSO8
    by_cases hi0 : i.val % 2 = 0
    · rw [if_pos hi0]
      let k₀ : Fin 8 := ⟨2 * (i.val / 2) + 1, by omega⟩
      rw [finSum_single _ k₀ (fun k hk => by
        by_cases hbk : i.val / 2 = k.val / 2
        · have hk1 : k.val % 2 ≠ 1 := fun hc => hk (Fin.ext (by dsimp [k₀]; omega))
          rw [if_pos hbk, if_neg (by omega), if_neg (by omega), Int.zero_mul]
        · rw [if_neg hbk, Int.zero_mul])]
      have hk_blk : i.val / 2 = k₀.val / 2 := by dsimp [k₀]; omega
      have hk1 : k₀.val % 2 = 1 := by dsimp [k₀]; omega
      rw [if_pos hk_blk, if_pos ⟨hi0, hk1⟩]
      exact Int.neg_mul _ _
    · rw [if_neg hi0]
      have hi1 : i.val % 2 = 1 := by omega
      let k₀ : Fin 8 := ⟨2 * (i.val / 2), by omega⟩
      rw [finSum_single _ k₀ (fun k hk => by
        by_cases hbk : i.val / 2 = k.val / 2
        · have hk0 : k.val % 2 ≠ 0 := fun hc => hk (Fin.ext (by dsimp [k₀]; omega))
          rw [if_pos hbk, if_neg (by omega), if_neg (by omega), Int.zero_mul]
        · rw [if_neg hbk, Int.zero_mul])]
      have hk_blk : i.val / 2 = k₀.val / 2 := by dsimp [k₀]; omega
      have hk0 : k₀.val % 2 = 0 := by dsimp [k₀]; omega
      rw [if_pos hk_blk, if_neg (by omega), if_pos ⟨hi1, hk0⟩]
  have hblk_zero : ∀ k l : Fin 4, k ≠ l →
      A ⟨2 * k.val, by omega⟩ ⟨2 * l.val, by omega⟩ = 0 ∧
      A ⟨2 * k.val, by omega⟩ ⟨2 * l.val + 1, by omega⟩ = 0 ∧
      A ⟨2 * k.val + 1, by omega⟩ ⟨2 * l.val, by omega⟩ = 0 ∧
      A ⟨2 * k.val + 1, by omega⟩ ⟨2 * l.val + 1, by omega⟩ = 0 := by
    intro k l hkl
    have e00 := congrFun (congrFun hcomm ⟨2 * k.val, by omega⟩) ⟨2 * l.val, by omega⟩
    have e01 := congrFun (congrFun hcomm ⟨2 * k.val, by omega⟩) ⟨2 * l.val + 1, by omega⟩
    have e10 := congrFun (congrFun hcomm ⟨2 * k.val + 1, by omega⟩) ⟨2 * l.val, by omega⟩
    have e11 := congrFun (congrFun hcomm ⟨2 * k.val + 1, by omega⟩) ⟨2 * l.val + 1, by omega⟩
    unfold matBracket matSub matZero at e00 e01 e10 e11
    rw [hmul_r, hmul_l] at e00 e01 e10 e11
    have hk0 : (2 * k.val) % 2 = 0 := by omega
    have hk1 : (2 * k.val + 1) % 2 = 1 := by omega
    have hl0 : (2 * l.val) % 2 = 0 := by omega
    have hl1 : (2 * l.val + 1) % 2 = 1 := by omega
    have hkd0 : (2 * k.val) / 2 = k.val := by omega
    have hkd1 : (2 * k.val + 1) / 2 = k.val := by omega
    have hld0 : (2 * l.val) / 2 = l.val := by omega
    have hld1 : (2 * l.val + 1) / 2 = l.val := by omega
    simp only [hk0, hk1, hl0, hl1, hkd0, hkd1, hld0, hld1, ↓reduceIte] at e00 e01 e10 e11
    have hne10 : ¬ ((1 : Nat) = 0) := by omega
    simp only [hne10, ↓reduceIte] at e00 e01 e10 e11
    have hsq_all : ∀ u v : Fin 4, u ≠ v → regLam u * regLam u ≠ regLam v * regLam v := by decide
    have hsq : regLam k * regLam k ≠ regLam l * regLam l := hsq_all k l hkl
    -- Let a = A_{2k,2l}, b = A_{2k,2l+1}, c = A_{2k+1,2l}, d = A_{2k+1,2l+1}
    -- e00: b * rl + rk * c = 0
    -- e01: -a * rl + rk * d = 0
    -- e10: d * rl - rk * a = 0
    -- e11: -c * rl - rk * b = 0
    have hrk : (⟨k.val, k.isLt⟩ : Fin 4) = k := Fin.ext rfl
    have hrl : (⟨l.val, l.isLt⟩ : Fin 4) = l := Fin.ext rfl
    simp only [hrk, hrl] at e00 e01 e10 e11
    have hlin : ∀ (rk rl x y : Int), rk * rk ≠ rl * rl →
        x * rl - rk * y = 0 → y * rl - rk * x = 0 → x = 0 ∧ y = 0 := by
      intro rk rl x y hneq h1 h2
      have hx : (rk * rk - rl * rl) * x = 0 := by
        have h1' : x * rl = rk * y := by omega
        have h2' : y * rl = rk * x := by omega
        calc
          (rk * rk - rl * rl) * x = rk * (rk * x) - rl * (x * rl) := by
            rw [Int.sub_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_comm rl x]
          _ = rk * (y * rl) - rl * (rk * y) := by rw [← h2', h1']
          _ = 0 := by
            have : rk * (y * rl) = rl * (rk * y) := by
              rw [Int.mul_comm y rl, ← Int.mul_assoc, Int.mul_comm rk rl, Int.mul_assoc]
            omega
      have hnz : rk * rk - rl * rl ≠ 0 := by omega
      have hx0 : x = 0 := (Int.mul_eq_zero.mp hx).resolve_left hnz
      have hy : (rk * rk - rl * rl) * y = 0 := by
        have h1' : x * rl = rk * y := by omega
        have h2' : y * rl = rk * x := by omega
        calc
          (rk * rk - rl * rl) * y = rk * (rk * y) - rl * (y * rl) := by
            rw [Int.sub_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_comm rl y]
          _ = rk * (x * rl) - rl * (rk * x) := by rw [← h1', h2']
          _ = 0 := by
            have : rk * (x * rl) = rl * (rk * x) := by
              rw [Int.mul_comm x rl, ← Int.mul_assoc, Int.mul_comm rk rl, Int.mul_assoc]
            omega
      have hy0 : y = 0 := (Int.mul_eq_zero.mp hy).resolve_left hnz
      exact ⟨hx0, hy0⟩
    have had := hlin (regLam k) (regLam l)
      (A ⟨2 * k.val, by omega⟩ ⟨2 * l.val, by omega⟩)
      (A ⟨2 * k.val + 1, by omega⟩ ⟨2 * l.val + 1, by omega⟩)
      hsq (by omega) (by omega)
    have hbc := hlin (regLam k) (regLam l)
      (A ⟨2 * k.val, by omega⟩ ⟨2 * l.val + 1, by omega⟩)
      (-(A ⟨2 * k.val + 1, by omega⟩ ⟨2 * l.val, by omega⟩))
      hsq (by rw [Int.mul_neg]; omega) (by rw [Int.neg_mul]; omega)
    exact ⟨had.1, hbc.1, by omega, had.2⟩
  funext i j
  unfold cartanSO8
  by_cases hblk : i.val / 2 = j.val / 2
  · rw [if_pos hblk]
    by_cases h01 : i.val % 2 = 0 ∧ j.val % 2 = 1
    · rw [if_pos h01]
      dsimp only [mu]
      have hAij : A i j = A ⟨2 * (i.val / 2), by omega⟩ ⟨2 * (i.val / 2) + 1, by omega⟩ := by
        congr 1 <;> exact Fin.ext (by dsimp; omega)
      rw [hAij]; omega
    · by_cases h10 : i.val % 2 = 1 ∧ j.val % 2 = 0
      · rw [if_neg h01, if_pos h10]
        dsimp only [mu]
        have hAij : A i j = A ⟨2 * (i.val / 2) + 1, by omega⟩ ⟨2 * (i.val / 2), by omega⟩ := by
          congr 1 <;> exact Fin.ext (by dsimp; omega)
        rw [hAij]
        exact isSkew_entry hA ⟨2 * (i.val / 2), by omega⟩ ⟨2 * (i.val / 2) + 1, by omega⟩
      · simp only [h01, h10, ↓reduceIte]
        have heq : i = j := Fin.ext (by omega)
        subst heq
        exact isSkew_diag hA i
  · simp only [hblk, ↓reduceIte]
    have hne : (⟨i.val / 2, by omega⟩ : Fin 4) ≠ ⟨j.val / 2, by omega⟩ :=
      fun h => hblk (congrArg Fin.val h)
    have hz := hblk_zero ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩ hne
    by_cases hi0 : i.val % 2 = 0
    · by_cases hj0 : j.val % 2 = 0
      · have hAij : A i j = A ⟨2 * (i.val / 2), by omega⟩ ⟨2 * (j.val / 2), by omega⟩ := by
          congr 1 <;> exact Fin.ext (by dsimp; omega)
        rw [hAij]; exact hz.1
      · have hAij : A i j = A ⟨2 * (i.val / 2), by omega⟩ ⟨2 * (j.val / 2) + 1, by omega⟩ := by
          congr 1 <;> exact Fin.ext (by dsimp; omega)
        rw [hAij]; exact hz.2.1
    · by_cases hj0 : j.val % 2 = 0
      · have hAij : A i j = A ⟨2 * (i.val / 2) + 1, by omega⟩ ⟨2 * (j.val / 2), by omega⟩ := by
          congr 1 <;> exact Fin.ext (by dsimp; omega)
        rw [hAij]; exact hz.2.2.1
      · have hAij : A i j = A ⟨2 * (i.val / 2) + 1, by omega⟩ ⟨2 * (j.val / 2) + 1, by omega⟩ := by
          congr 1 <;> exact Fin.ext (by dsimp; omega)
        rw [hAij]; exact hz.2.2.2

private theorem centralizer_cartanSO7_inSpin7 {A : Mat 8} (hA : InSpin7 A)
    (hcomm : ∀ t : Fin 3 → Int, matBracket A (spinEmb (cartanSO7 t)) = matZero) :
    ∃ lam : Fin 4 → Int,
      lam ⟨0, by omega⟩ + lam ⟨1, by omega⟩ + lam ⟨2, by omega⟩ + lam ⟨3, by omega⟩ = 0 ∧
      A = cartanSO8 lam := by
  have h2 := hcomm (cartanInvWeights regLam)
  rw [spinEmb_cartanInv regLam regLam_sum] at h2
  have hreg : matBracket A (cartanSO8 regLam) = matZero := by
    funext i j
    have := congrFun (congrFun h2 i) j
    unfold matBracket matSub matZero at this ⊢
    rw [matMul_scale_right, matMul_scale_left] at this
    unfold matScale at this
    omega
  obtain ⟨mu, hmu⟩ := centralizer_regLam hA.1 hreg
  refine ⟨mu, ?_, hmu⟩
  rw [hmu] at hA
  exact (cartanSO8_hyperplane mu).2.mp hA

end OMA.P_mo_208911

/-! ### Section 8: Assembly of `OMA.solution` -/

open OMA.S_mo_208911 OMA.P_mo_208911 in
theorem OMA.solution : type_of% @OMA.S_mo_208911.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun a => ⟨cliffG_skew a, cliffG_sq a⟩
  · exact fun a b hab => cliffG_anticomm a b hab
  · exact fun X Y hX hY => ⟨spinEmb_inSpin7 X, spinEmb_bracket hX hY, spinProj_spinEmb hX⟩
  · exact fun A hA => ⟨spinProj_isSkew A, decomp_so8 hA, inSpin7_iff_eq_spinEmb hA⟩
  · exact fun _ _ hA hB => inSpin7_bracket hA hB
  · exact fun _ _ hA hB => inSU4_bracket hA hB
  · exact fun _ hA => inSU4_imp_inSpin7 hA
  · exact fun _ hX => inSU4_spinEmb_iff hX
  · exact part3_witnesses
  · exact fun t s => ⟨cartanSO7_isSkew t, cartanSO7_comm t s, spinEmb_cartanSO7 t⟩
  · exact fun lam mu =>
      ⟨cartanSO8_inU4 lam, cartanSO8_comm lam mu,
       (cartanSO8_hyperplane lam).1, (cartanSO8_hyperplane lam).2⟩
  · exact fun lam hsum => spinEmb_cartanInv lam hsum
  · exact fun _ hA hc => centralizer_regLam hA (hc regLam)
  · exact fun _ hA hc => centralizer_cartanSO7_inSpin7 hA hc
