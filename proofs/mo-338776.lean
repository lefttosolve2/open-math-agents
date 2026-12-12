import OMAStatements.S_mo_338776

/-!
# Proof of MathOverflow 338776: Automorphism Groups of Projective Bundles on Riemann Surfaces

Zero extra imports beyond `OMAStatements.S_mo_338776`.
-/

namespace OMA.P_mo_338776

open OMA.S_mo_338776

/-! ## Section 1: Elementary Field, Finite Sum, and Matrix Algebra Helpers -/

private theorem field_zero_ne_one {F : Type*} [Field F] : (0 : F) ≠ 1 := by
  intro h01
  obtain ⟨x, y, hxy⟩ := exists_pair_ne F
  have hx : x = 0 := by rw [← mul_one x, ← h01, mul_zero]
  have hy : y = 0 := by rw [← mul_one y, ← h01, mul_zero]
  exact hxy (hx.trans hy.symm)

private theorem field_mul_right_cancel {F : Type*} [Field F] {a b c : F}
    (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have h1 := congrArg (· * c⁻¹) h
  rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hc, mul_one, mul_one] at h1
  exact h1

private theorem field_mul_left_cancel {F : Type*} [Field F] {a b c : F}
    (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  rw [mul_comm a b, mul_comm a c] at h
  exact field_mul_right_cancel ha h

private theorem field_mul_ne_zero {F : Type*} [Field F] {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  exact hb (field_mul_left_cancel ha (h.trans (mul_zero a).symm))

private theorem field_inv_mul_cancel {F : Type*} [Field F] {a : F} (ha : a ≠ 0) :
    a⁻¹ * a = 1 := by
  rw [mul_comm]
  exact mul_inv_cancel₀ ha

private theorem field_mul_eq_zero {F : Type*} [Field F] {a b : F}
    (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · exact Or.inr (field_mul_left_cancel ha (h.trans (mul_zero a).symm))

private theorem field_add_right_cancel {F : Type*} [Field F] {a b c : F}
    (h : a + c = b + c) : a = b := by
  have h1 := congrArg (· + (-c)) h
  rw [add_assoc, add_assoc, add_neg_cancel, add_zero, add_zero] at h1
  exact h1

private theorem field_neg_add {F : Type*} [Field F] (a b : F) : -(a + b) = -a + -b := by
  apply field_add_right_cancel (c := a + b)
  rw [neg_add_cancel, add_assoc (-a), ← add_assoc (-b) a b, add_comm (-b) a,
    add_assoc a (-b) b, neg_add_cancel, add_zero, neg_add_cancel]

private theorem field_neg_eq_zero {F : Type*} [Field F] {a : F} (h : -a = 0) : a = 0 := by
  have h1 := congrArg Neg.neg h
  rw [neg_neg, neg_zero] at h1
  exact h1

private theorem field_sub_eq_zero {F : Type*} [Field F] {a b : F} (h : a - b = 0) : a = b := by
  have h1 := congrArg (· + b) h
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add] at h1
  exact h1

private theorem field_eq_neg_of_add_eq_zero {F : Type*} [Field F] {a b : F}
    (h : a + b = 0) : a = -b := by
  apply field_add_right_cancel (c := b)
  rw [neg_add_cancel]
  exact h

private theorem finSum_congr {F : Type*} [Field F] {m : Nat} {f g : Nat → F}
    (h : ∀ i, i < m → f i = g i) : finSum m f = finSum m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private theorem finSum_eq_zero {F : Type*} [Field F] {m : Nat} {f : Nat → F}
    (h : ∀ i, i < m → f i = 0) : finSum m f = 0 := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k), add_zero]

private theorem finSum_add {F : Type*} [Field F] (m : Nat) (f g : Nat → F) :
    finSum m (fun i => f i + g i) = finSum m f + finSum m g := by
  induction m with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum, ih]
    rw [add_assoc, add_assoc]
    congr 1
    rw [← add_assoc (finSum k g), add_comm (finSum k g) (f k), add_assoc]

private theorem finSum_mul_left {F : Type*} [Field F] (m : Nat) (c : F) (f : Nat → F) :
    c * finSum m f = finSum m (fun i => c * f i) := by
  induction m with
  | zero => simp [finSum]
  | succ k ih => simp only [finSum, mul_add, ih]

private theorem finSum_mul_right {F : Type*} [Field F] (m : Nat) (f : Nat → F) (c : F) :
    finSum m f * c = finSum m (fun i => f i * c) := by
  induction m with
  | zero => simp [finSum]
  | succ k ih => simp only [finSum, add_mul, ih]

private theorem finSum_single {F : Type*} [Field F] {m j : Nat} {f : Nat → F}
    (hj : j < m) (h : ∀ i, i < m → i ≠ j → f i = 0) : finSum m f = f j := by
  induction m with
  | zero => omega
  | succ k ih =>
    simp only [finSum]
    by_cases hjk : j = k
    · subst hjk
      rw [finSum_eq_zero (fun i hi => h i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi)), zero_add]
    · rw [ih (by omega) (fun i hi hne => h i (Nat.lt_succ_of_lt hi) hne),
        h k (Nat.lt_succ_self k) (Ne.symm hjk), add_zero]

private theorem finSum_swap {F : Type*} [Field F] (m n : Nat) (f : Nat → Nat → F) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    symm
    exact finSum_eq_zero (fun _ _ => rfl)
  | succ k ih =>
    simp only [finSum, ih]
    rw [← finSum_add]

private theorem finSum_conj {F : Type*} [Field F] (H : HermitianField F) (m : Nat) (f : Nat → F) :
    H.conj (finSum m f) = finSum m (fun i => H.conj (f i)) := by
  induction m with
  | zero => exact H.conj_zero
  | succ k ih => simp only [finSum, H.conj_add, ih]

private theorem finSum_split {F : Type*} [Field F] (a b : Nat) (f : Nat → F) :
    finSum (a + b) f = finSum a f + finSum b (fun j => f (a + j)) := by
  induction b with
  | zero => simp [finSum]
  | succ k ih =>
    have h : a + (k + 1) = (a + k) + 1 := by omega
    rw [h]
    simp only [finSum, ih, add_assoc]

private theorem finSum_flatten {F : Type*} [Field F] (a n : Nat) (hn : 0 < n) (g : Nat → Nat → F) :
    finSum (a * n) (fun k => g (k / n) (k % n)) = finSum a (fun i => finSum n (fun j => g i j)) := by
  induction a with
  | zero => simp [finSum]
  | succ m ih =>
    rw [Nat.succ_mul, finSum_split, ih]
    simp only [finSum]
    congr 1
    apply finSum_congr; intro j hj
    have hdiv : (m * n + j) / n = m := by
      rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hj, Nat.add_zero]
    have hmod : (m * n + j) % n = j := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    rw [hdiv, hmod]

private theorem finSumFin_congr {F : Type*} [Field F] {n : Nat} {f g : Fin n → F}
    (h : ∀ i, f i = g i) : finSumFin f = finSumFin g := by
  unfold finSumFin
  apply finSum_congr; intro i hi
  rw [dif_pos hi, dif_pos hi, h]

private theorem finSumFin_eq_zero {F : Type*} [Field F] {n : Nat} {f : Fin n → F}
    (h : ∀ i, f i = 0) : finSumFin f = 0 := by
  unfold finSumFin
  apply finSum_eq_zero; intro i hi
  rw [dif_pos hi, h]

private theorem finSumFin_add {F : Type*} [Field F] {n : Nat} (f g : Fin n → F) :
    finSumFin (fun i => f i + g i) = finSumFin f + finSumFin g := by
  unfold finSumFin
  rw [← finSum_add]
  apply finSum_congr; intro i hi
  rw [dif_pos hi, dif_pos hi, dif_pos hi]

private theorem finSumFin_mul_left {F : Type*} [Field F] {n : Nat} (c : F) (f : Fin n → F) :
    c * finSumFin f = finSumFin (fun i => c * f i) := by
  unfold finSumFin
  rw [finSum_mul_left]
  apply finSum_congr; intro i hi
  rw [dif_pos hi, dif_pos hi]

private theorem finSumFin_mul_right {F : Type*} [Field F] {n : Nat} (f : Fin n → F) (c : F) :
    finSumFin f * c = finSumFin (fun i => f i * c) := by
  unfold finSumFin
  rw [finSum_mul_right]
  apply finSum_congr; intro i hi
  rw [dif_pos hi, dif_pos hi]

private theorem finSumFin_single {F : Type*} [Field F] {n : Nat} (j : Fin n) {f : Fin n → F}
    (h : ∀ i : Fin n, i ≠ j → f i = 0) : finSumFin f = f j := by
  unfold finSumFin
  rw [finSum_single (j := j.val) j.isLt (fun i hi hne => by
    rw [dif_pos hi]
    exact h ⟨i, hi⟩ (fun heq => hne (congrArg Fin.val heq)))]
  rw [dif_pos j.isLt]

private theorem finSumFin_swap {F : Type*} [Field F] {n : Nat} (f : Fin n → Fin n → F) :
    finSumFin (fun i => finSumFin (fun j => f i j)) =
    finSumFin (fun j => finSumFin (fun i => f i j)) := by
  unfold finSumFin
  have h1 : finSum n (fun i => if h : i < n then
      finSum n (fun j => if h' : j < n then f ⟨i, h⟩ ⟨j, h'⟩ else 0) else 0) =
      finSum n (fun i => finSum n (fun j =>
        if h : i < n then if h' : j < n then f ⟨i, h⟩ ⟨j, h'⟩ else 0 else 0)) := by
    apply finSum_congr; intro i hi
    rw [dif_pos hi]
    apply finSum_congr; intro j hj
    simp only [dif_pos hi, dif_pos hj]
  have h2 : finSum n (fun j => if h' : j < n then
      finSum n (fun i => if h : i < n then f ⟨i, h⟩ ⟨j, h'⟩ else 0) else 0) =
      finSum n (fun j => finSum n (fun i =>
        if h : i < n then if h' : j < n then f ⟨i, h⟩ ⟨j, h'⟩ else 0 else 0)) := by
    apply finSum_congr; intro j hj
    rw [dif_pos hj]
    apply finSum_congr; intro i hi
    simp only [dif_pos hi, dif_pos hj]
  rw [h1, h2, finSum_swap]

private theorem finSumFin_conj {F : Type*} [Field F] (H : HermitianField F) {n : Nat}
    (f : Fin n → F) : H.conj (finSumFin f) = finSumFin (fun i => H.conj (f i)) := by
  unfold finSumFin
  rw [finSum_conj]
  apply finSum_congr; intro i hi
  rw [dif_pos hi, dif_pos hi]

private theorem matMul_assoc {F : Type*} [Field F] {n : Nat} (A B C : Mat F n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  change finSumFin (fun k => finSumFin (fun l => A i l * B l k) * C k j) =
    finSumFin (fun l => A i l * finSumFin (fun k => B l k * C k j))
  have h1 : finSumFin (fun k => finSumFin (fun l => A i l * B l k) * C k j) =
      finSumFin (fun k => finSumFin (fun l => A i l * (B l k * C k j))) := by
    apply finSumFin_congr; intro k
    rw [finSumFin_mul_right]
    apply finSumFin_congr; intro l; exact mul_assoc _ _ _
  rw [h1, finSumFin_swap]
  apply finSumFin_congr; intro l
  rw [finSumFin_mul_left]

private theorem matMul_id_left {F : Type*} [Field F] {n : Nat} (A : Mat F n) :
    matMul matId A = A := by
  funext i j
  change finSumFin (fun k => (if i = k then (1 : F) else 0) * A k j) = A i j
  rw [finSumFin_single i (fun k hne => by rw [if_neg (Ne.symm hne), zero_mul])]
  simp

private theorem matMul_id_right {F : Type*} [Field F] {n : Nat} (A : Mat F n) :
    matMul A matId = A := by
  funext i j
  change finSumFin (fun k => A i k * (if k = j then (1 : F) else 0)) = A i j
  rw [finSumFin_single j (fun k hne => by rw [if_neg hne, mul_zero])]
  simp

private theorem matSmul_mul_left {F : Type*} [Field F] {n : Nat} (c : F) (A B : Mat F n) :
    matMul (matSmul c A) B = matSmul c (matMul A B) := by
  funext i j
  change finSumFin (fun k => (c * A i k) * B k j) = c * finSumFin (fun k => A i k * B k j)
  rw [finSumFin_mul_left]
  apply finSumFin_congr; intro k; exact mul_assoc _ _ _

private theorem matSmul_mul_right {F : Type*} [Field F] {n : Nat} (c : F) (A B : Mat F n) :
    matMul A (matSmul c B) = matSmul c (matMul A B) := by
  funext i j
  change finSumFin (fun k => A i k * (c * B k j)) = c * finSumFin (fun k => A i k * B k j)
  rw [finSumFin_mul_left]
  apply finSumFin_congr; intro k
  rw [← mul_assoc, mul_comm (A i k) c, mul_assoc]

private theorem matSmul_smul {F : Type*} [Field F] {n : Nat} (c d : F) (A : Mat F n) :
    matSmul c (matSmul d A) = matSmul (c * d) A := by
  funext i j; exact (mul_assoc c d (A i j)).symm

private theorem matSmul_one {F : Type*} [Field F] {n : Nat} (A : Mat F n) :
    matSmul (1 : F) A = A := by
  funext i j; exact one_mul (A i j)

private theorem matVecMul_zero {F : Type*} [Field F] {n : Nat} (A : Mat F n) :
    matVecMul A (fun _ => 0) = fun _ => 0 := by
  funext i
  exact finSumFin_eq_zero (fun _ => mul_zero _)

private theorem matVecMul_add {F : Type*} [Field F] {n : Nat} (A : Mat F n) (u v : Vec F n) :
    matVecMul A (fun i => u i + v i) = fun i => matVecMul A u i + matVecMul A v i := by
  funext i
  change finSumFin (fun j => A i j * (u j + v j)) =
    finSumFin (fun j => A i j * u j) + finSumFin (fun j => A i j * v j)
  rw [← finSumFin_add]
  apply finSumFin_congr; intro j; exact mul_add _ _ _

private theorem matVecMul_smul {F : Type*} [Field F] {n : Nat} (A : Mat F n) (c : F) (v : Vec F n) :
    matVecMul A (fun i => c * v i) = fun i => c * matVecMul A v i := by
  funext i
  change finSumFin (fun j => A i j * (c * v j)) = c * finSumFin (fun j => A i j * v j)
  rw [finSumFin_mul_left]
  apply finSumFin_congr; intro j
  rw [← mul_assoc, mul_comm (A i j) c, mul_assoc]

private theorem matVecMul_mul {F : Type*} [Field F] {n : Nat} (A B : Mat F n) (v : Vec F n) :
    matVecMul (matMul A B) v = matVecMul A (matVecMul B v) := by
  funext i
  change finSumFin (fun j => finSumFin (fun k => A i k * B k j) * v j) =
    finSumFin (fun k => A i k * finSumFin (fun j => B k j * v j))
  have h1 : finSumFin (fun j => finSumFin (fun k => A i k * B k j) * v j) =
      finSumFin (fun j => finSumFin (fun k => A i k * (B k j * v j))) := by
    apply finSumFin_congr; intro j
    rw [finSumFin_mul_right]
    apply finSumFin_congr; intro k; exact mul_assoc _ _ _
  rw [h1, finSumFin_swap]
  apply finSumFin_congr; intro k
  rw [finSumFin_mul_left]

private theorem matConjTranspose_mul {F : Type*} [Field F] (H : HermitianField F) {n : Nat}
    (A B : Mat F n) :
    matConjTranspose H (matMul A B) = matMul (matConjTranspose H B) (matConjTranspose H A) := by
  funext i j
  change H.conj (finSumFin (fun k => A j k * B k i)) =
    finSumFin (fun k => H.conj (B k i) * H.conj (A j k))
  rw [finSumFin_conj]
  apply finSumFin_congr; intro k
  rw [H.conj_mul, mul_comm]

private theorem matConjTranspose_smul {F : Type*} [Field F] (H : HermitianField F) {n : Nat}
    (c : F) (A : Mat F n) :
    matConjTranspose H (matSmul c A) = matSmul (H.conj c) (matConjTranspose H A) := by
  funext i j; exact H.conj_mul c (A j i)

private theorem matConjTranspose_id {F : Type*} [Field F] (H : HermitianField F) {n : Nat} :
    matConjTranspose H (matId (F := F) (n := n)) = matId := by
  funext i j
  change H.conj (if j = i then (1 : F) else 0) = if i = j then 1 else 0
  by_cases h : i = j
  · subst h; simp [H.conj_one]
  · rw [if_neg h, if_neg (Ne.symm h), H.conj_zero]

private theorem matConjTranspose_conjTranspose {F : Type*} [Field F] (H : HermitianField F)
    {n : Nat} (A : Mat F n) :
    matConjTranspose H (matConjTranspose H A) = A := by
  funext i j; exact H.conj_conj (A i j)

private def matTrace {F : Type*} [Field F] {n : Nat} (A : Mat F n) : F :=
  finSumFin (fun i => A i i)

private theorem matTrace_mul_comm {F : Type*} [Field F] {n : Nat} (A B : Mat F n) :
    matTrace (matMul A B) = matTrace (matMul B A) := by
  unfold matTrace matMul
  rw [finSumFin_swap]
  apply finSumFin_congr; intro j
  apply finSumFin_congr; intro i
  exact mul_comm _ _

private theorem matTrace_smul {F : Type*} [Field F] {n : Nat} (c : F) (A : Mat F n) :
    matTrace (matSmul c A) = c * matTrace A := by
  unfold matTrace matSmul
  rw [finSumFin_mul_left]

private theorem matTrace_conjTranspose_mul_ne_zero {F : Type*} [Field F] (H : HermitianField F)
    {n : Nat} (hn : 1 ≤ n) {A : Mat F n} (hinv : IsInvertible A) :
    matTrace (matMul (matConjTranspose H A) A) ≠ 0 := by
  intro hzero
  let g : Nat → Nat → F := fun i j =>
    if hi : i < n then if hj : j < n then A ⟨j, hj⟩ ⟨i, hi⟩ else 0 else 0
  have hflat : finSum (n * n) (fun k => H.conj (g (k / n) (k % n)) * g (k / n) (k % n)) = 0 := by
    rw [finSum_flatten n n (by omega) (fun i j => H.conj (g i j) * g i j)]
    refine Eq.trans ?_ hzero
    unfold matTrace matMul matConjTranspose finSumFin
    apply finSum_congr; intro i hi
    rw [dif_pos hi]
    apply finSum_congr; intro j hj
    rw [dif_pos hj]
    simp only [g, dif_pos hi, dif_pos hj]
  have hA0 : ∀ i j : Fin n, A i j = 0 := by
    intro i j
    have hk : j.val * n + i.val < n * n := by
      have : (j.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
      rw [Nat.succ_mul] at this
      omega
    have hcell := H.sum_norm_sq_eq_zero (n * n)
      (fun k => g (k / n) (k % n)) hflat (j.val * n + i.val) hk
    have hdiv : (j.val * n + i.val) / n = j.val := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt i.isLt, Nat.add_zero]
    have hmod : (j.val * n + i.val) % n = i.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
    rw [hdiv, hmod] at hcell
    simpa [g, dif_pos j.isLt, dif_pos i.isLt] using hcell
  obtain ⟨B, hAB, _⟩ := hinv
  let i0 : Fin n := ⟨0, by omega⟩
  have h1 : matMul A B i0 i0 = matId i0 i0 := congrArg (fun M => M i0 i0) hAB
  have h0 : matMul A B i0 i0 = 0 := finSumFin_eq_zero (fun k => by rw [hA0 i0 k, zero_mul])
  rw [h0] at h1
  change (0 : F) = (if i0 = i0 then 1 else 0) at h1
  rw [if_pos rfl] at h1
  exact field_zero_ne_one h1

/-! ## Section 2: Schur's Lemma, Part 1 (`Aut_X^h = Aut_X^u`), and Part 2 (Abelianness) -/

private theorem schur_commutant {F I : Type} [Field F] {H : HermitianField F} {n : Nat}
    (heig : HasEigenvalue F n) {ρ : UnitaryRep H I n} (hirr : IsIrreducible ρ)
    {M : Mat F n} (hcomm : ∀ γ : I, matMul M (ρ.rep γ) = matMul (ρ.rep γ) M) :
    ∃ lam : F, M = matSmul lam matId := by
  obtain ⟨lam, v, ⟨i0, hi0⟩, hv⟩ := heig M
  let W : Vec F n → Prop := fun w => matVecMul M w = fun i => lam * w i
  have hW : IsInvariantSubspace ρ W := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change matVecMul M (fun _ => 0) = fun _ => lam * 0
      rw [matVecMul_zero]; funext _; exact (mul_zero lam).symm
    · intro u w hu hw
      change matVecMul M (fun i => u i + w i) = fun i => lam * (u i + w i)
      rw [matVecMul_add, hu, hw]; funext i; exact (mul_add lam (u i) (w i)).symm
    · intro c w hw
      change matVecMul M (fun i => c * w i) = fun i => lam * (c * w i)
      rw [matVecMul_smul, hw]; funext i
      rw [← mul_assoc, mul_comm c lam, mul_assoc]
    · intro γ w hw
      change matVecMul M (matVecMul (ρ.rep γ) w) = fun i => lam * matVecMul (ρ.rep γ) w i
      rw [← matVecMul_mul, hcomm γ, matVecMul_mul, hw, matVecMul_smul]
  rcases hirr W hW with hzero | hall
  · exact absurd (hzero v hv i0) hi0
  · refine ⟨lam, ?_⟩
    funext i j
    let ej : Vec F n := fun k => if k = j then 1 else 0
    have hej := congrArg (fun u => u i) (hall ej)
    have hlhs : matVecMul M ej i = M i j := by
      change finSumFin (fun k => M i k * (if k = j then (1 : F) else 0)) = M i j
      rw [finSumFin_single j (fun k hne => by rw [if_neg hne, mul_zero])]
      simp
    rw [hlhs] at hej
    exact hej

private theorem multiplier_unit_modulus {F : Type} [Field F] {H : HermitianField F} {n : Nat}
    (hn : 1 ≤ n) {A U : Mat F n} (hinv : IsInvertible A) (hU : IsUnitary H U)
    {χ : F} (hrel : matMul A U = matSmul χ (matMul U A)) :
    H.conj χ * χ = 1 := by
  have htr1 : matTrace (matMul (matConjTranspose H (matMul A U)) (matMul A U)) =
      matTrace (matMul (matConjTranspose H A) A) := by
    rw [matConjTranspose_mul, matMul_assoc, ← matMul_assoc (matConjTranspose H A),
      matTrace_mul_comm (matConjTranspose H U), matMul_assoc, hU.2, matMul_id_right]
  have htr2 : matTrace (matMul (matConjTranspose H (matMul A U)) (matMul A U)) =
      (H.conj χ * χ) * matTrace (matMul (matConjTranspose H A) A) := by
    rw [hrel, matConjTranspose_smul, matSmul_mul_left, matSmul_mul_right, matSmul_smul,
      matTrace_smul, matConjTranspose_mul, matMul_assoc,
      ← matMul_assoc (matConjTranspose H U), hU.1, matMul_id_left]
  have hne : matTrace (matMul (matConjTranspose H A) A) ≠ 0 :=
    matTrace_conjTranspose_mul_ne_zero H hn hinv
  have heq : (H.conj χ * χ) * matTrace (matMul (matConjTranspose H A) A) =
      1 * matTrace (matMul (matConjTranspose H A) A) := by
    rw [← htr2, htr1, one_mul]
  exact field_mul_right_cancel hne heq

private theorem part1_main (F I : Type) [Field F] (H : HermitianField F) (n : Nat)
    (hn : 1 ≤ n) (heig : HasEigenvalue F n)
    (ρ : UnitaryRep H I n) (hirr : IsIrreducible ρ)
    (A : Mat F n) (hA : IsProjCentralizer ρ A) :
    IsUnitaryProj H A ∧
    (∀ (γ : I) (χ : F), matMul A (ρ.rep γ) = matSmul χ (matMul (ρ.rep γ) A) →
      H.conj χ * χ = 1) := by
  have hunit : ∀ (γ : I) (χ : F), matMul A (ρ.rep γ) = matSmul χ (matMul (ρ.rep γ) A) →
      H.conj χ * χ = 1 := fun γ χ hrel =>
    multiplier_unit_modulus hn hA.1 (ρ.unitary γ) hrel
  refine ⟨?_, hunit⟩
  have hcomm : ∀ γ : I,
      matMul (matMul (matConjTranspose H A) A) (ρ.rep γ) =
      matMul (ρ.rep γ) (matMul (matConjTranspose H A) A) := by
    intro γ
    obtain ⟨χ, hχ⟩ := hA.2 γ
    have hnorm : H.conj χ * χ = 1 := hunit γ χ hχ
    have h1 : matMul (matConjTranspose H (matMul A (ρ.rep γ))) (matMul A (ρ.rep γ)) =
        matMul (matConjTranspose H A) A := by
      rw [hχ, matConjTranspose_smul, matSmul_mul_left, matSmul_mul_right, matSmul_smul,
        hnorm, matSmul_one, matConjTranspose_mul, matMul_assoc,
        ← matMul_assoc (matConjTranspose H (ρ.rep γ)), (ρ.unitary γ).1, matMul_id_left]
    rw [matConjTranspose_mul, matMul_assoc, ← matMul_assoc (matConjTranspose H A)] at h1
    have h2 := congrArg (matMul (ρ.rep γ)) h1
    rw [← matMul_assoc, (ρ.unitary γ).2, matMul_id_left] at h2
    exact h2
  obtain ⟨lam, hlam⟩ := schur_commutant heig hirr hcomm
  have hlam_ne : lam ≠ 0 := by
    intro h0
    have htr : matTrace (matMul (matConjTranspose H A) A) = 0 := by
      rw [hlam, h0, matTrace_smul, zero_mul]
    exact matTrace_conjTranspose_mul_ne_zero H hn hA.1 htr
  have hlam_real : H.conj lam = lam := by
    have hct : matConjTranspose H (matMul (matConjTranspose H A) A) =
        matMul (matConjTranspose H A) A := by
      rw [matConjTranspose_mul, matConjTranspose_conjTranspose]
    rw [hlam, matConjTranspose_smul, matConjTranspose_id] at hct
    let i0 : Fin n := ⟨0, by omega⟩
    have h0 := congrArg (fun M => M i0 i0) hct
    simpa [matSmul, matId] using h0
  exact ⟨lam, hlam_ne, hlam_real, hlam⟩

private theorem part2_main (F I : Type) [Field F] (H : HermitianField F) (n : Nat)
    (hn : 1 ≤ n) (heig : HasEigenvalue F n)
    (ρ : UnitaryRep H I n) (hirr : IsIrreducible ρ) :
    (∀ (A : Mat F n), IsInvertible A →
      ∀ (γ : I) (χ₁ χ₂ : F),
        matMul A (ρ.rep γ) = matSmul χ₁ (matMul (ρ.rep γ) A) →
        matMul A (ρ.rep γ) = matSmul χ₂ (matMul (ρ.rep γ) A) → χ₁ = χ₂) ∧
    (∀ (A B : Mat F n), IsProjCentralizer ρ A → IsProjCentralizer ρ B →
      (∀ (γ : I) (χ : F),
        matMul A (ρ.rep γ) = matSmul χ (matMul (ρ.rep γ) A) →
        matMul B (ρ.rep γ) = matSmul χ (matMul (ρ.rep γ) B)) →
      ProjEq A B) ∧
    (∀ (A B : Mat F n), IsProjCentralizer ρ A → IsProjCentralizer ρ B →
      ProjEq (matMul A B) (matMul B A)) := by
  have huniq : ∀ (A : Mat F n), IsInvertible A →
      ∀ (γ : I) (χ₁ χ₂ : F),
        matMul A (ρ.rep γ) = matSmul χ₁ (matMul (ρ.rep γ) A) →
        matMul A (ρ.rep γ) = matSmul χ₂ (matMul (ρ.rep γ) A) → χ₁ = χ₂ := by
    intro A ⟨Ainv, hAA, _⟩ γ χ₁ χ₂ h1 h2
    have heq : matSmul χ₁ (matMul (ρ.rep γ) A) = matSmul χ₂ (matMul (ρ.rep γ) A) :=
      h1.symm.trans h2
    have h3 := congrArg (fun M => matMul (matConjTranspose H (ρ.rep γ)) (matMul M Ainv)) heq
    simp only [matSmul_mul_left, matSmul_mul_right, matMul_assoc, hAA, matMul_id_right] at h3
    rw [(ρ.unitary γ).1] at h3
    let i0 : Fin n := ⟨0, by omega⟩
    have h0 := congrArg (fun M => M i0 i0) h3
    simpa [matSmul, matId] using h0
  have hinj : ∀ (A B : Mat F n), IsProjCentralizer ρ A → IsProjCentralizer ρ B →
      (∀ (γ : I) (χ : F),
        matMul A (ρ.rep γ) = matSmul χ (matMul (ρ.rep γ) A) →
        matMul B (ρ.rep γ) = matSmul χ (matMul (ρ.rep γ) B)) →
      ProjEq A B := by
    intro A B hA hB hsame
    obtain ⟨Ainv, hAA, hAinvA⟩ := hA.1
    have hcomm : ∀ γ : I,
        matMul (matMul Ainv B) (ρ.rep γ) = matMul (ρ.rep γ) (matMul Ainv B) := by
      intro γ
      obtain ⟨χ, hχA⟩ := hA.2 γ
      have hχB := hsame γ χ hχA
      have hL : matMul (matMul Ainv B) (ρ.rep γ) = matSmul χ (matMul (matMul Ainv (ρ.rep γ)) B) := by
        rw [matMul_assoc, hχB, matSmul_mul_right, ← matMul_assoc]
      have hR : matMul (ρ.rep γ) (matMul Ainv B) = matSmul χ (matMul (matMul Ainv (ρ.rep γ)) B) := by
        have hstep : matMul (matMul Ainv (matMul A (ρ.rep γ))) (matMul Ainv B) =
            matMul (ρ.rep γ) (matMul Ainv B) := by
          rw [← matMul_assoc Ainv A, hAinvA, matMul_id_left]
        rw [← hstep, hχA, matSmul_mul_right, matSmul_mul_left]
        congr 1
        rw [matMul_assoc Ainv (matMul (ρ.rep γ) A) (matMul Ainv B),
          matMul_assoc (ρ.rep γ) A (matMul Ainv B),
          ← matMul_assoc A Ainv B, hAA, matMul_id_left, ← matMul_assoc]
      exact hL.trans hR.symm
    obtain ⟨c, hc⟩ := schur_commutant heig hirr hcomm
    have hBeq : B = matSmul c A := by
      have h1 := congrArg (matMul A) hc
      rw [← matMul_assoc, hAA, matMul_id_left, matSmul_mul_right, matMul_id_right] at h1
      exact h1
    have hc_ne : c ≠ 0 := by
      intro h0
      obtain ⟨Binv, hBB, _⟩ := hB.1
      rw [hBeq, h0, matSmul_mul_left] at hBB
      let i0 : Fin n := ⟨0, by omega⟩
      have hi := congrArg (fun M => M i0 i0) hBB
      simp [matSmul, matId] at hi
      exact field_zero_ne_one hi
    exact ⟨c, hc_ne, hBeq⟩
  refine ⟨huniq, hinj, ?_⟩
  intro A B hA hB
  obtain ⟨Ainv, hAA, hAinvA⟩ := hA.1
  obtain ⟨Binv, hBB, hBinvB⟩ := hB.1
  have hAB_inv : IsInvertible (matMul A B) := by
    refine ⟨matMul Binv Ainv, ?_, ?_⟩
    · rw [matMul_assoc, ← matMul_assoc B, hBB, matMul_id_left, hAA]
    · rw [matMul_assoc, ← matMul_assoc Ainv, hAinvA, matMul_id_left, hBinvB]
  have hBA_inv : IsInvertible (matMul B A) := by
    refine ⟨matMul Ainv Binv, ?_, ?_⟩
    · rw [matMul_assoc, ← matMul_assoc A, hAA, matMul_id_left, hBB]
    · rw [matMul_assoc, ← matMul_assoc Binv, hBinvB, matMul_id_left, hAinvA]
  have hAB_pc : IsProjCentralizer ρ (matMul A B) := by
    refine ⟨hAB_inv, fun γ => ?_⟩
    obtain ⟨χA, hχA⟩ := hA.2 γ
    obtain ⟨χB, hχB⟩ := hB.2 γ
    refine ⟨χA * χB, ?_⟩
    rw [matMul_assoc, hχB, matSmul_mul_right, ← matMul_assoc, hχA,
      matSmul_mul_left, matSmul_smul, matMul_assoc, mul_comm χB χA]
  have hBA_pc : IsProjCentralizer ρ (matMul B A) := by
    refine ⟨hBA_inv, fun γ => ?_⟩
    obtain ⟨χA, hχA⟩ := hA.2 γ
    obtain ⟨χB, hχB⟩ := hB.2 γ
    refine ⟨χB * χA, ?_⟩
    rw [matMul_assoc, hχA, matSmul_mul_right, ← matMul_assoc, hχB,
      matSmul_mul_left, matSmul_smul, matMul_assoc, mul_comm χA χB]
  apply hinj (matMul A B) (matMul B A) hAB_pc hBA_pc
  intro γ χ hχAB
  obtain ⟨χA, hχA⟩ := hA.2 γ
  obtain ⟨χB, hχB⟩ := hB.2 γ
  have h1 : matMul (matMul A B) (ρ.rep γ) = matSmul (χA * χB) (matMul (ρ.rep γ) (matMul A B)) := by
    rw [matMul_assoc, hχB, matSmul_mul_right, ← matMul_assoc, hχA,
      matSmul_mul_left, matSmul_smul, matMul_assoc, mul_comm χB χA]
  have h2 : matMul (matMul B A) (ρ.rep γ) = matSmul (χA * χB) (matMul (ρ.rep γ) (matMul B A)) := by
    rw [matMul_assoc, hχA, matSmul_mul_right, ← matMul_assoc, hχB,
      matSmul_mul_left, matSmul_smul, matMul_assoc]
  have hχeq : χ = χA * χB := huniq (matMul A B) hAB_inv γ χ (χA * χB) hχAB h1
  rw [hχeq]
  exact h2

/-! ## Section 3: Concrete Hermitian Field `Q(i)` (`QGauss`) -/

private structure QGauss where
  re : Rat
  im : Rat
  deriving DecidableEq

private theorem qgauss_ext {a b : QGauss} (h1 : a.re = b.re) (h2 : a.im = b.im) : a = b := by
  cases a; cases b; congr

private def qgNormSq (a : QGauss) : Rat := a.re * a.re + a.im * a.im

private theorem rat_mul_ne_zero {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  have h1 := congrArg (· * b⁻¹) h
  rw [Rat.mul_assoc, Rat.mul_inv_cancel b hb, Rat.mul_one, Rat.zero_mul] at h1
  exact ha h1

private theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  cases @Rat.le_total 0 x with
  | inl h => exact Rat.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -x := by
      have h1 := (@Rat.add_le_add_right x 0 (-x)).2 h
      rw [Rat.add_neg_cancel, Rat.zero_add] at h1
      exact h1
    have hsq : (-x) * (-x) = x * x := by
      rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
    rw [← hsq]
    exact Rat.mul_nonneg hneg hneg

private theorem qgNormSq_nonneg (a : QGauss) : 0 ≤ qgNormSq a :=
  Rat.add_nonneg (rat_sq_nonneg a.re) (rat_sq_nonneg a.im)

private theorem rat_add_eq_zero_of_nonneg {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y = 0) :
    x = 0 ∧ y = 0 := by
  have hx0 : x ≤ 0 := by
    have h1 := (@Rat.add_le_add_left 0 y x).2 hy
    rw [Rat.add_zero, h] at h1
    exact h1
  have hx_eq : x = 0 := Rat.le_antisymm hx0 hx
  rw [hx_eq, Rat.zero_add] at h
  exact ⟨hx_eq, h⟩

private theorem qgNormSq_eq_zero {a : QGauss} (h : qgNormSq a = 0) : a = ⟨0, 0⟩ := by
  have ⟨h1, h2⟩ := rat_add_eq_zero_of_nonneg (rat_sq_nonneg a.re) (rat_sq_nonneg a.im) h
  have hre : a.re = 0 := by
    by_cases hr : a.re = 0
    · exact hr
    · exact absurd h1 (rat_mul_ne_zero hr hr)
  have him : a.im = 0 := by
    by_cases hi : a.im = 0
    · exact hi
    · exact absurd h2 (rat_mul_ne_zero hi hi)
  exact qgauss_ext hre him

private def qgAdd (a b : QGauss) : QGauss := ⟨a.re + b.re, a.im + b.im⟩
private def qgNeg (a : QGauss) : QGauss := ⟨-a.re, -a.im⟩
private def qgMul (a b : QGauss) : QGauss :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
private def qgInv (a : QGauss) : QGauss :=
  if a = ⟨0, 0⟩ then ⟨0, 0⟩ else ⟨a.re / qgNormSq a, -(a.im / qgNormSq a)⟩

private instance : Zero QGauss := ⟨⟨0, 0⟩⟩
private instance : One QGauss := ⟨⟨1, 0⟩⟩
private instance : Add QGauss := ⟨qgAdd⟩
private instance : Neg QGauss := ⟨qgNeg⟩
private instance : Mul QGauss := ⟨qgMul⟩
private instance : Inv QGauss := ⟨qgInv⟩

private theorem rat_add4_swap (w x y z : Rat) : (w + x) + (y + z) = (w + y) + (x + z) := by
  rw [Rat.add_assoc, Rat.add_assoc]
  congr 1
  rw [← Rat.add_assoc x y z, Rat.add_comm x y, Rat.add_assoc]

private theorem rat_ring_mul_assoc_re (a b c d e f : Rat) :
    (a * b - c * d) * e - (a * d + c * b) * f =
    a * (b * e - d * f) - c * (b * f + d * e) := by
  simp only [Rat.sub_eq_add_neg, Rat.add_mul, Rat.mul_add, Rat.neg_mul, Rat.mul_neg,
    Rat.neg_add, Rat.mul_assoc]
  exact rat_add4_swap (a * (b * e)) (-(c * (d * e))) (-(a * (d * f))) (-(c * (b * f))) |>.trans
    (by congr 1; exact Rat.add_comm _ _)

private theorem rat_ring_mul_assoc_im (a b c d e f : Rat) :
    (a * b - c * d) * f + (a * d + c * b) * e =
    a * (b * f + d * e) + c * (b * e - d * f) := by
  simp only [Rat.sub_eq_add_neg, Rat.add_mul, Rat.mul_add, Rat.neg_mul, Rat.mul_neg,
    Rat.mul_assoc]
  exact rat_add4_swap (a * (b * f)) (-(c * (d * f))) (a * (d * e)) (c * (b * e)) |>.trans
    (by congr 1; exact Rat.add_comm _ _)

private instance instFieldQGauss : Field QGauss where
  add := qgAdd
  add_assoc a b c := qgauss_ext (Rat.add_assoc _ _ _) (Rat.add_assoc _ _ _)
  zero := ⟨0, 0⟩
  zero_add a := qgauss_ext (Rat.zero_add _) (Rat.zero_add _)
  add_zero a := qgauss_ext (Rat.add_zero _) (Rat.add_zero _)
  nsmul := nsmulRec
  add_comm a b := qgauss_ext (Rat.add_comm _ _) (Rat.add_comm _ _)
  neg := qgNeg
  zsmul := zsmulRec
  neg_add_cancel a := qgauss_ext (Rat.neg_add_cancel _) (Rat.neg_add_cancel _)
  mul := qgMul
  left_distrib a b c := by
    apply qgauss_ext
    · change a.re * (b.re + c.re) - a.im * (b.im + c.im) =
        (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im)
      simp only [Rat.sub_eq_add_neg, Rat.mul_add, Rat.neg_add]
      exact rat_add4_swap _ _ _ _
    · change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
        (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re)
      simp only [Rat.mul_add]
      exact rat_add4_swap _ _ _ _
  right_distrib a b c := by
    apply qgauss_ext
    · change (a.re + b.re) * c.re - (a.im + b.im) * c.im =
        (a.re * c.re - a.im * c.im) + (b.re * c.re - b.im * c.im)
      simp only [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_add]
      exact rat_add4_swap _ _ _ _
    · change (a.re + b.re) * c.im + (a.im + b.im) * c.re =
        (a.re * c.im + a.im * c.re) + (b.re * c.im + b.im * c.re)
      simp only [Rat.add_mul]
      exact rat_add4_swap _ _ _ _
  zero_mul a := qgauss_ext
    (by change (0 : Rat) * a.re - 0 * a.im = 0
        rw [Rat.zero_mul, Rat.zero_mul, Rat.sub_eq_add_neg, Rat.add_neg_cancel])
    (by change (0 : Rat) * a.im + 0 * a.re = 0
        rw [Rat.zero_mul, Rat.zero_mul, Rat.add_zero])
  mul_zero a := qgauss_ext
    (by change a.re * 0 - a.im * 0 = 0
        rw [Rat.mul_zero, Rat.mul_zero, Rat.sub_eq_add_neg, Rat.add_neg_cancel])
    (by change a.re * 0 + a.im * 0 = 0
        rw [Rat.mul_zero, Rat.mul_zero, Rat.add_zero])
  mul_assoc a b c := qgauss_ext
    (rat_ring_mul_assoc_re a.re b.re a.im b.im c.re c.im)
    (rat_ring_mul_assoc_im a.re b.re a.im b.im c.re c.im)
  one := ⟨1, 0⟩
  one_mul a := qgauss_ext
    (by change 1 * a.re - 0 * a.im = a.re
        rw [Rat.one_mul, Rat.zero_mul, Rat.sub_eq_add_neg]
        have h0 : -(0 : Rat) = 0 := by grind
        rw [h0, Rat.add_zero])
    (by change 1 * a.im + 0 * a.re = a.im
        rw [Rat.one_mul, Rat.zero_mul, Rat.add_zero])
  mul_one a := qgauss_ext
    (by change a.re * 1 - a.im * 0 = a.re
        rw [Rat.mul_one, Rat.mul_zero, Rat.sub_eq_add_neg]
        have h0 : -(0 : Rat) = 0 := by grind
        rw [h0, Rat.add_zero])
    (by change a.re * 0 + a.im * 1 = a.im
        rw [Rat.mul_zero, Rat.mul_one, Rat.zero_add])
  mul_comm a b := qgauss_ext
    (by change a.re * b.re - a.im * b.im = b.re * a.re - b.im * a.im
        rw [Rat.mul_comm a.re b.re, Rat.mul_comm a.im b.im])
    (by change a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re
        rw [Rat.mul_comm a.re b.im, Rat.mul_comm a.im b.re, Rat.add_comm])
  inv := qgInv
  exists_pair_ne := ⟨⟨0, 0⟩, ⟨1, 0⟩, fun h => by have := congrArg QGauss.re h; grind⟩
  mul_inv_cancel a ha := by
    have hne : a ≠ ⟨0, 0⟩ := ha
    have hdn : qgNormSq a ≠ 0 := fun h0 => hne (qgNormSq_eq_zero h0)
    change qgMul a (qgInv a) = ⟨1, 0⟩
    unfold qgInv
    rw [if_neg hne]
    apply qgauss_ext
    · change a.re * (a.re / qgNormSq a) - a.im * (-(a.im / qgNormSq a)) = 1
      simp only [Rat.div_def, Rat.sub_eq_add_neg, Rat.mul_neg, Rat.neg_neg,
        ← Rat.mul_assoc, ← Rat.add_mul]
      exact Rat.mul_inv_cancel (qgNormSq a) hdn
    · change a.re * (-(a.im / qgNormSq a)) + a.im * (a.re / qgNormSq a) = 0
      simp only [Rat.div_def, Rat.mul_neg, ← Rat.mul_assoc, Rat.mul_comm a.im a.re]
      exact Rat.neg_add_cancel _
  inv_zero := by change qgInv ⟨0, 0⟩ = ⟨0, 0⟩; simp [qgInv]
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

private def ratSum : Nat → (Nat → Rat) → Rat
  | 0, _ => 0
  | k + 1, f => ratSum k f + f k

private theorem ratSum_congr {m : Nat} {f g : Nat → Rat}
    (h : ∀ i, i < m → f i = g i) : ratSum m f = ratSum m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [ratSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private theorem qgauss_finSum_re (m : Nat) (f : Nat → QGauss) :
    (finSum m f).re = ratSum m (fun i => (f i).re) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [finSum, ratSum]
    change (finSum k f).re + (f k).re = _
    rw [ih]

private theorem ratSum_nonneg (m : Nat) (f : Nat → Rat) (h : ∀ i, i < m → 0 ≤ f i) :
    0 ≤ ratSum m f := by
  induction m with
  | zero => exact @Rat.le_refl 0
  | succ k ih =>
    simp only [ratSum]
    exact Rat.add_nonneg (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

private theorem ratSum_eq_zero_of_nonneg (m : Nat) (f : Nat → Rat)
    (hnn : ∀ i, i < m → 0 ≤ f i) (hsum : ratSum m f = 0) : ∀ i, i < m → f i = 0 := by
  induction m with
  | zero => intro i hi; omega
  | succ k ih =>
    simp only [ratSum] at hsum
    have ⟨h1, h2⟩ := rat_add_eq_zero_of_nonneg
      (ratSum_nonneg k f (fun i hi => hnn i (Nat.lt_succ_of_lt hi)))
      (hnn k (Nat.lt_succ_self k)) hsum
    intro i hi
    by_cases hik : i = k
    · subst hik; exact h2
    · exact ih (fun j hj => hnn j (Nat.lt_succ_of_lt hj)) h1 i (by omega)

private def hermQGauss : HermitianField QGauss where
  conj a := ⟨a.re, -a.im⟩
  conj_zero := qgauss_ext rfl (by change -(0 : Rat) = 0; grind)
  conj_one := qgauss_ext rfl (by change -(0 : Rat) = 0; grind)
  conj_add a b := qgauss_ext rfl (by change -(a.im + b.im) = -a.im + -b.im; rw [Rat.neg_add])
  conj_neg a := qgauss_ext rfl rfl
  conj_mul a b := qgauss_ext
    (by change a.re * b.re - a.im * b.im = a.re * b.re - (-a.im) * (-b.im)
        rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg])
    (by change -(a.re * b.im + a.im * b.re) = a.re * (-b.im) + (-a.im) * b.re
        rw [Rat.neg_add, Rat.mul_neg, Rat.neg_mul])
  conj_conj a := qgauss_ext rfl (Rat.neg_neg a.im)
  sum_norm_sq_eq_zero m f hsum i hi := by
    have hre : ratSum m (fun k => qgNormSq (f k)) = 0 := by
      have h1 := congrArg QGauss.re hsum
      rw [qgauss_finSum_re] at h1
      refine Eq.trans ?_ h1
      apply ratSum_congr; intro k _
      change (f k).re * (f k).re + (f k).im * (f k).im =
        (f k).re * (f k).re - (-(f k).im) * (f k).im
      rw [Rat.neg_mul, Rat.sub_eq_add_neg, Rat.neg_neg]
    have hcell := ratSum_eq_zero_of_nonneg m (fun k => qgNormSq (f k))
      (fun k _ => qgNormSq_nonneg (f k)) hre i hi
    exact qgNormSq_eq_zero hcell

/-! ## Section 4: Explicit `2 x 2` Unitary Matrices over `Q(i)` and Parts 3 & 4 -/

private def qgI : QGauss := ⟨0, 1⟩

private def mat2 (a b c d : QGauss) : Mat QGauss 2 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | _, _ => d

private def u1Mat : Mat QGauss 2 := mat2 qgI 0 0 (-qgI)
private def u2Mat : Mat QGauss 2 := mat2 0 1 (-1) 0
private def u12Mat : Mat QGauss 2 := mat2 0 qgI qgI 0
private def u3Mat : Mat QGauss 2 := mat2 ⟨3/5, 0⟩ ⟨4/5, 0⟩ ⟨-4/5, 0⟩ ⟨3/5, 0⟩
private def u4Mat : Mat QGauss 2 := mat2 ⟨3/5, 4/5⟩ 0 0 ⟨3/5, -4/5⟩

private theorem mat2_eq_iff {A B : Mat QGauss 2} :
    A = B ↔ A 0 0 = B 0 0 ∧ A 0 1 = B 0 1 ∧ A 1 0 = B 1 0 ∧ A 1 1 = B 1 1 := by
  constructor
  · intro h; subst h; exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨h00, h01, h10, h11⟩
    funext i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact h00
    | ⟨0, _⟩, ⟨1, _⟩ => exact h01
    | ⟨1, _⟩, ⟨0, _⟩ => exact h10
    | ⟨1, _⟩, ⟨1, _⟩ => exact h11

private theorem finSumFin2 {F : Type*} [Field F] (f : Fin 2 → F) :
    finSumFin f = f 0 + f 1 := by
  unfold finSumFin
  simp [finSum]

private theorem qg_zero : (0 : QGauss) = ⟨0, 0⟩ := rfl
private theorem qg_one : (1 : QGauss) = ⟨1, 0⟩ := rfl
private theorem qg_add (a b : QGauss) : a + b = ⟨a.re + b.re, a.im + b.im⟩ := rfl
private theorem qg_neg (a : QGauss) : -a = ⟨-a.re, -a.im⟩ := rfl
private theorem qg_mul (a b : QGauss) :
    a * b = ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩ := rfl
private theorem mat2_00 (a b c d : QGauss) : mat2 a b c d 0 0 = a := rfl
private theorem mat2_01 (a b c d : QGauss) : mat2 a b c d 0 1 = b := rfl
private theorem mat2_10 (a b c d : QGauss) : mat2 a b c d 1 0 = c := rfl
private theorem mat2_11 (a b c d : QGauss) : mat2 a b c d 1 1 = d := rfl
private theorem matId2_00 : matId (F := QGauss) (n := 2) 0 0 = 1 := rfl
private theorem matId2_01 : matId (F := QGauss) (n := 2) 0 1 = 0 := rfl
private theorem matId2_10 : matId (F := QGauss) (n := 2) 1 0 = 0 := rfl
private theorem matId2_11 : matId (F := QGauss) (n := 2) 1 1 = 1 := rfl

private theorem u1_unitary : IsUnitary hermQGauss u1Mat := by
  constructor <;> rw [mat2_eq_iff] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [matMul, matConjTranspose, finSumFin2, u1Mat, hermQGauss, qgI,
      mat2_00, mat2_01, mat2_10, mat2_11, matId2_00, matId2_01, matId2_10, matId2_11,
      qg_zero, qg_one, qg_add, qg_neg, qg_mul] <;> exact qgauss_ext (by grind) (by grind)

private theorem u2_unitary : IsUnitary hermQGauss u2Mat := by
  constructor <;> rw [mat2_eq_iff] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [matMul, matConjTranspose, finSumFin2, u2Mat, hermQGauss,
      mat2_00, mat2_01, mat2_10, mat2_11, matId2_00, matId2_01, matId2_10, matId2_11,
      qg_zero, qg_one, qg_add, qg_neg, qg_mul] <;> exact qgauss_ext (by grind) (by grind)

private theorem u12_unitary : IsUnitary hermQGauss u12Mat := by
  constructor <;> rw [mat2_eq_iff] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [matMul, matConjTranspose, finSumFin2, u12Mat, hermQGauss, qgI,
      mat2_00, mat2_01, mat2_10, mat2_11, matId2_00, matId2_01, matId2_10, matId2_11,
      qg_zero, qg_one, qg_add, qg_mul] <;> exact qgauss_ext (by grind) (by grind)

private theorem u3_unitary : IsUnitary hermQGauss u3Mat := by
  constructor <;> rw [mat2_eq_iff] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [matMul, matConjTranspose, finSumFin2, u3Mat, hermQGauss,
      mat2_00, mat2_01, mat2_10, mat2_11, matId2_00, matId2_01, matId2_10, matId2_11,
      qg_zero, qg_one, qg_add, qg_mul] <;> exact qgauss_ext (by grind) (by grind)

private theorem u4_unitary : IsUnitary hermQGauss u4Mat := by
  constructor <;> rw [mat2_eq_iff] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [matMul, matConjTranspose, finSumFin2, u4Mat, hermQGauss,
      mat2_00, mat2_01, mat2_10, mat2_11, matId2_00, matId2_01, matId2_10, matId2_11,
      qg_zero, qg_one, qg_add, qg_mul] <;> exact qgauss_ext (by grind) (by grind)

private theorem id2_unitary : IsUnitary hermQGauss (matId (F := QGauss) (n := 2)) := by
  constructor <;> rw [matConjTranspose_id, matMul_id_left]

private theorem vec2_ext {F : Type*} {u v : Vec F 2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by
  funext i
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1

private theorem irred_of_u1_u2 {I : Type} (ρ : UnitaryRep hermQGauss I 2)
    (g1 g2 : I) (hg1 : ρ.rep g1 = u1Mat) (hg2 : ρ.rep g2 = u2Mat) :
    IsIrreducible ρ := by
  intro W ⟨_, hadd, hsmul, hrep⟩
  apply Classical.byCases (p := ∀ v : Vec QGauss 2, W v → ∀ i : Fin 2, v i = 0)
  · exact Or.inl
  · intro hnot
    right
    have hex : ∃ v : Vec QGauss 2, W v ∧ (v 0 ≠ 0 ∨ v 1 ≠ 0) := by
      apply Classical.byContradiction
      intro hno
      apply hnot
      intro v hv i
      apply Classical.byContradiction
      intro hvi
      apply hno
      refine ⟨v, hv, ?_⟩
      match i with
      | ⟨0, _⟩ => exact Or.inl hvi
      | ⟨1, _⟩ => exact Or.inr hvi
    obtain ⟨v, hv, hnz⟩ := hex
    have hv1 : W (matVecMul u1Mat v) := by rw [← hg1]; exact hrep g1 v hv
    let e0 : Vec QGauss 2 := fun i => if i = 0 then 1 else 0
    let e1 : Vec QGauss 2 := fun i => if i = 1 then 1 else 0
    have h2 : (⟨2, 0⟩ : QGauss) ≠ 0 := fun h => by have := congrArg QGauss.re h; change (2 : Rat) = 0 at this; grind
    have h_e0_e1 : W e0 ∧ W e1 := by
      rcases hnz with hv0 | hv1ne
      · have hw0 : W (fun i => v i + (-qgI) * matVecMul u1Mat v i) :=
          hadd _ _ hv (hsmul (-qgI) _ hv1)
        have heq0 : (fun i => v i + (-qgI) * matVecMul u1Mat v i) =
            fun i => (⟨2, 0⟩ * v 0) * e0 i := by
          apply vec2_ext
          · simp only [matVecMul, finSumFin2, u1Mat, mat2_00, mat2_01, e0, ite_true, mul_one]
            rw [zero_mul, add_zero, ← mul_assoc]
            have hmul : (-qgI) * qgI = (1 : QGauss) := qgauss_ext (by change -(0 : Rat) * 0 - -1 * 1 = 1; grind) (by change -(0 : Rat) * 1 + -1 * 0 = 0; grind)
            rw [hmul, one_mul]
            have h2def : (⟨2, 0⟩ : QGauss) = 1 + 1 := qgauss_ext (by change (2 : Rat) = 1 + 1; grind) (by change (0 : Rat) = 0 + 0; grind)
            rw [h2def, add_mul, one_mul]
          · simp only [matVecMul, finSumFin2, u1Mat, mat2_10, mat2_11, e0]
            have h10 : (1 : Fin 2) ≠ 0 := by decide
            rw [if_neg h10, mul_zero, zero_mul, zero_add, ← mul_assoc]
            have hmul : (-qgI) * (-qgI) = (-1 : QGauss) := qgauss_ext (by change -(0 : Rat) * -0 - -1 * -1 = -1; grind) (by change -(0 : Rat) * -1 + -1 * -0 = -0; grind)
            rw [hmul, neg_one_mul, add_neg_cancel]
        rw [heq0] at hw0
        have hce0 : W e0 := by
          have hnz2 : (⟨2, 0⟩ : QGauss) * v 0 ≠ 0 := field_mul_ne_zero h2 hv0
          have hs := hsmul ((⟨2, 0⟩ * v 0)⁻¹) _ hw0
          have hsimp : (fun i => (⟨2, 0⟩ * v 0)⁻¹ * ((⟨2, 0⟩ * v 0) * e0 i)) = e0 := by
            funext i; rw [← mul_assoc, field_inv_mul_cancel hnz2, one_mul]
          rw [hsimp] at hs; exact hs
        have hce1 : W e1 := by
          have hu2e0 : W (matVecMul u2Mat e0) := by rw [← hg2]; exact hrep g2 e0 hce0
          have hs := hsmul (-1 : QGauss) _ hu2e0
          have hsimp : (fun i => (-1 : QGauss) * matVecMul u2Mat e0 i) = e1 := by
            apply vec2_ext
            · simp [matVecMul, finSumFin2, u2Mat, mat2_00, e0, e1]
            · simp [matVecMul, finSumFin2, u2Mat, mat2_10, e0, e1]
          rw [hsimp] at hs; exact hs
        exact ⟨hce0, hce1⟩
      · have hw1 : W (fun i => v i + qgI * matVecMul u1Mat v i) :=
          hadd _ _ hv (hsmul qgI _ hv1)
        have heq1 : (fun i => v i + qgI * matVecMul u1Mat v i) =
            fun i => (⟨2, 0⟩ * v 1) * e1 i := by
          apply vec2_ext
          · simp only [matVecMul, finSumFin2, u1Mat, mat2_00, mat2_01, e1]
            have h01 : (0 : Fin 2) ≠ 1 := by decide
            rw [if_neg h01, mul_zero, zero_mul, add_zero, ← mul_assoc]
            have hmul : qgI * qgI = (-1 : QGauss) := qgauss_ext (by change (0 : Rat) * 0 - 1 * 1 = -1; grind) (by change (0 : Rat) * 1 + 1 * 0 = -0; grind)
            rw [hmul, neg_one_mul, add_neg_cancel]
          · simp only [matVecMul, finSumFin2, u1Mat, mat2_10, mat2_11, e1, ite_true, mul_one]
            rw [zero_mul, zero_add, ← mul_assoc]
            have hmul : qgI * (-qgI) = (1 : QGauss) := qgauss_ext (by change (0 : Rat) * -0 - 1 * -1 = 1; grind) (by change (0 : Rat) * -1 + 1 * -0 = 0; grind)
            rw [hmul, one_mul]
            have h2def : (⟨2, 0⟩ : QGauss) = 1 + 1 := qgauss_ext (by change (2 : Rat) = 1 + 1; grind) (by change (0 : Rat) = 0 + 0; grind)
            rw [h2def, add_mul, one_mul]
        rw [heq1] at hw1
        have hce1 : W e1 := by
          have hnz2 : (⟨2, 0⟩ : QGauss) * v 1 ≠ 0 := field_mul_ne_zero h2 hv1ne
          have hs := hsmul ((⟨2, 0⟩ * v 1)⁻¹) _ hw1
          have hsimp : (fun i => (⟨2, 0⟩ * v 1)⁻¹ * ((⟨2, 0⟩ * v 1) * e1 i)) = e1 := by
            funext i; rw [← mul_assoc, field_inv_mul_cancel hnz2, one_mul]
          rw [hsimp] at hs; exact hs
        have hce0 : W e0 := by
          have hu2e1 : W (matVecMul u2Mat e1) := by rw [← hg2]; exact hrep g2 e1 hce1
          have hsimp : matVecMul u2Mat e1 = e0 := by
            apply vec2_ext
            · simp [matVecMul, finSumFin2, u2Mat, mat2_01, e0, e1]
            · simp [matVecMul, finSumFin2, u2Mat, mat2_11, e0, e1]
          rw [hsimp] at hu2e1; exact hu2e1
        exact ⟨hce0, hce1⟩
    intro w
    have hw_eq : w = fun i => w 0 * e0 i + w 1 * e1 i := by
      apply vec2_ext
      · simp [e0, e1]
      · simp [e0, e1]
    rw [hw_eq]
    exact hadd _ _ (hsmul (w 0) _ h_e0_e1.1) (hsmul (w 1) _ h_e0_e1.2)

private theorem isInvertible_of_isUnitary {F : Type*} [Field F] {H : HermitianField F} {n : Nat}
    {U : Mat F n} (hU : IsUnitary H U) : IsInvertible U :=
  ⟨matConjTranspose H U, hU.2, hU.1⟩

private def q8Rep : UnitaryRep hermQGauss (Fin 2) 2 where
  rep i := if i = 0 then u1Mat else u2Mat
  unitary i := by
    match i with
    | ⟨0, _⟩ => exact u1_unitary
    | ⟨1, _⟩ => exact u2_unitary

private def q8Centralizers : Fin 4 → Mat QGauss 2
  | ⟨0, _⟩ => matId
  | ⟨1, _⟩ => u1Mat
  | ⟨2, _⟩ => u2Mat
  | ⟨3, _⟩ => u12Mat

private theorem not_projEq_of_zero_nonzero {A B : Mat QGauss 2} {i j : Fin 2}
    (hA : A i j = 0) (hB : B i j ≠ 0) : ¬ ProjEq A B := by
  rintro ⟨c, _, hce⟩
  have h := congrArg (fun M => M i j) hce
  change B i j = c * A i j at h
  rw [hA, mul_zero] at h
  exact hB h

private theorem part3_main :
    ∃ (F : Type) (_ : Field F) (H : HermitianField F) (ρ : UnitaryRep H (Fin 2) 2),
      IsIrreducible ρ ∧
      ∃ M : Fin 4 → Mat F 2,
        (∀ k : Fin 4, IsUnitary H (M k) ∧ IsProjCentralizer ρ (M k)) ∧
        (∀ j k : Fin 4, j ≠ k → ¬ ProjEq (M j) (M k)) := by
  refine ⟨QGauss, instFieldQGauss, hermQGauss, q8Rep,
    irred_of_u1_u2 q8Rep 0 1 rfl rfl, q8Centralizers, ?_, ?_⟩
  · intro k
    match k with
    | ⟨0, _⟩ =>
      refine ⟨id2_unitary, isInvertible_of_isUnitary id2_unitary, fun γ => ⟨1, ?_⟩⟩
      change matMul matId (q8Rep.rep γ) = matSmul 1 (matMul (q8Rep.rep γ) matId)
      rw [matMul_id_left, matMul_id_right, matSmul_one]
    | ⟨1, _⟩ =>
      refine ⟨u1_unitary, isInvertible_of_isUnitary u1_unitary, fun γ => ?_⟩
      match γ with
      | ⟨0, _⟩ =>
        refine ⟨1, ?_⟩
        change matMul u1Mat u1Mat = matSmul 1 (matMul u1Mat u1Mat)
        rw [matSmul_one]
      | ⟨1, _⟩ =>
        refine ⟨-1, ?_⟩
        change matMul u1Mat u2Mat = matSmul (-1) (matMul u2Mat u1Mat)
        rw [mat2_eq_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp only [matMul, matSmul, finSumFin2, u1Mat, u2Mat, qgI, mat2_00, mat2_01, mat2_10, mat2_11, qg_zero, qg_one, qg_add, qg_neg, qg_mul] <;> exact qgauss_ext (by grind) (by grind)
    | ⟨2, _⟩ =>
      refine ⟨u2_unitary, isInvertible_of_isUnitary u2_unitary, fun γ => ?_⟩
      match γ with
      | ⟨0, _⟩ =>
        refine ⟨-1, ?_⟩
        change matMul u2Mat u1Mat = matSmul (-1) (matMul u1Mat u2Mat)
        rw [mat2_eq_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp only [matMul, matSmul, finSumFin2, u1Mat, u2Mat, qgI, mat2_00, mat2_01, mat2_10, mat2_11, qg_zero, qg_one, qg_add, qg_neg, qg_mul] <;> exact qgauss_ext (by grind) (by grind)
      | ⟨1, _⟩ =>
        refine ⟨1, ?_⟩
        change matMul u2Mat u2Mat = matSmul 1 (matMul u2Mat u2Mat)
        rw [matSmul_one]
    | ⟨3, _⟩ =>
      refine ⟨u12_unitary, isInvertible_of_isUnitary u12_unitary, fun γ => ?_⟩
      match γ with
      | ⟨0, _⟩ =>
        refine ⟨-1, ?_⟩
        change matMul u12Mat u1Mat = matSmul (-1) (matMul u1Mat u12Mat)
        rw [mat2_eq_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp only [matMul, matSmul, finSumFin2, u1Mat, u12Mat, qgI, mat2_00, mat2_01, mat2_10, mat2_11, qg_zero, qg_one, qg_add, qg_neg, qg_mul] <;> exact qgauss_ext (by grind) (by grind)
      | ⟨1, _⟩ =>
        refine ⟨-1, ?_⟩
        change matMul u12Mat u2Mat = matSmul (-1) (matMul u2Mat u12Mat)
        rw [mat2_eq_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp only [matMul, matSmul, finSumFin2, u2Mat, u12Mat, qgI, mat2_00, mat2_01, mat2_10, mat2_11, qg_zero, qg_one, qg_add, qg_neg, qg_mul] <;> exact qgauss_ext (by grind) (by grind)
  · have h1ne0 : (1 : QGauss) ≠ 0 := fun h => field_zero_ne_one h.symm
    have hIne0 : qgI ≠ 0 := fun h => by have := congrArg QGauss.im h; change (1 : Rat) = 0 at this; grind
    intro j k hne
    match j, k with
    | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hne
    | ⟨0, _⟩, ⟨1, _⟩ =>
      rintro ⟨c, _, hce⟩
      have h00 : qgI = c * 1 := congrArg (fun M => M 0 0) hce
      have h11 : -qgI = c * 1 := congrArg (fun M => M 1 1) hce
      rw [mul_one] at h00 h11
      have hneq : qgI ≠ -qgI := fun h => by have := congrArg QGauss.im h; change (1 : Rat) = -1 at this; grind
      exact hneq (h00.trans h11.symm)
    | ⟨0, _⟩, ⟨2, _⟩ => exact not_projEq_of_zero_nonzero (i := 0) (j := 1) rfl h1ne0
    | ⟨0, _⟩, ⟨3, _⟩ => exact not_projEq_of_zero_nonzero (i := 0) (j := 1) rfl hIne0
    | ⟨1, _⟩, ⟨0, _⟩ =>
      rintro ⟨c, _, hce⟩
      have h00 : (1 : QGauss) = c * qgI := congrArg (fun M => M 0 0) hce
      have h11 : (1 : QGauss) = c * (-qgI) := congrArg (fun M => M 1 1) hce
      have hsum : (1 : QGauss) + 1 = 0 := by
        calc (1 : QGauss) + 1 = c * qgI + c * (-qgI) := by rw [← h00, ← h11]
          _ = c * (qgI + (-qgI)) := (mul_add _ _ _).symm
          _ = 0 := by rw [add_neg_cancel, mul_zero]
      exact absurd (congrArg QGauss.re hsum) (by change ¬((1 : Rat) + 1 = 0); grind)
    | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hne
    | ⟨1, _⟩, ⟨2, _⟩ => exact not_projEq_of_zero_nonzero (i := 0) (j := 1) rfl h1ne0
    | ⟨1, _⟩, ⟨3, _⟩ => exact not_projEq_of_zero_nonzero (i := 0) (j := 1) rfl hIne0
    | ⟨2, _⟩, ⟨0, _⟩ => exact not_projEq_of_zero_nonzero (i := 0) (j := 0) rfl h1ne0
    | ⟨2, _⟩, ⟨1, _⟩ => exact not_projEq_of_zero_nonzero (i := 0) (j := 0) rfl hIne0
    | ⟨2, _⟩, ⟨2, _⟩ => exact absurd rfl hne
    | ⟨2, _⟩, ⟨3, _⟩ =>
      rintro ⟨c, _, hce⟩
      have h01 : qgI = c * 1 := congrArg (fun M => M 0 1) hce
      have h10 : qgI = c * (-1) := congrArg (fun M => M 1 0) hce
      rw [mul_one] at h01
      rw [mul_neg, mul_one] at h10
      have hsum : qgI + qgI = 0 := by
        calc qgI + qgI = c + (-c) := congrArg₂ HAdd.hAdd h01 h10
          _ = 0 := add_neg_cancel c
      exact absurd (congrArg QGauss.im hsum) (by change ¬((1 : Rat) + 1 = 0); grind)
    | ⟨3, _⟩, ⟨0, _⟩ => exact not_projEq_of_zero_nonzero (i := 0) (j := 0) rfl h1ne0
    | ⟨3, _⟩, ⟨1, _⟩ => exact not_projEq_of_zero_nonzero (i := 0) (j := 0) rfl hIne0
    | ⟨3, _⟩, ⟨2, _⟩ =>
      rintro ⟨c, _, hce⟩
      have h01 : (1 : QGauss) = c * qgI := congrArg (fun M => M 0 1) hce
      have h10 : (-1 : QGauss) = c * qgI := congrArg (fun M => M 1 0) hce
      have hneq : (1 : QGauss) ≠ -1 := fun h => by have := congrArg QGauss.re h; change (1 : Rat) = -1 at this; grind
      exact hneq (h01.trans h10.symm)
    | ⟨3, _⟩, ⟨3, _⟩ => exact absurd rfl hne

private def trivialAutRep : UnitaryRep hermQGauss (Fin 4) 2 where
  rep
    | ⟨0, _⟩ => u1Mat
    | ⟨1, _⟩ => u2Mat
    | ⟨2, _⟩ => u3Mat
    | ⟨3, _⟩ => u4Mat
  unitary
    | ⟨0, _⟩ => u1_unitary
    | ⟨1, _⟩ => u2_unitary
    | ⟨2, _⟩ => u3_unitary
    | ⟨3, _⟩ => u4_unitary

private theorem part4_main :
    ∃ (F : Type) (_ : Field F) (H : HermitianField F) (ρ : UnitaryRep H (Fin 4) 2),
      IsIrreducible ρ ∧
      ∀ A : Mat F 2, IsProjCentralizer ρ A → IsScalarMat A := by
  refine ⟨QGauss, instFieldQGauss, hermQGauss, trivialAutRep,
    irred_of_u1_u2 trivialAutRep 0 1 rfl rfl, ?_⟩
  intro A hA
  obtain ⟨χ1, hχ1⟩ := hA.2 0
  obtain ⟨χ2, hχ2⟩ := hA.2 1
  obtain ⟨χ3, hχ3⟩ := hA.2 2
  obtain ⟨χ4, hχ4⟩ := hA.2 3
  let a := A 0 0
  let b := A 0 1
  let c := A 1 0
  let d := A 1 1
  have h1_00 := congrArg (fun M => M 0 0) hχ1
  have h1_01 := congrArg (fun M => M 0 1) hχ1
  have h1_10 := congrArg (fun M => M 1 0) hχ1
  have h1_11 := congrArg (fun M => M 1 1) hχ1
  simp only [trivialAutRep, matMul, matSmul, finSumFin2, u1Mat, mat2_00, mat2_01, mat2_10, mat2_11,
    mul_zero, zero_mul, add_zero, zero_add] at h1_00 h1_01 h1_10 h1_11
  have h2_00 := congrArg (fun M => M 0 0) hχ2
  have h2_01 := congrArg (fun M => M 0 1) hχ2
  have h2_10 := congrArg (fun M => M 1 0) hχ2
  have h2_11 := congrArg (fun M => M 1 1) hχ2
  simp only [trivialAutRep, matMul, matSmul, finSumFin2, u2Mat, mat2_00, mat2_01, mat2_10, mat2_11,
    mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, mul_neg, neg_mul] at h2_00 h2_01 h2_10 h2_11
  have h3_00 := congrArg (fun M => M 0 0) hχ3
  have h3_01 := congrArg (fun M => M 0 1) hχ3
  simp only [trivialAutRep, matMul, matSmul, finSumFin2, u3Mat, mat2_00, mat2_01, mat2_10, mat2_11] at h3_00 h3_01
  have h4_01 := congrArg (fun M => M 0 1) hχ4
  have h4_10 := congrArg (fun M => M 1 0) hχ4
  simp only [trivialAutRep, matMul, matSmul, finSumFin2, u4Mat, mat2_00, mat2_01, mat2_10, mat2_11,
    mul_zero, zero_mul, add_zero, zero_add] at h4_01 h4_10
  have hqgI_ne : qgI ≠ 0 := fun h => by have := congrArg QGauss.im h; change (1 : Rat) = 0 at this; grind
  have ha_or : a = 0 ∨ χ1 = 1 := by
    by_cases ha0 : a = 0
    · exact Or.inl ha0
    · right
      have h : a * qgI = χ1 * (qgI * a) := h1_00
      rw [mul_comm qgI a, ← mul_assoc, mul_comm χ1 a, mul_assoc] at h
      have h' : qgI = χ1 * qgI := field_mul_left_cancel ha0 h
      have h'' : 1 * qgI = χ1 * qgI := by rw [one_mul]; exact h'
      exact (field_mul_right_cancel hqgI_ne h'').symm
  have hd_or : d = 0 ∨ χ1 = 1 := by
    by_cases hd0 : d = 0
    · exact Or.inl hd0
    · right
      have h : d * (-qgI) = χ1 * ((-qgI) * d) := h1_11
      rw [mul_comm (-qgI) d, ← mul_assoc, mul_comm χ1 d, mul_assoc] at h
      have h' : -qgI = χ1 * (-qgI) := field_mul_left_cancel hd0 h
      have hnegI_ne : (-qgI : QGauss) ≠ 0 := fun h => by have := congrArg QGauss.im h; change (-1 : Rat) = 0 at this; grind
      have h'' : 1 * (-qgI) = χ1 * (-qgI) := by rw [one_mul]; exact h'
      exact (field_mul_right_cancel hnegI_ne h'').symm
  have hb_or : b = 0 ∨ χ1 = -1 := by
    by_cases hb0 : b = 0
    · exact Or.inl hb0
    · right
      have h : b * (-qgI) = χ1 * (qgI * b) := h1_01
      rw [mul_comm qgI b, ← mul_assoc, mul_comm χ1 b, mul_assoc] at h
      have h' : -qgI = χ1 * qgI := field_mul_left_cancel hb0 h
      have h'' : (-1 : QGauss) * qgI = χ1 * qgI := by rw [neg_one_mul]; exact h'
      exact (field_mul_right_cancel hqgI_ne h'').symm
  have hc_or : c = 0 ∨ χ1 = -1 := by
    by_cases hc0 : c = 0
    · exact Or.inl hc0
    · right
      have h : c * qgI = χ1 * ((-qgI) * c) := h1_10
      rw [mul_comm (-qgI) c, ← mul_assoc, mul_comm χ1 c, mul_assoc] at h
      have h' : qgI = χ1 * (-qgI) := field_mul_left_cancel hc0 h
      have hnegI_ne : (-qgI : QGauss) ≠ 0 := fun h => by have := congrArg QGauss.im h; change (-1 : Rat) = 0 at this; grind
      have h'' : (-1 : QGauss) * (-qgI) = χ1 * (-qgI) := by
        rw [neg_one_mul, neg_neg]; exact h'
      exact (field_mul_right_cancel hnegI_ne h'').symm
  have h1_ne_m1 : (1 : QGauss) ≠ -1 := fun h => by have := congrArg QGauss.re h; change (1 : Rat) = -1 at this; grind
  by_cases hχ1_1 : χ1 = 1
  · have hb0 : b = 0 := hb_or.resolve_right (fun h => h1_ne_m1 (hχ1_1.symm.trans h))
    have hc0 : c = 0 := hc_or.resolve_right (fun h => h1_ne_m1 (hχ1_1.symm.trans h))
    have ha_ne : a ≠ 0 := by
      intro ha0
      obtain ⟨B, hAB, _⟩ := hA.1
      have h00 := congrArg (fun M => M 0 0) hAB
      simp only [matMul, matId2_00, finSumFin2] at h00
      change a * B 0 0 + b * B 1 0 = 1 at h00
      rw [ha0, hb0, zero_mul, zero_mul, add_zero] at h00
      exact field_zero_ne_one h00
    have hχ2_sq : a = χ2 * d ∧ d = χ2 * a := by
      refine ⟨h2_01, ?_⟩
      have h' := congrArg Neg.neg h2_10
      simpa using h'
    have hd_cases : d = a ∨ d = -a := by
      have hsq : χ2 * χ2 = 1 := by
        have h : a = χ2 * (χ2 * a) := by rw [← hχ2_sq.2]; exact hχ2_sq.1
        rw [← mul_assoc] at h
        have h' : 1 * a = (χ2 * χ2) * a := by rw [one_mul]; exact h
        exact (field_mul_right_cancel ha_ne h').symm
      have hfact : (χ2 - 1) * (χ2 + 1) = 0 := by
        rw [sub_mul, mul_add, mul_add, one_mul, mul_one, hsq,
          sub_eq_add_neg, field_neg_add, mul_one, add_assoc 1 χ2, ← add_assoc χ2 (-χ2),
          add_neg_cancel, zero_add, add_neg_cancel]
      rcases field_mul_eq_zero hfact with h1 | h2
      · left
        have hχ2_1 : χ2 = 1 := field_sub_eq_zero h1
        simp only [hχ2_1, one_mul] at hχ2_sq
        exact hχ2_sq.2
      · right
        have hχ2_m1 : χ2 = -1 := field_eq_neg_of_add_eq_zero h2
        simp only [hχ2_m1, neg_one_mul] at hχ2_sq
        exact hχ2_sq.2
    rcases hd_cases with hda | hdam
    · refine ⟨a, ha_ne, ?_⟩
      rw [mat2_eq_iff]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [matSmul, matId, a, b, c, d, hb0, hc0, hda]
    · exfalso
      have h30 : a * ⟨3/5, 0⟩ = χ3 * (⟨3/5, 0⟩ * a) := by
        change a * ⟨3/5, 0⟩ + b * ⟨-4/5, 0⟩ = χ3 * (⟨3/5, 0⟩ * a + ⟨4/5, 0⟩ * c) at h3_00
        rw [hb0, hc0, zero_mul, mul_zero, add_zero, add_zero] at h3_00
        exact h3_00
      have h31 : a * ⟨4/5, 0⟩ = χ3 * (⟨4/5, 0⟩ * d) := by
        change a * ⟨4/5, 0⟩ + b * ⟨3/5, 0⟩ = χ3 * (⟨3/5, 0⟩ * b + ⟨4/5, 0⟩ * d) at h3_01
        rw [hb0, zero_mul, mul_zero, add_zero, zero_add] at h3_01
        exact h3_01
      have hχ3_1 : χ3 = 1 := by
        have h35_ne : (⟨3/5, 0⟩ : QGauss) ≠ 0 := fun h => by have := congrArg QGauss.re h; change (3/5 : Rat) = 0 at this; grind
        rw [mul_comm ⟨3/5, 0⟩ a, ← mul_assoc, mul_comm χ3 a, mul_assoc] at h30
        have h' : (1 : QGauss) * ⟨3/5, 0⟩ = χ3 * ⟨3/5, 0⟩ := by
          rw [one_mul]; exact field_mul_left_cancel ha_ne h30
        exact (field_mul_right_cancel h35_ne h').symm
      rw [hχ3_1, one_mul, hdam, mul_neg] at h31
      have h45_ne : (⟨4/5, 0⟩ : QGauss) ≠ 0 := fun h => by have := congrArg QGauss.re h; change (4/5 : Rat) = 0 at this; grind
      have hsum : a * ⟨4/5, 0⟩ + a * ⟨4/5, 0⟩ = 0 := by
        calc a * ⟨4/5, 0⟩ + a * ⟨4/5, 0⟩
            = -(⟨4/5, 0⟩ * a) + a * ⟨4/5, 0⟩ := congrArg (· + a * ⟨4/5, 0⟩) h31
          _ = -(a * ⟨4/5, 0⟩) + a * ⟨4/5, 0⟩ := by rw [mul_comm ⟨4/5, 0⟩ a]
          _ = 0 := neg_add_cancel _
      have h2ne : (⟨2, 0⟩ : QGauss) ≠ 0 := fun h => by have := congrArg QGauss.re h; change (2 : Rat) = 0 at this; grind
      have h2eq : (⟨2, 0⟩ : QGauss) * (a * ⟨4/5, 0⟩) = 0 := by
        have h2def : (⟨2, 0⟩ : QGauss) = 1 + 1 := qgauss_ext (by change (2 : Rat) = 1 + 1; grind) (by change (0 : Rat) = 0 + 0; grind)
        rw [h2def, add_mul, one_mul]; exact hsum
      exact field_mul_ne_zero h2ne (field_mul_ne_zero ha_ne h45_ne) h2eq
  · exfalso
    have ha0 : a = 0 := ha_or.resolve_right hχ1_1
    have hb_ne : b ≠ 0 := by
      intro hb0
      obtain ⟨B, hAB, _⟩ := hA.1
      have h00 := congrArg (fun M => M 0 0) hAB
      simp only [matMul, matId2_00, finSumFin2] at h00
      change a * B 0 0 + b * B 1 0 = 1 at h00
      rw [ha0, hb0, zero_mul, zero_mul, add_zero] at h00
      exact field_zero_ne_one h00
    have hχ2_rel : -b = χ2 * c ∧ c = -(χ2 * b) := ⟨h2_00, h2_11⟩
    have hc_cases : c = b ∨ c = -b := by
      have hsq : χ2 * χ2 = 1 := by
        have h : -b = χ2 * (-(χ2 * b)) := by rw [← hχ2_rel.2]; exact hχ2_rel.1
        rw [mul_neg, ← mul_assoc] at h
        have h' := congrArg Neg.neg h
        simp only [neg_neg] at h'
        have h'' : 1 * b = (χ2 * χ2) * b := by rw [one_mul]; exact h'
        exact (field_mul_right_cancel hb_ne h'').symm
      have hfact : (χ2 - 1) * (χ2 + 1) = 0 := by
        rw [sub_mul, mul_add, mul_add, one_mul, mul_one, hsq,
          sub_eq_add_neg, field_neg_add, mul_one, add_assoc 1 χ2, ← add_assoc χ2 (-χ2),
          add_neg_cancel, zero_add, add_neg_cancel]
      rcases field_mul_eq_zero hfact with h1 | h2
      · right
        have hχ2_1 : χ2 = 1 := field_sub_eq_zero h1
        simp only [hχ2_1, one_mul] at hχ2_rel
        exact hχ2_rel.2
      · left
        have hχ2_m1 : χ2 = -1 := field_eq_neg_of_add_eq_zero h2
        simp only [hχ2_m1, neg_one_mul, neg_neg] at hχ2_rel
        exact hχ2_rel.2
    rcases hc_cases with hcb | hcmb
    · have h4a : b * ⟨3/5, -4/5⟩ = χ4 * (⟨3/5, 4/5⟩ * b) := h4_01
      have h4b : c * ⟨3/5, 4/5⟩ = χ4 * (⟨3/5, -4/5⟩ * c) := h4_10
      rw [hcb] at h4b
      rw [mul_comm ⟨3/5, 4/5⟩ b, ← mul_assoc, mul_comm χ4 b, mul_assoc] at h4a
      rw [mul_comm ⟨3/5, -4/5⟩ b, ← mul_assoc, mul_comm χ4 b, mul_assoc] at h4b
      have he1 : (⟨3/5, -4/5⟩ : QGauss) = χ4 * ⟨3/5, 4/5⟩ := field_mul_left_cancel hb_ne h4a
      have he2 : (⟨3/5, 4/5⟩ : QGauss) = χ4 * ⟨3/5, -4/5⟩ := field_mul_left_cancel hb_ne h4b
      have hsq : (⟨3/5, -4/5⟩ : QGauss) * ⟨3/5, -4/5⟩ = ⟨3/5, 4/5⟩ * ⟨3/5, 4/5⟩ := by
        calc (⟨3/5, -4/5⟩ : QGauss) * ⟨3/5, -4/5⟩
            = (χ4 * ⟨3/5, 4/5⟩) * ⟨3/5, -4/5⟩ := by rw [← he1]
          _ = ⟨3/5, 4/5⟩ * (χ4 * ⟨3/5, -4/5⟩) := by rw [mul_comm χ4, mul_assoc]
          _ = ⟨3/5, 4/5⟩ * ⟨3/5, 4/5⟩ := by rw [← he2]
      exact absurd (congrArg QGauss.im hsq) (by change ¬((3/5 : Rat) * (-4/5) + (-4/5) * (3/5) = (3/5) * (4/5) + (4/5) * (3/5)); grind)
    · have h4a : b * ⟨3/5, -4/5⟩ = χ4 * (⟨3/5, 4/5⟩ * b) := h4_01
      have h4b : c * ⟨3/5, 4/5⟩ = χ4 * (⟨3/5, -4/5⟩ * c) := h4_10
      rw [hcmb, neg_mul, mul_neg, mul_neg] at h4b
      have h4b' := congrArg Neg.neg h4b
      simp only [neg_neg] at h4b'
      rw [mul_comm ⟨3/5, 4/5⟩ b, ← mul_assoc, mul_comm χ4 b, mul_assoc] at h4a
      rw [mul_comm ⟨3/5, -4/5⟩ b, ← mul_assoc, mul_comm χ4 b, mul_assoc] at h4b'
      have he1 : (⟨3/5, -4/5⟩ : QGauss) = χ4 * ⟨3/5, 4/5⟩ := field_mul_left_cancel hb_ne h4a
      have he2 : (⟨3/5, 4/5⟩ : QGauss) = χ4 * ⟨3/5, -4/5⟩ := field_mul_left_cancel hb_ne h4b'
      have hsq : (⟨3/5, -4/5⟩ : QGauss) * ⟨3/5, -4/5⟩ = ⟨3/5, 4/5⟩ * ⟨3/5, 4/5⟩ := by
        calc (⟨3/5, -4/5⟩ : QGauss) * ⟨3/5, -4/5⟩
            = (χ4 * ⟨3/5, 4/5⟩) * ⟨3/5, -4/5⟩ := by rw [← he1]
          _ = ⟨3/5, 4/5⟩ * (χ4 * ⟨3/5, -4/5⟩) := by rw [mul_comm χ4, mul_assoc]
          _ = ⟨3/5, 4/5⟩ * ⟨3/5, 4/5⟩ := by rw [← he2]
      exact absurd (congrArg QGauss.im hsq) (by change ¬((3/5 : Rat) * (-4/5) + (-4/5) * (3/5) = (3/5) * (4/5) + (4/5) * (3/5)); grind)

/-! ## Section 5: Assembly of `OMA.S_mo_338776.main` -/

private theorem main_proved : type_of% @OMA.S_mo_338776.main :=
  ⟨part1_main, part2_main, part3_main, part4_main⟩

end OMA.P_mo_338776

theorem OMA.solution : type_of% @OMA.S_mo_338776.main :=
  OMA.P_mo_338776.main_proved
