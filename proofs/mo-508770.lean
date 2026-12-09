import OMAStatements.S_mo_508770
namespace OMA.P_mo_508770
open OMA.S_mo_508770

private theorem neg_add_cancel (R : InvRing) (a : R.Carrier) : R.add (R.neg a) a = R.zero := by rw [R.add_comm, R.add_neg_cancel]
private theorem add_left_cancel (R : InvRing) {a b c : R.Carrier} (h : R.add a b = R.add a c) : b = c :=
  calc b = R.add (R.add (R.neg a) a) b := by rw [neg_add_cancel, R.zero_add]
    _ = R.add (R.neg a) (R.add a c) := by rw [R.add_assoc, h]
    _ = c := by rw [← R.add_assoc, neg_add_cancel, R.zero_add]
private theorem add4 (R : InvRing) (a b c d : R.Carrier) : R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by rw [R.add_assoc a b, ← R.add_assoc b c d, R.add_comm b c, R.add_assoc c b d, ← R.add_assoc a c]
private theorem mul_zero (R : InvRing) (a : R.Carrier) : R.mul a R.zero = R.zero := add_left_cancel R (a := R.mul a R.zero) (by rw [← R.left_distrib, R.add_zero, R.add_zero])
private theorem zero_mul (R : InvRing) (a : R.Carrier) : R.mul R.zero a = R.zero := by rw [R.mul_comm, mul_zero]
private theorem neg_eq (R : InvRing) {a b : R.Carrier} (h : R.add a b = R.zero) : b = R.neg a := add_left_cancel R (a := a) (by rw [h, R.add_neg_cancel])
private theorem neg_zero (R : InvRing) : R.neg R.zero = R.zero := (neg_eq R (R.add_zero R.zero)).symm
private theorem mul_neg (R : InvRing) (a b : R.Carrier) : R.mul a (R.neg b) = R.neg (R.mul a b) := neg_eq R (by rw [← R.left_distrib, R.add_neg_cancel, mul_zero])
private theorem neg_mul (R : InvRing) (a b : R.Carrier) : R.mul (R.neg a) b = R.neg (R.mul a b) := by rw [R.mul_comm, mul_neg, R.mul_comm]
private theorem star_neg (R : InvRing) (a : R.Carrier) : R.star (R.neg a) = R.neg (R.star a) := neg_eq R (by rw [← R.star_add, R.add_neg_cancel, R.star_zero])
private theorem matSum_congr (R : InvRing) {n : Nat} {f g : Fin n → R.Carrier} (h : ∀ i, f i = g i) : matSum R n f = matSum R n g := by rw [funext h]
private theorem matSum_zero (R : InvRing) : ∀ n, matSum R n (fun _ => R.zero) = R.zero | 0 => rfl | n + 1 => by dsimp [matSum]; rw [matSum_zero R n, R.add_zero]
private theorem matSum_add (R : InvRing) : ∀ n (f g : Fin n → R.Carrier), matSum R n (fun i => R.add (f i) (g i)) = R.add (matSum R n f) (matSum R n g)
  | 0, _, _ => (R.add_zero R.zero).symm | n + 1, f, g => by dsimp [matSum]; rw [matSum_add R n, add4]
private theorem matSum_neg (R : InvRing) (n : Nat) (f : Fin n → R.Carrier) : matSum R n (fun i => R.neg (f i)) = R.neg (matSum R n f) := neg_eq R (by rw [← matSum_add, matSum_congr R (fun i => R.add_neg_cancel (f i)), matSum_zero])
private theorem matSum_mul_left (R : InvRing) (c : R.Carrier) : ∀ n (f : Fin n → R.Carrier), R.mul c (matSum R n f) = matSum R n (fun i => R.mul c (f i))
  | 0, _ => mul_zero R c | n + 1, f => by dsimp [matSum]; rw [R.left_distrib, matSum_mul_left R c n]
private theorem matSum_mul_right (R : InvRing) (c : R.Carrier) (n : Nat) (f : Fin n → R.Carrier) : R.mul (matSum R n f) c = matSum R n (fun i => R.mul (f i) c) := by rw [R.mul_comm, matSum_mul_left]; exact matSum_congr R (fun i => R.mul_comm c (f i))
private theorem matSum_star (R : InvRing) : ∀ n (f : Fin n → R.Carrier), R.star (matSum R n f) = matSum R n (fun i => R.star (f i))
  | 0, _ => R.star_zero | n + 1, f => by dsimp [matSum]; rw [R.star_add, matSum_star R n]
private theorem matSum_comm (R : InvRing) : ∀ m n (f : Fin m → Fin n → R.Carrier), matSum R m (fun i => matSum R n (fun j => f i j)) = matSum R n (fun j => matSum R m (fun i => f i j))
  | 0, n, _ => (matSum_zero R n).symm | m + 1, n, f => by dsimp [matSum]; rw [matSum_comm R m n, ← matSum_add]
private theorem matSum_single (R : InvRing) : ∀ n (k : Fin n) (f : Fin n → R.Carrier), matSum R n (fun i => if i = k then f i else R.zero) = f k
  | 0, k, _ => Fin.elim0 k
  | n + 1, k, f => by
    dsimp [matSum]; cases Nat.lt_or_ge k.1 n with
    | inl hk =>
      rw [if_neg (fun h => by have := congrArg Fin.val h; dsimp at this; omega), R.add_zero]
      have h1 : (matSum R n fun i => if (⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self n)⟩ : Fin (n + 1)) = k then f ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self n)⟩ else R.zero) = matSum R n fun i => if i = ⟨k.1, hk⟩ then f ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self n)⟩ else R.zero :=
        matSum_congr R (fun i => if hi : i = ⟨k.1, hk⟩ then by subst hi; simp only [↓reduceIte]
            else by rw [if_neg (fun h => hi (Fin.ext (congrArg (Fin.val : Fin (n + 1) → Nat) h))), if_neg hi])
      rw [h1]
      exact matSum_single R n ⟨k.1, hk⟩ (fun i => f ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self n)⟩)
    | inr hk =>
      have hkn : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = k := Fin.ext (by dsimp; omega)
      rw [if_pos hkn, matSum_congr R (fun i => if_neg (fun h => by have := congrArg Fin.val h; dsimp at this; omega)), matSum_zero, R.zero_add, hkn]
private theorem matSum_split (R : InvRing) (p : Nat) : ∀ q (f : Fin (p + q) → R.Carrier),
    matSum R (p + q) f = R.add (matSum R p (fun i => f ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right p q)⟩)) (matSum R q (fun j => f ⟨p + j.1, Nat.add_lt_add_left j.2 p⟩))
  | 0, _ => (R.add_zero _).symm | q + 1, f => by dsimp [matSum]; rw [matSum_split R p q, R.add_assoc]
private theorem matSum_map {R S : InvRing} (ε : InvRingHom R S) : ∀ n (f : Fin n → R.Carrier), ε.toFun (matSum R n f) = matSum S n (fun i => ε.toFun (f i))
  | 0, _ => ε.map_zero | n + 1, f => by dsimp [matSum]; rw [ε.map_add, matSum_map ε n]
private theorem matMul_assoc (R : InvRing) {p q r s : Nat} (A : Mat R p q) (B : Mat R q r) (C : Mat R r s) : matMul R (matMul R A B) C = matMul R A (matMul R B C) := by
  funext i l; dsimp [matMul]; rw [matSum_congr R (fun k => matSum_mul_right R (C k l) q _), matSum_comm]
  exact matSum_congr R (fun j => by rw [matSum_mul_left]; exact matSum_congr R (fun k => R.mul_assoc _ _ _))
private theorem matMul_id_left (R : InvRing) {p q : Nat} (A : Mat R p q) : matMul R (matId R p) A = A := by
  funext i k; dsimp [matMul, matId]
  have h1 : (matSum R p fun j => R.mul (if i = j then R.one else R.zero) (A j k)) = matSum R p fun j => if j = i then A j k else R.zero :=
    matSum_congr R (fun j => if h : i = j then by subst h; simp only [↓reduceIte, R.one_mul] else by rw [if_neg h, if_neg (fun h' => h h'.symm), zero_mul])
  rw [h1]
  exact matSum_single R p i (fun j => A j k)
private theorem matMul_id_right (R : InvRing) {p q : Nat} (A : Mat R p q) : matMul R A (matId R q) = A := by
  funext i k; dsimp [matMul, matId]
  have h1 : (matSum R q fun j => R.mul (A i j) (if j = k then R.one else R.zero)) = matSum R q fun j => if j = k then A i j else R.zero :=
    matSum_congr R (fun j => if h : j = k then by subst h; rw [if_pos rfl, if_pos rfl, R.mul_one] else by rw [if_neg h, if_neg h, mul_zero])
  rw [h1]
  exact matSum_single R q k (fun j => A i j)
private theorem matMul_zero_left (R : InvRing) {p q r : Nat} (A : Mat R q r) : matMul R (matZero R p q) A = matZero R p r := by funext i k; dsimp [matMul, matZero]; rw [matSum_congr R (fun j => zero_mul R (A j k)), matSum_zero]
private theorem matMul_zero_right (R : InvRing) {p q r : Nat} (A : Mat R p q) : matMul R A (matZero R q r) = matZero R p r := by funext i k; dsimp [matMul, matZero]; rw [matSum_congr R (fun j => mul_zero R (A i j)), matSum_zero]
private theorem matMul_neg_left (R : InvRing) {p q r : Nat} (A : Mat R p q) (B : Mat R q r) : matMul R (matNeg R A) B = matNeg R (matMul R A B) := by funext i k; dsimp [matMul, matNeg]; rw [matSum_congr R (fun j => neg_mul R (A i j) (B j k)), matSum_neg]
private theorem matMul_neg_right (R : InvRing) {p q r : Nat} (A : Mat R p q) (B : Mat R q r) : matMul R A (matNeg R B) = matNeg R (matMul R A B) := by funext i k; dsimp [matMul, matNeg]; rw [matSum_congr R (fun j => mul_neg R (A i j) (B j k)), matSum_neg]
private theorem matAdd_zero_left (R : InvRing) {p q : Nat} (A : Mat R p q) : matAdd R (matZero R p q) A = A := funext (fun i => funext (fun j => R.zero_add (A i j)))
private theorem matAdd_zero_right (R : InvRing) {p q : Nat} (A : Mat R p q) : matAdd R A (matZero R p q) = A := funext (fun i => funext (fun j => R.add_zero (A i j)))
private theorem matAdd_neg_cancel (R : InvRing) {p q : Nat} (A : Mat R p q) : matAdd R A (matNeg R A) = matZero R p q := funext (fun i => funext (fun j => R.add_neg_cancel (A i j)))
private theorem matNeg_add_cancel (R : InvRing) {p q : Nat} (A : Mat R p q) : matAdd R (matNeg R A) A = matZero R p q := funext (fun i => funext (fun j => neg_add_cancel R (A i j)))
private theorem matNeg_zero (R : InvRing) (p q : Nat) : matNeg R (matZero R p q) = matZero R p q := funext (fun _ => funext (fun _ => neg_zero R))
private theorem matDag_invol (R : InvRing) {p q : Nat} (A : Mat R p q) : matDag R (matDag R A) = A := funext (fun i => funext (fun j => R.star_invol (A i j)))
private theorem matDag_zero (R : InvRing) (p q : Nat) : matDag R (matZero R p q) = matZero R q p := funext (fun _ => funext (fun _ => R.star_zero))
private theorem matDag_neg (R : InvRing) {p q : Nat} (A : Mat R p q) : matDag R (matNeg R A) = matNeg R (matDag R A) := funext (fun i => funext (fun j => star_neg R (A j i)))
private theorem matDag_id (R : InvRing) (n : Nat) : matDag R (matId R n) = matId R n := by funext i j; dsimp [matDag, matId]; exact if h : j = i then by subst h; simp only [↓reduceIte, R.star_one] else by rw [if_neg h, if_neg (fun h' => h h'.symm), R.star_zero]
private theorem matDag_mul (R : InvRing) {p q r : Nat} (A : Mat R p q) (B : Mat R q r) : matDag R (matMul R A B) = matMul R (matDag R B) (matDag R A) := by funext k i; dsimp [matDag, matMul]; rw [matSum_star]; exact matSum_congr R (fun j => by rw [R.star_mul, R.mul_comm])
private theorem matDag_blockMat (R : InvRing) {p q : Nat} (X : Mat R p p) (Y : Mat R p q) (W : Mat R q p) (Z : Mat R q q) :
    matDag R (blockMat R X Y W Z) = blockMat R (matDag R X) (matDag R W) (matDag R Y) (matDag R Z) := by
  funext i j; dsimp [matDag, blockMat]; cases Nat.lt_or_ge i.1 p with
  | inl hi => cases Nat.lt_or_ge j.1 p with | inl hj => simp only [dif_pos hi, dif_pos hj] | inr hj => simp only [dif_pos hi, dif_neg (Nat.not_lt.mpr hj)]
  | inr hi => cases Nat.lt_or_ge j.1 p with | inl hj => simp only [dif_neg (Nat.not_lt.mpr hi), dif_pos hj] | inr hj => simp only [dif_neg (Nat.not_lt.mpr hi), dif_neg (Nat.not_lt.mpr hj)]
private theorem blockMat_id (R : InvRing) (p q : Nat) : blockMat R (matId R p) (matZero R p q) (matZero R q p) (matId R q) = matId R (p + q) := by
  funext i j; dsimp [blockMat, matId, matZero]; cases Nat.lt_or_ge i.1 p with
  | inl hi => cases Nat.lt_or_ge j.1 p with
    | inl hj => rw [dif_pos hi, dif_pos hj]; have hij : (⟨i.1, hi⟩ : Fin p) = ⟨j.1, hj⟩ ↔ i = j := ⟨fun h' => Fin.ext (congrArg (Fin.val : Fin p → Nat) h'), fun h' => Fin.ext (congrArg (Fin.val : Fin (p + q) → Nat) h')⟩; simp only [hij]
    | inr hj => rw [dif_pos hi, dif_neg (Nat.not_lt.mpr hj), if_neg (fun h => by have := congrArg Fin.val h; omega)]
  | inr hi => cases Nat.lt_or_ge j.1 p with
    | inl hj => rw [dif_neg (Nat.not_lt.mpr hi), dif_pos hj, if_neg (fun h => by have := congrArg Fin.val h; omega)]
    | inr hj => rw [dif_neg (Nat.not_lt.mpr hi), dif_neg (Nat.not_lt.mpr hj)]; exact if h : i = j then by subst h; rw [if_pos rfl, if_pos rfl] else by rw [if_neg (fun h' => h (Fin.ext (by have := congrArg Fin.val h'; dsimp at this; omega))), if_neg h]
private theorem matMul_blockMat (R : InvRing) {p q : Nat} (A₁ B₁ : Mat R p p) (A₂ B₂ : Mat R p q) (A₃ B₃ : Mat R q p) (A₄ B₄ : Mat R q q) :
    matMul R (blockMat R A₁ A₂ A₃ A₄) (blockMat R B₁ B₂ B₃ B₄) =
    blockMat R (matAdd R (matMul R A₁ B₁) (matMul R A₂ B₃)) (matAdd R (matMul R A₁ B₂) (matMul R A₂ B₄))
               (matAdd R (matMul R A₃ B₁) (matMul R A₄ B₃)) (matAdd R (matMul R A₃ B₂) (matMul R A₄ B₄)) := by
  funext i k; dsimp [matMul]; rw [matSum_split R p q]
  have hsub : ∀ (j : Fin q) (pf : p + j.1 - p < q), (⟨p + j.1 - p, pf⟩ : Fin q) = j := fun j _ => Fin.ext (Nat.add_sub_cancel_left p j.1)
  cases Nat.lt_or_ge i.1 p with
  | inl hi => cases Nat.lt_or_ge k.1 p with
    | inl hk => dsimp only [blockMat, matAdd]; rw [dif_pos hi, dif_pos hk]; exact congrArg₂ R.add (matSum_congr R (fun j => by simp only [dif_pos hi, dif_pos j.2, dif_pos hk])) (matSum_congr R (fun j => by have hnp : ¬ (p + j.1 < p) := (by omega); simp only [dif_pos hi, dif_neg hnp, dif_pos hk, hsub]))
    | inr hk => have hnk : ¬ (k.1 < p) := Nat.not_lt.mpr hk; dsimp only [blockMat, matAdd]; rw [dif_pos hi, dif_neg hnk]; exact congrArg₂ R.add (matSum_congr R (fun j => by simp only [dif_pos hi, dif_pos j.2, dif_neg hnk])) (matSum_congr R (fun j => by have hnp : ¬ (p + j.1 < p) := (by omega); simp only [dif_pos hi, dif_neg hnp, dif_neg hnk, hsub]))
  | inr hi =>
    have hni : ¬ (i.1 < p) := Nat.not_lt.mpr hi
    cases Nat.lt_or_ge k.1 p with
    | inl hk => dsimp only [blockMat, matAdd]; rw [dif_neg hni, dif_pos hk]; exact congrArg₂ R.add (matSum_congr R (fun j => by simp only [dif_neg hni, dif_pos j.2, dif_pos hk])) (matSum_congr R (fun j => by have hnp : ¬ (p + j.1 < p) := (by omega); simp only [dif_neg hni, dif_neg hnp, dif_pos hk, hsub]))
    | inr hk => have hnk : ¬ (k.1 < p) := Nat.not_lt.mpr hk; dsimp only [blockMat, matAdd]; rw [dif_neg hni, dif_neg hnk]; exact congrArg₂ R.add (matSum_congr R (fun j => by simp only [dif_neg hni, dif_pos j.2, dif_neg hnk])) (matSum_congr R (fun j => by have hnp : ¬ (p + j.1 < p) := (by omega); simp only [dif_neg hni, dif_neg hnp, dif_neg hnk, hsub]))

private theorem schur_to_stab (R : InvRing) {M N : HermMat R} (h : CongSchurEquiv R M N) : CongStabEquiv R M N := by
  induction h with
  | refl M => exact CongStabEquiv.refl M | symm _ ih => exact CongStabEquiv.symm ih
  | trans _ _ ih1 ih2 => exact CongStabEquiv.trans ih1 ih2 | cong M hM A hA hC => exact CongStabEquiv.cong M hM A hA hC
  | @schur p q X Y Z Zinv hB hS hZL hZR =>
    have hZ : IsHermitian R Z := by
      funext i j; have h := congrFun (congrFun hB ⟨p + i.1, Nat.add_lt_add_left i.2 p⟩) ⟨p + j.1, Nat.add_lt_add_left j.2 p⟩
      dsimp [matDag, blockMat] at h; have hi : ¬ (p + i.1 < p) := (by omega); have hj : ¬ (p + j.1 < p) := (by omega)
      have hfi : ∀ pf, (⟨p + i.1 - p, pf⟩ : Fin q) = i := fun _ => Fin.ext (Nat.add_sub_cancel_left p i.1)
      have hfj : ∀ pf, (⟨p + j.1 - p, pf⟩ : Fin q) = j := fun _ => Fin.ext (Nat.add_sub_cancel_left p j.1)
      simp only [dif_neg hi, dif_neg hj, hfi, hfj] at h; exact h
    have hZinvH : matDag R Zinv = Zinv :=
      calc matDag R Zinv = matMul R (matDag R Zinv) (matMul R Z Zinv) := by rw [hZL, matMul_id_right]
        _ = matMul R (matMul R (matDag R Zinv) Z) Zinv := (matMul_assoc R (matDag R Zinv) Z Zinv).symm
        _ = matMul R (matMul R (matDag R Zinv) (matDag R Z)) Zinv := by rw [hZ]
        _ = matMul R (matDag R (matMul R Z Zinv)) Zinv := by rw [← matDag_mul]
        _ = Zinv := by rw [hZL, matDag_id, matMul_id_left]
    let K : Mat R q p := matMul R Zinv (matDag R Y)
    let U : Mat R (p + q) (p + q) := blockMat R (matId R p) (matZero R p q) (matNeg R K) (matId R q)
    let Uinv : Mat R (p + q) (p + q) := blockMat R (matId R p) (matZero R p q) K (matId R q)
    have hUinv : IsInv R U := ⟨Uinv, by
      dsimp [U, Uinv]; rw [matMul_blockMat]; simp only [matMul_id_left, matMul_id_right, matMul_zero_left, matMul_zero_right, matAdd_zero_right, matAdd_zero_left, matNeg_add_cancel]; exact blockMat_id R p q, by
      dsimp [U, Uinv]; rw [matMul_blockMat]; simp only [matMul_id_left, matMul_id_right, matMul_zero_left, matMul_zero_right, matAdd_zero_right, matAdd_zero_left, matAdd_neg_cancel]; exact blockMat_id R p q⟩
    have hDagK : matDag R K = matMul R Y Zinv := by dsimp [K]; rw [matDag_mul, matDag_invol, hZinvH]
    have hTR : matAdd R (matMul R (matId R p) Y) (matMul R (matNeg R (matMul R Y Zinv)) Z) = matZero R p q := by rw [matMul_id_left, matMul_neg_left, matMul_assoc, hZR, matMul_id_right, matAdd_neg_cancel]
    have hBL : matAdd R (matMul R (matDag R Y) (matId R p)) (matMul R Z (matNeg R K)) = matZero R q p := by dsimp [K]; rw [matMul_id_right, matMul_neg_right, ← matMul_assoc, hZL, matMul_id_left, matAdd_neg_cancel]
    have hUMU : matMul R (matMul R (matDag R U) (blockMat R X Y (matDag R Y) Z)) U = diagBlock R (schurComp R X Y Zinv) Z := by
      have hDagU : matDag R U = blockMat R (matId R p) (matNeg R (matMul R Y Zinv)) (matZero R q p) (matId R q) := by dsimp [U]; rw [matDag_blockMat, matDag_id, matDag_id, matDag_zero, matDag_neg, hDagK]
      rw [hDagU, matMul_blockMat]; rw [hTR]; simp only [matMul_id_left, matMul_zero_left, matAdd_zero_left, matMul_neg_left]
      dsimp [U]; rw [matMul_blockMat]; rw [hBL]; simp only [matMul_id_right, matMul_zero_left, matMul_zero_right, matAdd_zero_right, matAdd_zero_left]; rfl
    have hD : IsHermitian R (diagBlock R (schurComp R X Y Zinv) Z) := by dsimp [IsHermitian, diagBlock]; rw [matDag_blockMat, hS, hZ, matDag_zero, matDag_zero]
    have hC : IsHermitian R (matMul R (matMul R (matDag R U) (blockMat R X Y (matDag R Y) Z)) U) := by rw [hUMU]; exact hD
    have h1 := CongStabEquiv.cong (blockMat R X Y (matDag R Y) Z) hB U hUinv hC
    have hEq : (⟨p + q, ⟨matMul R (matMul R (matDag R U) (blockMat R X Y (matDag R Y) Z)) U, hC⟩⟩ : HermMat R) = ⟨p + q, ⟨diagBlock R (schurComp R X Y Zinv) Z, hD⟩⟩ := by congr 1; exact Subtype.ext hUMU
    rw [hEq] at h1; exact CongStabEquiv.trans h1 (CongStabEquiv.stab (schurComp R X Y Zinv) Z hS hZ hD ⟨Zinv, hZL, hZR⟩)

private theorem stab_to_schur (R : InvRing) {M N : HermMat R} (h : CongStabEquiv R M N) : CongSchurEquiv R M N := by
  induction h with
  | refl M => exact CongSchurEquiv.refl M | symm _ ih => exact CongSchurEquiv.symm ih
  | trans _ _ ih1 ih2 => exact CongSchurEquiv.trans ih1 ih2 | cong M hM A hA hC => exact CongSchurEquiv.cong M hM A hA hC
  | @stab p q X Z hX hZ hD hZinv =>
    cases hZinv with | intro Zinv hZZ =>
      have hB : blockMat R X (matZero R p q) (matDag R (matZero R p q)) Z = diagBlock R X Z := by dsimp [diagBlock]; rw [matDag_zero]
      have hS : schurComp R X (matZero R p q) Zinv = X := by dsimp [schurComp, matSub]; rw [matMul_zero_left, matMul_zero_left, matNeg_zero, matAdd_zero_right]
      have hBh : IsHermitian R (blockMat R X (matZero R p q) (matDag R (matZero R p q)) Z) := by rw [hB]; exact hD
      have hSh : IsHermitian R (schurComp R X (matZero R p q) Zinv) := by rw [hS]; exact hX
      have hStep := CongSchurEquiv.schur X (matZero R p q) Z Zinv hBh hSh hZZ.1 hZZ.2
      have h1 : (⟨p + q, ⟨blockMat R X (matZero R p q) (matDag R (matZero R p q)) Z, hBh⟩⟩ : HermMat R) = ⟨p + q, ⟨diagBlock R X Z, hD⟩⟩ := by congr 1; exact Subtype.ext hB
      have h2 : (⟨p, ⟨schurComp R X (matZero R p q) Zinv, hSh⟩⟩ : HermMat R) = ⟨p, ⟨X, hX⟩⟩ := by congr 1; exact Subtype.ext hS
      rw [h1, h2] at hStep; exact hStep

private theorem herm_eq {R : InvRing} {m n : Nat} (h : m = n) {M : Mat R m m} {N : Mat R n n} (hM : IsHermitian R M) (hN : IsHermitian R N)
    (heq : ∀ i j : Fin m, M i j = N ⟨i.1, h ▸ i.2⟩ ⟨j.1, h ▸ j.2⟩) : (⟨m, ⟨M, hM⟩⟩ : HermMat R) = ⟨n, ⟨N, hN⟩⟩ := by
  subst h; congr 1; exact Subtype.ext (funext (fun i => funext (fun j => heq i j)))
private def mvF2 {p q : Nat} (A : Mat f2Ring p q) (v : Fin q → Bool) : Fin p → Bool := fun i => matMul f2Ring A (fun j (_ : Fin 1) => v j) i ⟨0, Nat.zero_lt_one⟩
private theorem mvF2_mul {p q r : Nat} (A : Mat f2Ring p q) (B : Mat f2Ring q r) (v : Fin r → Bool) : mvF2 (matMul f2Ring A B) v = mvF2 A (mvF2 B v) := funext (fun i => congrFun (congrFun (matMul_assoc f2Ring A B (fun j _ => v j)) i) ⟨0, Nat.zero_lt_one⟩)
private theorem mvF2_id {n : Nat} (v : Fin n → Bool) : mvF2 (matId f2Ring n) v = v := funext (fun i => congrFun (congrFun (matMul_id_left f2Ring (fun j (_ : Fin 1) => v j)) i) ⟨0, Nat.zero_lt_one⟩)
private theorem mvF2_zero_vec {p q : Nat} (A : Mat f2Ring p q) : mvF2 A (fun _ => false) = fun _ => false := funext (fun i => congrFun (congrFun (matMul_zero_right f2Ring (r := 1) A) i) ⟨0, Nat.zero_lt_one⟩)
private theorem mapMat_mul {R S : InvRing} (ε : InvRingHom R S) {p q r : Nat} (A : Mat R p q) (B : Mat R q r) : mapMat ε (matMul R A B) = matMul S (mapMat ε A) (mapMat ε B) := by funext i k; dsimp [mapMat, matMul]; rw [matSum_map]; exact matSum_congr S (fun j => ε.map_mul (A i j) (B j k))
private theorem mapMat_id {R S : InvRing} (ε : InvRingHom R S) (n : Nat) : mapMat ε (matId R n) = matId S n := by funext i j; dsimp [mapMat, matId]; exact if h : i = j then by rw [if_pos h, if_pos h, ε.map_one] else by rw [if_neg h, if_neg h, ε.map_zero]
private theorem mapMat_dag {R S : InvRing} (ε : InvRingHom R S) {p q : Nat} (A : Mat R p q) : mapMat ε (matDag R A) = matDag S (mapMat ε A) := funext (fun i => funext (fun j => ε.map_star (A j i)))
private theorem mapMat_diagBlock {R S : InvRing} (ε : InvRingHom R S) {p q : Nat} (X : Mat R p p) (Z : Mat R q q) : mapMat ε (diagBlock R X Z) = diagBlock S (mapMat ε X) (mapMat ε Z) := by
  funext i j; dsimp [mapMat, diagBlock, blockMat, matZero]; cases Nat.lt_or_ge i.1 p with
  | inl hi => cases Nat.lt_or_ge j.1 p with | inl hj => simp only [dif_pos hi, dif_pos hj] | inr hj => simp only [dif_pos hi, dif_neg (Nat.not_lt.mpr hj), ε.map_zero]
  | inr hi => cases Nat.lt_or_ge j.1 p with | inl hj => simp only [dif_neg (Nat.not_lt.mpr hi), dif_pos hj, ε.map_zero] | inr hj => simp only [dif_neg (Nat.not_lt.mpr hi), dif_neg (Nat.not_lt.mpr hj)]

private theorem ker_invariant (R : InvRing) (ε : InvRingHom R f2Ring) {M N : HermMat R} (h : CongStabEquiv R M N) :
    Nonempty (Equiv { v : Fin M.1 → Bool // inKerF2 (mapMat ε M.2.1) v } { w : Fin N.1 → Bool // inKerF2 (mapMat ε N.2.1) w }) := by
  induction h with
  | refl _ => exact ⟨Equiv.refl _⟩ | symm _ ih => exact let ⟨e⟩ := ih; ⟨e.symm⟩ | trans _ _ ih1 ih2 => exact let ⟨e1⟩ := ih1; let ⟨e2⟩ := ih2; ⟨e1.trans e2⟩
  | @cong n M _ A hA _ =>
    cases hA with | intro B hAB =>
      let M' := mapMat ε M; let A' := mapMat ε A; let B' := mapMat ε B
      have h1 : matMul f2Ring A' B' = matId f2Ring n := by rw [← mapMat_mul, hAB.1, mapMat_id]
      have h2 : matMul f2Ring B' A' = matId f2Ring n := by rw [← mapMat_mul, hAB.2, mapMat_id]
      have h3 : matMul f2Ring (matDag f2Ring B') (matDag f2Ring A') = matId f2Ring n := by rw [← matDag_mul, h1, matDag_id]
      have hC' : mapMat ε (matMul R (matMul R (matDag R A) M) A) = matMul f2Ring (matMul f2Ring (matDag f2Ring A') M') A' := by rw [mapMat_mul, mapMat_mul, mapMat_dag]
      refine ⟨{
        toFun := fun ⟨v, hv⟩ => ⟨mvF2 B' v, fun i => by
          have hv' : mvF2 M' v = fun _ => false := funext hv
          exact congrFun (by rw [hC', mvF2_mul, ← mvF2_mul A' B', h1, mvF2_id, mvF2_mul, hv', mvF2_zero_vec] : mvF2 (mapMat ε (matMul R (matMul R (matDag R A) M) A)) (mvF2 B' v) = fun _ => false) i⟩
        invFun := fun ⟨w, hw⟩ => ⟨mvF2 A' w, fun i => by
          have hw' : mvF2 (matMul f2Ring (matMul f2Ring (matDag f2Ring A') M') A') w = fun _ => false := by rw [← hC']; exact funext hw
          have h0 : mvF2 M' (mvF2 A' w) = fun _ => false :=
            calc mvF2 M' (mvF2 A' w) = mvF2 (matId f2Ring n) (mvF2 M' (mvF2 A' w)) := (mvF2_id _).symm
              _ = mvF2 (matMul f2Ring (matDag f2Ring B') (matDag f2Ring A')) (mvF2 M' (mvF2 A' w)) := by rw [← h3]
              _ = mvF2 (matDag f2Ring B') (mvF2 (matDag f2Ring A') (mvF2 M' (mvF2 A' w))) := mvF2_mul (matDag f2Ring B') (matDag f2Ring A') _
              _ = mvF2 (matDag f2Ring B') (mvF2 (matMul f2Ring (matMul f2Ring (matDag f2Ring A') M') A') w) := by rw [← mvF2_mul (matDag f2Ring A') M', ← mvF2_mul (matMul f2Ring (matDag f2Ring A') M') A']
              _ = fun _ => false := by rw [hw', mvF2_zero_vec]
          change mvF2 M' (mvF2 A' w) i = false; exact congrFun h0 i⟩
        left_inv := fun ⟨v, _⟩ => Subtype.ext (by dsimp; rw [← mvF2_mul, h1, mvF2_id])
        right_inv := fun ⟨w, _⟩ => Subtype.ext (by dsimp; rw [← mvF2_mul, h2, mvF2_id]) }⟩
  | @stab p q X Z _ _ _ hZinv =>
    cases hZinv with | intro B hZB =>
      let X' := mapMat ε X; let Z' := mapMat ε Z; let B' := mapMat ε B
      have hBZ : matMul f2Ring B' Z' = matId f2Ring q := by rw [← mapMat_mul, hZB.2, mapMat_id]
      have hD' : mapMat ε (diagBlock R X Z) = diagBlock f2Ring X' Z' := mapMat_diagBlock ε X Z
      have hL : ∀ (u : Fin (p + q) → Bool) (i : Fin p), mvF2 (diagBlock f2Ring X' Z') u ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right p q)⟩ = mvF2 X' (fun j => u ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right p q)⟩) i := by
        intro u i; dsimp [mvF2, matMul]; rw [matSum_split f2Ring p q]
        have h1 : (matSum f2Ring p fun j => f2Ring.mul (diagBlock f2Ring X' Z' ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right p q)⟩ ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right p q)⟩) (u ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right p q)⟩)) = matSum f2Ring p fun j => f2Ring.mul (X' i j) (u ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right p q)⟩) :=
          matSum_congr f2Ring (fun j => by dsimp [diagBlock, blockMat]; rw [dif_pos i.2, dif_pos j.2])
        have h2' : ∀ j : Fin q, f2Ring.mul (diagBlock f2Ring X' Z' ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right p q)⟩ ⟨p + j.1, Nat.add_lt_add_left j.2 p⟩) (u ⟨p + j.1, Nat.add_lt_add_left j.2 p⟩) = f2Ring.zero := fun j => by dsimp [diagBlock, blockMat, matZero]; rw [dif_pos i.2, dif_neg (by omega)]; rfl
        have h2 : (matSum f2Ring q fun j => f2Ring.mul (diagBlock f2Ring X' Z' ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right p q)⟩ ⟨p + j.1, Nat.add_lt_add_left j.2 p⟩) (u ⟨p + j.1, Nat.add_lt_add_left j.2 p⟩)) = f2Ring.zero := by
          rw [matSum_congr f2Ring h2', matSum_zero]
        rw [h1, h2, f2Ring.add_zero]
      have hR : ∀ (u : Fin (p + q) → Bool) (i : Fin q), mvF2 (diagBlock f2Ring X' Z') u ⟨p + i.1, Nat.add_lt_add_left i.2 p⟩ = mvF2 Z' (fun j => u ⟨p + j.1, Nat.add_lt_add_left j.2 p⟩) i := by
        intro u i; dsimp [mvF2, matMul]; rw [matSum_split f2Ring p q]
        have h1' : ∀ j : Fin p, f2Ring.mul (diagBlock f2Ring X' Z' ⟨p + i.1, Nat.add_lt_add_left i.2 p⟩ ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right p q)⟩) (u ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right p q)⟩) = f2Ring.zero := fun j => by dsimp [diagBlock, blockMat, matZero]; rw [dif_neg (by omega), dif_pos j.2]; rfl
        have h1 : (matSum f2Ring p fun j => f2Ring.mul (diagBlock f2Ring X' Z' ⟨p + i.1, Nat.add_lt_add_left i.2 p⟩ ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right p q)⟩) (u ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right p q)⟩)) = f2Ring.zero := by
          rw [matSum_congr f2Ring h1', matSum_zero]
        have h2 : (matSum f2Ring q fun j => f2Ring.mul (diagBlock f2Ring X' Z' ⟨p + i.1, Nat.add_lt_add_left i.2 p⟩ ⟨p + j.1, Nat.add_lt_add_left j.2 p⟩) (u ⟨p + j.1, Nat.add_lt_add_left j.2 p⟩)) = matSum f2Ring q fun j => f2Ring.mul (Z' i j) (u ⟨p + j.1, Nat.add_lt_add_left j.2 p⟩) :=
          matSum_congr f2Ring (fun j => by dsimp [diagBlock, blockMat]; rw [dif_neg (by omega), dif_neg (by omega)]; have hi : ∀ pf, (⟨p + i.1 - p, pf⟩ : Fin q) = i := fun _ => Fin.ext (Nat.add_sub_cancel_left p i.1); have hj : ∀ pf, (⟨p + j.1 - p, pf⟩ : Fin q) = j := fun _ => Fin.ext (Nat.add_sub_cancel_left p j.1); rw [hi, hj])
        rw [h1, h2, f2Ring.zero_add]
      refine ⟨{
        toFun := fun ⟨u, hu⟩ => ⟨fun j => u ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right p q)⟩, fun i => by have h0 := hu ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right p q)⟩; change mvF2 (mapMat ε (diagBlock R X Z)) u ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right p q)⟩ = false at h0; rw [hD'] at h0; exact (hL u i).symm.trans h0⟩
        invFun := fun ⟨v, hv⟩ => ⟨fun i => if hi : i.1 < p then v ⟨i.1, hi⟩ else false, fun i => by
          rw [hD']; cases Nat.lt_or_ge i.1 p with
          | inl hi =>
            have hEq := hL (fun k => if hk : k.1 < p then v ⟨k.1, hk⟩ else false) ⟨i.1, hi⟩
            change mvF2 (diagBlock f2Ring X' Z') _ i = false
            rw [show i = ⟨i.1, Nat.lt_of_lt_of_le hi (Nat.le_add_right p q)⟩ from rfl, hEq, show (fun j : Fin p => if hk : j.1 < p then v ⟨j.1, hk⟩ else false) = v from funext (fun j => by rw [dif_pos j.2])]; exact hv ⟨i.1, hi⟩
          | inr hi =>
            have hi_lt : i.1 < p + q := i.2
            have hEq := hR (fun k => if hk : k.1 < p then v ⟨k.1, hk⟩ else false) ⟨i.1 - p, by omega⟩
            have hi' : (⟨p + (i.1 - p), Nat.add_lt_add_left (by omega : i.1 - p < q) p⟩ : Fin (p + q)) = i := Fin.ext (by dsimp; omega)
            change mvF2 (diagBlock f2Ring X' Z') _ i = false
            rw [← hi', hEq, show (fun j : Fin q => if hk : p + j.1 < p then v ⟨p + j.1, hk⟩ else false) = fun _ => false from funext (fun j => by rw [dif_neg (by omega)])]; exact congrFun (mvF2_zero_vec Z') _⟩
        left_inv := fun ⟨u, hu⟩ => Subtype.ext (funext (fun i => by
          dsimp
          cases Nat.lt_or_ge i.1 p with
          | inl hi => exact dif_pos hi
          | inr hi =>
            have hi_lt : i.1 < p + q := i.2
            rw [if_neg (Nat.not_lt.mpr hi)]; let uR : Fin q → Bool := fun j => u ⟨p + j.1, Nat.add_lt_add_left j.2 p⟩
            have hZR : mvF2 Z' uR = fun _ => false := funext (fun j => by have h0 := hu ⟨p + j.1, Nat.add_lt_add_left j.2 p⟩; change mvF2 (mapMat ε (diagBlock R X Z)) u ⟨p + j.1, Nat.add_lt_add_left j.2 p⟩ = false at h0; rw [hD'] at h0; exact (hR u j).symm.trans h0)
            have huR : uR = fun _ => false := calc uR = mvF2 (matId f2Ring q) uR := (mvF2_id uR).symm
              _ = mvF2 B' (mvF2 Z' uR) := by rw [← hBZ, mvF2_mul]
              _ = fun _ => false := by rw [hZR, mvF2_zero_vec]
            have hidx : (⟨p + (i.1 - p), Nat.add_lt_add_left (by omega : i.1 - p < q) p⟩ : Fin (p + q)) = i := Fin.ext (by dsimp; omega)
            have := congrFun huR ⟨i.1 - p, by omega⟩; dsimp [uR] at this; rw [hidx] at this; exact this.symm))
        right_inv := fun ⟨v, _⟩ => Subtype.ext (funext (fun j => by have hj : j.1 < p := j.2; dsimp; exact dif_pos hj)) }⟩

private def bitsEquiv : ∀ n : Nat, Equiv (Fin n → Bool) (Fin (2 ^ n))
  | 0 => { toFun := fun _ => ⟨0, Nat.zero_lt_one⟩, invFun := fun _ => Fin.elim0, left_inv := fun f => funext (fun i => Fin.elim0 i), right_inv := fun x => Fin.ext (by have := x.2; omega) }
  | n + 1 =>
    let ih := bitsEquiv n
    { toFun := fun f => ⟨(ih (fun i => f ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self n)⟩)).1 * 2 + if f ⟨n, Nat.lt_succ_self n⟩ = true then 1 else 0, by have := (ih (fun i => f ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self n)⟩)).2; rw [Nat.pow_succ]; cases f ⟨n, Nat.lt_succ_self n⟩ <;> simp <;> omega⟩
      invFun := fun x i => if hi : i.1 < n then ih.symm ⟨x.1 / 2, by have hx : x.1 < 2 ^ n * 2 := Nat.pow_succ 2 n ▸ x.2; omega⟩ ⟨i.1, hi⟩ else decide (x.1 % 2 = 1)
      left_inv := fun f => funext (fun i => by
        dsimp; let k := ih (fun j => f ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self n)⟩); let b := f ⟨n, Nat.lt_succ_self n⟩
        cases Nat.lt_or_ge i.1 n with
        | inl hi => rw [dif_pos hi]; have hdiv : (⟨(k.1 * 2 + if b = true then 1 else 0) / 2, by have hk := k.2; cases hb : b <;> simp <;> omega⟩ : Fin (2 ^ n)) = k := Fin.ext (by cases hb : b <;> simp <;> omega); rw [hdiv]; exact congrFun (ih.left_inv _) ⟨i.1, hi⟩
        | inr hi => rw [dif_neg (Nat.not_lt.mpr hi)]; have hmod : (k.1 * 2 + if b = true then 1 else 0) % 2 = if b = true then 1 else 0 := (by cases b <;> simp); have hi' : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = i := Fin.ext (by dsimp; omega); rw [hmod, ← hi']; cases hb : b <;> simp [b, hb])
      right_inv := fun x => Fin.ext (by
        dsimp; have hsub : (fun i : Fin n => if i.1 < n then ih.symm ⟨x.1 / 2, by have hx : x.1 < 2 ^ n * 2 := Nat.pow_succ 2 n ▸ x.2; omega⟩ i else decide (x.1 % 2 = 1)) = ih.symm ⟨x.1 / 2, by have hx : x.1 < 2 ^ n * 2 := Nat.pow_succ 2 n ▸ x.2; omega⟩ := funext (fun i => dif_pos i.2)
        rw [hsub, Equiv.apply_symm_apply]; simp only [dif_neg (Nat.lt_irrefl n)]; have hpar : x.1 % 2 = 0 ∨ x.1 % 2 = 1 := (by omega)
        have hif : (if decide (x.1 % 2 = 1) = true then 1 else 0) = x.1 % 2 := (by cases hpar with | inl h0 => rw [h0]; rfl | inr h1 => rw [h1]; rfl); rw [hif]; omega) }

private theorem inj_fin_le : ∀ {m n : Nat} (f : Fin m → Fin n), (∀ a b, f a = f b → a = b) → m ≤ n
  | 0, _, _, _ => Nat.zero_le _ | _ + 1, 0, f, _ => Fin.elim0 (f ⟨0, Nat.zero_lt_succ _⟩)
  | m + 1, n + 1, f, hf => by
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let g : Fin m → Fin n := fun i => let fi := f ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self m)⟩; if h : fi.1 < n then ⟨fi.1, h⟩ else ⟨(f last).1, by have hne : fi ≠ f last := fun heq => (by have := congrArg Fin.val (hf _ _ heq); dsimp [last] at this; omega); have h1 := fi.2; have h2 := (f last).2; have : fi.1 ≠ (f last).1 := fun hval => hne (Fin.ext hval); omega⟩
    have hg : ∀ a b, g a = g b → a = b := fun a b hab => by
      dsimp [g] at hab; cases Nat.lt_or_ge (f ⟨a.1, Nat.lt_trans a.2 (Nat.lt_succ_self m)⟩).1 n with
      | inl ha => cases Nat.lt_or_ge (f ⟨b.1, Nat.lt_trans b.2 (Nat.lt_succ_self m)⟩).1 n with
        | inl hb => rw [dif_pos ha, dif_pos hb] at hab; have hval := congrArg (Fin.val : Fin n → Nat) hab; exact Fin.ext (congrArg (Fin.val : Fin (m + 1) → Nat) (hf ⟨a.1, Nat.lt_trans a.2 (Nat.lt_succ_self m)⟩ ⟨b.1, Nat.lt_trans b.2 (Nat.lt_succ_self m)⟩ (Fin.ext hval)))
        | inr hb => rw [dif_pos ha, dif_neg (Nat.not_lt.mpr hb)] at hab; have hval := congrArg (Fin.val : Fin n → Nat) hab; have h0 := congrArg (Fin.val : Fin (m + 1) → Nat) (hf ⟨a.1, Nat.lt_trans a.2 (Nat.lt_succ_self m)⟩ last (Fin.ext hval)); dsimp [last] at h0; omega
      | inr ha => cases Nat.lt_or_ge (f ⟨b.1, Nat.lt_trans b.2 (Nat.lt_succ_self m)⟩).1 n with
        | inl hb => rw [dif_neg (Nat.not_lt.mpr ha), dif_pos hb] at hab; have hval := congrArg (Fin.val : Fin n → Nat) hab; have h0 := congrArg (Fin.val : Fin (m + 1) → Nat) (hf ⟨b.1, Nat.lt_trans b.2 (Nat.lt_succ_self m)⟩ last (Fin.ext hval.symm)); dsimp [last] at h0; omega
        | inr hb => clear hab; have hfa : (f ⟨a.1, Nat.lt_trans a.2 (Nat.lt_succ_self m)⟩).1 < n + 1 := (f ⟨a.1, Nat.lt_trans a.2 (Nat.lt_succ_self m)⟩).2; have hfb : (f ⟨b.1, Nat.lt_trans b.2 (Nat.lt_succ_self m)⟩).1 < n + 1 := (f ⟨b.1, Nat.lt_trans b.2 (Nat.lt_succ_self m)⟩).2; exact Fin.ext (congrArg (Fin.val : Fin (m + 1) → Nat) (hf ⟨a.1, Nat.lt_trans a.2 (Nat.lt_succ_self m)⟩ ⟨b.1, Nat.lt_trans b.2 (Nat.lt_succ_self m)⟩ (Fin.ext (by omega))))
    exact Nat.succ_le_succ (inj_fin_le g hg)
private theorem pow2_pos : ∀ n, 1 ≤ 2 ^ n | 0 => Nat.le_refl 1 | n + 1 => by rw [Nat.pow_succ]; have := pow2_pos n; omega
private theorem pow2_le_imp_le : ∀ {p q : Nat}, 2 ^ p ≤ 2 ^ q → p ≤ q
  | 0, _, _ => Nat.zero_le _ | p + 1, 0, h => by rw [Nat.pow_succ] at h; have := pow2_pos p; omega
  | p + 1, q + 1, h => by rw [Nat.pow_succ, Nat.pow_succ] at h; exact Nat.succ_le_succ (pow2_le_imp_le (by omega))
private theorem zero_ker_eq (R : InvRing) (ε : InvRingHom R f2Ring) {p q : Nat} (h : CongSchurEquiv R (zeroHerm R p) (zeroHerm R q)) : p = q := by
  have ⟨e⟩ := ker_invariant R ε (schur_to_stab R h)
  have hkz : ∀ n (v : Fin n → Bool), inKerF2 (mapMat ε (zeroHerm R n).2.1) v := fun n v i => by dsimp [inKerF2, mvF2, matMul, zeroHerm, mapMat, matZero]; rw [ε.map_zero, matSum_congr f2Ring (fun j => zero_mul f2Ring (v j)), matSum_zero]; rfl
  let ep : Equiv (Fin p → Bool) { v // inKerF2 (mapMat ε (zeroHerm R p).2.1) v } := { toFun := fun v => ⟨v, hkz p v⟩, invFun := fun v => v.1, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let eqv : Equiv { w // inKerF2 (mapMat ε (zeroHerm R q).2.1) w } (Fin q → Bool) := { toFun := fun w => w.1, invFun := fun w => ⟨w, hkz q w⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let e1 : Equiv (Fin (2 ^ p)) (Fin (2 ^ q)) := ((bitsEquiv p).symm.trans ep).trans (e.trans (eqv.trans (bitsEquiv q)))
  have hpq := pow2_le_imp_le (inj_fin_le e1.toFun (fun a b hab => by have := congrArg e1.invFun hab; rw [e1.left_inv, e1.left_inv] at this; exact this))
  have hqp := pow2_le_imp_le (inj_fin_le e1.invFun (fun a b hab => by have := congrArg e1.toFun hab; rw [e1.right_inv, e1.right_inv] at this; exact this))
  omega

private theorem inv_collapse (R : InvRing) (n : Nat) (Z : Mat R n n) (hZ : IsHermitian R Z)
    (hZinv : IsInv R Z) : CongSchurEquiv R ⟨n, ⟨Z, hZ⟩⟩ (zeroHerm R 0) := by
  have hX : IsHermitian R (matZero R 0 0) := funext (fun _ => funext (fun _ => R.star_zero))
  have hD : IsHermitian R (diagBlock R (matZero R 0 0) Z) := by dsimp [IsHermitian, diagBlock]; rw [matDag_blockMat, hX, hZ, matDag_zero, matDag_zero]
  have hStab := CongStabEquiv.stab (matZero R 0 0) Z hX hZ hD hZinv
  have hEq : (⟨0 + n, ⟨diagBlock R (matZero R 0 0) Z, hD⟩⟩ : HermMat R) = ⟨n, ⟨Z, hZ⟩⟩ :=
    herm_eq (Nat.zero_add n) hD hZ (fun i j => by simp [diagBlock, blockMat])
  rw [hEq] at hStab; exact stab_to_schur R hStab

end OMA.P_mo_508770

theorem OMA.solution : type_of% @OMA.S_mo_508770.main :=
  ⟨fun R _ _ => ⟨OMA.P_mo_508770.schur_to_stab R, OMA.P_mo_508770.stab_to_schur R⟩,
   OMA.P_mo_508770.inv_collapse,
   fun R ε _ _ h => OMA.P_mo_508770.ker_invariant R ε (OMA.P_mo_508770.schur_to_stab R h),
   fun R ε _ _ h => OMA.P_mo_508770.zero_ker_eq R ε h,
   fun _ _ h => OMA.P_mo_508770.zero_ker_eq OMA.S_mo_508770.f2Ring
     ⟨id, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩ h⟩
