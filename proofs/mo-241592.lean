import OMAStatements.S_mo_241592

namespace OMA.P_mo_241592

open OMA.S_mo_241592

/-! ### Helper 1: Constructive Finite Sums and Integer Matrix Algebra -/

private theorem finSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h ⟨m, Nat.lt_succ_self m⟩]

private theorem finSum_zero {n : Nat} : finSum (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [finSum, ih, Int.add_zero]

private theorem finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum, ih]
    omega

private theorem finSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ m ih =>
    simp only [finSum, ih, Int.mul_add]

private theorem finSum_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => simp [finSum]
  | succ m ih =>
    simp only [finSum, ih, Int.add_mul]

private theorem finSum_comm {n m : Nat} (f : Fin n → Fin m → Int) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [finSum]
    exact (finSum_zero).symm
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j), ← finSum_add]

private theorem finSum_ite_eq {n : Nat} (a : Fin n) (f : Fin n → Int) :
    finSum (fun i => if i = a then f i else 0) = f a := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ m ih =>
    simp only [finSum]
    by_cases ha : a.val = m
    · have ha_eq : a = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext ha
      subst ha_eq
      have h0 : finSum (fun i : Fin m =>
          if i.castSucc = ⟨m, Nat.lt_succ_self m⟩ then f i.castSucc else 0) = 0 := by
        rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero
        · intro i
          have hne : i.castSucc ≠ ⟨m, Nat.lt_succ_self m⟩ := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp [hne]
      rw [h0]
      simp
    · have hlt : a.val < m := by omega
      let a' : Fin m := ⟨a.val, hlt⟩
      have ha_eq : a = a'.castSucc := Fin.ext rfl
      have hne_last : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ a := by
        intro h; have := congrArg Fin.val h; exact ha this.symm
      rw [if_neg hne_last, Int.add_zero]
      have hcong : finSum (fun i : Fin m => if i.castSucc = a then f i.castSucc else 0) =
          finSum (fun i : Fin m => if i = a' then f i.castSucc else 0) := by
        refine finSum_congr fun i => ?_
        have hiff : i.castSucc = a ↔ i = a' := by
          constructor
          · intro h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro h; rw [h, ha_eq]
        by_cases h : i = a'
        · rw [if_pos (hiff.2 h), if_pos h]
        · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]
      rw [hcong, ih a' (fun i => f i.castSucc), ← ha_eq]

private theorem finSum_ite_eq' {n : Nat} (a : Fin n) (f : Fin n → Int) :
    finSum (fun i => if a = i then f i else 0) = f a := by
  rw [finSum_congr (g := fun i => if i = a then f i else 0)]
  · exact finSum_ite_eq a f
  · intro i
    by_cases h : a = i
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]

private theorem finSum_dvd {n : Nat} {d : Int} {f : Fin n → Int} (hf : ∀ i, d ∣ f i) :
    d ∣ finSum f := by
  induction n with
  | zero => exact Int.dvd_zero d
  | succ m ih =>
    simp only [finSum]
    exact Int.dvd_add (ih (fun i => hf i.castSucc)) (hf ⟨m, Nat.lt_succ_self m⟩)

private theorem finSum_nonneg {n : Nat} {f : Fin n → Int} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ finSum f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    simp only [finSum]
    have h1 := ih (fun i => hf i.castSucc)
    have h2 := hf ⟨m, Nat.lt_succ_self m⟩
    omega

private theorem finSum_eq_zero_of_nonneg {n : Nat} {f : Fin n → Int}
    (hf : ∀ i, 0 ≤ f i) (hsum : finSum f = 0) : ∀ i, f i = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ m ih =>
    simp only [finSum] at hsum
    have h1 : 0 ≤ finSum (fun i : Fin m => f i.castSucc) := finSum_nonneg (fun i => hf i.castSucc)
    have h2 : 0 ≤ f ⟨m, Nat.lt_succ_self m⟩ := hf ⟨m, Nat.lt_succ_self m⟩
    have hsum1 : finSum (fun i : Fin m => f i.castSucc) = 0 := by omega
    have hlast : f ⟨m, Nat.lt_succ_self m⟩ = 0 := by omega
    intro i
    by_cases hi : i.val = m
    · have : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hi
      rw [this]; exact hlast
    · have hlt : i.val < m := by omega
      exact ih (fun j => hf j.castSucc) hsum1 ⟨i.val, hlt⟩

private theorem finSum_split_at {n : Nat} (a : Fin n) (f : Fin n → Int) :
    finSum f = f a + finSum (fun i => if i = a then 0 else f i) := by
  have h : ∀ i : Fin n, f i = (if i = a then f i else 0) + (if i = a then 0 else f i) := by
    intro i; by_cases hi : i = a <;> simp [hi]
  rw [finSum_congr h, finSum_add, finSum_ite_eq]

private theorem finSum_split_two {n : Nat} {a b : Fin n} (hab : a ≠ b) (f : Fin n → Int) :
    finSum f = f a + f b + finSum (fun i => if i = a ∨ i = b then 0 else f i) := by
  rw [finSum_split_at a f]
  have h2 := finSum_split_at b (fun i => if i = a then 0 else f i)
  rw [if_neg hab.symm] at h2
  rw [h2]
  have hcong : finSum (fun i => if i = b then 0 else if i = a then 0 else f i) =
      finSum (fun i => if i = a ∨ i = b then 0 else f i) := by
    refine finSum_congr fun i => ?_
    by_cases ha : i = a <;> by_cases hb : i = b <;> simp [ha, hb]
  rw [hcong]
  omega

private theorem matMul_assoc {n : Nat} (A B C : Fin n → Fin n → Int) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  calc finSum (fun k => finSum (fun l => A i l * B l k) * C k j)
      = finSum (fun k => finSum (fun l => A i l * B l k * C k j)) := by
          refine finSum_congr fun k => (finSum_mul_right _ _).symm
    _ = finSum (fun l => finSum (fun k => A i l * B l k * C k j)) := finSum_comm _
    _ = finSum (fun l => finSum (fun k => A i l * (B l k * C k j))) := by
          refine finSum_congr fun l => finSum_congr fun k => Int.mul_assoc _ _ _
    _ = finSum (fun l => A i l * finSum (fun k => B l k * C k j)) := by
          refine finSum_congr fun l => finSum_mul_left _ _

private theorem matMul_id_left {n : Nat} (A : Fin n → Fin n → Int) :
    matMul (idMat n) A = A := by
  funext i j
  simp only [matMul, idMat]
  rw [finSum_congr (g := fun k => if i = k then A k j else 0)]
  · exact finSum_ite_eq' i (fun k => A k j)
  · intro k; by_cases h : i = k <;> simp [h]

private theorem matMul_id_right {n : Nat} (A : Fin n → Fin n → Int) :
    matMul A (idMat n) = A := by
  funext i j
  simp only [matMul, idMat]
  rw [finSum_congr (g := fun k => if k = j then A i k else 0)]
  · exact finSum_ite_eq j (fun k => A i k)
  · intro k; by_cases h : k = j <;> simp [h]

private theorem matTranspose_mul {n : Nat} (A B : Fin n → Fin n → Int) :
    matTranspose (matMul A B) = matMul (matTranspose B) (matTranspose A) := by
  funext i j
  simp only [matTranspose, matMul]
  refine finSum_congr fun k => Int.mul_comm _ _

private theorem matTranspose_id {n : Nat} : matTranspose (idMat n) = idMat n := by
  funext i j
  simp only [matTranspose, idMat]
  by_cases h : j = i
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]

/-! ### Part 1: Extended Mutation, Involution, Tropical Duality & Unimodularity -/

private theorem mutateB_skew {n : Nat} (B : Fin n → Fin n → Int)
    (hskew : IsSkewSymm B) (k : Fin n) : IsSkewSymm (mutateB B k) := by
  intro i j
  simp only [mutateB]
  by_cases h : j = k ∨ i = k
  · have h' : i = k ∨ j = k := by rcases h with h1 | h2; exact Or.inr h1; exact Or.inl h2
    rw [if_pos h, if_pos h', hskew i j]
  · have h' : ¬(i = k ∨ j = k) := by
      intro h1; apply h; rcases h1 with h1 | h2; exact Or.inr h1; exact Or.inl h2
    rw [if_neg h, if_neg h', hskew i j, hskew k j, hskew i k]
    have hki : -B k i = B i k := by have := hskew i k; omega
    have hjk : -B j k = B k j := by have := hskew k j; omega
    simp only [Int.neg_neg]
    have hm1 : posPart (-B k j) * posPart (-B i k) = posPart (-B i k) * posPart (-B k j) :=
      Int.mul_comm _ _
    have hm2 : posPart (B k j) * posPart (B i k) = posPart (B i k) * posPart (B k j) :=
      Int.mul_comm _ _
    omega

private theorem mutateB_invol {n : Nat} (B : Fin n → Fin n → Int) (k : Fin n) :
    mutateB (mutateB B k) k = B := by
  funext i j
  simp only [mutateB]
  by_cases h : i = k ∨ j = k
  · rw [if_pos h, if_pos h, Int.neg_neg]
  · rw [if_neg h, if_neg h]
    simp only [or_true, true_or, ite_true, Int.neg_neg]
    omega

private theorem mutateC_invol {n : Nat} (B C : Fin n → Fin n → Int) (k : Fin n) :
    mutateC (mutateB B k) (mutateC B C k) k = C := by
  funext i j
  simp only [mutateC, mutateB]
  by_cases h : j = k
  · rw [if_pos h, if_pos h, Int.neg_neg]
  · rw [if_neg h, if_neg h]
    simp only [true_or, ite_true, Int.neg_neg]
    omega

private def elemMat {n : Nat} (B : Fin n → Fin n → Int) (k : Fin n) (eps : Int) :
    Fin n → Fin n → Int :=
  fun i j =>
    if i = k then (if j = k then -1 else posPart (eps * B k j))
    else (if i = j then 1 else 0)

private theorem elemMat_mul_self {n : Nat} (B : Fin n → Fin n → Int) (k : Fin n) (eps : Int) :
    matMul (elemMat B k eps) (elemMat B k eps) = idMat n := by
  funext i j
  simp only [matMul, idMat]
  by_cases hik : i = k
  · subst hik
    rw [finSum_split_at i]
    have hrest : finSum (fun r => if r = i then 0 else elemMat B i eps i r * elemMat B i eps r j) =
        if j = i then 0 else posPart (eps * B i j) := by
      by_cases hji : j = i
      · rw [hji, if_pos rfl]
        rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero
        · intro r
          by_cases hri : r = i
          · rw [if_pos hri]
          · rw [if_neg hri]
            simp [elemMat, hri]
      · rw [if_neg hji]
        rw [finSum_congr (g := fun r => if r = j then posPart (eps * B i j) else 0)]
        · exact finSum_ite_eq j (fun _ => posPart (eps * B i j))
        · intro r
          by_cases hri : r = i
          · rw [if_pos hri, if_neg (by intro h; exact hji (h.symm.trans hri))]
          · rw [if_neg hri]
            by_cases hrj : r = j
            · subst hrj
              rw [if_pos rfl]
              simp [elemMat, hri]
            · rw [if_neg hrj]
              simp [elemMat, hri, hrj]
    rw [hrest]
    by_cases hji : j = i
    · subst hji
      simp [elemMat]
    · have hij : i ≠ j := fun h => hji h.symm
      simp [elemMat, hji, hij]
      omega
  · rw [finSum_congr (g := fun r => if r = i then elemMat B k eps i r * elemMat B k eps r j else 0)]
    · rw [finSum_ite_eq]
      simp [elemMat, hik]
    · intro r
      by_cases hri : r = i
      · rw [if_pos hri]
      · rw [if_neg hri]
        have hir : i ≠ r := fun h => hri h.symm
        simp [elemMat, hik, hir]

private theorem mutateC_eq_mul_elemMat {n : Nat} (B C : Fin n → Fin n → Int) (k : Fin n)
    (eps : Int)
    (hsign : (eps = 1 ∧ ∀ i, 0 ≤ C i k) ∨ (eps = -1 ∧ ∀ i, C i k ≤ 0)) :
    mutateC B C k = matMul C (elemMat B k eps) := by
  funext i j
  simp only [mutateC, matMul]
  by_cases hjk : j = k
  · subst hjk
    rw [if_pos rfl]
    rw [finSum_congr (g := fun r => if r = j then -C i j else 0)]
    · exact (finSum_ite_eq j (fun _ => -C i j)).symm
    · intro r
      by_cases hrj : r = j
      · subst hrj; simp [elemMat]
      · simp [elemMat, hrj]
  · rw [if_neg hjk]
    rw [finSum_split_two (a := k) (b := j) (fun h => hjk h.symm)]
    have hrest : finSum (fun r => if r = k ∨ r = j then 0 else C i r * elemMat B k eps r j) = 0 := by
      rw [finSum_congr (g := fun _ => 0)]
      · exact finSum_zero
      · intro r
        by_cases h : r = k ∨ r = j
        · rw [if_pos h]
        · rw [if_neg h]
          have hrk : r ≠ k := fun h' => h (Or.inl h')
          have hrj : r ≠ j := fun h' => h (Or.inr h')
          simp [elemMat, hrk, hrj]
    rw [hrest, Int.add_zero]
    simp only [elemMat, ite_true, hjk, ite_false, Int.mul_one]
    rcases hsign with ⟨rfl, hpos⟩ | ⟨rfl, hneg⟩
    · have hci := hpos i
      simp only [posPart, Int.one_mul]
      by_cases h0 : C i k = 0
      · simp [h0]
      · have hneg_c : ¬(0 ≤ -C i k) := by omega
        rw [if_pos hci, if_neg hneg_c]
        omega
    · have hci := hneg i
      have hneg_c : 0 ≤ -C i k := by omega
      simp only [posPart, Int.neg_mul, Int.one_mul]
      by_cases h0 : C i k = 0
      · simp [h0]
      · have hpos_c : ¬(0 ≤ C i k) := by omega
        rw [if_neg hpos_c, if_pos hneg_c]
        have hsub : -C i k * (if 0 ≤ -B k j then -B k j else 0) =
            -(C i k * (if 0 ≤ -B k j then -B k j else 0)) := Int.neg_mul _ _
        omega

private theorem scalar_congruence_id (x y eps : Int) (heps : eps = 1 ∨ eps = -1) :
    posPart (eps * (-x)) * y + x * posPart (eps * y) =
      posPart x * posPart y - posPart (-x) * posPart (-y) := by
  rcases heps with rfl | rfl
  · simp only [Int.one_mul, posPart]
    by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
    · by_cases hx0 : x = 0
      · subst hx0; simp
      · have hnx : ¬(0 ≤ -x) := by omega
        rw [if_neg hnx, if_pos hy, if_pos hx]
        by_cases hy0 : y = 0
        · subst hy0; simp
        · have hny : ¬(0 ≤ -y) := by omega
          rw [if_neg hny]; omega
    · have hny : 0 ≤ -y := by omega
      by_cases hx0 : x = 0
      · subst hx0; simp
      · have hnx : ¬(0 ≤ -x) := by omega
        rw [if_neg hnx, if_neg hy, if_pos hx]; omega
    · have hnx : 0 ≤ -x := by omega
      by_cases hy0 : y = 0
      · subst hy0; simp
      · have hny : ¬(0 ≤ -y) := by omega
        rw [if_pos hnx, if_pos hy, if_neg hx, if_neg hny]
        have : -x * y = -(x * y) := Int.neg_mul x y
        omega
    · have hnx : 0 ≤ -x := by omega
      have hny : 0 ≤ -y := by omega
      rw [if_pos hnx, if_neg hy, if_neg hx, if_pos hny]
      have h1 : -x * -y = x * y := Int.neg_mul_neg x y
      have h2 : -x * y = -(x * y) := Int.neg_mul x y
      omega
  · simp only [Int.neg_mul, Int.one_mul, Int.neg_neg, posPart]
    by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
    · by_cases hy0 : y = 0
      · subst hy0; simp
      · have hny : ¬(0 ≤ -y) := by omega
        rw [if_pos hx, if_neg hny, if_pos hy]
        by_cases hx0 : x = 0
        · subst hx0; simp
        · have hnx : ¬(0 ≤ -x) := by omega
          rw [if_neg hnx]; omega
    · have hny : 0 ≤ -y := by omega
      by_cases hx0 : x = 0
      · subst hx0; simp
      · have hnx : ¬(0 ≤ -x) := by omega
        rw [if_pos hx, if_pos hny, if_neg hy, if_neg hnx]
        have : x * -y = -(x * y) := Int.mul_neg x y
        omega
    · have hnx : 0 ≤ -x := by omega
      by_cases hy0 : y = 0
      · subst hy0; simp
      · have hny : ¬(0 ≤ -y) := by omega
        rw [if_neg hx, if_neg hny, if_pos hy, if_pos hnx]; omega
    · have hnx : 0 ≤ -x := by omega
      have hny : 0 ≤ -y := by omega
      rw [if_neg hx, if_pos hny, if_neg hy, if_pos hnx]
      have h1 : -x * -y = x * y := Int.neg_mul_neg x y
      have h2 : x * -y = -(x * y) := Int.mul_neg x y
      omega

private theorem elemMat_congruence {n : Nat} (B : Fin n → Fin n → Int)
    (hskew : IsSkewSymm B) (k : Fin n) (eps : Int) (heps : eps = 1 ∨ eps = -1) :
    matMul (matMul (matTranspose (elemMat B k eps)) B) (elemMat B k eps) = mutateB B k := by
  have hBkk : B k k = 0 := by have := hskew k k; omega
  have hBE : ∀ a b : Fin n, matMul B (elemMat B k eps) a b =
      if b = k then -B a k else B a b + B a k * posPart (eps * B k b) := by
    intro a b
    simp only [matMul]
    by_cases hbk : b = k
    · subst hbk
      rw [if_pos rfl]
      rw [finSum_congr (g := fun r => if r = b then -B a b else 0)]
      · exact finSum_ite_eq b (fun _ => -B a b)
      · intro r
        by_cases hrb : r = b
        · subst hrb; simp [elemMat]
        · simp [elemMat, hrb]
    · rw [if_neg hbk]
      rw [finSum_split_two (a := k) (b := b) (fun h => hbk h.symm)]
      have hrest : finSum (fun r => if r = k ∨ r = b then 0 else B a r * elemMat B k eps r b) = 0 := by
        rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero
        · intro r
          by_cases h : r = k ∨ r = b
          · rw [if_pos h]
          · rw [if_neg h]
            have hrk : r ≠ k := fun h' => h (Or.inl h')
            have hrb : r ≠ b := fun h' => h (Or.inr h')
            simp [elemMat, hrk, hrb]
      rw [hrest, Int.add_zero]
      simp only [elemMat, ite_true, hbk, ite_false, Int.mul_one]
      omega
  rw [matMul_assoc]
  funext i j
  change finSum (fun r => elemMat B k eps r i * matMul B (elemMat B k eps) r j) = mutateB B k i j
  simp only [mutateB]
  by_cases hik : i = k
  · subst hik
    rw [if_pos (Or.inl rfl)]
    rw [finSum_congr (g := fun r => if r = i then -(matMul B (elemMat B i eps) i j) else 0)]
    · rw [finSum_ite_eq, hBE i j]
      by_cases hji : j = i
      · rw [hji]; simp [hBkk]
      · simp [hji, hBkk]
    · intro r
      by_cases hri : r = i
      · rw [hri]; simp [elemMat]
      · simp [elemMat, hri]
  · rw [finSum_split_two (a := k) (b := i) (fun h => hik h.symm)]
    have hrest : finSum (fun r => if r = k ∨ r = i then 0 else
        elemMat B k eps r i * matMul B (elemMat B k eps) r j) = 0 := by
      rw [finSum_congr (g := fun _ => 0)]
      · exact finSum_zero
      · intro r
        by_cases h : r = k ∨ r = i
        · rw [if_pos h]
        · rw [if_neg h]
          have hrk : r ≠ k := fun h' => h (Or.inl h')
          have hri : r ≠ i := fun h' => h (Or.inr h')
          simp [elemMat, hrk, hri]
    rw [hrest, Int.add_zero]
    simp only [elemMat, ite_true, hik, ite_false, Int.one_mul, hBE]
    by_cases hjk : j = k
    · rw [hjk, if_pos (Or.inr rfl), if_pos rfl, if_pos rfl]
      simp [hBkk]
    · simp only [false_or, hjk, ite_false, hBkk, Int.zero_mul, Int.add_zero]
      have hBki : B k i = -B i k := hskew i k
      have hsc := scalar_congruence_id (B i k) (B k j) eps heps
      rw [hBki]
      omega

private theorem mutateSeq_invariants {n : Nat} (B₀ : Fin n → Fin n → Int)
    (ks : List (Fin n)) :
    ∀ (B C : Fin n → Fin n → Int),
      IsSkewSymm B →
      matMul (matMul (matTranspose C) B₀) C = B →
      (∃ G : Fin n → Fin n → Int, matMul C G = idMat n ∧ matMul G C = idMat n) →
      IsSignCoherentSeq B C ks →
      let res := mutateSeq B C ks
      IsSkewSymm res.1 ∧
      matMul (matMul (matTranspose res.2) B₀) res.2 = res.1 ∧
      (∃ G : Fin n → Fin n → Int, matMul res.2 G = idMat n ∧ matMul G res.2 = idMat n) := by
  induction ks with
  | nil =>
    intro B C hskew hcong hinv _
    exact ⟨hskew, hcong, hinv⟩
  | cons k ks ih =>
    intro B C hskew hcong hinv hsc
    rcases hsc with ⟨hcol, hsc'⟩
    rcases hinv with ⟨G, hCG, hGC⟩
    have hstep : ∃ eps : Int, (eps = 1 ∨ eps = -1) ∧
        mutateC B C k = matMul C (elemMat B k eps) := by
      rcases hcol with hpos | hneg
      · exact ⟨1, Or.inl rfl, mutateC_eq_mul_elemMat B C k 1 (Or.inl ⟨rfl, hpos⟩)⟩
      · exact ⟨-1, Or.inr rfl, mutateC_eq_mul_elemMat B C k (-1) (Or.inr ⟨rfl, hneg⟩)⟩
    rcases hstep with ⟨eps, heps, hC'⟩
    have hskew' : IsSkewSymm (mutateB B k) := mutateB_skew B hskew k
    have hcong' : matMul (matMul (matTranspose (mutateC B C k)) B₀) (mutateC B C k) =
        mutateB B k := by
      rw [hC', matTranspose_mul]
      calc matMul (matMul (matMul (matTranspose (elemMat B k eps)) (matTranspose C)) B₀)
              (matMul C (elemMat B k eps))
          = matMul (matMul (matTranspose (elemMat B k eps))
              (matMul (matMul (matTranspose C) B₀) C)) (elemMat B k eps) := by
              simp only [matMul_assoc]
        _ = matMul (matMul (matTranspose (elemMat B k eps)) B) (elemMat B k eps) := by
              rw [hcong]
        _ = mutateB B k := elemMat_congruence B hskew k eps heps
    have hinv' : ∃ G' : Fin n → Fin n → Int,
        matMul (mutateC B C k) G' = idMat n ∧ matMul G' (mutateC B C k) = idMat n := by
      refine ⟨matMul (elemMat B k eps) G, ?_, ?_⟩
      · rw [hC', matMul_assoc, ← matMul_assoc (elemMat B k eps), elemMat_mul_self,
            matMul_id_left, hCG]
      · rw [hC', ← matMul_assoc, matMul_assoc (elemMat B k eps), hGC, matMul_id_right,
            elemMat_mul_self]
    exact ih (mutateB B k) (mutateC B C k) hskew' hcong' hinv' hsc'

private theorem part1_general {n : Nat} (B₀ : Fin n → Fin n → Int) (hskew : IsSkewSymm B₀) :
    (∀ (C : Fin n → Fin n → Int) (k : Fin n),
      IsSkewSymm (mutateB B₀ k) ∧
      mutateB (mutateB B₀ k) k = B₀ ∧
      mutateC (mutateB B₀ k) (mutateC B₀ C k) k = C) ∧
    (∀ (ks : List (Fin n)),
      IsSignCoherentSeq B₀ (idMat n) ks →
      let res := mutateSeq B₀ (idMat n) ks
      matMul (matMul (matTranspose res.2) B₀) res.2 = res.1 ∧
      (∃ G : Fin n → Fin n → Int,
        matMul res.2 G = idMat n ∧ matMul G res.2 = idMat n) ∧
      (∀ (j : Fin n) (d : Int), (∀ i : Fin n, d ∣ res.2 i j) → d ∣ 1)) ∧
    (∀ (ks₁ ks₂ : List (Fin n)),
      IsSignCoherentSeq B₀ (idMat n) ks₁ →
      IsSignCoherentSeq B₀ (idMat n) ks₂ →
      let r₁ := mutateSeq B₀ (idMat n) ks₁
      let r₂ := mutateSeq B₀ (idMat n) ks₂
      ∃ T Tinv : Fin n → Fin n → Int,
        matMul T Tinv = idMat n ∧
        matMul Tinv T = idMat n ∧
        matMul r₁.2 T = r₂.2 ∧
        matMul (matMul (matTranspose T) r₁.1) T = r₂.1) := by
  have hbase_cong : matMul (matMul (matTranspose (idMat n)) B₀) (idMat n) = B₀ := by
    rw [matTranspose_id, matMul_id_left, matMul_id_right]
  have hbase_inv : ∃ G : Fin n → Fin n → Int,
      matMul (idMat n) G = idMat n ∧ matMul G (idMat n) = idMat n :=
    ⟨idMat n, matMul_id_left _, matMul_id_left _⟩
  refine ⟨?_, ?_, ?_⟩
  · intro C k
    exact ⟨mutateB_skew B₀ hskew k, mutateB_invol B₀ k, mutateC_invol B₀ C k⟩
  · intro ks hsc
    have hinv := mutateSeq_invariants B₀ ks B₀ (idMat n) hskew hbase_cong hbase_inv hsc
    refine ⟨hinv.2.1, hinv.2.2, ?_⟩
    rcases hinv.2.2 with ⟨G, _, hGC⟩
    intro j d hd
    have h1 : matMul G (mutateSeq B₀ (idMat n) ks).2 j j = 1 := by
      rw [hGC]; simp [idMat]
    rw [← h1]
    simp only [matMul]
    exact finSum_dvd fun i => Int.dvd_mul_of_dvd_right (hd i)
  · intro ks₁ ks₂ hsc₁ hsc₂
    have h1 := mutateSeq_invariants B₀ ks₁ B₀ (idMat n) hskew hbase_cong hbase_inv hsc₁
    have h2 := mutateSeq_invariants B₀ ks₂ B₀ (idMat n) hskew hbase_cong hbase_inv hsc₂
    rcases h1.2.2 with ⟨G₁, hC1G1, hG1C1⟩
    rcases h2.2.2 with ⟨G₂, hC2G2, hG2C2⟩
    let r₁ := mutateSeq B₀ (idMat n) ks₁
    let r₂ := mutateSeq B₀ (idMat n) ks₂
    refine ⟨matMul G₁ r₂.2, matMul G₂ r₁.2, ?_, ?_, ?_, ?_⟩
    · rw [matMul_assoc, ← matMul_assoc r₂.2, hC2G2, matMul_id_left, hG1C1]
    · rw [matMul_assoc, ← matMul_assoc r₁.2, hC1G1, matMul_id_left, hG2C2]
    · rw [← matMul_assoc, hC1G1, matMul_id_left]
    · rw [matTranspose_mul, ← h1.2.1]
      calc matMul (matMul (matMul (matTranspose r₂.2) (matTranspose G₁))
              (matMul (matMul (matTranspose r₁.2) B₀) r₁.2)) (matMul G₁ r₂.2)
          = matMul (matMul (matTranspose r₂.2)
              (matMul (matTranspose (matMul r₁.2 G₁))
                (matMul B₀ (matMul r₁.2 G₁)))) r₂.2 := by
              rw [matTranspose_mul]
              simp only [matMul_assoc]
        _ = matMul (matMul (matTranspose r₂.2) B₀) r₂.2 := by
              rw [hC1G1, matTranspose_id, matMul_id_left, matMul_id_right]
        _ = r₂.1 := h2.2.1

/-! ### Part 2: Explicit Acyclicity and Dynkin D_n BGZ Isometry for Oriented n-Cycle C_n -/

private theorem mutateSeq_append {n : Nat} (B C : Fin n → Fin n → Int)
    (ks₁ ks₂ : List (Fin n)) :
    mutateSeq B C (ks₁ ++ ks₂) =
      let r := mutateSeq B C ks₁
      mutateSeq r.1 r.2 ks₂ := by
  induction ks₁ generalizing B C with
  | nil => rfl
  | cons k ks ih => exact ih (mutateB B k) (mutateC B C k)

private theorem isSignCoherentSeq_append {n : Nat} (B C : Fin n → Fin n → Int)
    (ks₁ ks₂ : List (Fin n)) :
    IsSignCoherentSeq B C (ks₁ ++ ks₂) ↔
      IsSignCoherentSeq B C ks₁ ∧
      let r := mutateSeq B C ks₁
      IsSignCoherentSeq r.1 r.2 ks₂ := by
  induction ks₁ generalizing B C with
  | nil => simp [IsSignCoherentSeq, mutateSeq]
  | cons k ks ih =>
    simp only [List.cons_append, IsSignCoherentSeq, mutateSeq]
    rw [ih (mutateB B k) (mutateC B C k)]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩

/-- Prefix list [0, 1, ..., m - 1] of Fin n for m <= n. -/
private def seqPrefix (n : Nat) : (m : Nat) → m ≤ n → List (Fin n)
  | 0, _ => []
  | m + 1, hm => seqPrefix n m (Nat.le_of_succ_le hm) ++ [⟨m, hm⟩]

private theorem seqPrefix_length (n : Nat) : ∀ (m : Nat) (hm : m ≤ n),
    (seqPrefix n m hm).length = m
  | 0, _ => rfl
  | m + 1, hm => by
    simp [seqPrefix, seqPrefix_length n m (Nat.le_of_succ_le hm)]

/-- Closed-form edge indicator for B_m (1 <= m <= n - 2) after mutating C_n along [0..m-1]. -/
private def stepEdge (n m : Nat) (i j : Fin n) : Int :=
  if (i.val + 1 = j.val ∧ i.val + 1 ≤ m - 1) ∨
     (i.val = m - 1 ∧ j.val = n - 1) ∨
     (i.val = m ∧ j.val = m - 1) ∨
     (m + 2 < n ∧ i.val + 1 = j.val ∧ m ≤ i.val) ∨
     (m + 2 < n ∧ i.val = n - 1 ∧ j.val = m)
  then 1 else 0

/-- Closed-form B-matrix after mutating C_n along [0..m-1] (0 <= m <= n - 2). -/
private def stepB (n m : Nat) : Fin n → Fin n → Int :=
  if m = 0 then cycleB n else fun i j => stepEdge n m i j - stepEdge n m j i

/-- Closed-form C-matrix after mutating C_n along [0..m-1] (0 <= m <= n - 2). -/
private def stepC (n m : Nat) : Fin n → Fin n → Int :=
  if m = 0 then idMat n
  else fun i j =>
    if j.val + 1 < m then (if i.val = j.val + 1 then 1 else 0)
    else if j.val + 1 = m then (if i.val < m then -1 else 0)
    else if j.val = m then (if i.val ≤ m then 1 else 0)
    else (if i.val = j.val then 1 else 0)

private theorem cycleB_eval {n : Nat} (_hn : 3 ≤ n) (i j : Fin n) :
    cycleB n i j =
      (if i.val + 1 = j.val ∨ (i.val + 1 = n ∧ j.val = 0) then 1 else 0) -
      (if j.val + 1 = i.val ∨ (j.val + 1 = n ∧ i.val = 0) then 1 else 0) := by
  have hiff : ∀ a b : Fin n, ((a.val + 1) % n = b.val) ↔
      (a.val + 1 = b.val ∨ (a.val + 1 = n ∧ b.val = 0)) := by
    intro a b
    have ha := a.isLt; have hb := b.isLt
    by_cases h : a.val + 1 = n
    · rw [h, Nat.mod_self]; constructor <;> intro h' <;> omega
    · rw [Nat.mod_eq_of_lt (by omega)]; constructor <;> intro h' <;> omega
  simp only [cycleB]
  congr 1
  · by_cases h : (i.val + 1) % n = j.val
    · rw [if_pos h, if_pos ((hiff i j).1 h)]
    · rw [if_neg h, if_neg (fun h' => h ((hiff i j).2 h'))]
  · by_cases h : (j.val + 1) % n = i.val
    · rw [if_pos h, if_pos ((hiff j i).1 h)]
    · rw [if_neg h, if_neg (fun h' => h ((hiff j i).2 h'))]

private theorem cycleB_at_zero {n : Nat} (hn : 3 ≤ n) (j : Fin n) :
    cycleB n ⟨0, by omega⟩ j = (if j.val = 1 then 1 else 0) - (if j.val + 1 = n then 1 else 0) := by
  rw [cycleB_eval hn]
  have hj := j.isLt
  by_cases hj1 : j.val = 1
  · have hjn : ¬(j.val + 1 = n) := by omega
    simp [hj1, show (1 : Nat) ≠ n by omega]
  · have h1j : ¬(1 = j.val) := fun h => hj1 h.symm
    by_cases hjn : j.val + 1 = n
    · simp [hj1, h1j, hjn, show (1 : Nat) ≠ n by omega]
    · simp [hj1, h1j, hjn, show (1 : Nat) ≠ n by omega]

private theorem cycleB_to_zero {n : Nat} (hn : 3 ≤ n) (i : Fin n) :
    cycleB n i ⟨0, by omega⟩ = (if i.val + 1 = n then 1 else 0) - (if i.val = 1 then 1 else 0) := by
  rw [cycleB_eval hn]
  have hi := i.isLt
  by_cases hi1 : i.val = 1
  · have hin : ¬(i.val + 1 = n) := by omega
    simp [hi1, show (1 : Nat) ≠ n by omega]
  · have h1i : ¬(1 = i.val) := fun h => hi1 h.symm
    by_cases hin : i.val + 1 = n
    · simp [hi1, h1i, hin, show (1 : Nat) ≠ n by omega]
    · simp [hi1, h1i, hin, show (1 : Nat) ≠ n by omega]

private theorem stepB_step_zero {n : Nat} (hn : 3 ≤ n) :
    mutateB (cycleB n) ⟨0, by omega⟩ = stepB n 1 := by
  funext i j
  have hi := i.isLt; have hj := j.isLt
  have h0i : i = ⟨0, by omega⟩ ↔ i.val = 0 := ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
  have h0j : j = ⟨0, by omega⟩ ↔ j.val = 0 := ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
  simp only [mutateB, stepB, Nat.one_ne_zero, ite_false]
  by_cases hi0 : i.val = 0
  · rw [if_pos (Or.inl (h0i.2 hi0)), h0i.2 hi0, cycleB_at_zero hn j]
    have he1 : stepEdge n 1 ⟨0, by omega⟩ j = if j.val + 1 = n then 1 else 0 := by
      simp only [stepEdge]; by_cases hjn : j.val + 1 = n <;> simp [hjn] <;> omega
    have he2 : stepEdge n 1 j ⟨0, by omega⟩ = if j.val = 1 then 1 else 0 := by
      simp only [stepEdge]
      by_cases hj1 : j.val = 1
      · rw [if_pos hj1, if_pos]; right; right; left; exact ⟨hj1, trivial⟩
      · rw [if_neg hj1, if_neg]; intro h'; rcases h' with h' | h' | h' | h' | h' <;> omega
    rw [he1, he2]; by_cases hj1 : j.val = 1 <;> by_cases hjn : j.val + 1 = n <;> simp [hj1, hjn] <;> omega
  · by_cases hj0 : j.val = 0
    · rw [if_pos (Or.inr (h0j.2 hj0)), h0j.2 hj0, cycleB_to_zero hn i]
      have he1 : stepEdge n 1 i ⟨0, by omega⟩ = if i.val = 1 then 1 else 0 := by
        simp only [stepEdge]
        by_cases hi1 : i.val = 1
        · rw [if_pos hi1, if_pos]; right; right; left; exact ⟨hi1, trivial⟩
        · rw [if_neg hi1, if_neg]; intro h'; rcases h' with h' | h' | h' | h' | h' <;> omega
      have he2 : stepEdge n 1 ⟨0, by omega⟩ i = if i.val + 1 = n then 1 else 0 := by
        simp only [stepEdge]; by_cases hin : i.val + 1 = n <;> simp [hin] <;> omega
      rw [he1, he2]; by_cases hi1 : i.val = 1 <;> by_cases hin : i.val + 1 = n <;> simp [hi1, hin] <;> omega
    · rw [if_neg (by intro h; rcases h with h1 | h2; exact hi0 (h0i.1 h1); exact hj0 (h0j.1 h2))]
      rw [cycleB_to_zero hn i, cycleB_at_zero hn j, cycleB_eval hn i j]
      have hp1 : posPart ((if i.val + 1 = n then (1 : Int) else 0) - (if i.val = 1 then 1 else 0)) =
          if i.val + 1 = n then 1 else 0 := by
        simp only [posPart]; by_cases hin : i.val + 1 = n <;> by_cases hi1 : i.val = 1 <;> simp [hin, hi1] <;> omega
      have hp2 : posPart ((if j.val = 1 then (1 : Int) else 0) - (if j.val + 1 = n then 1 else 0)) =
          if j.val = 1 then 1 else 0 := by
        simp only [posPart]; by_cases hj1 : j.val = 1 <;> by_cases hjn : j.val + 1 = n <;> simp [hj1, hjn] <;> omega
      have hm1 : posPart (-((if i.val + 1 = n then (1 : Int) else 0) - (if i.val = 1 then 1 else 0))) =
          if i.val = 1 then 1 else 0 := by
        simp only [posPart]; by_cases hin : i.val + 1 = n <;> by_cases hi1 : i.val = 1 <;> simp [hin, hi1] <;> omega
      have hm2 : posPart (-((if j.val = 1 then (1 : Int) else 0) - (if j.val + 1 = n then 1 else 0))) =
          if j.val + 1 = n then 1 else 0 := by
        simp only [posPart]; by_cases hj1 : j.val = 1 <;> by_cases hjn : j.val + 1 = n <;> simp [hj1, hjn] <;> omega
      rw [hp1, hp2, hm1, hm2]
      have he1 : stepEdge n 1 i j =
          if 3 < n ∧ (i.val + 1 = j.val ∨ (i.val + 1 = n ∧ j.val = 1)) then 1 else 0 := by
        simp only [stepEdge]
        by_cases hcond : 3 < n ∧ (i.val + 1 = j.val ∨ (i.val + 1 = n ∧ j.val = 1))
        · rw [if_pos hcond, if_pos]; omega
        · rw [if_neg hcond, if_neg]; omega
      have he2 : stepEdge n 1 j i =
          if 3 < n ∧ (j.val + 1 = i.val ∨ (j.val + 1 = n ∧ i.val = 1)) then 1 else 0 := by
        simp only [stepEdge]
        by_cases hcond : 3 < n ∧ (j.val + 1 = i.val ∨ (j.val + 1 = n ∧ i.val = 1))
        · rw [if_pos hcond, if_pos]; omega
        · rw [if_neg hcond, if_neg]; omega
      rw [he1, he2]
      have hne1 : ¬(i.val + 1 = n ∧ j.val = 0) := by omega
      have hne2 : ¬(j.val + 1 = n ∧ i.val = 0) := by omega
      simp only [hne1, hne2, or_false]
      by_cases h3 : 3 < n
      · by_cases hij : i.val + 1 = j.val <;> by_cases hji : j.val + 1 = i.val <;>
          by_cases hin : i.val + 1 = n <;> by_cases hj1 : j.val = 1 <;>
          by_cases hjn : j.val + 1 = n <;> by_cases hi1 : i.val = 1 <;>
          (try omega) <;> simp [h3, hij, hji, hin, hj1, hjn, hi1] <;> split_ifs <;> omega
      · have hn3 : n = 3 := by omega
        by_cases hi1 : i.val = 1 <;> by_cases hj1 : j.val = 1 <;>
          simp [h3, hi1, hj1, show i.val + 1 = n ↔ ¬i.val = 1 by omega,
            show j.val + 1 = n ↔ ¬j.val = 1 by omega,
            show i.val + 1 = j.val ↔ (i.val = 1 ∧ ¬j.val = 1) by omega,
            show j.val + 1 = i.val ↔ (j.val = 1 ∧ ¬i.val = 1) by omega] <;> split_ifs <;> omega

private theorem stepC_step_zero {n : Nat} (hn : 3 ≤ n) :
    mutateC (cycleB n) (idMat n) ⟨0, by omega⟩ = stepC n 1 := by
  funext i j
  have hi := i.isLt; have hj := j.isLt
  have h0i : i = ⟨0, by omega⟩ ↔ i.val = 0 := ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
  have h0j : j = ⟨0, by omega⟩ ↔ j.val = 0 := ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
  have hij : i = j ↔ i.val = j.val := ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
  simp only [mutateC, idMat, stepC, Nat.one_ne_zero, ite_false]
  rw [cycleB_at_zero hn j]
  have hp2 : posPart ((if j.val = 1 then (1 : Int) else 0) - (if j.val + 1 = n then 1 else 0)) =
      if j.val = 1 then 1 else 0 := by
    simp only [posPart]; by_cases hj1 : j.val = 1 <;> by_cases hjn : j.val + 1 = n <;> simp [hj1, hjn] <;> omega
  rw [hp2]
  by_cases hj0 : j.val = 0
  · rw [if_pos (h0j.2 hj0)]
    by_cases hi0 : i.val = 0
    · rw [if_pos (hij.2 (by omega))]; simp [hj0, hi0]
    · rw [if_neg (fun h => hi0 (by have := hij.1 h; omega))]; simp [hj0, hi0]
  · rw [if_neg (fun h => hj0 (h0j.1 h))]
    by_cases hi0 : i.val = 0
    · rw [if_pos (h0i.2 hi0), if_neg (fun h => hj0 (by have := hij.1 h; omega))]
      have hp1 : posPart (1 : Int) = 1 := rfl
      have hm1 : posPart (-1 : Int) = 0 := rfl
      rw [hp1, hm1]
      by_cases hj1 : j.val = 1
      · simp [hi0, hj1]
      · simp [hj0, hi0, hj1]; omega
    · rw [if_neg (fun h => hi0 (h0i.1 h))]
      have hp0 : posPart (0 : Int) = 0 := rfl
      have hm0 : posPart (-0 : Int) = 0 := rfl
      rw [hp0, hm0]
      by_cases hijv : i.val = j.val
      · rw [if_pos (hij.2 hijv)]
        by_cases hj1 : j.val = 1 <;> simp [hj0, hj1, hijv]
      · rw [if_neg (fun h => hijv (hij.1 h))]
        by_cases hj1 : j.val = 1
        · simp [hj1]; omega
        · simp [hj0, hj1, hijv]

private theorem stepB_at_m {n m : Nat} (hn : 3 ≤ n) (hm1 : 1 ≤ m) (hm2 : m + 2 < n) (j : Fin n) :
    stepB n m ⟨m, by omega⟩ j =
      (if j.val + 1 = m then 1 else 0) + (if j.val = m + 1 then 1 else 0) -
      (if j.val + 1 = n then 1 else 0) := by
  have hj := j.isLt
  have hm0 : m ≠ 0 := by omega
  simp only [stepB, hm0, ite_false]
  have he1 : stepEdge n m ⟨m, by omega⟩ j =
      if j.val + 1 = m ∨ j.val = m + 1 then 1 else 0 := by
    simp only [stepEdge]
    by_cases h : j.val + 1 = m ∨ j.val = m + 1
    · rw [if_pos h, if_pos]; rcases h with h | h
      · right; right; left; exact ⟨trivial, by omega⟩
      · right; right; right; left; exact ⟨hm2, by omega, Nat.le_refl m⟩
    · rw [if_neg h, if_neg]; intro h'; rcases h' with h' | h' | h' | h' | h' <;> omega
  have he2 : stepEdge n m j ⟨m, by omega⟩ = if j.val + 1 = n then 1 else 0 := by
    simp only [stepEdge]
    by_cases h : j.val + 1 = n
    · rw [if_pos h, if_pos]; right; right; right; right; exact ⟨hm2, by omega, trivial⟩
    · rw [if_neg h, if_neg]; intro h'; rcases h' with h' | h' | h' | h' | h' <;> omega
  rw [he1, he2]
  by_cases h1 : j.val + 1 = m <;> by_cases h2 : j.val = m + 1 <;> by_cases h3 : j.val + 1 = n <;>
    split_ifs <;> omega

private theorem stepB_to_m {n m : Nat} (hn : 3 ≤ n) (hm1 : 1 ≤ m) (hm2 : m + 2 < n) (i : Fin n) :
    stepB n m i ⟨m, by omega⟩ =
      (if i.val + 1 = n then 1 else 0) -
      ((if i.val + 1 = m then 1 else 0) + (if i.val = m + 1 then 1 else 0)) := by
  have hm0 : m ≠ 0 := by omega
  have hskew : stepB n m i ⟨m, by omega⟩ = -stepB n m ⟨m, by omega⟩ i := by
    simp only [stepB, hm0, ite_false]; omega
  rw [hskew, stepB_at_m hn hm1 hm2 i]; omega

private theorem stepB_step_succ {n m : Nat} (hn : 3 ≤ n) (hm1 : 1 ≤ m) (hm2 : m + 2 < n) :
    mutateB (stepB n m) ⟨m, by omega⟩ = stepB n (m + 1) := by
  funext i j
  have hi := i.isLt; have hj := j.isLt
  have hm0 : m ≠ 0 := by omega
  have hm1_ne : m + 1 ≠ 0 := by omega
  have him : i = ⟨m, by omega⟩ ↔ i.val = m := ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
  have hjm : j = ⟨m, by omega⟩ ↔ j.val = m := ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
  simp only [mutateB]
  by_cases hi_m : i.val = m
  · rw [if_pos (Or.inl (him.2 hi_m)), him.2 hi_m, stepB_at_m hn hm1 hm2 j]
    simp only [stepB, hm1_ne, ite_false]
    have he1 : stepEdge n (m + 1) ⟨m, by omega⟩ j = if j.val + 1 = n then 1 else 0 := by
      simp only [stepEdge]
      by_cases h : j.val + 1 = n
      · rw [if_pos h, if_pos]; omega
      · rw [if_neg h, if_neg]; omega
    have he2 : stepEdge n (m + 1) j ⟨m, by omega⟩ =
        if j.val + 1 = m ∨ j.val = m + 1 then 1 else 0 := by
      simp only [stepEdge]
      by_cases h : j.val + 1 = m ∨ j.val = m + 1
      · rw [if_pos h, if_pos]; omega
      · rw [if_neg h, if_neg]; omega
    rw [he1, he2]
    by_cases h1 : j.val + 1 = m <;> by_cases h2 : j.val = m + 1 <;> by_cases h3 : j.val + 1 = n <;>
      split_ifs <;> omega
  · by_cases hj_m : j.val = m
    · rw [if_pos (Or.inr (hjm.2 hj_m)), hjm.2 hj_m, stepB_to_m hn hm1 hm2 i]
      simp only [stepB, hm1_ne, ite_false]
      have he1 : stepEdge n (m + 1) i ⟨m, by omega⟩ =
          if i.val + 1 = m ∨ i.val = m + 1 then 1 else 0 := by
        simp only [stepEdge]
        by_cases h : i.val + 1 = m ∨ i.val = m + 1
        · rw [if_pos h, if_pos]; omega
        · rw [if_neg h, if_neg]; omega
      have he2 : stepEdge n (m + 1) ⟨m, by omega⟩ i = if i.val + 1 = n then 1 else 0 := by
        simp only [stepEdge]
        by_cases h : i.val + 1 = n
        · rw [if_pos h, if_pos]; omega
        · rw [if_neg h, if_neg]; omega
      rw [he1, he2]
      by_cases h1 : i.val + 1 = m <;> by_cases h2 : i.val = m + 1 <;> by_cases h3 : i.val + 1 = n <;>
        split_ifs <;> omega
    · rw [if_neg (by intro h; rcases h with h1 | h2; exact hi_m (him.1 h1); exact hj_m (hjm.1 h2))]
      rw [stepB_to_m hn hm1 hm2 i, stepB_at_m hn hm1 hm2 j]
      have hp1 : posPart ((if i.val + 1 = n then (1 : Int) else 0) -
          ((if i.val + 1 = m then 1 else 0) + (if i.val = m + 1 then 1 else 0))) =
          if i.val + 1 = n then 1 else 0 := by
        simp only [posPart]
        by_cases h1 : i.val + 1 = n <;> by_cases h2 : i.val + 1 = m <;> by_cases h3 : i.val = m + 1 <;>
          split_ifs <;> omega
      have hm1' : posPart (-((if i.val + 1 = n then (1 : Int) else 0) -
          ((if i.val + 1 = m then 1 else 0) + (if i.val = m + 1 then 1 else 0)))) =
          if i.val + 1 = m ∨ i.val = m + 1 then 1 else 0 := by
        simp only [posPart]
        by_cases h1 : i.val + 1 = n <;> by_cases h2 : i.val + 1 = m <;> by_cases h3 : i.val = m + 1 <;>
          split_ifs <;> omega
      have hp2 : posPart ((if j.val + 1 = m then (1 : Int) else 0) + (if j.val = m + 1 then 1 else 0) -
          (if j.val + 1 = n then 1 else 0)) =
          if j.val + 1 = m ∨ j.val = m + 1 then 1 else 0 := by
        simp only [posPart]
        by_cases h1 : j.val + 1 = n <;> by_cases h2 : j.val + 1 = m <;> by_cases h3 : j.val = m + 1 <;>
          split_ifs <;> omega
      have hm2' : posPart (-((if j.val + 1 = m then (1 : Int) else 0) + (if j.val = m + 1 then 1 else 0) -
          (if j.val + 1 = n then 1 else 0))) =
          if j.val + 1 = n then 1 else 0 := by
        simp only [posPart]
        by_cases h1 : j.val + 1 = n <;> by_cases h2 : j.val + 1 = m <;> by_cases h3 : j.val = m + 1 <;>
          split_ifs <;> omega
      rw [hp1, hm1', hp2, hm2']
      simp only [stepB, hm0, hm1_ne, ite_false]
      -- Now compare stepEdge n m and stepEdge n (m + 1) on i ≠ m, j ≠ m!
      have hdiff : ∀ u v : Fin n, u.val ≠ m → v.val ≠ m →
          stepEdge n (m + 1) u v - stepEdge n m u v =
            (if u.val + 1 = n ∧ v.val = m + 1 ∧ m + 3 < n then 1 else 0) -
            (if u.val + 1 = m ∧ v.val + 1 = n then 1 else 0) -
            (if u.val = m + 1 ∧ v.val + 1 = n ∧ m + 3 = n then 1 else 0) := by
        intro u v hum hvm
        have hu := u.isLt; have hv := v.isLt
        simp only [stepEdge]
        by_cases h3 : m + 3 < n
        · by_cases ha : u.val + 1 = m ∧ v.val + 1 = n
          · rw [if_neg (by omega), if_pos (by omega)]; simp [h3, ha.1, ha.2]; omega
          · by_cases hb : u.val + 1 = n ∧ v.val = m + 1
            · rw [if_pos (by omega), if_neg (by omega)]; simp [h3, hb.1, hb.2]; omega
            · have heq : (stepEdge n (m + 1) u v = stepEdge n m u v) := by
                simp only [stepEdge]
                by_cases hc : u.val + 1 = v.val
                · rw [if_pos (by omega), if_pos (by omega)]
                · rw [if_neg (by omega), if_neg (by omega)]
              simp only [stepEdge] at heq
              rw [heq]; simp [h3, ha, hb]; omega
        · have hm3 : m + 3 = n := by omega
          by_cases ha : u.val + 1 = m ∧ v.val + 1 = n
          · rw [if_neg (by omega), if_pos (by omega)]; simp [hm3, ha.1, ha.2]; omega
          · by_cases hb : u.val = m + 1 ∧ v.val + 1 = n
            · rw [if_neg (by omega), if_pos (by omega)]; simp [hm3, hb.1, hb.2]; omega
            · have heq : (stepEdge n (m + 1) u v = stepEdge n m u v) := by
                simp only [stepEdge]
                by_cases hc : u.val + 1 = v.val ∧ v.val ≤ m - 1
                · rw [if_pos (by omega), if_pos (by omega)]
                · rw [if_neg (by omega), if_neg (by omega)]
              simp only [stepEdge] at heq
              rw [heq]; simp [hm3, ha, hb]
      have h1 := hdiff i j hi_m hj_m
      have h2 := hdiff j i hj_m hi_m
      by_cases h3 : m + 3 < n <;>
        by_cases hin : i.val + 1 = n <;> by_cases him1 : i.val + 1 = m <;> by_cases his1 : i.val = m + 1 <;>
        by_cases hjn : j.val + 1 = n <;> by_cases hjm1 : j.val + 1 = m <;> by_cases hjs1 : j.val = m + 1 <;>
        (try omega) <;>
        (simp only [h3, hin, him1, his1, hjn, hjm1, hjs1,
          show ¬(n = m) by omega, show ¬(m = n) by omega, show ¬(m + 1 + 1 = n) by omega,
          true_and, false_and, and_true, and_false,
          or_true, or_false, ite_true, ite_false] at h1 h2 ⊢; omega)

private theorem stepC_step_succ {n m : Nat} (hn : 3 ≤ n) (hm1 : 1 ≤ m) (hm2 : m + 2 < n) :
    mutateC (stepB n m) (stepC n m) ⟨m, by omega⟩ = stepC n (m + 1) := by
  funext i j
  have hi := i.isLt; have hj := j.isLt
  have hm0 : m ≠ 0 := by omega
  have hm1_ne : m + 1 ≠ 0 := by omega
  have hjm : j = ⟨m, by omega⟩ ↔ j.val = m := ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
  simp only [mutateC]
  rw [stepB_at_m hn hm1 hm2 j]
  have hp2 : posPart ((if j.val + 1 = m then (1 : Int) else 0) + (if j.val = m + 1 then 1 else 0) -
      (if j.val + 1 = n then 1 else 0)) =
      if j.val + 1 = m ∨ j.val = m + 1 then 1 else 0 := by
    simp only [posPart]
    by_cases h1 : j.val + 1 = n <;> by_cases h2 : j.val + 1 = m <;> by_cases h3 : j.val = m + 1 <;>
      split_ifs <;> omega
  have hcol_m : stepC n m i ⟨m, by omega⟩ = if i.val ≤ m then 1 else 0 := by
    simp only [stepC, hm0, ite_false]; split_ifs <;> omega
  have hp1 : posPart (stepC n m i ⟨m, by omega⟩) = if i.val ≤ m then 1 else 0 := by
    rw [hcol_m]; simp only [posPart]; by_cases h : i.val ≤ m <;> simp [h]
  have hm1' : posPart (-stepC n m i ⟨m, by omega⟩) = 0 := by
    rw [hcol_m]; simp only [posPart]; by_cases h : i.val ≤ m <;> simp [h]
  rw [hp2, hp1, hm1']
  by_cases hjm_v : j.val = m
  · rw [if_pos (hjm.2 hjm_v), hjm.2 hjm_v, hcol_m]
    simp only [stepC, hm1_ne, ite_false]; split_ifs <;> omega
  · rw [if_neg (fun h => hjm_v (hjm.1 h))]
    simp only [Int.zero_mul, Int.sub_zero, stepC, hm0, hm1_ne, ite_false]
    split_ifs <;> omega

private theorem stepC_col_sign_coherent {n m : Nat} (hm : m + 2 ≤ n) :
    IsSignCoherentCol (stepC n m) ⟨m, by omega⟩ := by
  left
  intro i
  simp only [stepC]
  by_cases hm0 : m = 0
  · subst hm0; simp only [ite_true, idMat]; split_ifs <;> omega
  · simp only [hm0, ite_false]
    split_ifs <;> omega

private theorem cycle_prefix_eval {n : Nat} (hn : 3 ≤ n) :
    ∀ (m : Nat) (hm : m + 2 ≤ n),
      IsSignCoherentSeq (cycleB n) (idMat n) (seqPrefix n m (by omega)) ∧
      mutateSeq (cycleB n) (idMat n) (seqPrefix n m (by omega)) = (stepB n m, stepC n m)
  | 0, _ => by
    simp [seqPrefix, IsSignCoherentSeq, mutateSeq, stepB, stepC]
  | m + 1, hm => by
    have ih := cycle_prefix_eval hn m (by omega)
    simp only [seqPrefix]
    rw [isSignCoherentSeq_append, mutateSeq_append, ih.2]
    refine ⟨⟨ih.1, ?_⟩, ?_⟩
    · simp only [IsSignCoherentSeq, and_true]
      exact stepC_col_sign_coherent (by omega)
    · simp only [mutateSeq]
      by_cases hm0 : m = 0
      · subst hm0
        simp only [stepB, stepC, ite_true]
        exact Prod.ext (stepB_step_zero hn) (stepC_step_zero hn)
      · exact Prod.ext (stepB_step_succ hn (by omega) (by omega))
          (stepC_step_succ hn (by omega) (by omega))

private theorem stepB_final_acyclic {n : Nat} (hn : 3 ≤ n) :
    IsAcyclic (stepB n (n - 2)) := by
  let τ : Fin n → Nat := fun i =>
    if i.val + 1 = n then n
    else if i.val + 2 = n then n - 2
    else if i.val + 3 = n then n - 1
    else i.val
  refine ⟨τ, ?_⟩
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  have hm0 : n - 2 ≠ 0 := by omega
  simp only [stepB, hm0, ite_false, stepEdge] at hij
  dsimp [τ]
  split_ifs at hij ⊢ <;> omega

private theorem stepC_entries_unit {n m : Nat} (i j : Fin n) :
    stepC n m i j = -1 ∨ stepC n m i j = 0 ∨ stepC n m i j = 1 := by
  by_cases hm : m = 0
  · simp only [stepC, hm, ite_true, idMat]; split_ifs <;> omega
  · simp only [stepC, hm, ite_false]; split_ifs <;> omega

private theorem finSum_bgz_prefix {n : Nat} (hn : 3 ≤ n) (m : Nat) (hm : m < n) (i : Fin n) :
    finSum (fun r : Fin n => if r.val < m then bgzCartan n i r else 0) =
      (if m = 0 then 0
       else if i.val = 0 then (if m = 1 then 2 else 1)
       else if i.val + 1 < m then 0
       else if i.val + 1 = m then 1
       else if i.val + 1 = n then (if m + 1 = n then 0 else 1)
       else if i.val = m then -1
       else 0) := by
  induction m with
  | zero =>
    rw [finSum_congr (g := fun _ => 0)]
    · simp [finSum_zero]
    · intro r; simp
  | succ k ih =>
    have hk : k < n := by omega
    have hsplit : ∀ r : Fin n,
        (if r.val < k + 1 then bgzCartan n i r else 0) =
          (if r.val < k then bgzCartan n i r else 0) +
          (if r = ⟨k, hk⟩ then bgzCartan n i r else 0) := by
      intro r
      by_cases hrk : r.val < k
      · have hne : r ≠ ⟨k, hk⟩ := by intro h; have h' := congrArg Fin.val h; dsimp only at h'; omega
        rw [if_pos (by omega), if_pos hrk, if_neg hne, Int.add_zero]
      · by_cases heq : r.val = k
        · have hre : r = ⟨k, hk⟩ := Fin.ext heq
          rw [if_pos (by omega), if_neg hrk, if_pos hre, Int.zero_add]
        · have hne : r ≠ ⟨k, hk⟩ := by intro h; exact heq (congrArg Fin.val h)
          rw [if_neg (by omega), if_neg hrk, if_neg hne, Int.add_zero]
    rw [finSum_congr hsplit, finSum_add, ih hk, finSum_ite_eq ⟨k, hk⟩ (fun r => bgzCartan n i r)]
    have hi := i.isLt
    have hik : i = ⟨k, hk⟩ ↔ i.val = k := ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
    have hbgz : bgzCartan n i ⟨k, hk⟩ =
        if i.val = k then 2
        else if i.val + 1 = k ∨ k + 1 = i.val then -1
        else if (i.val = 0 ∧ k + 1 = n) ∨ (k = 0 ∧ i.val + 1 = n) then 1
        else 0 := by
      simp only [bgzCartan]
      by_cases h : i.val = k
      · rw [if_pos (hik.2 h), if_pos h]
      · rw [if_neg (fun h' => h (hik.1 h')), if_neg h]
    rw [hbgz]
    rw [if_neg (show ¬(k + 1 = 0) by omega)]
    by_cases hk0 : k = 0
    · subst hk0
      rw [if_pos rfl, Int.zero_add]
      by_cases hi0 : i.val = 0
      · rw [if_pos hi0, if_pos hi0, if_pos rfl]
      · rw [if_neg hi0, if_neg hi0]
        by_cases hi1 : i.val = 1
        · rw [if_pos (Or.inr (by omega)), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hi1]
        · rw [if_neg (by omega)]
          by_cases hin : i.val + 1 = n
          · rw [if_pos (Or.inr ⟨rfl, hin⟩), if_neg (by omega), if_neg (by omega), if_pos hin, if_neg (by omega)]
          · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hin, if_neg hi1]
    · rw [if_neg hk0]
      by_cases hi0 : i.val = 0
      · rw [if_pos hi0, if_pos hi0, if_neg (show ¬(i.val = k) by omega), if_neg (show ¬(k + 1 = 1) by omega)]
        by_cases hk1 : k = 1
        · subst hk1; rw [if_pos rfl, if_pos (Or.inl (by omega))]; rfl
        · rw [if_neg hk1, if_neg (by omega), if_neg (by omega)]; rfl
      · rw [if_neg hi0, if_neg hi0]
        by_cases hlt : i.val + 1 < k
        · rw [if_pos hlt, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; rfl
        · rw [if_neg hlt]
          by_cases heq1 : i.val + 1 = k
          · rw [if_pos heq1, if_neg (by omega), if_pos (Or.inl heq1), if_pos (by omega)]; rfl
          · rw [if_neg heq1]
            by_cases heq2 : i.val = k
            · rw [if_neg (by omega), if_pos heq2, if_pos heq2, if_neg (by omega), if_pos (by omega)]; rfl
            · rw [if_neg heq2]
              by_cases heq3 : i.val = k + 1
              · rw [if_pos (Or.inr heq3.symm), if_neg (show ¬(i.val + 1 < k + 1) by omega),
                  if_neg (show ¬(i.val + 1 = k + 1) by omega)]
                by_cases hin : i.val + 1 = n
                · rw [if_pos hin, if_neg (show ¬(k + 1 = n) by omega), if_neg heq2, if_pos hin,
                    if_pos (show k + 1 + 1 = n by omega)]; rfl
                · rw [if_neg hin, if_neg heq2, if_neg hin, if_pos heq3]; rfl
              · rw [if_neg (show ¬(i.val + 1 = k ∨ k + 1 = i.val) by omega),
                  if_neg (show ¬((i.val = 0 ∧ k + 1 = n) ∨ (k = 0 ∧ i.val + 1 = n)) by omega),
                  if_neg (show ¬(i.val + 1 < k + 1) by omega),
                  if_neg (show ¬(i.val + 1 = k + 1) by omega)]
                by_cases hin : i.val + 1 = n
                · rw [if_pos hin, if_neg (show ¬(k + 1 = n) by omega), if_neg heq2, if_pos hin,
                    if_neg (show ¬(k + 1 + 1 = n) by omega)]; rfl
                · rw [if_neg hin, if_neg heq2, if_neg hin, if_neg heq3]; rfl

private theorem cartanOfB_stepB_final {n : Nat} (hn : 3 ≤ n) (a b : Fin n) :
    cartanOfB (stepB n (n - 2)) a b =
      if a = b then 2
      else if (a.val + 1 = b.val ∧ b.val + 2 < n) ∨
              (b.val + 1 = a.val ∧ a.val + 2 < n) ∨
              (a.val + 3 = n ∧ (b.val + 2 = n ∨ b.val + 1 = n)) ∨
              (b.val + 3 = n ∧ (a.val + 2 = n ∨ a.val + 1 = n))
      then -1 else 0 := by
  have ha := a.isLt; have hb := b.isLt
  have hm0 : n - 2 ≠ 0 := by omega
  simp only [cartanOfB, stepB, hm0, ite_false]
  by_cases hab : a = b
  · rw [if_pos hab, if_pos hab]
  · rw [if_neg hab, if_neg hab]
    have habv : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have h1 : stepEdge n (n - 2) a b =
        if (a.val + 1 = b.val ∧ b.val + 2 < n) ∨
           (a.val + 3 = n ∧ b.val + 1 = n) ∨
           (a.val + 2 = n ∧ b.val + 3 = n) then 1 else 0 := by
      simp only [stepEdge]; split_ifs <;> omega
    have h2 : stepEdge n (n - 2) b a =
        if (b.val + 1 = a.val ∧ a.val + 2 < n) ∨
           (b.val + 3 = n ∧ a.val + 1 = n) ∨
           (b.val + 2 = n ∧ a.val + 3 = n) then 1 else 0 := by
      simp only [stepEdge]; split_ifs <;> omega
    rw [h1, h2]
    split_ifs <;> (try simp) <;> omega

private def acVal (n : Nat) (i j : Fin n) : Int :=
  if h : j.val + 3 < n then bgzCartan n i ⟨j.val + 1, by omega⟩
  else if j.val + 3 = n then
    -(if i.val = 0 then (if n = 3 then 2 else 1)
      else if i.val + 3 < n then 0
      else if i.val + 3 = n then 1
      else if i.val + 2 = n then -1
      else if i.val + 1 = n then 1
      else 0)
  else if j.val + 2 = n then
    (if i.val = 0 then 1
     else if i.val + 2 < n then 0
     else if i.val + 2 = n then 1
     else 0)
  else bgzCartan n i j

private theorem bgzCartan_symm {n : Nat} (i j : Fin n) :
    bgzCartan n i j = bgzCartan n j i := by
  simp only [bgzCartan]
  by_cases h : i = j
  · rw [if_pos h, if_pos h.symm]
  · have hji : j ≠ i := fun h' => h h'.symm
    rw [if_neg h, if_neg hji]
    have h1 : (i.val + 1 = j.val ∨ j.val + 1 = i.val) ↔ (j.val + 1 = i.val ∨ i.val + 1 = j.val) := or_comm
    have h2 : ((i.val = 0 ∧ j.val + 1 = n) ∨ (j.val = 0 ∧ i.val + 1 = n)) ↔
        ((j.val = 0 ∧ i.val + 1 = n) ∨ (i.val = 0 ∧ j.val + 1 = n)) := or_comm
    simp only [h1, h2]

private theorem stepC_bgz_isometry {n : Nat} (hn : 3 ≤ n) :
    matMul (matMul (matTranspose (stepC n (n - 2))) (bgzCartan n)) (stepC n (n - 2)) =
      cartanOfB (stepB n (n - 2)) := by
  have hm0 : n - 2 ≠ 0 := by omega
  have hAC : ∀ (i j : Fin n), matMul (bgzCartan n) (stepC n (n - 2)) i j = acVal n i j := by
    intro i j
    have hi := i.isLt; have hj := j.isLt
    simp only [matMul, stepC, hm0, ite_false, acVal]
    by_cases h1 : j.val + 3 < n
    · rw [dif_pos h1]
      have hcong : ∀ r : Fin n,
          bgzCartan n i r *
            (if j.val + 1 < n - 2 then if r.val = j.val + 1 then 1 else 0
             else if j.val + 1 = n - 2 then if r.val < n - 2 then -1 else 0
             else if j.val = n - 2 then if r.val ≤ n - 2 then 1 else 0
             else if r.val = j.val then 1 else 0) =
          if r = ⟨j.val + 1, by omega⟩ then bgzCartan n i r else 0 := by
        intro r
        rw [if_pos (by omega)]
        by_cases hr : r = ⟨j.val + 1, by omega⟩
        · rw [if_pos hr, if_pos (by simpa using congrArg Fin.val hr), Int.mul_one]
        · have hrv : r.val ≠ j.val + 1 := fun h => hr (Fin.ext h)
          rw [if_neg hr, if_neg hrv, Int.mul_zero]
      rw [finSum_congr hcong, finSum_ite_eq]
    · rw [dif_neg h1]
      by_cases h2 : j.val + 3 = n
      · rw [if_pos h2]
        have hcong : ∀ r : Fin n,
            bgzCartan n i r *
              (if j.val + 1 < n - 2 then if r.val = j.val + 1 then 1 else 0
               else if j.val + 1 = n - 2 then if r.val < n - 2 then -1 else 0
               else if j.val = n - 2 then if r.val ≤ n - 2 then 1 else 0
               else if r.val = j.val then 1 else 0) =
            (-1) * (if r.val < n - 2 then bgzCartan n i r else 0) := by
          intro r
          rw [if_neg (by omega), if_pos (by omega)]
          by_cases hr : r.val < n - 2 <;> simp [hr, Int.mul_comm]
        rw [finSum_congr hcong, finSum_mul_left, finSum_bgz_prefix hn (n - 2) (by omega) i]
        split_ifs <;> omega
      · rw [if_neg h2]
        by_cases h3 : j.val + 2 = n
        · rw [if_pos h3]
          have hcong : ∀ r : Fin n,
              bgzCartan n i r *
                (if j.val + 1 < n - 2 then if r.val = j.val + 1 then 1 else 0
                 else if j.val + 1 = n - 2 then if r.val < n - 2 then -1 else 0
                 else if j.val = n - 2 then if r.val ≤ n - 2 then 1 else 0
                 else if r.val = j.val then 1 else 0) =
              if r.val < n - 1 then bgzCartan n i r else 0 := by
            intro r
            rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
            by_cases hr : r.val ≤ n - 2
            · rw [if_pos hr, if_pos (by omega), Int.mul_one]
            · rw [if_neg hr, if_neg (by omega), Int.mul_zero]
          rw [finSum_congr hcong, finSum_bgz_prefix hn (n - 1) (by omega) i]
          split_ifs <;> omega
        · rw [if_neg h3]
          have hcong : ∀ r : Fin n,
              bgzCartan n i r *
                (if j.val + 1 < n - 2 then if r.val = j.val + 1 then 1 else 0
                 else if j.val + 1 = n - 2 then if r.val < n - 2 then -1 else 0
                 else if j.val = n - 2 then if r.val ≤ n - 2 then 1 else 0
                 else if r.val = j.val then 1 else 0) =
              if r = j then bgzCartan n i r else 0 := by
            intro r
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
            by_cases hr : r = j
            · rw [if_pos hr, if_pos (by simpa using congrArg Fin.val hr), Int.mul_one]
            · have hrv : r.val ≠ j.val := fun h => hr (Fin.ext h)
              rw [if_neg hr, if_neg hrv, Int.mul_zero]
          rw [finSum_congr hcong, finSum_ite_eq]
  have hsum_neg : ∀ (m : Nat) (f : Fin n → Int),
      finSum (fun r : Fin n => (if r.val < m then -1 else 0) * f r) =
        -(finSum (fun r : Fin n => if r.val < m then f r else 0)) := by
    intro m f
    have h1 : ∀ r : Fin n, (if r.val < m then (-1 : Int) else 0) * f r =
        (-1) * (if r.val < m then f r else 0) := by
      intro r; by_cases hr : r.val < m <;> simp [hr]
    rw [finSum_congr h1, finSum_mul_left]; omega
  have hsum_pos : ∀ (m : Nat) (f : Fin n → Int),
      finSum (fun r : Fin n => (if r.val < m then 1 else 0) * f r) =
        finSum (fun r : Fin n => if r.val < m then f r else 0) := by
    intro m f
    refine finSum_congr fun r => ?_
    by_cases hr : r.val < m <;> simp [hr]
  have hsum_pt : ∀ (m : Nat) (c : Int) (p : Nat),
      finSum (fun r : Fin n => if r.val < m then (if r.val = p then c else 0) else 0) =
        if p < m ∧ p < n then c else 0 := by
    intro m c p
    by_cases hp : p < m ∧ p < n
    · rw [if_pos hp]
      have hcong : ∀ r : Fin n,
          (if r.val < m then (if r.val = p then c else 0) else 0) =
            if r = ⟨p, hp.2⟩ then c else 0 := by
        intro r
        by_cases hr : r = ⟨p, hp.2⟩
        · rw [hr, if_pos rfl, if_pos hp.1, if_pos rfl]
        · have hrv : r.val ≠ p := fun h => hr (Fin.ext h)
          rw [if_neg hr]; split_ifs <;> omega
      rw [finSum_congr hcong, finSum_ite_eq ⟨p, hp.2⟩ (fun _ => c)]
    · rw [if_neg hp]
      rw [finSum_congr (g := fun _ => 0)]
      · exact finSum_zero
      · intro r; have hr := r.isLt; split_ifs <;> omega
  rw [matMul_assoc]
  funext a b
  have ha := a.isLt; have hb := b.isLt
  change finSum (fun r => stepC n (n - 2) r a * matMul (bgzCartan n) (stepC n (n - 2)) r b) =
    cartanOfB (stepB n (n - 2)) a b
  rw [finSum_congr (fun r => by rw [hAC r b])]
  by_cases ha1 : a.val + 3 < n
  · have hcong : ∀ r : Fin n, stepC n (n - 2) r a * acVal n r b =
        if r = ⟨a.val + 1, by omega⟩ then acVal n r b else 0 := by
      intro r
      simp only [stepC, hm0, ite_false]
      rw [if_pos (by omega)]
      by_cases hr : r = ⟨a.val + 1, by omega⟩
      · rw [if_pos hr, if_pos (by simpa using congrArg Fin.val hr), Int.one_mul]
      · have hrv : r.val ≠ a.val + 1 := fun h => hr (Fin.ext h)
        rw [if_neg hr, if_neg hrv, Int.zero_mul]
    rw [finSum_congr hcong, finSum_ite_eq, cartanOfB_stepB_final hn]
    simp only [acVal, bgzCartan]
    have hab : a = b ↔ a.val = b.val := ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
    have h2eq : (⟨a.val + 1, by omega⟩ : Fin n) = b ↔ a.val + 1 = b.val :=
      ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
    by_cases h : a.val = b.val
    · rw [if_pos (hab.2 h), dif_pos (by omega), if_pos (Fin.ext (show a.val + 1 = b.val + 1 by omega))]
    · rw [if_neg (fun h' => h (hab.1 h'))]
      by_cases hb1 : b.val + 3 < n
      · have h1eq : (⟨a.val + 1, by omega⟩ : Fin n) ≠ ⟨b.val + 1, by omega⟩ :=
          fun h' => h (by have := congrArg Fin.val h'; dsimp only at this; omega)
        rw [dif_pos hb1, if_neg h1eq]
        by_cases hadj : a.val + 1 = b.val ∨ b.val + 1 = a.val
        · rw [if_pos (by omega), if_pos (by omega)]
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      · rw [dif_neg hb1]
        by_cases hb2 : b.val + 3 = n
        · rw [if_pos hb2]; split_ifs <;> omega
        · rw [if_neg hb2]
          by_cases hb3 : b.val + 2 = n
          · rw [if_pos hb3]
            rw [if_neg (by omega), if_pos (by omega), if_neg (by omega)]
          · rw [if_neg hb3, if_neg (fun h' => by have := h2eq.1 h'; omega)]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · by_cases ha2 : a.val + 3 = n
    · have hcol : ∀ r : Fin n, stepC n (n - 2) r a = if r.val < n - 2 then -1 else 0 := by
        intro r; simp only [stepC, hm0, ite_false]
        rw [if_neg (by omega), if_pos (by omega)]
      rw [finSum_congr (fun r => by rw [hcol r]), hsum_neg (n - 2)]
      by_cases hb1 : b.val + 3 < n
      · have hcong : ∀ r : Fin n, (if r.val < n - 2 then acVal n r b else 0) =
            if r.val < n - 2 then bgzCartan n ⟨b.val + 1, by omega⟩ r else 0 := by
          intro r; simp only [acVal, dif_pos hb1, bgzCartan_symm]
        rw [finSum_congr hcong, finSum_bgz_prefix hn (n - 2) (by omega) ⟨b.val + 1, by omega⟩,
          cartanOfB_stepB_final hn]
        have hab : a ≠ b := fun h => by have := congrArg Fin.val h; omega
        rw [if_neg hab]; dsimp only; split_ifs <;> omega
      · by_cases hb2 : b.val + 3 = n
        · have hterm : ∀ r : Fin n, (if r.val < n - 2 then acVal n r b else 0) =
              (if r.val < n - 2 then if r.val = 0 then -(if n = 3 then (2 : Int) else 1) else 0 else 0) +
              (if r.val < n - 2 then if r.val = n - 3 then (if n = 3 then 0 else -1) else 0 else 0) := by
            intro r; simp only [acVal, dif_neg hb1, if_pos hb2]; split_ifs <;> omega
          rw [finSum_congr hterm, finSum_add, hsum_pt, hsum_pt, cartanOfB_stepB_final hn]
          have hab : a = b := Fin.ext (by omega)
          rw [if_pos hab]; split_ifs <;> omega
        · by_cases hb3 : b.val + 2 = n
          · have hterm : ∀ r : Fin n, (if r.val < n - 2 then acVal n r b else 0) =
                (if r.val < n - 2 then if r.val = 0 then (1 : Int) else 0 else 0) := by
              intro r; simp only [acVal, dif_neg hb1, if_neg hb2, if_pos hb3]; split_ifs <;> omega
            rw [finSum_congr hterm, hsum_pt, cartanOfB_stepB_final hn]
            have hab : a ≠ b := fun h => by have := congrArg Fin.val h; omega
            rw [if_neg hab]; split_ifs <;> omega
          · have hcong : ∀ r : Fin n, (if r.val < n - 2 then acVal n r b else 0) =
                if r.val < n - 2 then bgzCartan n b r else 0 := by
              intro r; simp only [acVal, dif_neg hb1, if_neg hb2, if_neg hb3, bgzCartan_symm]
            rw [finSum_congr hcong, finSum_bgz_prefix hn (n - 2) (by omega) b,
              cartanOfB_stepB_final hn]
            have hab : a ≠ b := fun h => by have := congrArg Fin.val h; omega
            rw [if_neg hab]; split_ifs <;> omega
    · by_cases ha3 : a.val + 2 = n
      · have hcol : ∀ r : Fin n, stepC n (n - 2) r a = if r.val < n - 1 then 1 else 0 := by
          intro r
          simp only [stepC, hm0, ite_false]
          rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          by_cases hr : r.val ≤ n - 2
          · rw [if_pos hr, if_pos (by omega)]
          · rw [if_neg hr, if_neg (by omega)]
        rw [finSum_congr (fun r => by rw [hcol r]), hsum_pos (n - 1)]
        by_cases hb1 : b.val + 3 < n
        · have hcong : ∀ r : Fin n, (if r.val < n - 1 then acVal n r b else 0) =
              if r.val < n - 1 then bgzCartan n ⟨b.val + 1, by omega⟩ r else 0 := by
            intro r; simp only [acVal, dif_pos hb1, bgzCartan_symm]
          rw [finSum_congr hcong, finSum_bgz_prefix hn (n - 1) (by omega) ⟨b.val + 1, by omega⟩,
            cartanOfB_stepB_final hn]
          have hab : a ≠ b := fun h => by have := congrArg Fin.val h; omega
          rw [if_neg hab]
          simp only [show ¬(n - 1 = 0) by omega, show ¬(b.val + 1 = 0) by omega,
            show b.val + 1 + 1 < n - 1 by omega, ite_false, ite_true]
          rw [if_neg (by omega)]
        · by_cases hb2 : b.val + 3 = n
          · have hterm : ∀ r : Fin n, (if r.val < n - 1 then acVal n r b else 0) =
                (if r.val < n - 1 then if r.val = 0 then -(if n = 3 then (2 : Int) else 1) else 0 else 0) +
                (if r.val < n - 1 then if r.val = n - 3 then (if n = 3 then 0 else -1) else 0 else 0) +
                (if r.val < n - 1 then if r.val = n - 2 then (1 : Int) else 0 else 0) := by
              intro r; simp only [acVal, dif_neg hb1, if_pos hb2]; split_ifs <;> omega
            rw [finSum_congr hterm, finSum_add, finSum_add, hsum_pt, hsum_pt, hsum_pt,
              cartanOfB_stepB_final hn]
            have hab : a ≠ b := fun h => by have := congrArg Fin.val h; omega
            rw [if_neg hab]; split_ifs <;> omega
          · by_cases hb3 : b.val + 2 = n
            · have hterm : ∀ r : Fin n, (if r.val < n - 1 then acVal n r b else 0) =
                  (if r.val < n - 1 then if r.val = 0 then (1 : Int) else 0 else 0) +
                  (if r.val < n - 1 then if r.val = n - 2 then (1 : Int) else 0 else 0) := by
                intro r; simp only [acVal, dif_neg hb1, if_neg hb2, if_pos hb3]; split_ifs <;> omega
              rw [finSum_congr hterm, finSum_add, hsum_pt, hsum_pt, cartanOfB_stepB_final hn]
              have hab : a = b := Fin.ext (by omega)
              rw [if_pos hab]; split_ifs <;> omega
            · have hcong : ∀ r : Fin n, (if r.val < n - 1 then acVal n r b else 0) =
                  if r.val < n - 1 then bgzCartan n b r else 0 := by
                intro r; simp only [acVal, dif_neg hb1, if_neg hb2, if_neg hb3, bgzCartan_symm]
              rw [finSum_congr hcong, finSum_bgz_prefix hn (n - 1) (by omega) b,
                cartanOfB_stepB_final hn]
              have hab : a ≠ b := fun h => by have := congrArg Fin.val h; omega
              rw [if_neg hab]
              rw [if_neg (show ¬(n - 1 = 0) by omega), if_neg (show ¬(b.val = 0) by omega),
                if_neg (show ¬(b.val + 1 < n - 1) by omega), if_neg (show ¬(b.val + 1 = n - 1) by omega),
                if_pos (show b.val + 1 = n by omega), if_pos (show n - 1 + 1 = n by omega),
                if_neg (by omega)]
      · -- a.val + 1 = n
        have hcol : ∀ r : Fin n, stepC n (n - 2) r a = if r = a then 1 else 0 := by
          intro r
          simp only [stepC, hm0, ite_false]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          by_cases hr : r = a
          · rw [if_pos hr, if_pos (by simpa using congrArg Fin.val hr)]
          · have hrv : r.val ≠ a.val := fun h => hr (Fin.ext h)
            rw [if_neg hr, if_neg hrv]
        have hcong : ∀ r : Fin n, stepC n (n - 2) r a * acVal n r b =
            if r = a then acVal n r b else 0 := by
          intro r; rw [hcol r]; by_cases hr : r = a <;> simp [hr]
        rw [finSum_congr hcong, finSum_ite_eq, cartanOfB_stepB_final hn]
        simp only [acVal, bgzCartan]
        by_cases hb1 : b.val + 3 < n
        · have hab : a ≠ b := fun h => by have := congrArg Fin.val h; omega
          have hne : a ≠ ⟨b.val + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
          rw [dif_pos hb1, if_neg hab, if_neg hne]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        · by_cases hb2 : b.val + 3 = n
          · have hab : a ≠ b := fun h => by have := congrArg Fin.val h; omega
            rw [dif_neg hb1, if_pos hb2, if_neg hab]
            rw [if_neg (show ¬(a.val = 0) by omega), if_neg (show ¬(a.val + 3 < n) by omega),
              if_neg (show ¬(a.val + 3 = n) by omega), if_neg (show ¬(a.val + 2 = n) by omega),
              if_pos (show a.val + 1 = n by omega),
              if_pos (Or.inr (Or.inr (Or.inr ⟨hb2, Or.inr (by omega)⟩)))]
          · by_cases hb3 : b.val + 2 = n
            · have hab : a ≠ b := fun h => by have := congrArg Fin.val h; omega
              rw [dif_neg hb1, if_neg hb2, if_pos hb3, if_neg hab]; split_ifs <;> omega
            · have hab : a = b := Fin.ext (by omega)
              rw [dif_neg hb1, if_neg hb2, if_neg hb3, if_pos hab, if_pos hab]

private theorem part2_cycle_acyclic (n : Nat) (hn : 3 ≤ n) :
    ∃ ks : List (Fin n),
      IsSignCoherentSeq (cycleB n) (idMat n) ks ∧
      let res := mutateSeq (cycleB n) (idMat n) ks
      IsAcyclic res.1 ∧
      (∀ i j : Fin n, res.2 i j = -1 ∨ res.2 i j = 0 ∨ res.2 i j = 1) ∧
      matMul (matMul (matTranspose res.2) (bgzCartan n)) res.2 = cartanOfB res.1 := by
  have hev := cycle_prefix_eval hn (n - 2) (by omega)
  refine ⟨seqPrefix n (n - 2) (by omega), hev.1, ?_⟩
  rw [hev.2]
  exact ⟨stepB_final_acyclic hn, stepC_entries_unit, stepC_bgz_isometry hn⟩

/-! ### Part 3: Complete Realization of All 2n(n - 1) Signed Proper Cyclic Arcs -/

private theorem nat_mod_sub {n x : Nat} (h1 : n ≤ x) (h2 : x < 2 * n) :
    x % n = x - n := by
  have hx : x = (x - n) + n := by omega
  conv_lhs => rw [hx]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private def shiftIdx {n : Nat} (a i : Fin n) : Fin n :=
  ⟨(i.val + a.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

private def unshiftIdx {n : Nat} (a i : Fin n) : Fin n :=
  ⟨(i.val + n - a.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

private theorem unshift_shift {n : Nat} (a i : Fin n) :
    unshiftIdx a (shiftIdx a i) = i := by
  apply Fin.ext
  simp only [unshiftIdx, shiftIdx]
  have ha := a.isLt
  have hi := i.isLt
  by_cases h : i.val + a.val < n
  · rw [Nat.mod_eq_of_lt h]
    have h1 : i.val + a.val + n - a.val = i.val + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have hmod : (i.val + a.val) % n = i.val + a.val - n := nat_mod_sub (by omega) (by omega)
    rw [hmod]
    have h2 : i.val + a.val - n + n - a.val = i.val := by omega
    rw [h2, Nat.mod_eq_of_lt hi]

private theorem shift_unshift {n : Nat} (a i : Fin n) :
    shiftIdx a (unshiftIdx a i) = i := by
  apply Fin.ext
  simp only [unshiftIdx, shiftIdx]
  have ha := a.isLt
  have hi := i.isLt
  by_cases h : a.val ≤ i.val
  · have hmod : (i.val + n - a.val) % n = i.val - a.val := by
      have h1 : i.val + n - a.val = (i.val - a.val) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have h2 : i.val - a.val + a.val = i.val := by omega
    rw [h2, Nat.mod_eq_of_lt hi]
  · have hmod : (i.val + n - a.val) % n = i.val + n - a.val := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have h2 : i.val + n - a.val + a.val = i.val + n := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private def conjShift {n : Nat} (a : Fin n) (M : Fin n → Fin n → Int) : Fin n → Fin n → Int :=
  fun i j => M (unshiftIdx a i) (unshiftIdx a j)

private theorem conjShift_cycleB {n : Nat} (a : Fin n) :
    conjShift a (cycleB n) = cycleB n := by
  funext i j
  simp only [conjShift, cycleB, unshiftIdx]
  have ha := a.isLt
  have hi := i.isLt
  have hj := j.isLt
  have hiff : ∀ u v : Fin n,
      (((u.val + n - a.val) % n + 1) % n = (v.val + n - a.val) % n) ↔
      ((u.val + 1) % n = v.val) := by
    intro u v
    have hu := u.isLt; have hv := v.isLt
    have hleft : ((u.val + n - a.val) % n + 1) % n = (u.val + 1 + n - a.val) % n := by
      rw [Nat.mod_add_mod]
      have : u.val + n - a.val + 1 = u.val + 1 + n - a.val := by omega
      rw [this]
    rw [hleft]
    constructor
    · intro h
      have h1 := congrArg (fun x => (x + a.val) % n) h
      simp only [Nat.mod_add_mod] at h1
      have h2 : u.val + 1 + n - a.val + a.val = (u.val + 1) + n := by omega
      have h3 : v.val + n - a.val + a.val = v.val + n := by omega
      rw [h2, h3, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt hv] at h1
      exact h1
    · intro h
      have h1 : (u.val + 1 + n - a.val) % n = ((u.val + 1) % n + n - a.val) % n := by
        by_cases hlt : u.val + 1 < n
        · rw [Nat.mod_eq_of_lt hlt]
        · have heq : u.val + 1 = n := by omega
          rw [heq, Nat.mod_self]
          have : n + n - a.val = (n - a.val) + n := by omega
          rw [this, Nat.add_mod_right, Nat.zero_add]
      rw [h1, h]
  simp only [hiff i j, hiff j i]

private theorem conjShift_idMat {n : Nat} (a : Fin n) :
    conjShift a (idMat n) = idMat n := by
  funext i j
  simp only [conjShift, idMat]
  by_cases h : i = j
  · subst h; rw [if_pos rfl, if_pos rfl]
  · have hne : unshiftIdx a i ≠ unshiftIdx a j := by
      intro heq
      apply h
      have := congrArg (shiftIdx a) heq
      rw [shift_unshift, shift_unshift] at this
      exact this
    rw [if_neg hne, if_neg h]

private theorem conjShift_mutateB {n : Nat} (a : Fin n)
    (B : Fin n → Fin n → Int) (k : Fin n) :
    mutateB (conjShift a B) (shiftIdx a k) = conjShift a (mutateB B k) := by
  funext i j
  simp only [mutateB, conjShift, unshift_shift]
  have hiff : (i = shiftIdx a k ∨ j = shiftIdx a k) ↔
      (unshiftIdx a i = k ∨ unshiftIdx a j = k) := by
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl (unshift_shift a k)
      · exact Or.inr (unshift_shift a k)
    · rintro (h | h)
      · left; rw [← h, shift_unshift]
      · right; rw [← h, shift_unshift]
  by_cases h : unshiftIdx a i = k ∨ unshiftIdx a j = k
  · rw [if_pos (hiff.2 h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]

private theorem conjShift_mutateC {n : Nat} (a : Fin n)
    (B C : Fin n → Fin n → Int) (k : Fin n) :
    mutateC (conjShift a B) (conjShift a C) (shiftIdx a k) = conjShift a (mutateC B C k) := by
  funext i j
  simp only [mutateC, conjShift, unshift_shift]
  have hiff : j = shiftIdx a k ↔ unshiftIdx a j = k := by
    constructor
    · rintro rfl; exact unshift_shift a k
    · intro h; rw [← h, shift_unshift]
  by_cases h : unshiftIdx a j = k
  · rw [if_pos (hiff.2 h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]

private theorem conjShift_mutateSeq {n : Nat} (a : Fin n)
    (B C : Fin n → Fin n → Int) (ks : List (Fin n)) :
    mutateSeq (conjShift a B) (conjShift a C) (ks.map (shiftIdx a)) =
      let r := mutateSeq B C ks
      (conjShift a r.1, conjShift a r.2) := by
  induction ks generalizing B C with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons, mutateSeq]
    rw [conjShift_mutateB, conjShift_mutateC]
    exact ih (mutateB B k) (mutateC B C k)

private theorem conjShift_signCoherentSeq {n : Nat} (a : Fin n)
    (B C : Fin n → Fin n → Int) (ks : List (Fin n))
    (hsc : IsSignCoherentSeq B C ks) :
    IsSignCoherentSeq (conjShift a B) (conjShift a C) (ks.map (shiftIdx a)) := by
  induction ks generalizing B C with
  | nil => trivial
  | cons k ks ih =>
    rcases hsc with ⟨hcol, hsc'⟩
    simp only [List.map_cons, IsSignCoherentSeq]
    refine ⟨?_, ?_⟩
    · rcases hcol with hpos | hneg
      · left; intro i; simp only [conjShift, unshift_shift]; exact hpos (unshiftIdx a i)
      · right; intro i; simp only [conjShift, unshift_shift]; exact hneg (unshiftIdx a i)
    · rw [conjShift_mutateB, conjShift_mutateC]
      exact ih (mutateB B k) (mutateC B C k) hsc'

private theorem part3_all_cyclic_arcs (n : Nat) (hn : 3 ≤ n) (a : Fin n) (l : Nat)
    (hl1 : 1 ≤ l) (hl2 : l < n) (sgn : Int) (hsgn : sgn = 1 ∨ sgn = -1) :
    ∃ (ks : List (Fin n)) (j : Fin n),
      ks.length ≤ l ∧
      IsSignCoherentSeq (cycleB n) (idMat n) ks ∧
      (∀ i : Fin n, (mutateSeq (cycleB n) (idMat n) ks).2 i j = sgn * cyclicArcVec n a l i) := by
  -- First solve for start = 0
  have hzero : ∃ (ks : List (Fin n)) (j : Fin n),
      ks.length ≤ l ∧
      IsSignCoherentSeq (cycleB n) (idMat n) ks ∧
      (∀ i : Fin n, (mutateSeq (cycleB n) (idMat n) ks).2 i j =
        sgn * (if i.val < l then 1 else 0)) := by
    by_cases hl_eq : l = 1
    · subst hl_eq
      rcases hsgn with rfl | rfl
      · refine ⟨[], ⟨0, by omega⟩, by simp, trivial, ?_⟩
        intro i
        simp only [mutateSeq, idMat, Int.one_mul]
        by_cases hi : i.val = 0
        · have heq : i = ⟨0, by omega⟩ := Fin.ext hi
          rw [if_pos heq, if_pos (by omega)]
        · have hne : i ≠ ⟨0, by omega⟩ := fun h => hi (congrArg Fin.val h)
          rw [if_neg hne, if_neg (by omega)]
      · have hev := cycle_prefix_eval hn 1 (by omega)
        refine ⟨seqPrefix n 1 (by omega), ⟨0, by omega⟩, by rw [seqPrefix_length], hev.1, ?_⟩
        rw [hev.2]
        intro i
        dsimp only
        simp only [stepC, Nat.one_ne_zero, ite_false]
        split_ifs <;> omega
    · -- 2 <= l < n: let m = l - 1, so 1 <= m <= n - 2
      have hm_le : (l - 1) + 2 ≤ n := by omega
      have hev := cycle_prefix_eval hn (l - 1) hm_le
      have hcol_pos : ∀ i : Fin n, stepC n (l - 1) i ⟨l - 1, by omega⟩ =
          if i.val < l then 1 else 0 := by
        intro i
        have hm0 : l - 1 ≠ 0 := by omega
        simp only [stepC, hm0, ite_false]
        split_ifs <;> omega
      rcases hsgn with rfl | rfl
      · refine ⟨seqPrefix n (l - 1) (by omega), ⟨l - 1, by omega⟩,
          by rw [seqPrefix_length]; omega, hev.1, ?_⟩
        rw [hev.2]
        intro i; dsimp only; rw [hcol_pos i, Int.one_mul]
      · let ks' := seqPrefix n (l - 1) (by omega) ++ [⟨l - 1, by omega⟩]
        refine ⟨ks', ⟨l - 1, by omega⟩, by simp [ks', seqPrefix_length]; omega, ?_, ?_⟩
        · rw [isSignCoherentSeq_append, hev.2]
          refine ⟨hev.1, ?_⟩
          simp only [IsSignCoherentSeq, and_true]
          exact stepC_col_sign_coherent hm_le
        · intro i
          rw [mutateSeq_append, hev.2]
          simp only [mutateSeq, mutateC, ite_true, hcol_pos i]
          split_ifs <;> omega
  -- Transport from start = 0 to arbitrary start = a via cyclic shift
  rcases hzero with ⟨ks, j, hlen, hsc, hcol⟩
  refine ⟨ks.map (shiftIdx a), shiftIdx a j, by simp [hlen], ?_, ?_⟩
  · have hsc_sh := conjShift_signCoherentSeq a (cycleB n) (idMat n) ks hsc
    rwa [conjShift_cycleB, conjShift_idMat] at hsc_sh
  · intro i
    have hseq := conjShift_mutateSeq a (cycleB n) (idMat n) ks
    rw [conjShift_cycleB, conjShift_idMat] at hseq
    rw [hseq]
    change (mutateSeq (cycleB n) (idMat n) ks).2 (unshiftIdx a i) (unshiftIdx a (shiftIdx a j)) =
      sgn * cyclicArcVec n a l i
    rw [unshift_shift, hcol (unshiftIdx a i)]
    rfl

/-! ### Part 4: Exact Quadratic-Form Characterization of Cyclic-Arc c-Vectors -/

private theorem finSum_eq_one_of_bool {n : Nat} {f : Fin n → Int}
    (hf : ∀ i, f i = 0 ∨ f i = 1) (hsum : finSum f = 1) :
    ∃ b : Fin n, f b = 1 ∧ ∀ i : Fin n, i ≠ b → f i = 0 := by
  induction n with
  | zero =>
    simp [finSum] at hsum
  | succ m ih =>
    simp only [finSum] at hsum
    have hnonneg : 0 ≤ finSum (fun i : Fin m => f i.castSucc) :=
      finSum_nonneg (fun i => by rcases hf i.castSucc with h | h <;> omega)
    rcases hf ⟨m, Nat.lt_succ_self m⟩ with hlast | hlast
    · have hsum' : finSum (fun i : Fin m => f i.castSucc) = 1 := by omega
      rcases ih (fun i => hf i.castSucc) hsum' with ⟨b', hb', hother⟩
      refine ⟨b'.castSucc, hb', ?_⟩
      intro i hne
      by_cases hi : i.val = m
      · have : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hi
        rw [this]; exact hlast
      · have hne' : (⟨i.val, by omega⟩ : Fin m) ≠ b' := by
          intro h; apply hne; exact Fin.ext (by simpa using congrArg Fin.val h)
        exact hother ⟨i.val, by omega⟩ hne'
    · have hsum0 : finSum (fun i : Fin m => f i.castSucc) = 0 := by omega
      have hall0 := finSum_eq_zero_of_nonneg
        (fun i : Fin m => by rcases hf i.castSucc with h | h <;> omega) hsum0
      refine ⟨⟨m, Nat.lt_succ_self m⟩, hlast, ?_⟩
      intro i hne
      have hi : i.val < m := by
        have := i.isLt
        have : i.val ≠ m := fun h => hne (Fin.ext h)
        omega
      exact hall0 ⟨i.val, hi⟩

private theorem cycleQuadForm_bool_eq {n : Nat} (hn : 0 < n) (v : Fin n → Int)
    (hv : ∀ i, v i = 0 ∨ v i = 1) :
    cycleQuadForm hn v =
      finSum (fun i : Fin n =>
        if v i = 1 ∧ v ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩ = 0 then 1 else 0) := by
  simp only [cycleQuadForm]
  refine finSum_congr fun i => ?_
  rcases hv i with h1 | h1 <;>
    rcases hv ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩ with h2 | h2 <;>
    simp [h1, h2]

private theorem cycleQuadForm_cyclicArc {n : Nat} (hn : 3 ≤ n) (a : Fin n) (l : Nat)
    (hl1 : 1 ≤ l) (hl2 : l < n) :
    cycleQuadForm (Nat.lt_of_lt_of_le (by decide) hn) (cyclicArcVec n a l) = 1 := by
  have hpos : 0 < n := by omega
  rw [cycleQuadForm_bool_eq hpos _ (fun i => by simp only [cyclicArcVec]; split_ifs <;> omega)]
  let b : Fin n := ⟨(a.val + l - 1) % n, Nat.mod_lt _ hpos⟩
  have hcong : ∀ i : Fin n,
      (if cyclicArcVec n a l i = 1 ∧
          cyclicArcVec n a l ⟨(i.val + 1) % n, Nat.mod_lt _ hpos⟩ = 0 then (1 : Int) else 0) =
      (if i = b then 1 else 0) := by
    intro i
    have ha := a.isLt; have hi := i.isLt
    let d := (i.val + n - a.val) % n
    have hd_lt : d < n := Nat.mod_lt _ hpos
    have hd_next : ((i.val + 1) % n + n - a.val) % n = (d + 1) % n := by
      have h1 : ((i.val + 1) % n + n - a.val) % n = (i.val + 1 + n - a.val) % n := by
        by_cases hlt : i.val + 1 < n
        · rw [Nat.mod_eq_of_lt hlt]
        · have heq : i.val + 1 = n := by omega
          rw [heq, Nat.mod_self]
          have : n + n - a.val = (n - a.val) + n := by omega
          rw [this, Nat.add_mod_right, Nat.zero_add]
      rw [h1]
      dsimp [d]
      rw [Nat.mod_add_mod]
      have : i.val + n - a.val + 1 = i.val + 1 + n - a.val := by omega
      rw [this]
    have hib : i = b ↔ d = l - 1 := by
      constructor
      · intro h
        have hval : i.val = (a.val + l - 1) % n := congrArg Fin.val h
        dsimp [d]; rw [hval]
        by_cases hlt : a.val + l - 1 < n
        · rw [Nat.mod_eq_of_lt hlt]
          have : a.val + l - 1 + n - a.val = (l - 1) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · have hmod : (a.val + l - 1) % n = a.val + l - 1 - n := nat_mod_sub (by omega) (by omega)
          rw [hmod]
          have : a.val + l - 1 - n + n - a.val = l - 1 := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
      · intro hd
        apply Fin.ext
        dsimp [b]
        have h1 : (d + a.val) % n = i.val := by
          dsimp [d]
          rw [Nat.mod_add_mod]
          have : i.val + n - a.val + a.val = i.val + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        rw [← h1, hd]
        congr 1; omega
    simp only [cyclicArcVec]
    change (if (if d < l then (1 : Int) else 0) = 1 ∧
        (if ((i.val + 1) % n + n - a.val) % n < l then (1 : Int) else 0) = 0
        then (1 : Int) else 0) = if i = b then 1 else 0
    rw [hd_next]
    by_cases hdb : d = l - 1
    · rw [if_pos (hib.2 hdb)]
      have hd_lt_l : d < l := by omega
      have hnext_eq : (d + 1) % n = l := by
        rw [hdb]; have : l - 1 + 1 = l := by omega
        rw [this, Nat.mod_eq_of_lt hl2]
      simp [hd_lt_l, hnext_eq]
    · rw [if_neg (fun h => hdb (hib.1 h))]
      by_cases hdl : d < l
      · have hnext_lt : (d + 1) % n < l := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [if_pos hdl, if_pos hnext_lt]; simp
      · rw [if_neg hdl]; simp
  rw [finSum_congr hcong, finSum_ite_eq b (fun _ => (1 : Int))]

private theorem cyclicArc_of_unique_fall {n : Nat} (hn : 3 ≤ n) (v : Fin n → Int)
    (hv : ∀ i, v i = 0 ∨ v i = 1) (b : Fin n)
    (hb1 : v b = 1) (hb0 : v ⟨(b.val + 1) % n, Nat.mod_lt _ (by omega)⟩ = 0)
    (huniq : ∀ i : Fin n, i ≠ b →
      ¬(v i = 1 ∧ v ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ = 0)) :
    ∃ (a : Fin n) (l : Nat), 1 ≤ l ∧ l < n ∧ v = cyclicArcVec n a l := by
  have hpos : 0 < n := by omega
  -- Define rotated vector w(t) = v((b + 1 + t) % n) for t in 0..n-1; note w(0) = 0 and w(n-1) = 1
  let w : Nat → Int := fun t => v ⟨(b.val + 1 + t) % n, Nat.mod_lt _ hpos⟩
  have hw_bool : ∀ t, w t = 0 ∨ w t = 1 := fun t => hv _
  have hw0 : w 0 = 0 := by simp only [w, Nat.add_zero]; exact hb0
  have hwn1 : w (n - 1) = 1 := by
    dsimp [w]
    have hidx : (b.val + 1 + (n - 1)) % n = b.val := by
      have : b.val + 1 + (n - 1) = b.val + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
    have hfin : (⟨(b.val + 1 + (n - 1)) % n, Nat.mod_lt _ hpos⟩ : Fin n) = b := Fin.ext hidx
    rw [hfin]; exact hb1
  -- For 0 <= t < n - 1, w(t) = 1 -> w(t+1) = 1 (monotonicity on 0..n-1!)
  have hw_mono : ∀ t, t + 1 < n → w t = 1 → w (t + 1) = 1 := by
    intro t ht hwt
    let idx : Fin n := ⟨(b.val + 1 + t) % n, Nat.mod_lt _ hpos⟩
    have hne : idx ≠ b := by
      intro heq
      have hv1 : (b.val + 1 + t) % n = b.val := congrArg Fin.val heq
      have h1 : (b.val + (t + 1)) % n = b.val := by
        have : b.val + 1 + t = b.val + (t + 1) := by omega
        rw [← this]; exact hv1
      have h2 : (t + 1) % n = 0 := by
        by_cases hlt : b.val + (t + 1) < n
        · rw [Nat.mod_eq_of_lt hlt] at h1; omega
        · have hm : (b.val + (t + 1)) % n = b.val + (t + 1) - n := nat_mod_sub (by omega) (by omega)
          rw [hm] at h1; omega
      rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
    have hnext : (⟨(idx.val + 1) % n, Nat.mod_lt _ hpos⟩ : Fin n) =
        ⟨(b.val + 1 + (t + 1)) % n, Nat.mod_lt _ hpos⟩ := by
      apply Fin.ext
      dsimp [idx]
      rw [Nat.mod_add_mod]; congr 1
    rcases hw_bool (t + 1) with h0 | h1
    · exfalso
      apply huniq idx hne
      refine ⟨hwt, ?_⟩
      rw [hnext]; exact h0
    · exact h1
  -- By induction, find the first t in 1..n-1 with w(t) = 1
  have hfirst : ∀ k : Nat, k < n → w k = 1 →
      ∃ s : Nat, 1 ≤ s ∧ s ≤ k ∧ (∀ t, t < s → w t = 0) ∧ (∀ t, s ≤ t → t < n → w t = 1) := by
    intro k
    induction k with
    | zero => intro _ h1; rw [hw0] at h1; omega
    | succ k' ih =>
      intro hk hwk
      rcases hw_bool k' with h0 | h1
      · refine ⟨k' + 1, by omega, Nat.le_refl _, ?_, ?_⟩
        · intro t ht
          have hdown : ∀ d : Nat, d ≤ k' → w (k' - d) = 0 := by
            intro d
            induction d with
            | zero => intro _; simpa using h0
            | succ d' ihd =>
              intro hd
              have hprev := ihd (by omega)
              rcases hw_bool (k' - (d' + 1)) with hz | ho
              · exact hz
              · have hstep := hw_mono (k' - (d' + 1)) (by omega) ho
                have heq : k' - (d' + 1) + 1 = k' - d' := by omega
                rw [heq, hprev] at hstep; omega
          have heq : t = k' - (k' - t) := by omega
          rw [heq]; exact hdown (k' - t) (by omega)
        · intro t ht1 ht2
          have hup : ∀ d : Nat, k' + 1 + d < n → w (k' + 1 + d) = 1 := by
            intro d
            induction d with
            | zero => intro _; simpa using hwk
            | succ d' ihd =>
              intro hd
              have hprev := ihd (by omega)
              exact hw_mono (k' + 1 + d') (by omega) hprev
          have heq : t = k' + 1 + (t - (k' + 1)) := by omega
          rw [heq]; exact hup (t - (k' + 1)) (by omega)
      · rcases ih (by omega) h1 with ⟨s, hs1, hs2, hlt0, hge1⟩
        exact ⟨s, hs1, by omega, hlt0, hge1⟩
  rcases hfirst (n - 1) (by omega) hwn1 with ⟨s, hs1, hs2, hlt0, hge1⟩
  let a : Fin n := ⟨(b.val + 1 + s) % n, Nat.mod_lt _ hpos⟩
  let l : Nat := n - s
  refine ⟨a, l, by omega, by omega, ?_⟩
  funext i
  simp only [cyclicArcVec]
  let t := (i.val + n - (b.val + 1) % n) % n
  have ht_lt : t < n := Nat.mod_lt _ hpos
  have hi_eq : (b.val + 1 + t) % n = i.val := by
    dsimp [t]
    rw [Nat.add_mod (b.val + 1), Nat.mod_mod, Nat.add_mod_mod]
    have h1 : (b.val + 1) % n + (i.val + n - (b.val + 1) % n) = i.val + n := by
      have := Nat.mod_lt (b.val + 1) hpos; omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have hvi : v i = w t := by
    dsimp [w]
    have : (⟨(b.val + 1 + t) % n, Nat.mod_lt _ hpos⟩ : Fin n) = i := Fin.ext hi_eq
    rw [this]
  rw [hvi]
  -- Relate (i.val + n - a.val) % n to t and s
  have hrel : (i.val + n - a.val) % n = (t + n - s) % n := by
    have h1 : (t + n - s + a.val) % n = (i.val + n - a.val + a.val) % n := by
      have hr : i.val + n - a.val + a.val = i.val + n := by have := a.isLt; omega
      rw [hr, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      dsimp [a]
      rw [Nat.add_mod (t + n - s), Nat.mod_mod, ← Nat.add_mod]
      have hl : t + n - s + (b.val + 1 + s) = (b.val + 1 + t) + n := by omega
      rw [hl, Nat.add_mod_right, hi_eq]
    have hmod_cancel : ∀ x y : Nat, x < n → y < n → (x + a.val) % n = (y + a.val) % n → x = y := by
      intro x y hx hy heq
      have h2 := congrArg (fun z => (z + n - a.val) % n) heq
      have hstep : ∀ z : Nat, z < n → ((z + a.val) % n + n - a.val) % n = z := by
        intro z hz
        have ha := a.isLt
        by_cases hlt : z + a.val < n
        · rw [Nat.mod_eq_of_lt hlt]
          have : z + a.val + n - a.val = z + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hz]
        · have hm : (z + a.val) % n = z + a.val - n := nat_mod_sub (by omega) (by omega)
          rw [hm]
          have : z + a.val - n + n - a.val = z := by omega
          rw [this, Nat.mod_eq_of_lt hz]
      rw [hstep x hx, hstep y hy] at h2
      exact h2
    have h1' : ((t + n - s) % n + a.val) % n = ((i.val + n - a.val) % n + a.val) % n := by
      rw [Nat.mod_add_mod, Nat.mod_add_mod]; exact h1
    exact (hmod_cancel _ _ (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos) h1').symm
  rw [hrel]
  by_cases hts : t < s
  · rw [hlt0 t hts]
    have hge_l : ¬((t + n - s) % n < l) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [if_neg hge_l]
  · rw [hge1 t (by omega) ht_lt]
    have hlt_l : (t + n - s) % n < l := by
      have : t + n - s = (t - s) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [if_pos hlt_l]

private theorem part4_quadform_char (n : Nat) (hn : 3 ≤ n) :
    cycleQuadForm (Nat.lt_of_lt_of_le (by decide) hn) (fun _ => 1) = 0 ∧
    (∀ (v : Fin n → Int), (∀ i : Fin n, v i = 0 ∨ v i = 1) →
      (cycleQuadForm (Nat.lt_of_lt_of_le (by decide) hn) v = 1 ↔
        ∃ (a : Fin n) (l : Nat), 1 ≤ l ∧ l < n ∧ v = cyclicArcVec n a l)) ∧
    (∀ (v : Fin n → Int), (∀ i : Fin n, v i = 0 ∨ v i = -1) →
      (cycleQuadForm (Nat.lt_of_lt_of_le (by decide) hn) v = 1 ↔
        ∃ (a : Fin n) (l : Nat), 1 ≤ l ∧ l < n ∧
          v = fun i => -(cyclicArcVec n a l i))) := by
  have hpos : 0 < n := Nat.lt_of_lt_of_le (by decide) hn
  have hnull : cycleQuadForm hpos (fun _ => 1) = 0 := by
    simp only [cycleQuadForm]
    rw [finSum_congr (g := fun _ => 0)]
    · exact finSum_zero
    · intro _; decide
  have hpos_iff : ∀ (v : Fin n → Int), (∀ i : Fin n, v i = 0 ∨ v i = 1) →
      (cycleQuadForm hpos v = 1 ↔
        ∃ (a : Fin n) (l : Nat), 1 ≤ l ∧ l < n ∧ v = cyclicArcVec n a l) := by
    intro v hv
    constructor
    · intro hq
      rw [cycleQuadForm_bool_eq hpos v hv] at hq
      have hbool : ∀ i : Fin n,
          (if v i = 1 ∧ v ⟨(i.val + 1) % n, Nat.mod_lt _ hpos⟩ = 0 then (1 : Int) else 0) = 0 ∨
          (if v i = 1 ∧ v ⟨(i.val + 1) % n, Nat.mod_lt _ hpos⟩ = 0 then (1 : Int) else 0) = 1 := by
        intro i; split_ifs <;> simp
      rcases finSum_eq_one_of_bool hbool hq with ⟨b, hb, hother⟩
      have hb_cond : v b = 1 ∧ v ⟨(b.val + 1) % n, Nat.mod_lt _ hpos⟩ = 0 := by
        split_ifs at hb with hc
        · exact hc
        · omega
      have huniq : ∀ i : Fin n, i ≠ b →
          ¬(v i = 1 ∧ v ⟨(i.val + 1) % n, Nat.mod_lt _ hpos⟩ = 0) := by
        intro i hne hcond
        have hi0 := hother i hne
        rw [if_pos hcond] at hi0
        omega
      exact cyclicArc_of_unique_fall hn v hv b hb_cond.1 hb_cond.2 huniq
    · rintro ⟨a, l, hl1, hl2, rfl⟩
      exact cycleQuadForm_cyclicArc hn a l hl1 hl2
  refine ⟨hnull, hpos_iff, ?_⟩
  intro v hv
  let u : Fin n → Int := fun i => -v i
  have hu : ∀ i, u i = 0 ∨ u i = 1 := by
    intro i; dsimp [u]; rcases hv i with h | h <;> omega
  have hq_eq : cycleQuadForm hpos v = cycleQuadForm hpos u := by
    simp only [cycleQuadForm, u]
    refine finSum_congr fun i => ?_
    rw [Int.neg_mul_neg, Int.neg_mul_neg]
  rw [hq_eq, hpos_iff u hu]
  constructor
  · rintro ⟨a, l, hl1, hl2, heq⟩
    refine ⟨a, l, hl1, hl2, ?_⟩
    funext i
    have hi := congrFun heq i
    dsimp [u] at hi
    omega
  · rintro ⟨a, l, hl1, hl2, heq⟩
    refine ⟨a, l, hl1, hl2, ?_⟩
    funext i
    have hi := congrFun heq i
    dsimp [u]
    omega

private theorem main_proved : type_of% @OMA.S_mo_241592.main :=
  ⟨fun B₀ hskew => part1_general B₀ hskew,
   part2_cycle_acyclic,
   part3_all_cyclic_arcs,
   part4_quadform_char⟩

end OMA.P_mo_241592

theorem OMA.solution : type_of% @OMA.S_mo_241592.main := OMA.P_mo_241592.main_proved
